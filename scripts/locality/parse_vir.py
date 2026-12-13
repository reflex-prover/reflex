#!/usr/bin/env python3
"""Extract per-function dependency data from a Verus VIR log.

Produce the log with:  verus --no-verify --log vir --log vir-option=no_type ...
(spans kept). Each top-level item is `(@ "file:l1:c1: l2:c2 (#n)" (Function ...))`.

For every Function it records: path, mode, owning module, file and full line
extent (min/max over all spans inside the item that lie in the same file),
external_body, and the set of function paths referenced in each top-level
section (:require, :ensure, :body, ...). A reference is any `(Fun :path P)`
node: static calls, the trait method and the resolved impl of a dynamic call,
reveals.

Usage: parse_vir.py crate.vir out.json
"""
import json
import re
import sys

TOK = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')
SPAN = re.compile(r'^"(.+?):(\d+):(\d+): (\d+):(\d+) \(#\d+\)"$')
SECTIONS = (':require', ':ensure', ':body', ':decrease', ':returns', ':decrease_when',
            ':decrease_by', ':fndef_axioms', ':mask_spec', ':unwind_spec')


def items(path):
    buf = []
    with open(path, encoding='utf-8', errors='replace') as fh:
        for line in fh:
            if line.startswith('(') and buf:
                yield ''.join(buf)
                buf = []
            buf.append(line)
    if buf:
        yield ''.join(buf)


def refs_in(toks, lo, hi):
    out = set()
    for i in range(lo, hi - 2):
        if toks[i] == 'Fun' and toks[i + 1] == ':path':
            out.add(toks[i + 2].rstrip(')'))
    return out


def parse_item(text):
    # Verus 0.2026.12 marks every type-namespace path segment (a module, a type) with `t%`:
    # `lib::t%ports::t%raftrs::...`. Drop the marker so paths read as they did before.
    toks = [t if t.startswith('"') else t.replace('::t%', '::') for t in TOK.findall(text)]
    # unwrap (@ "span" (Function ...))
    start = 0
    top_span = None
    if len(toks) > 3 and toks[0] == '(' and toks[1] == '@':
        top_span = toks[2]
        start = 3
    if len(toks) < start + 2 or toks[start] != '(' or toks[start + 1] != 'Function':
        return None
    rec = {}
    depth = 0
    i = start
    n = len(toks)
    while i < n:
        t = toks[i]
        if t == '(':
            depth += 1
            i += 1
            continue
        if t == ')':
            depth -= 1
            i += 1
            if depth == 0:
                break
            continue
        if depth == 1 and t.startswith(':'):
            key = t
            j = i + 1
            if j < n and toks[j] == '(':
                d = 0
                k = j
                while k < n:
                    if toks[k] == '(':
                        d += 1
                    elif toks[k] == ')':
                        d -= 1
                        if d == 0:
                            break
                    k += 1
                rec[key] = (j, k + 1)
                i = k + 1
            else:
                rec[key] = (j, j + 1)
                i = j + 1
            continue
        i += 1

    def atom(key):
        if key not in rec:
            return None
        lo, hi = rec[key]
        return ' '.join(t for t in toks[lo:hi] if not t.startswith('"'))

    name_lo, name_hi = rec[':name']
    name_refs = [toks[k + 2].rstrip(')') for k in range(name_lo, name_hi - 2)
                 if toks[k] == 'Fun' and toks[k + 1] == ':path']
    out = {
        'path': name_refs[0] if name_refs else atom(':name'),
        'mode': atom(':mode'),
        'module': atom(':owning_module'),
        'kind': atom(':kind'),
        'opaque': 'Opaque' in (atom(':opaqueness') or '') and 'Revealed' not in (atom(':opaqueness') or ''),
        'item_kind': atom(':item_kind'),
        'external_body': False,
        'sections': {},
    }
    if ':attrs' in rec:
        lo, hi = rec[':attrs']
        for k in range(lo, hi - 1):
            if toks[k] == ':is_external_body' and toks[k + 1] == 'true':
                out['external_body'] = True
    for key in SECTIONS:
        if key in rec:
            lo, hi = rec[key]
            r = refs_in(toks, lo, hi)
            if r:
                out['sections'][key[1:]] = sorted(r)
    if ':body' in rec:
        lo, hi = rec[':body']
        out['has_body'] = not (hi - lo == 1 and toks[lo] == 'None')
    # extent: all spans in the same file as the item's own span
    if top_span:
        m = SPAN.match(top_span)
        if m:
            f = m.group(1)
            lo_l, hi_l = int(m.group(2)), int(m.group(4))
            for k in range(start, n - 1):
                if toks[k] in ('@', '@@') and toks[k + 1].startswith('"'):
                    mm = SPAN.match(toks[k + 1])
                    if mm and mm.group(1) == f:
                        lo_l = min(lo_l, int(mm.group(2)))
                        hi_l = max(hi_l, int(mm.group(4)))
            out['file'] = f
            out['line_lo'] = lo_l
            out['line_hi'] = hi_l
    return out


def main():
    src, dst = sys.argv[1], sys.argv[2]
    funcs = []
    for text in items(src):
        f = parse_item(text)
        if f is not None:
            funcs.append(f)
    with open(dst, 'w') as fh:
        json.dump(funcs, fh)
    print(f'{len(funcs)} functions')


if __name__ == '__main__':
    main()
