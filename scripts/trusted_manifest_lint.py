#!/usr/bin/env python3
"""The trusted manifest of a port (A16 step 6): every contract the verifier takes on faith in the port's
source tree is listed in its manifest with its reason, and the list only shrinks. Trusted = an
`#[verifier::external_body]` function, an `assume_specification`, an `uninterp spec fn` (an axiom's
subject), or a function whose body contains `admit()` (on its own line or inline, `{ admit(); }`).

  python3 scripts/trusted_manifest_lint.py             # raft-rs: fail if something trusted is not listed,
                                                       # or something listed is no longer trusted (stale)
  python3 scripts/trusted_manifest_lint.py --port src/ports/mako/core/src --manifest src/ports/mako/trusted.txt
  python3 scripts/trusted_manifest_lint.py [...] --skeleton   # print a manifest for the current tree (to edit)

Manifest line: `<file>:<name>[*<count>]  <kind>  <reason>`; `#` starts a comment. The file is relative to
the port directory; the count is for a name trusted more than once in a file (protobuf accessors of several
message types); the kind is external_body / external_type (an `external_body` attribute on a type: a std type the shim hides) / assume_spec / uninterp / admit / assume (an `assume(..)` in a proof body) / unsafe_impl (an `unsafe impl Send/Sync for T`: a Rust-level claim the verifier does not check).
"""
import glob, os, re, sys
from collections import Counter

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
PORT = os.path.join(ROOT, 'src', 'ports', 'raftrs')
MANIFEST = os.path.join(PORT, 'surface', 'trusted.txt')
if '--port' in sys.argv:
    PORT = os.path.join(ROOT, sys.argv[sys.argv.index('--port') + 1])
if '--manifest' in sys.argv:
    MANIFEST = os.path.join(ROOT, sys.argv[sys.argv.index('--manifest') + 1])
FN = re.compile(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)')
CONST = re.compile(r'\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
TYPE = re.compile(r'\b(?:struct|enum|union)\s+([A-Za-z_][A-Za-z0-9_]*)')


def scan():
    found = Counter()   # (file, name, kind) -> count
    docs = {}
    for path in sorted(glob.glob(os.path.join(PORT, '**', '*.rs'), recursive=True)):
        rel = os.path.relpath(path, PORT)
        lines = open(path).read().split('\n')
        for i, l in enumerate(lines):
            s = l.strip()
            if s.startswith('#[verifier::external_body]') or s.startswith('#[verifier(external_body)]'):
                j = i + 1
                # the item the attribute is on: the next function, or the next type (a struct the shim hides)
                while (j < len(lines) and not FN.search(lines[j].split('//')[0]) and not TYPE.search(lines[j].split('//')[0])
                       and not CONST.search(lines[j].split('//')[0])):
                    j += 1
                code = lines[j].split('//')[0]
                m = FN.search(code) or (None if TYPE.search(code) else CONST.search(code))   # a const whose initializer the verifier does not read
                if m:
                    found[(rel, m.group(1), 'external_body')] += 1
                    docs.setdefault((rel, m.group(1)), doc_at(lines, i))
                else:
                    name = TYPE.search(lines[j].split('//')[0]).group(1)
                    found[(rel, name, 'external_type')] += 1
                    docs.setdefault((rel, name), doc_at(lines, i))
            elif 'assume_specification' in s and not s.startswith('//'):
                text = ' '.join(lines[i:i+30])
                a = text.find('[', text.find('assume_specification'))   # the `[path]` after the generics
                depth = 0; b = a
                for b in range(a, len(text)):                            # the matching bracket (`[T; N]` inside)
                    depth += (text[b] == '[') - (text[b] == ']')
                    if depth == 0: break
                path = text[a + 1:b] if a >= 0 else '?'
                while re.search(r'<[^<>]*>', path):      # strip the generics, nested ones included
                    path = re.sub(r'<[^<>]*>', '', path)
                name = [s.strip() for s in path.split('::') if s.strip()][-1]   # `get_mut::<Q>` leaves a trailing `::`
                found[(rel, name, 'assume_spec')] += 1
                docs.setdefault((rel, name), doc_at(lines, i))
            elif re.match(r'unsafe impl\b', s):                 # `unsafe impl<..> Send/Sync for T<..>`: a marker the verifier does not check
                m = re.search(r'\bfor\s+([A-Za-z_][A-Za-z0-9_]*)', s.split('//')[0])
                if m:
                    found[(rel, m.group(1), 'unsafe_impl')] += 1
                    docs.setdefault((rel, m.group(1)), doc_at(lines, i))
            elif re.match(r'(pub(\([a-z]+\))? )?uninterp spec fn', s):
                name = FN.search(s).group(1)
                found[(rel, name, 'uninterp')] += 1
                docs.setdefault((rel, name), doc_at(lines, i))
            elif re.search(r'\bassume\(', s.split('//')[0]):     # an `assume(..)` in a proof: a stated hypothesis (A17b)
                j = i
                while j >= 0 and not FN.search(lines[j].split('//')[0]):
                    j -= 1
                name = FN.search(lines[j].split('//')[0]).group(1)
                found[(rel, name, 'assume')] += 1
                docs.setdefault((rel, name), doc_at(lines, j))
            elif re.search(r'\badmit\(\)', s.split('//')[0]):   # anywhere on the line (`{ admit(); }` too), not in a comment
                j = i
                while j >= 0 and not FN.search(lines[j].split('//')[0]):
                    j -= 1
                name = FN.search(lines[j].split('//')[0]).group(1)
                found[(rel, name, 'admit')] += 1
                docs.setdefault((rel, name), doc_at(lines, j))
    return found, docs


def doc_at(lines, i):
    k = i - 1
    out = []
    while k >= 0 and (lines[k].strip().startswith('///') or lines[k].strip().startswith('#[')):
        if lines[k].strip().startswith('///'):
            out.insert(0, lines[k].strip()[3:].strip())
        k -= 1
    s = ' '.join(out)
    tail = lines[i].split('//', 1)[1].strip() if '//' in lines[i] else ''
    return (s or tail)[:140]


def load_manifest():
    listed = Counter()
    bad = []
    for n, l in enumerate(open(MANIFEST).read().split('\n'), 1):
        if not l.strip() or l.strip().startswith('#'):
            continue
        parts = l.split(None, 2)
        if len(parts) < 3 or ':' not in parts[0]:
            bad.append(f'line {n}: expected `<file>:<name>[*n]  <kind>  <reason>`: {l}')
            continue
        key, kind, reason = parts
        count = 1
        if '*' in key:
            key, c = key.split('*', 1)
            count = int(c)
        f, name = key.split(':', 1)
        listed[(f, name, kind)] += count
    return listed, bad


def main():
    found, docs = scan()
    if '--skeleton' in sys.argv:
        print(f'# The trusted surface of {os.path.relpath(PORT, ROOT)} (A16): what the verifier takes on faith, one line each, with why.')
        print('# `<file>:<name>[*count]  <kind>  <reason>`. Checked by scripts/trusted_manifest_lint.py: an unlisted trusted')
        print('# item fails the lint, and so does a listed one that is no longer trusted. The list only shrinks.')
        cur = None
        for (f, name, kind), c in sorted(found.items()):
            if f != cur:
                print(f'\n# {f}'); cur = f
            key = f'{f}:{name}' + (f'*{c}' if c > 1 else '')
            print(f'{key:52s} {kind:14s} {docs.get((f, name), "")}')
        return
    listed, bad = load_manifest()
    for key in found:
        if found[key] > listed.get(key, 0):
            bad.append(f'trusted but not in the manifest: {key[0]}:{key[1]} ({key[2]}, {found[key]} found, {listed.get(key, 0)} listed)')
    for key in listed:
        if listed[key] > found.get(key, 0):
            bad.append(f'listed but no longer trusted (remove the line): {key[0]}:{key[1]} ({key[2]}, {listed[key]} listed, {found.get(key, 0)} found)')
    if bad:
        print('\n'.join(bad), file=sys.stderr)
        sys.exit(1)
    print(f'trusted manifest ok: {sum(found.values())} trusted items in {len(found)} lines, all listed with a reason')


if __name__ == '__main__':
    main()
