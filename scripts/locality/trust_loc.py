#!/usr/bin/env python3
"""Lines of the trusted items of a port, read from the source.

The items are the ones scripts/trusted_manifest_lint.py finds (same detection): an `external_body`
function, an `assume_specification`, an `uninterp spec fn`, a function whose body is `admit()`, an
`assume(..)`, an `unsafe impl`. For each one this script measures two things:

  statement   the lines a reader must take on faith: the signature with its `requires` / `ensures`
              (the whole declaration for an `assume_specification` or an `uninterp spec fn`, the
              `assume(..)` itself, the `unsafe impl` line)
  body        the lines of an `external_body` function's body: code that runs and is not checked

Blank lines, comment lines and lines holding only a brace are not counted. An `external_body` on a type
(`external_type`) states nothing and is counted as an item only.

    python3 scripts/locality/trust_loc.py                 # every port, by kind
    python3 scripts/locality/trust_loc.py kad --groups    # one port, by the groups of its placement script
    python3 scripts/locality/trust_loc.py kad --items     # one line per item
    python3 scripts/locality/trust_loc.py --own           # the unverified bodies of each port's own functions
    python3 scripts/locality/trust_loc.py --io            # the I/O wrappers' signatures and I/O clauses

`--own` counts the body lines of the port's own unverified functions, and beside them the items that state
the behaviour of code outside the port (the external APIs: statement lines and forwarding bodies). The
specifications of std that every case needs (COMMON) are listed apart and not counted per case. Where the port has a placement script, the port's own functions are
the groups named in OWN_GROUPS; elsewhere they are the items outside the files named in LIBRARY_FILES.
"""
import collections
import glob
import importlib.util
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
PORTS = {
    'raftrs': 'src/ports/raftrs', 'openraft': 'src/ports/openraft', 'tikv': 'src/ports/tikv',
    'kad': 'src/ports/kad', 'timely': 'src/ports/timely', 'smoltcp': 'src/ports/smoltcp',
    'quinn': 'src/ports/quinn', 'deltars': 'src/ports/deltars', 'qdrant': 'src/ports/qdrant',
    'mako': 'src/ports/mako/core/src',
}
# --own: the groups of a placement script that hold the port's own unverified functions
OWN_GROUPS = {'tikv': ('T5 ', 'T4 codec'), 'kad': ('T5 ',), 'timely': ('T5 ',),
              # Qdrant: without `T5 error constructors` and `T5 derived Clone`, written-out derives and constructors whose
              # contract is the value built; they are listed in the summary and not in its "Trusted code" figure
              'qdrant': ('T5 plans', 'T5 iterator', 'T5 small', 'T5 versions', 'T5 driver')}
# --own, ports without a placement script: files whose trusted items state library behaviour
LIBRARY_FILES = {'raftrs': ('shims.rs', 'eraftpb.rs'), 'openraft': ('shims/verus_glue.rs',), 'smoltcp': ('shims.rs',),
                 # quinn: support_specs.rs holds the codec, `VarInt`, the errors and the `StreamId` key model, with some std
                 # specifications among them (counted as case-specific: the split is by file)
                 'quinn': ('shims.rs', 'support_specs.rs'),
                 # delta-rs: the stand-ins for delta-kernel, object_store, the snapshot replay, DataFusion, the log store
                 'deltars': ('shims/glue.rs', 'shims/mod.rs', 'shims/delta_kernel.rs', 'shims/object_store.rs',
                             'kernel/snapshot.rs', 'delta_datafusion.rs', 'kernel/transaction/state.rs', 'logstore/mod.rs')}
# --own: the external APIs every case shares (std collections, time, shared cells): not counted per case
COMMON = {'tikv': ('T4 std',), 'kad': ('T4 std', 'T4 clock'), 'timely': ('T4 std', 'T4 shared'),
          'raftrs': ('shims.rs',), 'openraft': ('shims/verus_glue.rs',), 'smoltcp': ('shims.rs',),
          'quinn': ('shims.rs',), 'deltars': ('shims/glue.rs', 'shims/mod.rs'),
          # Qdrant: by item (trust_manifest_qdrant.py): support_specs.rs mixes std specifications, stand-ins and Qdrant's own
          # expressions kept verbatim, so no file is a library file
          'qdrant': ('T4 std',)}
FN = re.compile(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)')
TYPE = re.compile(r'\b(?:struct|enum|union)\s+([A-Za-z_][A-Za-z0-9_]*)')
CONT = set(',&|=+-*/<>.?:)]')


def clean(text):
    """The text with comments blanked and string contents replaced, positions kept."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = ' '
            i = j
        elif text.startswith('/*', i):
            j = text.find('*/', i + 2)
            j = n if j < 0 else j + 2
            for k in range(i, j):
                if out[k] != '\n':
                    out[k] = ' '
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != '\n':
                    out[k] = '_'
            i = j + 1
        elif c == "'":
            m = re.match(r"'(\\.[^']*|[^'\\])'", text[i:i + 12])
            if m:
                for k in range(i + 1, i + m.end() - 1):
                    out[k] = '_'
                i += m.end()
            else:
                i += 1
        else:
            i += 1
    return ''.join(out)


def to_semi(c, pos):
    """The position of the `;` that ends a declaration starting at pos."""
    depth = 0
    for k in range(pos, len(c)):
        ch = c[k]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        elif ch == ';' and depth == 0:
            return k
    return len(c) - 1


def fn_extent(c, pos):
    """(end, body_open): the last position of the function starting at pos, and where its body opens
    (None for a declaration that ends in `;`)."""
    par = 0
    k = pos
    n = len(c)
    last_open = None
    while k < n:
        ch = c[k]
        if ch in '([':
            par += 1
        elif ch in ')]':
            par -= 1
        elif ch == ';' and par == 0:
            return k, None
        elif ch == '{' and par == 0:
            depth = 0
            start = k
            while k < n:
                if c[k] == '{':
                    depth += 1
                elif c[k] == '}':
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            last_open = start
            m = re.match(r'\s*(\S)', c[k + 1:k + 400])
            nxt = m.group(1) if m else ''
            rest = c[k + 1:k + 400].lstrip()
            if nxt in CONT or nxt == '{' or rest.startswith('else'):
                if nxt == ')' or nxt == ']':      # the block was inside a bracket we did not open here
                    return k, last_open
                k += 1
                continue
            return k, last_open
        k += 1
    return n - 1, last_open


def count(clines, lo, hi):
    """Counted lines in [lo, hi] (0-based, inclusive)."""
    return sum(1 for l in clines[lo:hi + 1] if l.strip() and l.strip() not in ('{', '}', '};', '),'))


def scan(port):
    base = os.path.join(ROOT, PORTS[port])
    items = []          # (rel, name, kind, statement, body, line)
    for path in sorted(glob.glob(os.path.join(base, '**', '*.rs'), recursive=True)):
        rel = os.path.relpath(path, base)
        text = open(path).read()
        lines = text.split('\n')
        c = clean(text)
        clines = c.split('\n')
        offs = [0]
        for l in lines:
            offs.append(offs[-1] + len(l) + 1)
        line_of = lambda p: next(i for i in range(len(offs) - 1) if offs[i] <= p < offs[i + 1]) if p < offs[-1] else len(lines) - 1
        seen_fn = set()

        def fn_item(j, name, kind, with_body):
            if j in seen_fn:
                return
            seen_fn.add(j)
            pos = offs[j] + FN.search(clines[j]).start()
            end, bopen = fn_extent(c, pos)
            le = line_of(end)
            if bopen is None:
                items.append((rel, name, kind, count(clines, j, le), 0, j + 1))
                return
            lb = line_of(bopen)
            head_hi = lb if clines[lb][:bopen - offs[lb]].strip() else lb - 1
            st = count(clines, j, max(head_hi, j))
            body = count(clines, head_hi + 1, le) if with_body else 0
            items.append((rel, name, kind, st, body, j + 1))

        for i, l in enumerate(lines):
            s = l.strip()
            code = l.split('//')[0]
            if s.startswith('#[verifier::external_body]') or s.startswith('#[verifier(external_body)]'):
                j = i + 1
                while j < len(lines) and not FN.search(lines[j].split('//')[0]) and not TYPE.search(lines[j].split('//')[0]):
                    j += 1
                if j >= len(lines):     # an attribute on an item that is neither a function nor a type (a constant)
                    continue
                m = FN.search(lines[j].split('//')[0])
                if m:
                    seen_fn.discard(j)
                    fn_item(j, m.group(1), 'external_body', True)
                else:
                    items.append((rel, TYPE.search(lines[j].split('//')[0]).group(1), 'external_type', 0, 0, j + 1))
            elif 'assume_specification' in s and not s.startswith('//'):
                end = to_semi(c, offs[i])
                m = re.search(r'\[(.*?)\]\s*\(', ' '.join(clines[i:i + 30]))
                path_ = re.sub(r'<[^<>]*>', '', re.sub(r'<[^<>]*>', '', m.group(1))) if m else '?'
                name = [x.strip() for x in path_.split('::') if x.strip()][-1]
                items.append((rel, name, 'assume_spec', count(clines, i, line_of(end)), 0, i + 1))
            elif re.match(r'unsafe impl\b', s):
                m = re.search(r'\bfor\s+([A-Za-z_][A-Za-z0-9_]*)', code)
                if m:
                    items.append((rel, m.group(1), 'unsafe_impl', 1, 0, i + 1))
            elif re.match(r'(pub(\([a-z]+\))? )?uninterp spec fn', s):
                end = to_semi(c, offs[i])
                items.append((rel, FN.search(s).group(1), 'uninterp', count(clines, i, line_of(end)), 0, i + 1))
            elif re.search(r'\bassume\(', code):
                j = i
                while j >= 0 and not FN.search(lines[j].split('//')[0]):
                    j -= 1
                end = to_semi(c, offs[i])
                items.append((rel, FN.search(lines[j].split('//')[0]).group(1), 'assume', count(clines, i, line_of(end)), 0, i + 1))
            elif re.search(r'\badmit\(\)', code):
                j = i
                while j >= 0 and not FN.search(lines[j].split('//')[0]):
                    j -= 1
                if j in seen_fn:
                    continue
                fn_item(j, FN.search(lines[j].split('//')[0]).group(1), 'admit', False)
    return items


def placement(port):
    """file:name kind -> group, from scripts/locality/trust_manifest_<port>.py (None if there is none)."""
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'trust_manifest_{port}.py')
    if not os.path.exists(p):
        return None
    spec = importlib.util.spec_from_file_location('pl', p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    out = {}
    for g, body in mod.GROUPS.items():
        for l in body.split('\n'):
            if not l.strip():
                continue
            key, kind = l.split()[:2]
            out[(key.split('*')[0], kind)] = g
    return out


IO_FORMS = (r'ghost_log_io::|\b(sent_gains|recvd_gains|sent_same|recvd_same|io_same|sent_equal|recvd_equal|sent_among|'
            r'recvd_among|recvd_within|crossed|io_step|sent_step|rx_step)\b')


def io_lines(only):
    """--io: for each I/O wrapper scripts/io_boundary_lint.py registers, its signature line and the lines of its
    contract that name an I/O record or one of the library's I/O forms."""
    import bisect
    spec = importlib.util.spec_from_file_location('io_lint', os.path.join(ROOT, 'scripts', 'io_boundary_lint.py'))
    lint = importlib.util.module_from_spec(spec)
    argv, sys.argv = sys.argv, ['io_boundary_lint']
    try:
        spec.loader.exec_module(lint)
    finally:
        sys.argv = argv
    for case, files in lint.CASES.items():
        if only and case not in only:
            continue
        n = nf = 0
        for f, cfg in files.items():
            path = os.path.join(ROOT, f)
            if not os.path.exists(path):
                continue
            fields = [x.split('.')[-1] for x in cfg.get('fields', [])]
            pat = re.compile(IO_FORMS + ('|\\b(' + '|'.join(map(re.escape, fields)) + ')\\b' if fields else ''))
            c = clean(open(path).read())
            cl = c.split('\n')
            offs = [0]
            for l in cl:
                offs.append(offs[-1] + len(l) + 1)
            lo = lambda q: bisect.bisect_right(offs, q) - 1
            for name in cfg.get('wrappers', []):
                nm = name.split('.')[-1].split('::')[-1]
                for m in re.finditer(r'\bfn\s+' + re.escape(nm) + r'\b', c):
                    end, bo = fn_extent(c, m.start())
                    j = lo(m.start())
                    hh = lo(end) if bo is None else (lo(bo) if cl[lo(bo)][:bo - offs[lo(bo)]].strip() else lo(bo) - 1)
                    nf += 1
                    n += 1 + sum(1 for k in range(j + 1, max(hh, j) + 1) if cl[k].strip() and pat.search(cl[k]))
        print(f'{case:9s} {nf:3d} wrappers  {n:4d} lines (signatures and I/O clauses)')


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('-')]
    ports = args or list(PORTS)
    if '--io' in sys.argv:
        io_lines(args)
        return
    if '--own' in sys.argv:
        for port in args or list(OWN_GROUPS) + list(LIBRARY_FILES):
            items = scan(port)
            if port in OWN_GROUPS:
                pl = placement(port)
                own = [it for it in items if pl.get((f'{it[0]}:{it[1]}', it[2]), '').startswith(OWN_GROUPS[port])]
                how = 'by item (groups ' + ', '.join(g.strip() for g in OWN_GROUPS[port]) + ')'
            else:
                own = [it for it in items if it[0] not in LIBRARY_FILES[port]]
                how = 'by file (without ' + ', '.join(LIBRARY_FILES[port]) + ')'
            if port in OWN_GROUPS:      # the external APIs: the other groups of T4
                lib = [it for it in items if pl.get((f'{it[0]}:{it[1]}', it[2]), '').startswith('T4 ') and it not in own]
            else:
                lib = [it for it in items if it[0] in LIBRARY_FILES[port] and it[2] != 'external_type']
            if port in OWN_GROUPS:
                common = [it for it in lib if pl[(f'{it[0]}:{it[1]}', it[2])].startswith(COMMON[port])]
            else:
                common = [it for it in lib if it[0] in COMMON[port]]
            lib = [it for it in lib if it not in common]
            own = [it for it in own if it[4] > 0]
            nown = sum(it[4] for it in own)
            nlib = sum(it[3] + it[4] for it in lib)
            print(f'{port:9s} own bodies {nown:4d} lines in {len(own):3d} functions | case-specific external APIs {nlib:4d} '
                  f'lines ({sum(it[3] for it in lib)} statement, {sum(it[4] for it in lib)} body) in {len(lib):3d} items | '
                  f'together {nown + nlib:4d} | common (std) specifications, not counted: '
                  f'{sum(it[3] + it[4] for it in common)} lines in {len(common)} items   {how}')
            if '-v' in sys.argv:
                agg = collections.Counter()
                for it in own:
                    agg[it[0]] += it[4]
                for f, n in agg.most_common():
                    print(f'      {n:5d}  {f}')
        return
    for port in ports:
        items = scan(port)
        if '--items' in sys.argv:
            pl = placement(port) or {}
            for rel, name, kind, st, body, line in items:
                print(f'{port}\t{rel}:{line}\t{name}\t{kind}\t{st}\t{body}\t{pl.get((f"{rel}:{name}", kind), "")}')
            continue
        key = (lambda it: it[2])
        if '--groups' in sys.argv:
            pl = placement(port)
            if pl is None:
                sys.exit(f'{port}: no placement script')
            key = (lambda it: pl.get((f'{it[0]}:{it[1]}', it[2]), 'NOT PLACED'))
        agg = collections.OrderedDict()
        for it in items:
            a = agg.setdefault(key(it), [0, 0, 0])
            a[0] += 1; a[1] += it[3]; a[2] += it[4]
        print(f'== {port}: {len(items)} items')
        for k in sorted(agg):
            n, st, body = agg[k]
            print(f'  {k:44s} {n:5d} items  {st:6d} statement  {body:6d} body')
        tot = [sum(a[i] for a in agg.values()) for i in range(3)]
        print(f'  {"total":44s} {tot[0]:5d} items  {tot[1]:6d} statement  {tot[2]:6d} body')


if __name__ == '__main__':
    main()
