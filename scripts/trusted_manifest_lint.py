#!/usr/bin/env python3
"""The trusted manifest of a port (A16 step 6): every contract the verifier takes on faith in the port's
source tree is listed in its manifest with its reason, and the list only shrinks. Trusted = an item with an
`external_body` attribute, an `assume_specification`, an `uninterp spec fn` (an axiom's subject), an
`axiom fn`, or a function that calls `admit()` or `assume(..)`.

The text is read without comments and strings and across line breaks, so the spelling does not matter:
`assume (false)`, `assume_(false)`, `use vstd::prelude::admit as ok;`, a macro that is given the word `assume`,
and `#[inline] #[verifier :: external_body]` are all found. A renamed `use` is listed under the name `use`. Not found: a
word that a procedural macro puts together, and what code outside the port's directory assumes.

  python3 scripts/trusted_manifest_lint.py             # raft-rs: fail if something trusted is not listed,
                                                       # or something listed is no longer trusted (stale)
  python3 scripts/trusted_manifest_lint.py --port src/ports/mako/core/src --manifest src/ports/mako/trusted.txt
  python3 scripts/trusted_manifest_lint.py [...] --skeleton   # print a manifest for the current tree (to edit)

Manifest line: `<file>:<name>[*<count>]  <kind>  <reason>`; `#` starts a comment. The file is relative to
the port directory; the count is for a name trusted more than once in a file (protobuf accessors of several
message types); the kind is external_body / external_type (an `external_body` attribute on a type: a std type the shim hides) / assume_spec / uninterp / admit / axiom (an `axiom fn`) /
assume (an `assume(..)` in a proof body) / unsafe_impl (an `unsafe impl Send/Sync for T`: a Rust-level claim the verifier does not check).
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
NAME = r'(?:r#)?(\$?[A-Za-z_][A-Za-z0-9_]*)'
FN = re.compile(r'\bfn\s+' + NAME)
# what an attribute can be on: a function, a type, or a constant (whose initializer the verifier does not read)
ITEM = re.compile(rf'\bfn\s+{NAME}|\b(?:struct|enum|union)\s+{NAME}|\b(?:const|static)\s+{NAME}\s*:')
WORD = re.compile(r'(?<![\w.])(assume_?|admit)\b')
SKIP = re.compile(r"""//[^\n]*|/\*|\b(?:b|c)?r(\#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\[^\n']+|\\'|[^'\\\n])'""", re.S)
BLOCK = re.compile(r'/\*|\*/')
CLOSE = {'(': ')', '[': ']', '{': '}'}


def code_only(text):
    """The text with comments, strings and character literals blanked; positions and line breaks stay."""
    out, i = [], 0
    while True:
        m = SKIP.search(text, i)
        if not m:
            return ''.join(out) + text[i:]
        end = m.end()
        if m.group() == '/*':                       # block comments nest
            depth = 1
            while depth and (n := BLOCK.search(text, end)):
                depth += 1 if n.group() == '/*' else -1
                end = n.end()
            if depth:
                end = len(text)
        out.append(text[i:m.start()] + re.sub(r'[^\n]', ' ', text[m.start():end]))
        i = end


def closing(code, a):
    """The position of the bracket that closes the one at `a`."""
    depth = 0
    for b in range(a, len(code)):
        depth += (code[b] == code[a]) - (code[b] == CLOSE[code[a]])
        if depth == 0:
            return b
    return len(code)


def handed_to_macro(code, pos):
    """Whether `pos` is an argument of a macro other than `verus!`, which can make a call of it."""
    stack = []
    for m in re.finditer(r'[()\[\]{}]', code[:pos]):
        if m.group() in CLOSE:
            stack.append(m.start())
        elif stack:
            stack.pop()
    names = [re.search(r'(\w+)\s*!\s*$', code[:a]) for a in stack]
    return any(m and m.group(1) != 'verus' for m in names)


def trusted_items(code):
    """(position, name, kind) of every trusted item in the text of a file without comments and strings."""
    fns = [(m.start(), m.group(1)) for m in FN.finditer(code)]
    owner = lambda pos: next((name for at, name in reversed(fns) if at < pos), 'top')
    for m in re.finditer(r'#\s*!?\s*\[', code):
        end = closing(code, m.end() - 1)
        if re.search(r'\bexternal_body\b', code[m.end():end]):   # `cfg_attr(.., verifier::external_body)` too
            item = ITEM.search(code, end)
            if item:
                yield m.start(), item.group(1) or item.group(2) or item.group(3), 'external_type' if item.group(2) else 'external_body'
            else:
                yield m.start(), 'top', 'external_body'
    for m in re.finditer(r'\bassume_specification\b', code):
        a = code.find('[', m.end())                 # the `[path]` after the generics
        path = code[a + 1:closing(code, a)] if a >= 0 else '?'
        while re.search(r'<[^<>]*>', path):         # strip the generics, nested ones included
            path = re.sub(r'<[^<>]*>', '', path)
        yield m.start(), [s.strip() for s in path.split('::') if s.strip()][-1], 'assume_spec'   # `get_mut::<Q>` leaves a trailing `::`
    for m in re.finditer(r'\bunsafe\s+impl\b[^{;]*?\bfor\s+([A-Za-z_][A-Za-z0-9_]*)', code):   # a marker the verifier does not check
        yield m.start(), m.group(1), 'unsafe_impl'
    for m in re.finditer(rf'\buninterp\s+spec\b[^;{{]*?\bfn\s+{NAME}', code):
        yield m.start(), m.group(1), 'uninterp'
    for m in re.finditer(rf'\baxiom\s+fn\s+{NAME}', code):
        yield m.start(), m.group(1), 'axiom'
    for m in WORD.finditer(code):
        kind = 'admit' if m.group(1) == 'admit' else 'assume'
        before, after = code[:m.start()], code[m.end():]
        if re.search(r'\bfn\s+(?:r#)?$', before):   # a function of the port with that name
            continue
        if re.search(r'\buse\s[^;]*$', before[-2000:]):
            yield m.start(), 'use', kind
        # `admit(x)` is a function of the port: the verifier's takes nothing (`admit($($x)*)` in a macro may be it)
        elif re.match(r'\s*\(\s*[)$]' if kind == 'admit' else r'\s*\(', after) or handed_to_macro(code, m.start()):
            yield m.start(), owner(m.start()), kind


def scan(port=None):
    found = Counter()   # (file, name, kind) -> count
    docs = {}
    port = port or PORT
    for path in sorted(glob.glob(os.path.join(port, '**', '*.rs'), recursive=True)):
        rel = os.path.relpath(path, port)
        with open(path) as f:
            text = f.read()
        lines, code = text.split('\n'), code_only(text)
        for pos, name, kind in sorted(trusted_items(code)):
            found[(rel, name, kind)] += 1
            if kind in ('assume', 'admit') and name != 'use':    # the comment of the function around it
                pos = max((m.start() for m in FN.finditer(code, 0, pos)), default=pos)
            docs.setdefault((rel, name), doc_at(lines, code.count('\n', 0, pos)))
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
