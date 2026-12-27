#!/usr/bin/env python3
"""Tests for trusted_manifest_lint: each way of assuming something that Verus accepts is found, however it is spelled."""

import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import trusted_manifest_lint as lint  # noqa: E402

FALSE = "proof fn f() ensures 1int == 2int "

# Ways to state something false or unproved. Verus 0.2026.12.20.7c69201 accepts each spelling of `assume`, `admit`, `axiom fn` and
# `external_body` here (for the two given to macros, in a complete file).
TRUSTED = {
    "assume": (FALSE + "{ assume(false); }", ("f", "assume")),
    "assume, a space": (FALSE + "{ assume (false); }", ("f", "assume")),
    "assume, a line break": (FALSE + "{\n    assume\n    (false);\n}", ("f", "assume")),
    "assume, a comment": (FALSE + "{ assume/* x */(false); }", ("f", "assume")),
    "assume after slashes in a string": (FALSE + '{ let s = "a//b"; assume(false); }', ("f", "assume")),
    "assume after slashes in a comment": (FALSE + "{ /* // */ assume(false); }", ("f", "assume")),
    "assume in assert-by": (FALSE + "{ assert(1int == 2int) by { assume (false); } }", ("f", "assume")),
    "assume_ of the builtins": (FALSE + "{ verus_builtin::assume_(false); }", ("f", "assume")),
    "assume_ renamed": ("use verus_builtin::assume_ as ok;\n" + FALSE + "{ ok(false); }", ("use", "assume")),
    "assume given to a macro": ("m!(assume);", ("top", "assume")),
    "admit": (FALSE + "{ admit(); }", ("f", "admit")),
    "admit, a space": (FALSE + "{ admit (); }", ("f", "admit")),
    "admit, a space inside": (FALSE + "{ admit( ); }", ("f", "admit")),
    "admit, nested comments": (FALSE + "{ /* a /* b */ c */ admit /* d */ (); }", ("f", "admit")),
    "admit by its path": (FALSE + "{ verus_builtin::admit(); }", ("f", "admit")),
    "admit by a renamed module": ("use vstd::prelude as p;\n" + FALSE + "{ p::admit(); }", ("f", "admit")),
    "admit renamed": ("use vstd::prelude::admit as ok;\n" + FALSE + "{ ok(); }", ("use", "admit")),
    "admit renamed in a list": ("use vstd::{\n    prelude::*,\n    prelude::{admit as ok},\n};\n" + FALSE + "{ ok(); }", ("use", "admit")),
    "admit in a macro": ("macro_rules! ok { () => { admit() } }\n" + FALSE + "{ ok!(); }", ("top", "admit")),
    "axiom fn": ("axiom fn f() ensures 1int == 2int;", ("f", "axiom")),
    "axiom fn, pub and broadcast": ("pub  broadcast  axiom  fn f(x: int) ensures #[trigger] g(x) == 2int;", ("f", "axiom")),
    "external_body": ("#[verifier::external_body]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body, parentheses": ("#[verifier( external_body )]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body, spaces": ("#[verifier :: external_body]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body, a line break": ("#[verifier::\n  external_body]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body after another attribute": ("#[inline] #[verifier::external_body]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body on the function's line": ("#[verifier::external_body] " + FALSE + "{ }\nfn main() {}", ("f", "external_body")),
    "external_body by cfg_attr": ("#[cfg_attr(all(), verifier::external_body)]\n" + FALSE + "{ }", ("f", "external_body")),
    "external_body on a constant": ("#[verifier::external_body]\npub exec const C: u32 ensures C == 7 { 8 }", ("C", "external_body")),
    "external_body on a type": ("#[verifier::external_body]\npub struct X { p: u8 }", ("X", "external_type")),
    "uninterp": ("pub(crate)  uninterp spec fn g() -> int;", ("g", "uninterp")),
    "assume_specification": ("pub assume_specification<T: Clone, const N: usize>[ <[T; N] as Foo<T>>::get::<T> ](x: T);", ("get", "assume_spec")),
    "unsafe impl": ("unsafe\nimpl<T> Send for X<T> {}", ("X", "unsafe_impl")),
}

NOT_TRUSTED = {
    "comments": "/// assume(false), admit(), an axiom fn x\n// #[verifier::external_body]\n/* assume(false); /* admit(); */ admit(); */\nfn f() {}",
    "a trailing comment": "fn f() { g(); } // was assume(false); admit()",
    "strings": 'fn f() { g("assume(false)", r#"admit(); " assume(false)"#, b"admit()", "\\"assume(false)"); }',
    "a quote as a character": "fn f<'a>(x: &'a u8) { g('\"', '\\'', \"assume(false)\", b'\"'); }",
    "a local variable": "fn f() { let admit = g(); if admit { h(); } assert(admit == true); }",
    "a method and a function of the port": "impl Q { pub fn admit(&mut self, site: u16) { } }\nfn f(q: &mut Q) { q.round.admit(3); q.admit(); Q::admit(q, 3); }",
    "longer words": "fn f() { sp_admit(); admitted(); assume_role(1); pre_assume(2); }",
    "assert": "proof fn f() { assert(true) by { } }",
}


def items(text):
    with tempfile.TemporaryDirectory() as port:
        with open(os.path.join(port, "a.rs"), "w") as f:
            f.write(text)
        found, _ = lint.scan(port)
    return {(name, kind): n for (_, name, kind), n in found.items()}


class TrustedManifestLint(unittest.TestCase):
    def test_every_spelling_is_found(self):
        for what, (text, item) in TRUSTED.items():
            for wrapped in (text, "use vstd::prelude::*;\nverus! {\n" + text + "\n} // verus!\n"):
                with self.subTest(what):
                    self.assertEqual(items(wrapped), {item: 1})

    def test_nothing_else_is_found(self):
        for what, text in NOT_TRUSTED.items():
            for wrapped in (text, "verus! {\n" + text + "\n}\n"):
                with self.subTest(what):
                    self.assertEqual(items(wrapped), {})

    def test_each_item_counts(self):
        self.assertEqual(items("proof fn f() { assume(a); assume (b); admit(); }\nproof fn g() { assume(c); }"),
                         {("f", "assume"): 2, ("f", "admit"): 1, ("g", "assume"): 1})

    def test_the_command_fails_on_an_unlisted_item_and_on_a_stale_line(self):
        def run(text, manifest):
            with tempfile.TemporaryDirectory() as port:
                for name, content in (("a.rs", text), ("trusted.txt", manifest)):
                    with open(os.path.join(port, name), "w") as f:
                        f.write(content)
                r = subprocess.run([sys.executable, os.path.join(HERE, "trusted_manifest_lint.py"), "--port", port,
                                    "--manifest", os.path.join(port, "trusted.txt")], capture_output=True, text=True)
                return r.returncode, r.stdout + r.stderr
        text = FALSE + "{ assume (false); }"
        code, out = run(text, "")
        self.assertEqual(code, 1)
        self.assertIn("a.rs:f (assume, 1 found, 0 listed)", out)
        self.assertEqual(run(text, "a.rs:f assume a reason\n")[0], 0)
        self.assertEqual(run("proof fn f() { }", "a.rs:f assume a reason\n")[0], 1)


if __name__ == "__main__":
    unittest.main()
