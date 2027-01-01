# Contributing

We welcome pull requests, including fixes, new library lemmas and new verified systems.

## Add a system you verified

If you verified a system with ReFlex, send a pull request that adds it. A case is complete when its top
theorem `theorem_exec_<case>` verifies, the whole crate verifies with 0 errors, its negative controls
are all rejected, and its documents state the scope and the trusted contracts
([what a finished case contains](docs/ghost-log/verification-guide.md)). Add it, and the bugs you
found, to the [list of verified systems](docs/verified-systems.md#add-your-system).

Most bugs are ordinary ones: describe them in full. Only if the case has a high-risk security bug that is
not public yet ([what counts](docs/ghost-log/autonomous-case-prompt.md#ordinary-bug-or-security-bug)), keep
it in a private repository. Its pull request can still be merged. It says how many undisclosed security
findings there are, without describing them, and its submodule has `update = none` in `.gitmodules`, so
that everyone can clone, build and test reflex without it ([private cases](docs/ghost-log/autonomous-case-prompt.md#private-cases)).

## Ground rules

- Use the library's existing interfaces and lemmas where you can before adding a new proof mechanism.
- Do not change the behavior of ported code. Record adaptations and intended fixes in separate ledgers.
- When you propose a spec change, give the reason and say how it affects the properties.
- Do not edit generated code by hand. [CLAUDE.md](CLAUDE.md) explains how to tell which code is
  generated.
- With every verification result, report the command, the Verus version, the commit and the counts.

## Review process

`main` is protected. Every change goes through a pull request, and a pull request can be merged when:

- one maintainer has approved it (a new push dismisses earlier approvals);
- the GitHub checks pass: Format, Test, Lint and the model-check drift guard;
- all review conversations are resolved.

Force pushes to `main` and deleting it are disabled.

## Checks

GitHub runs formatting, lints, the transpiler tests and the model checks on every pull request. The
Verus verification of the whole crate takes about four CPU-hours, too long for every pull request on
GitHub's runners. It runs there every night against the newest rolling Verus build (the `Verus` workflow,
which can also be started by hand). Before merging a change that touches verified code, a maintainer
runs it on our server (`scripts/ci_local.sh`), and the result appears on the commit as `ci-local/*`
statuses.
