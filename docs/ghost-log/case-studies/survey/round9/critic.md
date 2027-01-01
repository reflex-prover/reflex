# Round 9, completeness check (2026-12-21)

**Scope.** The four round-9 slices (data, network, coord, decentral) swept their domains. This file searches across
domains instead, for popular Rust systems with a verifiable protocol core that none of the four examined. It also
flags slice judgements that new evidence contradicts. Excluded by the brief: the verified cases (raft-rs, OpenRaft,
TiKV transactions, smoltcp TCP, libp2p Kademlia, Timely, quinn-proto streams, delta-rs, Qdrant, PQSee, kube-rs),
the cases in progress elsewhere (iceberg-rust, tungstenite, Materialize persist, Mako, CausalMesh), and every name in
the slices' lists.

**How I searched.** These are different routes from a domain sweep.
1. **crates.io by downloads.** I took the 2,500 crates with the most recent downloads (`/api/v1/crates?sort=recent-downloads`,
   25 pages, User-Agent `reflex-survey`). I read the first 800 names by eye and keyword-filtered all 2,500 for
   protocol, state-machine and coordination terms (run).
2. **GitHub stars.** `gh search repos --language=rust --sort=stars --limit 200`, scanned for a protocol core (run).
3. **Large companies.** The top 15 Rust repositories by stars of each of 28 GitHub orgs (run): aws, awslabs,
   microsoft, google, facebook, facebookexperimental, meta, cloudflare, discord, dropbox, mozilla, oxidecomputer,
   superfly, DataDog, signalapp, matrix-org, element-hq, mongodb, Devolutions, firezone, NLnetLabs,
   bytecodealliance, apple, linkedin, twitter, netflix, uber, openai.
4. **RustSec.** A shallow clone of `rustsec/advisory-db` at `6fe4086e` (2026-12-20) (run). It has 871 advisories
   dated 2025–2026; 454 remain after removing the unmaintained, unsound, memory-corruption, memory-exposure and
   malicious ones. I grouped those 454 by crate and read the titles (run).
5. **Kernel and OS Rust.** A sparse clone of Linux `drivers/android/binder` and of OpenVMM's VMBus server (run). AOSP
   and Windows Rust were assessed for measurability only.
6. **Backlog.** Round 7 and 8 names that the round-9 slices did not re-examine (`survey/round7/*.md`,
   `survey/round8/*.md`, read).

**Method.**
- Nothing upstream was built or run, and no witness was executed. Every lead below was read in the code at the pin.
  Nothing was posted, commented, starred or forked. All clones are shallow, blobless clones in my scratch directory,
  sparse where noted.
- **Measured today (run).** Stars, `pushed_at` and licence field from `gh api repos/…`; commits on the default
  branch since 2026-09-22 (paged `…/commits?since=`); commits on the core path since the same date; crates.io
  `recent_downloads` (90 days) and reverse-dependency totals; GitHub security advisories through
  `…/security-advisories`; MongoDB Jira tickets through the public REST API; downstream `Cargo.lock` entries through
  `gh api …/contents`.
- **Line counts** come from my own counter, which is not published. It uses the same rule as the
  network slice: mask string and char literals; strip line, nested block and doc comments; remove every item
  carrying `#[cfg(test)]` up to its `;` or matching `}`; count the non-blank lines that remain. Physical lines are
  `wc -l` of the file. Directory walks skip `tests/`, `benches/`, `examples/` and `*_test(s).rs`. The shape greps
  (`unsafe`, `async`, `.await`, `Mutex|RwLock`, `Atomic*`, `Arc`, `Instant::now|SystemTime::now`) run on the same
  stripped text.
- **Prior verification.** I grepped every clone for Kani, Verus, Creusot, Prusti, hax, Aeneas and Flux markers
  (none found; the OpenVMM and matrix-rust-sdk clones are sparse, so only their checked-out subtrees were searched).
  I ran one web search per finalist. Facts taken from a search summary rather than from an opened page are tagged
  **(search)**.
- **Tags.** **(run)** means measured now, **(read)** means read in code, docs or issues, and **(prior)** means
  carried over from round 7 or 8 without re-checking.

**Pinned commits (measured 2026-12-21).**

| Repository | Commit | Date (UTC) | Note |
|---|---|---|---|
| mongodb/mongo-rust-driver | `fcbb705d31df5394f0dd4136de44c9292ded8117` | 2026-12-18 | main head; after v3.11.0 (2026-12-10) |
| actix/actix-web | `8b0126c9aadad5491990b6fb9600e645ff186567` | 2026-12-20 | main head; after actix-http v3.23.3 (2026-12-19) |
| Devolutions/IronRDP | `a150b280e2ff1ec5dd0ea8fe3f3491c29c7cf842` | 2026-12-20 | master head; after ironrdp-dvc 0.11.0 (2026-12-18) |
| mcginty/snow | `0d4eb159f2959aa2d574ae18bd8cd1cbd1f3f07a` | 2026-12-20 | main head; after v0.10.3 (2026-12-01) |
| microsoft/openvmm | `6616f7d5baf540f7714d7816d32b0d0e48600292` | 2026-12-21 | main head; sparse (`vm/devices/vmbus/{vmbus_server,vmbus_core}`) |
| matrix-org/matrix-rust-sdk | `9d1a09c7908597a9f5180804d3ebe147d0a7f0b3` | 2026-12-18 | main head; sparse (`crates/matrix-sdk-crypto`) |
| torvalds/linux | `64d0b2eb8742862beb59c400a33fafcf924f1165` | 2026-12-21 | sparse (`drivers/android/binder`); screen only |
| modelcontextprotocol/rust-sdk | `e189bc69f46d30e2da20c863bfb3031f356d62fa` | 2026-12-20 | screen only |
| z-galaxy/zbus | `c5b389c1c5953dcad28602a996c213c2ce904e01` | 2026-12-20 | screen only |
| rust-postgres/rust-postgres | `fba8a4ba40e3bda6cdee5b821c7ebc4e4e5e5d33` | 2026-12-05 | screen only |
| jj-vcs/jj | `afa11192a9fd0482d741b6b87f215d27144bdf97` | 2026-12-20 | sparse (`lib/src`, `docs`); screen only |
| lettre/lettre | `3d0bf1aff2e117665b84a9ef95e7bce492ef999d` | 2026-12-14 | screen only (§3) |
| rustsec/advisory-db | `6fe4086e32f60eab01f048dee05c271c9b681994` | 2026-12-20 | advisory sweep |

## 1. Additions, ranked

I measured six additions fully. They are ranked by verdict, then by crates.io `recent_downloads` (90 days) (run);
downloads include CI traffic and do not count users. MongoDB ranks third on impact but has the only lead still open
at HEAD and in the latest release. Section references below follow this order (§2.1 actix-http … §2.6 matrix).

| # | Candidate | Component | Impact | Core lines (code / physical) | License | AI policy | Bug evidence | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | **actix-http HTTP/1 codec** (server and client framing) | `actix-http/src/h1/{decoder,chunked,codec,client,encoder,payload}.rs`; `dispatcher.rs` as host | 25,046★; actix-http 14.86M recent, 240 reverse deps (run); Lemmy (read in `Cargo.toml`); Lemmy's `Cargo.lock` resolves actix-http 3.21.0, which predates the fixes for GHSA-9w4r (3.21.1), -9543 (3.21.3), -h336 and -89wv (3.23.1) (run, fact-check) | 1,866 / 4,687; 3,099 with the dispatcher (run) | MIT OR Apache-2.0 (read) | org CONTRIBUTING "AI-Assisted Contributions": allowed; disclose substantial use; no unvalidated generated issues/PRs/reports (read) | 8 HTTP/1 framing or pipelining advisories in 2026 (two of them DoS: -5278, -whjw): [GHSA-xhj4](https://github.com/actix/actix-web/security/advisories/GHSA-xhj4-vrgc-hr34), [-2q7f](https://github.com/actix/actix-web/security/advisories/GHSA-2q7f-mf9f-5qhr), [-fcfj](https://github.com/actix/actix-web/security/advisories/GHSA-fcfj-25hf-wjp3), [-9543](https://github.com/actix/actix-web/security/advisories/GHSA-9543-cj4x-h76q), [-9w4r](https://github.com/actix/actix-web/security/advisories/GHSA-9w4r-xc43-v236), [-h336](https://github.com/actix/actix-web/security/advisories/GHSA-h336-38jf-xhjx), [-5278](https://github.com/actix/actix-web/security/advisories/GHSA-5278-v7c3-446q), [-whjw](https://github.com/actix/actix-web/security/advisories/GHSA-whjw-r68g-gpmf); plus [-89wv](https://github.com/actix/actix-web/security/advisories/GHSA-89wv-w357-6wpv), a header-name panic in `decoder.rs` (run; fact-check addition) | **go** |
| 2 | **snow** (Noise protocol framework) handshake and transport state | `src/{handshakestate,symmetricstate,cipherstate,transportstate,stateless_transportstate,builder,types,utils,error,constants}.rs`, `params/patterns.rs` | 1,134★; snow 8.91M recent, 170 reverse deps incl. libp2p-noise, litep2p (run); `Cargo.lock` of rust-libp2p and Lighthouse resolve snow 0.10.0, polkadot-sdk 0.9.7 (run) | 1,807 / 2,643 (run) | Apache-2.0 OR MIT (read) | none found (read: README, SECURITY.md, `.github`) | [GHSA-hxgq](https://github.com/mcginty/snow/security/advisories/GHSA-hxgq-9wwm-g797) / RUSTSEC-2026-0626: **AEAD key/nonce reuse** on a retried `write_message` (2026-12-01); GHSA-wgf2, GHSA-5396 (same day); [GHSA-7g9j](https://github.com/mcginty/snow/security/advisories/GHSA-7g9j-g5jg-3vv3) (2024) (run) | **go** (backlog; round 8 misjudged, §3) |
| 3 | **MongoDB Rust driver: SDAM topology description and server selection** | `driver/src/sdam/description/{server,topology}.rs`, `…/topology/server_selection.rs` | 1,520★; `mongodb` 5.34M recent, 451 reverse deps (run); official MongoDB driver; Prisma's `prisma-engines` resolves `mongodb` 3.3.0 (run) | 1,338 / 1,715; async topology worker and monitors (host) 1,447 (run) | Apache-2.0 (read) | CONTRIBUTING: disclose meaningful LLM use; do not answer maintainers with LLM text (read) | **Open at HEAD and in 3.11.0:** the MongoDB 6.0+ `electionId`-first rule is not implemented. RUST-1446 was closed "Fixed" by a test-sync PR, and the `electionId` spec tests are still skipped (run/read) | **go** |
| 4 | **IronRDP dynamic virtual channels** (DRDYNVC) | `crates/ironrdp-dvc/src/{client,server,complete_data,lib,svc_over_dvc}.rs` (+ `pdu.rs` codec) | 3,434★; ironrdp-dvc 313.1K, ironrdp-connector 255.3K recent (run); Teleport (21,214★) and Devolutions Gateway resolve ironrdp-dvc 0.8.0 (run); Cloudflare's browser RDP is built on IronRDP (search: Cloudflare blog) | 1,675 / 2,590; 2,768 / 3,960 with `pdu.rs` (run) | MIT OR Apache-2.0 (read) | README "AI-assisted development" welcome, contributor responsible; the repo's agent skill requires an LLM footer on issues and comments (read) | lifecycle fix wave, 2026-10 to 12: [#2275](https://github.com/Devolutions/IronRDP/pull/2275), [#2341](https://github.com/Devolutions/IronRDP/pull/2341), [#2593](https://github.com/Devolutions/IronRDP/pull/2593), [#2642](https://github.com/Devolutions/IronRDP/pull/2642), [#2804](https://github.com/Devolutions/IronRDP/pull/2804) (run). Against MS-RDPEDYC (read, fact-check): #2341's input is out of sequence (§1.3.3.1, §3.1), and the termination §3.1.5.2.4 asks for is what the old code did; the legality of #2642's and #2804's inputs is not established; #2275 is a legal crossing-Close race, but its failure (a session-ending error) is a bug only under a reading the spec does not settle | **conditional** (bug story; downgraded from go by the fact-check) |
| 5 | **OpenVMM VMBus server** channel state machine | `vm/devices/vmbus/vmbus_server/src/channels.rs`, `channels/saved_state.rs` | 2,002★ (run); no crate (n/a); OpenHCL's `underhill_core` depends on `vmbus_server` (run); OpenHCL ran on over 1.5M Azure VMs in a month, a figure from Microsoft's October 2024 announcement (search: Microsoft Tech Community) | 4,414 / 5,415 (run) | MIT (read) | none found: `CONTRIBUTE.MD` has no AI section; `.github/copilot-instructions.md` is an agent guide (read) | [#5550](https://github.com/microsoft/openvmm/pull/5550) guest-reachable `unreachable!` panic (2026-12-18); [#3491](https://github.com/microsoft/openvmm/pull/3491) reset deadlock; [#3804](https://github.com/microsoft/openvmm/pull/3804); [#5450](https://github.com/microsoft/openvmm/pull/5450) (run) | **conditional** (spec source) |
| 6 | **matrix-sdk-crypto** (Element X's E2EE) | sender binding in `olm/account.rs`, `machine/mod.rs`; SAS in `verification/sas/*` | 2,388★; matrix-sdk-crypto 511.9K recent (run); Element X iOS/Android (read: README) | crate 28,345 / 66,680; SAS (`sas_state.rs`, `inner_sas.rs`, `helpers.rs`) 1,789 / 2,967 (run) | Apache-2.0 (read: LICENSE and crate `Cargo.toml`) | CONTRIBUTING "AI policy": communication must not be AI-generated; no AI review; no autonomous-looking AI contributions (read) | RUSTSEC-2025-0041 (sender spoofing, fixed 0.11.1), RUSTSEC-2026-0159 (to-device sender binding, fixed 0.16.1 by [#6553](https://github.com/matrix-org/matrix-rust-sdk/pull/6553)) (run) | **no** (shape) |

## 2. Fully measured additions

### 2.1 actix-http HTTP/1 codec (rank 1, go)

- **Component and entry points.**
  - Server: `RequestHead` decoding in `h1/decoder.rs`, framing selection in `set_headers` (`:75-248`) and
    `Request::decode` (`:264-410`).
  - Chunked: `h1/chunked.rs` (`ChunkedState`).
  - Codecs and response framing: `h1/codec.rs`, `h1/client.rs` (`ClientCodec`) and `h1/encoder.rs`.
  - Body handoff: `h1/payload.rs`, single-thread `Rc<RefCell>`.

  That is 1,866 code lines with 9 `unsafe` and no `async`, locks or atomics (run). The `unsafe` uses are
  `MaybeUninit` header arrays passed to httparse (`decoder.rs:272`, `:432`), `HeaderValue::from_maybe_shared_unchecked`
  (`:98`), and raw `copy_nonoverlapping`/`advance_mut` writes in `encoder.rs` (read); each has a safe equivalent.
  The dispatcher (`dispatcher.rs`, 1,233 code lines, 1,859 physical) is a hand-written `poll` state machine with no
  `async` keyword (run); it becomes host, or the stretch.
- **Property and spec source.** [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) §6 (message body length) and §7
  (chunked coding). The sequence of requests and bodies the server delivers equals the RFC 9112 parse of the byte
  stream, or the connection is rejected. The client never reads a body for 1xx/204/304 or HEAD responses, and
  reuses a connection only when framing allows it. This is a server-side refinement of the HTTP/1.1 framing spec
  the network slice proposes for ureq-proto (§2.3 there); hyper h1 would be a third.
- **Bugs** (run; version ranges from the advisory API). In scope unless marked otherwise:
  - [GHSA-xhj4](https://github.com/actix/actix-web/security/advisories/GHSA-xhj4-vrgc-hr34): CL.TE smuggling;
    affected up to and including 3.12.0 per the advisory text (the range field says < 3.12.0), patched in 3.12.1,
    published 2026-04-18.
  - [GHSA-2q7f](https://github.com/actix/actix-web/security/advisories/GHSA-2q7f-mf9f-5qhr) / RUSTSEC-2026-0446:
    bare LF after the last chunk read as a trailer; < 3.20.2, 2026-11-06.
  - [GHSA-fcfj](https://github.com/actix/actix-web/security/advisories/GHSA-fcfj-25hf-wjp3): client read a body on
    1xx/204/304 and desynchronised keep-alive; < 3.20.4, 2026-11-08.
  - [GHSA-9543](https://github.com/actix/actix-web/security/advisories/GHSA-9543-cj4x-h76q): CRLF inside a quoted
    chunk extension; < 3.21.3, 2026-11-16.
  - [GHSA-9w4r](https://github.com/actix/actix-web/security/advisories/GHSA-9w4r-xc43-v236) / RUSTSEC-2026-0552:
    bare LF in trailers; 2026-11-16.
  - [GHSA-h336](https://github.com/actix/actix-web/security/advisories/GHSA-h336-38jf-xhjx): `Upgrade: websocket`
    shadowed Content-Length (CWE-444); < 3.23.1, 2026-12-17.
  - [GHSA-5278](https://github.com/actix/actix-web/security/advisories/GHSA-5278-v7c3-446q): unread pipelined
    requests; 2026-12-19. **Out of scope:** the dispatcher (host) and memory growth.
  - [GHSA-whjw](https://github.com/actix/actix-web/security/advisories/GHSA-whjw-r68g-gpmf): unbounded chunk
    extensions and trailers; 2026-12-18. **Out of scope:** a resource bound, which round 8 also did not count
    for quinn. GHSA-54pm (keep-alive header timeout) is in the dispatcher and also out of scope.
  - [GHSA-89wv](https://github.com/actix/actix-web/security/advisories/GHSA-89wv-w357-6wpv) (fact-check
    addition): a header name longer than 65,535 bytes panicked on an `unwrap` in `set_headers`
    (`decoder.rs:92` at `0fb89457`); < 3.23.1, 2026-12-17 (run). At the pin the conversion is
    `.map_err(|_| ParseError::Header)?` (`decoder.rs:93-94`, read). In scope, by the rule the fact-check applies to
    every panic below: a panic on untrusted peer input inside the core is in scope, while a panic on host API misuse
    becomes a precondition on the trusted caller and is out of scope. Here a Verus port must prove the `unwrap`
    succeeds. That proof fails at the affected version as long as the trusted contract for
    `HeaderName::from_bytes` admits an error for some input (or states its 65,535-byte limit), so the crash is
    excluded.

  23 advisories exist in all (run). Besides the ten named above (GHSA-54pm included), they concern actix-files (5), actix-router (1), awc (1),
  actix-multipart (1), actix-web's `Readlines` limit (1), decompression limits (2), the auto-h2c detection timeout
  (GHSA-p4cp) and WebSocket frame buffering (GHSA-qxvj) (run; list corrected by the fact-check).
- **First lead.**
  - The known witness first: GHSA-h336 on actix-http 3.23.0. A request with `Upgrade: websocket`,
    `Connection: upgrade` and `Content-Length: N` was framed as an upgrade stream. At the pin, `decoder.rs:233-237`
    now requires `content_length.unwrap_or(0) == 0` (read).
  - Two unconfirmed client-side leads (read, not run) are held back from this public file. They may be security
    issues, and actix's `SECURITY.md` asks that vulnerability details stay confidential until an advisory is
    published.
- **Shape and risks.**
  - Outside auditors are sweeping this code now: 13 actix-http advisories between 2026-11-06 and 2026-12-19 (run).
    Leads will close within days, as with hickory in the network slice, so witness first.
  - The 9 `unsafe` must be replaced and the replacements recorded. Round 9 applies criterion 1 as amended on
    2026-11-03 (`selection.md` §0.1): "a small amount of `unsafe` that can be rewritten as safe code" is acceptable.
    These nine qualify (checked `HeaderValue` construction, initialised header arrays, `put_slice` writes), so
    criterion 1 holds and the verdict stays go.
  - The dispatcher's keep-alive, pipelining and expect/continue decisions are protocol decisions. If it stays host,
    GHSA-5278 and GHSA-54pm fall outside the proof.
- **Activity.** 374 commits since 2026-09-22, 46 on `actix-http/src/h1` (run).
- **Prior verification.** None found (grep; web search: advisories and differential fuzzing work only).
- **Effort.** 3 to 4 weeks with the shared HTTP/1.1 framing spec; 5 if the dispatcher is included.

### 2.2 snow (rank 2, go; backlog)

- **Component and entry points.** `HandshakeState::{write_message, read_message}` (`src/handshakestate.rs:203`, `:296`)
  with checkpoint and restore (`:475-487`); `SymmetricState` (`src/symmetricstate.rs`, checkpoint at `:174-185`);
  `CipherState` (`src/cipherstate.rs`, `validate_nonce` at `:175`); transport states; the pattern table
  (`params/patterns.rs`). That is 1,807 code lines with no `unsafe`, `async`, locks or atomics (run). The crypto
  resolvers (`resolvers/*`, 710 lines) are a trusted library boundary behind `Box<dyn Cipher/Dh/Hash>`.
- **Property and spec source.** [The Noise Protocol Framework, revision 34](https://noiseprotocol.org/noise.html)
  (fetched, run). It says (read): "Reusing a nonce value for n with the same key k for encryption would be
  catastrophic"; "the maximum nonce value is reserved"; and DecryptWithAd: "If an authentication failure occurs in
  DECRYPT() then n is not incremented". The properties:
  1. no (key, nonce) pair is ever used for two encryptions;
  2. tokens are processed in pattern order and the split happens exactly at the end;
  3. a call that returns an error leaves the HandshakeState as it was.

  Property 3 is snow's own API contract, not Noise's: Noise says the HandshakeState "is deleted" after a DECRYPT or
  DH error.
- **Bugs** (run):
  - [GHSA-hxgq](https://github.com/mcginty/snow/security/advisories/GHSA-hxgq-9wwm-g797) / RUSTSEC-2026-0626,
    published 2026-12-01, patched >= 0.10.2 and ^0.9.7. The rollback did not cover the inner CipherState, so a
    retried `write_message` (XX message 3) sent two ciphertexts under the same key and nonce. That leaks
    s_pub ⊕ payload to a passive observer. On the read side a corrupted copy wedged the handshake. Fixed by
    [`1727bba8`](https://github.com/mcginty/snow/commit/1727bba89f9b576d17db102811ad50da51ef6af2) and
    [`12538936`](https://github.com/mcginty/snow/commit/12538936).
  - GHSA-wgf2: remote static key truncated after transport conversion (P-256). **Out of scope** as the properties
    stand (fact-check). Per the advisory, `get_remote_static` sliced by `dh_len` instead of `pub_len` (run); at the
    pin it slices by `pub_len` (`transportstate.rs:45`, `stateless_transportstate.rs:45`, read). None of
    properties 1-3 covers it. It comes into scope only if the abstract transport state includes the remote static
    key.
  - GHSA-5396: malformed key lengths. Out of scope, as the first pass judged and by the panic rule of §2.1: the
    lengths come from the host calling the `Builder` API, not from the peer, so a Verus port turns the unchecked
    `copy_from_slice` at the affected `builder.rs:246` into a precondition on the trusted caller.
  - [GHSA-7g9j](https://github.com/mcginty/snow/security/advisories/GHSA-7g9j-g5jg-3vv3) (2024-01): nonce
    incremented on failed decryption.
  - A Trail of Bits audit was added on 2026-12-01 (`09d3baf3`) (run).
- **First lead.** No open lead at the pin: the checkpoint now covers `rs`, `re`, h, ck, the cipher key and n (read).
  The first witness is GHSA-hxgq on an unmodified affected release, 0.10.0. At tag v0.10.0,
  `src/symmetricstate.rs:149-155` checkpoints and restores only `SymmetricStateData` (`self.inner = checkpoint` at
  `:154`), and `src/handshakestate.rs:210/218` (write) and `:337/345` (read) take and restore that checkpoint (run:
  file at the tag). The fixed `restore` is at `symmetricstate.rs:179-184` at the pin. rust-libp2p's and Lighthouse's
  lockfiles resolve 0.10.0 (run); whether their call patterns ever retry `write_message` was not checked.
  rust-libp2p's `master` head is dated 2026-12-21, after the fix; Lighthouse's default branch is `stable`, whose head
  (2026-11-09) predates the fix release of 2026-12-01 (run, fact-check). polkadot-sdk's 0.9.7 is a patched version.
- **Shape and risks.**
  - The Noise spec's objects (CipherState, SymmetricState, HandshakeState) mirror snow's structs, so the abstract
    spec must be the key schedule and transcript, not those objects.
  - The proof's distinctive value is failure atomicity, which is snow's contract rather than Noise's.
  - The core is small, and the maintainer just closed the visible leads.
- **Prior verification.** None of snow's code (grep; web search). Noise\* ([eprint 2022/607](https://eprint.iacr.org/2022/607))
  verifies C code generated from F\*, not snow; HACL\* can serve as snow's primitive backend (search).
- **Spec reuse.** None. It is a new security-protocol family for the case set.
- **Effort.** 2 to 3 weeks.

### 2.3 MongoDB Rust driver SDAM (rank 3, go)

- **Component and entry points.** `TopologyDescription::update` (`driver/src/sdam/description/topology.rs:417`) and its
  subroutines, `update_rs_from_primary_server` (`:642`) and `record_primary_state` (`:733`). Also
  `ServerDescription` (`description/server.rs`) and server selection (`description/topology/server_selection.rs`)
  (read). Together these are 1,338 code lines with no `async`, locks, atomics or `unsafe`, and 4 `Arc` (run). Host:
  the async topology worker, monitors and SRV polling (`sdam/{topology,monitor,srv_polling,server}.rs`, 1,447 lines,
  36 `async`), plus the connection pool. Sessions, transactions and retryable writes (`client/session*`,
  `client/executor.rs`) are a stretch.
- **Property and spec source.** The [SDAM specification](https://github.com/mongodb/specifications/blob/master/source/server-discovery-and-monitoring/server-discovery-and-monitoring.md)
  (`mongodb/specifications` `49d9ac24`, 2026-12-08, run) gives `updateRSFromPrimary` in pseudo-code. For a server
  with `maxWireVersion >= 17` (MongoDB 6.0+) it orders primaries by the tuple (electionId, setVersion) and marks a
  primary with a smaller tuple stale. The rationale (read): "Server versions 6.0 and beyond MUST order the tuple by
  `electionId` then `setVersion`". Ordering this way "prevents the client from oscillating between the old and new
  primary during a split-brain period, and helps provide read-your-writes consistency with write concern 'majority'
  and read preference 'primary'". The safety property:
  1. the topology's (maxElectionId, maxSetVersion) never decreases in the version-appropriate order;
  2. a server whose tuple is below it is never `RSPrimary` in the description;
  3. a write is only selected onto the description's `RSPrimary`.

  The abstract model is a replica set whose elections produce increasing terms, observed through delayed hello
  replies. It is not the spec's pseudo-code.
- **Bugs.**
  - [RUST-1081](https://jira.mongodb.org/browse/RUST-1081) "SDAM should give priority to electionId over setVersion
    when updating topology" (Bug, opened 2021-10-25, closed as duplicate of RUST-1446 on 2022-10-04) (run).
  - [RUST-1446](https://jira.mongodb.org/browse/RUST-1446) "SDAM should prioritize electionId over setVersion only
    on >=6.0 servers" (Improvement, opened 2022-08-15, closed **Fixed** 2025-07-16, fix version 3.3.0) (run). The fix was
    [PR #1424](https://github.com/mongodb/mongo-rust-driver/pull/1424) "Sync SDAM spec tests". Its only Rust change
    adds two unrelated skips to `src/test/spec/sdam.rs`; the other 181 changed files are spec JSON/YAML and READMEs
    (run).
  - Older, in the description layer:
    - [RUST-2109](https://jira.mongodb.org/browse/RUST-2109): IPv6 servers removed from the topology erroneously,
      fixed in 3.2.0 (2024-12-12) by [PR #1254](https://github.com/mongodb/mongo-rust-driver/pull/1254), which
      changed `src/sdam/description/{server,topology}.rs` and `src/sdam/topology.rs` (run; traced by the
      fact-check). In scope only if the abstract model includes the membership rule of `updateRSFromPrimary`
      (remove hosts the primary does not list), which properties 1-3 do not state.
  - Outside the 1,338-line core or the stated properties:
    - [RUST-1557](https://jira.mongodb.org/browse/RUST-1557): sessions support status not updated when every server
      is unknown; closed "Gone away" (2023-04-17) with no code fix, superseded by RUST-1585 (run). It concerns when
      the client runs server selection to learn session support, which properties 1-3 do not cover (moved here by
      the fact-check).
    - [RUST-571](https://jira.mongodb.org/browse/RUST-571): race between SDAM and SRV polling, fixed (async
      workers).
    - [RUST-1274](https://jira.mongodb.org/browse/RUST-1274): commitTransaction retry, fixed (sessions; stretch).
    - [RUST-2031](https://jira.mongodb.org/browse/RUST-2031): bulk-write retryability, **Backlog** (executor)
      (run).
- **First lead (open at the pin).** `driver/src/sdam/description/topology.rs:655-692` at `fcbb705d` implements only
  the pre-6.0 branch (setVersion checked before electionId); no `maxWireVersion` test appears (read). The same
  comparison is at `topology.rs:660` in tag v3.11.0, the latest release, and at `src/sdam/description/topology.rs:650`
  in v3.3.0 (run). The spec test that would catch this is skipped: `driver/src/sdam/description/topology/test/sdam.rs:257-262`
  lists the keywords "electionId", "election Id" and "ElectionId", citing RUST-1081, and the loop at `:264-273`
  returns early (`:271`) for any test whose description contains one (read). 14 of the 77 `rs/*.yml` spec tests
  carry one of these keywords in their `description` and are skipped (run). A grep of `driver/src` outside tests
  finds no other electionId comparison (run). A Jira search of project RUST for "electionId" finds no open ticket
  for the rule: RUST-1081 (duplicate), RUST-1446 (Fixed) and RUST-2095 (error messages, Fixed 2024) are closed, and
  the one open match, RUST-2068, is about pool events (run, fact-check).
  - **Witness.** Feed the three hello replies of `spec/server-discovery-and-monitoring/rs/electionId_precedence_setVersion.yml`
    to `TopologyDescription::update`: A (setVersion 1, electionId 1), then B (setVersion 2, electionId 1), then A
    (setVersion 1, electionId 2), all with maxWireVersion 17. Traced by hand, not run: the code keeps B as `RSPrimary` and marks A
    stale, leaving maxSetVersion 2 and maxElectionId 1. The spec's expected outcome is A as `RSPrimary`, B
    `Unknown`, maxSetVersion 1 and maxElectionId 2.
  - **Consequence.** The driver can keep routing to the primary of an older election, which is exactly what the
    6.0 rule was written to prevent.
  - **Inputs.** All legal: three well-formed hello replies from a 6.0+ replica set.
- **Shape and risks.**
  - The core is pure and sequential: the worker applies one `ServerDescription` at a time and publishes the result
    through a watch channel (read).
  - The spec is pseudo-code close to the implementation. I apply the rule the coord slice used for tough (its §2.3)
    and that I apply to snow: a step-listed standard is an acceptable source when the abstract spec is a state
    machine of the protocol's world, here replica-set elections observed through delayed replies, not a
    transcription of the steps.
  - Findings would go to MongoDB's Jira, and the policy requires a human to explain them.
  - `TopologyDescription` carries many option fields that must be abstracted.
  - Users: crates.io reverse dependencies include rocket_db_pools and testcontainers-modules (run). No public
    production deployment of the Rust driver was named beyond Prisma's engines, whose `main` head (the lockfile
    that resolves 3.3.0) is dated 2026-09-01 (run, fact-check).
- **Activity.** 95 commits since 2026-09-22, 8 of them on `driver/src/sdam` (run).
- **Prior verification.** None found (grep; web search found only the spec and its YAML conformance tests).
- **Spec reuse.** None of our specs carry over directly. The election-term model is close to our Raft spec's terms,
  so the abstract "newest term wins" lemma could be shared.
- **Effort.** About 3 weeks: 1.3K lines, a small new spec, and a witness that needs no network.

### 2.4 IronRDP dynamic virtual channels (rank 4, conditional: bug story; was go before the fact-check)

- **Component and entry points.**
  - `DrdynvcClient` and `DynamicVirtualChannel` (`crates/ironrdp-dvc/src/client.rs`): Create Request/Response,
    Close, Soft-Sync tunnels, the declined/closed channel memory, and `process_data` at `:741`.
  - `DrdynvcServer` (`server.rs`).
  - Fragment reassembly in `CompleteData` (`complete_data.rs`).

  That is 1,675 code lines, sans-IO, with no `async`, locks, atomics, `Arc` or `unsafe` (run). `pdu.rs` (1,093) is
  the codec. The session, connector and transports are host.
- **Property and spec source.** [MS-RDPEDYC](https://learn.microsoft.com/en-us/openspecs/windows_protocols/ms-rdpedyc/3bd53020-9b64-4c9a-97fc-90a79e7e1e06)
  revision 21.0 (2024-04-23); I confirmed the landing page and revision, but did not read the section text (run). The
  property below is mine, drawn from the PRs and the code's comments, and is still to be checked against the spec
  text:
  1. a channel processor receives exactly the messages its peer sent on that channel instance, in order;
  2. each `DataFirst` total equals the sum of its fragments;
  3. no data is delivered for a channel that is not open, or that belongs to an earlier instance with the same ID;
  4. a Close or decline affects only the channel it names.

  **The spec text, read by the fact-check** (revision 21.0 PDF, 62 pages: §1.3, §3.1 to §3.3 and Appendix A's
  product-behaviour notes):
  - Properties 1 and 2 are stated, with a limit. §3.1.5.2.2: "The DVC manager reassembles the fragmented data and
    passes a complete message to the receiver." §3.1.5.2.3: DYNVC_DATA packets arrive "until the total length of
    the message is received". Order holds only on reliable transports. §3.1.5 says static virtual channels and
    UDP-R are reliable, while UDP-L "MUST NOT transport fragmented data". §3.2.5.3.1 adds the Soft-Sync rule "in
    order to ensure that no data is received out of order".
  - Property 3 has a source in the ChannelId rules:
    - §3.1.1: "The ChannelId is valid until the server or client issues a Closing a DVC PDU … afterwards, the
      ChannelId value can be reused".
    - §3.2.3.2.1: a failed ChannelId may be reused without a Close, so "the client MUST NOT add the failed ChannelId
      into the list of active ChannelIds".
    - §3.3.3.2: the ID "MUST be unique within a static virtual channel session" and SHOULD be reused after a failure
      or a close.
  - Property 4 is stated for the client only. §3.2.5.2: a client that receives a Close for an ID not in its active
    list "MUST ignore the PDU". The spec gives no server rule, as #2804 itself notes.
  - The statement the first lead relied on, "a legal PDU sequence is never treated as a protocol error", is not in
    the text. What the text says about sequencing:
    - §3.1's state list has the server await the Create Response in the "Opening channel state", and only the
      "Create success event" makes the channel "ready to send and receive data".
    - §1.3.3.1: "If the creation is successful, the DVC server manager indicates to the application that the session
      is established and is ready for sending and receiving data."
    - §3.1.5.2.4: "Out-of-sequence packets … MUST terminate the static virtual channel connection." The text does
      not define out of sequence.
    - §3.1.5's "After the server creates a DVC, applications … can initiate sending a message" is the only text that
      could allow earlier data. §3.3.3.2 describes creation as the exchange of both Create PDUs.
    - For the client side, the text says only that the client binds the endpoint and then sends the Create Response
      (§1.3.3.1). Nothing forbids client data before that response, and Appendix A records no Windows behaviour on
      this point.
- **Bugs.** All merged (run):
  - [#2275](https://github.com/Devolutions/IronRDP/pull/2275), 2026-10-29: discard late data and cancelled
    CreateResponses for retired channel IDs; close only the offending channel.
  - [#2341](https://github.com/Devolutions/IronRDP/pull/2341), 2026-11-03: data for a declined channel ended the
    session.
  - [#2642](https://github.com/Devolutions/IronRDP/pull/2642), 2026-12-07: the server treated data that msrdc
    sent before its Create Response as a protocol error and ended the connection (PR text, read; corrected by the
    fact-check from "dropped").
  - [#2804](https://github.com/Devolutions/IronRDP/pull/2804), 2026-12-16: a Close for a Pending channel deleted
    it, so the graphics channel was never created after reconnect.
  - [#2593](https://github.com/Devolutions/IronRDP/pull/2593), 2026-12-18: unbounded reassembly of a declared
    `DataFirst` total. **Out of scope:** a memory bound.

  **Legality of the inputs** (fact-check, against the text above). In the bug criterion (`selection.md` §2) an
  issue counts as evidence only if its input is legal.
  - #2341: GNOME Remote Desktop, the server, sends data before it has the Create Response. That is out of sequence
    under §1.3.3.1 and §3.1, and §3.1.5.2.4 asks for the termination the old code performed. It is an
    interoperability fix, not a violation of properties 1-4.
  - #2642: msrdc, the client, sends data before its own Create Response. The text neither allows nor forbids this,
    so its legality is not established. Microsoft's own client doing it suggests the intended reading allows it.
  - #2804: FreeRDP sends a Close for IDs of its previous connection before the Capabilities Response. The spec has
    no server rule for a Close naming an ID it has not created (the PR says so), and §3.1.3 creates channels only
    after the capability exchange. Its legality is not established either.
  - #2275: data the peer sent before it saw a Close is a legal interleaving. Both sides follow their rules, because
    a client close is unsolicited and unanswered (§3.2.5.2, §3.3.5.2). At 0.8.0 its consequence is a session-ending
    error, not misdelivery: the 0.8.0 server never reuses an ID (`insert_channel`, `server.rs:76-89`, a monotone
    `next_channel_id`), so late data cannot reach a new instance. That error breaks only "never treated as a
    protocol error", and whether §3.1.5.2.4 counts such data as out of sequence is not settled by the text.

  So no fix is shown to break a property the spec states (1-4) on input the spec makes legal. That is the reason for
  the downgrade. The condition is a reading that only the user can adopt: a legal interleaving with a crossing
  Close must never end the session. That is a safety property with a finite bad prefix (`selection.md` §2), drawn
  from §3.2.5.2 and §3.3.5.2.

  Also in the static-channel layer: `b327c18c` and [#2083](https://github.com/Devolutions/IronRDP/pull/2083).
  IronRDP has no published GitHub security advisories (run).
- **First lead.** No open lead found at the pin; reassembly and the TooLarge path read as handled (`complete_data.rs:108-180`,
  `client.rs:137-160`, `:741-760`) (read). Devolutions Gateway's `master` (head 2026-12-18) resolves ironrdp-dvc
  **0.8.0** (2026-07-10), which predates every fix above (run). Teleport's `master` lockfile resolves 0.8.0 too, but
  its head commit is dated 2026-08-25, so it may not be the release line (run). The first witness runs on that
  unmodified release.
  Replay #2341's sequence: GNOME Remote Desktop sends a Create Request for `AUDIO_PLAYBACK_DVC` and then data on it
  before the client's decline arrives. At tag `ironrdp-dvc-v0.8.0`, `crates/ironrdp-dvc/src/client.rs:264` returns
  `pdu_other_err!("access to non existing DVC channel")` for data on an unknown channel ID (run: file at the tag).
  Per the PR text, this ended the session (read). The safety statement it breaks is "a legal server PDU sequence is never treated as
  a protocol error".
  - **Fact-check.** The line and the tag are confirmed (run). The replayed input is out of sequence under MS-RDPEDYC
    §1.3.3.1 and §3.1, and §3.1.5.2.4 requires the termination that `client.rs:264` performs. The witness therefore
    shows the old code conforming to the spec, not violating it, and it does not serve as bug evidence.
  - **A legal-input witness under the condition (fact-check; read, not run).** The client at the same tag has an
    unsolicited `close_channel` (`client.rs:175-178`): it removes the channel and sends a Close. Data the server sent
    before it saw that Close then reaches `client.rs:264` and ends the session. The input is legal, and the named
    users run this side. It is bug evidence only if the case adopts the reading above. The fact-check did not
    identify the later commit that added the client's closed-channel memory.
  - **Server side at the same tag (fact-check observation; read, not run).** `server.rs:306-310` removes the
    channel a client Close names in any state, including Pending. That is #2804's defect on an unmodified release,
    but its input's legality is not established (no server rule in the spec).
  - **Who runs which side.** The named users run the client. Teleport's `rdpclient/src/client.rs` uses
    `DrdynvcClient`, and a search for `DrdynvcServer` in Teleport finds nothing (gh code search, run). Cloudflare's
    product is a browser client (search). Devolutions Gateway's lockfile pulls `ironrdp-server` in through the
    `ironrdp` crate, but which DVC role the Gateway runs was not established (run).
  - **What would lift the condition.** Either the user adopts the crossing-Close reading above, which makes the
    `close_channel` witness and #2275 evidence, or someone finds a witness that breaks property 1, 2, 3 or 4 on
    spec-legal input. Taking "tolerate every observed peer deviation" (#2341, #2642, #2804) as the spec would be
    code-shaped and would weaken criterion 3.
- **Shape and risks.**
  - The code is new and churning: 693 repository commits since 2026-09-22, 26 on `crates/ironrdp-dvc` (run). Pin
    hard.
  - The channel-processor trait objects (`DvcProcessor`) are host callbacks and need contracts.
  - The Soft-Sync tunnel logic adds a multi-transport dimension.
  - The impact flows through Teleport, Cloudflare and Devolutions, not crates.io.
  - The client remembers at most 64 closed or declined channels (`MAX_CLIENT_CLOSED_CHANNELS`, `client.rs:167`),
    so its tolerance of late data is bounded by a local constant that a proof must assume or expose (read,
    fact-check).
- **Prior verification.** None found (grep, web search).
- **Spec reuse.** Generation isolation of reused channel IDs is the same property as the stream isolation in the SCTP
  and QUIC streams specs.
- **Effort.** About 3 weeks.

### 2.5 OpenVMM VMBus server (rank 5, conditional: spec source)

- **Component.** `vm/devices/vmbus/vmbus_server/src/channels.rs`: the channel offer, open, close, revoke and GPADL
  state machine, plus reserved channels, version negotiation and reset. `channels/saved_state.rs` adds servicing
  save and restore. Together they are 4,414 code lines with no `async`, locks, atomics, `Arc` or `unsafe` (run).
  `lib.rs` (1,810, 17 `async`) and `proxyintegration.rs` are host. OpenHCL's `underhill_core` depends on
  `vmbus_server` (run).
- **Property.** A guest-driven message sequence never reaches an `unreachable`, deadlock or inconsistent channel
  state. Every guest request gets exactly the response the protocol requires, in every connection state. A restore
  reproduces the saved state.
- **Spec source (the condition).** No public VMBus protocol specification was found. Only the
  [Linux kernel VMBus documentation](https://docs.kernel.org/6.12/virt/hyperv/vmbus.html) describes the lifecycle,
  and PRs cite "the behavior of Hyper-V vmbus" (read: #5450) (search). A spec would be ours, distilled from Linux
  docs and code, and would risk being code-shaped. The fact-check opened the kernel page. It describes Linux's side
  (offer ordering "must not be assumed", rescind "at any time", matching transaction IDs), does not claim to be a
  specification, cites none, and does not state what the host must send in reply to open, GPADL or close requests.
  The "required response" half of the property therefore has no external source (read). One more web search found no
  public Microsoft VMBus specification (search).
  - **Ruling (fact-check).** Criterion 3 is not met by an external source, but it does not fail outright. The
    10-case plan (`selection.md` §0.1) accepts self-authored abstract models of an external system: kube-runtime's
    API server "is an external contract", and Qdrant's spec is "an abstract cluster-metadata model". A VMBus model
    written from the guest-visible message protocol, with Linux's independent implementation and its documentation
    as a second source, follows that precedent. The §4 drops of rustdesk and atuin for "no spec" are unmeasured
    judgements about undocumented protocols with a single implementation. Conditional stands, not no. The condition
    is a host-response model written from Linux's guest side and Hyper-V behaviour as PRs cite it, not from
    `channels.rs`.
- **Bugs** (run):
  - [#5550](https://github.com/microsoft/openvmm/pull/5550), 2026-12-18: a guest could crash the VMM through an
    `unreachable` panic on a host-to-guest message type.
  - [#5450](https://github.com/microsoft/openvmm/pull/5450), 2026-12-09: GPADL header validation.
  - [#3491](https://github.com/microsoft/openvmm/pull/3491), 2026-05-18: reset deadlock on `Opening` channels.
    **Out of scope:** it depends on host device-task stop order.
  - [#3804](https://github.com/microsoft/openvmm/pull/3804), 2026-06-24: missing CloseReservedChannelResponse
    when disconnected.
  - #3649, an "AI fix" for a save/restore race, was reverted by #3955.
- **First lead.** Re-inject #5550's `unreachable!` and send a host-to-guest message type (for example
  `OfferChannel`) from the guest. At the pin that arm is `channels.rs:3723-3741` and returns
  `ParseError::InvalidMessageType` (run: PR diff; read). No open lead was found, but `channels.rs` still has 20
  `unreachable!`/`panic!` sites and `saved_state.rs` 1 (run). Examples are `:1532`, `:1640`, `:2655` and `:2705`.
  Each is a reachability claim the proof would discharge or refute.
- **Risks.** 9 commits since 2026-09-22 on `vmbus_server` and 631 in the repository (run). The 4.4K lines and the
  save/restore state push the effort to 5 to 6 weeks. The impact is Azure-internal, so performance evaluation needs
  OpenVMM's own test harness.
- **Prior verification.** None found (grep of the sparse clone; web search).

### 2.6 matrix-sdk-crypto (rank 6, no: shape)

- **Measured.** The crate is 28,345 code lines with 531 `async`, 852 `.await`, 123 `Mutex|RwLock`, 45 `Atomic*` and
  318 `Arc` (run).
- **Advisories.** Both in-scope advisories are sender-binding checks inside async decryption paths that read the
  crypto store:
  - RUSTSEC-2025-0041 / CVE-2025-48937: the sender of an encrypted event was not checked against the session owner.
    Fixed in 0.11.1 by `13c1d204` (2025-06-10).
  - RUSTSEC-2026-0159 / CVE-2026-45056: user ID not checked in `sender_device_keys`. Fixed in 0.16.1 by #6553
    (merged 2026-05-08); the check is now `check_sender_device_keys`, `olm/account.rs:1799` (run/read).
- **Shape.** The synchronous SAS verification typestate (`verification/sas/{sas_state,inner_sas,helpers}.rs`, 1,789
  lines; 2,299 / 4,050 with `sas/mod.rs`, which adds 2 `async`) is a cleaner core, but it still has 14 lock and 17
  clock markers, and no advisory falls in it.
- **Prior verification** (fact-check). Searched: formal analyses of the Olm and Megolm protocols exist (ProVerif,
  Ginesin and Nita-Rotaru, arXiv 2408.12743; earlier a paper analysis by Albrecht, Dowling and Jones), but no
  code-level verification of matrix-sdk-crypto was found (search). The local grep of the sparse crate found no
  verifier markers (run).
- **Policy.** The project's AI policy bars AI-generated communication and autonomous-looking contributions.
- **Verdict.** No for now. A narrower "sender attribution" spec over a trusted store contract is possible, but it
  would verify one function, not a protocol core.

## 3. Slice judgements I would revisit

- **snow (round 8 `network.md:542`, not re-examined in round 9).**
  - Round 8 dropped it: "Noise handshakes only, no timers or replay window; Noise\* (S&P 2022) covers the space."
  - Noise\* verifies generated C code, not snow (eprint 2022/607, search). Criterion 7 asks about this code.
  - Since then GHSA-hxgq (2026-12-01) showed key/nonce reuse in exactly the handshake layer, through the rollback
    path a refinement proof with failure atomicity would cover.
  - Two widely deployed lockfiles still resolve the affected 0.10.0 (run).
  - The lack of timers is a size argument, not a criterion failure. Promote it to the backlog (§2.2).
- **lettre, russh, pingora (network slice §3: "async cores or thin layers", first pass, not re-checked).** All three
  gained protocol-logic advisories in 2026:
  - lettre: RUSTSEC-2026-0560 (STARTTLS response injection), -0561 and -0669 (SMTP command injection), -0563
    (misrouted quoted local part).
  - russh: -0492 (handler callbacks for channels the client never opened), -0495 (agent confirm-constraint ignored).
  - pingora: -0033, -0034 (smuggling), -0388 (H2 authority/Host).

  These answer the bug-story criterion, not the shape reason. Round 8 measured russh at 387 `.await` inside packet
  dispatch (prior). I measured lettre (2,290★, MIT; `3d0bf1af`, 2026-12-14) (run). Its SMTP client
  (`src/transport/smtp/client/*`) is 2,398 code lines with 24 `async`. It has a synchronous `SmtpConnection`
  (`connection.rs`, 325 lines, no `async`), but that connection reads and writes the socket inline (`starttls` at
  `:197`, `read_response` at `:368`) and is duplicated by an async twin. There is no sans-IO core to verify, so the
  drop stands. I did not re-check pingora. None of the three is flagged.
- **hyper h1 (network slice rank 5, conditional on shape).** Not misjudged, but actix-http (§2.1) is the same
  refinement with a cleaner boundary: a pure codec, and a dispatcher without `async`. It also has a much larger 2026
  advisory record. If one HTTP/1 server is taken, actix-http is the stronger bug story; hyper has the larger
  downstream.

## 4. Every other name considered

Numbers carry their tags. A reason without a tag is my unmeasured judgement from the project's description or
documentation, not a finding.

**High-download crates (crates.io sweep).**

| Name | Reason |
|---|---|
| zbus (D-Bus) | Highest download count of any protocol crate found (58.29M recent, 793★, MIT) (run). The SASL handshake is 782 code lines, async with inline I/O (22 `async`, 44 `.await`) (run); there is little core beyond it; its only advisory (RUSTSEC-2026-0278, polkit PID reuse) is outside the core |
| rmcp (MCP Rust SDK) | 40.26M recent, 4,262★; Apache-2.0, with MIT for contributions not yet relicensed (read). Request correlation and lifecycle live in `service.rs` (1,903 lines, 26 `async`, 17 atomics, 27 `Arc`) (run); its 4 advisories are HTTP-transport issues (DNS rebinding, SSRF, unbounded caches) (run) |
| tokio-postgres | 36.59M recent, 4,053★ (run). `connection.rs` is a 312-line poll loop, but the protocol flow is spread over async functions (1,842 lines, 71 `async`) (run); a tracker search found no request/response desync report (run); only RUSTSEC-2026-0178 (`DataRow` panic) |
| sqlx-postgres / sqlx-mysql | 71.29M / 67.85M recent (run); not measured; the same async-inline wire handling as tokio-postgres is expected (not checked) |
| cookie_store | 36.41M recent, but 31★ and last push 2026-02-16 (run): fails maintenance |
| cookie | `CookieJar` is a map without a protocol; RUSTSEC-2026-0594 is a nonce-generation issue after fork (run) |
| oauth2, openidconnect, jsonwebtoken, yup-oauth2 | 22.77M / 7.20M / 92.42M / 10.07M recent (run); mostly stateless validation; no stateful core |
| webauthn-rs | 4.75M recent, 733★, MPL-2.0 (run); mostly stateless ceremony validation. The only state is single-use challenges and the signature counter, too thin for a protocol core; not measured |
| deadpool, bb8, r2d2, backon, tower, aws-smithy-runtime, moka, dashmap, flume, async-channel | Pools, retry policies and concurrent containers: multi-writer atomics or locks, and no external spec with a safety property |
| html5ever, quick-xml, httparse | Parsers. html5ever's only correctness statement is equivalence with the WHATWG tokenizer algorithm, so there is no abstract state machine to refine |
| tonic, tokio-tungstenite, hickory-*, quinn*, rustls, h2, hyper, ureq-proto, kube, redis, russh, async-nats | Covered by the slices, the verified cases or the cases in progress elsewhere |
| netlink-proto, igd-next, gix-protocol | Thin request/response layers; no crisp safety property found from their descriptions (not cloned) |
| cargo's resolver | Same family as PubGrub (coord slice, go); not measured |
| salsa | 4.15M recent, 3,082★ (run); multi-threaded incremental computation (rust-analyzer, ty); shape fails |

**Most-starred repositories (top 200).**

| Name | Reason |
|---|---|
| jj (Jujutsu) | 32,973★, jj-lib 294.7K recent (run). Op-log merging is async (`repo.rs`: 58 `async`) (run); the concurrency model is a design note, not a spec; AI_POLICY.md forbids AI in communication (read) |
| rustdesk | 136,637★, AGPL-3.0 (run); its rendezvous and relay protocol has no spec |
| vaultwarden | 72,971★ (run); an API server with no protocol core |
| zed | 97K★ (run); its collaboration CRDT has a convergence property, which is excluded |
| atuin | 33,059★, MIT (run); its sync protocol has no spec; not measured |
| hyperswitch | 47,082★ (run); payment-state machines inside a large async server, with no external abstract spec |
| nautilus_trader | 32,505★, LGPL-3.0 (run); the order state machine could use FIX's order-state matrices, but LGPL is a judgement call; not measured |
| fuel-core, linera-protocol, union | 56,706★ / 31,966★ / 73,680★ (run); blockchain nodes. linera's last push was 2026-09-18 and union's 2026-07-25 (run); fuel-core is in round 7's signals (prior) |
| teleport | 21,214★, AGPL (run); a consumer of IronRDP, counted under §2.4 |
| Coding-agent CLIs (opencode, codex, goose, …), editors, terminals, GUI, game and ML repositories | No protocol core |

**Company orgs.**

| Name | Reason |
|---|---|
| Linux Rust Binder (Android) | 7,772 code lines, 210 `unsafe`, 17 atomics, 110 `Arc` at `64d0b2eb` (run); multi-threaded under kernel locks; GPL-2.0 (read). No (shape); licence a user decision |
| AOSP keystore2 / KeyMint / UWB / Bluetooth Rust | On googlesource, with no stars or crates: not measurable, the same as netstack3 in the network slice. Not cloned |
| Fuchsia wlan-rsn (WPA 4-way handshake) | Not measurable for the same reason; not cloned |
| Windows kernel Rust (win32k) | Closed source |
| meta/akd (WhatsApp key transparency) | 338★, 92.5K recent (run); an authenticated data structure over async storage, with cryptographic properties (append-only proofs); not measured |
| meta/opaque-ke | 656.9K recent (run); a PAKE with cryptographic properties |
| meta/sapling, meta/buck2 (DICE) | Async and concurrent; no spec |
| libsignal (backlog, round 7) | 6,267★, AGPL-3.0 (run). Round 7: SPQR is already verified with hax/F\* and ProVerif (prior). The Double Ratchet session layer was not re-examined; AGPL is a user decision |
| Signal-Calling-Service, ringrtc | AGPL; not measured |
| mozilla/application-services (Firefox Sync), authenticator-rs, glean | 675★ / 320★ (run); GitHub reports no licence for application-services (NOASSERTION, run; file not read); not measured |
| google/OpenSK, tarpc | 3,512★ / 3,772★ (run); no production deployment found for OpenSK (not checked); tarpc has no crisp property |
| aws/clock-bound | 364★ (run); a seqlock over shared memory with `unsafe` |
| aws/http-desync-guardian | A stateless request classifier |
| microsoft/demikernel | 1,245★ (run); a research LibOS TCP stack with no production user found |
| microsoft/litebox, mxc | New isolation projects; no protocol core identified |
| Cloudflare foundations, shellflip, ecdysis | Graceful restart, whose properties are liveness |
| oxidecomputer/steno | 175★ (run); an async saga executor (in `selection.md` earlier, prior) |
| Discord, Dropbox, Netflix, Twitter, LinkedIn, Apple | No open-source Rust protocol core in their top repositories (run) |
| DataDog saluki, libdatadog, glommio | Telemetry pipelines and a runtime |
| NLnetLabs routinator / rpki-rs RTR, krill, cascade | 593★ routinator; rpki 27.2K recent (run). The impact would need deployment sources (operators) that I did not collect; not measured |
| Firezone snownet (backlog, round 7) | firezone 9,226★ (run); sanstun is already in the network slice's list; snownet itself was not re-measured |
| chatmail/core (Delta Chat SecureJoin) | 960★ (run); SecureJoin (countermitm) is a crisp candidate; licence field NOASSERTION (run; file not read); not measured |

**RustSec 2025–2026.**

| Name | Reason |
|---|---|
| wasmtime (74 non-memory advisories, the most of any crate, run) | Compiler and runtime soundness, sandbox escapes and host panics; its few framing advisories (wasi-http content length) are glue over hyper |
| nostr, nostr-relay-pool (8 + 3) | Signature-cache and parsing issues in a client library; not a state machine |
| bsv-rs (6) | Parsing and crypto |
| cggmp21/24, wsts (FROST) | Threshold-signature protocols with cryptographic properties |
| hpke-rs, libcrux-* | Cryptographic |
| negentropy | DoS through allocation; low impact |
| libp2p-rendezvous | DoS limits; small |
| sequoia-openpgp | Parsing and crypto policy |
| connectrpc, thrift, tokio-rate-limit | Resource exhaustion and configuration |
| lettre, russh, pingora | See §3 |

**Earlier-round backlog not re-examined by the slices.**

| Name | Reason |
|---|---|
| Kanidm replication | No replication fix since 2024 (prior) |
| ruma-state-res | A pure function, not a state machine (prior) |
| holo routing | No production users (prior) |
| fe2o3-amqp | Listed in the young-candidates notes (prior); not re-measured |

## 5. Limits

- No witness was run. The MongoDB lead is a trace of the code against the spec's YAML; the two actix-http client leads
  are unconfirmed and held back from this file.
- Downstream use was checked only through default-branch lockfiles (Teleport, Devolutions Gateway, Prisma engines,
  rust-libp2p, Lighthouse, polkadot-sdk, Lemmy). Deployed versions may differ.
- I fetched and read the SDAM spec (`updateRSFromPrimary` and its rationale), Noise revision 34 (the nonce and
  error clauses) and RFC 9112 §6. For MS-RDPEDYC I checked only the landing page and revision. The fact-check
  then read sections 3.1 to 3.3 of revision 21.0, which led to the IronRDP downgrade (§2.4).
- Licences reported as NOASSERTION by GitHub (zbus, rmcp, application-services, chatmail/core) were read for zbus
  (MIT) and rmcp (Apache-2.0 with MIT carry-over) only.
- crates.io downloads include CI; stars are not users.

## Fact-check (2026-12-21)

An independent agent re-measured every claim about the six additions in §1 and §2, and the snow entry of §3. The
other §3 entries and the §4 screens were not re-measured. Nothing upstream was built or run, and nothing was
posted, commented, starred or forked.

**Method.**
- **Clones.** Fresh shallow blobless clones at the six pins listed above, sparse for OpenVMM (`vmbus_server`,
  `vmbus_core`, `openhcl/underhill_core`, `.github`) and matrix-rust-sdk (`crates/matrix-sdk-crypto`). The critic's
  clones were not reused. RustSec advisory-db was cloned sparse at `6fe4086e`.
- **Remote data (run).** `gh api` for stars, `pushed_at`, licence field, 90-day commit counts (since 2026-09-22,
  read from the `Link` header), security advisories, PRs, commits, tags and downstream lockfiles. crates.io for
  `recent_downloads`, versions and reverse dependencies (User-Agent `reflex-survey`). The MongoDB Jira REST API for
  the tickets and one JQL search.
- **Line counts.** My own counter. It masks string, raw-string and char literals; strips line, nested block and doc
  comments; removes every item carrying `#[cfg(test)]` or `#[cfg(all(test, …))]` through its `;` or matching `}`;
  and counts non-blank lines. Multi-line string literals keep their lines. Shape greps run on the same text.
- **Spec texts (read).**
  - Noise revision 34 (HTML).
  - RFC 9112 (text): §6.
  - The SDAM spec at `mongodb/specifications@49d9ac24` (the repository head; the file itself last changed on
    2026-07-23).
  - MS-RDPEDYC revision 21.0 (PDF: §1.3, §3.1 to §3.3, Appendix A).
  - The Linux kernel VMBus page.
- **Prior verification.** Grep of the six clones for Kani, Verus, Creusot, Prusti, hax, Aeneas and Flux markers
  found none (run). GitHub code search over all of OpenVMM found only false positives for "kani" and "verus" ("overuse",
  `RpcServerUseProtseqEpW`, base64 in UEFI templates) (run). The same search over all of matrix-rust-sdk (kani,
  verus, creusot, prusti, aeneas) found nothing (run). One web search per candidate (search).
- **Rolling counters.** Stars and downloads that moved by less than 1% between the critic's measurement and mine are
  kept as written: IronRDP 3,435★ today, and every download figure is up 0.19-0.48%, for example actix-http 14,894,643
  and snow 8,933,449 (run). They are not listed as corrections.

**Corrections.**

| Candidate | Field | Was | Now | How measured |
|---|---|---|---|---|
| IronRDP | verdict | go | conditional (bug story) | MS-RDPEDYC §1.3.3.1, §3.1, §3.2.5.2, §3.3.5.2 and §3.1.5.2.4 (read). #2341's input is out of sequence, and the critic's witness (`client.rs:264` at 0.8.0) performs the termination the spec asks for. #2642's and #2804's legality is not established. #2275's crossing-Close race is legal, but its failure, a session-ending error, is a bug only under a reading of §3.1.5.2.4 that the text does not settle. The condition is that the user adopts that reading |
| IronRDP | spec source | landing page and revision checked; section text not read | §1.3, §3.1 to §3.3 and Appendix A read. Properties 1-2 are stated (§3.1.5.2.2-3), with ordering only on reliable transports (§3.1.5). Property 3 rests on the ChannelId rules (§3.1.1, §3.2.3.2.1, §3.3.3.2). Property 4 is stated for the client only (§3.2.5.2). "A legal PDU sequence is never treated as a protocol error" is not in the text, and the client side of creation-time data is not addressed | PDF of revision 21.0 from the landing page's link, `pdftotext` (run/read) |
| IronRDP | bugs, #2642 summary (§2.4) | "server dropped data sent before the Create Response" | the server treated that data as a protocol error and ended the connection | PR body (read) |
| IronRDP | bugs, in scope | #2275, #2341, #2642, #2804 in scope | #2275 in scope only under the crossing-Close reading (a legal race); #2341 out (out-of-sequence input, and the old behaviour conforms); #2642 and #2804 out until their legality is established | as for the verdict; 0.8.0 `server.rs:76-89` never reuses IDs (read) |
| IronRDP | first lead | #2341 replay on 0.8.0 breaks "a legal server PDU sequence is never treated as a protocol error" | line confirmed, but the replayed input is out of sequence and the old behaviour conforms to §3.1.5.2.4. Added a legal-input witness valid under the condition: at the same tag the client's unsolicited `close_channel` (`client.rs:175-178`) followed by data the server sent before seeing the Close reaches `client.rs:264` and ends the session. Also added a server-side observation: `server.rs:306-310` removes a Pending channel on a client Close (#2804's defect), with legality not established | `gh api …/contents?ref=ironrdp-dvc-v0.8.0` (run), read, not run |
| IronRDP | users (roles) | Teleport, Cloudflare, Devolutions Gateway (role not stated) | Teleport's `rdpclient/src/client.rs` uses `DrdynvcClient` and has no `DrdynvcServer` hit; Cloudflare's is a browser client; the Gateway's DVC role is not established (its lockfile also has `ironrdp-server`) | gh code search, one query each; lockfile dependency graph (run); Cloudflare changelog (search) |
| actix-http | bugs, GHSA-xhj4 | affected < 3.12.0 | affected up to and including 3.12.0 per the text (the range field says < 3.12.0); patched 3.12.1 | advisory API (run) |
| actix-http | bugs | GHSA-89wv not listed | GHSA-89wv (header name over 65,535 bytes panics on an `unwrap` at `decoder.rs:92` in `set_headers`; < 3.23.1; published 2026-12-17) is in scope, since a Verus port must discharge the `unwrap` | advisory API (run); `decoder.rs:93-94` at the pin (read) |
| actix-http | other advisories (§2.1) | "the others concern actix-files, actix-router, awc and decompression" | the 13 others also include actix-multipart, actix-web `Readlines`, the auto-h2c timeout (GHSA-p4cp) and WebSocket frame buffering (GHSA-qxvj) | advisory API, 23 advisories (run) |
| actix-http | component | "dispatcher.rs (1,233 lines)" | 1,233 code lines, 1,859 physical | own counter, `wc -l` (run) |
| actix-http | users | Lemmy depends on actix-web 4.19 | also: Lemmy's `main` `Cargo.lock` resolves actix-http 3.21.0, which predates the fixes for GHSA-9w4r (3.21.1), -54pm (3.21.2), -9543 (3.21.3), -h336 and -89wv (3.23.1), -whjw (3.23.2) and -5278 (3.23.3) | lockfile via `gh api`; advisory ranges (run) |
| actix-http | first lead | one client lead | a second unconfirmed client lead was added; both are held back from this file (§2.1) | read, not run |
| snow | bugs, GHSA-wgf2 in scope | true | false under properties 1-3: per the advisory, `get_remote_static` sliced by `dh_len`, which none of the properties covers | advisory text (run); fixed slicing by `pub_len` at `transportstate.rs:45` at the pin (read) |
| snow | users | rust-libp2p and Lighthouse lockfiles resolve 0.10.0 | confirmed; Lighthouse's default branch is `stable`, head 2026-11-09, before the 2026-12-01 fix; polkadot-sdk's 0.9.7 is patched | `gh api` lockfiles and commits (run) |
| MongoDB | bugs, RUST-1081 | closed as duplicate 2022-10-05 | 2022-10-04 (17:42 UTC) | Jira REST `resolutiondate` (run) |
| MongoDB | bugs, RUST-1446 type (§2.3) | Bug | Improvement | Jira REST `issuetype` (run) |
| MongoDB | bugs, RUST-2109 | "not traced to a file", in scope | traced: fix PR #1254 (merged 2024-12-12) changed `src/sdam/description/{server,topology}.rs` and `src/sdam/topology.rs`. In scope only if the model includes the membership rule | `gh search commits/prs`, PR files (run) |
| MongoDB | bugs, RUST-1557 in scope | true | false: closed "Gone away" (2023-04-17) without a code fix; it concerns when the client runs server selection to learn session support, outside properties 1-3 | Jira REST (run) |
| MongoDB | first lead, skip location | `sdam.rs:257-262` returns early | `:257-262` list the keywords; the loop at `:264-273` returns at `:271` | read |
| MongoDB | users | Prisma's `prisma-engines` resolves 3.3.0 | confirmed; that lockfile is at `main` head `d1b3f377`, dated 2026-09-01 | `gh api` (run) |
| OpenVMM | users | OpenHCL ran on over 1.5M Azure VMs in a month | the figure is from Microsoft's October 2024 announcement; no newer count was found | search |
| OpenVMM | spec source | Linux kernel VMBus documentation describes the lifecycle | it describes Linux's side only, claims no spec status and does not say what the host must reply to open, GPADL or close requests | WebFetch of the page (read) |
| matrix-sdk-crypto | core files | `verification/sas/*` (1,789 / 2,967) | 1,789 / 2,967 is `sas_state.rs`, `inner_sas.rs` and `helpers.rs`; with `mod.rs` the SAS module is 2,299 / 4,050 and has 2 `async` | own counter (run) |
| matrix-sdk-crypto | licence tag | Apache-2.0 (GitHub licence field, run) | Apache-2.0 (LICENSE file and crate `Cargo.toml`, read) | read |
| matrix-sdk-crypto | prior verification | not web-searched | searched: ProVerif and paper analyses of the Olm and Megolm protocols (arXiv 2408.12743; Albrecht, Dowling and Jones), no code-level verification found | search |
| matrix-sdk-crypto | core lines (crate) | 28,345 code; 531 `async`, 852 `.await`, 123 locks, 318 `Arc` | 28,960 code by my counter (same 101 files, 66,680 physical; 2.2% higher), 535 / 857 / 126 / 323; 45 atomics in both. A counter difference; the verdict is unaffected | own counter (run) |

**Verdicts after the check.**
- actix-http go, snow go (backlog), MongoDB SDAM go, IronRDP conditional (bug story; was go), OpenVMM conditional
  (spec source), matrix-sdk-crypto no.
- OpenVMM is confirmed rather than downgraded. Criterion 3 has no external source, but the 10-case plan's
  self-authored models (kube-runtime's API-server contract, Qdrant's cluster-metadata model) are the precedent
  (§2.5).
- Panic-class bugs follow one rule throughout. A panic on untrusted peer input inside the core is in scope
  (actix GHSA-89wv, OpenVMM #5550). A panic on host API misuse is out of scope (snow GHSA-5396).
- The ranking order in §1 is unchanged: IronRDP still ranks above OpenVMM among the conditionals by downloads.

**Confirmed.**
- **Pins and activity (run).** All six pins exist with the dates given. Stars and `pushed_at` match. Commits since
  2026-09-22 match exactly:
  - actix 374, 46 on `actix-http/src/h1`;
  - snow 35, 13 on `src`;
  - MongoDB 95, 8 on `driver/src/sdam`;
  - IronRDP 693, 26 on `crates/ironrdp-dvc`;
  - OpenVMM 631, 9 on `vmbus_server`;
  - matrix 947, 73 on `crates/matrix-sdk-crypto/src`.
- **Downloads and reverse dependencies (run).** Match within drift: actix-http 240, snow 170 and mongodb 451
  reverse dependencies. Every named reverse dependency exists.
- **Licences and AI policies (read).** Licence files and `Cargo.toml` fields agree with §1, and all six licences
  allow publishing a port. Each AI policy was opened and matches its summary:
  - actix: the org CONTRIBUTING and SECURITY.md.
  - MongoDB: CONTRIBUTING lines 32, 43 and 45. The repository also has `AGENTS.md` and `CLAUDE.md`.
  - IronRDP: README :183-186 and `.agents/skills/llm-comment-footer`.
  - OpenVMM: `CONTRIBUTE.MD` has no AI section; `.github` holds `copilot-instructions.md` and `instructions/`.
  - matrix: CONTRIBUTING "AI policy", rules 1-6.
  - snow: none found in README, SECURITY.md or `.github`.
- **Line counts (run).** Equal to the critic's within one line:
  - actix 1,866 / 4,687, and 3,099 / 6,546 with the dispatcher, with 9 `unsafe` (3 in `decoder.rs`, 6 in
    `encoder.rs`, three of them `unsafe fn`);
  - snow 1,807 / 2,643, resolvers 710;
  - MongoDB 1,339 / 1,715, host 1,447 with 36 `async`;
  - IronRDP 1,676 / 2,590, and 2,769 / 3,960 with `pdu.rs`;
  - OpenVMM 4,414 / 5,415, with 20 `unreachable!`/`panic!` in `channels.rs` (including :1532, :1640, :2655, :2705)
    and 1 in `saved_state.rs`. `lib.rs` is 1,810 with 17 `async`.
  - The shape claims (no `async`, locks, atomics or `unsafe` where stated) hold.
- **Advisories, PRs and tickets (run).** Every advisory, PR, commit and ticket linked in §2 exists with the state and
  date given, apart from the corrections above. The RustSec aliases match: RUSTSEC-2026-0446 = GHSA-2q7f, -0552 =
  GHSA-9w4r, -0626 = GHSA-hxgq, RUSTSEC-2025-0041 = GHSA-x958, RUSTSEC-2026-0159 = GHSA-wfq4 (fixed by #6553). The
  "13 actix-http advisories from 2026-11-06 to 2026-12-19" count is exact. Every in-scope actix advisory names
  `decoder.rs` or `chunked.rs` except GHSA-xhj4. That one names no file, but describes the HTTP/1.1 request
  parser's choice between Content-Length and chunked framing, which is `set_headers` and `Request::decode` at the
  pin.
- **actix first lead.**
  - The GHSA-h336 witness holds on 3.23.0: tag `actix-http-v3.23.0` has `else if has_upgrade_websocket` at
    `decoder.rs:232` with no Content-Length test, released 2026-12-13, fixed in 3.23.1 (run/read).
  - At the pin, `decoder.rs:233-237` reads as stated.
- **snow.**
  - The v0.10.0 lines `symmetricstate.rs:149-155` (`self.inner = checkpoint` at :154) and
    `handshakestate.rs:210/218/337/345` are exact, and so are the pin lines `:174-185`, `:179-184`, `:203`, `:296`,
    `:475-487` and `cipherstate.rs:175` (run/read).
  - The restore with `has_key == false` is harmless: encryption and decryption are gated on `inner.has_key`
    (`symmetricstate.rs:123`, `:138`) (read).
  - The three Noise quotations and "the HandshakeState is deleted" are exact (read).
  - Noise\* generates verified C, not snow (search).
  - Commits `1727bba8`, `12538936` and `09d3baf3` are on `main` before the pin (run).
- **MongoDB.**
  - `topology.rs:417`, `:642`, `:655-692` and `:733` are exact; the pre-6.0 comparison is at `topology.rs:660` in
    v3.11.0 and `:650` in v3.3.0 (run).
  - PR #1424's only Rust change adds two pool-test skips (RUST-2068), and its other 181 files are JSON, YAML, MD and
    RST (run).
  - 14 of 77 `rs/*.yml` tests are skipped (run).
  - The witness YAML and the hand trace agree: the code keeps B primary with maxSetVersion 2 and maxElectionId 1;
    the spec expects A with 1 and 2 (read).
  - The spec quotations are exact (read).
- **OpenVMM.** PRs #5550, #5450, #3804 and #3491 are merged on the dates given. #3649 was reverted by #3955. The
  arm at `channels.rs:3723-3741` returns `ParseError::InvalidMessageType`. `underhill_core` depends on
  `vmbus_server` (run/read).
- **matrix-sdk-crypto.** `check_sender_device_keys` is at `olm/account.rs:1799` and `decrypt_to_device_event` at
  `machine/mod.rs:1032`. The fixed versions 0.11.1 (2025-06-10) and 0.16.1 (2026-05-08) are confirmed (run/read).
- **Criterion numbering (read).** §3 says "criterion 7" for prior work. `selection.md` §1 numbers it 8, but the
  round-9 README drops the performance criterion, and the network slice and README both use 7 for prior work. The
  wording follows the round's usage and is not a correction. The round-8 quotation (`round8/network.md:542`) is
  exact.
