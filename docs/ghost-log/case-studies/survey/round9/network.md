# Round 9, Network and security protocols (2026-12-21)

**Scope.** Protocol cores in Rust for transport, HTTP, TLS, VPN, anonymity, time synchronisation, WebRTC and
messaging, ranked for round 9's rule that impact comes first. Excluded by the brief: the verified cases (raft-rs,
OpenRaft, TiKV transactions, smoltcp TCP, libp2p Kademlia, Timely, quinn-proto streams, delta-rs, Qdrant, PQSee,
kube-rs) and the cases in progress elsewhere (iceberg-rust, tungstenite, Materialize persist, Mako, CausalMesh). This
file is the independent fact-check of a first pass; §4 lists every change made to it.

**Method.**
- Nothing upstream was built or run, and no witness was executed. Every lead below was read in the code at the pin.
  Nothing was posted, commented, starred or forked anywhere.
- Measured today (tagged **(run)**): stars, `pushed_at`, licence field and commits since 2026-09-22 on the default
  branch from `gh api repos/…` and `…/commits?since=…` (GitLab API for arti); crates.io `recent_downloads` (last 90
  days) and reverse-dependency totals with User-Agent `reflex-survey`; the state, dates and merge status of every
  issue, PR, commit and advisory linked below; the branch containment of the rustls commits (`compare` API).
- Code facts (tagged **(read)** when taken from source, docs or issue text) come from shallow blobless clones at the
  pins below (sparse for quiche, webrtc-rs/rtc and arti), made fresh for this check; the first pass's clones were not
  reused. Licence files and `Cargo.toml` `license` fields were read at each pin.
- **Line counts** are my own: code lines are the non-blank lines left after removing line, nested block and doc
  comments and every item carrying `#[cfg(test)]` (mod, fn, impl or use, up to its `;` or matching `}`); string and
  char literals are masked first, so comment markers inside strings do not count. Physical lines are `wc -l` of the
  whole file. Separate `*_test.rs`/`test/` files are excluded where named. Shape greps (`unsafe`, `async`, `.await`,
  `Mutex|RwLock`, `Atomic*`, `Arc`, `Instant::now`, `.lock()`) run on the same masked, test-stripped text, so hits
  in comments do not count. The first pass used a different counter; the two agree within 1.5% except where the file
  set differs (noted).
- Spec sources fetched today. Clauses quoted below were read in the text: RFC 8446 §4.2.8 and RFC 9846 §4.3.8,
  RFC 9112 §6.3, RFC 9001 §4.6.2, RFC 5905 §7.4, RFC 8915 §5.7, WireGuard paper §5.4.6 and the Reject-After-Messages
  rule, tor-spec flow control (stream window) and proposal 289's header. Only section headings were checked for RFC
  9113 §5.1/§5.2/§6.9, RFC 9260 §6.2.1 and RFC 6525 §5.2.2. RFC 9000 and RFC 3758 were downloaded but not read; RFC
  6479, RFC 8831 and proposal 324 were not fetched.
- Prior verification: grep of every clone for Kani, Verus, Creusot, Prusti, hax, Aeneas and Flux markers (none
  found), and one web search per candidate (rustls, h2/hyper, ureq-proto, GotaTun/boringtun, quiche, arti, ntpd-rs,
  sctp-proto). The OwlC paper (USENIX Security 2025) was downloaded and read for its WireGuard scope; its artifact
  was not read. Facts taken from web-search summaries rather than opened pages are tagged **(search)**.
- **(prior)** marks a fact carried over from round 7 or 8 without re-checking; **(first pass)** marks a first-pass
  fact I did not re-measure.

**Pinned commits (measured 2026-12-21).**

| Repository | Commit | Date (UTC) | Note |
|---|---|---|---|
| rustls/rustls `rel-0.23` | `7c2540f35a6dd9e1ef08f3e89da58537a3747e6f` | 2026-12-14 | 0.23.49, latest stable; still the branch head today (run) |
| rustls/rustls `main` | `b99155a4332a0fe7da78661da8b1c1a18d4130bb` | 2026-12-20 | 0.24.0-dev.4, for comparison and policy files |
| hyperium/h2 | `39a3c7c3fc511db2a402f9c93a4b1877c3cf8933` | 2026-12-14 | master head; after 0.4.21 |
| algesten/ureq-proto | `057355afe496147a3132137199b001d640d132ce` | 2026-12-19 | main head; after 0.7.2 |
| mullvad/gotatun | `5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee` | 2026-12-08 | release 0.11.0 (gotatun-noise 0.1.0) |
| cloudflare/boringtun | `6dcc889a95ad82400932f785d874421d70308195` | 2026-06-15 | master head |
| hyperium/hyper | `2a6eef70dfab92c47225e7ed66a22800de2b9ee0` | 2026-12-15 | after v1.13.1 |
| cloudflare/quiche | `39247d722b59b470723cc4dad51ed2bad9f63d46` | 2026-12-18 | release 0.30.2 |
| tpo/core/arti (GitLab) | `02a2bccb71457d19ddcc9c973badcac5598fd492` | 2026-12-17 | main head; tor-proto 0.49.0 |
| trifectatechfoundation/statime (ntpd-rs) | `46ec9bb4d5b6cb24f814f5543d85b9138afb4cba` | 2026-06-12 | tag v1.9.0, latest stable; main is `c2687200` (2.0.0-alpha.20261204) |
| algesten/sctp-proto | `6f2df1bbf5629fa6b46592dfaa1ba79388a61b4c` | 2026-12-18 | main head; after 0.11.0 |
| webrtc-rs/rtc | `321f5ac37019f4fc134645cb02d8d68e2b221d67` | 2026-12-21 04:40 | master head (2026-12-20 in the committer's zone) |
| bytebeamio/rumqtt | `e886a788935d1b78a666b45124b9036cd6d14002` | 2026-05-01 | head; not re-measured beyond activity |

## 1. Ranked table

Ordered by verdict, then by impact. Downloads are crates.io `recent_downloads` (90 days) (run); they include CI
and are not users.

| # | Candidate | Component | Impact | Core lines (code / physical) | License | AI policy | Bug evidence | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | **rustls TLS 1.3 client handshake** (`rel-0.23`) | `client/{hs,tls13}.rs`, `common_state.rs`, `tls13/key_schedule.rs`, `msgs/deframer/*`, `hash_hs.rs`, `check.rs` | 7,955★; rustls 358.8M recent, 7,758 reverse deps; tokio-rustls 305.0M (run) | 4,752 / 6,919 (run) | Apache-2.0 OR ISC OR MIT (read) | `main` CONTRIBUTING "AI policy": AI coding allowed; issues, PR bodies and replies in the author's own words; SECURITY.md:70 requires AI disclosure (read) | [GHSA-2mjx](https://github.com/rustls/rustls/security/advisories/GHSA-2mjx-qc3c-rqvc) (RUSTSEC-2026-0285), [GHSA-vp88](https://github.com/rustls/rustls/security/advisories/GHSA-vp88-798v-h67f), [GHSA-w44r](https://github.com/rustls/rustls/security/advisories/GHSA-w44r-93j7-qv28); open on 0.23.49: HRR-with-cookie group check, fixed only on `main` by [`0d7f9b32`](https://github.com/rustls/rustls/commit/0d7f9b32) | **go** |
| 2 | **h2 streams and flow control** | `src/proto/streams/*` (11 files) | 1,562★; h2 278.6M recent, 459 reverse deps; under hyper (363.3M) and tonic (133.8M) (run) | 5,110 / 7,602 (run) | MIT (read) | hyperium [AI_POLICY.md](https://github.com/hyperium/hyper/blob/master/docs/AI_POLICY.md): all text for humans written by humans; no AI commit authors; no LLM reviews; enforced by an org PR-template check (read) | [#977](https://github.com/hyperium/h2/pull/977), [#968](https://github.com/hyperium/h2/pull/968), [#1011](https://github.com/hyperium/h2/pull/1011), [#1037](https://github.com/hyperium/h2/pull/1037) (2026-10 to 12); no open in-scope report; release-mode window assert as a conjecture | **go** |
| 3 | **ureq-proto HTTP/1.1 client** | `src/client/*`, `body.rs`, `chunk.rs`, `parser.rs`, `util.rs`, `ext.rs` | ureq-proto 83.7M recent (ureq 3.6.0 depends on it); ureq 114.0M, 2,250★, 6,132 reverse deps (all versions); wasm-bindgen-cli 0.2.130 requires `ureq ^3` (run) | 2,284 / 5,350 (run) | MIT OR Apache-2.0 (read) | none found (read) | fix wave [`b00dfc02`](https://github.com/algesten/ureq-proto/commit/b00dfc02), [#56](https://github.com/algesten/ureq-proto/pull/56), [#58](https://github.com/algesten/ureq-proto/pull/58), [#62](https://github.com/algesten/ureq-proto/pull/62) (2026-10 to 12); one lead held back (see First lead) | **go** |
| 4 | **GotaTun WireGuard session layer** (`gotatun-noise`), boringtun as unfixed upstream | `gotatun-noise/src/{lib,handshake,session,timers,index_table,psk,errors}.rs` | 1,430★; gotatun 1.29M recent; in the Mullvad VPN app (mullvadvpn-app `Cargo.lock` at `08618b44` pins 0.11.0, run; replaced wireguard-go on Android in 2025.10, search: Mullvad blog); boringtun 7,303★, 1.67M (run) | 1,704 / 3,573 (run) | MPL-2.0 for contributions after 2026-03-05, BSD-3-Clause for earlier ones (read) | CONTRIBUTING "AI-assisted contributions": a human must stand behind every PR, issue and advisory (read) | GotaTun [`f20a1a3a`](https://github.com/mullvad/gotatun/commit/f20a1a3a) (32-bit counter wrap, nonce reuse), [`e4360e78`](https://github.com/mullvad/gotatun/commit/e4360e78) (Reject-After-Messages), [`edc0c7b8`](https://github.com/mullvad/gotatun/commit/edc0c7b8) (TAI64N label); open upstream PR [boringtun#478](https://github.com/cloudflare/boringtun/pull/478) | **go** (upgraded) |
| 5 | **hyper HTTP/1 connection state and framing** | `src/proto/h1/{conn,role,decode,encode}.rs` (`io.rs`, `dispatch.rs` host) | 16,566★; hyper 363.3M recent, 6,756 reverse deps (run) | 3,270 / 7,285; 4,435 / 9,340 with io and dispatch; 4,534 / 9,465 adding `h1/mod.rs` (run) | MIT (read) | same hyperium AI policy (read) | 14 `fix(http1)` commits since 2026-08-01, e.g. [#4264](https://github.com/hyperium/hyper/pull/4264), [#4270](https://github.com/hyperium/hyper/pull/4270), [#4201](https://github.com/hyperium/hyper/pull/4201), [#4223](https://github.com/hyperium/hyper/pull/4223) (run) | **conditional** (shape) |
| 6 | **quiche streams and flow control** | `stream/{mod,recv_buf,send_buf}.rs`, `flowcontrol.rs`, `ranges.rs`, stream arms in `lib.rs` | 12,929★; quiche 645.8K + tokio-quiche 348.0K recent (run); Cloudflare edge, Android DoH3, curl (prior) | 1,680 / 6,626 + arms in `lib.rs` (5,133 / 9,919) (run) | BSD-2-Clause (read) | no restrictive policy: `AGENTS.md` is a coding-agent style guide; cloudflare/.github CONTRIBUTING has no AI section (read) | open [#2676](https://github.com/cloudflare/quiche/issues/2676) (RFC 9001 §4.6.2 MUST), fixed [`e4966ce5`](https://github.com/cloudflare/quiche/commit/e4966ce5), [#2800](https://github.com/cloudflare/quiche/issues/2800) | **conditional** (shape/port) |
| 7 | **ntpd-rs client source and selection** (v1.9.0) | `ntp-proto/src/{source,system,time_types,cookiestash,identifiers}.rs`, `algorithm/` | 1,179★; ntp-proto 51.0K recent (run); Let's Encrypt (first pass); Ubuntu plans it as default in 27.04 (search: Phoronix, Ubuntu Discourse) | 2,976 / 7,555 without `kalman/{config,matrix}.rs`; 3,254 / 8,037 with them (run) | Apache-2.0 OR MIT (read) | CONTRIBUTING "Use of generative artificial intelligence": heavy-AI ("vibe coding") contributions dismissed (read) | fixed [#1867](https://github.com/trifectatechfoundation/statime/issues/1867) (KoD DENY resend loop), [GHSA-v83q](https://github.com/trifectatechfoundation/statime/security/advisories/GHSA-v83q-83hj-rw38) (cookie-size crash); no open in-scope bug | **conditional** (bug story) |
| 8 | **arti tor-proto flow control** | `congestion*.rs`, `stream/flow_ctrl/*`, `streammap*.rs`, `client/reactor/circuit/circhop.rs` | GitLab: 10 stars, 224 forks; tor-proto 422.0K, arti-client 413.0K recent (run) | 2,152 / 4,778 (run) | MIT OR Apache-2.0 (read) | none found in arti (read); C tor has `doc/HACKING/AgentPlanningWorkflow.md` (read) | open [#2100](https://gitlab.torproject.org/tpo/core/arti/-/issues/2100), [#230](https://gitlab.torproject.org/tpo/core/arti/-/issues/230), [#2670](https://gitlab.torproject.org/tpo/core/arti/-/issues/2670); fixed #2505, #2195 (run) | **conditional** (shape) |
| 9 | **sctp-proto** (WebRTC data channels) | `src/association/*`, `src/queue/*` | 11★; sctp-proto 2.14M, str0m 2.01M, rtc-sctp 2.65M, webrtc 4.66M recent (run) | 5,558 / 7,480 (run) | MIT OR Apache-2.0 (read) | none found (read) | [`5314934e`](https://github.com/algesten/sctp-proto/commit/5314934e), [`cb711a7f`](https://github.com/algesten/sctp-proto/commit/cb711a7f), [`7064c14e`](https://github.com/algesten/sctp-proto/commit/7064c14e), [#30](https://github.com/algesten/sctp-proto/pull/30); SACK half-apply lead (read) | **conditional** (impact) |
| 10 | rumqttc client state | `rumqttc/src/{state,v5/state}.rs` | 2,209★; rumqttc 3.13M recent (run) | not re-counted | Apache-2.0 (run) | not re-checked | open #1057, #1060, #1056 (first pass) | **no** (0 commits in 90 days, run) |
| 11 | Fuchsia netstack3 TCP | `core/tcp/src/*` | not measurable (no stars, no crate) | not re-counted | BSD-2-Clause (first pass) | not re-checked | fxrev 1640034, 1249108 (prior) | **no** (not re-checked) |

## 2. Go and conditional candidates

### 2.1 rustls TLS 1.3 client handshake, `rel-0.23` (rank 1, go)

- **Component and entry points.** `client/hs.rs` (`ExpectServerHello` :48, `ExpectServerHelloOrHelloRetryRequest`
  :64, `handle_hello_retry_request` :838), `client/tls13.rs` (`ExpectEncryptedExtensions` :549 to `ExpectTraffic`
  :1573, `handle_key_update` :1650), `common_state.rs` (record-layer epochs and the send and receive paths),
  `tls13/key_schedule.rs`, `msgs/deframer/{mod,buffers,handshake}.rs`, `hash_hs.rs`, `check.rs` (read). The crypto
  provider, the certificate verifier, the codec, `conn.rs` and `conn/unbuffered.rs` are host. `rel-0.23` is what
  ships: crates.io `max_stable_version` is 0.23.49 (run).
- **Property and spec source.** Each handshake message is accepted only in the right state and epoch (RFC 8446 App. A
  and §5.1); negotiated parameters are among those offered; application data only after authenticating the intended
  name (ECH); no record encrypted past the AEAD confidentiality limit. Source: [RFC 8446](https://www.rfc-editor.org/rfc/rfc8446)
  and [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846) (July 2026, obsoletes 8446) (read). The HRR rule the lead
  rests on is RFC 9846 §4.3.8 (RFC 8446 §4.2.8): the client "MUST verify that … (2) the selected_group field does not
  correspond to a group which was provided in the "key_share" extension … If either of these checks fails, then the
  client MUST abort the handshake with an "illegal_parameter" alert" (read). The rule is unconditional.
- **Bugs.**
  - [GHSA-2mjx-qc3c-rqvc](https://github.com/rustls/rustls/security/advisories/GHSA-2mjx-qc3c-rqvc) = RUSTSEC-2026-0285
    (published 2026-09-14, patched 0.23.45): handshake messages accepted across encryption-level boundaries (run).
  - [GHSA-vp88-798v-h67f](https://github.com/rustls/rustls/security/advisories/GHSA-vp88-798v-h67f) (2026-10-14): ECH
    rejection exposed buffered application data. The advisory's patched-versions field is empty (run); round 8
    recorded the fix as 0.23.46 (prior).
  - [GHSA-w44r-93j7-qv28](https://github.com/rustls/rustls/security/advisories/GHSA-w44r-93j7-qv28) (2026-10-14,
    patched ≥ 0.23.46): an unauthenticated ServerHello poisons the per-name key-exchange record (run).
  - [`0d7f9b32`](https://github.com/rustls/rustls/commit/0d7f9b32) (main, 2026-11-06): reject an HRR naming an offered
    group whatever the cookie. `compare` shows it on `main` and not on `rel-0.23` (run).
  - [`1783110b`](https://github.com/rustls/rustls/commit/1783110b) (main, 2026-10-28): reject a ServerHello key share
    for a group not offered. `rel-0.23` has its own check: `KeyShares::take` (`client/tls13.rs:356-370`) fails with
    `WrongGroupForKeyShare` at `:111-118` (read). Not compared in detail.
  - [`ee887fee`](https://github.com/rustls/rustls/commit/ee887fee) (`rel-0.23`, 2026-12-02): TLS 1.2 writes past the
    confidentiality limit were reported as sent. Out of scope (TLS 1.2, write API) (run).
- **First lead.** `rustls/src/client/hs.rs:856-869` at `7c2540f3`: the offered-group check runs only under
  `if let (None, Some(req_group)) = (&hrr.cookie, hrr.key_share)`, so an HRR that carries a cookie and names a group
  the client already sent a share for is accepted (read). `0d7f9b32`'s message says the same and that BoringSSL and Go
  reject it (run). A conformance departure with a malicious server, low severity; it would be reported as "fixed on
  main, not backported".
- **Shape and risks.** `#![forbid(unsafe_code, unused_must_use)]` at `lib.rs:336`; no `async`, locks or atomics in
  the closure; 17 `Arc` (configs, providers); states are `Box<dyn State<…>>` (`client/hs.rs:44`,
  `common_state.rs:203`), to become an enum in the port (read). Risks: outside reviewers close leads within weeks
  (round 8 §6, prior); `main` is a 0.24 rework and `rel-0.23` takes backports (75 commits since 2026-09-22, 42 since
  2026-10-27, run); multi-key-share code (`9b810491`, `ec630f65`, 2026-12-11) keeps moving; any report must be in the
  reporter's own words and disclose AI assistance.
- **Prior verification.** No public code-level proof of the rustls handshake found (grep, web search). Adjacent:
  [Verdict](https://www.usenix.org/conference/usenixsecurity25/presentation/lin-zhengyao) (USENIX Security 2025)
  verified an X.509 validator in Verus and integrated it into rustls (107 lines of glue); the certificate verifier is
  host in our cut, so it does not overlap. Bertie (Cryspen) is a separate TLS 1.3 library.
- **Effort.** 5 to 6 weeks: 4.75K lines, `dyn State` to enum, epoch and transcript ghost state, crypto as an oracle.
  New TLS 1.3 handshake spec; no existing spec carries over.

### 2.2 h2 streams and flow control (rank 2, go)

- **Component and entry points.** `src/proto/streams/{streams,recv,send,prioritize,flow_control,state,store,stream,counts,buffer,mod}.rs`.
  Entry points in `streams.rs`: `poll_complete` :189, `apply_remote_settings` :236, `send_request` :265,
  `recv_headers` :392, `recv_data` :398, `recv_reset` :403, `recv_go_away` :415, `recv_window_update` :424,
  `recv_push_promise` :430, `recv_eof` :435, and the stream handles' `send_data` :1208 (read). Codec, HPACK and
  `proto/connection.rs` are host.
- **Property and spec source.** RFC 9113 §5.1 stream states (no frame accepted or sent in a state that forbids it; a
  closed stream id never reopens); §5.2/§6.9 windows conserved (assigned + in flight + available = target; released
  capacity credited once; never send past the peer's window); a received END_STREAM is delivered whatever closes the
  connection. [RFC 9113](https://www.rfc-editor.org/rfc/rfc9113) (read). The credit half can share the quinn-proto
  QUIC spec (round 8 §2, prior).
- **Bugs.** All merged (run): [#977](https://github.com/hyperium/h2/pull/977) END_STREAM lost on GOAWAY/EOF
  (2026-10-09); [#968](https://github.com/hyperium/h2/pull/968) reserved push streams not counted (2026-10-05);
  [#1011](https://github.com/hyperium/h2/pull/1011) reset-stream cap (2026-11-24); [#1037](https://github.com/hyperium/h2/pull/1037)
  queued PUSH_PROMISEs after GOAWAY (2026-12-14). [#1002](https://github.com/hyperium/h2/pull/1002) (2026-11-10) is a
  stall, so liveness. Open [#878](https://github.com/hyperium/h2/issues/878) (2026-02-25): the debug assertion it
  reports is gone at the pin; `prioritize.rs:445-448` now returns early for reset or closed streams, most likely from
  [#893](https://github.com/hyperium/h2/pull/893) (2026-04-28, "avoid capacity leak or panic when a stream is
  cancelled") (read). Open [#964](https://github.com/hyperium/h2/issues/964) (2026-10-03) is probably addressed by
  [#1014](https://github.com/hyperium/h2/pull/1014) (2026-11-24) (not verified).
  [GHSA-q83h-524g-xf6h](https://github.com/hyperium/hyper/security/advisories/GHSA-q83h-524g-xf6h) (2026-08-17, low)
  is a resource bound, out of scope (run).
- **First lead.** A conjecture, held back in its details from this public file: a release-mode assertion in the
  flow-control code that the conservation proof either discharges or turns into a crash input. No open in-scope
  report survives at the pin.
- **Shape and risks.** No threads, `unsafe`, atomics or `async fn`; `poll_*`/`Waker` signatures. Two mutexes, not one:
  `Arc<Mutex<Inner>>` (`streams.rs:25`) and the send buffer's `Mutex<Buffer<Frame<B>>>` (`streams.rs:111`), taken
  nested in the order Inner then send buffer (e.g. `:241`/`:244`, `:284`/`:287`); 77 `.lock()` calls in `streams.rs`
  (run). Round 8 noted the second lock too (prior). `poll_complete` takes `Inner` twice around an unlocked
  `dst.flush` (`streams.rs:201-228`, #918), so it is two actions (read). User stream handles on other threads enter
  through the same `Inner` lock, so each transition runs under one lock. Risks: size at the raft-rs high end; slab
  `Store` with `Ptr` handles and key-linked queues; 25 commits in 90 days (run); findings must be written by a human
  under hyperium's policy (the h2 head commit itself is "CI can now comment on LLM-descriptioned PRs", run).
- **Prior verification.** None found (grep, web search); h2spec and cargo-fuzz targets only (read).
- **Effort.** 5 to 7 weeks: 5.1K lines, the slab store and queues, two lock sections in `poll_complete`.

### 2.3 ureq-proto HTTP/1.1 client (rank 3, go)

- **Component and entry points.** The typestate `Call<State>` in `src/client/{mod,prepare,sendreq,sendbody,await100,recvresp,recvbody,redirect,amended,rawheaders}.rs`
  with `body.rs`, `chunk.rs` (`Dechunker`), `parser.rs`, `util.rs`, `ext.rs` (read). The `ureq` crate (I/O, pool, TLS) is host. `#![forbid(unsafe_code)]` at `lib.rs:23`.
- **Property and spec source.** Body bytes handed to the caller are exactly the current response's body under RFC 9112
  §6.3, in order and within message boundaries; a 1xx is never taken as final; a connection is reported reusable only
  when framing and Connection tokens allow it. [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) §6.3 (read).
- **Bugs.** [`b00dfc02`](https://github.com/algesten/ureq-proto/commit/b00dfc02) "Fix HTTP connection reuse
  decisions" (2026-10-30; release 0.7.0 per first pass); [#56](https://github.com/algesten/ureq-proto/pull/56)
  HTTP/1.0 framing (merged 2026-11-07); [#58](https://github.com/algesten/ureq-proto/pull/58) Connection close tokens
  (merged 2026-11-07); issue [#59](https://github.com/algesten/ureq-proto/issues/59) (100 Continue with header fields
  rejected, and in `Await100` taken as final; opened 2026-11-18, closed 2026-12-02 by
  [#62](https://github.com/algesten/ureq-proto/pull/62)); open [#63](https://github.com/algesten/ureq-proto/pull/63)
  (since 2026-11-24; bounds chunk framing work, strips an ignored Content-Length when chunked is selected; touches
  `chunk.rs` and `recvresp.rs`). Issue [#9](https://github.com/algesten/ureq-proto/issues/9) (partial redirect lost
  Set-Cookie) was closed on 2025-01-27; PR #10 was closed unmerged, and the fixing commit was not identified (run).
- **First lead.** Held back from this public file: an unconfirmed lead in the client's response framing that
  may be a security issue (read, not run). A tracker search found no report of it (run).
- **Shape and risks.** No `async`, locks, atomics, `Arc` or clock reads (run). Risks: the proof's value lies in
  coupling outputs across read calls and chunk boundaries; the maintainer lands framing fixes within days, so the lead
  may close; `allow_partial_redirect` needs its own contract; impact is through ureq (18★ for ureq-proto). Dependent
  kinds checked today: wasm-bindgen-cli 0.2.130 normal `^3`, sentry 0.49.6 optional, azure_core 1.1.0 and
  cargo-deny 0.22.3 dev only (run); bevy_asset, ort-sys, maturin, nextest-runner and hf-hub (first pass). No named
  production deployment found.
- **Prior verification.** None found (grep, web search).
- **Effort.** 3 to 4 weeks: 2.3K lines; a new HTTP/1.1 framing spec that hyper's h1 could also refine.

### 2.4 GotaTun WireGuard session layer (rank 4, go; upgraded from conditional)

- **Component and entry points.** `gotatun-noise` (split out by `43fc1375`, 2026-12-04, run): `lib.rs` `Tunn`
  (`handle_outgoing_packet` :220, `encapsulate_with_session` :253, `handle_incoming_packet` :273,
  `decapsulate_with_session` :396, `format_handshake_initiation` :429), `handshake.rs`, `session.rs`
  (`ReceivingKeyCounterValidator`), `timers.rs` (`update_timers` :312), `index_table.rs`, `psk.rs`, `errors.rs`
  (read). Device, UDP/TUN, DAITA, the rate limiter and `sleepyinstant` are host. Second refinement:
  `boringtun/src/noise/{mod,handshake,session,timers}.rs` at `6dcc889a` (1,541 / 2,398) (run).
- **Property and spec source.** A receive counter is accepted at most once (sliding window) and never at or above
  Reject-After-Messages; the send counter strictly increases and stays below it; TAI64N timestamps strictly increase
  per peer; the responder sends transport data only after key confirmation; receiver indices are unique. Source: the
  [WireGuard paper](https://www.wireguard.com/papers/wireguard.pdf) (§5.4.6 sliding window, "After
  Reject-After-Messages transport data messages … WireGuard will refuse to send or receive any more transport data")
  (read); the paper cites [RFC 6479](https://www.rfc-editor.org/rfc/rfc6479) for the window (not fetched). The timestamp encoding must be fixed as libtai's
  `2^62 + 10 + t`, the kernel's and wireguard-go's convention.
- **Why the verdict is now go.** The first pass held criterion 7 open because of OwlC. The OwlC paper (§9.2) says the
  verified routines are "the security-critical 'core protocol' containing the cryptographic computations for the
  handshake and transport routines"; they were linked into wireguard-rs and wireguard-go (not boringtun or GotaTun),
  leaving "the packet demultiplexer, timers for rekeying, and UDP network interface" unverified, and the authors "do
  not yet verify … that messages may only be received once" (read). Criterion 7 asks about this code: OwlC verified
  its own generated routines, not GotaTun or boringtun, so it holds as written. For novelty, the paper puts the
  receive-once (replay window) property, the demultiplexer and the rekey timers outside its theorem; OwlC's transport
  routines do use counter-based nonces and "mutable counters for stateful AEAD" (read), so counter handling inside the
  transport routine overlaps and must not be claimed as new. Our theorem is stated over the replay window, session
  rotation, timers and the index table. Round 8 §1.4 reached the same reading of OwlC (prior). The OwlC artifact was
  not read.
- **Bugs.** In GotaTun, all fixed (run): [`f20a1a3a`](https://github.com/mullvad/gotatun/commit/f20a1a3a)
  (2026-02-27): on 32-bit targets the `AtomicUsize` send counter wrapped at 2^32, reusing ChaCha20-Poly1305 nonces
  (the commit says ~35M packets/s would be needed within one 120 s key); [`e4360e78`](https://github.com/mullvad/gotatun/commit/e4360e78)
  (2026-06-17): Reject-After-Messages enforced; [`edc0c7b8`](https://github.com/mullvad/gotatun/commit/edc0c7b8)
  (2026-11-09): timestamps used `2^62 + 37 + t`, 27 s ahead, so a responder rejected kernel or wireguard-go
  initiations as replays. Open: GotaTun PR [#142](https://github.com/mullvad/gotatun/pull/142) (since 2026-06-10,
  reject all-zero DH results; hardening, outside the paper's state machine); boringtun PR
  [#478](https://github.com/cloudflare/boringtun/pull/478) (open since 2026-05-07); boringtun issue
  [#495](https://github.com/cloudflare/boringtun/issues/495) (open, "one-way deaf"; the symptom is liveness and it is
  not root-caused). [GHSA-m2rr](https://github.com/mullvad/gotatun/security/advisories/GHSA-m2rr-7rr7-vmp7)
  (2026-10-15) is a rate-limiter DoS, host.
- **First lead.** On unmodified boringtun at `6dcc889a`, `boringtun/src/noise/session.rs:196-201`:
  `format_packet_data` takes `sending_key_counter.fetch_add(1)` with no Reject-After-Messages bound (the constant does
  not occur in `noise/`) (read). A real execution needs 2^64 − 2^13 packets, so the witness is a test that sets the
  counter, as GotaTun's own test does (`session.rs:221`). GotaTun at the pin bounds it (`session.rs:236`, `:296`).
  No open in-scope lead on GotaTun itself.
- **Shape and risks.** `#![forbid(unsafe_code)]` (`lib.rs:17`); not `no_std` (`extern crate alloc` only; `std::sync::Mutex`,
  `parking_lot`, `nix`) (read). `Tunn` methods take `&mut self`, and each `Tunn` sits in a per-peer
  `Arc<tokio::sync::Mutex<PeerState>>` (`gotatun/src/device/mod.rs:137`), so one writer under a lock. `Session` keeps
  a vestigial `AtomicU64` send counter and a `parking_lot::Mutex` replay window (`session.rs:40-41`), replaceable by
  plain fields. `IndexTable` is a device-wide `Arc<Mutex<(Rng, HashSet<u32>)>>` (`index_table.rs:25`,
  `device/mod.rs:140`) shared by all peers: an index allocator, a mechanism with a uniqueness contract. 7 clock reads
  to pass in (run). Risks: novelty must be argued against OwlC; boringtun shares the lineage, so it is not an
  independent second refinement; timer and keepalive rules are hard; Reject-After-Time is a host-clock contract;
  impact rests on one vendor; boringtun has had no commit since 2026-06-15 (run). Round 8 also listed unanswered
  boringtun issues #494, #502 (small-order keys) and #496 (forged cookie reply moves the endpoint) (prior).
- **Prior verification.** No public code-level proof of boringtun or GotaTun found (grep, web search); protocol-level
  Tamarin and CryptoVerif proofs and Gobra-verified wireguard-go exist (search; prior).
- **Effort.** About 3 weeks: 1.7K lines, crypto as an oracle, clock passed in. New WireGuard session spec.

### 2.5 hyper HTTP/1 connection state and framing (rank 5, conditional: shape)

- **Component and entry points.** `src/proto/h1/conn.rs` (`Conn`, `State{reading, writing, keep_alive}`,
  `try_keep_alive` :1112), `role.rs` (client and server parse/encode, decoder selection), `decode.rs`, `encode.rs`;
  `io.rs` and `dispatch.rs` host (read).
- **Property and spec source.** RFC 9112 §6.3 framing (Transfer-Encoding overrides Content-Length; chunked final; no
  bytes of the next message in a body); reuse only at a message boundary with no close token; a sender never emits
  both headers; 1xx and 101 without reuse. [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112) §6, §9 (read). Could
  refine the same spec as ureq-proto.
- **Bugs.** Merged (run): [#4264](https://github.com/hyperium/hyper/pull/4264) (2026-11-13) Content-Length kept beside
  Transfer-Encoding on parsed responses; [#4270](https://github.com/hyperium/hyper/pull/4270) (2026-11-16) short final
  chunk vs Content-Length; [#4201](https://github.com/hyperium/hyper/pull/4201) and [#4223](https://github.com/hyperium/hyper/pull/4223)
  (2026-10-05); [#4147](https://github.com/hyperium/hyper/pull/4147) (2026-08-10). All in v1.13.0 (2026-11-23) or
  earlier (run). Open [#4176](https://github.com/hyperium/hyper/issues/4176) (2026-08-28): `(Reading::KeepAlive,
  Writing::Body)` is terminal; `conn.rs:1112-1131` handles only `(KeepAlive, KeepAlive)` and the two closed mixes
  (read). That is a leak, so liveness.
- **First lead.** None open in scope. The first safety witness would replay #4264 on v1.12.0 (2026-10-06).
- **Shape and risks.** Poll-based; `Conn` drives `Buffered<I>` reads and writes inside its methods, so I/O is inline.
  4 `unsafe` in `role.rs` and 2 in `io.rs`; no locks, atomics or threads (run). **Condition:** a phase-1 extraction
  must show that the transitions can be lifted out of the poll methods with `Buffered` as host and only Verus-rejected
  syntax changed; otherwise the port breaks the "logic unchanged" rule. Strict AI policy. ureq-proto covers the same
  spec with a cleaner shape.
- **Prior verification.** None found (grep; the h2/hyper web search found no code-level proof).
- **Effort.** 6 to 8 weeks: I/O extraction, the `MaybeUninit` parse rewritten safely, 3.3K to 4.4K lines.

### 2.6 quiche streams and flow control (rank 6, conditional: shape/port)

- **Component and entry points.** `quiche/src/stream/{mod,recv_buf,send_buf}.rs`, `flowcontrol.rs`, `ranges.rs`,
  plus the STREAM, RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS arms and connection counters
  inside `Connection` in `lib.rs` (read). TLS, recovery, path and H3 are host.
- **Property and spec source.** The quinn properties (RFC 9000 stream limits, credit, final size, in-order
  at-most-once delivery, stream states) plus RFC 9001 §4.6.2: "The client therefore MUST reset the state of all
  streams, including application state bound to those streams" (read). The quinn-proto spec carries over.
- **Bugs.** Open [#2676](https://github.com/cloudflare/quiche/issues/2676) (2026-08-31, stream state not reset after
  0-RTT rejection); open [#2675](https://github.com/cloudflare/quiche/issues/2675) (ACKs for rejected 0-RTT packets,
  recovery, out of scope); [#2800](https://github.com/cloudflare/quiche/issues/2800) closed 2026-11-12 by
  [`1128f945`](https://github.com/cloudflare/quiche/commit/1128f945) (pending FIN stranded);
  [`e4966ce5`](https://github.com/cloudflare/quiche/commit/e4966ce5) (2026-10-29, MAX_STREAMS credit while
  RESET_STREAM in flight). Open [#2814](https://github.com/cloudflare/quiche/issues/2814) is a question about
  receive-memory bounds under fragmentation, a resource property outside the stream spec (run). 14 commits touched
  `quiche/src/stream` since 2026-10-01 (run).
- **First lead.** #2676 at `quiche/src/tls/mod.rs:656-659` (`39247d72`): the `SSL_ERROR_EARLY_DATA_REJECTED` arm calls
  only `reset_early_data_reject()` (`tls/boringssl.rs:139`, the BoringSSL flag) and returns `Done`; nothing resets
  stream offsets, FIN state or identity (read). Known, with the reporter's analysis.
- **Shape and risks.** No `async`, locks or `Rc`; 4 `unsafe` at `stream/mod.rs:412, 452, 462, 485`
  (`cursor_mut_from_ptr` on intrusive RB-trees); the 29 `Arc` hits are `Arc<StreamPriorityKey>` links in those trees
  (`:389-426`) (read). **Condition:** the arms live in `lib.rs` (5,133 code / 9,919 physical lines), so a phase-1
  boundary attempt decides whether they can be ported with only syntax changes. Reviewers may count it with quinn as
  one QUIC case.
- **Prior verification.** None found for quiche (grep, web search). Testing-based work (QUICtester, Ivy) is on
  other stacks (prior).
- **Effort.** 4 to 5 weeks: spec reused; the coupling and extraction are the work.

### 2.7 ntpd-rs client source and selection, v1.9.0 (rank 7, conditional: bug story)

- **Component and entry points.** `ntp-proto/src/source.rs` (`NtpSource::handle_timer` :541, `handle_incoming` :650, 
  KoD handling :715-740), `cookiestash.rs`, `identifiers.rs`, `system.rs`, `time_types.rs`, `algorithm/` (read).
  NTS-KE, sockets and clock steering are host. The repository is now trifectatechfoundation/statime
  (pendulum-project/ntpd-rs redirects) (run).
- **Property and spec source.** A response is accepted only for the outstanding request and within the poll window
  (`source.rs:603`, `:679`); with NTS, the Unique Identifier must match an outstanding request and unauthenticated
  responses to NTS requests are discarded ([RFC 8915](https://www.rfc-editor.org/rfc/rfc8915) §5.7, MUST); after
  KoD DENY or RSTR the client "MUST demobilize any associations to that server and stop sending packets"
  ([RFC 5905](https://www.rfc-editor.org/rfc/rfc5905) §7.4, MUST) (read). Cookie non-reuse is only a SHOULD (RFC 8915
  §5.7: "the client SHOULD avoid reusing a cookie … MAY reuse cookies"), so it can be a property of ntpd-rs's policy,
  not of the standard.
- **Bugs.** [#1867](https://github.com/trifectatechfoundation/statime/issues/1867) (opened 2025-04-10, closed
  2025-05-14): a spoofed DENY made the client resend in a loop; [GHSA-v83q](https://github.com/trifectatechfoundation/statime/security/advisories/GHSA-v83q-83hj-rw38)
  (2025-02-28): division by zero and buffer overrun panic on malformed cookie sizes (crash-freedom, which a Verus port
  checks); [#2880](https://github.com/trifectatechfoundation/statime/issues/2880) (2.0 alpha only, closed 2026-12-18:
  NTS dropped after NTS-KE); open [#2263](https://github.com/trifectatechfoundation/statime/issues/2263) (server,
  out of scope); [GHSA-c7j7](https://github.com/trifectatechfoundation/statime/security/advisories/GHSA-c7j7-rmvr-fjmv)
  (parser CPU) (run).
- **First lead.** `source.rs:724-733` with `handle_timer` at `:541-549` (v1.9.0): an unauthenticated DENY or RSTR
  from a non-NTS source only sets `have_deny_rstr_response`, and the source demobilizes only after
  `STARTUP_TRIES_THRESHOLD` unanswered polls (read). A deliberate departure from §7.4's MUST, as anti-spoofing; a proof
  against the RFC would flag a design choice, not a bug.
- **Shape and risks.** Synchronous state machines returning action iterators; no `unsafe`, locks or atomics; 4 `Arc`
  (configuration); `NtpInstant::now()` read inside `source.rs` (:603, :679) must become a parameter (read).
  **Condition:** no in-scope safety bug with a legal input was found on the stable line. Ubuntu's 27.04 plan names a
  unified binary for NTP, NTS and PTP (search: Phoronix, Ubuntu Discourse); I infer that this is the 2.0 restructure on
  `main` (287 commits since 2026-09-22, run), not 1.9.0, so the pin and the deployment story likely point at different
  code (inference). Settle by reading 2.0's source and cookie paths
  before choosing a pin.
- **Prior verification.** None found (grep, web search); audits and fuzzing only (first pass).
- **Effort.** 3 to 4 weeks: 3K lines, clock passed in, NTS crypto as an oracle, Kalman numerics out of scope.

### 2.8 arti tor-proto flow control (rank 8, conditional: shape)

- **Component and entry points.** `crates/tor-proto/src/congestion.rs`, `congestion/{sendme,fixed,vegas,rtt,params}.rs`,
  `stream/flow_ctrl/{state,params}.rs`, `stream/flow_ctrl/window/state.rs`, `stream/flow_ctrl/xon_xoff/state.rs`,
  `streammap.rs`, `streammap/halfstream.rs`, `client/reactor/circuit/circhop.rs`; entry points
  `ClientCircuit::handle_sendme` (`client/reactor/circuit.rs:1376`) and the stream reader's window take and put
  (`stream/raw.rs:80-93`) (read). Async reactors, channels and crypto are host.
- **Property and spec source.** No DATA cell packaged when the circuit, stream or CC window is empty; a SENDME accepted
  only if it acknowledges outstanding data and, under proposal 289, carries the digest recorded at the window
  boundary; peer DATA beyond the advertised window rejected; half-closed streams keep the remaining window. Sources:
  [tor-spec flow control](https://spec.torproject.org/tor-spec/flow-control.html) (stream window 500, increment 50),
  [proposal 289](https://spec.torproject.org/proposals/289-authenticated-sendmes.txt) (Closed, implemented in
  0.4.1.1-alpha), proposal 324 (read for the first two; 324 not opened).
- **Bugs.** Open (run): [#2100](https://gitlab.torproject.org/tpo/core/arti/-/issues/2100) (2025-08-05, stream receive
  window not strictly enforced), [#230](https://gitlab.torproject.org/tpo/core/arti/-/issues/230) (2021-11-11,
  half-stream receive window created afresh), [#2670](https://gitlab.torproject.org/tpo/core/arti/-/issues/2670)
  (2026-08-17, congestion control kept without the CcResponse extension), [#2412](https://gitlab.torproject.org/tpo/core/arti/-/issues/2412)
  (2026-03-19, plan to remove SENDME circuit windows). Closed: [#2505](https://gitlab.torproject.org/tpo/core/arti/-/issues/2505)
  and [#2195](https://gitlab.torproject.org/tpo/core/arti/-/issues/2195) (2026-05-07); #2866 (2026-11-24, async race,
  out of scope).
- **First lead.** `stream/flow_ctrl/window/state.rs:101-108` at `02a2bccb`: `HalfStreamWindowFlowCtrl::new` creates
  `StreamRecvWindow::new(RECV_WINDOW_INIT)` with a FIXME comment "… a malicious peer can send us slightly more
  data than they should … see arti#230"; with #2100 (`stream/raw.rs:80` charges the window only when the reader
  consumes a cell), a peer can exceed the 500-cell stream window without a protocol error (read). Known and
  acknowledged.
- **Shape and risks.** 0 `unsafe` in tor-proto (grep, run). `CongestionControl` in `Arc<Mutex<_>>`
  (`circhop.rs:239`), `StreamMap` in `Arc<Mutex<_>>` (`circhop.rs:417`), `AtomicBool clock_stalled` (`rtt.rs:65`),
  and the stream receive window charged in the reader task (read). **Condition:** phase 1 must show one writer per
  object or one lock per step. 1,778 commits on `main` since 2026-09-22 (GitLab API, run). Impact evidence: tor-proto
  422.0K recent; arti-client's 53 dependents include zcash_client_backend, fedimint-connectors, grin_wallet_impls,
  libp2p-community-tor and vector-core (run); no named non-blockchain production deployment found.
- **Prior verification.** None found for arti (grep, web search).
- **Effort.** 4 to 6 weeks: 2.2K lines; writing the Tor flow-control spec; mapping lock holders.

### 2.9 sctp-proto (rank 9, conditional: impact)

- **Component and entry points.** `src/association/{mod,stream,state,timer,stats}.rs` (`handle_sack` :2665,
  `process_selective_ack` :3176, forward TSN and reconfiguration handlers) and `src/queue/{payload_queue,pending_queue,reassembly_queue,outbound_queue}.rs`;
  chunk and parameter codec and endpoint demux are host (read). `#![forbid(unsafe_code)]` at `lib.rs:58`.
- **Property and spec source.** A stream reset acts only on the generation it was issued for, at most once; delivered
  messages are the right fragments of the right stream and generation, in order; PR-SCTP abandonment counts
  retransmissions; receive window respected; a SACK never half-applies. [RFC 9260](https://www.rfc-editor.org/rfc/rfc9260)
  §6.2.1, [RFC 6525](https://www.rfc-editor.org/rfc/rfc6525) §5.2.2, [RFC 3758](https://www.rfc-editor.org/rfc/rfc3758),
  RFC 8831 (section headings of RFC 9260 and 6525 checked; RFC 3758 and 8831 not read).
- **Bugs.** Fixed (run): [`5314934e`](https://github.com/algesten/sctp-proto/commit/5314934e) PR-SCTP retry budget
  (2026-10-18); [`cb711a7f`](https://github.com/algesten/sctp-proto/commit/cb711a7f) TSN wraparound and SACK gap
  offsets (2026-10-13); [`7064c14e`](https://github.com/algesten/sctp-proto/commit/7064c14e) receive window across TSN
  gaps (2026-12-18); [#30](https://github.com/algesten/sctp-proto/pull/30) retransmitted old reset deleted a reused
  stream (merged 2026-03-17); rtc-sctp [`c8ad8c31`](https://github.com/webrtc-rs/rtc/commit/c8ad8c31) (2026-12-12).
  str0m [#977](https://github.com/algesten/str0m/issues/977) (open since 2026-06-17) weighs a move to dcSCTP.
- **First lead.** `process_selective_ack` (`mod.rs:3176`) pops cumulatively acknowledged chunks and marks gap-acked
  chunks, and only then may return `ErrInflightQueueTsnPop` (:3240) or `ErrTsnRequestNotExist` (:3302); `handle_sack`
  (:2665) checks only the association state and that the cumulative ack is not behind the ack point (read). The error
  reaches the inbound handler, which calls `self.close()` for these errors (`mod.rs:847-855`) (read). RFC 9260 permits
  aborting on a SACK for unsent TSNs, so the half-applied state matters only if a non-closing path reaches these
  returns. Witness to try: a SACK whose gap block names a TSN not in flight.
- **Shape and risks.** No `async` or locks; `Arc<AtomicUsize>` reassembly counters shared between `Association` and
  the stream queues in one thread (`mod.rs:292-295`, `reassembly_queue.rs:194-198`), replaceable by plain counters
  (read). **Condition:** impact. sctp-proto has 11★; its reach is str0m (690★), whose released 0.26.0 requires
  `sctp-proto ^0.10.9` while str0m `main` uses 0.11.0 (`Cargo.toml:54`) (run). The sibling rtc-sctp (association +
  queue without test files: 5,938 / 9,020, run) sits under webrtc-rs 0.21.4 (5,210★) and is changing weekly. Settle by
  naming a production deployment, or switch the subject to rtc-sctp.
- **Prior verification.** None found for either lineage (grep, web search). The SCTP SPIN model (Ginesin et al.,
  arXiv 2403.05663) checks a Promela model of the protocol, not Rust code.
- **Effort.** 6 to 8 weeks: 5.6K lines, generations, TSN wraparound.

## 3. Examined and not promoted

- **rumqttc client state** (verdict no). 0 commits on `main` since 2026-09-22; last commit and push 2026-05-01 (run).
  Fails maintenance. Line counts and open issues not re-checked (first pass).
- **Fuchsia netstack3 TCP** (no). No measurable popularity, history behind sign-in, TCP already covered by smoltcp.
  Not re-checked (first pass, prior).
- **tungstenite**: in progress elsewhere (excluded).
- **hickory-dns**: 38 advisories published on 2026-09-03 and 8 on 2026-11-24 (run); swept by outside auditors and
  validation interleaves with async fetches (first pass).
- **tonic / grpc-rust**: framing over h2 and hyper (tonic 133.8M recent, run).
- **h3 and QPACK, russh, thrussh, lettre, lapin, rskafka, async-nats, rmqtt / ntex-mqtt / robustmq, pingora,
  linkerd2-proxy, EasyTier, wstunnel, rathole, shadowsocks-rust, innernet**: async cores or thin layers over the
  candidates above (first pass, not re-checked).
- **sozu**: AGPL-3.0 (`lib/Cargo.toml:8`, run). AGPL is on neither of the brief's lists; it does allow publishing the
  port (under AGPL), so the licence alone is a judgement call, and sozu's shape was not examined. 539 commits in 90
  days (run).
- **mullvadvpn-app tunnel state machine**: GPL-3.0 (run); the same judgement call; the leaks found were in platform
  host code (first pass).
- **stalwart**: GitHub reports no licence (run); large async server.
- **tquic**: last push 2026-10-08 (run); no verifiable production user (first pass).
- **rosenpass, vodozemac, openmls / mls-rs, rustls-webpki, s2n-quic, neqo, noq, dcsctp, str0m (whole), dimpl,
  NepTUN, sanstun, minimq, KumoMTA, yamux, iroh relay, statime PTP, coap-rs, rvoip, rsipstack, rust-socketio,
  stomp-rs, ssh2-rs, DefGuard wireguard-rs, zenoh**: cryptographic rather than state-machine properties, size,
  `unsafe`/atomics, low impact or blockchain users (first pass and prior, not re-checked).

## 4. Corrections to the first pass

| Candidate | Field | Was | Now | How |
|---|---|---|---|---|
| rustls | rank | second, after h2 | first | higher impact (358.8M recent, 7,955★ against 278.6M, 1,562★) and, among the go candidates, the only open lead read on a shipping release |
| rustls | activity | `rel-0.23` 47 commits since 2026-10-27 | 42 since 2026-10-27; 75 since 2026-09-22 | `gh api commits?sha=rel-0.23&since=…` |
| rustls | bug `1783110b` | `rel-0.23` check at `client/tls13.rs:279-290` | `:279-290` builds key shares; the ServerHello check is `KeyShares::take` (`:356-370`) failing at `:111-118` | read at `7c2540f3` |
| rustls | GHSA-vp88 state | fixed 0.23.46 | advisory's patched-versions field is empty; 0.23.46 is round 8's statement (prior) | `gh api …/security-advisories/GHSA-vp88…` |
| rustls | prior verification | s2n-tls SAW, Bertie only | adds Verdict (Verus X.509 validator integrated into rustls; verifier is host, no overlap) | web search; Verdict paper |
| h2 | shape | one coarse `Arc<Mutex<Inner>>` monitor | two mutexes, `Inner` and the send buffer (`streams.rs:111`), nested Inner then send buffer | read `streams.rs` |
| h2 | core lines / shape counts | 5,114 code; 78 `lock()` | 5,110 code; 77 `lock()` (comments excluded) | own counter |
| h2 | first lead | assert as a crash-input conjecture | same, with its callers traced (held back) | read |
| ureq-proto | bug #56 | merged 2026-11-05 | opened 2026-11-05, merged 2026-11-07 | `gh api issues/56` |
| ureq-proto | bug #59 | PR closed 2026-11-18 | issue opened 2026-11-18, closed 2026-12-02 by PR #62 | `gh api issues/59` |
| ureq-proto | bug #9 | fixed by #10 | #9 closed 2025-01-27; PR #10 closed unmerged; fix commit not identified | `gh api` issue timeline and PR |
| ureq-proto | core lines; stars | 2,300 (3,161 crate); ureq 2,249★ | 2,284 (3,139 crate); ureq 2,250★ | own counter; `gh api` |
| GotaTun | verdict | conditional (criterion 7, OwlC) | go | OwlC §9.2: verified its own generated handshake and transport routines, linked into wireguard-rs and wireguard-go, not this code; demux, rekey timers and receive-once outside its theorem (its transport routines do handle nonce counters) |
| GotaTun | shape | no_std + alloc; index table used from the single `Tunn` owner | not `no_std`; `IndexTable` is device-wide (`device/mod.rs:140`) and shared by all peers; each `Tunn` is behind a per-peer `tokio::sync::Mutex` | read `lib.rs`, `index_table.rs`, `device/mod.rs` |
| GotaTun | license | MPL-2.0 | MPL-2.0 for contributions after 2026-03-05, BSD-3-Clause (LICENSE-CLOUDFLARE) before; the port carries both | read README.md:9-13, LICENSE files |
| GotaTun | bugs | TAI64N, #478, #495, #142, GHSA-m2rr | adds `f20a1a3a` (32-bit counter wrap, nonce reuse) and `e4360e78`; #478 is an open PR; #495 is a liveness symptom (in scope: no until root-caused) | `gh api` commits and issues |
| GotaTun | first lead | boringtun counter fast-forward | same, but 2^64 − 2^13 packets are unreachable in practice; the witness is a test that sets the counter | read `session.rs` |
| GotaTun | core lines | 1,708; boringtun 1,561 | 1,704; boringtun 1,541 | own counter |
| quiche | bug #2814 | in scope | out of scope: a question about receive-memory bounds | read the issue |
| quiche | shape | 29 `Arc` hits not classified | `Arc<StreamPriorityKey>` links of the intrusive RB-trees | read `stream/mod.rs:389-426` |
| quiche | core lines | 1,716 | 1,680 | own counter |
| sctp-proto | core lines | 5,588; rtc-sctp 6,214 | 5,558; rtc-sctp 5,938 (association + queue, test files excluded) | own counter |
| sctp-proto | first lead | caller aborts | the inbound handler calls `self.close()` (`mod.rs:847-855`) | read |
| sctp-proto | users | str0m depends on sctp-proto | released str0m 0.26.0 requires `^0.10.9`; str0m `main` uses 0.11.0 | crates.io dependencies; str0m `Cargo.toml` |
| sctp-proto | pin date | rtc 2026-12-20 | 2026-12-21 04:40 UTC | `git log` |
| arti | core lines | 2,229 | 2,152 (physical 4,778 agrees) | own counter |
| arti | bugs | #2505, #2195, #2100, #2670, #2866 | adds open #230 (2021-11-11), the issue the first lead's FIXME cites | GitLab API |
| hyper | core lines | 3,274; 4,547 with io and dispatch; 9,465 physical | 3,270; 4,435 / 9,340 with io and dispatch; the first pass's 4,547 / 9,465 also include `h1/mod.rs` (99 / 125), which it did not name | own counter; `wc -l` |
| ntpd-rs | bug #1867 | closed 2025-04 | opened 2025-04-10, closed 2025-05-14 | `gh api issues/1867` |
| ntpd-rs | property | each cookie sent at most once (RFC 8915 §5.7) | a SHOULD in RFC 8915 §5.7 (MAY reuse), so a policy property; UID match and NTS authentication are MUSTs | read RFC 8915 |
| ntpd-rs | users / risk | Ubuntu 27.04 default plan listed as deployment evidence beside a v1.9.0 pin ("pin choice matters") | the plan names a unified NTP/NTS/PTP binary, which I infer is the 2.0 line on `main`, so the deployment evidence likely points at different code than the pin (inference) | web search summaries (Phoronix, Ubuntu Discourse) |
| ntpd-rs | core lines | 3,014 client closure | 2,976 with the same files; 3,254 with `kalman/{config,matrix}.rs` | own counter |
| sozu (dropped) | reason | AGPL-3.0 fails the licence criterion | AGPL allows publishing the port under AGPL; a judgement call, shape not examined | read the brief's licence list |

## 5. Limits

- Every lead is read in code, none reproduced. Counts are of the named files, not proof closures.
- Production-user claims (Mullvad's blog, Let's Encrypt, Ubuntu's plan, Cloudflare edge) come from the projects' own
  pages or press, mostly through web-search summaries, and were not independently confirmed.
- The OwlC artifact was not read; the novelty statement rests on the paper's §9.2 text.
