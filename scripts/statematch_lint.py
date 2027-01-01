#!/usr/bin/env python3
"""StateMatch in the one format (docs/ghost-log/theory/contract-framework.md §8.4): check a case's `view` and
`replay_fields_inv`, and print its field table.

For every field of the spec state the script checks that
  - the view gives it one source, marked on its line: `[code]`, `[replay]` or `[mixed: ...]`;
  - a `[replay]` field's expression is the replay's field of the same name (the case's accessor pattern), and no
    field's expression reads a ghost field assigned on its own (the case's `forbid` pattern);
  - a `[replay]` or `[mixed]` field has exactly one `tie_<field>`, a conjunct of `replay_fields_inv`, whose doc
    comment states `when:` and `relation:`; a `[code]` field has none;
  - `replay_fields_inv` has no conjunct but the ties, in the view's order.
A nested record (a case's spec state holds sequences of records, quinn's `Rx` and `Tx`) is its own row, with one
view function per record (`view`'s third element names the arm whose struct literal is checked: the live part) and
one tie for the whole record (`record_tie`): its doc comment has a `- ` item for every `[replay]` or `[mixed]`
field, naming it in backticks, with `when:` and `relation:`.

usage: statematch_lint.py [CASE ...] [--table]
  --table   print each case's field table (markdown)
A case is a row of CASES: where its spec state, its view and its ties are, and how its view names the replay.
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')

CASES = {
    # the queue of RSTs, the gate and the last port are the code's; the rest is tied to the code's tables
    'vsock': dict(
        spec=('cases/firecracker-ported/src/protocol/Vsock/device.rs', 'State'),
        view=('cases/firecracker-ported/src/ports/vsock/device.rs', 'state'),
        record_tie=('cases/firecracker-ported/src/ports/vsock/device.rs', 'state_match'),
        replay=r'io\.state\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    # one row per side; the code forgets octets once they have crossed: most fields are the log's
    'actix-server': dict(
        spec=('cases/actix-http-ported/src/protocol/Http1Conn/server.rs', 'State'),
        view=('cases/actix-http-ported/src/ports/actix/serve.rs', 'state'),
        record_tie=('cases/actix-http-ported/src/ports/actix/serve.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    'actix-client': dict(
        spec=('cases/actix-http-ported/src/protocol/Http1Conn/client.rs', 'State'),
        view=('cases/actix-http-ported/src/ports/actix/ask.rs', 'state'),
        record_tie=('cases/actix-http-ported/src/ports/actix/ask.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    # after a call the code forgets how it came to its keys: all but the phase is the log's
    'snow': dict(
        spec=('cases/snow-ported/src/protocol/Noise/session.rs', 'State'),
        view=('cases/snow-ported/src/ports/snow/drive.rs', 'state'),
        record_tie=('cases/snow-ported/src/ports/snow/drive.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output|draws)'),
    # the state of one attempt: all code. What an attempt sent, took and was told is in the log alone
    'restate': dict(
        spec=('cases/sdk-shared-core-ported/src/protocol/Restate/core.rs', 'Core'),
        view=('cases/sdk-shared-core-ported/src/ports/restate/vm.rs', 'parts'),
        record_tie=None, replay=r'(?!)', forbid=r'journal\.(log|received|sent|input|output|flushed)|\bsdk\('),
    'wg': dict(
        spec=('cases/gotatun-ported/src/protocol/WireGuard/state.rs', 'State'),
        view=('cases/gotatun-ported/src/ports/wg/tunn.rs', 'state'),
        record_tie=('cases/gotatun-ported/src/ports/wg/tunn.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    'pubgrub': dict(
        spec=('cases/pubgrub-ported/src/protocol/PubGrub/mod.rs', 'State'),
        view=('cases/pubgrub-ported/src/ports/pubgrub/core.rs', 'by_field'),
        record_tie=('cases/pubgrub-ported/src/ports/pubgrub/core.rs', 'state_match'),
        replay=r'self\.state\(\)\.{f}', forbid=r'partial_solution\.|journal\.(log|input|output)'),
    'kube': dict(
        spec=('cases/kube-rs-ported/src/protocol/Kube/mod.rs', 'State'),
        view=('cases/kube-rs-ported/src/ports/kube/reflector/store.rs', 'state'),
        record_tie=('cases/kube-rs-ported/src/ports/kube/reflector/store.rs', 'inv'),
        replay=r'self\.journal\.state\(\)\.{f}', forbid=r'ghost_|_g@'),
    # the code forgets octets once they have crossed: most fields are the log's
    'ureq': dict(
        spec=('cases/ureq-proto-ported/src/protocol/Http1/mod.rs', 'State'),
        view=('cases/ureq-proto-ported/src/ports/ureq/client/mod.rs', 'state'),
        record_tie=('cases/ureq-proto-ported/src/ports/ureq/client/mod.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    'sdam': dict(
        spec=('cases/mongo-rust-driver-ported/src/protocol/Sdam/elections.rs', 'Client'),
        view=('cases/mongo-rust-driver-ported/src/ports/sdam/worker.rs', 'state'),
        record_tie=('cases/mongo-rust-driver-ported/src/ports/sdam/worker.rs', 'state_match'),
        replay=r'self\.journal\.state\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)|history'),
    # one row for the store and one for its chain part; the port has no value for what the proof keeps in the log's form
    'forkchoice': dict(
        spec=('cases/lighthouse-ported/src/protocol/ForkChoice/store.rs', 'Store'),
        view=('cases/lighthouse-ported/src/ports/forkchoice/node.rs', 'state'),
        record_tie=('cases/lighthouse-ported/src/ports/forkchoice/node.rs', 'state_match'),
        replay=r'self\.s\(\)\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    'forkchoice-chain': dict(
        spec=('cases/lighthouse-ported/src/protocol/ForkChoice/store.rs', 'Chain'),
        view=('cases/lighthouse-ported/src/ports/forkchoice/node.rs', 'chain'),
        record_tie=('cases/lighthouse-ported/src/ports/forkchoice/node.rs', 'blocks_match'),
        replay=r'self\.s\(\)\.chain\.{f}', forbid=r'journal\.(received|sent|input|output)'),
    # the durable fields are the datastore's files; the cycle is the log's, and the repository in memory is held to it
    'tuf': dict(
        spec=('cases/tough-ported/src/protocol/Tuf/client.rs', 'Client'),
        view=('cases/tough-ported/src/ports/tuf/client.rs', 'state'),
        record_tie=('cases/tough-ported/src/ports/tuf/client.rs', 'state_match'),
        replay=r'self\.io\.s\(\)\.{f}', forbid=r'journal\.(input|output)'),
    'malachite': dict(
        spec=('cases/malachite-ported/src/protocol/Tendermint/node.rs', 'Node'),
        view=('cases/malachite-ported/src/ports/malachite/driver/claims.rs', 'state'),
        record_tie=('cases/malachite-ported/src/ports/malachite/driver/claims.rs', 'state_match'),
        replay=r'self\.st\(\)\.{f}', forbid=r'orderly|\bhanded\b|\bheard\b|\bfollowed\b'),
    'pqsee-tcp': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Tcp'),
        view=('src/ports/pqsee/coupling.rs', 'tcp_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'tcp_inv'),
        replay=r'self\.journal\.state\(\)->Tcp_0\.{f}', forbid=r'\bghost_|_g@'),
    'pqsee-quic': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Crypto'),
        view=('src/ports/pqsee/coupling.rs', 'crypto_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'quic_inv'),
        replay=r'self\.journal\.state\(\)->Crypto_0\.{f}', forbid=r'\bghost_|_g@'),
    'pqsee-tls': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Tls'),
        view=('src/ports/pqsee/coupling.rs', 'tls_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'tls_inv'),
        replay=r'self\.journal\.state\(\)->Tls_0\.{f}', forbid=r'\bghost_|_g@'),
    'pqsee-dns': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Dns'),
        view=('src/ports/pqsee/coupling.rs', 'dns_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'dns_inv'),
        replay=r'self\.journal\.state\(\)->Dns_0\.{f}', forbid=r'\bghost_|_g@'),
    'pqsee-flow': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Flow'),
        view=('src/ports/pqsee/coupling.rs', 'flow_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'flow_inv'),
        replay=r'self\.journal\.state\(\)->Flow_0\.{f}', forbid=r'\bghost_|_g@'),
    'pqsee-ike': dict(
        spec=('src/protocol/Pqsee/model.rs', 'Ike'),
        view=('src/ports/pqsee/coupling.rs', 'ike_view'),
        record_tie=('src/ports/pqsee/coupling.rs', 'ike_inv'),
        replay=r'self\.journal\.state\(\)->Ike_0\.{f}', forbid=r'\bghost_|_g@'),
    'openraft': dict(
        spec=('src/protocol/RaftOR/types.rs', 'LState'),
        view=('src/ports/openraft/coupling/view.rs', 'view_with_role'),
        ties='src/ports/openraft/coupling/view.rs',
        # a [replay] field `f` reads exactly this
        replay=r'replay\(state\.glog\(\)\)\.{f}',
        # no field reads a mirror: a ghost field of the state other than the K constants
        forbid=r'\bgs?\.\w+_g\b|\.gs\.(?!c\b|universe\b)',
    ),
    'raft-rs': dict(
        spec=('src/protocol/Raft/types.rs', 'LState'),
        view=('src/ports/raftrs/surface/views_gen.rs', 'state_view'),   # generated from view_schema.json
        ties='src/ports/raftrs/surface/couple.rs',
        # a [replay] field reads an accessor of the replay: `self.x_g()` with body `replay(self.log@@).f`
        replay=r'self\.(?P<acc>\w+_g)\(\)',
        accessors='src/ports/raftrs/ghost_fields_gen.rs',
        accessor_body=r'replay\(self\.log@@\)\.{f}',
        forbid=r'\.gs\.|_g@',
    ),
    'kad': dict(
        spec=('src/protocol/Kademlia/node.rs', 'Node'),
        view=('src/ports/kad/surface/views_gen.rs', 'node_view_body'),   # generated from view_schema.json
        ties='src/ports/kad/surface/couple.rs',
        # a [replay] field reads an accessor of the replay: `self.gx()` with body `gl::replay(self.gid(), self.glog@@).f`
        replay=r'self\.(?P<acc>g\w+)\(\)',
        accessors='src/ports/kad/behaviour.rs',
        accessor_body=r'gl::replay\(self\.gid\(\), self\.glog@@\)\.{f}',
        # no field reads the AUX logged table or the clock; the one mirror, `glearned` inside the disjoint iterator, is
        # an exception the format records (coupling.md §20.3, G1): `queries` reaches it through the pool, not by name
        forbid=r'\bgtab\b|\bgnow\b|\bglearned\b',
    ),
    # delta-rs: the writer keeps none of its node's state; every field is the replay's, every tie `true`
    # (coupling.md §6; IOMatch ties the node to what crossed, `wl_io`)
    'delta-rs': dict(
        spec=('src/protocol/Delta/dist.rs', 'DNode'),
        view=('src/ports/deltars/coupling/writer.rs', 'wview'),
        ties='src/ports/deltars/coupling/writer.rs',
        replay=r'r\.{f}',
        forbid=r'\bhk\b|\bsv\.|\bwl\.',          # not the learned bytes, the store's view or the log handle
    ),
    # Timely: the worker's view is computed from its buffers and tracker; no ties (`replay_fields_inv` is `true`)
    'timely': dict(
        spec=('src/protocol/Timely/worker.rs', 'LView'),
        view=('src/ports/timely/progress/subgraph.rs', 'lview'),
        ties='src/ports/timely/progress/subgraph.rs',
        replay=r'(?!)',
        forbid=r'log_of\(|\breplay\(|\.exact@|\.tables_ok@',   # not the log, nor the premise flags
    ),
    # Qdrant: three rows; every field is read off storage, so there are no ties (`replay_fields_inv` is `true`)
    'qdrant': dict(
        spec=('src/protocol/Qdrant/types.rs', 'CState'),
        view=('src/ports/qdrant/couple.rs', 'view'),
        ties='src/ports/qdrant/couple.rs',
        replay=r'(?!)',                     # no field reads the replay
        forbid=r'\bevents\b|\bresponses\b|\brecvd\b|\bhistory\(',   # nor the node's log or records
        records=(),
    ),
    'qdrant-coll': dict(
        spec=('src/protocol/Qdrant/types.rs', 'Coll'),
        view=('src/ports/qdrant/couple.rs', 'coll_view'),
        record_tie=None,                    # all code: no record tie
        replay=r'(?!)',
        forbid=r'\bevents\b|\bresponses\b|\brecvd\b|\bhistory\(',
    ),
    'qdrant-host': dict(
        tuple=('model', 'aliases', 'addresses', 'metadata'),   # `HView`, a tuple: its parts in order
        tuple_name='HView',
        view=('src/ports/qdrant/couple.rs', 'hview'),
        record_tie=None,
        replay=r'(?!)',
        forbid=r'\bevents\b|\bresponses\b|\brecvd\b|\bhistory\(',
    ),
    # TiKV: a store's view is its MVCC state; the four per-key fields are the code's on the keys the store hosts and the
    # replay's on the others ([mixed] by key); the proofs keep the Couple, equal to the format by `lemma_couple_format`
    # (coupling.md §4.45)
    'tikv': dict(
        spec=('src/protocol/TiKV/ghost_log.rs', 'Proj'),
        view=('src/ports/tikv/surface/state_match.rs', 'sview'),
        ties='src/ports/tikv/surface/state_match.rs',
        replay=r's\.{f}',
        forbid=r'\blog\b|\breplay\(',      # the view takes the spec state, never the history
    ),
    # quinn: three rows, the endpoint and its two kinds of stream part (nested records)
    'quinn': dict(
        spec=('src/protocol/Quic/endpoint.rs', 'Endpoint'),
        view=('src/ports/quinn/connection/streams/couple.rs', 'ep_view'),
        ties='src/ports/quinn/connection/streams/couple.rs',
        replay=r'r\.{f}',                  # the view's `r` is the replay
        forbid=r'\.g@|\.g\(\)',            # no field reads the old mirror or the state's own replay
        records=('rx', 'tx'),              # the records' ties are not the endpoint's
    ),
    'quinn-rx': dict(
        spec=('src/protocol/Quic/endpoint.rs', 'Rx'),
        view=('src/ports/quinn/connection/streams/couple.rs', 'rx_view', 'Some(Some(sr)) =>'),
        record_tie=('src/ports/quinn/connection/streams/couple.rs', 'tie_rx'),
        replay=r'r\.{f}',
        forbid=r'\.g@|\.g\(\)',
    ),
    'quinn-tx': dict(
        spec=('src/protocol/Quic/endpoint.rs', 'Tx'),
        view=('src/ports/quinn/connection/streams/couple.rs', 'tx_view', 'Some(Some(s)) =>'),
        record_tie=('src/ports/quinn/connection/streams/couple.rs', 'tie_tx'),
        replay=r't\.{f}',
        forbid=r'\.g@|\.g\(\)',
    ),
}


def strip_comment(line):
    i = line.find('//')
    return (line, '') if i < 0 else (line[:i], line[i:])


def block(text, start):
    """The brace block that opens at or after `start`: (index of `{`, index of its `}`)."""
    i = text.index('{', start)
    d = 0
    for j in range(i, len(text)):
        if text[j] == '{':
            d += 1
        elif text[j] == '}':
            d -= 1
            if d == 0:
                return i, j
    raise ValueError('unbalanced')


def spec_fields(path, name):
    text = open(os.path.join(ROOT, path)).read()
    i, j = block(text, text.index('pub struct ' + name))
    return re.findall(r'^\s*pub (\w+)\s*:', text[i:j], re.M)


def view_fields(path, fn, struct, arm=None):
    """{field: (expression, mark)} of the struct literal the view function returns (after `arm`, when given)."""
    text = open(os.path.join(ROOT, path)).read()
    i, j = block(text, re.search(r'\bfn ' + fn + r'(?:<[^>(]*>)?\(', text).start())   # a view may be generic in the host
    body = text[i:j]
    k, e = block(body, body.index(struct + ' {', body.index(arm) if arm else 0))
    out = {}
    for line in body[k + 1:e].split('\n'):
        code, com = strip_comment(line)
        m = re.match(r'\s*(\w+)\s*:\s*(.*?),?\s*$', code)
        if not m:
            continue
        mark = re.search(r'\[(code|replay|mixed[^\]]*)\]', com)
        out[m.group(1)] = (m.group(2), mark.group(1) if mark else None)
    return out


def tuple_fields(path, fn, names):
    """{part: (expression, mark)} of the tuple the view function returns, one part per line, in `names`' order."""
    text = open(os.path.join(ROOT, path)).read()
    i, j = block(text, text.index('fn ' + fn + '('))
    body = text[i + 1:j]
    k = body.index('(')
    d = 0
    for e in range(k, len(body)):
        d += {'(': 1, ')': -1}.get(body[e], 0)
        if d == 0:
            break
    parts = []
    for line in body[k + 1:e].split('\n'):
        code, com = strip_comment(line)
        if not code.strip():
            continue
        mark = re.search(r'\[(code|replay|mixed[^\]]*)\]', com)
        parts.append((code.strip().rstrip(','), mark.group(1) if mark else None))
    return dict(zip(names, parts)) if len(parts) == len(names) else {}


def strip_all(t):
    return '\n'.join(strip_comment(l)[0] for l in t.split('\n'))


def ties(path):
    """({field: (doc, body)} of every `tie_<field>`, the conjuncts of `replay_fields_inv`)."""
    text = open(os.path.join(ROOT, path)).read()
    out = {}
    for m in re.finditer(r'((?:[ \t]*///[^\n]*\n)*)[ \t]*pub(?:\([^)]*\))? open spec fn tie_(\w+)\(', text):
        i, j = block(text, m.end())
        doc = ' '.join(l.strip()[3:].strip() for l in m.group(1).strip().split('\n') if l.strip())
        out[m.group(2)] = (doc, ' '.join(strip_all(text[i + 1:j]).split()))
    m = re.search(r'open spec fn replay_fields_inv\(', text)
    conj = []
    if m:
        i, j = block(text, m.end())
        conj = [c.strip() for c in strip_all(text[i + 1:j]).split('&&&') if c.strip()]
        if conj == ['true']:   # no field from the replay: no ties
            conj = []
    return out, conj, bool(m)


def reads_replay(cfg, expr):
    """The expression reads the replay: a `replay(..)` call, or the case's replay pattern for any field."""
    return bool(re.search(r'\breplay\(', expr) or re.search(r'(?<![\w.])' + cfg['replay'].replace('{f}', r'\w+'), expr))


def record_items(path, name):
    """The `- ` items of a record tie's doc comment."""
    text = open(os.path.join(ROOT, path)).read()
    m = re.search(r'((?:[ \t]*///[^\n]*\n)*)[ \t]*pub(?:\([^)]*\))? open spec fn ' + name + r'(?:<[^>(]*>)?\(', text)
    if not m:
        return None
    doc = ' '.join(l.strip()[3:].strip() for l in m.group(1).strip().split('\n') if l.strip())
    return [x.strip() for x in re.split(r'(?:^| )- ', doc)[1:]]


def check_record(case, cfg):
    errs = []
    if 'tuple' in cfg:
        fields = list(cfg['tuple'])
        view = tuple_fields(*cfg['view'][:2], fields)
    else:
        fields = spec_fields(*cfg['spec'])
        view = view_fields(*cfg['view'][:2], cfg['spec'][1], *cfg['view'][2:])
    rows = []
    if cfg['record_tie'] is None:   # a record whose fields are all code has no tie
        items, tn = [], '(no tie)'
    else:
        items = record_items(*cfg['record_tie'])
        tn = cfg['record_tie'][1]
        if items is None:
            errs.append(f'no `{tn}`')
            items = []
    for f in fields:
        if f not in view:
            errs.append(f'{f}: not in the view')
            continue
        expr, mark = view[f]
        if mark is None:
            errs.append(f'{f}: no source mark ([code] / [replay] / [mixed: ..])')
        if re.search(cfg['forbid'], expr):
            errs.append(f'{f}: reads a ghost field assigned on its own: `{expr}`')
        if mark == 'replay' and not re.fullmatch(cfg['replay'].replace('{f}', f), expr):
            errs.append(f'{f}: marked [replay] but is `{expr}`')
        if mark == 'code' and reads_replay(cfg, expr):
            errs.append(f'{f}: marked [code] but reads the replay')
        mine = [x for x in items if re.search(r'`' + f + r'`', x.split(':')[0])]
        if mark == 'code':
            if mine:
                errs.append(f'{f}: a [code] field named in `{tn}`')
            t = None
        elif mark is not None:
            if not mine:
                errs.append(f'{f}: no item in `{tn}`')
            for x in mine:
                if 'when:' not in x or 'relation:' not in x:
                    errs.append(f'{tn}, `{f}`: its item lacks `when:` or `relation:`')
            t = (' / '.join(mine), tn)
        rows.append((f, mark or '?', expr, t))
    return rows, errs


def check(case, cfg):
    if 'record_tie' in cfg or 'tuple' in cfg:
        return check_record(case, cfg)
    errs = []
    fields = spec_fields(*cfg['spec'])
    view = view_fields(cfg['view'][0], cfg['view'][1], cfg['spec'][1])
    tie, conj, has_inv = ties(cfg['ties'])
    rows = []
    if not has_inv:
        errs.append('no `replay_fields_inv`')
    for f in fields:
        if f not in view:
            errs.append(f'{f}: not in the view')
            continue
        expr, mark = view[f]
        if mark is None:
            errs.append(f'{f}: no source mark ([code] / [replay] / [mixed: ..])')
        if re.search(cfg['forbid'], expr):
            errs.append(f'{f}: reads a ghost field assigned on its own: `{expr}`')
        if mark == 'replay':
            m = re.fullmatch(cfg['replay'].replace('{f}', f), expr)
            if not m:
                errs.append(f'{f}: marked [replay] but is `{expr}`')
            elif 'accessors' in cfg:   # the accessor's body is the replay's field of this name
                acc = open(os.path.join(ROOT, cfg['accessors'])).read()
                if not re.search(r'fn ' + m.group('acc') + r'\(&self\)[^{]*\{\s*' + cfg['accessor_body'].replace('{f}', f) + r'\s*\}', acc):
                    errs.append(f'{f}: `{expr}` is not the replay\'s `{f}` ({cfg["accessors"]})')
        if mark == 'code' and reads_replay(cfg, expr):
            errs.append(f'{f}: marked [code] but reads the replay')
        if mark == 'code':
            if f in tie:
                errs.append(f'{f}: a [code] field with a tie')
        elif mark is not None:
            if f not in tie:
                errs.append(f'{f}: no `tie_{f}`')
            else:
                doc = tie[f][0]
                if 'when:' not in doc or 'relation:' not in doc:
                    errs.append(f'tie_{f}: its doc comment lacks `when:` or `relation:`')
        rows.append((f, mark or '?', expr, tie.get(f)))
    for t in tie:
        if t not in fields and t not in cfg.get('records', ()):
            errs.append(f'tie_{t}: no such field')
    want = [f for f in view if f in fields and view[f][1] not in (None, 'code')]
    got = [re.match(r'(?:self\.)?tie_(\w+)\(', c).group(1) if re.match(r'(?:self\.)?tie_(\w+)\(', c) else c for c in conj]
    if has_inv and got != want:
        errs.append(f'`replay_fields_inv` is {got}, expected the ties of {want} in the view\'s order')
    return rows, errs


def cell(t):
    """A table cell: a `|` in an expression would end the cell."""
    return t.replace('|', '\\|')


def table(case, rows):
    if 'tuple' in CASES[case]:
        print(f'| `{CASES[case]["tuple_name"]}` part | Source | View reads | Tie | Clauses, when, relation |')
    else:
        print(f'| `{CASES[case]["spec"][1]}` field | Source | View reads | Tie | Clauses, when, relation |')
    print('|---|---|---|---|---|')
    for f, mark, expr, t in rows:
        if t is None:
            print(f'| `{f}` | {cell(mark)} | `{cell(expr)}` | | |')
        elif 'record_tie' in CASES[case] or 'tuple' in CASES[case]:
            print(f'| `{f}` | {cell(mark)} | `{cell(expr)}` | `{t[1]}` | {cell(t[0])} |')
        else:
            print(f'| `{f}` | {cell(mark)} | `{cell(expr)}` | `tie_{f}`: `{cell(t[1])}` | {cell(t[0])} |')


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    bad = 0
    for case in (args or list(CASES)):
        rows, errs = check(case, CASES[case])
        if '--table' in sys.argv:
            table(case, rows)
        for e in errs:
            print(f'{case}: {e}', file=sys.stderr)
        n = {k: sum(1 for r in rows if r[1].split(':')[0] == k) for k in ('code', 'replay', 'mixed')}
        if not errs:
            print(f'{case}: StateMatch format ok ({len(rows)} fields: {n["code"]} code, {n["replay"]} replay, {n["mixed"]} mixed)',
                  file=sys.stderr if '--table' in sys.argv else sys.stdout)
        bad += len(errs)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
