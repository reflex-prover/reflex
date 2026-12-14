#!/usr/bin/env python3
"""The message readings of a case (T3 of its verification summary): the definitions through which the theorem
compares what really crossed the node's boundary with the specification's messages.

For each case: the spec functions reachable from the roots below through the bodies of spec functions, kept
inside the case's own files (the port, and the protocol-side files named). The specification, the common
library and vstd are not entered; `outside` names files of the case that hold something else (gate predicates,
functions counted as library specifications), `alone` a definition added without what it reaches, `through` definitions that are followed and not counted. Lines are each definition's extent in the VIR dump.

    python3 scripts/locality/message_views.py funcs.json            # every case: definitions / lines
    python3 scripts/locality/message_views.py funcs.json kad -v     # one case, one line per definition

funcs.json: scripts/locality/parse_vir.py on a VIR log of the tree (verus --no-verify --log vir).
"""
import json
import sys

CASES = {
    # the gate's three predicates are passed through (what they read of a payload is a reading) and not counted
    'raft-rs': dict(inside=['src/ports/raftrs/'], roots=['msg_view', 'msg_view_at', 'msg_view_count'],
                    through=['gated_singles', 'gated_cc', 'gated_cc_view']),
    'openraft': dict(inside=['src/ports/openraft/'], roots=['pread', 'cmd_pmsg', 'seg_comps', 'proj', 'tg']),
    # the codec's functions are T4; `req_of` (the request a label answers) is added alone
    'tikv': dict(inside=['src/ports/tikv/'], outside=['src/ports/tikv/surface/codec.rs'], alone=['req_of'],
                 roots=['cmd_facts', 'cmd_reqs', 'cmd_ts_pos', 'slice_eff', 'reply_matched', 'reply_says', 'out_fits', 'out_rec',
                        'io_out', 'read_out', 'status_out', 'is_status', 'status_is', 'read_admitted']),
    'kad': dict(inside=['src/ports/kad/'], roots=['pkts', 'send_rec', 'send_pkt', 'surface/inputs.rs:reads', 'recv_pkt']),
    'timely': dict(inside=['src/ports/timely/', 'src/protocol/Timely/'],
                   roots=['spec_sent', 'spec_received', 'sends_of', 'recv_msgs_of', 'sent_upds', 'recvd_from', 'ev_action']),
    'smoltcp': dict(inside=['src/ports/smoltcp/', 'src/protocol/Tcp/view.rs'],
                    roots=['out_seg', 'in_seg', 'wire_of', 'out_seg_w', 'io_seg', 'rx_reads', 'emitted', 'reply_sends', 'send_pkt',
                           'recv_pkt', 'out_pkts', 'in_pkts']),
    # the records hold the specification's `Frame`; the codec's uninterpreted encoders are T4 (support_specs.rs), its
    # five one-line field readers are added alone. The receive side builds its `Frame` inline in each handler's
    # postcondition and is in no count
    'quinn': dict(inside=['src/ports/quinn/'], outside=['src/ports/quinn/support_specs.rs'],
                  alone=['stop_id', 'meta_id', 'meta_start', 'meta_end', 'meta_fin'], alone_in=['src/ports/quinn/'],
                  roots=['sid', 'wire_of', 'wires_ok', 'wframes', 'wcat', 'sent_of', 'recv_of', 'recv_seq', 'io_rec', 'recv_rec',
                         'emit_rec', 'sent_last', 'sent_rec', 'recvd_rec', 'exec_bridge.rs:from_side', 'exec_bridge.rs:node_of',
                         'q_run', 'exec_bridge.rs:reads', 'exec_bridge.rs:recorded', 'exec_bridge.rs:dst', 'exec_bridge.rs:is_rcv',
                         'exec_bridge.rs:rcv_pos', 'exec_bridge.rs:at_close']),
    # a put's request and a read's answer as the specification's messages; the theorem's comparison predicates
    # (`io_le`, `recvs_answered`, `answered`, `wire_dst`) compare readings and are not readings
    'delta-rs': dict(inside=['src/ports/deltars/', 'src/protocol/Delta/dist_log.rs'],
                     roots=['puts_sent', 'ans_msgs', 'put_msg', 'ans_msg', 'put_view', 'rx_reads', 'report_of', 'sent_rec',
                            'recv_rec']),
    # the entries a peer was handed and the replies it gave, as the distributed specification's messages; the
    # uninterpreted `spec_entry_op` / `spec_wal_entry` are T4. `rx_reading` reaches the premise forest (agree.rs,
    # events.rs, couple.rs), which is outside these files and not entered
    'qdrant': dict(inside=['src/ports/qdrant/host/dist_bridge.rs', 'src/ports/qdrant/host/agreement.rs',
                           'src/ports/qdrant/host/entry.rs', 'src/ports/qdrant/host/mod.rs', 'src/protocol/Qdrant/dist_log.rs'],
                   through=['spec_entry_op', 'spec_wal_entry'],
                   roots=['p_run', 'replies_sent', 'reply_msg', 'rx_msgs', 'rx_reading', 'op_entries', 'rx_reads', 'rx_step',
                          'io_entries', 'wal_handed', 'entry_ops', 'resp_id', 'answers_since', 'wire_dst', 'sent_rec', 'recv_rec',
                          'host/dist_bridge.rs:reads', 'host/dist_bridge.rs:recorded', 'host/dist_bridge.rs:dst']),
}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('-')]
    by = {}
    for f in json.load(open(args[0])):
        by.setdefault(f['path'], f)
    for case, c in CASES.items():
        if len(args) > 1 and case not in args[1:]:
            continue
        ok = lambda p: (p in by and by[p]['mode'] == 'Spec' and any(by[p]['file'].startswith(x) for x in c['inside'])
                        and not any(by[p]['file'].startswith(x) for x in c.get('outside', [])))
        roots = {r.split(':')[-1]: (r.split(':')[0] if ':' in r else '') for r in c['roots']}
        seen = {p for p in by if p.split('::')[-1] in roots and ok(p) and by[p]['file'].endswith(roots[p.split('::')[-1]])}
        todo = list(seen)
        while todo:
            for q in by[todo.pop()]['sections'].get('body', []):
                if q not in seen and ok(q):
                    seen.add(q)
                    todo.append(q)
        seen = {p for p in seen if p.split('::')[-1] not in c.get('through', [])}
        seen |= {p for p in by if p.split('::')[-1] in c.get('alone', []) and by[p]['mode'] == 'Spec'
                 and any(by[p]['file'].startswith(x) for x in c.get('alone_in', ['']))}
        n = lambda p: by[p]['line_hi'] - by[p]['line_lo'] + 1
        print(f'{case:9s} {len(seen):3d} definitions  {sum(n(p) for p in seen):4d} lines')
        if '-v' in sys.argv:
            for p in sorted(seen, key=lambda p: (by[p]['file'], by[p]['line_lo'])):
                print(f'      {n(p):4d}  {by[p]["file"]}:{by[p]["line_lo"]}  {p.split("::")[-1]}')


if __name__ == '__main__':
    main()
