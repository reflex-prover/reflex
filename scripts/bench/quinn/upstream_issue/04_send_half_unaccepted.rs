    // The peer opens bidirectional stream 0. Before `Streams::accept` has returned it, the application finishes its
    // send half through `SendStream` (`Connection::send_stream(id)` takes any id). When the FIN is acknowledged the
    // send half is freed and `send_streams` is decremented, although only `open` and `accept` increment it. Fails on
    // main: a panic with overflow checks; without them (`--release`) the count wraps to `usize::MAX`.
    #[test]
    fn finish_before_accept() {
        let mut server = make(Side::Server);
        let (mut pending, state) = (Retransmits::default(), ConnState::Established);
        let id = StreamId::new(Side::Client, Dir::Bi, 0);
        let _ = server
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 4]) }, 4)
            .unwrap();
        println!("observed: stream opened by the peer, not accepted: send_streams = {}", server.send_streams);
        let r = SendStream { id, state: &mut server, pending: &mut pending, conn_state: &state }.finish();
        println!("observed: finish(): {:?}", r);
        let mut buf = Vec::new();
        let metas = server.write_stream_frames(&mut buf, 1000, true);
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            for meta in metas {
                server.received_ack_of(meta);
            }
        }));
        if out.is_err() {
            println!("observed: acknowledgement of the FIN: panicked");
            panic!("acknowledging the FIN panicked");
        }
        println!("observed: acknowledgement of the FIN: send_streams = {}", server.send_streams);
        assert_eq!(server.send_streams, 0, "send_streams wrapped");
        // Accepting the stream afterwards must not count a send half that is already gone
        let accepted = Streams { state: &mut server, conn_state: &state }.accept(Dir::Bi);
        println!("observed: accept(): {:?}; send_streams = {}", accepted, server.send_streams);
        assert_eq!(accepted, Some(id));
        assert_eq!(server.send_streams, 0, "a freed send half was counted");
    }

    // The same through an event. The peer's first frame on bidirectional stream 0 is STOP_SENDING, so the application
    // sees `StreamEvent::Stopped { id }` for a stream it has not accepted. It answers with `reset`, as it would for
    // any stopped stream. Fails on main when the RESET_STREAM is acknowledged.
    #[test]
    fn reset_on_stopped_before_accept() {
        let mut server = make(Side::Server);
        let (mut pending, state) = (Retransmits::default(), ConnState::Established);
        let id = StreamId::new(Side::Client, Dir::Bi, 0);
        server.received_stop_sending(id, 0u32.into());
        let mut stopped = None;
        while let Some(event) = server.poll() {
            println!("observed: event {:?}", event);
            if let StreamEvent::Stopped { id, error_code } = event {
                stopped = Some((id, error_code));
            }
        }
        let (id, code) = stopped.expect("a Stopped event");
        let r = SendStream { id, state: &mut server, pending: &mut pending, conn_state: &state }.reset(code);
        println!("observed: reset(): {:?}; send_streams = {}", r, server.send_streams);
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| server.reset_acked(id)));
        if out.is_err() {
            println!("observed: acknowledgement of the RESET_STREAM: panicked");
            panic!("acknowledging the RESET_STREAM panicked");
        }
        println!("observed: acknowledgement of the RESET_STREAM: send_streams = {}", server.send_streams);
        assert_eq!(server.send_streams, 0, "send_streams wrapped");
    }
