// Compiled by rustc, separately from the verified crate.
use capture::ports::pqsee::capture::{tcp as port_tcp, udp as port_udp, tls as port_tls};
use port_tls::{Handler, HandshakeError};
use std::{collections::BTreeMap, io};
#[path="src/pqsee-rs/src/capture/handshake.rs"]
mod handshake;

#[derive(Default, Clone, Debug, PartialEq)]
struct Ctx {
    mode: u8,
    calls: Vec<(bool, u8, Vec<u8>)>,
    events: std::cell::RefCell<Vec<(bool,u8)>>,
}
impl Ctx {
    fn outcome(&mut self, d: bool, ty:u8, b:&[u8], stopped:&mut bool, flipped:&mut bool)
        -> Result<(),HandshakeError> {
        self.calls.push((d,ty,b.to_vec()));
        *flipped ^= ty == 1;
        match self.mode {
            1 => *stopped = true,
            2 | 3 => return Err(HandshakeError::Malformed),
            4 => return Err(HandshakeError::Io(())),
            _ => {}
        }
        Ok(())
    }
}
impl Handler for Ctx {
    fn handshake_message(&mut self, d: bool, ty:u8, b:&[u8], stopped:&mut bool, flipped:&mut bool,
        _: vstd::prelude::Ghost<capture::ports::pqsee::coupling::Journal>) -> Result<(),HandshakeError> {
        self.outcome(d,ty,b,stopped,flipped)
    }
    fn violation(&mut self, _:bool) -> Result<(),()> { if self.mode == 3 {Err(())} else {Ok(())} }
    fn handshake_message_event(&mut self,d:bool,ty:u8) {self.events.borrow_mut().push((d,ty));}
}

mod original {
    use super::*;
    use capture::ports::pqsee::coupling::{TcpPort,TlsPort,QuicPort};
    // INSERT pending
    // INSERT limit
    // INSERT tcp
    // INSERT udp
    #[derive(Default)]
    struct Tls { handshake:[Vec<u8>;2], stopped:bool, flipped:bool }
    enum HandshakeError { Io(io::Error), Malformed }
    impl Tls {
        // INSERT tls
        fn handshake_message(&mut self,ctx:&mut Ctx,d:bool,ty:u8,b:&[u8]) -> Result<(),HandshakeError> {
            ctx.outcome(d,ty,b,&mut self.stopped,&mut self.flipped).map_err(|e| match e {
                port_tls::HandshakeError::Malformed => HandshakeError::Malformed,
                port_tls::HandshakeError::Io(()) => HandshakeError::Io(io::Error::other("body")),
            })
        }
        fn violation(&mut self,ctx:&mut Ctx,skip:bool) -> io::Result<()> {
            ctx.violation(skip).map_err(|_|io::Error::other("report"))
        }
        fn handshake_message_event(&mut self,ctx:&Ctx,d:bool,ty:u8) {ctx.events.borrow_mut().push((d,ty));}
    }
    fn tcp(seq:Option<u32>, calls:&[(u32,Vec<u8>)]) {
        let mut x=Endpoint{next_seq:seq,..Default::default()};
        let mut y=TcpPort::new(seq);
        for (n,b) in calls {
            assert_eq!(x.accept(*n,b),y.accept(*n,b));
            assert_eq!((x.next_seq,x.next,x.lost,x.size,x.pending_bytes),
                (y.core.next_seq,y.core.next,y.core.lost,y.core.size,y.core.pending_bytes));
            if calls.len()<1000 {assert_eq!(x.pending,y.core.pending);}
        }
        assert_eq!(x.pending,y.core.pending);
    }
    fn udp(calls:&[(u64,Vec<u8>)]) {
        let mut x=CryptoSink::default();
        let mut y=QuicPort::new();
        for (n,b) in calls {
            let (mut a,mut c)=(vec![],vec![]);
            assert_eq!(x.write(*n,b,&mut a),y.write(*n,b,&mut c));
            assert_eq!(a,c);
            assert_eq!((x.delivered,x.length,x.forwarded,x.finished,&x.header,&x.pending),
                (y.core.delivered,y.core.length,y.core.forwarded,y.core.finished,&y.core.header,&y.core.pending));
        }
    }
    fn tls(calls:&[(bool,Vec<u8>,u8)]) {
        let (mut x,mut y)=(Tls::default(),TlsPort::new());
        let (mut a,mut b)=(Ctx::default(),Ctx::default());
        for (side,data,mode) in calls {
            a.mode=*mode; b.mode=*mode;
            let f=x.handshake_data(&mut a,*side,data);
            let g=y.handshake_data(&mut b,*side,data);
            assert_eq!(f.is_err(),g.is_err());
            assert_eq!(a,b);
            assert_eq!((&x.handshake,x.stopped,x.flipped),(&y.core.handshake,y.core.stopped,y.core.flipped));
            if x.stopped || f.is_err() { break; }
        }
    }
    pub fn run() {
        tcp(None,&[(1,vec![2])]);
        tcp(Some(0),&[(3,vec![0;MAX_PENDING]),(3,vec![1]),(0,vec![2,3,4])]);
        // Longer and shorter copies of a held segment, with other bytes, then the gap closes.
        tcp(Some(0),&[(5,vec![1;3]),(5,vec![2;6]),(5,vec![3;2]),(5,vec![4;6]),(5,vec![5;9]),(0,vec![6;5])]);
        // A copy that takes the held bytes to the limit, and one byte past it.
        tcp(Some(0),&[(1,vec![1;9]),(1,vec![2;MAX_PENDING-96]),(1,vec![3;9]),(0,vec![4])]);
        tcp(Some(0),&[(1,vec![1;9]),(1,vec![2;MAX_PENDING-95]),(0,vec![4])]);
        // One-byte segments until their overhead uses up the budget.
        tcp(Some(0),&(0..MAX_PENDING as u32/97+2).map(|i|(2+2*i,vec![7])).collect::<Vec<_>>());
        udp(&[(0,vec![1,0,0x40,0xfd]),(4,vec![65]),(5,vec![66])]);
        udp(&[(0,vec![1,0,0x40,0xfc]),(4,vec![0xff;16636])]);
        for mode in 0..5 {
            for split in 0..=10 {
                let data=[1,0,0,2,4,5,14,0,0,0];
                tls(&[(false,vec![3,0],0),(true,data[..split].to_vec(),mode),
                    (true,data[split..].to_vec(),mode),(false,vec![0,0],mode)]);
            }
        }
        let mut seed=123456789u64;
        let mut rand=|| {seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;seed};
        for i in 0..1000 {
            let base=if i%2==0 {u32::MAX-9} else {rand() as u32};
            let (mut t,mut q,mut l)=(vec![],vec![],vec![]);
            for j in 0..24 {
                let n=if j==15 {0} else {rand()%80};
                let b:Vec<u8>=(0..1+rand()%19).map(|_|rand() as u8).collect();
                t.push((base.wrapping_add(n as u32),b.clone()));
                q.push((n,b.clone()));
                let mut frame=vec![rand() as u8,0,0,b.len() as u8];
                frame.extend(b);
                let k=rand() as usize%frame.len();
                let d=rand()%2==0;
                l.push((d,frame[..k].to_vec(),0));
                l.push((d,frame[k..].to_vec(),0));
            }
            q.insert(5,(0,vec![1,0,0,17]));
            tcp(Some(base),&t); udp(&q); tls(&l);
        }
        println!("Matched 1,006 TCP, 1,002 QUIC and 1,055 TLS sequences");
    }
}
fn main(){original::run();}
