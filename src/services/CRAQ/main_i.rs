//! CRAQ protocol service entry point.

use crate::common::framework::args_t::*;
use crate::common::framework::generic_main::*;
use crate::common::native::io_s::*;
use crate::implementation::CRAQ::host::CraqHost;

pub fn craq_main(netc: NetClient, args: Args) -> Result<(), ProtocolError> {
    protocol_main::<CraqHost>(netc, args)
}