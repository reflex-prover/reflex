#!/usr/bin/env bash
# Fast iteration with the same source modules. The final check uses src/lib.rs.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
    echo "#![feature(proc_macro_hygiene)]"
    echo '#![allow(non_snake_case, unused_imports, dead_code)]'
    echo '#![verifier::deprecated_postcondition_mut_ref_style(true)]'
    echo 'use vstd::prelude::*; verus! { global size_of usize == '"${PQSEE_USIZE:-8}"'; }'
    echo 'pub mod protocol {'
    for mod in ghost_log_{core,local,node,handle,io,compose,run,exec}; do
        echo "#[path=\"$PWD/src/protocol/$mod.rs\"] pub mod $mod;"
    done
    echo "#[path=\"$PWD/src/protocol/Pqsee/mod.rs\"] pub mod Pqsee; }"
    if test -f src/ports/pqsee/mod.rs; then
        echo "pub mod ports { #[path=\"$PWD/src/ports/pqsee/mod.rs\"] pub mod pqsee; }"
    fi
} >"$tmp/capture.rs"
"${VERUS_BIN:-verus}" --cfg vstd_hash_wf --crate-type=lib "$tmp/capture.rs" "$@"
