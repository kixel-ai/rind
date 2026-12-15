#![no_main]

use std::cell::RefCell;
use std::path::Path;

use libfuzzer_sys::fuzz_target;
use spec_fuzz::Server;

thread_local! {
    static SERVER: RefCell<Server> = RefCell::new({
        let path = std::env::var_os("SPEC_FUZZ_SERVER").expect("set SPEC_FUZZ_SERVER to spec-server");
        Server::start(Path::new(&path))
            .unwrap_or_else(|e| panic!("cannot start {}: {e}", Path::new(&path).display()))
    });
}

fuzz_target!(init: {
    spec_tests::init_fuzz();
    SERVER.with(|_| ());
}, |input: &[u8]| {
    SERVER.with_borrow_mut(|server| {
        spec_tests::fuzz_case(input, Path::new("thirdparty/vectors"), &mut |words| server.ask(words));
    });
});
