#![no_main]

use std::cell::RefCell;
use std::path::Path;

use libfuzzer_sys::fuzz_target;
use spec_fuzz::Oracles;

thread_local! {
    static SERVER: RefCell<Oracles> = RefCell::new(Oracles::start());
}

fuzz_target!(init: {
    spec_tests::init_fuzz();
    SERVER.with(|_| ());
}, |input: &[u8]| {
    SERVER.with_borrow_mut(|server| {
        spec_tests::fuzz_case(input, Path::new("thirdparty/vectors"), &mut |words| server.ask(words));
    });
});
