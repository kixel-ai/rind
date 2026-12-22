#!/usr/bin/env bash
PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH exec timeout 300 python3 admin/test-lean-dependencies
