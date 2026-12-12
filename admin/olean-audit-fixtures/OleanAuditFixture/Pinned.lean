def fast (n : Nat) : Nat := n
@[implemented_by fast] def slow (n : Nat) : Nat := n
theorem slow_eq_fast : @slow = @fast := rfl
partial def loop (n : Nat) : Nat := if n = 0 then 0 else loop (n - 1)
