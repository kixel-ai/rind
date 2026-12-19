module
public import Std.Tactic.BVDecide
public section

@[expose] def fast (n : Nat) : Nat := n
@[expose, implemented_by fast] def slow (n : Nat) : Nat := n
theorem slow_eq_fast : @slow = @fast := rfl
partial def loop (n : Nat) : Nat := if n = 0 then 0 else loop (n - 1)
private partial def nested (n : Nat) : Nat := go n
where
  go (m : Nat) : Nat := if m = 0 then 0 else go (m - 1)

inductive Algorithm | first | second
def total (x : Nat) : Nat := if h : x > 0 then total (x - 1) else 0
termination_by x
theorem reflection (x : BitVec 4) : x + x = x * 2 := by bv_decide
