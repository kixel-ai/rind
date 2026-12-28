import BvDep
theorem usesBv (x y : BitVec 8) : (x ^^^ y) + 2 * (x &&& y) = x + y := byBv x y
