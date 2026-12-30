mutual
  inductive LeftType where
    | mk
  inductive RightType where
    | mk : LeftType → Fin (sorryAx Nat false) → RightType
end
