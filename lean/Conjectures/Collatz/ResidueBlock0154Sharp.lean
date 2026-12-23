import Conjectures.Collatz.ResidueBlock0157Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 154.
namespace CollatzBlock0154
open CollatzBlockShared

def cLHS : Nat := 149302299116385594387495849454822272700944374925249
def cRHS : Nat := 187072209578355573530071658587684226515959365500928

private theorem c00 : checkTreeP 243 cLHS cRHS 6 630785 = true := rfl
private theorem c01 : checkTreeP 243 cLHS cRHS 6 (630785 + 64) = true := rfl
private theorem c02 : checkTreeP 243 cLHS cRHS 6 (630785 + 128) = true := rfl
private theorem c03 : checkTreeP 243 cLHS cRHS 6 (630785 + 192) = true := rfl
private theorem c04 : checkTreeP 243 cLHS cRHS 6 (630785 + 256) = true := rfl
private theorem c05 : checkTreeP 243 cLHS cRHS 6 (630785 + 320) = true := rfl
private theorem c06 : checkTreeP 243 cLHS cRHS 6 (630785 + 384) = true := rfl
private theorem c07 : checkTreeP 243 cLHS cRHS 6 (630785 + 448) = true := rfl
private theorem chk0 : checkTreeP 243 cLHS cRHS 9 630785 = true :=
  combine8_6 243 cLHS cRHS 630785 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeP 243 cLHS cRHS 6 631297 = true := rfl
private theorem c11 : checkTreeP 243 cLHS cRHS 6 (631297 + 64) = true := rfl
private theorem c12 : checkTreeP 243 cLHS cRHS 6 (631297 + 128) = true := rfl
private theorem c13 : checkTreeP 243 cLHS cRHS 6 (631297 + 192) = true := rfl
private theorem c14 : checkTreeP 243 cLHS cRHS 6 (631297 + 256) = true := rfl
private theorem c15 : checkTreeP 243 cLHS cRHS 6 (631297 + 320) = true := rfl
private theorem c16 : checkTreeP 243 cLHS cRHS 6 (631297 + 384) = true := rfl
private theorem c17 : checkTreeP 243 cLHS cRHS 6 (631297 + 448) = true := rfl
private theorem chk1 : checkTreeP 243 cLHS cRHS 9 631297 = true :=
  combine8_6 243 cLHS cRHS 631297 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeP 243 cLHS cRHS 6 631809 = true := rfl
private theorem c21 : checkTreeP 243 cLHS cRHS 6 (631809 + 64) = true := rfl
private theorem c22 : checkTreeP 243 cLHS cRHS 6 (631809 + 128) = true := rfl
private theorem c23 : checkTreeP 243 cLHS cRHS 6 (631809 + 192) = true := rfl
private theorem c24 : checkTreeP 243 cLHS cRHS 6 (631809 + 256) = true := rfl
private theorem c25 : checkTreeP 243 cLHS cRHS 6 (631809 + 320) = true := rfl
private theorem c26 : checkTreeP 243 cLHS cRHS 6 (631809 + 384) = true := rfl
private theorem c27 : checkTreeP 243 cLHS cRHS 6 (631809 + 448) = true := rfl
private theorem chk2 : checkTreeP 243 cLHS cRHS 9 631809 = true :=
  combine8_6 243 cLHS cRHS 631809 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeP 243 cLHS cRHS 6 632321 = true := rfl
private theorem c31 : checkTreeP 243 cLHS cRHS 6 (632321 + 64) = true := rfl
private theorem c32 : checkTreeP 243 cLHS cRHS 6 (632321 + 128) = true := rfl
private theorem c33 : checkTreeP 243 cLHS cRHS 6 (632321 + 192) = true := rfl
private theorem c34 : checkTreeP 243 cLHS cRHS 6 (632321 + 256) = true := rfl
private theorem c35 : checkTreeP 243 cLHS cRHS 6 (632321 + 320) = true := rfl
private theorem c36 : checkTreeP 243 cLHS cRHS 6 (632321 + 384) = true := rfl
private theorem c37 : checkTreeP 243 cLHS cRHS 6 (632321 + 448) = true := rfl
private theorem chk3 : checkTreeP 243 cLHS cRHS 9 632321 = true :=
  combine8_6 243 cLHS cRHS 632321 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeP 243 cLHS cRHS 6 632833 = true := rfl
private theorem c41 : checkTreeP 243 cLHS cRHS 6 (632833 + 64) = true := rfl
private theorem c42 : checkTreeP 243 cLHS cRHS 6 (632833 + 128) = true := rfl
private theorem c43 : checkTreeP 243 cLHS cRHS 6 (632833 + 192) = true := rfl
private theorem c44 : checkTreeP 243 cLHS cRHS 6 (632833 + 256) = true := rfl
private theorem c45 : checkTreeP 243 cLHS cRHS 6 (632833 + 320) = true := rfl
private theorem c46 : checkTreeP 243 cLHS cRHS 6 (632833 + 384) = true := rfl
private theorem c47 : checkTreeP 243 cLHS cRHS 6 (632833 + 448) = true := rfl
private theorem chk4 : checkTreeP 243 cLHS cRHS 9 632833 = true :=
  combine8_6 243 cLHS cRHS 632833 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeP 243 cLHS cRHS 6 633345 = true := rfl
private theorem c51 : checkTreeP 243 cLHS cRHS 6 (633345 + 64) = true := rfl
private theorem c52 : checkTreeP 243 cLHS cRHS 6 (633345 + 128) = true := rfl
private theorem c53 : checkTreeP 243 cLHS cRHS 6 (633345 + 192) = true := rfl
private theorem c54 : checkTreeP 243 cLHS cRHS 6 (633345 + 256) = true := rfl
private theorem c55 : checkTreeP 243 cLHS cRHS 6 (633345 + 320) = true := rfl
private theorem c56 : checkTreeP 243 cLHS cRHS 6 (633345 + 384) = true := rfl
private theorem c57 : checkTreeP 243 cLHS cRHS 6 (633345 + 448) = true := rfl
private theorem chk5 : checkTreeP 243 cLHS cRHS 9 633345 = true :=
  combine8_6 243 cLHS cRHS 633345 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeP 243 cLHS cRHS 6 633857 = true := rfl
private theorem c61 : checkTreeP 243 cLHS cRHS 6 (633857 + 64) = true := rfl
private theorem c62 : checkTreeP 243 cLHS cRHS 6 (633857 + 128) = true := rfl
private theorem c63 : checkTreeP 243 cLHS cRHS 6 (633857 + 192) = true := rfl
private theorem c64 : checkTreeP 243 cLHS cRHS 6 (633857 + 256) = true := rfl
private theorem c65 : checkTreeP 243 cLHS cRHS 6 (633857 + 320) = true := rfl
private theorem c66 : checkTreeP 243 cLHS cRHS 6 (633857 + 384) = true := rfl
private theorem c67 : checkTreeP 243 cLHS cRHS 6 (633857 + 448) = true := rfl
private theorem chk6 : checkTreeP 243 cLHS cRHS 9 633857 = true :=
  combine8_6 243 cLHS cRHS 633857 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeP 243 cLHS cRHS 6 634369 = true := rfl
private theorem c71 : checkTreeP 243 cLHS cRHS 6 (634369 + 64) = true := rfl
private theorem c72 : checkTreeP 243 cLHS cRHS 6 (634369 + 128) = true := rfl
private theorem c73 : checkTreeP 243 cLHS cRHS 6 (634369 + 192) = true := rfl
private theorem c74 : checkTreeP 243 cLHS cRHS 6 (634369 + 256) = true := rfl
private theorem c75 : checkTreeP 243 cLHS cRHS 6 (634369 + 320) = true := rfl
private theorem c76 : checkTreeP 243 cLHS cRHS 6 (634369 + 384) = true := rfl
private theorem c77 : checkTreeP 243 cLHS cRHS 6 (634369 + 448) = true := rfl
private theorem chk7 : checkTreeP 243 cLHS cRHS 9 634369 = true :=
  combine8_6 243 cLHS cRHS 634369 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0154

theorem Conjectures.Collatz.ResidueBlock0154Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 633563 = (1, 167, 93) ∧ (run 632161).2.1 = 243 ∧
        (∀ n : Nat, 630785 ≤ n → n ≤ 634880 → (run n).1 = 1 ∧ (run n).2.1 ≤ 243 ∧ 2 ^ (run n).2.1 * (3 ^ 93 * 633563) ≤ 2 ^ 167 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockShared.prove_block step run (fun _ => rfl) (fun _ => rfl) 630785 634880 633563 167 93 632161 243
    CollatzBlock0154.cLHS CollatzBlock0154.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0154.chk0 CollatzBlock0154.chk1 CollatzBlock0154.chk2 CollatzBlock0154.chk3
    CollatzBlock0154.chk4 CollatzBlock0154.chk5 CollatzBlock0154.chk6 CollatzBlock0154.chk7
