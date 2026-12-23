import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 110.
namespace CollatzBlock0110
open CollatzBlockSafe

def cLHS : Nat := 7537552458434899857792
def cRHS : Nat := 9444732965739290427392

private theorem c00 : checkTreeS 244 cLHS cRHS 6 450561 = true := rfl
private theorem c01 : checkTreeS 244 cLHS cRHS 6 (450561 + 64) = true := rfl
private theorem c02 : checkTreeS 244 cLHS cRHS 6 (450561 + 128) = true := rfl
private theorem c03 : checkTreeS 244 cLHS cRHS 6 (450561 + 192) = true := rfl
private theorem c04 : checkTreeS 244 cLHS cRHS 6 (450561 + 256) = true := rfl
private theorem c05 : checkTreeS 244 cLHS cRHS 6 (450561 + 320) = true := rfl
private theorem c06 : checkTreeS 244 cLHS cRHS 6 (450561 + 384) = true := rfl
private theorem c07 : checkTreeS 244 cLHS cRHS 6 (450561 + 448) = true := rfl
private theorem chk0 : checkTreeS 244 cLHS cRHS 9 450561 = true :=
  combine8S 244 cLHS cRHS 450561 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 244 cLHS cRHS 6 451073 = true := rfl
private theorem c11 : checkTreeS 244 cLHS cRHS 6 (451073 + 64) = true := rfl
private theorem c12 : checkTreeS 244 cLHS cRHS 6 (451073 + 128) = true := rfl
private theorem c13 : checkTreeS 244 cLHS cRHS 6 (451073 + 192) = true := rfl
private theorem c14 : checkTreeS 244 cLHS cRHS 6 (451073 + 256) = true := rfl
private theorem c15 : checkTreeS 244 cLHS cRHS 6 (451073 + 320) = true := rfl
private theorem c16 : checkTreeS 244 cLHS cRHS 6 (451073 + 384) = true := rfl
private theorem c17 : checkTreeS 244 cLHS cRHS 6 (451073 + 448) = true := rfl
private theorem chk1 : checkTreeS 244 cLHS cRHS 9 451073 = true :=
  combine8S 244 cLHS cRHS 451073 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 244 cLHS cRHS 6 451585 = true := rfl
private theorem c21 : checkTreeS 244 cLHS cRHS 6 (451585 + 64) = true := rfl
private theorem c22 : checkTreeS 244 cLHS cRHS 6 (451585 + 128) = true := rfl
private theorem c23 : checkTreeS 244 cLHS cRHS 6 (451585 + 192) = true := rfl
private theorem c24 : checkTreeS 244 cLHS cRHS 6 (451585 + 256) = true := rfl
private theorem c25 : checkTreeS 244 cLHS cRHS 6 (451585 + 320) = true := rfl
private theorem c26 : checkTreeS 244 cLHS cRHS 6 (451585 + 384) = true := rfl
private theorem c27 : checkTreeS 244 cLHS cRHS 6 (451585 + 448) = true := rfl
private theorem chk2 : checkTreeS 244 cLHS cRHS 9 451585 = true :=
  combine8S 244 cLHS cRHS 451585 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 244 cLHS cRHS 6 452097 = true := rfl
private theorem c31 : checkTreeS 244 cLHS cRHS 6 (452097 + 64) = true := rfl
private theorem c32 : checkTreeS 244 cLHS cRHS 6 (452097 + 128) = true := rfl
private theorem c33 : checkTreeS 244 cLHS cRHS 6 (452097 + 192) = true := rfl
private theorem c34 : checkTreeS 244 cLHS cRHS 6 (452097 + 256) = true := rfl
private theorem c35 : checkTreeS 244 cLHS cRHS 6 (452097 + 320) = true := rfl
private theorem c36 : checkTreeS 244 cLHS cRHS 6 (452097 + 384) = true := rfl
private theorem c37 : checkTreeS 244 cLHS cRHS 6 (452097 + 448) = true := rfl
private theorem chk3 : checkTreeS 244 cLHS cRHS 9 452097 = true :=
  combine8S 244 cLHS cRHS 452097 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 244 cLHS cRHS 6 452609 = true := rfl
private theorem c41 : checkTreeS 244 cLHS cRHS 6 (452609 + 64) = true := rfl
private theorem c42 : checkTreeS 244 cLHS cRHS 6 (452609 + 128) = true := rfl
private theorem c43 : checkTreeS 244 cLHS cRHS 6 (452609 + 192) = true := rfl
private theorem c44 : checkTreeS 244 cLHS cRHS 6 (452609 + 256) = true := rfl
private theorem c45 : checkTreeS 244 cLHS cRHS 6 (452609 + 320) = true := rfl
private theorem c46 : checkTreeS 244 cLHS cRHS 6 (452609 + 384) = true := rfl
private theorem c47 : checkTreeS 244 cLHS cRHS 6 (452609 + 448) = true := rfl
private theorem chk4 : checkTreeS 244 cLHS cRHS 9 452609 = true :=
  combine8S 244 cLHS cRHS 452609 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 244 cLHS cRHS 6 453121 = true := rfl
private theorem c51 : checkTreeS 244 cLHS cRHS 6 (453121 + 64) = true := rfl
private theorem c52 : checkTreeS 244 cLHS cRHS 6 (453121 + 128) = true := rfl
private theorem c53 : checkTreeS 244 cLHS cRHS 6 (453121 + 192) = true := rfl
private theorem c54 : checkTreeS 244 cLHS cRHS 6 (453121 + 256) = true := rfl
private theorem c55 : checkTreeS 244 cLHS cRHS 6 (453121 + 320) = true := rfl
private theorem c56 : checkTreeS 244 cLHS cRHS 6 (453121 + 384) = true := rfl
private theorem c57 : checkTreeS 244 cLHS cRHS 6 (453121 + 448) = true := rfl
private theorem chk5 : checkTreeS 244 cLHS cRHS 9 453121 = true :=
  combine8S 244 cLHS cRHS 453121 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 244 cLHS cRHS 6 453633 = true := rfl
private theorem c61 : checkTreeS 244 cLHS cRHS 6 (453633 + 64) = true := rfl
private theorem c62 : checkTreeS 244 cLHS cRHS 6 (453633 + 128) = true := rfl
private theorem c63 : checkTreeS 244 cLHS cRHS 6 (453633 + 192) = true := rfl
private theorem c64 : checkTreeS 244 cLHS cRHS 6 (453633 + 256) = true := rfl
private theorem c65 : checkTreeS 244 cLHS cRHS 6 (453633 + 320) = true := rfl
private theorem c66 : checkTreeS 244 cLHS cRHS 6 (453633 + 384) = true := rfl
private theorem c67 : checkTreeS 244 cLHS cRHS 6 (453633 + 448) = true := rfl
private theorem chk6 : checkTreeS 244 cLHS cRHS 9 453633 = true :=
  combine8S 244 cLHS cRHS 453633 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 244 cLHS cRHS 6 454145 = true := rfl
private theorem c71 : checkTreeS 244 cLHS cRHS 6 (454145 + 64) = true := rfl
private theorem c72 : checkTreeS 244 cLHS cRHS 6 (454145 + 128) = true := rfl
private theorem c73 : checkTreeS 244 cLHS cRHS 6 (454145 + 192) = true := rfl
private theorem c74 : checkTreeS 244 cLHS cRHS 6 (454145 + 256) = true := rfl
private theorem c75 : checkTreeS 244 cLHS cRHS 6 (454145 + 320) = true := rfl
private theorem c76 : checkTreeS 244 cLHS cRHS 6 (454145 + 384) = true := rfl
private theorem c77 : checkTreeS 244 cLHS cRHS 6 (454145 + 448) = true := rfl
private theorem chk7 : checkTreeS 244 cLHS cRHS 9 454145 = true :=
  combine8S 244 cLHS cRHS 454145 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0110

theorem Conjectures.Collatz.ResidueBlock0110Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 451968 = (1, 73, 34) ∧ (run 450651).2.1 = 244 ∧
        (∀ n : Nat, 450561 ≤ n → n ≤ 454656 → (run n).1 = 1 ∧ (run n).2.1 ≤ 244 ∧ 2 ^ (run n).2.1 * (3 ^ 34 * 451968) ≤ 2 ^ 73 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 450561 454656 451968 73 34 450651 244
    CollatzBlock0110.cLHS CollatzBlock0110.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0110.chk0 CollatzBlock0110.chk1 CollatzBlock0110.chk2 CollatzBlock0110.chk3
    CollatzBlock0110.chk4 CollatzBlock0110.chk5 CollatzBlock0110.chk6 CollatzBlock0110.chk7
