import Conjectures.Collatz.ResidueBlock0157Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 153.
namespace CollatzBlock0153
open CollatzBlockShared

def cLHS : Nat := 4050219637408189330861860322224
def cRHS : Nat := 5070602400912917605986812821504

private theorem c00 : checkTreeP 216 cLHS cRHS 6 626689 = true := rfl
private theorem c01 : checkTreeP 216 cLHS cRHS 6 (626689 + 64) = true := rfl
private theorem c02 : checkTreeP 216 cLHS cRHS 6 (626689 + 128) = true := rfl
private theorem c03 : checkTreeP 216 cLHS cRHS 6 (626689 + 192) = true := rfl
private theorem c04 : checkTreeP 216 cLHS cRHS 6 (626689 + 256) = true := rfl
private theorem c05 : checkTreeP 216 cLHS cRHS 6 (626689 + 320) = true := rfl
private theorem c06 : checkTreeP 216 cLHS cRHS 6 (626689 + 384) = true := rfl
private theorem c07 : checkTreeP 216 cLHS cRHS 6 (626689 + 448) = true := rfl
private theorem chk0 : checkTreeP 216 cLHS cRHS 9 626689 = true :=
  combine8_6 216 cLHS cRHS 626689 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeP 216 cLHS cRHS 6 627201 = true := rfl
private theorem c11 : checkTreeP 216 cLHS cRHS 6 (627201 + 64) = true := rfl
private theorem c12 : checkTreeP 216 cLHS cRHS 6 (627201 + 128) = true := rfl
private theorem c13 : checkTreeP 216 cLHS cRHS 6 (627201 + 192) = true := rfl
private theorem c14 : checkTreeP 216 cLHS cRHS 6 (627201 + 256) = true := rfl
private theorem c15 : checkTreeP 216 cLHS cRHS 6 (627201 + 320) = true := rfl
private theorem c16 : checkTreeP 216 cLHS cRHS 6 (627201 + 384) = true := rfl
private theorem c17 : checkTreeP 216 cLHS cRHS 6 (627201 + 448) = true := rfl
private theorem chk1 : checkTreeP 216 cLHS cRHS 9 627201 = true :=
  combine8_6 216 cLHS cRHS 627201 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeP 216 cLHS cRHS 6 627713 = true := rfl
private theorem c21 : checkTreeP 216 cLHS cRHS 6 (627713 + 64) = true := rfl
private theorem c22 : checkTreeP 216 cLHS cRHS 6 (627713 + 128) = true := rfl
private theorem c23 : checkTreeP 216 cLHS cRHS 6 (627713 + 192) = true := rfl
private theorem c24 : checkTreeP 216 cLHS cRHS 6 (627713 + 256) = true := rfl
private theorem c25 : checkTreeP 216 cLHS cRHS 6 (627713 + 320) = true := rfl
private theorem c26 : checkTreeP 216 cLHS cRHS 6 (627713 + 384) = true := rfl
private theorem c27 : checkTreeP 216 cLHS cRHS 6 (627713 + 448) = true := rfl
private theorem chk2 : checkTreeP 216 cLHS cRHS 9 627713 = true :=
  combine8_6 216 cLHS cRHS 627713 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeP 216 cLHS cRHS 6 628225 = true := rfl
private theorem c31 : checkTreeP 216 cLHS cRHS 6 (628225 + 64) = true := rfl
private theorem c32 : checkTreeP 216 cLHS cRHS 6 (628225 + 128) = true := rfl
private theorem c33 : checkTreeP 216 cLHS cRHS 6 (628225 + 192) = true := rfl
private theorem c34 : checkTreeP 216 cLHS cRHS 6 (628225 + 256) = true := rfl
private theorem c35 : checkTreeP 216 cLHS cRHS 6 (628225 + 320) = true := rfl
private theorem c36 : checkTreeP 216 cLHS cRHS 6 (628225 + 384) = true := rfl
private theorem c37 : checkTreeP 216 cLHS cRHS 6 (628225 + 448) = true := rfl
private theorem chk3 : checkTreeP 216 cLHS cRHS 9 628225 = true :=
  combine8_6 216 cLHS cRHS 628225 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeP 216 cLHS cRHS 6 628737 = true := rfl
private theorem c41 : checkTreeP 216 cLHS cRHS 6 (628737 + 64) = true := rfl
private theorem c42 : checkTreeP 216 cLHS cRHS 6 (628737 + 128) = true := rfl
private theorem c43 : checkTreeP 216 cLHS cRHS 6 (628737 + 192) = true := rfl
private theorem c44 : checkTreeP 216 cLHS cRHS 6 (628737 + 256) = true := rfl
private theorem c45 : checkTreeP 216 cLHS cRHS 6 (628737 + 320) = true := rfl
private theorem c46 : checkTreeP 216 cLHS cRHS 6 (628737 + 384) = true := rfl
private theorem c47 : checkTreeP 216 cLHS cRHS 6 (628737 + 448) = true := rfl
private theorem chk4 : checkTreeP 216 cLHS cRHS 9 628737 = true :=
  combine8_6 216 cLHS cRHS 628737 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeP 216 cLHS cRHS 6 629249 = true := rfl
private theorem c51 : checkTreeP 216 cLHS cRHS 6 (629249 + 64) = true := rfl
private theorem c52 : checkTreeP 216 cLHS cRHS 6 (629249 + 128) = true := rfl
private theorem c53 : checkTreeP 216 cLHS cRHS 6 (629249 + 192) = true := rfl
private theorem c54 : checkTreeP 216 cLHS cRHS 6 (629249 + 256) = true := rfl
private theorem c55 : checkTreeP 216 cLHS cRHS 6 (629249 + 320) = true := rfl
private theorem c56 : checkTreeP 216 cLHS cRHS 6 (629249 + 384) = true := rfl
private theorem c57 : checkTreeP 216 cLHS cRHS 6 (629249 + 448) = true := rfl
private theorem chk5 : checkTreeP 216 cLHS cRHS 9 629249 = true :=
  combine8_6 216 cLHS cRHS 629249 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeP 216 cLHS cRHS 6 629761 = true := rfl
private theorem c61 : checkTreeP 216 cLHS cRHS 6 (629761 + 64) = true := rfl
private theorem c62 : checkTreeP 216 cLHS cRHS 6 (629761 + 128) = true := rfl
private theorem c63 : checkTreeP 216 cLHS cRHS 6 (629761 + 192) = true := rfl
private theorem c64 : checkTreeP 216 cLHS cRHS 6 (629761 + 256) = true := rfl
private theorem c65 : checkTreeP 216 cLHS cRHS 6 (629761 + 320) = true := rfl
private theorem c66 : checkTreeP 216 cLHS cRHS 6 (629761 + 384) = true := rfl
private theorem c67 : checkTreeP 216 cLHS cRHS 6 (629761 + 448) = true := rfl
private theorem chk6 : checkTreeP 216 cLHS cRHS 9 629761 = true :=
  combine8_6 216 cLHS cRHS 629761 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeP 216 cLHS cRHS 6 630273 = true := rfl
private theorem c71 : checkTreeP 216 cLHS cRHS 6 (630273 + 64) = true := rfl
private theorem c72 : checkTreeP 216 cLHS cRHS 6 (630273 + 128) = true := rfl
private theorem c73 : checkTreeP 216 cLHS cRHS 6 (630273 + 192) = true := rfl
private theorem c74 : checkTreeP 216 cLHS cRHS 6 (630273 + 256) = true := rfl
private theorem c75 : checkTreeP 216 cLHS cRHS 6 (630273 + 320) = true := rfl
private theorem c76 : checkTreeP 216 cLHS cRHS 6 (630273 + 384) = true := rfl
private theorem c77 : checkTreeP 216 cLHS cRHS 6 (630273 + 448) = true := rfl
private theorem chk7 : checkTreeP 216 cLHS cRHS 9 630273 = true :=
  combine8_6 216 cLHS cRHS 630273 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0153

theorem Conjectures.Collatz.ResidueBlock0153Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 626864 = (1, 102, 52) ∧ (run 627647).2.1 = 216 ∧
        (∀ n : Nat, 626689 ≤ n → n ≤ 630784 → (run n).1 = 1 ∧ (run n).2.1 ≤ 216 ∧ 2 ^ (run n).2.1 * (3 ^ 52 * 626864) ≤ 2 ^ 102 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockShared.prove_block step run (fun _ => rfl) (fun _ => rfl) 626689 630784 626864 102 52 627647 216
    CollatzBlock0153.cLHS CollatzBlock0153.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0153.chk0 CollatzBlock0153.chk1 CollatzBlock0153.chk2 CollatzBlock0153.chk3
    CollatzBlock0153.chk4 CollatzBlock0153.chk5 CollatzBlock0153.chk6 CollatzBlock0153.chk7
