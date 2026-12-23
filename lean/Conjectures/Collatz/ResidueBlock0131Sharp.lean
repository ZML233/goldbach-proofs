import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 131.
namespace CollatzBlock0131
open CollatzBlockSafe

def cLHS : Nat := 241613338222991365038540
def cRHS : Nat := 302231454903657293676544

private theorem c00 : checkTreeS 257 cLHS cRHS 6 536577 = true := rfl
private theorem c01 : checkTreeS 257 cLHS cRHS 6 (536577 + 64) = true := rfl
private theorem c02 : checkTreeS 257 cLHS cRHS 6 (536577 + 128) = true := rfl
private theorem c03 : checkTreeS 257 cLHS cRHS 6 (536577 + 192) = true := rfl
private theorem c04 : checkTreeS 257 cLHS cRHS 6 (536577 + 256) = true := rfl
private theorem c05 : checkTreeS 257 cLHS cRHS 6 (536577 + 320) = true := rfl
private theorem c06 : checkTreeS 257 cLHS cRHS 6 (536577 + 384) = true := rfl
private theorem c07 : checkTreeS 257 cLHS cRHS 6 (536577 + 448) = true := rfl
private theorem chk0 : checkTreeS 257 cLHS cRHS 9 536577 = true :=
  combine8S 257 cLHS cRHS 536577 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 257 cLHS cRHS 6 537089 = true := rfl
private theorem c11 : checkTreeS 257 cLHS cRHS 6 (537089 + 64) = true := rfl
private theorem c12 : checkTreeS 257 cLHS cRHS 6 (537089 + 128) = true := rfl
private theorem c13 : checkTreeS 257 cLHS cRHS 6 (537089 + 192) = true := rfl
private theorem c14 : checkTreeS 257 cLHS cRHS 6 (537089 + 256) = true := rfl
private theorem c15 : checkTreeS 257 cLHS cRHS 6 (537089 + 320) = true := rfl
private theorem c16 : checkTreeS 257 cLHS cRHS 6 (537089 + 384) = true := rfl
private theorem c17 : checkTreeS 257 cLHS cRHS 6 (537089 + 448) = true := rfl
private theorem chk1 : checkTreeS 257 cLHS cRHS 9 537089 = true :=
  combine8S 257 cLHS cRHS 537089 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 257 cLHS cRHS 6 537601 = true := rfl
private theorem c21 : checkTreeS 257 cLHS cRHS 6 (537601 + 64) = true := rfl
private theorem c22 : checkTreeS 257 cLHS cRHS 6 (537601 + 128) = true := rfl
private theorem c23 : checkTreeS 257 cLHS cRHS 6 (537601 + 192) = true := rfl
private theorem c24 : checkTreeS 257 cLHS cRHS 6 (537601 + 256) = true := rfl
private theorem c25 : checkTreeS 257 cLHS cRHS 6 (537601 + 320) = true := rfl
private theorem c26 : checkTreeS 257 cLHS cRHS 6 (537601 + 384) = true := rfl
private theorem c27 : checkTreeS 257 cLHS cRHS 6 (537601 + 448) = true := rfl
private theorem chk2 : checkTreeS 257 cLHS cRHS 9 537601 = true :=
  combine8S 257 cLHS cRHS 537601 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 257 cLHS cRHS 6 538113 = true := rfl
private theorem c31 : checkTreeS 257 cLHS cRHS 6 (538113 + 64) = true := rfl
private theorem c32 : checkTreeS 257 cLHS cRHS 6 (538113 + 128) = true := rfl
private theorem c33 : checkTreeS 257 cLHS cRHS 6 (538113 + 192) = true := rfl
private theorem c34 : checkTreeS 257 cLHS cRHS 6 (538113 + 256) = true := rfl
private theorem c35 : checkTreeS 257 cLHS cRHS 6 (538113 + 320) = true := rfl
private theorem c36 : checkTreeS 257 cLHS cRHS 6 (538113 + 384) = true := rfl
private theorem c37 : checkTreeS 257 cLHS cRHS 6 (538113 + 448) = true := rfl
private theorem chk3 : checkTreeS 257 cLHS cRHS 9 538113 = true :=
  combine8S 257 cLHS cRHS 538113 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 257 cLHS cRHS 6 538625 = true := rfl
private theorem c41 : checkTreeS 257 cLHS cRHS 6 (538625 + 64) = true := rfl
private theorem c42 : checkTreeS 257 cLHS cRHS 6 (538625 + 128) = true := rfl
private theorem c43 : checkTreeS 257 cLHS cRHS 6 (538625 + 192) = true := rfl
private theorem c44 : checkTreeS 257 cLHS cRHS 6 (538625 + 256) = true := rfl
private theorem c45 : checkTreeS 257 cLHS cRHS 6 (538625 + 320) = true := rfl
private theorem c46 : checkTreeS 257 cLHS cRHS 6 (538625 + 384) = true := rfl
private theorem c47 : checkTreeS 257 cLHS cRHS 6 (538625 + 448) = true := rfl
private theorem chk4 : checkTreeS 257 cLHS cRHS 9 538625 = true :=
  combine8S 257 cLHS cRHS 538625 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 257 cLHS cRHS 6 539137 = true := rfl
private theorem c51 : checkTreeS 257 cLHS cRHS 6 (539137 + 64) = true := rfl
private theorem c52 : checkTreeS 257 cLHS cRHS 6 (539137 + 128) = true := rfl
private theorem c53 : checkTreeS 257 cLHS cRHS 6 (539137 + 192) = true := rfl
private theorem c54 : checkTreeS 257 cLHS cRHS 6 (539137 + 256) = true := rfl
private theorem c55 : checkTreeS 257 cLHS cRHS 6 (539137 + 320) = true := rfl
private theorem c56 : checkTreeS 257 cLHS cRHS 6 (539137 + 384) = true := rfl
private theorem c57 : checkTreeS 257 cLHS cRHS 6 (539137 + 448) = true := rfl
private theorem chk5 : checkTreeS 257 cLHS cRHS 9 539137 = true :=
  combine8S 257 cLHS cRHS 539137 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 257 cLHS cRHS 6 539649 = true := rfl
private theorem c61 : checkTreeS 257 cLHS cRHS 6 (539649 + 64) = true := rfl
private theorem c62 : checkTreeS 257 cLHS cRHS 6 (539649 + 128) = true := rfl
private theorem c63 : checkTreeS 257 cLHS cRHS 6 (539649 + 192) = true := rfl
private theorem c64 : checkTreeS 257 cLHS cRHS 6 (539649 + 256) = true := rfl
private theorem c65 : checkTreeS 257 cLHS cRHS 6 (539649 + 320) = true := rfl
private theorem c66 : checkTreeS 257 cLHS cRHS 6 (539649 + 384) = true := rfl
private theorem c67 : checkTreeS 257 cLHS cRHS 6 (539649 + 448) = true := rfl
private theorem chk6 : checkTreeS 257 cLHS cRHS 9 539649 = true :=
  combine8S 257 cLHS cRHS 539649 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 257 cLHS cRHS 6 540161 = true := rfl
private theorem c71 : checkTreeS 257 cLHS cRHS 6 (540161 + 64) = true := rfl
private theorem c72 : checkTreeS 257 cLHS cRHS 6 (540161 + 128) = true := rfl
private theorem c73 : checkTreeS 257 cLHS cRHS 6 (540161 + 192) = true := rfl
private theorem c74 : checkTreeS 257 cLHS cRHS 6 (540161 + 256) = true := rfl
private theorem c75 : checkTreeS 257 cLHS cRHS 6 (540161 + 320) = true := rfl
private theorem c76 : checkTreeS 257 cLHS cRHS 6 (540161 + 384) = true := rfl
private theorem c77 : checkTreeS 257 cLHS cRHS 6 (540161 + 448) = true := rfl
private theorem chk7 : checkTreeS 257 cLHS cRHS 9 540161 = true :=
  combine8S 257 cLHS cRHS 540161 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0131

theorem Conjectures.Collatz.ResidueBlock0131Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 536580 = (1, 78, 37) ∧ (run 540542).2.1 = 257 ∧
        (∀ n : Nat, 536577 ≤ n → n ≤ 540672 → (run n).1 = 1 ∧ (run n).2.1 ≤ 257 ∧ 2 ^ (run n).2.1 * (3 ^ 37 * 536580) ≤ 2 ^ 78 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 536577 540672 536580 78 37 540542 257
    CollatzBlock0131.cLHS CollatzBlock0131.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0131.chk0 CollatzBlock0131.chk1 CollatzBlock0131.chk2 CollatzBlock0131.chk3
    CollatzBlock0131.chk4 CollatzBlock0131.chk5 CollatzBlock0131.chk6 CollatzBlock0131.chk7
