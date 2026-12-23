import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 132.
namespace CollatzBlock0132
open CollatzBlockSafe

def cLHS : Nat := 8899159038956061526407714299831320617173985
def cRHS : Nat := 11150372599265311570767859136324180752990208

private theorem c00 : checkTreeS 230 cLHS cRHS 6 540673 = true := rfl
private theorem c01 : checkTreeS 230 cLHS cRHS 6 (540673 + 64) = true := rfl
private theorem c02 : checkTreeS 230 cLHS cRHS 6 (540673 + 128) = true := rfl
private theorem c03 : checkTreeS 230 cLHS cRHS 6 (540673 + 192) = true := rfl
private theorem c04 : checkTreeS 230 cLHS cRHS 6 (540673 + 256) = true := rfl
private theorem c05 : checkTreeS 230 cLHS cRHS 6 (540673 + 320) = true := rfl
private theorem c06 : checkTreeS 230 cLHS cRHS 6 (540673 + 384) = true := rfl
private theorem c07 : checkTreeS 230 cLHS cRHS 6 (540673 + 448) = true := rfl
private theorem chk0 : checkTreeS 230 cLHS cRHS 9 540673 = true :=
  combine8S 230 cLHS cRHS 540673 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 230 cLHS cRHS 6 541185 = true := rfl
private theorem c11 : checkTreeS 230 cLHS cRHS 6 (541185 + 64) = true := rfl
private theorem c12 : checkTreeS 230 cLHS cRHS 6 (541185 + 128) = true := rfl
private theorem c13 : checkTreeS 230 cLHS cRHS 6 (541185 + 192) = true := rfl
private theorem c14 : checkTreeS 230 cLHS cRHS 6 (541185 + 256) = true := rfl
private theorem c15 : checkTreeS 230 cLHS cRHS 6 (541185 + 320) = true := rfl
private theorem c16 : checkTreeS 230 cLHS cRHS 6 (541185 + 384) = true := rfl
private theorem c17 : checkTreeS 230 cLHS cRHS 6 (541185 + 448) = true := rfl
private theorem chk1 : checkTreeS 230 cLHS cRHS 9 541185 = true :=
  combine8S 230 cLHS cRHS 541185 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 230 cLHS cRHS 6 541697 = true := rfl
private theorem c21 : checkTreeS 230 cLHS cRHS 6 (541697 + 64) = true := rfl
private theorem c22 : checkTreeS 230 cLHS cRHS 6 (541697 + 128) = true := rfl
private theorem c23 : checkTreeS 230 cLHS cRHS 6 (541697 + 192) = true := rfl
private theorem c24 : checkTreeS 230 cLHS cRHS 6 (541697 + 256) = true := rfl
private theorem c25 : checkTreeS 230 cLHS cRHS 6 (541697 + 320) = true := rfl
private theorem c26 : checkTreeS 230 cLHS cRHS 6 (541697 + 384) = true := rfl
private theorem c27 : checkTreeS 230 cLHS cRHS 6 (541697 + 448) = true := rfl
private theorem chk2 : checkTreeS 230 cLHS cRHS 9 541697 = true :=
  combine8S 230 cLHS cRHS 541697 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 230 cLHS cRHS 6 542209 = true := rfl
private theorem c31 : checkTreeS 230 cLHS cRHS 6 (542209 + 64) = true := rfl
private theorem c32 : checkTreeS 230 cLHS cRHS 6 (542209 + 128) = true := rfl
private theorem c33 : checkTreeS 230 cLHS cRHS 6 (542209 + 192) = true := rfl
private theorem c34 : checkTreeS 230 cLHS cRHS 6 (542209 + 256) = true := rfl
private theorem c35 : checkTreeS 230 cLHS cRHS 6 (542209 + 320) = true := rfl
private theorem c36 : checkTreeS 230 cLHS cRHS 6 (542209 + 384) = true := rfl
private theorem c37 : checkTreeS 230 cLHS cRHS 6 (542209 + 448) = true := rfl
private theorem chk3 : checkTreeS 230 cLHS cRHS 9 542209 = true :=
  combine8S 230 cLHS cRHS 542209 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 230 cLHS cRHS 6 542721 = true := rfl
private theorem c41 : checkTreeS 230 cLHS cRHS 6 (542721 + 64) = true := rfl
private theorem c42 : checkTreeS 230 cLHS cRHS 6 (542721 + 128) = true := rfl
private theorem c43 : checkTreeS 230 cLHS cRHS 6 (542721 + 192) = true := rfl
private theorem c44 : checkTreeS 230 cLHS cRHS 6 (542721 + 256) = true := rfl
private theorem c45 : checkTreeS 230 cLHS cRHS 6 (542721 + 320) = true := rfl
private theorem c46 : checkTreeS 230 cLHS cRHS 6 (542721 + 384) = true := rfl
private theorem c47 : checkTreeS 230 cLHS cRHS 6 (542721 + 448) = true := rfl
private theorem chk4 : checkTreeS 230 cLHS cRHS 9 542721 = true :=
  combine8S 230 cLHS cRHS 542721 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 230 cLHS cRHS 6 543233 = true := rfl
private theorem c51 : checkTreeS 230 cLHS cRHS 6 (543233 + 64) = true := rfl
private theorem c52 : checkTreeS 230 cLHS cRHS 6 (543233 + 128) = true := rfl
private theorem c53 : checkTreeS 230 cLHS cRHS 6 (543233 + 192) = true := rfl
private theorem c54 : checkTreeS 230 cLHS cRHS 6 (543233 + 256) = true := rfl
private theorem c55 : checkTreeS 230 cLHS cRHS 6 (543233 + 320) = true := rfl
private theorem c56 : checkTreeS 230 cLHS cRHS 6 (543233 + 384) = true := rfl
private theorem c57 : checkTreeS 230 cLHS cRHS 6 (543233 + 448) = true := rfl
private theorem chk5 : checkTreeS 230 cLHS cRHS 9 543233 = true :=
  combine8S 230 cLHS cRHS 543233 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 230 cLHS cRHS 6 543745 = true := rfl
private theorem c61 : checkTreeS 230 cLHS cRHS 6 (543745 + 64) = true := rfl
private theorem c62 : checkTreeS 230 cLHS cRHS 6 (543745 + 128) = true := rfl
private theorem c63 : checkTreeS 230 cLHS cRHS 6 (543745 + 192) = true := rfl
private theorem c64 : checkTreeS 230 cLHS cRHS 6 (543745 + 256) = true := rfl
private theorem c65 : checkTreeS 230 cLHS cRHS 6 (543745 + 320) = true := rfl
private theorem c66 : checkTreeS 230 cLHS cRHS 6 (543745 + 384) = true := rfl
private theorem c67 : checkTreeS 230 cLHS cRHS 6 (543745 + 448) = true := rfl
private theorem chk6 : checkTreeS 230 cLHS cRHS 9 543745 = true :=
  combine8S 230 cLHS cRHS 543745 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 230 cLHS cRHS 6 544257 = true := rfl
private theorem c71 : checkTreeS 230 cLHS cRHS 6 (544257 + 64) = true := rfl
private theorem c72 : checkTreeS 230 cLHS cRHS 6 (544257 + 128) = true := rfl
private theorem c73 : checkTreeS 230 cLHS cRHS 6 (544257 + 192) = true := rfl
private theorem c74 : checkTreeS 230 cLHS cRHS 6 (544257 + 256) = true := rfl
private theorem c75 : checkTreeS 230 cLHS cRHS 6 (544257 + 320) = true := rfl
private theorem c76 : checkTreeS 230 cLHS cRHS 6 (544257 + 384) = true := rfl
private theorem c77 : checkTreeS 230 cLHS cRHS 6 (544257 + 448) = true := rfl
private theorem chk7 : checkTreeS 230 cLHS cRHS 9 544257 = true :=
  combine8S 230 cLHS cRHS 544257 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0132

theorem Conjectures.Collatz.ResidueBlock0132Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 541865 = (1, 143, 78) ∧ (run 541390).2.1 = 230 ∧
        (∀ n : Nat, 540673 ≤ n → n ≤ 544768 → (run n).1 = 1 ∧ (run n).2.1 ≤ 230 ∧ 2 ^ (run n).2.1 * (3 ^ 78 * 541865) ≤ 2 ^ 143 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 540673 544768 541865 143 78 541390 230
    CollatzBlock0132.cLHS CollatzBlock0132.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0132.chk0 CollatzBlock0132.chk1 CollatzBlock0132.chk2 CollatzBlock0132.chk3
    CollatzBlock0132.chk4 CollatzBlock0132.chk5 CollatzBlock0132.chk6 CollatzBlock0132.chk7
