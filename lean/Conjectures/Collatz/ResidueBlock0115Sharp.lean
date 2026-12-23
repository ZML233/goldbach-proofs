import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 115.
namespace CollatzBlock0115
open CollatzBlockSafe

def cLHS : Nat := 1014478158061073805800780577627
def cRHS : Nat := 1267650600228229401496703205376

private theorem c00 : checkTreeS 241 cLHS cRHS 6 471041 = true := rfl
private theorem c01 : checkTreeS 241 cLHS cRHS 6 (471041 + 64) = true := rfl
private theorem c02 : checkTreeS 241 cLHS cRHS 6 (471041 + 128) = true := rfl
private theorem c03 : checkTreeS 241 cLHS cRHS 6 (471041 + 192) = true := rfl
private theorem c04 : checkTreeS 241 cLHS cRHS 6 (471041 + 256) = true := rfl
private theorem c05 : checkTreeS 241 cLHS cRHS 6 (471041 + 320) = true := rfl
private theorem c06 : checkTreeS 241 cLHS cRHS 6 (471041 + 384) = true := rfl
private theorem c07 : checkTreeS 241 cLHS cRHS 6 (471041 + 448) = true := rfl
private theorem chk0 : checkTreeS 241 cLHS cRHS 9 471041 = true :=
  combine8S 241 cLHS cRHS 471041 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 241 cLHS cRHS 6 471553 = true := rfl
private theorem c11 : checkTreeS 241 cLHS cRHS 6 (471553 + 64) = true := rfl
private theorem c12 : checkTreeS 241 cLHS cRHS 6 (471553 + 128) = true := rfl
private theorem c13 : checkTreeS 241 cLHS cRHS 6 (471553 + 192) = true := rfl
private theorem c14 : checkTreeS 241 cLHS cRHS 6 (471553 + 256) = true := rfl
private theorem c15 : checkTreeS 241 cLHS cRHS 6 (471553 + 320) = true := rfl
private theorem c16 : checkTreeS 241 cLHS cRHS 6 (471553 + 384) = true := rfl
private theorem c17 : checkTreeS 241 cLHS cRHS 6 (471553 + 448) = true := rfl
private theorem chk1 : checkTreeS 241 cLHS cRHS 9 471553 = true :=
  combine8S 241 cLHS cRHS 471553 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 241 cLHS cRHS 6 472065 = true := rfl
private theorem c21 : checkTreeS 241 cLHS cRHS 6 (472065 + 64) = true := rfl
private theorem c22 : checkTreeS 241 cLHS cRHS 6 (472065 + 128) = true := rfl
private theorem c23 : checkTreeS 241 cLHS cRHS 6 (472065 + 192) = true := rfl
private theorem c24 : checkTreeS 241 cLHS cRHS 6 (472065 + 256) = true := rfl
private theorem c25 : checkTreeS 241 cLHS cRHS 6 (472065 + 320) = true := rfl
private theorem c26 : checkTreeS 241 cLHS cRHS 6 (472065 + 384) = true := rfl
private theorem c27 : checkTreeS 241 cLHS cRHS 6 (472065 + 448) = true := rfl
private theorem chk2 : checkTreeS 241 cLHS cRHS 9 472065 = true :=
  combine8S 241 cLHS cRHS 472065 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 241 cLHS cRHS 6 472577 = true := rfl
private theorem c31 : checkTreeS 241 cLHS cRHS 6 (472577 + 64) = true := rfl
private theorem c32 : checkTreeS 241 cLHS cRHS 6 (472577 + 128) = true := rfl
private theorem c33 : checkTreeS 241 cLHS cRHS 6 (472577 + 192) = true := rfl
private theorem c34 : checkTreeS 241 cLHS cRHS 6 (472577 + 256) = true := rfl
private theorem c35 : checkTreeS 241 cLHS cRHS 6 (472577 + 320) = true := rfl
private theorem c36 : checkTreeS 241 cLHS cRHS 6 (472577 + 384) = true := rfl
private theorem c37 : checkTreeS 241 cLHS cRHS 6 (472577 + 448) = true := rfl
private theorem chk3 : checkTreeS 241 cLHS cRHS 9 472577 = true :=
  combine8S 241 cLHS cRHS 472577 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 241 cLHS cRHS 6 473089 = true := rfl
private theorem c41 : checkTreeS 241 cLHS cRHS 6 (473089 + 64) = true := rfl
private theorem c42 : checkTreeS 241 cLHS cRHS 6 (473089 + 128) = true := rfl
private theorem c43 : checkTreeS 241 cLHS cRHS 6 (473089 + 192) = true := rfl
private theorem c44 : checkTreeS 241 cLHS cRHS 6 (473089 + 256) = true := rfl
private theorem c45 : checkTreeS 241 cLHS cRHS 6 (473089 + 320) = true := rfl
private theorem c46 : checkTreeS 241 cLHS cRHS 6 (473089 + 384) = true := rfl
private theorem c47 : checkTreeS 241 cLHS cRHS 6 (473089 + 448) = true := rfl
private theorem chk4 : checkTreeS 241 cLHS cRHS 9 473089 = true :=
  combine8S 241 cLHS cRHS 473089 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 241 cLHS cRHS 6 473601 = true := rfl
private theorem c51 : checkTreeS 241 cLHS cRHS 6 (473601 + 64) = true := rfl
private theorem c52 : checkTreeS 241 cLHS cRHS 6 (473601 + 128) = true := rfl
private theorem c53 : checkTreeS 241 cLHS cRHS 6 (473601 + 192) = true := rfl
private theorem c54 : checkTreeS 241 cLHS cRHS 6 (473601 + 256) = true := rfl
private theorem c55 : checkTreeS 241 cLHS cRHS 6 (473601 + 320) = true := rfl
private theorem c56 : checkTreeS 241 cLHS cRHS 6 (473601 + 384) = true := rfl
private theorem c57 : checkTreeS 241 cLHS cRHS 6 (473601 + 448) = true := rfl
private theorem chk5 : checkTreeS 241 cLHS cRHS 9 473601 = true :=
  combine8S 241 cLHS cRHS 473601 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 241 cLHS cRHS 6 474113 = true := rfl
private theorem c61 : checkTreeS 241 cLHS cRHS 6 (474113 + 64) = true := rfl
private theorem c62 : checkTreeS 241 cLHS cRHS 6 (474113 + 128) = true := rfl
private theorem c63 : checkTreeS 241 cLHS cRHS 6 (474113 + 192) = true := rfl
private theorem c64 : checkTreeS 241 cLHS cRHS 6 (474113 + 256) = true := rfl
private theorem c65 : checkTreeS 241 cLHS cRHS 6 (474113 + 320) = true := rfl
private theorem c66 : checkTreeS 241 cLHS cRHS 6 (474113 + 384) = true := rfl
private theorem c67 : checkTreeS 241 cLHS cRHS 6 (474113 + 448) = true := rfl
private theorem chk6 : checkTreeS 241 cLHS cRHS 9 474113 = true :=
  combine8S 241 cLHS cRHS 474113 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 241 cLHS cRHS 6 474625 = true := rfl
private theorem c71 : checkTreeS 241 cLHS cRHS 6 (474625 + 64) = true := rfl
private theorem c72 : checkTreeS 241 cLHS cRHS 6 (474625 + 128) = true := rfl
private theorem c73 : checkTreeS 241 cLHS cRHS 6 (474625 + 192) = true := rfl
private theorem c74 : checkTreeS 241 cLHS cRHS 6 (474625 + 256) = true := rfl
private theorem c75 : checkTreeS 241 cLHS cRHS 6 (474625 + 320) = true := rfl
private theorem c76 : checkTreeS 241 cLHS cRHS 6 (474625 + 384) = true := rfl
private theorem c77 : checkTreeS 241 cLHS cRHS 6 (474625 + 448) = true := rfl
private theorem chk7 : checkTreeS 241 cLHS cRHS 9 474625 = true :=
  combine8S 241 cLHS cRHS 474625 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0115

theorem Conjectures.Collatz.ResidueBlock0115Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 471041 = (1, 100, 51) ∧ (run 474121).2.1 = 241 ∧
        (∀ n : Nat, 471041 ≤ n → n ≤ 475136 → (run n).1 = 1 ∧ (run n).2.1 ≤ 241 ∧ 2 ^ (run n).2.1 * (3 ^ 51 * 471041) ≤ 2 ^ 100 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 471041 475136 471041 100 51 474121 241
    CollatzBlock0115.cLHS CollatzBlock0115.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0115.chk0 CollatzBlock0115.chk1 CollatzBlock0115.chk2 CollatzBlock0115.chk3
    CollatzBlock0115.chk4 CollatzBlock0115.chk5 CollatzBlock0115.chk6 CollatzBlock0115.chk7
