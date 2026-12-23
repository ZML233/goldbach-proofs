import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 130.
namespace CollatzBlock0130
open CollatzBlockSafe

def cLHS : Nat := 4665698756629080343796338459206394657438617350481
def cRHS : Nat := 5846006549323611672814739330865132078623730171904

private theorem c00 : checkTreeS 238 cLHS cRHS 6 532481 = true := rfl
private theorem c01 : checkTreeS 238 cLHS cRHS 6 (532481 + 64) = true := rfl
private theorem c02 : checkTreeS 238 cLHS cRHS 6 (532481 + 128) = true := rfl
private theorem c03 : checkTreeS 238 cLHS cRHS 6 (532481 + 192) = true := rfl
private theorem c04 : checkTreeS 238 cLHS cRHS 6 (532481 + 256) = true := rfl
private theorem c05 : checkTreeS 238 cLHS cRHS 6 (532481 + 320) = true := rfl
private theorem c06 : checkTreeS 238 cLHS cRHS 6 (532481 + 384) = true := rfl
private theorem c07 : checkTreeS 238 cLHS cRHS 6 (532481 + 448) = true := rfl
private theorem chk0 : checkTreeS 238 cLHS cRHS 9 532481 = true :=
  combine8S 238 cLHS cRHS 532481 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 238 cLHS cRHS 6 532993 = true := rfl
private theorem c11 : checkTreeS 238 cLHS cRHS 6 (532993 + 64) = true := rfl
private theorem c12 : checkTreeS 238 cLHS cRHS 6 (532993 + 128) = true := rfl
private theorem c13 : checkTreeS 238 cLHS cRHS 6 (532993 + 192) = true := rfl
private theorem c14 : checkTreeS 238 cLHS cRHS 6 (532993 + 256) = true := rfl
private theorem c15 : checkTreeS 238 cLHS cRHS 6 (532993 + 320) = true := rfl
private theorem c16 : checkTreeS 238 cLHS cRHS 6 (532993 + 384) = true := rfl
private theorem c17 : checkTreeS 238 cLHS cRHS 6 (532993 + 448) = true := rfl
private theorem chk1 : checkTreeS 238 cLHS cRHS 9 532993 = true :=
  combine8S 238 cLHS cRHS 532993 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 238 cLHS cRHS 6 533505 = true := rfl
private theorem c21 : checkTreeS 238 cLHS cRHS 6 (533505 + 64) = true := rfl
private theorem c22 : checkTreeS 238 cLHS cRHS 6 (533505 + 128) = true := rfl
private theorem c23 : checkTreeS 238 cLHS cRHS 6 (533505 + 192) = true := rfl
private theorem c24 : checkTreeS 238 cLHS cRHS 6 (533505 + 256) = true := rfl
private theorem c25 : checkTreeS 238 cLHS cRHS 6 (533505 + 320) = true := rfl
private theorem c26 : checkTreeS 238 cLHS cRHS 6 (533505 + 384) = true := rfl
private theorem c27 : checkTreeS 238 cLHS cRHS 6 (533505 + 448) = true := rfl
private theorem chk2 : checkTreeS 238 cLHS cRHS 9 533505 = true :=
  combine8S 238 cLHS cRHS 533505 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 238 cLHS cRHS 6 534017 = true := rfl
private theorem c31 : checkTreeS 238 cLHS cRHS 6 (534017 + 64) = true := rfl
private theorem c32 : checkTreeS 238 cLHS cRHS 6 (534017 + 128) = true := rfl
private theorem c33 : checkTreeS 238 cLHS cRHS 6 (534017 + 192) = true := rfl
private theorem c34 : checkTreeS 238 cLHS cRHS 6 (534017 + 256) = true := rfl
private theorem c35 : checkTreeS 238 cLHS cRHS 6 (534017 + 320) = true := rfl
private theorem c36 : checkTreeS 238 cLHS cRHS 6 (534017 + 384) = true := rfl
private theorem c37 : checkTreeS 238 cLHS cRHS 6 (534017 + 448) = true := rfl
private theorem chk3 : checkTreeS 238 cLHS cRHS 9 534017 = true :=
  combine8S 238 cLHS cRHS 534017 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 238 cLHS cRHS 6 534529 = true := rfl
private theorem c41 : checkTreeS 238 cLHS cRHS 6 (534529 + 64) = true := rfl
private theorem c42 : checkTreeS 238 cLHS cRHS 6 (534529 + 128) = true := rfl
private theorem c43 : checkTreeS 238 cLHS cRHS 6 (534529 + 192) = true := rfl
private theorem c44 : checkTreeS 238 cLHS cRHS 6 (534529 + 256) = true := rfl
private theorem c45 : checkTreeS 238 cLHS cRHS 6 (534529 + 320) = true := rfl
private theorem c46 : checkTreeS 238 cLHS cRHS 6 (534529 + 384) = true := rfl
private theorem c47 : checkTreeS 238 cLHS cRHS 6 (534529 + 448) = true := rfl
private theorem chk4 : checkTreeS 238 cLHS cRHS 9 534529 = true :=
  combine8S 238 cLHS cRHS 534529 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 238 cLHS cRHS 6 535041 = true := rfl
private theorem c51 : checkTreeS 238 cLHS cRHS 6 (535041 + 64) = true := rfl
private theorem c52 : checkTreeS 238 cLHS cRHS 6 (535041 + 128) = true := rfl
private theorem c53 : checkTreeS 238 cLHS cRHS 6 (535041 + 192) = true := rfl
private theorem c54 : checkTreeS 238 cLHS cRHS 6 (535041 + 256) = true := rfl
private theorem c55 : checkTreeS 238 cLHS cRHS 6 (535041 + 320) = true := rfl
private theorem c56 : checkTreeS 238 cLHS cRHS 6 (535041 + 384) = true := rfl
private theorem c57 : checkTreeS 238 cLHS cRHS 6 (535041 + 448) = true := rfl
private theorem chk5 : checkTreeS 238 cLHS cRHS 9 535041 = true :=
  combine8S 238 cLHS cRHS 535041 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 238 cLHS cRHS 6 535553 = true := rfl
private theorem c61 : checkTreeS 238 cLHS cRHS 6 (535553 + 64) = true := rfl
private theorem c62 : checkTreeS 238 cLHS cRHS 6 (535553 + 128) = true := rfl
private theorem c63 : checkTreeS 238 cLHS cRHS 6 (535553 + 192) = true := rfl
private theorem c64 : checkTreeS 238 cLHS cRHS 6 (535553 + 256) = true := rfl
private theorem c65 : checkTreeS 238 cLHS cRHS 6 (535553 + 320) = true := rfl
private theorem c66 : checkTreeS 238 cLHS cRHS 6 (535553 + 384) = true := rfl
private theorem c67 : checkTreeS 238 cLHS cRHS 6 (535553 + 448) = true := rfl
private theorem chk6 : checkTreeS 238 cLHS cRHS 9 535553 = true :=
  combine8S 238 cLHS cRHS 535553 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 238 cLHS cRHS 6 536065 = true := rfl
private theorem c71 : checkTreeS 238 cLHS cRHS 6 (536065 + 64) = true := rfl
private theorem c72 : checkTreeS 238 cLHS cRHS 6 (536065 + 128) = true := rfl
private theorem c73 : checkTreeS 238 cLHS cRHS 6 (536065 + 192) = true := rfl
private theorem c74 : checkTreeS 238 cLHS cRHS 6 (536065 + 256) = true := rfl
private theorem c75 : checkTreeS 238 cLHS cRHS 6 (536065 + 320) = true := rfl
private theorem c76 : checkTreeS 238 cLHS cRHS 6 (536065 + 384) = true := rfl
private theorem c77 : checkTreeS 238 cLHS cRHS 6 (536065 + 448) = true := rfl
private theorem chk7 : checkTreeS 238 cLHS cRHS 9 536065 = true :=
  combine8S 238 cLHS cRHS 536065 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0130

theorem Conjectures.Collatz.ResidueBlock0130Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 534569 = (1, 162, 90) ∧ (run 532715).2.1 = 238 ∧
        (∀ n : Nat, 532481 ≤ n → n ≤ 536576 → (run n).1 = 1 ∧ (run n).2.1 ≤ 238 ∧ 2 ^ (run n).2.1 * (3 ^ 90 * 534569) ≤ 2 ^ 162 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 532481 536576 534569 162 90 532715 238
    CollatzBlock0130.cLHS CollatzBlock0130.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0130.chk0 CollatzBlock0130.chk1 CollatzBlock0130.chk2 CollatzBlock0130.chk3
    CollatzBlock0130.chk4 CollatzBlock0130.chk5 CollatzBlock0130.chk6 CollatzBlock0130.chk7
