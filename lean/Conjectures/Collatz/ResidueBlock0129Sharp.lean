import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 129.
namespace CollatzBlock0129
open CollatzBlockSafe

def cLHS : Nat := 126463713015150598950119113425
def cRHS : Nat := 158456325028528675187087900672

private theorem c00 : checkTreeS 238 cLHS cRHS 6 528385 = true := rfl
private theorem c01 : checkTreeS 238 cLHS cRHS 6 (528385 + 64) = true := rfl
private theorem c02 : checkTreeS 238 cLHS cRHS 6 (528385 + 128) = true := rfl
private theorem c03 : checkTreeS 238 cLHS cRHS 6 (528385 + 192) = true := rfl
private theorem c04 : checkTreeS 238 cLHS cRHS 6 (528385 + 256) = true := rfl
private theorem c05 : checkTreeS 238 cLHS cRHS 6 (528385 + 320) = true := rfl
private theorem c06 : checkTreeS 238 cLHS cRHS 6 (528385 + 384) = true := rfl
private theorem c07 : checkTreeS 238 cLHS cRHS 6 (528385 + 448) = true := rfl
private theorem chk0 : checkTreeS 238 cLHS cRHS 9 528385 = true :=
  combine8S 238 cLHS cRHS 528385 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 238 cLHS cRHS 6 528897 = true := rfl
private theorem c11 : checkTreeS 238 cLHS cRHS 6 (528897 + 64) = true := rfl
private theorem c12 : checkTreeS 238 cLHS cRHS 6 (528897 + 128) = true := rfl
private theorem c13 : checkTreeS 238 cLHS cRHS 6 (528897 + 192) = true := rfl
private theorem c14 : checkTreeS 238 cLHS cRHS 6 (528897 + 256) = true := rfl
private theorem c15 : checkTreeS 238 cLHS cRHS 6 (528897 + 320) = true := rfl
private theorem c16 : checkTreeS 238 cLHS cRHS 6 (528897 + 384) = true := rfl
private theorem c17 : checkTreeS 238 cLHS cRHS 6 (528897 + 448) = true := rfl
private theorem chk1 : checkTreeS 238 cLHS cRHS 9 528897 = true :=
  combine8S 238 cLHS cRHS 528897 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 238 cLHS cRHS 6 529409 = true := rfl
private theorem c21 : checkTreeS 238 cLHS cRHS 6 (529409 + 64) = true := rfl
private theorem c22 : checkTreeS 238 cLHS cRHS 6 (529409 + 128) = true := rfl
private theorem c23 : checkTreeS 238 cLHS cRHS 6 (529409 + 192) = true := rfl
private theorem c24 : checkTreeS 238 cLHS cRHS 6 (529409 + 256) = true := rfl
private theorem c25 : checkTreeS 238 cLHS cRHS 6 (529409 + 320) = true := rfl
private theorem c26 : checkTreeS 238 cLHS cRHS 6 (529409 + 384) = true := rfl
private theorem c27 : checkTreeS 238 cLHS cRHS 6 (529409 + 448) = true := rfl
private theorem chk2 : checkTreeS 238 cLHS cRHS 9 529409 = true :=
  combine8S 238 cLHS cRHS 529409 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 238 cLHS cRHS 6 529921 = true := rfl
private theorem c31 : checkTreeS 238 cLHS cRHS 6 (529921 + 64) = true := rfl
private theorem c32 : checkTreeS 238 cLHS cRHS 6 (529921 + 128) = true := rfl
private theorem c33 : checkTreeS 238 cLHS cRHS 6 (529921 + 192) = true := rfl
private theorem c34 : checkTreeS 238 cLHS cRHS 6 (529921 + 256) = true := rfl
private theorem c35 : checkTreeS 238 cLHS cRHS 6 (529921 + 320) = true := rfl
private theorem c36 : checkTreeS 238 cLHS cRHS 6 (529921 + 384) = true := rfl
private theorem c37 : checkTreeS 238 cLHS cRHS 6 (529921 + 448) = true := rfl
private theorem chk3 : checkTreeS 238 cLHS cRHS 9 529921 = true :=
  combine8S 238 cLHS cRHS 529921 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 238 cLHS cRHS 6 530433 = true := rfl
private theorem c41 : checkTreeS 238 cLHS cRHS 6 (530433 + 64) = true := rfl
private theorem c42 : checkTreeS 238 cLHS cRHS 6 (530433 + 128) = true := rfl
private theorem c43 : checkTreeS 238 cLHS cRHS 6 (530433 + 192) = true := rfl
private theorem c44 : checkTreeS 238 cLHS cRHS 6 (530433 + 256) = true := rfl
private theorem c45 : checkTreeS 238 cLHS cRHS 6 (530433 + 320) = true := rfl
private theorem c46 : checkTreeS 238 cLHS cRHS 6 (530433 + 384) = true := rfl
private theorem c47 : checkTreeS 238 cLHS cRHS 6 (530433 + 448) = true := rfl
private theorem chk4 : checkTreeS 238 cLHS cRHS 9 530433 = true :=
  combine8S 238 cLHS cRHS 530433 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 238 cLHS cRHS 6 530945 = true := rfl
private theorem c51 : checkTreeS 238 cLHS cRHS 6 (530945 + 64) = true := rfl
private theorem c52 : checkTreeS 238 cLHS cRHS 6 (530945 + 128) = true := rfl
private theorem c53 : checkTreeS 238 cLHS cRHS 6 (530945 + 192) = true := rfl
private theorem c54 : checkTreeS 238 cLHS cRHS 6 (530945 + 256) = true := rfl
private theorem c55 : checkTreeS 238 cLHS cRHS 6 (530945 + 320) = true := rfl
private theorem c56 : checkTreeS 238 cLHS cRHS 6 (530945 + 384) = true := rfl
private theorem c57 : checkTreeS 238 cLHS cRHS 6 (530945 + 448) = true := rfl
private theorem chk5 : checkTreeS 238 cLHS cRHS 9 530945 = true :=
  combine8S 238 cLHS cRHS 530945 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 238 cLHS cRHS 6 531457 = true := rfl
private theorem c61 : checkTreeS 238 cLHS cRHS 6 (531457 + 64) = true := rfl
private theorem c62 : checkTreeS 238 cLHS cRHS 6 (531457 + 128) = true := rfl
private theorem c63 : checkTreeS 238 cLHS cRHS 6 (531457 + 192) = true := rfl
private theorem c64 : checkTreeS 238 cLHS cRHS 6 (531457 + 256) = true := rfl
private theorem c65 : checkTreeS 238 cLHS cRHS 6 (531457 + 320) = true := rfl
private theorem c66 : checkTreeS 238 cLHS cRHS 6 (531457 + 384) = true := rfl
private theorem c67 : checkTreeS 238 cLHS cRHS 6 (531457 + 448) = true := rfl
private theorem chk6 : checkTreeS 238 cLHS cRHS 9 531457 = true :=
  combine8S 238 cLHS cRHS 531457 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 238 cLHS cRHS 6 531969 = true := rfl
private theorem c71 : checkTreeS 238 cLHS cRHS 6 (531969 + 64) = true := rfl
private theorem c72 : checkTreeS 238 cLHS cRHS 6 (531969 + 128) = true := rfl
private theorem c73 : checkTreeS 238 cLHS cRHS 6 (531969 + 192) = true := rfl
private theorem c74 : checkTreeS 238 cLHS cRHS 6 (531969 + 256) = true := rfl
private theorem c75 : checkTreeS 238 cLHS cRHS 6 (531969 + 320) = true := rfl
private theorem c76 : checkTreeS 238 cLHS cRHS 6 (531969 + 384) = true := rfl
private theorem c77 : checkTreeS 238 cLHS cRHS 6 (531969 + 448) = true := rfl
private theorem chk7 : checkTreeS 238 cLHS cRHS 9 531969 = true :=
  combine8S 238 cLHS cRHS 531969 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0129

theorem Conjectures.Collatz.ResidueBlock0129Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 528475 = (1, 97, 49) ∧ (run 528895).2.1 = 238 ∧
        (∀ n : Nat, 528385 ≤ n → n ≤ 532480 → (run n).1 = 1 ∧ (run n).2.1 ≤ 238 ∧ 2 ^ (run n).2.1 * (3 ^ 49 * 528475) ≤ 2 ^ 97 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 528385 532480 528475 97 49 528895 238
    CollatzBlock0129.cLHS CollatzBlock0129.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0129.chk0 CollatzBlock0129.chk1 CollatzBlock0129.chk2 CollatzBlock0129.chk3
    CollatzBlock0129.chk4 CollatzBlock0129.chk5 CollatzBlock0129.chk6 CollatzBlock0129.chk7
