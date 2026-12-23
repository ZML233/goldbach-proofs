import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 152.
namespace CollatzBlock0152
open CollatzBlockSafe

def cLHS : Nat := 4046801725088788420686725166735
def cRHS : Nat := 5070602400912917605986812821504

private theorem c00 : checkTreeS 319 cLHS cRHS 6 622593 = true := rfl
private theorem c01 : checkTreeS 319 cLHS cRHS 6 (622593 + 64) = true := rfl
private theorem c02 : checkTreeS 319 cLHS cRHS 6 (622593 + 128) = true := rfl
private theorem c03 : checkTreeS 319 cLHS cRHS 6 (622593 + 192) = true := rfl
private theorem c04 : checkTreeS 319 cLHS cRHS 6 (622593 + 256) = true := rfl
private theorem c05 : checkTreeS 319 cLHS cRHS 6 (622593 + 320) = true := rfl
private theorem c06 : checkTreeS 319 cLHS cRHS 6 (622593 + 384) = true := rfl
private theorem c07 : checkTreeS 319 cLHS cRHS 6 (622593 + 448) = true := rfl
private theorem chk0 : checkTreeS 319 cLHS cRHS 9 622593 = true :=
  combine8S 319 cLHS cRHS 622593 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 319 cLHS cRHS 6 623105 = true := rfl
private theorem c11 : checkTreeS 319 cLHS cRHS 6 (623105 + 64) = true := rfl
private theorem c12 : checkTreeS 319 cLHS cRHS 6 (623105 + 128) = true := rfl
private theorem c13 : checkTreeS 319 cLHS cRHS 6 (623105 + 192) = true := rfl
private theorem c14 : checkTreeS 319 cLHS cRHS 6 (623105 + 256) = true := rfl
private theorem c15 : checkTreeS 319 cLHS cRHS 6 (623105 + 320) = true := rfl
private theorem c16 : checkTreeS 319 cLHS cRHS 6 (623105 + 384) = true := rfl
private theorem c17 : checkTreeS 319 cLHS cRHS 6 (623105 + 448) = true := rfl
private theorem chk1 : checkTreeS 319 cLHS cRHS 9 623105 = true :=
  combine8S 319 cLHS cRHS 623105 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 319 cLHS cRHS 6 623617 = true := rfl
private theorem c21 : checkTreeS 319 cLHS cRHS 6 (623617 + 64) = true := rfl
private theorem c22 : checkTreeS 319 cLHS cRHS 6 (623617 + 128) = true := rfl
private theorem c23 : checkTreeS 319 cLHS cRHS 6 (623617 + 192) = true := rfl
private theorem c24 : checkTreeS 319 cLHS cRHS 6 (623617 + 256) = true := rfl
private theorem c25 : checkTreeS 319 cLHS cRHS 6 (623617 + 320) = true := rfl
private theorem c26 : checkTreeS 319 cLHS cRHS 6 (623617 + 384) = true := rfl
private theorem c27 : checkTreeS 319 cLHS cRHS 6 (623617 + 448) = true := rfl
private theorem chk2 : checkTreeS 319 cLHS cRHS 9 623617 = true :=
  combine8S 319 cLHS cRHS 623617 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 319 cLHS cRHS 6 624129 = true := rfl
private theorem c31 : checkTreeS 319 cLHS cRHS 6 (624129 + 64) = true := rfl
private theorem c32 : checkTreeS 319 cLHS cRHS 6 (624129 + 128) = true := rfl
private theorem c33 : checkTreeS 319 cLHS cRHS 6 (624129 + 192) = true := rfl
private theorem c34 : checkTreeS 319 cLHS cRHS 6 (624129 + 256) = true := rfl
private theorem c35 : checkTreeS 319 cLHS cRHS 6 (624129 + 320) = true := rfl
private theorem c36 : checkTreeS 319 cLHS cRHS 6 (624129 + 384) = true := rfl
private theorem c37 : checkTreeS 319 cLHS cRHS 6 (624129 + 448) = true := rfl
private theorem chk3 : checkTreeS 319 cLHS cRHS 9 624129 = true :=
  combine8S 319 cLHS cRHS 624129 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 319 cLHS cRHS 6 624641 = true := rfl
private theorem c41 : checkTreeS 319 cLHS cRHS 6 (624641 + 64) = true := rfl
private theorem c42 : checkTreeS 319 cLHS cRHS 6 (624641 + 128) = true := rfl
private theorem c43 : checkTreeS 319 cLHS cRHS 6 (624641 + 192) = true := rfl
private theorem c44 : checkTreeS 319 cLHS cRHS 6 (624641 + 256) = true := rfl
private theorem c45 : checkTreeS 319 cLHS cRHS 6 (624641 + 320) = true := rfl
private theorem c46 : checkTreeS 319 cLHS cRHS 6 (624641 + 384) = true := rfl
private theorem c47 : checkTreeS 319 cLHS cRHS 6 (624641 + 448) = true := rfl
private theorem chk4 : checkTreeS 319 cLHS cRHS 9 624641 = true :=
  combine8S 319 cLHS cRHS 624641 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 319 cLHS cRHS 6 625153 = true := rfl
private theorem c51 : checkTreeS 319 cLHS cRHS 6 (625153 + 64) = true := rfl
private theorem c52 : checkTreeS 319 cLHS cRHS 6 (625153 + 128) = true := rfl
private theorem c53 : checkTreeS 319 cLHS cRHS 6 (625153 + 192) = true := rfl
private theorem c54 : checkTreeS 319 cLHS cRHS 6 (625153 + 256) = true := rfl
private theorem c55 : checkTreeS 319 cLHS cRHS 6 (625153 + 320) = true := rfl
private theorem c56 : checkTreeS 319 cLHS cRHS 6 (625153 + 384) = true := rfl
private theorem c57 : checkTreeS 319 cLHS cRHS 6 (625153 + 448) = true := rfl
private theorem chk5 : checkTreeS 319 cLHS cRHS 9 625153 = true :=
  combine8S 319 cLHS cRHS 625153 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 319 cLHS cRHS 6 625665 = true := rfl
private theorem c61 : checkTreeS 319 cLHS cRHS 6 (625665 + 64) = true := rfl
private theorem c62 : checkTreeS 319 cLHS cRHS 6 (625665 + 128) = true := rfl
private theorem c63 : checkTreeS 319 cLHS cRHS 6 (625665 + 192) = true := rfl
private theorem c64 : checkTreeS 319 cLHS cRHS 6 (625665 + 256) = true := rfl
private theorem c65 : checkTreeS 319 cLHS cRHS 6 (625665 + 320) = true := rfl
private theorem c66 : checkTreeS 319 cLHS cRHS 6 (625665 + 384) = true := rfl
private theorem c67 : checkTreeS 319 cLHS cRHS 6 (625665 + 448) = true := rfl
private theorem chk6 : checkTreeS 319 cLHS cRHS 9 625665 = true :=
  combine8S 319 cLHS cRHS 625665 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 319 cLHS cRHS 6 626177 = true := rfl
private theorem c71 : checkTreeS 319 cLHS cRHS 6 (626177 + 64) = true := rfl
private theorem c72 : checkTreeS 319 cLHS cRHS 6 (626177 + 128) = true := rfl
private theorem c73 : checkTreeS 319 cLHS cRHS 6 (626177 + 192) = true := rfl
private theorem c74 : checkTreeS 319 cLHS cRHS 6 (626177 + 256) = true := rfl
private theorem c75 : checkTreeS 319 cLHS cRHS 6 (626177 + 320) = true := rfl
private theorem c76 : checkTreeS 319 cLHS cRHS 6 (626177 + 384) = true := rfl
private theorem c77 : checkTreeS 319 cLHS cRHS 6 (626177 + 448) = true := rfl
private theorem chk7 : checkTreeS 319 cLHS cRHS 9 626177 = true :=
  combine8S 319 cLHS cRHS 626177 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0152

theorem Conjectures.Collatz.ResidueBlock0152Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 626335 = (1, 102, 52) ∧ (run 626331).2.1 = 319 ∧
        (∀ n : Nat, 622593 ≤ n → n ≤ 626688 → (run n).1 = 1 ∧ (run n).2.1 ≤ 319 ∧ 2 ^ (run n).2.1 * (3 ^ 52 * 626335) ≤ 2 ^ 102 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 622593 626688 626335 102 52 626331 319
    CollatzBlock0152.cLHS CollatzBlock0152.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0152.chk0 CollatzBlock0152.chk1 CollatzBlock0152.chk2 CollatzBlock0152.chk3
    CollatzBlock0152.chk4 CollatzBlock0152.chk5 CollatzBlock0152.chk6 CollatzBlock0152.chk7
