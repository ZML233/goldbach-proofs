import Conjectures.Collatz.ResidueBlock0156Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Independent kernel-checked verification of Collatz block extrema for block 155.
namespace CollatzBlock0155
open CollatzBlockSafe

def cLHS : Nat := 7718707277307899184894084
def cRHS : Nat := 9671406556917033397649408

private theorem c00 : checkTreeS 262 cLHS cRHS 6 634881 = true := rfl
private theorem c01 : checkTreeS 262 cLHS cRHS 6 (634881 + 64) = true := rfl
private theorem c02 : checkTreeS 262 cLHS cRHS 6 (634881 + 128) = true := rfl
private theorem c03 : checkTreeS 262 cLHS cRHS 6 (634881 + 192) = true := rfl
private theorem c04 : checkTreeS 262 cLHS cRHS 6 (634881 + 256) = true := rfl
private theorem c05 : checkTreeS 262 cLHS cRHS 6 (634881 + 320) = true := rfl
private theorem c06 : checkTreeS 262 cLHS cRHS 6 (634881 + 384) = true := rfl
private theorem c07 : checkTreeS 262 cLHS cRHS 6 (634881 + 448) = true := rfl
private theorem chk0 : checkTreeS 262 cLHS cRHS 9 634881 = true :=
  combine8S 262 cLHS cRHS 634881 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 262 cLHS cRHS 6 635393 = true := rfl
private theorem c11 : checkTreeS 262 cLHS cRHS 6 (635393 + 64) = true := rfl
private theorem c12 : checkTreeS 262 cLHS cRHS 6 (635393 + 128) = true := rfl
private theorem c13 : checkTreeS 262 cLHS cRHS 6 (635393 + 192) = true := rfl
private theorem c14 : checkTreeS 262 cLHS cRHS 6 (635393 + 256) = true := rfl
private theorem c15 : checkTreeS 262 cLHS cRHS 6 (635393 + 320) = true := rfl
private theorem c16 : checkTreeS 262 cLHS cRHS 6 (635393 + 384) = true := rfl
private theorem c17 : checkTreeS 262 cLHS cRHS 6 (635393 + 448) = true := rfl
private theorem chk1 : checkTreeS 262 cLHS cRHS 9 635393 = true :=
  combine8S 262 cLHS cRHS 635393 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 262 cLHS cRHS 6 635905 = true := rfl
private theorem c21 : checkTreeS 262 cLHS cRHS 6 (635905 + 64) = true := rfl
private theorem c22 : checkTreeS 262 cLHS cRHS 6 (635905 + 128) = true := rfl
private theorem c23 : checkTreeS 262 cLHS cRHS 6 (635905 + 192) = true := rfl
private theorem c24 : checkTreeS 262 cLHS cRHS 6 (635905 + 256) = true := rfl
private theorem c25 : checkTreeS 262 cLHS cRHS 6 (635905 + 320) = true := rfl
private theorem c26 : checkTreeS 262 cLHS cRHS 6 (635905 + 384) = true := rfl
private theorem c27 : checkTreeS 262 cLHS cRHS 6 (635905 + 448) = true := rfl
private theorem chk2 : checkTreeS 262 cLHS cRHS 9 635905 = true :=
  combine8S 262 cLHS cRHS 635905 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 262 cLHS cRHS 6 636417 = true := rfl
private theorem c31 : checkTreeS 262 cLHS cRHS 6 (636417 + 64) = true := rfl
private theorem c32 : checkTreeS 262 cLHS cRHS 6 (636417 + 128) = true := rfl
private theorem c33 : checkTreeS 262 cLHS cRHS 6 (636417 + 192) = true := rfl
private theorem c34 : checkTreeS 262 cLHS cRHS 6 (636417 + 256) = true := rfl
private theorem c35 : checkTreeS 262 cLHS cRHS 6 (636417 + 320) = true := rfl
private theorem c36 : checkTreeS 262 cLHS cRHS 6 (636417 + 384) = true := rfl
private theorem c37 : checkTreeS 262 cLHS cRHS 6 (636417 + 448) = true := rfl
private theorem chk3 : checkTreeS 262 cLHS cRHS 9 636417 = true :=
  combine8S 262 cLHS cRHS 636417 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 262 cLHS cRHS 6 636929 = true := rfl
private theorem c41 : checkTreeS 262 cLHS cRHS 6 (636929 + 64) = true := rfl
private theorem c42 : checkTreeS 262 cLHS cRHS 6 (636929 + 128) = true := rfl
private theorem c43 : checkTreeS 262 cLHS cRHS 6 (636929 + 192) = true := rfl
private theorem c44 : checkTreeS 262 cLHS cRHS 6 (636929 + 256) = true := rfl
private theorem c45 : checkTreeS 262 cLHS cRHS 6 (636929 + 320) = true := rfl
private theorem c46 : checkTreeS 262 cLHS cRHS 6 (636929 + 384) = true := rfl
private theorem c47 : checkTreeS 262 cLHS cRHS 6 (636929 + 448) = true := rfl
private theorem chk4 : checkTreeS 262 cLHS cRHS 9 636929 = true :=
  combine8S 262 cLHS cRHS 636929 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 262 cLHS cRHS 6 637441 = true := rfl
private theorem c51 : checkTreeS 262 cLHS cRHS 6 (637441 + 64) = true := rfl
private theorem c52 : checkTreeS 262 cLHS cRHS 6 (637441 + 128) = true := rfl
private theorem c53 : checkTreeS 262 cLHS cRHS 6 (637441 + 192) = true := rfl
private theorem c54 : checkTreeS 262 cLHS cRHS 6 (637441 + 256) = true := rfl
private theorem c55 : checkTreeS 262 cLHS cRHS 6 (637441 + 320) = true := rfl
private theorem c56 : checkTreeS 262 cLHS cRHS 6 (637441 + 384) = true := rfl
private theorem c57 : checkTreeS 262 cLHS cRHS 6 (637441 + 448) = true := rfl
private theorem chk5 : checkTreeS 262 cLHS cRHS 9 637441 = true :=
  combine8S 262 cLHS cRHS 637441 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 262 cLHS cRHS 6 637953 = true := rfl
private theorem c61 : checkTreeS 262 cLHS cRHS 6 (637953 + 64) = true := rfl
private theorem c62 : checkTreeS 262 cLHS cRHS 6 (637953 + 128) = true := rfl
private theorem c63 : checkTreeS 262 cLHS cRHS 6 (637953 + 192) = true := rfl
private theorem c64 : checkTreeS 262 cLHS cRHS 6 (637953 + 256) = true := rfl
private theorem c65 : checkTreeS 262 cLHS cRHS 6 (637953 + 320) = true := rfl
private theorem c66 : checkTreeS 262 cLHS cRHS 6 (637953 + 384) = true := rfl
private theorem c67 : checkTreeS 262 cLHS cRHS 6 (637953 + 448) = true := rfl
private theorem chk6 : checkTreeS 262 cLHS cRHS 9 637953 = true :=
  combine8S 262 cLHS cRHS 637953 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 262 cLHS cRHS 6 638465 = true := rfl
private theorem c71 : checkTreeS 262 cLHS cRHS 6 (638465 + 64) = true := rfl
private theorem c72 : checkTreeS 262 cLHS cRHS 6 (638465 + 128) = true := rfl
private theorem c73 : checkTreeS 262 cLHS cRHS 6 (638465 + 192) = true := rfl
private theorem c74 : checkTreeS 262 cLHS cRHS 6 (638465 + 256) = true := rfl
private theorem c75 : checkTreeS 262 cLHS cRHS 6 (638465 + 320) = true := rfl
private theorem c76 : checkTreeS 262 cLHS cRHS 6 (638465 + 384) = true := rfl
private theorem c77 : checkTreeS 262 cLHS cRHS 6 (638465 + 448) = true := rfl
private theorem chk7 : checkTreeS 262 cLHS cRHS 9 638465 = true :=
  combine8S 262 cLHS cRHS 638465 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0155

theorem Conjectures.Collatz.ResidueBlock0155Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 634884 = (1, 83, 40) ∧ (run 635519).2.1 = 262 ∧
        (∀ n : Nat, 634881 ≤ n → n ≤ 638976 → (run n).1 = 1 ∧ (run n).2.1 ≤ 262 ∧ 2 ^ (run n).2.1 * (3 ^ 40 * 634884) ≤ 2 ^ 83 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 634881 638976 634884 83 40 635519 262
    CollatzBlock0155.cLHS CollatzBlock0155.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0155.chk0 CollatzBlock0155.chk1 CollatzBlock0155.chk2 CollatzBlock0155.chk3
    CollatzBlock0155.chk4 CollatzBlock0155.chk5 CollatzBlock0155.chk6 CollatzBlock0155.chk7
