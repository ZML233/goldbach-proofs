import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Limit

-- Private proof by allezgavin with gpt-6.3-astra and gpt-6.2-sol in Codex.
open Finset LWin
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound : (by
  classical
  exact
    let phase := fun (t : ℝ) (n : ℕ) =>
      Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I)
    let tent := fun (a δ x : ℝ) => max 0 (1 - |x-a| / δ)
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive →
    ∀ (δ t : ℝ) (M k : ℕ) (x : Fin k → ℝ) (c : Fin k → ℂ),
      0 < δ → δ ≤ 1/2 →
      (∀ i j, i < j → δ ≤ x j - x i ∧ Real.exp (x j - x i + δ) ≤ M) →
      let S := fun a : ℝ =>
        ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * phase t n *
          (ArithmeticFunction.vonMangoldt n : ℂ) *
          (tent a δ (Real.log n) : ℂ) / (Real.sqrt n : ℂ)
      (∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin k => i < j)),
        (star (c i) * c j * S (x j - x i)).re) ≤
        (Real.log ((q : ℝ) * (3 + |t| + 1/δ)) / 2 + 16) * ∑ i, ‖c i‖^2) := by
  classical
  intro phase₀ tent₀ q inst χ hq hp δ t M k x c hd hd' hs S
  refine le_trans ?_ (limiting χ hq hp t c hd hd' (M:=M) (x:=x) hs)
  refine le_of_eq ?_
  rw [Complex.re_sum]
  simp only [Pairs, mul_sum, Complex.re_sum]
  rw [sum_comm (s:=Icc 1 M)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=Icc 1 M)]
  refine sum_congr rfl fun j _ => ?_
  unfold S
  simp only [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold coeff
  simp only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,mul_one]
  change (star (c i) * c j * (χ (n : ZMod q) * phase t n *
    (ArithmeticFunction.vonMangoldt n:ℂ) * (tent (x j - x i) δ (Real.log n):ℂ) /
    (Real.sqrt n:ℂ))).re = _
  congr 1
  ring
