import Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving
import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Defs

noncomputable section
open Finset
open scoped Classical
namespace Vmult

open AquilaHinge Filter
-- The analytic estimates and cutoff proof below adapt YSKeLi's AquilaHinge
-- from AlpogeAquilaHingeMobiusTotientPowerSaving, Apache-2.0.
private theorem dropZero (c : ℕ → ℝ) (hc : c 0 = 0) (x : ℝ) :
    partialSum c x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n := by
  rw [partialSum, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc, zero_add]
  simpa only [Nat.zero_add] using (congrArg (fun s : Finset ℕ => s.sum c)
    (Finset.Icc_add_one_left_eq_Ioc (a := 0) (b := ⌊x⌋₊))).symm


/- Cutoff witness adapted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt under Apache-2.0. -/
private noncomputable abbrev aquilaMajorCutoff : GoldbachMajorCutoff := by
  let P (X : ℕ) := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  have bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
      let x : ℝ := (4 * X : ℕ)
      x ^ (203 / 1000 : ℝ) ≤ 2 * (P X : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ P X ∧
        (P X : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    intro x
    have hx : (2 : ℝ) ^ 200 ≤ x := by
      change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
      exact_mod_cast hX
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans hx
    have h2 : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 200) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h
      exact h
    have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdouble : 2 * x ^ (1 / 5 : ℝ) ≤ x ^ (41 / 200 : ℝ) := calc
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < x)]; norm_num
    have hf : x ^ (41 / 200 : ℝ) < (P X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (203 / 1000 : ℝ) ≤ 41 / 200)
    exact ⟨by linarith, by linarith, Nat.floor_le (Real.rpow_nonneg (by positivity) _)⟩
  exact ⟨P, fun X h => (bounds X h).1, fun X h => (bounds X h).2.1,
    fun X h => (bounds X h).2.2⟩


theorem both :
    ∃ C:ℝ, 1 ≤ C ∧
    (∀ x:ℝ, 1 ≤ x → |F (fun _ => 1) 1 x - 0| ≤ C*x^(-α)) ∧
    (∀ x:ℝ, 1 ≤ x → |F id 1 x - 1| ≤ C*x^(-α)) := by
  let : GoldbachMajorCutoff := aquilaMajorCutoff
  have hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ C*x^(1/2+ε) := by
    intro ε hε
    obtain ⟨C, hC, hM⟩ :=
      AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
        (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
          riemannHypothesis) ε hε
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx
  have hA := GoldbachGrahamMoebius.hc_moebius_aux_axer GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO
  have ha : 0 < α := by norm_num [α]
  have ha' : α < 1/2 := by norm_num [α]
  obtain ⟨K,hK,hK'⟩ := baseFromMertens hM hA GoldbachMoebiusLog.tendsto_logMoebiusSum_one α ha ha'
  let c (n : ℕ) : ℝ := ArithmeticFunction.moebius n
  let b (n : ℕ) : ℝ := c n/(n:ℝ)
  have hc : c 0 = 0 := by simp [c]
  have hb : b 0 = 0 := by simp [b]
  have hA' : Tendsto (partialSum b) atTop (nhds 0) := by
    have h := hA.comp (tendsto_nat_floor_atTop (α := ℝ))
    refine h.congr (fun x => ?_)
    simp only [dropZero b hb, b, c, Function.comp_apply]
  obtain ⟨C,hC,hC'⟩ := hM (1/2-α) (by linarith)
  have hMp : ∀ x : ℝ, 1 ≤ x → |partialSum c x| ≤ C*x^(1-α) := by
    intro x hx
    rw [dropZero c hc, show (1:ℝ)-α = 1/2+(1/2-α) by ring]
    exact hC' x hx
  have hBp := inversePrefixBound c α C ha hC.le hMp hA'
  refine ⟨max K (C+C/α),hK.trans (le_max_left ..),?_,?_⟩
  · intro x hx
    have h := (hBp x hx).trans (mul_le_mul_of_nonneg_right (le_max_right K _)
      (Real.rpow_nonneg (zero_le_one.trans hx) _))
    change |partialSum b x| ≤ _ at h
    rw [dropZero b hb] at h
    simpa [F,M,b,c] using h
  · intro x hx
    have h := (hK' x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ (C+C/α))
      (Real.rpow_nonneg (zero_le_one.trans hx) _))
    simpa [F,M,baseHinge,mobiusKernel] using h
