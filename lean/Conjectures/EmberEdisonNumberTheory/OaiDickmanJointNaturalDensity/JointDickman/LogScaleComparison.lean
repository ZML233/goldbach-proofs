import Mathlib.Analysis.PSeries
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReciprocalTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem sum_reciprocal_square_tail (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)

open Classical in

theorem twoSplitPrimeProducts_cell_tail_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      9 / (8 * N : ℝ) := by
  calc
    _ ≤ (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 :=
      twoSplitPrimeProducts_cell_bound Q hQ A B
    _ ≤ (9 / 8 : ℝ) * (1 / N) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail Q hN hcut) (by norm_num)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogProductBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem log_one_sub_add_error {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using h
  have hden : 0 < 1 - x := by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

theorem finite_log_product_error {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    |Real.log (∏ i ∈ P, (1 - x i)) + ∑ i ∈ P, x i| ≤ 2 * ∑ i ∈ P, (x i) ^ 2 := by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]), ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P, |Real.log (1 - x i) + x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, 2 * (x i) ^ 2 := sum_le_sum fun i hi =>
      log_one_sub_add_error (hx i hi).1 (hx i hi).2
    _ = _ := (mul_sum _ _ _).symm


theorem prime_log_product_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ P, N < p) :
    |Real.log (∏ p ∈ P, (1 - z / (p : ℝ))) + z * ∑ p ∈ P, 1 / (p : ℝ)| ≤
      2 * z ^ 2 / (N : ℝ) := by
  have hx (p : ℕ) (hp : p ∈ P) : 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le, (div_le_iff₀ hp0).mpr (by linarith)⟩
  have h := finite_log_product_error P (fun p => z / (p : ℝ)) hx
  have heq : (∑ p ∈ P, (z / (p : ℝ)) ^ 2) = z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow, mul_one_div]
  rw [heq] at h
  have hlin : (∑ p ∈ P, z / (p : ℝ)) = z * ∑ p ∈ P, 1 / (p : ℝ) := by
    simp only [mul_sum, mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2 * (z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := h
    _ ≤ 2 * (z ^ 2 * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _ := by ring


theorem inverse_product_le_exp {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∏ i ∈ P, (1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P, x i) := by
  have hpoint (i : ι) (hi : i ∈ P) : (1 - x i)⁻¹ ≤ Real.exp (2 * x i) := by
    have hpos : 0 < 1 - x i := by linarith [(hx i hi).2]
    have herr := log_one_sub_add_error (hx i hi).1 (hx i hi).2
    have hlog : Real.log ((1 - x i)⁻¹) ≤ 2 * x i := by
      rw [Real.log_inv]
      have hmul := mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2 * x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P, Real.exp (2 * x i) := prod_le_prod₀
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P, 2 * x i) := (Real.exp_sum P (fun i => 2 * x i)).symm
    _ = _ := by rw [← mul_sum]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntervalSquareBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory

theorem interval_integral_square_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => (f x)^2) volume a b) :
    (∫ x in a..b, f x)^2 ≤ (b-a)*(∫ x in a..b, (f x)^2) := by
  by_cases heq : a = b
  · subst b
    simp
  have hL : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab heq)
  let I := ∫ x in a..b, f x
  let m := I/(b-a)
  have hv : 0 ≤ ∫ x in a..b, (f x-m)^2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have he : (∫ x in a..b, (f x-m)^2) =
      (∫ x in a..b, (f x)^2)-2*m*I+m^2*(b-a) := by
    have hfun : (fun x => (f x-m)^2) = (fun x => (f x)^2-(2*m)*f x+m^2) := by
      funext x
      ring
    rw [hfun,intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [he] at hv
  have hm : m*(b-a) = I := div_mul_cancel₀ I hL.ne'
  have hh := mul_nonneg hv hL.le
  dsimp [I] at hm hh ⊢
  nlinarith

theorem interval_norm_integral_square_le {a b : ℝ} {F : ℝ → ℂ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖^2) volume a b) :
    ‖∫ x in a..b, F x‖^2 ≤ (b-a)*(∫ x in a..b, ‖F x‖^2) := by
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := F)
  have hnonneg : 0 ≤ ∫ x in a..b, ‖F x‖ :=
    intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm).trans
    (interval_integral_square_le hab hF.norm hF2)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CellAverageOscillation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory

noncomputable def complexCellAverage (a b : ℝ) (F : ℝ → ℂ) : ℂ :=
  (∫ x in a..b, F x)/(b-a : ℝ)

theorem complexCellAverage_norm_le {a b M : ℝ} {F : ℝ → ℂ}
    (hab : a < b) (hF : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ M) :
    ‖complexCellAverage a b F‖ ≤ M := by
  rw [complexCellAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := F) (C := M) (fun x hx =>
      hF x (Set.uIcc_of_le hab.le ▸ Set.uIoc_subset_uIcc hx))
  simpa only [abs_of_pos (sub_pos.mpr hab)] using hh


theorem complexCellAverage_error {a b A x : ℝ} {F : ℝ → ℂ}
    (hab : a < b) (hF : IntervalIntegrable F volume a b)
    (hosc : ∀ y ∈ Set.Icc a b, ‖F x-F y‖ ≤ A) :
    ‖F x-complexCellAverage a b F‖ ≤ A := by
  have he : F x-complexCellAverage a b F =
      (∫ y in a..b, F x-F y)/(b-a : ℝ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hF,
      intervalIntegral.integral_const]
    simp only [complexCellAverage,Complex.real_smul]
    push_cast
    have habc : (b : ℂ)-(a : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
    field_simp [habc]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun y => F x-F y) (C := A) (fun y hy =>
      hosc y (Set.uIcc_of_le hab.le ▸ Set.uIoc_subset_uIcc hy))
  simpa only [abs_of_pos (sub_pos.mpr hab)] using h

theorem complexCellAverage_lipschitz_error {a b L x : ℝ} {F : ℝ → ℂ}
    (hab : a < b) (hL : 0 ≤ L) (hF : IntervalIntegrable F volume a b)
    (hx : x ∈ Set.Icc a b)
    (hLip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      ‖F u-F v‖ ≤ L*|u-v|) :
    ‖F x-complexCellAverage a b F‖ ≤ L*(b-a) := by
  apply complexCellAverage_error hab hF
  intro y hy
  apply (hLip x hx y hy).trans
  apply mul_le_mul_of_nonneg_left _ hL
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2,hy.1]⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogOscillatoryTest.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory

noncomputable def logOscillatoryTest (w : ℝ → ℝ) (B N ω : ℝ) (x : ℝ) : ℂ :=
  oscillatoryTest w ω (Real.exp (B*x)/N)

noncomputable def logOscillatoryTestDeriv (w w' : ℝ → ℝ) (B N ω : ℝ) (x : ℝ) : ℂ :=
  oscillatoryTestDeriv w w' ω (Real.exp (B*x)/N) * (B*(Real.exp (B*x)/N) : ℝ)

theorem hasDerivAt_logOscillatoryTest {w w' : ℝ → ℝ} {B N ω x : ℝ}
    (hw : HasDerivAt w (w' (Real.exp (B*x)/N)) (Real.exp (B*x)/N)) :
    HasDerivAt (logOscillatoryTest w B N ω)
      (logOscillatoryTestDeriv w w' B N ω x) x := by
  have hz := (((hasDerivAt_id x).const_mul B).exp).div_const N
  have hh := (hasDerivAt_oscillatoryTest (ξ := ω) hw).scomp x hz
  convert hh using 1
  · rfl
  change oscillatoryTestDeriv w w' ω (Real.exp (B*x)/N) *
    (B*(Real.exp (B*x)/N) : ℝ) = _
  simp only [oscillatoryTestDeriv,Complex.real_smul,id_eq,mul_one]
  push_cast
  ring

theorem logOscillatoryTest_norm (w : ℝ → ℝ) (B N ω x : ℝ) :
    ‖logOscillatoryTest w B N ω x‖ = |w (Real.exp (B*x)/N)| :=
  oscillatoryTest_norm w ω _

theorem logOscillatoryTest_deriv_bound {w w' : ℝ → ℝ} {B N ω x b M D : ℝ}
    (hB : 0 ≤ B) (hN : 0 < N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hb : Real.exp (B*x)/N ≤ b)
    (hw : |w (Real.exp (B*x)/N)| ≤ M)
    (hw' : |w' (Real.exp (B*x)/N)| ≤ D) :
    ‖logOscillatoryTestDeriv w w' B N ω x‖ ≤
      (D+2*Real.pi*|ω| * M)*(B*b) := by
  have hz : 0 ≤ Real.exp (B*x)/N := (div_pos (Real.exp_pos _) hN).le
  have he := (oscillatoryTestDeriv_norm_le w w' ω (Real.exp (B*x)/N)).trans
    (add_le_add hw' (mul_le_mul_of_nonneg_left hw (by positivity)))
  rw [logOscillatoryTestDeriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB hz)]
  exact mul_le_mul he (mul_le_mul_of_nonneg_left hb hB) (mul_nonneg hB hz) (by positivity)

theorem logOscillatoryTest_lipschitz {w w' : ℝ → ℝ} {B N ω a b R M D : ℝ}
    (hB : 0 ≤ B) (hN : 0 < N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hw : ∀ t, HasDerivAt w (w' t) t)
    (hbound : ∀ x ∈ Set.Icc a b, Real.exp (B*x)/N ≤ R)
    (hwbound : ∀ t, |w t| ≤ M) (hw'bound : ∀ t, |w' t| ≤ D)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    ‖logOscillatoryTest w B N ω u-logOscillatoryTest w B N ω v‖ ≤
      ((D+2*Real.pi*|ω| * M)*(B*R))*|u-v| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_hx : x ∈ Set.Icc a b) => (hasDerivAt_logOscillatoryTest (ω := ω) (hw _)).hasDerivWithinAt)
    (fun x hx => logOscillatoryTest_deriv_bound (ω := ω) hB hN hM hD (hbound x hx)
      (hwbound _) (hw'bound _)) (convex_Icc a b) hv hu
  simpa only [Real.norm_eq_abs] using hh

theorem logOscillatoryTest_majorArc (w : ℝ → ℝ) {B N j X k ξ : ℝ}
    (hB : B ≠ 0) (hN : N ≠ 0) (hk : 0 < k) :
    logOscillatoryTest w B N (ξ*N/(j*X)) (Real.log k/B) =
      (w (k/N) : ℂ)*additivePhase (ξ*k/(j*X)) := by
  unfold logOscillatoryTest oscillatoryTest
  rw [mul_div_cancel₀ _ hB,Real.exp_log hk]
  congr 2
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MultiplicityRates.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def halfPoissonRate (u : ℝ) : ℝ := 1/2-u+u*Real.log (2*u)
noncomputable def halfRankinExponent (r : ℝ) : ℝ := r*(1+Real.log ((1/2)/r))


theorem halfRankin_sub_halfPoisson (r : ℝ) :
    halfRankinExponent r-halfPoissonRate (1/2-r) = (1/2)*Real.binEntropy (2*r) := by
  have hlog : Real.log ((1/2 : ℝ)/r) = -Real.log (2*r) := by
    rw [show (1/2 : ℝ)/r = (2*r)⁻¹ by simp [mul_inv_rev,div_eq_mul_inv,mul_comm],Real.log_inv]
  unfold halfRankinExponent halfPoissonRate Real.binEntropy
  rw [hlog,show 2*((1/2 : ℝ)-r) = 1-2*r by ring]
  simp only [Real.log_inv]
  ring


theorem halfPoisson_clamped_chernoff {u δ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1/2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let t := -Real.log (2*max δ u)
    0 ≤ t ∧ t ≤ -Real.log (2*δ) ∧
      t*u+(Real.exp (-t)-1)/2 ≤ -halfPoissonRate u+δ := by
  dsimp only
  have hmax : 0 < max δ u := lt_of_lt_of_le hδ (le_max_left _ _)
  have hm1 : max δ u ≤ 1/2 := max_le hδ1 hu1
  have hlog : Real.log (2*max δ u) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hmono : Real.log (2*δ) ≤ Real.log (2*max δ u) :=
    Real.log_le_log (by positivity) (by nlinarith [le_max_left δ u])
  refine ⟨by linarith,by linarith,?_⟩
  rw [neg_neg,Real.exp_log (by positivity)]
  by_cases hdu : δ ≤ u
  · rw [max_eq_right hdu]
    unfold halfPoissonRate
    linarith
  · have huδ : u ≤ δ := le_of_not_ge hdu
    rw [max_eq_left huδ]
    by_cases hu0 : u = 0
    · subst u
      simp only [halfPoissonRate,zero_mul,mul_zero,sub_zero,add_zero]
      linarith
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hl : Real.log (2*u) ≤ Real.log (2*δ) := Real.log_le_log (by positivity) (by linarith)
      have hp := mul_le_mul_of_nonneg_left hl hu
      unfold halfPoissonRate
      nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MultiplicityChernoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman


theorem multiplicity_chernoff_exponent {g ℓ ω m τ ε δ r : ℝ}
    (hg : 0 ≤ g) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hr : 0 ≤ r) (hr1 : r ≤ 1/2)
    (hω : g*r*ℓ ≤ ω) (hm : (g/2-ε)*ℓ ≤ m) :
    let t := -Real.log (2*max δ (1/2-r))
    t*((g/2+τ)*ℓ-ω)+(Real.exp (-t)-1)*m ≤
      (-g*halfPoissonRate (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε)*ℓ := by
  let t := -Real.log (2*max δ (1/2-r))
  obtain ⟨ht,htop,hrate⟩ := halfPoisson_clamped_chernoff (u := 1/2-r) (by linarith)
    (by linarith) hδ hδ1
  change 0 ≤ t at ht
  change t ≤ -Real.log (2*δ) at htop
  change t*(1/2-r)+(Real.exp (-t)-1)/2 ≤ -halfPoissonRate (1/2-r)+δ at hrate
  have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he1 : Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hfirst : t*((g/2+τ)*ℓ-ω) ≤ t*(g*(1/2-r)*ℓ+τ*ℓ) := by
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith
  have hsecond : (Real.exp (-t)-1)*m ≤
      (Real.exp (-t)-1)*(g/2*ℓ)+ε*ℓ := by
    have hh := mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr he1)
    have herr := mul_nonneg (mul_nonneg he0 hε) hℓ
    nlinarith
  have hscale := mul_le_mul_of_nonneg_right hrate (mul_nonneg hg hℓ)
  have hτbound := mul_le_mul_of_nonneg_right htop (mul_nonneg hτ hℓ)
  change t*((g/2+τ)*ℓ-ω)+(Real.exp (-t)-1)*m ≤ _
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NumericRankinExponent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman


theorem clamped_numeric_rankin {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let r := min x (1/2)
    let q := max δ r
    q+x*Real.log ((1/2)/q) ≤ halfRankinExponent r+δ := by
  dsimp only
  by_cases hx1 : x ≤ 1/2
  · rw [min_eq_left hx1]
    by_cases hd : δ ≤ x
    · rw [max_eq_right hd]
      unfold halfRankinExponent
      nlinarith
    · rw [max_eq_left (le_of_not_ge hd)]
      by_cases hx0 : x = 0
      · subst x
        simp [halfRankinExponent]
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hfrac : (1/2 : ℝ)/δ ≤ (1/2 : ℝ)/x :=
          div_le_div_of_nonneg_left (by norm_num) hxpos (le_of_not_ge hd)
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (1/2 : ℝ)/δ) hfrac
        have hm := mul_le_mul_of_nonneg_left hlog hx
        unfold halfRankinExponent
        nlinarith
  · rw [min_eq_right (le_of_not_ge hx1),max_eq_right hδ1]
    norm_num [halfRankinExponent]
    exact hδ.le

theorem halfRankinExponent_le_half {r : ℝ} (hr : 0 ≤ r) : halfRankinExponent r ≤ 1/2 := by
  by_cases hr0 : r = 0
  · simp [hr0,halfRankinExponent]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (1/2 : ℝ)/r)
    have hh := mul_le_mul_of_nonneg_left hlog hr
    have he : r*((1/2 : ℝ)/r-1) = 1/2-r := by field_simp
    rw [he] at hh
    unfold halfRankinExponent
    nlinarith


theorem numeric_rankin_exponent_bound {g γ τ x δ : ℝ}
    (hg : 0 ≤ g) (hγ : γ ≤ g) (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let r := min x (1/2);
    let q := max δ r;
    -(3/2-q)*γ+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤
      g*(halfRankinExponent r-1-weightBaseExponent)+
        (3/2)*(g-γ)+g*δ+τ*Real.log 2 := by
  dsimp only
  have hclamp := clamped_numeric_rankin hx hδ hδ1
  have hmul := mul_le_mul_of_nonneg_left hclamp hg
  have hq : 0 ≤ max δ (min x (1/2)) := hδ.le.trans (le_max_left _ _)
  have hgap : 0 ≤ (g-γ)*max δ (min x (1/2)) := mul_nonneg (sub_nonneg.mpr hγ) hq
  unfold weightBaseExponent
  nlinarith


theorem numeric_rankin_prefactor_bound {g τ ℓ : ℝ} {d : ℕ} {δ : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hℓ : 0 < ℓ) (hτ : τ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    let q := max δ (min ((d : ℝ)/(g*ℓ)) (1/2))
    ((1/2 : ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2) ≤ Real.exp (3*ℓ) := by
  dsimp only
  let x := (d : ℝ)/(g*ℓ)
  let q := max δ (min x (1/2))
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hq : 0 < q := hδ.trans_le (le_max_left _ _)
  have hr : 0 ≤ min x (1/2) := le_min hx (by norm_num)
  have hc := clamped_numeric_rankin hx hδ hδ1
  have hf := halfRankinExponent_le_half hr
  have hclamp : x*Real.log ((1/2 : ℝ)/q) ≤ 1 := by
    change q+x*Real.log ((1/2 : ℝ)/q) ≤ _ at hc
    linarith
  have hmul := mul_le_mul_of_nonneg_left hclamp (mul_pos hg hℓ).le
  have hxid : g*ℓ*x = (d : ℝ) := by dsimp only [x]; field_simp
  rw [← mul_assoc,hxid] at hmul
  have hd : (d : ℝ)*Real.log ((1/2 : ℝ)/q) ≤ ℓ := by
    have hgℓ := mul_le_mul_of_nonneg_right hg1 hℓ.le
    nlinarith
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hterm : (g/2+τ)*Real.log 2 ≤ 2 := by nlinarith
  have heq : ((1/2 : ℝ)/q)^d = Real.exp ((d : ℝ)*Real.log ((1/2 : ℝ)/q)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  change ((1/2 : ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2) ≤ _
  rw [heq,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem halfRankinExponent_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1/2) :
    0 ≤ halfRankinExponent r := by
  by_cases hr0 : r = 0
  · simp [hr0,halfRankinExponent]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hfrac : (1 : ℝ) ≤ (1/2 : ℝ)/r := (le_div_iff₀ hrpos).mpr (by linarith)
    have hlog := Real.log_nonneg hfrac
    unfold halfRankinExponent
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FloorErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem normalized_division_error {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  have hsmall : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have heq : ((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ) =
      -((N % d : ℕ) : ℝ) / ((N : ℝ) * d) := by
    field_simp
    nlinarith
  rw [heq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (mul_pos hN' hd')]
  apply (div_le_div_iff₀ (mul_pos hN' hd') hN').mpr
  nlinarith

theorem finite_divisibility_error {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    {N : ℕ} (hN : 0 < N) (hd : ∀ i ∈ s, 0 < d i) :
    |(∑ i ∈ s, ((N / d i : ℕ) : ℝ)) / N - ∑ i ∈ s, 1 / (d i : ℝ)| ≤
      (s.card : ℝ) / N := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |((N / d i : ℕ) : ℝ) / N - 1 / (d i : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, 1 / (N : ℝ) :=
      Finset.sum_le_sum fun i hi => normalized_division_error hN (hd i hi)
    _ = _ := by simp [div_eq_mul_inv]


theorem divisibility_error_tendsto_zero {ι : Type*}
    (s : ℕ → Finset ι) (d : ℕ → ι → ℕ)
    (hd : ∀ N i, i ∈ s N → 0 < d N i)
    (hsmall : Tendsto (fun N => ((s N).card : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ i ∈ s N, ((N / d N i : ℕ) : ℝ)) / N -
        ∑ i ∈ s N, 1 / (d N i : ℝ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN =>
      finite_divisibility_error (s N) (d N) (by omega) (hd N)⟩)
  exact hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MovingMonotoneLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem moving_monotone_tendsto {ι : Type*} {L : Filter ι}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} {v : ι → ℝ} {u : ℝ}
    (hF : ∀ x, Monotone (F x)) (hlim : ∀ t, Tendsto (fun x => F x t) L (𝓝 (G t)))
    (hG : ContinuousAt G u) (hv : Tendsto v L (𝓝 u)) :
    Tendsto (fun x => F x (v x)) L (𝓝 (G u)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hg : ∀ᶠ t in 𝓝[<] u, a < G t :=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_gt_nhds ha))
    obtain ⟨t,htg,htu⟩ := (hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_gt_nhds htg),
      hv.eventually (eventually_gt_nhds htu)] with x hxa hxt
    exact hxa.trans_le (hF x hxt.le)
  · intro b hb
    have hg : ∀ᶠ t in 𝓝[>] u, G t < b :=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_lt_nhds hb))
    obtain ⟨t,htg,hut⟩ := (hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_lt_nhds htg),
      hv.eventually (eventually_lt_nhds hut)] with x hxb hxt
    exact (hF x hxt.le).trans_lt hxb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MonotonePartialSummation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma monotone_weighted_sum_range_bound (g : ℕ → ℂ) (w : ℕ → ℝ)
    {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, 0 ≤ w i)
    (hanti : Antitone w)
    (hpartial : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ D) :
    ‖∑ i ∈ range N, w i • g i‖ ≤ D * w 0 := by
  have htel (M : ℕ) : (∑ i ∈ range M, (w i-w (i+1))) = w 0-w M := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; ring
  cases N with
  | zero => simpa using mul_nonneg hD (hw 0)
  | succ N =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hterm : ‖w N • (∑ i ∈ range (N+1), g i)‖ ≤ w N * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw N)]
      exact mul_le_mul_of_nonneg_left (hpartial _ le_rfl) (hw N)
    have hsum : ‖∑ i ∈ range N, (w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ ≤
        (∑ i ∈ range N, (w i-w (i+1))) * D := by
      calc
        _ ≤ ∑ i ∈ range N, ‖(w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range N, (w i-w (i+1))*D := by
          apply sum_le_sum
          intro i hi
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hanti (by omega)))]
          have hiN : i < N := mem_range.mp hi
          nlinarith [hpartial (i+1) (by omega), hanti (show i ≤ i+1 by omega)]
        _ = _ := (sum_mul ..).symm
    calc
      _ ≤ ‖w N • (∑ i ∈ range (N+1), g i)‖ +
          ‖∑ i ∈ range N, (w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ := norm_sub_le _ _
      _ ≤ w N*D+(∑ i ∈ range N, (w i-w (i+1)))*D := add_le_add hterm hsum
      _ = D*w 0 := by rw [htel]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntegerPartialSummation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_Icc_int_translate {E : Type*} [AddCommMonoid E] (g : ℤ → E)
    (L : ℤ) (N : ℕ) :
    ∑ n ∈ Icc L (L+(N:ℤ)-1), g n = ∑ i ∈ range N, g (L+i) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  simp only [sub_add_cancel, add_sub_cancel_left, Int.toNat_natCast]
  rfl

lemma monotone_weighted_sum_Icc_bound (g : ℤ → ℂ) (w : ℤ → ℝ)
    (L R : ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ n, L ≤ n → 0 ≤ w n)
    (hanti : AntitoneOn w (Set.Ici L))
    (hpartial : ∀ V, L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V, g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R, w n • g n‖ ≤ D*w L := by
  by_cases hLR : L ≤ R
  · let N := (R+1-L).toNat
    have hN : (N:ℤ) = R+1-L := Int.toNat_of_nonneg (by omega)
    have hR : R = L+(N:ℤ)-1 := by omega
    rw [hR, sum_Icc_int_translate]
    have hh := monotone_weighted_sum_range_bound (fun i => g (L+i))
      (fun i => w (L+i)) hD (fun i => hw _ (by omega))
      (fun i j hij => hanti (by simp) (by simp) (by omega))
      (N := N) (by
        intro k hk
        by_cases hk0 : k = 0
        · simpa [hk0] using hD
        · rw [←sum_Icc_int_translate]
          exact hpartial _ (by omega) (by omega))
    simpa only [Nat.cast_zero, add_zero] using hh
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR), sum_empty, norm_zero]
    exact mul_nonneg hD (hw L le_rfl)

lemma rpow_weighted_sum_Icc_bound (g : ℤ → ℂ) (L R : ℤ)
    {D σ : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (hpartial : ∀ V, L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V, g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R, (((n:ℝ)^(-σ):ℝ):ℂ)*g n‖ ≤ D*(L:ℝ)^(-σ) := by
  have hh := monotone_weighted_sum_Icc_bound g (fun n => (n:ℝ)^(-σ)) L R hD
    (fun n hn => Real.rpow_nonneg (by exact_mod_cast (hL.le.trans hn)) _)
    (by
      intro i hi j hj hij
      apply Real.rpow_le_rpow_of_nonpos
      · exact_mod_cast hL.trans_le hi
      · exact_mod_cast hij
      · linarith) hpartial
  simpa only [Complex.real_smul] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IncreasingPartialSummation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma increasing_weighted_sum_range_bound (g : ℕ → ℂ) (w : ℕ → ℝ)
    {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (hw : ∀ i, 0 ≤ w i)
    (hmono : Monotone w)
    (hpartial : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ D) :
    ‖∑ i ∈ range N, w i • g i‖ ≤ 2*D*w N := by
  have htel (M : ℕ) : (∑ i ∈ range M, (w (i+1)-w i)) = w M-w 0 := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; ring
  cases N with
  | zero => simpa only [range_zero, sum_empty, norm_zero] using
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) (hw 0)
  | succ N =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hterm : ‖w N • (∑ i ∈ range (N+1), g i)‖ ≤ w N*D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw N)]
      exact mul_le_mul_of_nonneg_left (hpartial _ le_rfl) (hw N)
    have hsum : ‖∑ i ∈ range N, (w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ ≤
        (∑ i ∈ range N, (w (i+1)-w i))*D := by
      apply (norm_sum_le _ _).trans
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hii : w i ≤ w (i+1) := hmono (by omega)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hii)]
      exact mul_le_mul_of_nonneg_left (hpartial _ (by have := mem_range.mp hi; omega))
        (sub_nonneg.mpr hii)
    calc
      _ ≤ ‖w N • (∑ i ∈ range (N+1), g i)‖ +
          ‖∑ i ∈ range N, (w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ := norm_sub_le _ _
      _ ≤ w N*D+(∑ i ∈ range N, (w (i+1)-w i))*D := add_le_add hterm hsum
      _ ≤ 2*D*w (N+1) := by
        rw [htel]
        nlinarith [hw 0, hmono (show N ≤ N+1 by omega)]

lemma increasing_weighted_sum_Icc_bound (g : ℤ → ℂ) (w : ℤ → ℝ)
    (L R : ℤ) (hLR : L ≤ R) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ n, L ≤ n → 0 ≤ w n)
    (hmono : MonotoneOn w (Set.Ici L))
    (hpartial : ∀ V, L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V, g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R, w n • g n‖ ≤ 2*D*w (R+1) := by
  let N := (R+1-L).toNat
  have hN : (N:ℤ) = R+1-L := Int.toNat_of_nonneg (by omega)
  have hR : R = L+(N:ℤ)-1 := by omega
  rw [hR, sum_Icc_int_translate]
  have hh := increasing_weighted_sum_range_bound (fun i => g (L+i))
    (fun i => w (L+i)) hD (fun i => hw _ (by omega))
    (fun i j hij => hmono (by simp) (by simp) (by omega)) (N := N) (by
      intro k hk
      by_cases hk0 : k = 0
      · simpa [hk0] using hD
      · rw [← sum_Icc_int_translate]
        exact hpartial _ (by omega) (by omega))
  convert hh using 1
  congr 2
  omega

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LipschitzRiemannSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory

lemma lipschitz_riemann_sum_error (f : ℝ → ℂ) (M : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ y ∈ Set.Icc (0:ℝ) M,
      ‖f y-f x‖ ≤ L*|y-x|) :
    ‖(∑ n ∈ range M, f (n+1)) - ∫ x in (0:ℝ)..M, f x‖ ≤ M*L := by
  have hcont : ContinuousOn f (Set.Icc (0:ℝ) M) :=
    (LipschitzOnWith.of_dist_le' (fun x hx y hy => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hf y hy x hx)).continuousOn
  have hint (n : ℕ) (hn : n < M) : IntervalIntegrable f volume n (n+1) := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (n:ℝ) ≤ n+1)] at hx
    exact ⟨(Nat.cast_nonneg n).trans hx.1, hx.2.trans (by exact_mod_cast hn)⟩
  have herror (n : ℕ) (hn : n < M) :
      ‖f (n+1) - ∫ x in (n:ℝ)..n+1, f x‖ ≤ L := by
    have he : f (n+1) - (∫ x in (n:ℝ)..n+1, f x) =
        ∫ x in (n:ℝ)..n+1, (f (n+1)-f x) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hint n hn),
        intervalIntegral.integral_const]
      simp
    rw [he]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (C := L)
      (a := (n:ℝ)) (b := n+1) (f := fun x => f (n+1)-f x) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : (n:ℝ) ≤ n+1)] at hx
        have hxM : x ∈ Set.Icc (0:ℝ) M :=
          ⟨(Nat.cast_nonneg n).trans hx.1.le, hx.2.trans (by exact_mod_cast hn)⟩
        have hnM : (n:ℝ)+1 ∈ Set.Icc (0:ℝ) M :=
          ⟨by positivity, by exact_mod_cast hn⟩
        apply (hf x hxM (n+1) hnM).trans
        apply mul_le_of_le_one_right hL
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1])
    simpa only [add_sub_cancel_left, abs_one, mul_one] using hh
  have hs : (∑ n ∈ range M, ∫ x in (n:ℝ)..n+1, f x) = ∫ x in (0:ℝ)..M, f x := by
    convert intervalIntegral.sum_integral_adjacent_intervals
      (a := fun n : ℕ => (n:ℝ)) (fun n hn => by simpa only [Nat.cast_add, Nat.cast_one] using hint n hn) using 1 <;> simp
  rw [← hs, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun n hn => herror n (mem_range.mp hn))).trans_eq (by simp))

lemma riemann_sum_range_succ_eq_Icc {E : Type*} [AddCommMonoid E] (f : ℕ → E) (M : ℕ) :
    (∑ n ∈ range M, f (n+1)) = ∑ n ∈ Icc 1 M, f n := by
  apply sum_bij (fun n _ => n+1)
  · intro n hn
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hn; omega⟩
  · intro n hn m hm he
    omega
  · intro n hn
    refine ⟨n-1, mem_range.mpr ?_, ?_⟩
    · have := mem_Icc.mp hn
      omega
    · have := mem_Icc.mp hn
      omega
  · intro n hn
    rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteTripleExtension.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem finite_triple_sum_extend {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A A' : Finset α} {C C' : Finset β} (hA : A ⊆ A') (hC : C ⊆ C')
    (f : β → α → α → ℝ)
    (hsupp : ∀ c b a, f c b a ≠ 0 → c ∈ C ∧ b ∈ A ∧ a ∈ A) :
    (∑ c ∈ C, ∑ b ∈ A, ∑ a ∈ A, f c b a) =
      ∑ c ∈ C', ∑ b ∈ A', ∑ a ∈ A', f c b a := by
  calc
    _ = ∑ c ∈ C, ∑ b ∈ A, ∑ a ∈ A', f c b a := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro b _
      apply sum_subset hA
      intro a _ ha
      by_contra h
      exact ha (hsupp c b a h).2.2
    _ = ∑ c ∈ C, ∑ b ∈ A', ∑ a ∈ A', f c b a := by
      apply sum_congr rfl
      intro c _
      apply sum_subset hA
      intro b _ hb
      apply sum_eq_zero
      intro a _
      by_contra h
      exact hb (hsupp c b a h).2.1
    _ = _ := by
      apply sum_subset hC
      intro c _ hc
      apply sum_eq_zero
      intro b _
      apply sum_eq_zero
      intro a _
      by_contra h
      exact hc (hsupp c b a h).1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogScaleComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem log_near_scale {x t : ℝ} (hx : 0 < x) (hlog : 2 ≤ Real.log x)
    (ht : t ∈ Set.Icc (x/2) (2*x)) :
    Real.log x/2 ≤ Real.log t ∧ Real.log t ≤ 2*Real.log x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : 0 < x/2) ht.1
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  constructor
  · have h := Real.log_le_log (by positivity : 0 < x/2) ht.1
    rw [Real.log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith
  · have h := Real.log_le_log ht0 ht.2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne'] at h
    linarith

theorem rpow_comparable {u v β : ℝ} (hv : 0 < v)
    (hu : v/2 ≤ u ∧ u ≤ 2*v) :
    u^β ≤ (2:ℝ)^(|β|)*v^β := by
  by_cases hβ : 0 ≤ β
  · calc
      _ ≤ (2*v)^β := Real.rpow_le_rpow (by linarith) hu.2 hβ
      _ = _ := by rw [Real.mul_rpow (by norm_num) hv.le,abs_of_nonneg hβ]
  · have hβ' : β < 0 := lt_of_not_ge hβ
    calc
      _ ≤ (v/2)^β := Real.rpow_le_rpow_of_nonpos (by positivity) hu.1 hβ'.le
      _ = _ := by
        rw [Real.div_rpow hv.le (by norm_num),abs_of_neg hβ',Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        ring

theorem log_rpow_near_scale (β : ℝ) {x t : ℝ} (hx : 0 < x) (hlog : 2 ≤ Real.log x)
    (ht : t ∈ Set.Icc (x/2) (2*x)) :
    (Real.log t)^β ≤ (2:ℝ)^(|β|)*(Real.log x)^β :=
  rpow_comparable (by linarith) (log_near_scale hx hlog ht)

end JointDickman

end OAI

end
