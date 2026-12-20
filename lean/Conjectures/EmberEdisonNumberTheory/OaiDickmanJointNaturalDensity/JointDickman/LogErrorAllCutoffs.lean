import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Mathlib.Analysis.Asymptotics.Defs

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AffineLocalFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
noncomputable def residueWeight {α : Type*} (t : ℝ) (a x : α) : ℝ :=
  if x = a then t else 1

open Classical in
theorem sum_residueWeight {α : Type*} [Fintype α] (t : ℝ) (a : α) :
    ∑ x : α, residueWeight t a x = (Fintype.card α : ℝ) - 1 + t := by
  have heq (x : α) : residueWeight t a x = 1 + (if x = a then t - 1 else 0) := by
    by_cases h : x = a <;> simp [residueWeight, h]
  simp_rw [heq]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

open Classical in
theorem sum_two_residueWeights {α : Type*} [Fintype α] (t u : ℝ) (a b : α)
    (hab : a ≠ b) :
    ∑ x : α, residueWeight t a x * residueWeight u b x =
      (Fintype.card α : ℝ) - 2 + t + u := by
  have heq (x : α) : residueWeight t a x * residueWeight u b x =
      1 + (if x = a then t - 1 else 0) + (if x = b then u - 1 else 0) := by
    by_cases ha : x = a <;> by_cases hb : x = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [residueWeight, ha, hb, hab, Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

open Classical in
theorem sum_squared_residueWeight {α : Type*} [Fintype α] (t : ℝ) (a : α) :
    ∑ x : α, residueWeight t a x ^ 2 = (Fintype.card α : ℝ) - 1 + t ^ 2 := by
  have heq (x : α) : residueWeight t a x ^ 2 = residueWeight (t ^ 2) a x := by
    by_cases h : x = a <;> simp [residueWeight, h]
  simp_rw [heq]
  exact sum_residueWeight _ _

open Classical in
theorem three_affine_residue_sum {p : ℕ} [Fact p.Prime]
    (j : ZMod p) (hj : j ≠ 0) (t : ℝ) :
    (∑ b : ZMod p, ∑ c : ZMod p,
      residueWeight t 0 b * residueWeight t 0 c * residueWeight t 0 (b + j * c)) =
      t * ((p : ℝ) - 1 + t ^ 2) + ((p : ℝ) - 1) * ((p : ℝ) - 2 + 2 * t) := by
  rw [sum_comm]
  have hinner (c : ZMod p) : (∑ b : ZMod p,
      residueWeight t 0 b * residueWeight t 0 c * residueWeight t 0 (b + j * c)) =
      if c = 0 then t * ((p : ℝ) - 1 + t ^ 2) else (p : ℝ) - 2 + 2 * t := by
    by_cases hc : c = 0
    · subst c
      simp only [mul_zero, add_zero, residueWeight, ite_true]
      have hs := sum_squared_residueWeight t (0 : ZMod p)
      simp only [ZMod.card] at hs
      calc
        _ = t * ∑ b : ZMod p, residueWeight t 0 b ^ 2 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro b _
          by_cases hb : b = 0
          · simp [residueWeight, hb]
            ring
          · simp [residueWeight, hb]
        _ = _ := by rw [hs]
    · have hroot : (0 : ZMod p) ≠ -(j * c) := by
        intro h
        have : j * c = 0 := neg_eq_zero.mp h.symm
        exact (mul_ne_zero hj hc) this
      have heq (b : ZMod p) : residueWeight t 0 (b + j * c) = residueWeight t (-(j * c)) b := by
        simp [residueWeight, add_eq_zero_iff_eq_neg]
      simp only [hc, residueWeight, ite_false, mul_one]
      change (∑ b : ZMod p, residueWeight t 0 b * residueWeight t 0 (b + j * c)) = _
      simp_rw [heq]
      simpa only [ZMod.card, two_mul, add_assoc] using
        sum_two_residueWeights t t (0 : ZMod p) (-(j * c)) hroot
  simp_rw [hinner]
  have heq (c : ZMod p) :
      (if c = 0 then t * ((p : ℝ) - 1 + t ^ 2) else (p : ℝ) - 2 + 2 * t) =
      ((p : ℝ) - 2 + 2 * t) +
        (if c = 0 then t * ((p : ℝ) - 1 + t ^ 2) - ((p : ℝ) - 2 + 2 * t) else 0) := by
    by_cases hc : c = 0 <;> simp [hc]
  simp_rw [heq]
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ite_true]
  ring

open Classical in
theorem three_affine_residue_sum_degenerate {p : ℕ} [NeZero p] (t : ℝ) :
    (∑ b : ZMod p, ∑ c : ZMod p,
      residueWeight t 0 b * residueWeight t 0 c * residueWeight t 0 b) =
      ((p : ℝ) - 1 + t ^ 2) * ((p : ℝ) - 1 + t) := by
  have heq (b c : ZMod p) : residueWeight t 0 b * residueWeight t 0 c * residueWeight t 0 b =
      residueWeight t 0 b ^ 2 * residueWeight t 0 c := by ring
  simp_rw [heq, ← mul_sum]
  rw [← sum_mul, sum_squared_residueWeight, sum_residueWeight, ZMod.card]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ThreeFormLocalBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def threeFormResidueMean {p : ℕ} [NeZero p] (j : ZMod p) (t : ℝ) : ℝ :=
  (∑ b : ZMod p, ∑ c : ZMod p,
    residueWeight t 0 b * residueWeight t 0 c * residueWeight t 0 (b + j * c)) / (p : ℝ) ^ 2

theorem residueWeight_nonneg {α : Type*} (a x : α) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ residueWeight t a x := by
  classical
  unfold residueWeight
  split_ifs <;> positivity

theorem residueWeight_le_one {α : Type*} (a x : α) {t : ℝ} (ht : t ≤ 1) :
    residueWeight t a x ≤ 1 := by
  classical
  unfold residueWeight
  split_ifs <;> linarith

theorem threeFormResidueMean_nonneg {p : ℕ} [NeZero p] (j : ZMod p) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ threeFormResidueMean j t := by
  unfold threeFormResidueMean
  exact div_nonneg (sum_nonneg (fun b _ => sum_nonneg (fun c _ =>
    mul_nonneg (mul_nonneg (residueWeight_nonneg _ _ ht) (residueWeight_nonneg _ _ ht))
      (residueWeight_nonneg _ _ ht)))) (sq_nonneg _)

theorem threeFormResidueMean_le_one {p : ℕ} [NeZero p] (j : ZMod p) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : threeFormResidueMean j t ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (div_le_one (sq_pos_of_pos hp0)).mpr
  calc
    _ ≤ ∑ _b : ZMod p, ∑ _c : ZMod p, (1 : ℝ) := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      calc
        _ ≤ 1 * 1 := mul_le_mul
          (by
            have h := mul_le_mul (residueWeight_le_one (0 : ZMod p) b ht1)
              (residueWeight_le_one (0 : ZMod p) c ht1)
              (residueWeight_nonneg (0 : ZMod p) c ht) zero_le_one
            simpa only [mul_one] using h)
          (residueWeight_le_one _ _ ht1) (residueWeight_nonneg _ _ ht) zero_le_one
        _ = 1 := mul_one _
    _ = _ := by simp [pow_two]

theorem threeFormResidueMean_nondegenerate {p : ℕ} [Fact p.Prime]
    (j : ZMod p) (hj : j ≠ 0) {t : ℝ} (_ht : 0 ≤ t) (ht1 : t ≤ 1) :
    threeFormResidueMean j t ≤ (1 - (1 - t) / p) ^ 3 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hidentity : threeFormResidueMean j t = (1 - (1 - t) / p) ^ 3 -
      (1 - t) ^ 3 * ((p : ℝ) - 1) / (p : ℝ) ^ 3 := by
    unfold threeFormResidueMean
    rw [three_affine_residue_sum j hj]
    field_simp
    ring
  rw [hidentity]
  exact sub_le_self _ (by positivity)

theorem one_le_cube_singular_factor {x d : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    1 ≤ (1 - d * x) ^ 3 * (1 + 24 * x) := by
  have hdx : 0 ≤ d * x := mul_nonneg hd hx
  have hdxle : d * x ≤ x := mul_le_of_le_one_left hx hd1
  have hcube : (1 / 8 : ℝ) ≤ (1 - d * x) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show (1 / 2 : ℝ) ≤ 1 - d * x by linarith) 3
    norm_num at h
    exact h
  have hbernoulli : 1 - 3 * x ≤ (1 - d * x) ^ 3 := by
    have hprod := mul_nonneg (sq_nonneg (d * x)) (show 0 ≤ 3 - d * x by linarith)
    nlinarith
  have hextra := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 24 * x by positivity)
  nlinarith

theorem threeFormResidueMean_bound {p : ℕ} [Fact p.Prime]
    (j : ZMod p) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    threeFormResidueMean j t ≤ (1 - (1 - t) / p) ^ 3 *
      (if j = 0 then 1 + 24 / (p : ℝ) else 1) := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    refine (threeFormResidueMean_le_one j ht ht1).trans ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    simpa only [div_eq_mul_inv, one_mul] using one_le_cube_singular_factor
      (by positivity : (0 : ℝ) ≤ 1 / p) hx (by linarith : 0 ≤ 1 - t)
      (by linarith : 1 - t ≤ 1)
  · rw [ite_eq_right hj, mul_one]
    exact threeFormResidueMean_nondegenerate j hj ht ht1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MixedThreeFormLocal.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
theorem three_affine_residue_sum_mixed {p : ℕ} [Fact p.Prime]
    (j : ZMod p) (hj : j ≠ 0) (t u v : ℝ) :
    (∑ b : ZMod p, ∑ c : ZMod p,
      residueWeight t 0 b * residueWeight u 0 c * residueWeight v 0 (b + j * c)) =
      u * ((p : ℝ) - 1 + t * v) + ((p : ℝ) - 1) * ((p : ℝ) - 2 + t + v) := by
  rw [sum_comm]
  have hinner (c : ZMod p) : (∑ b : ZMod p,
      residueWeight t 0 b * residueWeight u 0 c * residueWeight v 0 (b + j * c)) =
      if c = 0 then u * ((p : ℝ) - 1 + t * v) else (p : ℝ) - 2 + t + v := by
    by_cases hc : c = 0
    · subst c
      simp only [mul_zero, add_zero, residueWeight, ite_true]
      calc
        _ = u * ∑ b : ZMod p, residueWeight (t * v) 0 b := by
          rw [mul_sum]
          apply sum_congr rfl
          intro b _
          by_cases hb : b = 0 <;> simp [residueWeight, hb]
          ring
        _ = _ := by rw [sum_residueWeight, ZMod.card]
    · have hroot : (0 : ZMod p) ≠ -(j * c) := by
        intro h
        exact mul_ne_zero hj hc (neg_eq_zero.mp h.symm)
      have heq (b : ZMod p) : residueWeight v 0 (b + j * c) = residueWeight v (-(j * c)) b := by
        simp [residueWeight, add_eq_zero_iff_eq_neg]
      simp only [hc, residueWeight, ite_false, mul_one]
      change (∑ b : ZMod p, residueWeight t 0 b * residueWeight v 0 (b + j * c)) = _
      simp_rw [heq]
      simpa only [ZMod.card] using sum_two_residueWeights t v (0 : ZMod p) (-(j * c)) hroot
  simp_rw [hinner]
  have heq (c : ZMod p) :
      (if c = 0 then u * ((p : ℝ) - 1 + t * v) else (p : ℝ) - 2 + t + v) =
      ((p : ℝ) - 2 + t + v) +
        (if c = 0 then u * ((p : ℝ) - 1 + t * v) - ((p : ℝ) - 2 + t + v) else 0) := by
    by_cases hc : c = 0 <;> simp [hc]
  simp_rw [heq]
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

noncomputable def mixedThreeFormMean {p : ℕ} [NeZero p]
    (j : ZMod p) (t u v : ℝ) : ℝ :=
  (∑ b : ZMod p, ∑ c : ZMod p,
    residueWeight t 0 b * residueWeight u 0 c * residueWeight v 0 (b + j * c)) / (p : ℝ) ^ 2

theorem mixedThreeFormMean_nonneg {p : ℕ} [NeZero p]
    (j : ZMod p) {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ mixedThreeFormMean j t u v :=
  div_nonneg (sum_nonneg (fun _b _ => sum_nonneg (fun _c _ =>
    mul_nonneg (mul_nonneg (residueWeight_nonneg _ _ ht) (residueWeight_nonneg _ _ hu))
      (residueWeight_nonneg _ _ hv)))) (sq_nonneg _)

theorem mixedThreeFormMean_le_one {p : ℕ} [NeZero p]
    (j : ZMod p) {t u v : ℝ} (_ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    mixedThreeFormMean j t u v ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (div_le_one (sq_pos_of_pos hp0)).mpr
  calc
    _ ≤ ∑ _b : ZMod p, ∑ _c : ZMod p, (1 : ℝ) := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      have htu : residueWeight t 0 b * residueWeight u 0 c ≤ 1 := by
        simpa only [mul_one] using mul_le_mul (residueWeight_le_one _ _ ht1)
          (residueWeight_le_one _ _ hu1) (residueWeight_nonneg _ _ hu) zero_le_one
      simpa only [mul_one] using mul_le_mul htu (residueWeight_le_one _ _ hv1)
        (residueWeight_nonneg _ _ hv) zero_le_one
    _ = _ := by simp [pow_two]

theorem mixedThreeFormMean_nondegenerate {p : ℕ} [Fact p.Prime]
    (j : ZMod p) (hj : j ≠ 0) {t u v : ℝ} (ht : t ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1) :
    mixedThreeFormMean j t u v ≤
      (1 - (1 - t) / p) * (1 - (1 - u) / p) * (1 - (1 - v) / p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have heq : mixedThreeFormMean j t u v =
      (1 - (1 - t) / p) * (1 - (1 - u) / p) * (1 - (1 - v) / p) -
        (1 - t) * (1 - u) * (1 - v) * ((p : ℝ) - 1) / (p : ℝ) ^ 3 := by
    unfold mixedThreeFormMean
    rw [three_affine_residue_sum_mixed j hj]
    field_simp
    ring
  rw [heq]
  exact sub_le_self _ (by positivity)

theorem mixedThreeFormMean_bound {p : ℕ} [Fact p.Prime]
    (j : ZMod p) {t u v : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    mixedThreeFormMean j t u v ≤
      (1 - (1 - t) / p) * (1 - (1 - u) / p) * (1 - (1 - v) / p) *
        (if j = 0 then 1 + 24 / (p : ℝ) else 1) := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hc : 1 ≤ (1 - 1 / (p : ℝ)) ^ 3 * (1 + 24 / (p : ℝ)) := by
      simpa only [one_mul, div_eq_mul_inv] using
        one_le_cube_singular_factor (by positivity : (0 : ℝ) ≤ 1 / p) hx (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hmin : (1 - 1 / (p : ℝ)) ^ 3 ≤
        (1 - (1 - t) / p) * (1 - (1 - u) / p) * (1 - (1 - v) / p) := by
      have hbase : 0 ≤ 1 - 1 / (p : ℝ) := by linarith
      have ht' : 1 - 1 / (p : ℝ) ≤ 1 - (1 - t) / p := by
        have := div_nonneg ht hp0.le
        linarith [sub_div 1 t (p : ℝ)]
      have hu' : 1 - 1 / (p : ℝ) ≤ 1 - (1 - u) / p := by
        have := div_nonneg hu hp0.le
        linarith [sub_div 1 u (p : ℝ)]
      have hv' : 1 - 1 / (p : ℝ) ≤ 1 - (1 - v) / p := by
        have := div_nonneg hv hp0.le
        linarith [sub_div 1 v (p : ℝ)]
      calc
        _ = (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul ht' hu' hbase (hbase.trans ht')) hv' hbase
          (mul_nonneg (hbase.trans ht') (hbase.trans hu'))
    exact (mixedThreeFormMean_le_one j ht ht1 hu hu1 hv hv1).trans
      (hc.trans (mul_le_mul_of_nonneg_right hmin (by positivity)))
  · rw [ite_eq_right hj, mul_one]
    exact mixedThreeFormMean_nondegenerate j hj ht1 hu1 hv1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CRTMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem crt_uniform_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (F : (∀ i, ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i, m i), F (fun i => (n : ZMod (m i)))) / (∏ i, (m i : ℝ)) =
      ∑ x, finiteProductMass (fun i (_ : ZMod (m i)) => 1 / (m i : ℝ)) x * F x := by
  classical
  let : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e := ZMod.prodEquivPi m hcop
  have heval (n : ℕ) : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) := map_natCast e n
  have hr := residue_sum_eq_range (fun a : ZMod (∏ i, m i) => (F (e a) : ℂ))
  simp only [heval] at hr
  have hr' : (∑ a : ZMod (∏ i, m i), F (e a)) =
      ∑ n ∈ range (∏ i, m i), F (fun i => (n : ZMod (m i))) := by exact_mod_cast hr
  have hs : (∑ a : ZMod (∏ i, m i), F (e a)) = ∑ x, F x :=
    e.toEquiv.sum_comp F
  rw [← hr', hs, sum_div]
  apply sum_congr rfl
  intro x _
  simp only [finiteProductMass, prod_div_distrib, prod_const_one]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConsecutiveCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem consecutive_crt_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : (P → Bool × Bool) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p), F (fun p => consecutivePrimeHit (n : ZMod p.val))) /
        (∏ p ∈ P, (p : ℝ)) =
      ∑ x, finiteProductMass (fun (p : P) => consecutiveHitMass (1 / (p.val : ℝ))) x * F x := by
  classical
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : P => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc := crt_uniform_mean (fun p : P => p.val) hcop
    (fun x => F (fun p => consecutivePrimeHit (x p)))
  have hl (p : P) : finitePushMass (fun (_ : ZMod p.val) => 1 / (p.val : ℝ))
      consecutivePrimeHit = consecutiveHitMass (1 / (p.val : ℝ)) := by
    funext v
    simpa only [finitePushMass] using consecutivePrimeHit_fiber (hP p.val p.property) v
  have hp := finiteProductMass_pushforward_test (fun (p : P) (_ : ZMod p.val) => 1 / (p.val : ℝ))
    (fun (_p : P) => consecutivePrimeHit) (fun x => (F x : ℂ))
  simp only [hl] at hp
  have hp' : (∑ x, finiteProductMass (fun (p : P) => consecutiveHitMass (1 / (p.val : ℝ))) x * F x) =
      ∑ x, finiteProductMass (fun (p : P) (_ : ZMod p.val) => 1 / (p.val : ℝ)) x *
        F (fun p => consecutivePrimeHit (x p)) := by exact_mod_cast hp
  rw [P.prod_coe_sort (fun p : ℕ => p), P.prod_coe_sort (fun p : ℕ => (p : ℝ))] at hc
  exact hc.trans hp'.symm

theorem consecutive_prime_product_l1 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ x, |finiteProductMass (fun (p : P) => consecutiveHitMass (1 / (p.val : ℝ))) x -
      finiteProductMass (fun (p : P) => independentHitMass (1 / (p.val : ℝ))) x|) ≤
      4 * ∑ p ∈ P, 1 / (p : ℝ)^2 := by
  classical
  have hq (p : P) : 0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ p.val := by exact_mod_cast (hP p.val p.property).one_le
    exact ⟨by positivity, by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1⟩
  have htwo (p : P) : 2 * (1 / (p.val : ℝ)) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ p.val := by exact_mod_cast (hP p.val p.property).two_le
    have hp : (0 : ℝ) < p.val := by linarith
    calc
      2 * (1 / (p.val : ℝ)) = 2 / (p.val : ℝ) := by ring
      _ ≤ 1 := (div_le_one hp).mpr h2
  have h := finiteProductMass_l1_le
    (fun (p : P) => consecutiveHitMass (1 / (p.val : ℝ)))
    (fun (p : P) => independentHitMass (1 / (p.val : ℝ)))
    (fun p v => consecutiveHitMass_nonneg (hq p).1 (htwo p) v)
    (fun p v => mul_nonneg (bernoulliBitMass_nonneg (hq p) v.1)
      (bernoulliBitMass_nonneg (hq p) v.2))
    (fun p => consecutiveHitMass_sum _) (fun p => independentHitMass_sum _)
  simp only [consecutiveHitMass_l1, one_div_pow, ← mul_sum] at h
  rw [P.sum_coe_sort (fun p : ℕ => 1 / (p : ℝ)^2)] at h
  exact h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPartialSummation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open MeasureTheory Finset


theorem weighted_counting_error_le (w : ℕ → ℝ) (F φ φ' : ℝ → ℝ)
    {a b ε M N : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b)) (hF : ContinuousOn F (Set.Icc a b))
    (hvalue : ∀ t ∈ Set.Icc a b, |φ t| ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b, |φ' t| ≤ N)
    (herr : ∀ t ∈ Set.Icc a b, |finiteCountingFunction w t - F t| ≤ ε * t) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, φ n * w n) -
      (φ b * F b - φ a * F a - ∫ t in a..b, φ' t * F t)| ≤
      ε * b * (2 * M + N * (b - a)) := by
  have hd : ContinuousOn (deriv φ) (Set.Icc a b) := hφ'.congr (fun t ht => (hφ t ht).deriv)
  have hAbel := sum_mul_eq_sub_sub_integral_mul (c := w) ha hab
    (fun t ht => (hφ t ht).differentiableAt) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  have hiw : IntervalIntegrable (fun t => φ' t * finiteCountingFunction w t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrableOn_mul_sum_Icc w ha hφ'.integrableOn_Icc
  have hiF : IntervalIntegrable (fun t => φ' t * F t) volume a b :=
    (hφ'.mul hF).intervalIntegrable_of_Icc hab
  have hid : (∫ t in a..b, deriv φ t * ∑ n ∈ Icc 0 ⌊t⌋₊, w n) =
      ∫ t in a..b, φ' t * finiteCountingFunction w t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(hφ t ht).deriv]
    rfl
  rw [hid] at hAbel
  have hdiff : (∫ t in a..b, φ' t * finiteCountingFunction w t) -
      (∫ t in a..b, φ' t * F t) =
      ∫ t in a..b, φ' t * (finiteCountingFunction w t - F t) := by
    rw [← intervalIntegral.integral_sub hiw hiF]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hE (t : ℝ) (ht : t ∈ Set.Icc a b) : |finiteCountingFunction w t - F t| ≤ ε * b :=
    (herr t ht).trans (mul_le_mul_of_nonneg_left ht.2 hε)
  have hboundary (t : ℝ) (ht : t ∈ Set.Icc a b) :
      |φ t * (finiteCountingFunction w t - F t)| ≤ M * (ε * b) := by
    rw [abs_mul]
    exact mul_le_mul (hvalue t ht) (hE t ht) (abs_nonneg _) hM
  have hint : |∫ t in a..b, φ' t * (finiteCountingFunction w t - F t)| ≤ N * (ε * b) * (b - a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun t => φ' t * (finiteCountingFunction w t - F t))
      (C := N * (ε * b)) (fun t ht => by
        have ht' : t ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hderiv t ht') (hE t ht') (abs_nonneg _) hN)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have heq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, φ n * w n) -
      (φ b * F b - φ a * F a - ∫ t in a..b, φ' t * F t) =
      φ b * (finiteCountingFunction w b - F b) - φ a * (finiteCountingFunction w a - F a) -
        ∫ t in a..b, φ' t * (finiteCountingFunction w t - F t) := by
    rw [← hdiff, hAbel]
    unfold finiteCountingFunction
    ring
  rw [heq]
  calc
    _ ≤ |φ b * (finiteCountingFunction w b - F b)| +
        |φ a * (finiteCountingFunction w a - F a)| +
        |∫ t in a..b, φ' t * (finiteCountingFunction w t - F t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ M * (ε * b) + M * (ε * b) + N * (ε * b) * (b - a) :=
      (add_le_add) (add_le_add (hboundary b ⟨hab, le_rfl⟩) (hboundary a ⟨le_rfl, hab⟩)) hint
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReducedArcLifts.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem val_finEquiv (q : ℕ) [NeZero q] (r : Fin q) :
    (ZMod.finEquiv q r).val = r.val := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

noncomputable def arcLiftEquiv (j q : ℕ) [NeZero (j*q)] :
    Fin j × Fin q ≃ ZMod (j*q) :=
  finProdFinEquiv.trans (ZMod.finEquiv (j*q)).toEquiv

theorem arcLiftEquiv_val {j q : ℕ} [NeZero (j*q)] (t : Fin j) (r : Fin q) :
    (arcLiftEquiv j q (t,r)).val = r.val+q*t.val := by
  exact val_finEquiv (j*q) (finProdFinEquiv (t,r))

theorem arcLiftEquiv_coprime {j q : ℕ} [NeZero (j*q)] (t : Fin j) (r : Fin q) :
    (arcLiftEquiv j q (t,r)).val.Coprime q ↔ r.val.Coprime q := by
  rw [arcLiftEquiv_val,← ZMod.coprime_mod_iff_coprime]
  simp [Nat.add_mod,Nat.mod_eq_of_lt r.isLt]


theorem reducedArc_lift_count (j q : ℕ) [NeZero j] [NeZero q] [NeZero (j*q)] :
    (∑ h : ZMod (j*q), if h.val.Coprime q then (1 : ℝ) else 0) = (j : ℝ)*q.totient := by
  classical
  have hqcount : (∑ r : Fin q, if r.val.Coprime q then (1 : ℝ) else 0) = q.totient := by
    rw [← coprime_residue_count q]
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro r
    change (if r.val.Coprime q then (1 : ℝ) else 0) =
      if (ZMod.finEquiv q r).val.Coprime q then 1 else 0
    rw [val_finEquiv]
  calc
    _ = ∑ x : Fin j × Fin q, if x.2.val.Coprime q then (1 : ℝ) else 0 := by
      symm
      apply Fintype.sum_equiv (arcLiftEquiv j q)
      rintro ⟨t,r⟩
      simp only [arcLiftEquiv_coprime t r]
    _ = _ := by simp only [Fintype.sum_prod_type,hqcount,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem arcLiftEquiv_location {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (t : Fin j) (r : Fin q) :
    ((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ) =
      ((r.val : ℝ)/q+t.val)/j := by
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [arcLiftEquiv_val]
  push_cast
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RationalUnitRepresentatives.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem isUnit_intCast_of_natAbs_coprime {q : ℕ} (n : ℤ) (hn : n.natAbs.Coprime q) :
    IsUnit (n : ZMod q) := by
  have hunit := (ZMod.unitOfCoprime n.natAbs hn).isUnit
  rw [ZMod.coe_unitOfCoprime] at hunit
  by_cases hsign : 0 ≤ n
  · have he : (n.natAbs : ZMod q) = (n : ZMod q) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hsign]
    rwa [he] at hunit
  · have he : (n.natAbs : ZMod q) = -(n : ZMod q) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign),Int.cast_neg]
    rw [he] at hunit
    simpa only [neg_neg] using hunit.neg

theorem rational_eq_unit_fraction_add_int (r : ℚ) :
    let : NeZero r.den := ⟨r.pos.ne'⟩
    ∃ (u : (ZMod r.den)ˣ) (k : ℤ),
      (r : ℝ) = ((u : ZMod r.den).val : ℝ)/r.den+k := by
  let : NeZero r.den := ⟨r.pos.ne'⟩
  obtain ⟨u,hu⟩ := isUnit_intCast_of_natAbs_coprime r.num r.reduced
  have he : (((u : ZMod r.den).val : ℕ) : ZMod r.den) = (r.num : ZMod r.den) := by
    rw [ZMod.natCast_zmod_val,hu]
  have hd : (r.den : ℤ) ∣ r.num-((u : ZMod r.den).val : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    simpa only [Int.cast_natCast] using he
  obtain ⟨k,hk⟩ := hd
  refine ⟨u,k,?_⟩
  have hr : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hk' : (r.num : ℝ)-((u : ZMod r.den).val : ℝ) = (r.den : ℝ)*k := by
    exact_mod_cast hk
  rw [Rat.cast_def]
  apply (div_eq_iff hr).mpr
  field_simp
  nlinarith

theorem unit_fraction_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    (((u : ZMod q).val : ℚ)/q).den = q := by
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hc : (((u : ZMod q).val : ℤ).natAbs).Coprime ((q : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using ZMod.val_coe_unit_coprime u
  have h := Rat.den_div_eq_of_coprime hq hc
  apply Int.ofNat_inj.mp
  simpa only [Int.cast_natCast] using h

theorem unit_fraction_add_int_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (k : ℤ) :
    ((((u : ZMod q).val : ℚ)/q)+(k : ℚ)).den = q := by
  rw [Rat.add_intCast_den,unit_fraction_den]

theorem unit_fraction_add_int_injective {q : ℕ} [NeZero q]
    (u v : (ZMod q)ˣ) (k l : ℤ)
    (he : ((u : ZMod q).val : ℝ)/q+k = ((v : ZMod q).val : ℝ)/q+l) :
    u = v ∧ k = l := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hu : 0 ≤ ((u : ZMod q).val : ℝ)/q := by positivity
  have hv : 0 ≤ ((v : ZMod q).val : ℝ)/q := by positivity
  have hu1 : ((u : ZMod q).val : ℝ)/q < 1 :=
    (div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt (u : ZMod q))
  have hv1 : ((v : ZMod q).val : ℝ)/q < 1 :=
    (div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt (v : ZMod q))
  have hkl : k < l+1 := by
    exact_mod_cast (show (k : ℝ) < (l : ℝ)+1 by linarith)
  have hlk : l < k+1 := by
    exact_mod_cast (show (l : ℝ) < (k : ℝ)+1 by linarith)
  have hkeq : k = l := by omega
  refine ⟨?_,hkeq⟩
  apply Units.val_injective
  apply ZMod.val_injective
  have he' : ((u : ZMod q).val : ℝ)/q = ((v : ZMod q).val : ℝ)/q := by
    rw [hkeq] at he
    linarith
  have hv' := (div_left_inj' hq.ne').mp he'
  exact_mod_cast hv'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReducedRationalEquiv.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

abbrev ReducedRationalData := Σ q : ℕ+, (ZMod (q : ℕ))ˣ × ℤ

noncomputable def reducedRationalValue (d : ReducedRationalData) : ℚ :=
  (((d.2.1 : ZMod (d.1 : ℕ)).val : ℚ)/(d.1 : ℕ))+(d.2.2 : ℚ)

theorem reducedRationalValue_den (d : ReducedRationalData) :
    (reducedRationalValue d).den = (d.1 : ℕ) :=
  unit_fraction_add_int_den d.2.1 d.2.2

theorem reducedRationalValue_injective : Function.Injective reducedRationalValue := by
  rintro ⟨q,⟨u,k⟩⟩ ⟨q',⟨v,l⟩⟩ he
  have hq : q = q' := by
    apply Subtype.ext
    have h := congrArg Rat.den he
    rw [reducedRationalValue_den,reducedRationalValue_den] at h
    exact h
  subst q'
  have he' : ((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+k =
      ((v : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+l := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) he
    simpa only [reducedRationalValue,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast] using h
  obtain ⟨hu,hk⟩ := unit_fraction_add_int_injective u v k l he'
  subst v
  subst l
  rfl

theorem reducedRationalValue_surjective : Function.Surjective reducedRationalValue := by
  intro r
  obtain ⟨u,k,he⟩ := rational_eq_unit_fraction_add_int r
  refine ⟨⟨⟨r.den,r.pos⟩,⟨u,k⟩⟩,?_⟩
  change (((u : ZMod r.den).val : ℚ)/r.den)+(k : ℚ) = r
  apply (Rat.cast_injective (α := ℝ))
  simpa only [reducedRationalValue,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
    using he.symm

noncomputable def reducedRationalEquiv : ReducedRationalData ≃ ℚ :=
  Equiv.ofBijective reducedRationalValue
    ⟨reducedRationalValue_injective,reducedRationalValue_surjective⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LiftedRationalEquiv.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

abbrev LiftedRationalData (j : ℕ) :=
  Σ q : ℕ+, (ZMod (q : ℕ))ˣ × (Fin j × ℤ)

noncomputable def liftedRationalEquiv (j : ℕ) [NeZero j] :
    LiftedRationalData j ≃ ℚ :=
  (Equiv.sigmaCongrRight (fun q : ℕ+ =>
    Equiv.prodCongr (Equiv.refl (ZMod (q : ℕ))ˣ)
      ((Equiv.prodComm (Fin j) ℤ).trans
        ((Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl (Fin j))).trans
          (Int.divModEquiv j).symm)))).trans
    (reducedRationalEquiv.trans (Equiv.neg ℚ))

theorem liftedRationalEquiv_den (j : ℕ) [NeZero j] (d : LiftedRationalData j) :
    (liftedRationalEquiv j d).den = (d.1 : ℕ) := by
  change (-reducedRationalValue _).den = _
  rw [Rat.neg_den, reducedRationalValue_den]
  rfl

theorem liftedRationalEquiv_cast (j : ℕ) [NeZero j] (q : ℕ+)
    (u : (ZMod (q : ℕ))ˣ) (t : Fin j) (k : ℤ) :
    (liftedRationalEquiv j ⟨q,u,t,k⟩ : ℝ) =
      -(j : ℝ)*((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-k) := by
  simp only [liftedRationalEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.refl_apply, Int.divModEquiv_symm_apply, Equiv.neg_apply]
  have hv (d : ReducedRationalData) : reducedRationalEquiv d = reducedRationalValue d := rfl
  simp only [hv,reducedRationalValue]
  push_cast
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  field_simp
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AtomicProductMeasure.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped NNReal ENNReal

noncomputable def finitePointMeasure {Ω : Type*} [MeasurableSpace Ω] (t : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac t, inferInstance⟩

open Classical in
theorem finitePointMeasure_apply {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (t : Ω) (s : Set Ω) : finitePointMeasure t s = if t ∈ s then 1 else 0 := by
  by_cases h : t ∈ s <;> simp [finitePointMeasure, Measure.dirac_apply, h]

theorem finiteMeasure_sum_apply {Ω β : Type*} [MeasurableSpace Ω]
    (P : Finset β) (μ : β → FiniteMeasure Ω) (s : Set Ω) :
    (∑ p ∈ P, μ p) s = ∑ p ∈ P, μ p s := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih => simp only [sum_insert hp, FiniteMeasure.coeFn_add, Pi.add_apply, ih]

noncomputable def finiteAtomicMeasure (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) : FiniteMeasure ℝ :=
  ∑ p ∈ P, w p • finitePointMeasure (f p)

noncomputable def atomicTupleMeasure (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (h : ℕ) :
    FiniteMeasure (Fin h → ℝ) :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
    (∏ i, w (v i)) • finitePointMeasure (fun i => f (v i))

open Classical in
theorem finiteAtomicMeasure_apply (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (s : Set ℝ) :
    finiteAtomicMeasure P w f s = ∑ p ∈ P, if f p ∈ s then w p else 0 := by
  rw [finiteAtomicMeasure, finiteMeasure_sum_apply]
  apply sum_congr rfl
  intro p hp
  rw [FiniteMeasure.smul_apply, smul_eq_mul, finitePointMeasure_apply]
  split_ifs <;> simp

open Classical in
theorem atomicTupleMeasure_apply (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ)
    (h : ℕ) (s : Set (Fin h → ℝ)) :
    atomicTupleMeasure P w f h s = ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
      if (fun i => f (v i)) ∈ s then ∏ i, w (v i) else 0 := by
  rw [atomicTupleMeasure, finiteMeasure_sum_apply]
  apply sum_congr rfl
  intro v hv
  rw [FiniteMeasure.smul_apply, smul_eq_mul, finitePointMeasure_apply]
  split_ifs <;> simp

theorem finiteAtomicMeasure_pi (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (h : ℕ) :
    FiniteMeasure.pi (fun _ : Fin h => finiteAtomicMeasure P w f) = atomicTupleMeasure P w f h := by
  classical
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he : atomicTupleMeasure P w f h (Set.pi Set.univ s) =
      ∏ i, finiteAtomicMeasure P w f (s i) := by
    rw [atomicTupleMeasure_apply]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    calc
      _ = ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
          ∏ i, if f (v i) ∈ s i then w (v i) else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [Fintype.prod_ite_zero]
        split_ifs <;> rfl
      _ = ∏ i : Fin h, ∑ p ∈ P, if f p ∈ s i then w p else 0 :=
        by
          symm
          rw [prod_univ_sum]
      _ = _ := by simp only [finiteAtomicMeasure_apply]
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SublevelContinuity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem sublevel_measure_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) {R : Set Ω} (hR : MeasurableSet R)
    {f : Ω → ℝ} (hf : Measurable f) {u : ℝ}
    (hu : (μ : Measure Ω) {t | f t = u} = 0) :
    ContinuousAt (fun v : ℝ => (μ (R ∩ {t | f t ≤ v}) : ℝ)) u := by
  classical
  let g (v : ℝ) : Ω → ℝ := (R ∩ {t | f t ≤ v}).indicator 1
  have hgmeas (v : ℝ) : AEStronglyMeasurable (g v) (μ : Measure Ω) :=
    (measurable_const.indicator (hR.inter (hf measurableSet_Iic))).aestronglyMeasurable
  have hbound (v : ℝ) (t : Ω) : ‖g v t‖ ≤ 1 := by
    simp only [g, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hne : ∀ᵐ t ∂(μ : Measure Ω), f t ≠ u := by
    rw [ae_iff]
    simpa only [not_not] using hu
  have hlim : ∀ᵐ t ∂(μ : Measure Ω), Tendsto (fun v => g v t) (𝓝 u) (𝓝 (g u t)) := by
    filter_upwards [hne] with t ht
    by_cases htR : t ∈ R
    · rcases lt_or_gt_of_ne ht with htu | hut
      · have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 u] (fun v => g v t) := by
          filter_upwards [eventually_gt_nhds htu] with v hv
          simp [g, htR, hv.le]
        simpa [g, htR, htu.le] using tendsto_const_nhds.congr' he
      · have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 u] (fun v => g v t) := by
          filter_upwards [eventually_lt_nhds hut] with v hv
          simp [g, htR, not_le.mpr hv]
        simpa [g, htR, not_le.mpr hut] using tendsto_const_nhds.congr' he
    · simp [g, htR]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure Ω))
    (fun _ => (1 : ℝ)) (.of_forall hgmeas)
    (.of_forall (fun v => .of_forall (hbound v))) (integrable_const 1) hlim
  have he (v : ℝ) : (∫ t, g v t ∂(μ : Measure Ω)) = (μ (R ∩ {t | f t ≤ v}) : ℝ) := by
    exact integral_indicator_one (hR.inter (hf measurableSet_Iic))
  simpa only [ContinuousAt, he] using h

theorem primeBoxCutoff_measure_continuous {c : ℝ} (n : ℕ)
    (a b : Fin (n+1) → ℝ) :
    Continuous (fun u : ℝ => ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply sublevel_measure_continuousAt _ (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact pi_sum_level_null _ n u

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SampledColumnTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

theorem finiteProbability_eq_expectation {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (P : Ω → Prop) :
    finiteProbability w P = finiteExpectation w (fun x => if P x then 1 else 0) := by
  unfold finiteProbability finiteExpectation
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx]

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]

theorem sampledColumn_tail (hMC : FiniteMcDiarmidInput ι A)
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b, E i j a b = E j i b a)
    (hHsym : ∀ i j a b, H i j a b = H j i b a)
    (hEdiag : ∀ i a, E i i a a = 0) (hHdiag : ∀ i a, H i i a a = 0)
    (hdom : ∀ i j a b, |E i j a b| ≤ H i j a b)
    {C q d e L u a : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hgap : C < d)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hmean : ∀ i b, |siteRowMean p H i b| ≤ C)
    (hsquareH : ∀ i, siteRowSquareMass p H i ≤ q)
    (hsquareE : ∀ i, siteRowSquareMass p E i ≤ q)
    (htest : ∀ g h : ι → A → ℝ, (∀ i b, |g i b| ≤ 1) → (∀ i b, |h i b| ≤ 1) →
      siteTestMean p E g h ≤ (Fintype.card ι : ℝ)*e)
    (hbad : (Fintype.card ι : ℝ)*q/(d-C)^2 < 1)
    (hbound : e + Real.sqrt q + L*((Fintype.card ι : ℝ)*q/(d-C)^2) ≤ u)
    (hcut : u+a < L) {m : ℕ} (s : ColumnSample (ι := ι) m) :
    finiteProbability (siteProductMass p)
      (fun x => (∀ i, siteRowSum H i x ≤ d) ∧
        u+a < columnSampleNorm (realizedSiteKernel E x) s) ≤
      Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2)) := by
  let J : Finset ι := univ.image s.1
  let R := maskedSiteKernel J E
  let V := maskedSiteKernel J H
  let Z := fun t x => siteColumnResponse R (sampledSiteTest E s t) x/Fintype.card ι
  have hH : ∀ i j b c, 0 ≤ H i j b c := fun i j b c => (abs_nonneg _).trans (hdom i j b c)
  have hR : ∀ i j b c, R i j b c = R j i c b := by
    intro i j b c
    simp only [R,maskedSiteKernel]
    simp only [and_comm]
    rw [hEsym]
  have hV : ∀ i j b c, V i j b c = V j i c b := by
    intro i j b c
    simp only [V,maskedSiteKernel]
    simp only [and_comm]
    rw [hHsym]
  have hRV : ∀ i j b c, |R i j b c| ≤ V i j b c := by
    intro i j b c
    dsimp only [R,V,maskedSiteKernel]
    split_ifs <;> first | exact hdom i j b c | simp
  have htail (t : ι → A) :
      finiteProbability (siteProductMass (frozenSiteMass p J t))
        (fun x => (∀ i, siteRowSum H i x ≤ d) ∧ u+a < Z t x) ≤
        Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2)) := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh := siteColumnResponse_concentration hMC (frozenSiteMass p J t)
      (frozenSiteMass_nonneg p hp J t) (frozenSiteMass_sum p hpone J t) R V hR hV
      (maskedSiteKernel_diag J E hEdiag) (maskedSiteKernel_diag J H hHdiag) hRV
      (sampledSiteTest E s t) (sampledSiteTest_bound E s t) hd hgap hL ha
      (maskedSiteKernel_mean_le p hp J t H hH hC hmean)
      (fun i => (maskedSiteKernel_square_le p hp J t H i).trans (hsquareH i))
      (fun i => (maskedSiteKernel_square_le p hp J t E i).trans (hsquareE i))
      (fun h hh => siteTestMean_restriction_bound p hpone E _ htest J t _ h
        (sampledSiteTest_bound E s t) hh) hbad
      (by simpa only [mul_div_cancel_left₀ _ hn] using hbound) hcut
    refine (finiteProbability_mono _
      (siteProductMass_nonneg _ (frozenSiteMass_nonneg p hp J t)) ?_).trans hh
    intro x hx
    exact ⟨fun i => (maskedSiteKernel_row_le H hH J x i).trans (hx.1 i),hx.2⟩
  let F : (ι → A) → (ι → A) → ℝ := fun t x =>
    if (∀ i, siteRowSum H i x ≤ d) ∧ u+a < Z t x then 1 else 0
  have hF : ∀ t x, (∀ i ∈ J, x i = t i) → F t x = F x x := by
    intro t x hx
    have he := sampledSiteTest_agree E s t x hx
    simp only [F,Z,he]
  have hid := frozenSiteMass_disintegrate p hpone J F hF
  rw [finiteProbability_eq_expectation]
  have hz (x : ι → A) : columnSampleNorm (realizedSiteKernel E x) s = Z x x :=
    columnSampleNorm_eq_response E s x
  simp only [hz]
  change finiteExpectation (siteProductMass p) (fun x => F x x) ≤ _
  rw [hid]
  calc
    _ ≤ finiteExpectation (siteProductMass p)
        (fun _ => Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2))) := by
      apply finiteExpectation_mono _ (siteProductMass_nonneg p hp)
      intro t
      have hh := htail t
      rw [finiteProbability_eq_expectation] at hh
      convert hh using 1
      unfold finiteExpectation
      apply sum_congr rfl
      intro x _
      by_cases hx : (∀ i, siteRowSum H i x ≤ d) ∧ u+a < Z t x <;> simp [F,hx]
    _ = _ := finiteExpectation_const _ (siteProductMass_sum p hpone) _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogErrorAllCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics Set Finset
open scoped Topology

theorem squarefreeSummatory_abs_le {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hx : 0 ≤ x) :
    |squarefreeSummatory z x| ≤ x := by
  unfold squarefreeSummatory
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, |squarefreeWeight z n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, (1:ℝ) := sum_le_sum (fun n _ => squarefreeWeight_abs_le_one hz hz1 n)
    _ = (⌊x⌋₊:ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

theorem log_error_all_cutoffs {A P : ℝ → ℝ} {μ : ℝ}
    (hA : ∀ x : ℝ, 3 ≤ x → |A x| ≤ x)
    (hP : ∀ x : ℝ, 3 ≤ x → ContinuousAt P x)
    (he : (fun x : ℝ => A x-x*P x) =O[atTop] (fun x => x*(Real.log x)^μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
      |A x-x*P x| ≤ C*x*(Real.log x)^μ := by
  obtain ⟨B,hB,hbound⟩ := isBigO_iff'.mp he
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hbound
  let Y := max 3 x₀
  let G : ℝ → ℝ := fun x => (1+|P x|)/(Real.log x)^μ
  have hG : ContinuousOn G (Icc 3 Y) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hl : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.add (hP x hx.1).abs).div
      ((Real.continuousAt_log hxpos.ne').rpow_const (Or.inl hl.ne'))
      (Real.rpow_pos_of_pos hl μ).ne'
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine ⟨B+|D|+1,by positivity,?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 < (Real.log x)^μ := Real.rpow_pos_of_pos hl μ
  by_cases hxx : x₀ ≤ x
  · have h := hx₀ x hxx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mul_pos hxpos hp)] at h
    calc
      _ ≤ B*(x*(Real.log x)^μ) := h
      _ ≤ (B+|D|+1)*(x*(Real.log x)^μ) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) (mul_pos hxpos hp).le
      _ = _ := by ring
  · have hxY : x ≤ Y := (le_of_not_ge hxx).trans (le_max_right _ _)
    have hg : G x ≤ D := by
      have h := hD x ⟨hx,hxY⟩
      exact (le_abs_self (G x)).trans (by simpa only [Real.norm_eq_abs] using h)
    have hg' : 1+|P x| ≤ D*(Real.log x)^μ := (div_le_iff₀ hp).mp hg
    have ha : |A x-x*P x| ≤ x*(1+|P x|) := by
      calc
        _ ≤ |A x|+|x*P x| := abs_sub _ _
        _ ≤ x+x*|P x| := by rw [abs_mul,abs_of_pos hxpos]; exact add_le_add (hA x hx) le_rfl
        _ = _ := by ring
    calc
      _ ≤ x*(1+|P x|) := ha
      _ ≤ x*(D*(Real.log x)^μ) := mul_le_mul_of_nonneg_left hg' hxpos.le
      _ = D*(x*(Real.log x)^μ) := by ring
      _ ≤ (B+|D|+1)*(x*(Real.log x)^μ) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (mul_pos hxpos hp).le
      _ = _ := by ring

end JointDickman

end OAI

end
