import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity

/-
SPDX-License-Identifier: Apache-2.0
The exact square-root limit is provided by PR #13111. Its proof uses the
registered half-plane theorem and the three-form product law.
The first comparison adapts the argument of
Conjectures.Erdos.SmoothTriplesClosedThresholdPrefixDiscrepancy
to a threshold that varies with the integer. The mean is then
transferred to logarithmic weights by summation by parts.
If n = pk has a prime factor larger than its own square root but at most
the endpoint square root, then k is smaller than that prime. Counting
these pairs bounds the moving-cutoff discrepancy by sqrt(X) pi(sqrt(X)).
-/

open TripleDensity Filter Finset Real MeasureTheory Topology
open scoped Classical
noncomputable section
namespace MovingRootsNumeric

def z (n : ℕ) := x (n:ℝ) n
def v (n : ℕ) := z n * z (n-1) * z (n-2)
def b (n : ℕ) : ℝ := (v (n+2) : ℝ)

theorem z_zero : z 0 = 0 := by simp [z,x]
theorem v_zero : v 0 = 0 := by simp [v,z_zero]
theorem v_one : v 1 = 0 := by simp [v,z_zero]
theorem b_zero : b 0 = 0 := by simp [b,v,z_zero]
theorem z_bin (n) : z n = 0 ∨ z n = 1 := binary n n

lemma v_bound (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
  rcases z_bin n with hn|hn <;> rcases z_bin (n-1) with hu|hu <;>
    rcases z_bin (n-2) with hw|hw <;> simp [v,hn,hu,hw]

theorem b_eq (n : ℕ) (hn : 0 < n) :
    b n = if smooth n n ∧ smooth (n+1 : ℕ) (n+1) ∧ smooth (n+2 : ℕ) (n+2)
      then (1:ℝ) else 0 := by
  simp only [b, v, Nat.add_sub_cancel, show n+2-1 = n+1 by omega, z, x,
    hn, Nat.succ_pos, true_and]
  split_ifs <;> norm_num <;> grind

def errorsAt (X : ℝ) := ∑ n ∈ Icc 1 ⌊X⌋₊, |x X n - z n|

/-- For a changed indicator, write n = p k with k below p and
p at most the square root of the outer scale. -/
theorem count_error {X : ℝ} (hx : 0 ≤ X) :
    ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => x X n ≠ z n)).card ≤
      ⌊√X⌋₊ * Nat.primeCounting ⌊√X⌋₊ := by
  let K := Icc 1 ⌊√X⌋₊
  let P := Nat.primesLE ⌊√X⌋₊
  let f := fun w : ℕ × ℕ => w.2 * w.1
  have hs : ((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => x X n ≠ z n)) ⊆ (K ×ˢ P).image f := by
    intro n hn
    obtain ⟨hi,hne⟩ := mem_filter.mp hn
    obtain ⟨hp,hl⟩ := mem_Icc.mp hi
    have hn0 : 0 < n := hp
    have hu := (Nat.le_floor_iff hx).mp hl
    have he : ¬ smooth n n := by
      intro h
      have hg : smooth X n := fun p h₁ h₂ => (h p h₁ h₂).trans hu
      exact hne (by simp [z,x,hn0,h,hg])
    have hg : smooth X n := by
      by_contra h
      exact hne (by simp [z,x,h,he])
    unfold smooth at he
    push Not at he
    obtain ⟨p,hp',hd,hlarge⟩ := he
    have hsmall : p ≤ ⌊√X⌋₊ :=
      Nat.le_floor ((Real.le_sqrt (by positivity) hx).mpr (by simpa using hg p hp' hd))
    obtain ⟨k,rfl⟩ := hd
    have hlt : p * k < p ^ 2 := by exact_mod_cast hlarge
    have hkp : k ≤ p := by
      by_contra! h
      exact (not_le.mpr hlt) (by rw [sq]; exact Nat.mul_le_mul_left p h.le)
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn0)
    exact mem_image.mpr ⟨(k,p), mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkp.trans hsmall⟩,
      Nat.mem_primesLE.mpr ⟨hsmall,hp'⟩⟩,rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product]
  simp [K,P,Nat.primesLE_card_eq_primeCounting]

theorem errors_small :
    Tendsto (fun X => (errorsAt X : ℝ) / X) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (count_small.comp tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    unfold errorsAt
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  have he : errorsAt X = (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => x X n ≠ z n)).card : ℤ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun n _ => ?_
    rcases binary X n with h|h <;> rcases z_bin n with k|k <;> norm_num [h,k]
  rw [he, Int.cast_natCast]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_error hx.le)) hx.le).trans ?_
  rw [Nat.cast_mul]
  change _ ≤ count (√X) / √X
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.floor_le (sqrt_nonneg X)) (Nat.cast_nonneg _)) hx.le).trans (le_of_eq ?_)
  have hp := Real.sqrt_pos.mpr hx
  rw [div_eq_div_iff hx.ne' hp.ne',mul_right_comm,Real.mul_self_sqrt hx.le,mul_comm]
  rfl

def A (X : ℝ) : ℤ := ∑ n ∈ Icc 0 ⌊X⌋₊, v (n+2)

lemma adjust (X : ℝ) : |A X - ∑ n ∈ Icc 1 ⌊X⌋₊, v n| ≤ 2 := by
  have h : A X = (∑ n ∈ Icc 1 ⌊X⌋₊, v n) + v (⌊X⌋₊+1) + v (⌊X⌋₊+2) := by
    have hz : ∑ n ∈ range 2, v n = 0 := by simp [sum_range_succ,v_one,v_zero]
    have hu : (∑ n ∈ Icc 1 ⌊X⌋₊, v n) = ∑ n ∈ range (⌊X⌋₊+1), v n := by
      rw [Nat.range_succ_eq_Icc_zero, ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le _), v_zero, add_zero, initial]
    unfold A
    rw [hu,← Nat.range_succ_eq_Icc_zero, ← sum_range_succ, ← sum_range_succ,
      show ⌊X⌋₊ + 1 + 1 + 1 = 2 + (⌊X⌋₊ + 1) by omega, sum_range_add v 2, hz, zero_add]
    exact sum_congr rfl fun n _ => by rw [Nat.add_comm 2 n]
  rw [h]
  obtain ⟨_,_⟩ := v_bound (⌊X⌋₊+1)
  obtain ⟨_,_⟩ := v_bound (⌊X⌋₊+2)
  rw [abs_le]
  constructor <;> omega

def avg (X : ℝ) := (∑ n ∈ Icc 0 ⌊X⌋₊, b n) / X

theorem ordinary : Tendsto avg atTop (𝓝 (s^3)) := by
  have H := ST.transfer A (fun X => tripleSum X X) errorsAt 3 2 _ errors_small
    TripleDensity.ordinary (by
      intro X
      rw [abs_sub_comm]
      refine (abs_sub_le _ (∑ n ∈ Icc 1 ⌊X⌋₊, v n) _).trans (add_le_add ?_ ?_)
      · exact ST.tripleChange (x X) z (binary _) z_bin (by simp [x,z_zero]) _
      · rw [abs_sub_comm]; exact adjust X)
  refine H.congr fun X => ?_
  simp only [A, avg, Int.cast_sum, b]

def H (Y : ℝ) := ∑ n ∈ Icc 1 ⌊Y⌋₊, b n / (n:ℝ)
def kernel (t : ℝ) := (t^2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, b n

lemma kernel_int {Y X : ℝ} (hy : 0 < Y) :
    IntegrableOn kernel (Set.Ioc Y X) := by
  have h : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc Y X) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have hp := hy.trans_le ht.1
    exact (continuousAt_id.pow 2).inv₀ (by change t^2 ≠ 0; positivity) |>.continuousWithinAt
  exact (integrableOn_mul_sum_Icc b (m:=0) hy.le h).mono_set Set.Ioc_subset_Icc_self

theorem harmonic_diff {Y X : ℝ} (_hy : 0 < Y) (hyx : Y ≤ X) :
    H X - H Y = ∑ n ∈ Ioc ⌊Y⌋₊ ⌊X⌋₊, b n / (n:ℝ) := by
  unfold H
  rw [initial, initial, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx)]
  ring

theorem parts {Y X : ℝ} (hy : 0 < Y) (hyx : Y ≤ X) :
    H X - H Y = avg X - avg Y + ∫ t in Set.Ioc Y X, kernel t := by
  have hi : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc Y X) := by
    simp only [funext (fun x : ℝ => deriv_inv (x := x))]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have hp := hy.trans_le ht.1
    exact ((continuousAt_id.pow 2).inv₀ (by change t^2 ≠ 0; positivity)).neg.continuousWithinAt
  have h := sum_mul_eq_sub_sub_integral_mul b hy.le hyx (fun t ht =>
    (hasDerivAt_inv (hy.trans_le ht.1).ne').differentiableAt) hi
  rw [harmonic_diff hy hyx]
  simpa only [avg, kernel, div_eq_inv_mul, deriv_inv, neg_mul, integral_neg, sub_neg_eq_add] using h

/-- Control the mass throughout an arbitrary interval in the tail. -/
theorem estimate {Y X a ε : ℝ} (hy : 0 < Y) (hyx : Y ≤ X)
    (he : ∀ t : ℝ, Y ≤ t → |avg t-a| ≤ ε) :
    |H X - H Y - a * (log X - log Y)| ≤ ε * (2 + log X - log Y) := by
  have hb (t : ℝ) (ht : t ∈ Set.Ioc Y X) :
      (a-ε) * t⁻¹ ≤ kernel t ∧ kernel t ≤ (a+ε) * t⁻¹ := by
    have hp : 0 < t := hy.trans ht.1
    obtain ⟨hl,hu⟩ := abs_le.mp (he t ht.1.le)
    have h : kernel t = avg t * t⁻¹ := by
      unfold kernel avg
      rw [sq, mul_inv, div_eq_mul_inv]
      ring
    rw [h]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (by positivity),
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc Y X) :=
    (show ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc Y X) from
      continuousOn_id.inv₀ (fun _ ht => (hy.trans_le ht.1).ne')).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have hv : (∫ t in Set.Ioc Y X, t⁻¹) = log X - log Y := by
    rw [← intervalIntegral.integral_of_le hyx, integral_inv_of_pos hy (hy.trans_le hyx),
      log_div (hy.trans_le hyx).ne' hy.ne']
  have hlo := setIntegral_mono_on (hi.const_mul (a-ε)) (kernel_int hy)
    measurableSet_Ioc (fun t ht => (hb t ht).1)
  have hup := setIntegral_mono_on (kernel_int hy) (hi.const_mul (a+ε))
    measurableSet_Ioc (fun t ht => (hb t ht).2)
  rw [integral_const_mul,hv] at hlo hup
  rw [parts hy hyx,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he X hyx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he Y le_rfl)
  constructor <;> linarith

theorem logarithmic : Tendsto (fun X => H X / log X) atTop (𝓝 (s^3)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ordinary (ε/2) he)
  let Y := max L 1
  have hy : 1 ≤ Y := le_max_right _ _
  have hy' := zero_lt_one.trans_le hy
  have hu (t : ℝ) (ht : Y ≤ t) : |avg t - s^3| ≤ ε/2 := by
    simpa [Real.dist_eq] using (hL t ((le_max_left _ _).trans ht)).le
  let C := |H Y - s^3 * log Y| + ε
  have hsmall : Tendsto (fun X => C / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  filter_upwards [eventually_gt_atTop Y, hsmall.eventually (gt_mem_nhds he)] with X hx hc
  have hp := log_pos (hy.trans_lt hx)
  have h := estimate hy' hx.le hu
  have hbound : |H X - s^3 * log X| ≤ C + (ε/2) * log X := by
    rw [show H X - s^3 * log X =
      (H X - H Y - s^3 * (log X - log Y)) + (H Y - s^3 * log Y) by ring]
    refine (abs_add_le _ _).trans ?_
    unfold C
    nlinarith [log_nonneg hy]
  rw [Real.dist_eq, div_sub' hp.ne', mul_comm (log X) (s^3), abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact hbound.trans_lt (by linarith [(div_lt_iff₀ hp).mp hc])

end MovingRootsNumeric
end

open MovingRootsNumeric

theorem MovingRootsNumeric.from_logarithmic : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let b := fun n : ℕ =>
      if S (n : ℝ) n ∧ S ((n+1 : ℕ) : ℝ) (n+1) ∧
        S ((n+2 : ℕ) : ℝ) (n+2) then (1 : ℝ) else 0
    let L := fun X : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n / (n : ℝ)) / Real.log X
    let a := ((1 : ℝ) - Real.log 2)^3
    Filter.Tendsto L Filter.atTop (nhds a)) := by
  classical
  intro S g L a
  refine logarithmic.congr fun X => ?_
  unfold L H
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [b_eq n (Finset.mem_Icc.mp hn).1]
  rfl


/-
SPDX-License-Identifier: Apache-2.0
Use a rational enclosure of log 2 on both sides of the logarithmic limit.
-/

open Filter

theorem Conjectures.Erdos.SmoothTriplesPointwiseLogarithmicNumericEnclosure : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let b := fun n : ℕ =>
      if S (n : ℝ) n ∧ S ((n+1 : ℕ) : ℝ) (n+1) ∧
        S ((n+2 : ℕ) : ℝ) (n+2) then (1 : ℝ) else 0
    let L := fun X : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n / (n : ℝ)) / Real.log X
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      1/1000 - ε ≤ L X ∧ L X ≤ 3/50 + ε) := by
  classical
  intro S b L ε he
  have hl : (1/1000:ℝ) - ε < (1 - Real.log 2)^3 := by
    refine lt_of_lt_of_le (show (1/1000:ℝ) - ε < (3/10:ℝ)^3 by linarith) ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.log_two_lt_d9]) _
  have hu : (1 - Real.log 2)^3 < 3/50 + ε := by
    refine lt_of_le_of_lt (show (1 - Real.log 2)^3 ≤ (31/100:ℝ)^3 from ?_) (by linarith)
    exact pow_le_pow_left₀ (by linarith [Real.log_two_lt_d9])
      (by linarith [Real.log_two_gt_d9]) _
  have h : Tendsto L atTop (nhds ((1 - Real.log 2)^3)) :=
    MovingRootsNumeric.from_logarithmic
  filter_upwards [h.eventually (lt_mem_nhds hl),h.eventually (gt_mem_nhds hu)] with X h₁ h₂
  exact ⟨h₁.le,h₂.le⟩
