import Mathlib
import Conjectures.Goldbach.RoughAdaptiveSelbergDoubleRadiusDistribution
import Conjectures.Goldbach.RoughLcmOffDiagonalReflectedHitsAndCenters

noncomputable section
open Finset Filter RS
namespace ThreeCutoffs

def Variation (N : ℕ) (f : ℕ → ℂ) (a : ℝ) : Prop :=
  ∀ j ∈ Icc 1 N, ‖f j‖ + (∑ i ∈ Ico 1 N, ‖f (i+1) - f i‖) ≤ a

/-- Select one upper cutoff for a whole row, even when several summands share an index. -/
lemma select_prefix {ι : Type} {N : ℕ} (hN : 1 ≤ N) (s : Finset ι)
    (v : ι → ℕ) (hv : ∀ i ∈ s, v i ∈ Icc 1 N) (y : ι → ℂ)
    {f : ℕ → ℂ} (hf : Variation N f 1) :
    ∃ X ∈ Icc 1 N, ‖∑ i ∈ s, y i * f (v i)‖ ≤
      ‖∑ i ∈ s, if v i ≤ X then y i else 0‖ := by
  let S := fun k : ℕ => ∑ i ∈ s, if v i ≤ k then y i else 0
  have hn : N ∈ Icc 1 N := mem_Icc.mpr ⟨hN, le_rfl⟩
  obtain ⟨X, hX, hx⟩ := exists_max_image (Icc 1 N) (fun k => ‖S k‖) ⟨N, hn⟩
  refine ⟨X, hX, ?_⟩
  have eq : (∑ i ∈ s, y i * f (v i)) =
      S N * f N - ∑ k ∈ Ico 1 N, S k * (f (k+1) - f k) := by
    simp only [S, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := Ico 1 N), ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hv i hi)
    rw [ite_eq_left h2, ← sum_filter, Ico_filter_le, max_eq_right h1,
      ← mul_sum, sum_Ico_sub f h2]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖S X‖ * ‖f N‖ + ∑ k ∈ Ico 1 N, ‖S X‖ * ‖f (k+1) - f k‖ := by
      rw [norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right (hx N hn) (norm_nonneg _))
        ((norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx k (Ico_subset_Icc_self hk)) (norm_nonneg _)
    _ ≤ ‖S X‖ := by
      rw [← mul_sum, ← mul_add]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf N hn)

lemma three_prefixes {ι : Type} {N : ℕ} (hN : 1 ≤ N) (s : Finset ι)
    (d e q : ι → ℕ) (hd : ∀ i ∈ s, d i ∈ Icc 1 N)
    (he : ∀ i ∈ s, e i ∈ Icc 1 N) (hq : ∀ i ∈ s, q i ∈ Icc 1 N)
    (y : ι → ℂ) {A B C : ℕ → ℂ}
    (hA : Variation N A 1) (hB : Variation N B 1) (hC : Variation N C 1) :
    ∃ X Y P : ℕ, P ≤ N ∧
      ‖∑ i ∈ s, y i * A (d i) * B (e i) * C (q i)‖ ≤
      ‖∑ i ∈ s, if d i ≤ X ∧ e i ≤ Y ∧ q i ≤ P then y i else 0‖ := by
  obtain ⟨P, hp, hc⟩ := select_prefix hN s q hq (fun i => y i * A (d i) * B (e i)) hC
  obtain ⟨Y, _, hb⟩ := select_prefix hN s e he
    (fun i => if q i ≤ P then y i * A (d i) else 0) hB
  obtain ⟨X, _, ha⟩ := select_prefix hN s d hd
    (fun i => if e i ≤ Y ∧ q i ≤ P then y i else 0) hA
  simp only [ite_mul, zero_mul, ← ite_and] at ha hb
  exact ⟨X, Y, P, (mem_Icc.mp hp).2, hc.trans (hb.trans ha)⟩

def weighted (N r t u : ℕ) (f A B C : ℕ → ℂ) :=
  ∑ d ∈ D N r, ∑ e ∈ D N t,
    ((c N r d * c N t e : ℝ) : ℂ) * A d * B e * C (Nat.lcm d e) *
      RS.error N u (Nat.lcm d e) f

lemma mem_bounds {N R d : ℕ} (hd : d ∈ D N R) : 1 ≤ d ∧ d ≤ R :=
  mem_Icc.mp (mem_filter.mp hd).1

lemma rotate (a b c d e : ℂ) : a * b * c * d * e = a * e * b * c * d := by ring

set_option maxHeartbeats 800000 in
lemma row_cut {N r t : ℕ} (hn : 1 ≤ N) (hr : 1 ≤ r) (ht : 1 ≤ t) (hrt : r*t ≤ N)
    (u : ℕ) (f A B C : ℕ → ℂ)
    (hA : Variation N A 1) (hB : Variation N B 1) (hC : Variation N C 1) :
    ∃ X Y P : ℕ, P ≤ N ∧
      ‖weighted N r t u f A B C‖ ≤ ‖adaptive N r t X Y P u f‖ := by
  let s := D N r ×ˢ D N t
  have hd (i : ℕ × ℕ) (hi : i ∈ s) := mem_bounds (mem_product.mp hi).1
  have he (i : ℕ × ℕ) (hi : i ∈ s) := mem_bounds (mem_product.mp hi).2
  have hq (i : ℕ × ℕ) (hi : i ∈ s) : Nat.lcm i.1 i.2 ∈ Icc 1 N := by
    obtain ⟨ha, hb⟩ := hd i hi
    obtain ⟨hc, hh⟩ := he i hi
    exact mem_Icc.mpr ⟨Nat.lcm_pos ha hc,
      (Nat.lcm_le_mul ha hc).trans ((Nat.mul_le_mul hb hh).trans hrt)⟩
  obtain ⟨X, Y, P, hp, h⟩ := three_prefixes hn s Prod.fst Prod.snd
    (fun i => Nat.lcm i.1 i.2)
    (fun i hi => mem_Icc.mpr ⟨(hd i hi).1,
      (hd i hi).2.trans ((Nat.le_mul_of_pos_right _ ht).trans hrt)⟩)
    (fun i hi => mem_Icc.mpr ⟨(he i hi).1,
      (he i hi).2.trans ((Nat.le_mul_of_pos_left _ hr).trans hrt)⟩)
    hq (fun i => ((c N r i.1 * c N t i.2 : ℝ) : ℂ) * RS.error N u (Nat.lcm i.1 i.2) f)
    hA hB hC
  simp only [s, sum_product] at h
  refine ⟨X, Y, P, hp, le_trans (le_of_eq ?_) h⟩
  unfold weighted
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  exact rotate _ _ _ _ _

/- For a fixed extra index j, the largest active mass occurs at radius j.
   Summing these maxima costs only a logarithm of the normalizing sum. -/
lemma subset_D {N r R : ℕ} (h : r ≤ R) : D N r ⊆ D N R := by
  intro d hd
  obtain ⟨hi, hh⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Icc_subset_Icc_right h hi, hh⟩

lemma mass_nonneg {N R j : ℕ} (he : Even N) (hj : j ∈ D N R) :
    0 ≤ mix N j j := by
  have hz := ad_z_one he (mem_bounds hj).1
  exact div_nonneg (inv_pos.mpr (ad_psi_pos he hj)).le (zero_le_one.trans hz)

lemma mass_le {N r j : ℕ} (he : Even N) (hj : j ∈ D N r) :
    |mix N r j| ≤ mix N j j := by
  obtain ⟨h1, h2⟩ := mem_bounds hj
  have hz : Z N j ≤ Z N r := sum_le_sum_of_subset_of_nonneg (subset_D h2)
    fun _ hm _ => (inv_pos.mpr (ad_psi_pos he hm)).le
  have h0 := zero_lt_one.trans_le (ad_z_one he h1)
  have h := inv_pos.mpr (ad_psi_pos he hj)
  unfold mix
  rw [abs_of_pos (div_pos h (h0.trans_le hz))]
  exact div_le_div_of_nonneg_left h.le h0 hz

lemma sum_step (N r : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ D N (r+1), f j) = (∑ j ∈ D N r, f j) +
      if Squarefree (r+1) ∧ (r+1).Coprime N then f (r+1) else 0 := by
  unfold D
  rw [sum_filter, sum_filter, sum_Icc_succ_top (by omega)]

lemma mass_log {N r : ℕ} (he : Even N) (hr : 1 ≤ r) :
    (∑ j ∈ D N r, mix N j j) ≤ 1 + Real.log (Z N r) := by
  induction r, hr using Nat.le_induction with
  | base => simp [mix, Z, D, sum_filter, ψ]
  | succ r hr ih =>
    have h1 := zero_lt_one.trans_le (ad_z_one he hr)
    have h2 := zero_lt_one.trans_le (ad_z_one he (show 1 ≤ r+1 by omega))
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    have step : (∑ j ∈ D N (r+1), mix N j j) =
        (∑ j ∈ D N r, mix N j j) + (Z N (r+1) - Z N r) / Z N (r+1) := by
      rw [sum_step]
      congr 1
      have diff : Z N (r+1) - Z N r =
          if Squarefree (r+1) ∧ (r+1).Coprime N then (ψ (r+1))⁻¹ else 0 := by
        unfold Z
        rw [sum_step, add_sub_cancel_left]
      rw [diff]
      split <;> simp [mix]
    rw [step, sub_div, div_self h2.ne']
    linarith only [ih, hlog]

lemma mass_total {N : ℕ} (hn : 1 ≤ N) (he : Even N) (hl : 8 * J N ≤ L N) :
    (∑ j ∈ D N N, mix N j j) ≤ L N / 2 := by
  have hZ : Z N N ≤ L N ^ 4 :=
    (sum_le_sum fun _ hj => ad_mass he hj).trans (mix_major hn le_rfl)
  have h := Real.log_le_log (zero_lt_one.trans_le (ad_z_one he hn)) hZ
  rw [Real.log_pow] at h
  push_cast at h
  refine (mass_log he hn).trans ?_
  unfold J at hl
  linarith only [h, hl]

def width (N : ℕ) : ℝ := Real.exp (L N ^ (1/2 : ℝ))

lemma width_one (N : ℕ) : 1 ≤ width N :=
  Real.one_le_exp_iff.mpr (Real.rpow_nonneg (L_pos N).le _)

lemma scales {N : ℕ} (hn : 1 ≤ N) (hl : 100 ≤ L N)
    (hg : 4000000 * J N ^ 3 ≤ L N ^ (1/2 : ℝ)) :
    8 * J N ≤ L N ∧ Real.exp (100 * J N ^ 2 / K N) ≤ width N ∧
      width N ^ 8 ≤ (N : ℝ) := by
  have hj := j_one N
  have h2 : J N ^ 2 ≤ J N ^ 3 := pow_le_pow_right₀ hj (by decide)
  have h3 : J N ≤ J N ^ 3 := le_self_pow₀ hj (by decide)
  have hs : L N ^ (1/2 : ℝ) ≤ L N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (L_one N) (by norm_num : (1/2:ℝ) ≤ 1)
  refine ⟨by linarith only [hj, h3, hg, hs], Real.exp_le_exp.mpr ?_, ?_⟩
  · exact (div_le_self (by positivity) (k_one N)).trans
      (by linarith only [hg, h2, sq_nonneg (J N)])
  · have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hn)
    have ht : 8 * Real.sqrt (L N) ≤ L N - 1 := by
      nlinarith only [hl, Real.sq_sqrt (L_pos N).le, sq_nonneg (Real.sqrt (L N) - 5)]
    unfold width
    rw [← Real.sqrt_eq_rpow, ← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans (Real.exp_log hp).le
    push_cast
    unfold L at *
    linarith only [ht]

lemma radius {N R : ℕ} (hp : R^4 ≤ N^3) (hw : width N ^ 8 ≤ (N : ℝ)) :
    (R : ℝ) * width N ≤ N ∧ (R : ℝ) * width N * width N ≤ N := by
  have hz := width_one N
  have hw0 := zero_lt_one.trans_le hz
  have hr : (R : ℝ)^4 ≤ (N:ℝ)^3 := by exact_mod_cast hp
  have hb : (R : ℝ) * width N * width N ≤ N := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_assoc, ← sq, mul_pow, ← pow_mul, pow_succ (N : ℝ) 3]
    exact mul_le_mul hr hw (by positivity) (by positivity)
  exact ⟨(le_mul_of_one_le_right (by positivity) hz).trans hb, hb⟩

lemma high_off {N R d e : ℕ} (hd : d ≤ R)
    (hq : ¬ Nat.lcm d e ≤ ⌊(R : ℝ) * width N⌋₊) :
    width N < ((max (d / d.gcd e) (e / d.gcd e) : ℕ) : ℝ) := by
  by_contra! h
  apply hq
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hh : ((e / d.gcd e : ℕ) : ℝ) ≤ width N :=
    (Nat.cast_le.mpr (le_max_right _ _)).trans h
  exact mul_le_mul (Nat.cast_le.mpr hd) hh (by positivity) (by positivity)

/-- The multiple index stays fixed across rows. Only this upper endpoint varies. -/
def arm (r X j : ℕ) := min X (r / j)

lemma arm_le (r X j : ℕ) : arm r X j ≤ r :=
  (min_le_right _ _).trans (Nat.div_le_self _ _)

lemma arm_sum {j : ℕ} (hj : 1 ≤ j) (N r X : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ D (N*j) (arm r X j), f d) =
      ∑ d ∈ D N r, if (j*d ≤ r ∧ j.Coprime d) ∧ d ≤ X then f d else 0 := by
  rw [OffAxis.extend_D, ← sum_filter, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  have h : j*d ≤ r → d ≤ r := (Nat.le_mul_of_pos_left d hj).trans
  simp only [arm, D, mem_filter, mem_Icc, le_min_iff, Nat.le_div_iff_mul_le hj, mul_comm d j]
  tauto

def off (N j k x y p u : ℕ) (f : ℕ → ℂ) : ℂ :=
  OffAxis.total N j k x y p (width N) (fun _ => 1) (fun q => RS.error N u q f)

lemma off_expand {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (N r t X Y P u : ℕ) (f : ℕ → ℂ) :
    off N j k (arm r X j) (arm t Y k) P u f =
    ∑ d ∈ D N r, ∑ e ∈ D N t,
      if (j*d ≤ r ∧ j.Coprime d) ∧ (k*e ≤ t ∧ k.Coprime e) ∧
          d ≤ X ∧ e ≤ Y ∧ Nat.lcm d e ≤ P ∧
          width N < ((max (d / d.gcd e) (e / d.gcd e) : ℕ) : ℝ) then
        ((slope d * slope e : ℝ) : ℂ) * RS.error N u (Nat.lcm d e) f else 0 := by
  unfold off OffAxis.total
  rw [arm_sum hj]
  simp_rw [arm_sum hk]
  simp only [ite_sum_zero, one_mul, ← ite_and, and_assoc, and_left_comm, and_comm]

def tailRow (N r t X Y P Q u j k : ℕ) (f : ℕ → ℂ) : ℂ :=
  off N j k (arm r X j) (arm t Y k) P u f -
  off N j k (arm r X j) (arm t Y k) (min P Q) u f

set_option maxHeartbeats 1000000 in
lemma split_row {N r R : ℕ} (hr : r ≤ R) (t X Y P u : ℕ) (f : ℕ → ℂ) :
    let Q := ⌊(R : ℝ) * width N⌋₊
    adaptive N r t X Y P u f - adaptive N r t X Y (min P Q) u f =
    ∑ j ∈ D N r, ∑ k ∈ D N t,
      ((mix N r j * mix N t k : ℝ) : ℂ) * tailRow N r t X Y P Q u j k f := by
  intro Q
  rw [adaptive_mix (le_refl r) (le_refl t), adaptive_mix (le_refl r) (le_refl t),
    ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sub, tailRow, off_expand (mem_bounds hj).1 (mem_bounds hk).1,
    off_expand (mem_bounds hj).1 (mem_bounds hk).1]
  apply congrArg (fun z : ℂ => ((mix N r j * mix N t k : ℝ) : ℂ) * z)
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e _ => ?_
  simp only [← and_assoc]
  by_cases hq : Nat.lcm d e ≤ Q
  · simp only [le_min_iff, hq, and_true, sub_self]
  · have h := high_off ((mem_bounds hd).2.trans hr) hq
    simp only [h, and_true]

lemma off_sub (N j k x y p u : ℕ) (f : ℕ → ℂ) :
    off N j k x y p u f =
      OffAxis.total N j k x y p (width N) (fun _ => 1) (OffAxis.Hit N u f) -
      OffAxis.total N j k x y p (width N) (fun _ => 1) (OffAxis.Cn N u f id) := by
  unfold off OffAxis.total
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  split
  · exact mul_sub _ _ _
  · exact (sub_zero _).symm

def OffBound (N : ℕ) : Prop :=
  ∀ j k U : ℕ, j ∈ Icc 1 N → k ∈ Icc 1 N → 1 ≤ U →
    (U : ℝ) * L N ^ 270 ≤ Real.sqrt N →
  ∀ (X Y P : ℕ → ℕ) (F : ℕ → ℕ → ℂ),
    (∀ u ∈ Icc 1 U, (X u : ℝ) * width N ≤ N ∧
      (Y u : ℝ) * width N ≤ N ∧ P u ≤ N) →
    (∀ u ∈ Icc 1 U, Variation N (F u) (τ u ^ 2)) →
    (∑ u ∈ Icc 1 U, ‖off N j k (X u) (Y u) (P u) u (F u)‖) ≤ (N : ℝ) / L N ^ 42

set_option maxHeartbeats 1000000 in
lemma off_input : ∀ᶠ N : ℕ in atTop, 2 ≤ N → Even N → OffBound N := by
  obtain ⟨N₀, h₀⟩ :=
    Conjectures.Goldbach.RoughLcmOffDiagonalReflectedHitsAndCenters (1/2)
      (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro hN he j k U hj hk hu hU X Y P F hcut hf
  have hh := h₀ N hn hN he j k U hj hk hu hU X Y P (fun _ => 1) F (fun _ n => n)
    hcut (fun _ _ => by simp) hf (fun _ _ _ hn => Ico_subset_Icc_self hn)
  refine le_trans ?_ hh
  refine sum_le_sum fun u _ => ?_
  rw [off_sub]
  exact norm_sub_le _ _

lemma lift_mix {N r t : ℕ} (he : Even N) (hr : r ≤ N) (ht : t ≤ N)
    (g : ℕ → ℕ → ℂ) :
    ‖∑ j ∈ D N r, ∑ k ∈ D N t, ((mix N r j * mix N t k : ℝ) : ℂ) * g j k‖ ≤
      ∑ j ∈ D N N, ∑ k ∈ D N N, mix N j j * mix N k k * ‖g j k‖ := by
  have nn (j k : ℕ) (hj : j ∈ D N N) (hk : k ∈ D N N) :
      0 ≤ mix N j j * mix N k k * ‖g j k‖ :=
    mul_nonneg (mul_nonneg (mass_nonneg he hj) (mass_nonneg he hk)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_D hr) (fun j hj _ =>
      sum_nonneg fun k hk => nn j k hj hk)))
  refine sum_le_sum fun j hj => (norm_sum_le _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_D ht)
      (fun k hk _ => nn j k (subset_D hr hj) hk)))
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mass_le he hj) (mass_le he hk) (abs_nonneg _) (mass_nonneg he hj))
    (norm_nonneg _)

lemma cost {N : ℕ} :
    L N / 2 * (L N / 2) * ((N : ℝ) / L N ^ 42 + N / L N ^ 42) ≤ N / L N ^ 40 := by
  have hl := L_pos N
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    show 42 = 40 + 2 by decide, pow_add]
  nlinarith only [show 0 ≤ (N : ℝ) * L N ^ 40 * L N ^ 2 by positivity]

lemma collect {N U : ℕ} (hn : 1 ≤ N) (he : Even N) (hl : 8 * J N ≤ L N)
    (g : ℕ → ℕ → ℕ → ℂ)
    (hg : ∀ j ∈ D N N, ∀ k ∈ D N N,
      (∑ u ∈ Icc 1 U, ‖g u j k‖) ≤ (N : ℝ) / L N ^ 42 + N / L N ^ 42) :
    (∑ u ∈ Icc 1 U, ∑ j ∈ D N N, ∑ k ∈ D N N,
      mix N j j * mix N k k * ‖g u j k‖) ≤ (N : ℝ) / L N ^ 40 := by
  let B := (N : ℝ) / L N ^ 42 + N / L N ^ 42
  have hh := mass_total hn he hl
  have hp := L_pos N
  have hb : 0 ≤ B := by unfold B; positivity
  have hm : 0 ≤ ∑ j ∈ D N N, mix N j j := sum_nonneg fun j hj => mass_nonneg he hj
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ D N N, ∑ k ∈ D N N, mix N j j * mix N k k * B := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg j hj k hk)
        (mul_nonneg (mass_nonneg he hj) (mass_nonneg he hk))
    _ = (∑ j ∈ D N N, mix N j j) * (∑ k ∈ D N N, mix N k k) * B := by
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    _ ≤ L N / 2 * (L N / 2) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul hh hh hm (by positivity)) hb
    _ ≤ _ := cost

lemma fixed_indices {N R T U : ℕ} (hoff : OffBound N) (hu : 1 ≤ U)
    (hU : (U : ℝ) * L N ^ 270 ≤ Real.sqrt N)
    (hr : (R : ℝ) * width N ≤ N) (ht : (T : ℝ) * width N ≤ N)
    (r t X Y P : ℕ → ℕ) (Q : ℕ) (F : ℕ → ℕ → ℂ)
    (hc : ∀ u ∈ Icc 1 U, r u ≤ R ∧ t u ≤ T ∧ P u ≤ N)
    (hf : ∀ u ∈ Icc 1 U, Variation N (F u) (τ u ^ 2))
    (j : ℕ) (hj : j ∈ D N N) (k : ℕ) (hk : k ∈ D N N) :
    (∑ u ∈ Icc 1 U, ‖tailRow N (r u) (t u) (X u) (Y u) (P u) Q u j k (F u)‖) ≤
      (N : ℝ) / L N ^ 42 + N / L N ^ 42 := by
  have h (p : ℕ → ℕ) (hp : ∀ u ∈ Icc 1 U, p u ≤ N) :
      (∑ u ∈ Icc 1 U, ‖off N j k (arm (r u) (X u) j) (arm (t u) (Y u) k)
        (p u) u (F u)‖) ≤ (N : ℝ) / L N ^ 42 := by
    refine hoff j k U (mem_filter.mp hj).1 (mem_filter.mp hk).1 hu hU
      (fun u => arm (r u) (X u) j) (fun u => arm (t u) (Y u) k) p F ?_ hf
    intro u hmem
    obtain ⟨ha, hb, _⟩ := hc u hmem
    have hz := zero_le_one.trans (width_one N)
    exact ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((arm_le _ _ _).trans ha)) hz).trans hr,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((arm_le _ _ _).trans hb)) hz).trans ht,
      hp u hmem⟩
  have hp (u : ℕ) (hmem : u ∈ Icc 1 U) := (hc u hmem).2.2
  refine le_trans ?_ (add_le_add (h P hp)
    (h (fun u => min (P u) Q) (fun u hmem => (min_le_left _ _).trans (hp u hmem))))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

lemma high_sum {N R T U : ℕ} (hn : 1 ≤ N) (he : Even N) (hl : 8 * J N ≤ L N)
    (hoff : OffBound N) (hu : 1 ≤ U) (hU : (U : ℝ) * L N ^ 270 ≤ Real.sqrt N)
    (hR : R ≤ N) (hT : T ≤ N) (hr : (R : ℝ) * width N ≤ N) (ht : (T : ℝ) * width N ≤ N)
    (r t X Y P : ℕ → ℕ) (F : ℕ → ℕ → ℂ)
    (hc : ∀ u ∈ Icc 1 U, r u ≤ R ∧ t u ≤ T ∧ P u ≤ N)
    (hf : ∀ u ∈ Icc 1 U, Variation N (F u) (τ u ^ 2)) :
    let Q := ⌊(R : ℝ) * width N⌋₊
    (∑ u ∈ Icc 1 U, ‖adaptive N (r u) (t u) (X u) (Y u) (P u) u (F u) -
      adaptive N (r u) (t u) (X u) (Y u) (min (P u) Q) u (F u)‖) ≤
        (N : ℝ) / L N ^ 40 := by
  intro Q
  let g := fun u j k => tailRow N (r u) (t u) (X u) (Y u) (P u) Q u j k (F u)
  refine le_trans ?_ (collect hn he hl g (fixed_indices hoff hu hU hr ht r t X Y P Q F hc hf))
  refine sum_le_sum fun u hmem => ?_
  obtain ⟨ha, hb, _⟩ := hc u hmem
  rw [split_row ha]
  exact lift_mix he (ha.trans hR) (hb.trans hT) (g u)

def LowBound (N : ℕ) : Prop :=
  ∀ R T U : ℕ, 1 ≤ R → 1 ≤ T → R*T ≤ N → 1 ≤ U →
    (U : ℝ) * L N ^ 270 ≤ Real.sqrt N →
  ∀ (r t X Y P : ℕ → ℕ) (F : ℕ → ℕ → ℂ),
    (∀ u ∈ Icc 1 U, r u ∈ Icc 1 R ∧ t u ∈ Icc 1 T ∧
      (P u : ℝ) * Real.exp (100 * J N ^ 2 / K N) ≤ N) →
    (∀ u ∈ Icc 1 U, Variation N (F u) (τ u ^ 2)) →
    (∑ u ∈ Icc 1 U, ‖adaptive N (r u) (t u) (X u) (Y u) (P u) u (F u)‖) ≤
      (N : ℝ) / L N ^ 40

lemma low_input : ∀ᶠ N : ℕ in atTop, 2 ≤ N → Even N → LowBound N := by
  obtain ⟨N₀, h₀⟩ := Conjectures.Goldbach.RoughAdaptiveSelbergDoubleRadiusDistribution
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro hN he R T U hR hT hRT hu hU r t X Y P F hcut hf
  refine h₀ N hn hN he R T U hR hT hRT hu hU r t X Y P F ?_ hf
  intro u h
  obtain ⟨hr, ht, hp⟩ := hcut u h
  exact ⟨hr, ht, Or.inr hp⟩

lemma combine {a b : ℂ} : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have h := norm_add_le (a - b) b
  rwa [sub_add_cancel, add_comm] at h

set_option maxHeartbeats 1200000 in
lemma main :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
    ∀ R T U : ℕ, 1 ≤ R → 1 ≤ T → R*T ≤ N → R^4 ≤ N^3 → T^4 ≤ N^3 →
      1 ≤ U → (U : ℝ) * L N ^ 270 ≤ Real.sqrt N →
    ∀ (r t : ℕ → ℕ) (F A B C : ℕ → ℕ → ℂ),
      (∀ u ∈ Icc 1 U, r u ∈ Icc 1 R ∧ t u ∈ Icc 1 T ∧
        Variation N (F u) (τ u ^ 2) ∧ Variation N (A u) 1 ∧
        Variation N (B u) 1 ∧ Variation N (C u) 1) →
    (∑ u ∈ Icc 1 U, ‖weighted N (r u) (t u) u (F u) (A u) (B u) (C u)‖) ≤
      2 * (N : ℝ) / L N ^ 40 := by
  apply eventually_atTop.mp
  filter_upwards [low_input, off_input, OffAxis.L_top.eventually (eventually_ge_atTop 100),
    OffAxis.growth (by norm_num : (0:ℝ) < 1/2)] with N lo hi hL hg
  intro hN he R T U hR hT hRT hpR hpT hu hU r t F A B C h
  have hn : 1 ≤ N := by omega
  obtain ⟨hl, hsmall, hw⟩ := scales hn hL hg
  obtain ⟨hr, hrr⟩ := radius hpR hw
  have ht := (radius hpT hw).1
  have hRN := (Nat.le_mul_of_pos_right R hT).trans hRT
  have hTN := (Nat.le_mul_of_pos_left T hR).trans hRT
  have hf (u : ℕ) (hm : u ∈ Icc 1 U) := (h u hm).2.2.1
  have select (u : ℕ) (hm : u ∈ Icc 1 U) :
      ∃ X Y P : ℕ, P ≤ N ∧
        ‖weighted N (r u) (t u) u (F u) (A u) (B u) (C u)‖ ≤
          ‖adaptive N (r u) (t u) X Y P u (F u)‖ := by
    obtain ⟨ha, hb, _, hA, hB, hC⟩ := h u hm
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp ha
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp hb
    exact row_cut hn hr1 ht1 ((Nat.mul_le_mul hr2 ht2).trans hRT) u _ _ _ _ hA hB hC
  choose! X Y P hP hsel using select
  let Q := ⌊(R : ℝ) * width N⌋₊
  have hc (u : ℕ) (hm : u ∈ Icc 1 U) : r u ≤ R ∧ t u ≤ T ∧ P u ≤ N :=
    ⟨(mem_Icc.mp (h u hm).1).2, (mem_Icc.mp (h u hm).2.1).2, hP u hm⟩
  have high := high_sum hn he hl (hi hN he) hu hU hRN hTN hr ht r t X Y P F hc hf
  have low : (∑ u ∈ Icc 1 U,
      ‖adaptive N (r u) (t u) (X u) (Y u) (min (P u) Q) u (F u)‖) ≤
      (N : ℝ) / L N ^ 40 := by
    refine lo hN he R T U hR hT hRT hu hU r t X Y (fun u => min (P u) Q) F ?_ hf
    intro u hm
    refine ⟨(h u hm).1, (h u hm).2.1, ?_⟩
    have hz := zero_lt_one.trans_le (width_one N)
    have hq : ((min (P u) Q : ℕ) : ℝ) ≤ (R : ℝ) * width N :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    exact (mul_le_mul hq hsmall (Real.exp_pos _).le (by positivity)).trans hrr
  rw [two_mul, add_div]
  refine le_trans ?_ (add_le_add low high)
  rw [← sum_add_distrib]
  exact sum_le_sum fun u hm => (hsel u hm).trans combine

end ThreeCutoffs
end

theorem Conjectures.Goldbach.RoughSelbergRowsWithThreeVariableCutoffs : (by
  classical
  exact
    let D := fun N R : ℕ => (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
    let Z := fun N R : ℕ => ∑ k ∈ D N R, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let τ := fun u : ℕ => (u.divisors.card : ℝ)
    let V := fun (N : ℕ) (f : ℕ → ℂ) (a : ℝ) =>
      ∀ j ∈ Finset.Icc 1 N, ‖f j‖ + (∑ i ∈ Finset.Ico 1 N, ‖f (i+1) - f i‖) ≤ a
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
    let L := 1 + Real.log N
    ∀ R T U : ℕ, 1 ≤ R → 1 ≤ T → R*T ≤ N → R^4 ≤ N^3 → T^4 ≤ N^3 →
      1 ≤ U → (U : ℝ) * L^270 ≤ Real.sqrt N →
    ∀ (r t : ℕ → ℕ) (F A B C : ℕ → ℕ → ℂ),
      (∀ u ∈ Finset.Icc 1 U, r u ∈ Finset.Icc 1 R ∧ t u ∈ Finset.Icc 1 T ∧
        V N (F u) (τ u ^ 2) ∧ V N (A u) 1 ∧ V N (B u) 1 ∧ V N (C u) 1) →
    let E := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0) -
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ n.Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun u : ℕ =>
      ∑ d ∈ D N (r u), ∑ e ∈ D N (t u),
        ((c N (r u) d * c N (t u) e : ℝ) : ℂ) * A u d * B u e *
          C u (Nat.lcm d e) * E u (Nat.lcm d e)
    (∑ u ∈ Finset.Icc 1 U, ‖S u‖) ≤ 2 * (N : ℝ)/L^40) := by
  exact ThreeCutoffs.main
