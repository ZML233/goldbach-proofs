import Mathlib
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer

/-
SPDX-License-Identifier: Apache-2.0
The one-site estimate through site_limit is adapted from
Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.
Only its elementary and prime number theorem arguments are needed.
The comparison below uses the registered change-of-threshold estimates.
-/
open Real Filter Finset MeasureTheory Topology
noncomputable section

namespace TripleDensity

def primes (X : ℝ) := (Ioc ⌊√X⌋₊ ⌊X⌋₊).filter Nat.Prime

def count (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

lemma count_sum (t : ℝ) :
    (∑ p ∈ Icc 0 ⌊t⌋₊, if p.Prime then (1 : ℝ) else 0) = count t := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, count,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  simp [Nat.range_succ_eq_Icc_zero]

lemma pnt : Tendsto (fun t => count t * log t / t) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_ne_zero (by linarith) (log_pos ht).ne')] at h
  exact h.congr fun t => by simp [count, div_div_eq_mul_div]

lemma count_small : Tendsto (fun t => count t / t) atTop (𝓝 0) := by
  refine (pnt.div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have := log_pos ht
  have : 0 < t := by linarith
  field_simp

def weight (t : ℝ) := t⁻¹ / log t

lemma weight_int {X : ℝ} (hx : 1 < X) :
    IntegrableOn weight (Set.Icc (√X) X) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have hl : 1 < t := lt_of_lt_of_le (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
  have ht' : t ≠ 0 := by linarith
  exact ((continuousAt_id.inv₀ ht').div (Real.continuousAt_log ht') (log_pos hl).ne').continuousWithinAt

lemma sqrt_le {X : ℝ} (hx : 1 < X) : √X ≤ X :=
  (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)

lemma weight_eval {X : ℝ} (hx : 1 < X) :
    (∫ t in Set.Ioc (√X) X, weight t) = log 2 := by
  rw [← intervalIntegral.integral_of_le (sqrt_le hx)]
  have hd : ∀ t ∈ Set.uIcc (√X) X, HasDerivAt (fun t => log (log t)) (weight t) t := by
    rw [Set.uIcc_of_le (sqrt_le hx)]
    intro t ht
    have hl : 1 < t := lt_of_lt_of_le (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
    exact (Real.hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos hl).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (sqrt_le hx)).mpr (weight_int hx))]
  rw [log_sqrt (by linarith), log_div (log_pos hx).ne' (by norm_num)]
  ring

def density (t : ℝ) := (t ^ 2)⁻¹ * count t

lemma inv_int {X : ℝ} (hx : 1 < X) : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc (√X) X) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith : 0 < X)) ht.1
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 h.ne')).continuousWithinAt

lemma density_int {X : ℝ} (hx : 1 < X) : IntegrableOn density (Set.Ioc (√X) X) := by
  have h := integrableOn_mul_sum_Icc (m := 0) (fun p => if p.Prime then (1 : ℝ) else 0)
    (Real.sqrt_nonneg X) (inv_int hx)
  simp only [count_sum] at h
  exact h.mono_set Set.Ioc_subset_Icc_self

lemma density_limit : Tendsto (fun X => ∫ t in Set.Ioc (√X) X, density t) atTop (𝓝 (log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : 0 < log 2 := log_pos (by norm_num)
  let δ := ε / (2 * log 2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp pnt δ hd)
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop A),
    eventually_gt_atTop (1 : ℝ)] with X ha hx
  have H : ∀ t ∈ Set.Ioc (√X) X,
      (1 - δ) * weight t ≤ density t ∧ density t ≤ (1 + δ) * weight t := by
    intro t ht
    have h := hA t (ha.trans ht.1.le)
    rw [Real.dist_eq, abs_lt] at h
    have hl' : 1 < t := lt_trans (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
    have ht' : 0 < t := by linarith
    have hw : 0 ≤ weight t := div_nonneg (by positivity) (log_pos hl').le
    rw [show density t = count t * log t / t * weight t by
      have := log_pos hl'
      unfold density weight
      field_simp]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hw, mul_le_mul_of_nonneg_right (by linarith) hw⟩
  have hw := (weight_int hx).mono_set Set.Ioc_subset_Icc_self
  have lo := setIntegral_mono_on (hw.const_mul (1 - δ)) (density_int hx) measurableSet_Ioc
    (fun t ht => (H t ht).1)
  have hi := setIntegral_mono_on (density_int hx) (hw.const_mul (1 + δ)) measurableSet_Ioc
    (fun t ht => (H t ht).2)
  rw [integral_const_mul, weight_eval hx] at lo hi
  have he : δ * log 2 = ε / 2 := by unfold δ; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma reciprocal : Tendsto (fun X => ∑ p ∈ primes X, (p : ℝ)⁻¹) atTop (𝓝 (log 2)) := by
  have h := (count_small.sub (count_small.comp tendsto_sqrt_atTop)).add density_limit
  rw [sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hd : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc (√X) X) := by
    simp only [funext (fun x : ℝ => deriv_inv (x := x))]
    exact (inv_int hx).neg
  have hAb := sum_mul_eq_sub_sub_integral_mul (fun p => if p.Prime then (1 : ℝ) else 0)
    (Real.sqrt_nonneg X) (sqrt_le hx) (fun t ht =>
      (hasDerivAt_inv (lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith : 0 < X)) ht.1).ne').differentiableAt) hd
  simp only [count_sum] at hAb
  simp only [deriv_inv, neg_mul, integral_neg, sub_neg_eq_add, mul_ite,
    mul_one, mul_zero, ← sum_filter] at hAb
  simp only [Function.comp_apply, primes, hAb, div_eq_inv_mul, density]

lemma progression {X : ℝ} (hx : 0 ≤ X) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    |(#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ a [MOD d]} : ℝ) - X / d| ≤ 2 := by
  let N := ⌊X⌋₊
  let F := {n ∈ Icc 1 N | n ≡ a [MOD d]}
  have h₁ : #F ≤ N / d + 1 := by
    rw [← card_range (N / d + 1)]
    apply card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn'))
    · intro m hm n hn h
      have hm' : m % d = a % d := (mem_filter.mp hm).2
      have hn' : n % d = a % d := (mem_filter.mp hn).2
      change m / d = n / d at h
      exact (Nat.mod_add_div m d).symm.trans
        (by rw [hm', ← hn', h, Nat.mod_add_div])
  have h₂ : N / d - 1 ≤ #F := by
    rw [← Nat.card_Ico 1 (N / d)]
    apply card_le_card_of_injOn (fun k => a % d + d * k)
    · intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
      have h := (Nat.le_div_iff_mul_le hd).mp (show k + 1 ≤ N / d from hk₂)
      rw [mul_comm, Nat.mul_add, Nat.mul_one] at h
      have := Nat.mod_lt a hd
      have hpos := Nat.mul_pos hd hk₁
      change a % d + d * k ∈ F
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]⟩
    · intro j _ k _ h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have h₃ : (N / d : ℕ) ≤ #F + 1 := by omega
  have h₄ : ((N / d : ℕ) : ℝ) ≤ X / d := by
    rw [le_div_iff₀ (by positivity)]
    exact (show ((N / d : ℕ) : ℝ) * d ≤ (N : ℝ) by exact_mod_cast Nat.div_mul_le_self N d).trans (Nat.floor_le hx)
  have h₅ : X / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast Nat.lt_mul_div_succ N hd)
  change |(#F : ℝ) - X / d| ≤ 2
  have h₆ : (#F : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast h₁
  have h₇ : ((N / d : ℕ) : ℝ) ≤ (#F : ℝ) + 1 := by exact_mod_cast h₃
  rw [abs_le]
  constructor <;> linarith

def multiples (X : ℝ) (r p : ℕ) : ℝ :=
  #{n ∈ Icc 1 ⌊X⌋₊ | n % 12 = r ∧ p ∣ n}

lemma multiples_error {X : ℝ} (hx : 144 ≤ X) {r : ℕ} (hr : r < 12)
    {p : ℕ} (hp : p ∈ primes X) :
    |multiples X r p - X / 12 * (p : ℝ)⁻¹| ≤ 2 := by
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  have hlarge : 12 < p := by
    have h := (Nat.floor_lt (Real.sqrt_nonneg X)).mp (mem_Ioc.mp hp₁).1
    have h' : 12 ≤ √X := Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by linarith)
    exact_mod_cast h'.trans_lt h
  have hc : Nat.Coprime 12 p := (hp₂.coprime_iff_not_dvd.mpr
    (fun h => hlarge.not_ge (Nat.le_of_dvd (by norm_num) h))).symm
  obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder hc r 0
  have he : ∀ n : ℕ, (n % 12 = r ∧ p ∣ n) ↔ n ≡ a [MOD 12 * p] := by
    intro n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, ← Nat.modEq_zero_iff_dvd]
    unfold Nat.ModEq at *
    rw [ha, ha', Nat.mod_eq_of_lt hr]
  unfold multiples
  simp_rw [he]
  rw [← div_eq_mul_inv, div_div]
  have h := progression (by linarith : 0 ≤ X) (Nat.mul_pos (by decide : 0 < 12) hp₂.pos) a
  push_cast at h
  exact h


open scoped Classical

def smooth (X : ℝ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X

def x (X : ℝ) (n : ℕ) : ℤ := if 0 < n ∧ smooth X n then 1 else 0

def s : ℝ := 1 - log 2

def mask (r n : ℕ) : ℝ := if n % 12 = r then 1 else 0

lemma x_binary (X : ℝ) (n : ℕ) : (x X n : ℝ) = 0 ∨ (x X n : ℝ) = 1 := by
  unfold x
  split <;> simp

lemma large_prime {X : ℝ} (hx : 0 ≤ X) {p : ℕ} (hp : p ∈ primes X) :
    X < (p : ℝ)^2 := by
  exact (Real.sqrt_lt hx (by positivity)).mp
    ((Nat.floor_lt (Real.sqrt_nonneg X)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1)

lemma unique_large {X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊)
    {p q : ℕ} (hp : p ∈ primes X) (hq : q ∈ primes X) (hdp : p ∣ n) (hdq : q ∣ n) : p = q := by
  by_contra h
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h
  have hm := Nat.le_of_dvd (mem_Icc.mp hn).1 (hc.mul_dvd_of_dvd_of_dvd hdp hdq)
  have hh := (Nat.le_floor_iff hx).mp (hm.trans (mem_Icc.mp hn).2)
  push_cast at hh
  rcases le_total (p : ℝ) (q : ℝ) with hl | hl
  · nlinarith [large_prime hx hp, Nat.cast_nonneg (α := ℝ) p]
  · nlinarith [large_prime hx hq, Nat.cast_nonneg (α := ℝ) q]

lemma expand {X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊) :
    (x X n : ℝ) = 1 - ∑ p ∈ primes X, if p ∣ n then (1 : ℝ) else 0 := by
  have hn' : 0 < n := (mem_Icc.mp hn).1
  by_cases hs : smooth X n
  · have hz : ∀ p ∈ primes X, (if p ∣ n then (1 : ℝ) else 0) = 0 := by
      intro p hp
      apply ite_eq_right
      intro hd
      have := hs p (mem_filter.mp hp).2 hd
      push_cast at this
      exact (large_prime hx hp).not_ge this
    rw [sum_eq_zero hz]
    simp [x, hs, hn']
  · have hns := hs
    unfold smooth at hns
    push Not at hns
    obtain ⟨p, hp, hdp, hlarge⟩ := hns
    push_cast at hlarge
    have hp' : p ∈ primes X := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.sqrt_nonneg X)).mpr ((Real.sqrt_lt hx (by positivity)).mpr hlarge),
       (Nat.le_of_dvd hn' hdp).trans (mem_Icc.mp hn).2⟩, hp⟩
    rw [sum_eq_single_of_mem p hp']
    · simp [x, hs, hdp]
    · intro q hq hne
      exact ite_eq_right (fun hd => hne (unique_large hx hn hq hp' hd hdp))

def site (r : ℕ) (X : ℝ) := (∑ n ∈ Icc 1 ⌊X⌋₊, mask r n * (x X n : ℝ)) / X

lemma site_formula {X : ℝ} (hx : 0 ≤ X) {r : ℕ} (hr : r < 12) :
    site r X = ((#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ r [MOD 12]} : ℝ) -
      ∑ p ∈ primes X, multiples X r p) / X := by
  unfold site
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 ⌊X⌋₊, ((if n ≡ r [MOD 12] then (1:ℝ) else 0) -
        ∑ p ∈ primes X, if n % 12 = r ∧ p ∣ n then (1:ℝ) else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [expand hx hn, mul_sub, mul_one, mul_sum]
      by_cases h : n % 12 = r <;> simp [mask, Nat.ModEq, Nat.mod_eq_of_lt hr, h]
    _ = _ := by
      rw [sum_sub_distrib, sum_comm (s := Icc 1 ⌊X⌋₊) (t := primes X)]
      simp [multiples]

lemma primes_card_le (X : ℝ) : (#(primes X) : ℝ) ≤ count X := by
  unfold count
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩


lemma transfer {f g b : ℝ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ X in atTop, |f X - g X| ≤ b X) :
    Tendsto f atTop (𝓝 a) := by
  have h' : Tendsto (fun X => f X - g X) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h hb
  simpa using h'.add hg

lemma site_limit {r : ℕ} (hr : r < 12) : Tendsto (site r) atTop (𝓝 (s / 12)) := by
  have hg := (tendsto_const_nhds (x := (1:ℝ)) |>.sub reciprocal).div_const 12
  have hb : Tendsto (fun X => 2 / X + 2 * (count X / X)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id).add
      (count_small.const_mul 2)
  refine transfer hg hb ?_
  filter_upwards [eventually_ge_atTop (144 : ℝ)] with X hx
  have hx' : 0 < X := by linarith
  have h₁ := progression hx'.le (by decide : 0 < 12) r
  push_cast at h₁
  have h₂ : |(∑ p ∈ primes X, multiples X r p) -
      X / 12 * ∑ p ∈ primes X, (p : ℝ)⁻¹| ≤ 2 * count X := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p hp => multiples_error hx hr hp)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (primes_card_le X) (by norm_num)
  rw [site_formula hx'.le hr]
  generalize (#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ r [MOD 12]} : ℝ) = A at *
  generalize (∑ p ∈ primes X, multiples X r p) = B at *
  generalize (∑ p ∈ primes X, (p : ℝ)⁻¹) = C at *
  rw [show (A - B) / X - (1 - C) / 12 = ((A - X / 12) - (B - X / 12 * C)) / X by
      field_simp
      ring, abs_div, abs_of_pos hx', ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) hx'.le


/-- Sums carry the smoothness threshold and the endpoint separately. -/
def mass (X Y : ℝ) : ℤ := ∑ n ∈ Icc 1 ⌊Y⌋₊, x X n

def tripleSum (X Y : ℝ) : ℤ :=
  ∑ n ∈ Icc 1 ⌊Y⌋₊, x X n * x X (n-1) * x X (n-2)

def Q (X : ℝ) := (tripleSum X X : ℝ) / X

theorem count_form (X : ℝ) : Q X =
    (((Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
      smooth X (m-1) ∧ smooth X m ∧ smooth X (m+1)).card : ℝ) / X := by
  unfold Q tripleSum
  rw [ST.triple (smooth X) (x X) (fun _ => rfl), Int.cast_natCast]

theorem mass_limit : Tendsto (fun X : ℝ => (mass X X : ℝ) / X) atTop (𝓝 s) := by
  have H := tendsto_finsetSum (s := range 12) (f := fun r X => site r X)
    (fun r hr => site_limit (mem_range.mp hr))
  have hs : (∑ _r ∈ range 12, s / 12) = s := by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [hs] at H
  refine H.congr fun X => ?_
  simp only [site, mass, Int.cast_sum, ← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul]
  simp [mask, Nat.mod_lt n (by decide : 0 < 12)]

def errors (X : ℝ) : ℤ := ∑ n ∈ Icc 1 ⌊X/2⌋₊, |x X n - x (X/2) n|

lemma errors_limit : Tendsto (fun X => (errors X : ℝ) / X) atTop (𝓝 0) := by
  simpa [errors] using ST.discrepancy smooth x (fun _ _ => Iff.rfl)
    (fun _ _ => rfl) 2 (by decide)

theorem half_mass :
    Tendsto (fun X : ℝ => (mass X (X/2) : ℝ) / (X/2)) atTop (𝓝 s) := by
  have h := (mass_limit.comp (tendsto_id.atTop_div_const
    (by norm_num : (0:ℝ) < 2))).div_const 2
  have hg : Tendsto (fun X : ℝ => (mass (X/2) (X/2) : ℝ) / X) atTop (𝓝 (s/2)) := by
    refine h.congr fun X => ?_
    simp [div_div]
  have ht := ST.transfer (fun X => mass X (X/2)) (fun X => mass (X/2) (X/2))
    errors 1 0 _ errors_limit hg (by
    intro X
    simp only [mass, errors, add_zero, one_mul, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _)
  have h' := ht.mul_const 2
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
  exact h'.congr fun X => by rw [div_div_eq_mul_div, div_mul_eq_mul_div]

lemma binary (X : ℝ) (n : ℕ) : x X n = 0 ∨ x X n = 1 := by
  unfold x
  split <;> simp

theorem half_error :
    Tendsto (fun X : ℝ => ((tripleSum X (X/2) : ℝ) -
      (tripleSum (X/2) (X/2) : ℝ)) / X) atTop (𝓝 0) := by
  have ht := ST.transfer (fun X => tripleSum X (X/2) - tripleSum (X/2) (X/2))
    (fun _ => 0) errors 3 0 0 errors_limit (by simp) (by
      intro X
      rw [sub_zero, add_zero]
      exact ST.tripleChange (x X) (x (X/2)) (binary X) (binary (X/2))
        (by simp [x]) ⌊X/2⌋₊)
  simpa only [Int.cast_sub] using ht

theorem Q_bounds {X : ℝ} (hX : 0 < X) : 0 ≤ Q X ∧ Q X ≤ 1 := by
  rw [count_form]
  refine ⟨by positivity, (div_le_one hX).mpr ?_⟩
  refine le_trans ?_ (Nat.floor_le hX.le)
  norm_cast
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

end TripleDensity
end
