import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Finset ArithmeticFunction GoldbachProgression GoldbachSmoothing Filter
open scoped BigOperators Topology Classical
noncomputable section
namespace JointBaselineProof

-- Remove the smoothing as in GrhProgressionError, retaining the character sum.
set_option maxHeartbeats 1000000 in
theorem twist_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate LFunction_eq_zero_re
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

def interval (N : ℕ) := (range (N / 2 + 1)).filter (fun k => N / 4 + 1 ≤ k)

def primes (N : ℕ) := (interval N).filter Nat.Prime

def width (N : ℕ) : ℝ := ((N / 2 : ℕ) : ℝ) - ((N / 4 : ℕ) : ℝ)

def twisted {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ k ∈ primes N, χ (k : ZMod q) * (vonMangoldt k : ℂ)

theorem remove_powers {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ)
    (hN : 1 ≤ N) :
    ‖(twistedVonMangoldt χ (N / 2) - twistedVonMangoldt χ (N / 4)) - twisted χ N‖ ≤
      2 * Real.sqrt N * Real.log N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsub : ((interval N).filter (fun k => ¬ k.Prime)) ⊆
      (Ioc 0 ⌊(N:ℝ)⌋₊).filter (fun k => ¬ k.Prime) := by
    simp only [interval, Nat.floor_natCast, subset_iff, mem_filter, mem_range, mem_Ioc]
    rintro k ⟨⟨hk,hk'⟩,hkP⟩
    exact ⟨by omega,hkP⟩
  unfold twistedVonMangoldt twisted primes
  rw [sum_range_sub_sum_range (by omega : N / 4 + 1 ≤ N / 2 + 1)]
  change ‖(∑ k ∈ interval N, χ (k : ZMod q) * (vonMangoldt k : ℂ)) - _‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (interval N) Nat.Prime, add_sub_cancel_left]
  apply le_trans _ (Chebyshev.psi_sub_theta_le hN')
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => vonMangoldt_nonneg)))
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

theorem log_bound {q N X : ℕ} [NeZero q] (hq : q ≤ N) (hx : 2 ≤ X) (hxN : X ≤ N) :
    Real.log (2 * (q:ℝ) * X) ^ 2 ≤ 9 * Real.log N ^ 2 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have h : 2 * (q:ℝ) * X ≤ (N:ℝ)^3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hx.trans hxN)
      (by exact_mod_cast hq) (by positivity) (by positivity))
      (by exact_mod_cast hxN) (by positivity) (by positivity)
  have h1 : 1 ≤ 2 * (q:ℝ) * X :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h2 := Real.log_le_log (by linarith : 0 < 2 * (q:ℝ) * X) h
  rw [Real.log_pow] at h2
  calc
    _ ≤ ((↑(3:ℕ):ℝ) * Real.log N) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg h1) h2 _
    _ = _ := by norm_num; ring

set_option maxHeartbeats 600000 in
theorem window_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (N q : ℕ) [NeZero q], 36 ≤ N → q ≤ N →
      ∀ χ : DirichletCharacter ℂ q,
      ‖twisted χ N - (if χ = 1 then (width N : ℂ) else 0)‖ ≤
        D * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C,hC,ht⟩ := twist_bound
  refine ⟨18*C+2, by positivity, ?_⟩
  intro N q _ hN hq χ
  have hend (X : ℕ) (hx : 2 ≤ X) (hxN : X ≤ N) :
      ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt N * (9 * Real.log N ^ 2) :=
    (ht q χ X hx).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hxN)) hC.le)
      (log_bound hq hx hxN) (sq_nonneg _) (by positivity))
  have hlog : 1 ≤ Real.log N := by
    have h4 : 1 ≤ Real.log (2^2) := by
      rw [Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2^2 ≤ N)))
  have hp := (remove_powers χ N (by omega)).trans
    (mul_le_mul_of_nonneg_left (show Real.log N ≤ Real.log N ^ 2 by nlinarith) (by positivity))
  have he : (if χ = 1 then (width N : ℂ) else 0) =
      principalMainTerm χ (N / 2) - principalMainTerm χ (N / 4) := by
    by_cases h : χ = 1 <;> simp [principalMainTerm, width, h]
  rw [he, show twisted χ N - (principalMainTerm χ (N / 2) - principalMainTerm χ (N / 4)) =
      (twistedVonMangoldt χ (N / 2) - principalMainTerm χ (N / 2)) -
      (twistedVonMangoldt χ (N / 4) - principalMainTerm χ (N / 4)) -
      ((twistedVonMangoldt χ (N / 2) - twistedVonMangoldt χ (N / 4)) - twisted χ N) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hend (N / 2) (by omega) (by omega))
      (hend (N / 4) (by omega) (by omega)))) hp).trans ?_)
  exact le_of_eq (by ring)

variable {q : ℕ}
section
variable [NeZero q]

def freq (I : Finset ℕ) (f : ℕ → ZMod q) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i ∈ I, χ (f i)

theorem orth {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) =
      if a = b then (q.totient:ℂ) else 0 := by
  have hs (χ : DirichletCharacter ℂ q) : star (χ a) = χ a⁻¹ := by
    obtain ⟨u,rfl⟩ := ha
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [hs]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

-- The total squared Fourier weight depends only on the number of selected classes.
theorem energy (I : Finset ℕ) (f : ℕ → ZMod q)
    (hu : ∀ i ∈ I, IsUnit (f i)) (hi : Set.InjOn f I) :
    (∑ χ : DirichletCharacter ℂ q, ‖freq I f χ‖ ^ 2) =
      (q.totient:ℝ) * I.card := by
  apply Complex.ofReal_injective
  have hn (χ : DirichletCharacter ℂ q) :
      ((‖freq I f χ‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ I, ∑ j ∈ I, star (χ (f i)) * χ (f j) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
    rw [freq, star_sum, sum_mul]
    simp only [mul_sum]
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [hn]
  rw [sum_comm, mul_comm (q.totient:ℂ), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hiI => ?_
  rw [sum_comm]
  simp_rw [orth (hu i hiI)]
  rw [sum_eq_single_of_mem i hiI]
  · exact ite_eq_left rfl
  · intro j hj hne
    exact ite_eq_right (fun h => hne (hi hiI hj h).symm)

def mass (N : ℕ) (a : ZMod q) : ℝ :=
  ∑ k ∈ (primes N).filter (fun k : ℕ => a = (k:ZMod q)), vonMangoldt k

theorem project (N : ℕ) {a : ZMod q} (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * twisted χ N) =
      (q.totient:ℂ) * mass N a := by
  simp only [twisted, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orth ha]
  rw [mass, Complex.ofReal_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp only [zero_mul, mul_zero]

theorem projection (N : ℕ) (I : Finset ℕ) (f : ℕ → ZMod q) (hu : ∀ i ∈ I, IsUnit (f i)) :
    (∑ χ : DirichletCharacter ℂ q, star (freq I f χ) *
      (twisted χ N - if χ = 1 then (width N:ℂ) else 0)) =
       ((q.totient : ℝ) * (∑ i ∈ I, mass N (f i)) - (I.card:ℝ) * width N : ℝ) := by
  have hm : freq I f 1 = (I.card:ℂ) := by
    calc
      _ = ∑ _i ∈ I, (1:ℂ) := sum_congr rfl fun i hi => MulChar.one_apply (hu i hi)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true, hm, star_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  simp only [freq, star_sum, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i hi => project N (hu i hi)

theorem freq_sum_le (I : Finset ℕ) (f : ℕ → ZMod q)
    (hu : ∀ i ∈ I, IsUnit (f i)) (hi : Set.InjOn f I) :
    (∑ χ : DirichletCharacter ℂ q, ‖freq I f χ‖) ≤
      (q.totient:ℝ) * Real.sqrt I.card := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun _ : DirichletCharacter ℂ q => (1:ℝ)) (fun χ => ‖freq I f χ‖)
  simp only [one_mul, one_pow, sum_const, card_univ, hc, nsmul_eq_mul, mul_one,
    energy I f hu hi] at h
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  exact h

theorem discrepancy (N : ℕ) (I : Finset ℕ) (f : ℕ → ZMod q)
    (hu : ∀ i ∈ I, IsUnit (f i)) (hi : Set.InjOn f I)
    (E : ℝ) (he : 0 ≤ E)
    (ht : ∀ χ : DirichletCharacter ℂ q,
      ‖twisted χ N - (if χ = 1 then (width N:ℂ) else 0)‖ ≤ E) :
    (I.card:ℝ) * width N / q.totient ≤ (∑ i ∈ I, mass N (f i)) + Real.sqrt I.card * E := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h : ‖(((q.totient:ℝ) * (∑ i ∈ I, mass N (f i)) - (I.card:ℝ) * width N : ℝ) : ℂ)‖ ≤
      (q.totient:ℝ) * Real.sqrt I.card * E := by
    rw [← projection N I f hu]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (freq_sum_le I f hu hi) he))
    rw [sum_mul]
    refine sum_le_sum fun χ _ => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (ht χ) (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rw [div_le_iff₀ hφ]
  linarith only [(abs_le.mp h).1]

-- For q at most the square root, the error for any selection is sublinear.
theorem small_error (D : ℝ) (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ Real.sqrt N →
      Real.sqrt m * (D * Real.sqrt N * Real.log N ^ 2) ≤ (N:ℝ) / 192 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).def
    (show 0 < 1 / (192 * D) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  intro m hm
  have hx := Nat.cast_nonneg (α:=ℝ) N
  have he : (N:ℝ) ^ ((1:ℝ)/4) = Real.sqrt (Real.sqrt N) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  change ‖Real.log (N:ℝ) ^ (2:ℝ)‖ ≤ 1 / (192 * D) * ‖(N:ℝ) ^ ((1:ℝ)/4)‖ at hN
  rw [Real.rpow_two, he, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hN
  have hdlog : D * Real.log N ^ 2 ≤ Real.sqrt (Real.sqrt N) / 192 := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hN
    linarith only [hN]
  calc
    _ = Real.sqrt m * (D * Real.log N ^ 2) * Real.sqrt N := by ring
    _ ≤ Real.sqrt (Real.sqrt N) * (Real.sqrt (Real.sqrt N) / 192) * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hm) hdlog
        (by positivity) (by positivity)) (by positivity)
    _ = (N:ℝ) / 192 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _),
        div_mul_eq_mul_div, Real.mul_self_sqrt hx]

def Estimate (N q : ℕ) [NeZero q] : Prop :=
  ∀ I : Finset ℕ, I ⊆ range q → ∀ f : ℕ → ZMod q,
    (∀ i ∈ I, IsUnit (f i)) → Set.InjOn f I →
    (I.card:ℝ) * width N / q.totient ≤ (∑ i ∈ I, mass N (f i)) + (N:ℝ) / 192

theorem uniform_estimate :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q], q * q ≤ N → Estimate N q := by
  obtain ⟨D,hd,h⟩ := window_bound
  filter_upwards [small_error D hd, eventually_ge_atTop 36] with N herr hN
  intro q _ hq I hi f hu hinj
  have hq' : q ≤ N := (Nat.le_mul_self q).trans hq
  have hm : (I.card:ℝ) ≤ Real.sqrt N := by
    have hiq : I.card ≤ q := (card_le_card hi).trans_eq (card_range q)
    refine (Nat.cast_le.mpr hiq).trans (Real.le_sqrt_of_sq_le ?_)
    rw [sq]
    exact_mod_cast hq
  exact (discrepancy N I f hu hinj _ (by positivity) (h N q hN hq')).trans
    (add_le_add_right (herr _ hm) _)

end

theorem coprime_six {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) : m.Coprime 6 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> decide

theorem lift_unit {m k : ℕ} (hq : q = 6 * 2^k) (hm : m % 6 = 1 ∨ m % 6 = 5) :
    IsUnit (m : ZMod q) := by
  have hc := coprime_six hm
  rw [ZMod.isUnit_iff_coprime, hq, Nat.coprime_mul_iff_right]
  exact ⟨hc, (hc.of_dvd_right (by decide : 2 ∣ 6)).pow_right _⟩

def Admissible (N q r : ℕ) : Prop :=
  IsUnit (r : ZMod q) ∧ IsUnit ((N : ZMod q) - r)

-- One class modulo six and all its lifts suffice for both prime counts.
theorem classes {N k : ℕ} (hq : q = 6 * 2^k) (hle : q ≤ N) (hev : Even N) :
    ∃ S : Finset ℕ, S ⊆ range q ∧ 6 * S.card = q ∧ ∀ r ∈ S, Admissible N q r := by
  obtain ⟨a,ha⟩ := hev
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℕ, (b = 1 ∨ b = 5) ∧
      ((N + 6 - b) % 6 = 1 ∨ (N + 6 - b) % 6 = 5) := by
    by_cases h : N % 6 = 4
    · exact ⟨5, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  let g := fun i : ℕ => 6 * i + b
  have hg : Function.Injective g := by intro i j he; dsimp [g] at he; omega
  have hr (i : ℕ) (hi : i ∈ range (2^k)) : g i < q := by
    rw [mem_range] at hi
    unfold g
    omega
  refine ⟨(range (2^k)).image g, ?_, ?_, ?_⟩
  · intro r h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hr i hi)
  · rw [card_image_of_injective _ hg, card_range, hq]
  · intro r h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hgi := (hr i hi).le.trans hle
    unfold Admissible
    rw [← Nat.cast_sub hgi]
    unfold g at *
    exact ⟨lift_unit hq (by omega), lift_unit hq (by omega)⟩

def window (N : ℕ) : Finset ℕ := (range N).filter
  (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)

def cell (N q r : ℕ) : Finset ℕ := (window N).filter (fun m => m % q = r)

def left (S : Finset ℕ) : ℝ := (S.filter Nat.Prime).card

def right (N : ℕ) (S : Finset ℕ) : ℝ := (S.filter (fun m => (N-m).Prime)).card

def cost (N : ℕ) (S : Finset ℕ) : ℝ := left S * right N S / S.card

theorem mem_cell {N r m : ℕ} (hd : 6 ∣ q) (hr : r < q) (hu : Admissible N q r)
    (hm : m < N) (hl : N ≤ 4*m) (hh : 4*m ≤ 3*N)
    (he : (r:ZMod q) = m) : m ∈ cell N q r := by
  have h₁ : m.Coprime q := (ZMod.isUnit_iff_coprime m q).mp (he ▸ hu.1)
  have h₂ : (N-m).Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hm.le, ← he]
    exact hu.2
  have hmod := (ZMod.natCast_eq_natCast_iff' m r q).mp he.symm
  rw [Nat.mod_eq_of_lt hr] at hmod
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm,hl,hh,
    Nat.coprime_mul_iff_left.mpr ⟨h₁.of_dvd_right hd,h₂.of_dvd_right hd⟩⟩,hmod⟩

theorem prime_facts {p N : ℕ} (hp : p ∈ primes N) :
    N / 4 < p ∧ p ≤ N / 2 ∧ p.Prime := by
  simp only [primes, interval, mem_filter, mem_range] at hp
  exact ⟨hp.1.2, Nat.le_of_lt_succ hp.1.1, hp.2⟩

theorem mass_le (N : ℕ) (a : ZMod q) (T : Finset ℕ) (g : ℕ → ℕ)
    (hm : ∀ p ∈ primes N, a = (p:ZMod q) → g p ∈ T)
    (hi : Set.InjOn g (primes N)) :
    mass N a ≤ (T.card:ℝ) * Real.log N := by
  let P := (primes N).filter (fun p : ℕ => a = (p:ZMod q))
  have hc : P.card ≤ T.card :=
    card_le_card_of_injOn g (fun p hp => hm p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      (hi.mono (filter_subset _ _))
  calc
    mass N a ≤ ∑ _p ∈ P, Real.log N := by
      refine sum_le_sum fun p hp => ?_
      have h := prime_facts (mem_filter.mp hp).1
      rw [vonMangoldt_apply_prime h.2.2]
      exact Real.log_le_log (by exact_mod_cast h.2.2.pos)
        (by exact_mod_cast h.2.1.trans (Nat.div_le_self _ _))
    _ = (P.card:ℝ) * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.log_natCast_nonneg _)

theorem mass_left {N r : ℕ} (hd : 6 ∣ q) (hr : r < q) (hu : Admissible N q r) :
    mass N (r:ZMod q) ≤ left (cell N q r) * Real.log N := by
  refine mass_le N _ _ id ?_ (Set.injOn_id _)
  intro p hp he
  obtain ⟨h₁,h₂,hp'⟩ := prime_facts hp
  exact mem_filter.mpr ⟨mem_cell (m := p) hd hr hu (by omega) (by omega) (by omega) he,hp'⟩

theorem mass_right {N r : ℕ} (hd : 6 ∣ q) (hr : r < q) (hu : Admissible N q r) :
    mass N ((N:ZMod q) - (r:ZMod q)) ≤ right N (cell N q r) * Real.log N := by
  refine mass_le N _ _ (fun p => N-p) ?_ ?_
  · intro p hp he
    obtain ⟨h₁,h₂,hp'⟩ := prime_facts hp
    have heq : (r:ZMod q) = ↑(N-p) := by
      rw [Nat.cast_sub (by omega : p ≤ N), ← he, sub_sub_cancel]
    exact mem_filter.mpr ⟨mem_cell (m := N-p) hd hr hu (by omega) (by omega) (by omega) heq,
      by simpa only [Nat.sub_sub_self (by omega : p ≤ N)] using hp'⟩
  · intro a ha b hb h
    have h₁ := (prime_facts ha).2.1
    have h₂ := (prime_facts hb).2.1
    dsimp only at h
    omega

theorem inj_residues {I : Finset ℕ} (hi : I ⊆ range q) :
    Set.InjOn (fun i : ℕ => (i:ZMod q)) I := by
  intro a ha b hb h
  have hm := (ZMod.natCast_eq_natCast_iff' a b q).mp h
  rwa [Nat.mod_eq_of_lt (mem_range.mp (hi ha)), Nat.mod_eq_of_lt (mem_range.mp (hi hb))] at hm

def small (N : ℕ) (S : Finset ℕ) := min (left S) (right N S)

theorem small_nonneg (N : ℕ) (S : Finset ℕ) : 0 ≤ small N S :=
  le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem width_bound {N : ℕ} (hN : 36 ≤ N) : (N:ℝ) / 8 ≤ width N := by
  have h : N + 8 * (N / 4) ≤ 8 * (N / 2) := by omega
  have h' : (N:ℝ) + 8 * ((N / 4 : ℕ) : ℝ) ≤ 8 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast h
  unfold width
  linarith

theorem main_bound [NeZero q] {N : ℕ} (hN : 36 ≤ N) (S : Finset ℕ) (hs : 6*S.card = q) :
    (N:ℝ) / 48 ≤ (S.card:ℝ) * width N / q.totient := by
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [le_div_iff₀ hp]
  have he : (q.totient:ℝ) ≤ 6 * S.card := by exact_mod_cast (Nat.totient_le q).trans_eq hs.symm
  calc
    _ ≤ (N:ℝ) / 48 * (6 * S.card) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (S.card:ℝ) * ((N:ℝ) / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (width_bound hN) (by positivity)

-- Charge each class to its smaller marginal and apply the estimate twice.
set_option maxHeartbeats 500000 in
theorem min_sum [NeZero q] {N : ℕ} (hN : 36 ≤ N) (hd : 6 ∣ q) (h : Estimate N q)
    (S : Finset ℕ) (hs : S ⊆ range q) (hc : 6 * S.card = q)
    (hu : ∀ r ∈ S, Admissible N q r) :
    (N:ℝ) / 96 ≤ (∑ r ∈ range q, small N (cell N q r)) * Real.log N := by
  let P := fun r => left (cell N q r) ≤ right N (cell N q r)
  let I := S.filter P
  let J := S.filter (fun r => ¬ P r)
  let F := fun r => small N (cell N q r) * Real.log N
  have hi : I ⊆ range q := (filter_subset _ S).trans hs
  have hj : J ⊆ range q := (filter_subset _ S).trans hs
  have h₁ : (I.card:ℝ) * width N / q.totient ≤ (∑ r ∈ I, F r) + (N:ℝ) / 192 := by
    refine (h I hi (fun r => (r:ZMod q)) (fun r hr => (hu r (mem_filter.mp hr).1).1)
      (inj_residues hi)).trans (add_le_add_left (sum_le_sum ?_) _)
    intro r hr
    obtain ⟨hrs,hp⟩ := mem_filter.mp hr
    unfold F small
    rw [min_eq_left hp]
    exact mass_left hd (mem_range.mp (hs hrs)) (hu r hrs)
  have h₂ : (J.card:ℝ) * width N / q.totient ≤ (∑ r ∈ J, F r) + (N:ℝ) / 192 := by
    refine (h J hj (fun r => (N:ZMod q) - (r:ZMod q))
      (fun r hr => (hu r (mem_filter.mp hr).1).2) ?_).trans
      (add_le_add_left (sum_le_sum ?_) _)
    · intro a ha b hb he
      exact inj_residues hj ha hb (sub_right_injective he)
    · intro r hr
      obtain ⟨hrs,hp⟩ := mem_filter.mp hr
      unfold F small
      rw [min_eq_right (le_of_not_ge hp)]
      exact mass_right hd (mem_range.mp (hs hrs)) (hu r hrs)
  have hc' : (I.card:ℝ) + J.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) P
  have hsum : (∑ r ∈ I, F r) + (∑ r ∈ J, F r) = ∑ r ∈ S, F r :=
    sum_filter_add_sum_filter_not S P F
  have hl := main_bound hN S hc
  rw [← hc', add_mul, add_div] at hl
  have hlow : (N:ℝ) / 96 ≤ ∑ r ∈ S, F r := by linarith only [h₁,h₂,hsum,hl]
  rw [sum_mul]
  exact hlow.trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (small_nonneg _ _) (Real.log_natCast_nonneg _))

-- A scaled quadratic inequality handles the empty cells as well.
theorem cell_ineq (N : ℕ) (S : Finset ℕ) (t : ℝ) :
    2 * t * small N S ≤ (S.card:ℝ) + t^2 * cost N S := by
  by_cases hz : S.card = 0
  · rw [card_eq_zero.mp hz]
    simp [small, left, right, cost]
  have hp : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm : (small N S)^2 ≤ left S * right N S := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (small_nonneg N S)
      (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, mul_assoc (t^2), cost, div_mul_cancel₀ _ hp.ne']
  nlinarith only [sq_nonneg ((S.card:ℝ) - t * small N S),
    mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

theorem cell_total {N q : ℕ} (hq : 0 < q) :
    (∑ r ∈ range q, ((cell N q r).card:ℝ)) ≤ N := by
  have h : (window N).card = ∑ r ∈ range q, (cell N q r).card :=
    card_eq_sum_card_fiberwise (f:=fun m : ℕ => m % q)
      (fun m _ => mem_range.mpr (Nat.mod_lt m hq))
  rw [← Nat.cast_sum, ← h, Nat.cast_le]
  exact (card_filter_le _ _).trans_eq (card_range N)

theorem finish {N q : ℕ} (hq : 0 < q)
    (hm : (N:ℝ) / 96 ≤ (∑ r ∈ range q, small N (cell N q r)) * Real.log N) :
    1 / 9216 * (N:ℝ) ≤ Real.log N ^ 2 * ∑ r ∈ range q, cost N (cell N q r) := by
  have h := sum_le_sum (s:=range q) fun r _ => cell_ineq N (cell N q r) (96 * Real.log N)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith only [hm,h,cell_total (N:=N) hq]

end JointBaselineProof
end

open JointBaselineProof

theorem Conjectures.Goldbach.JointBaseline : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    let q := 6 * 2^(Nat.log 2 (Nat.sqrt N / 6))
    c*(N:ℝ) ≤ (Real.log (N:ℝ))^2 * M q) := by
  classical
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (uniform_estimate.and (eventually_ge_atTop 36))
  refine ⟨1 / 9216, by norm_num, N₀, ?_⟩
  intro N hN hev W A B H E L T M _D q
  obtain ⟨h,h36⟩ := h₀ N hN
  let k := Nat.log 2 (Nat.sqrt N / 6)
  have he : q = 6 * 2^k := rfl
  have hq : 0 < q := by rw [he]; positivity
  let _ : NeZero q := ⟨hq.ne'⟩
  have h6 : 6 ≤ Nat.sqrt N := Nat.le_sqrt.mpr h36
  have hpow : 2^k ≤ Nat.sqrt N / 6 :=
    Nat.pow_log_le_self 2 (by omega)
  have hle : q ≤ Nat.sqrt N := by omega
  have hqN : q * q ≤ N := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le N)
  obtain ⟨S,hs,hc,hu⟩ := classes he ((Nat.le_mul_self q).trans hqN) hev
  exact finish hq (min_sum h36 (dvd_of_mul_right_eq _ he.symm) (h q hqN) S hs hc hu)
