import Conjectures.TriangleLogSaving.Pf17.Setup
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Conjectures.TriangleLogSaving.Pf17.Summation

-- ArcSW
noncomputable section
namespace PF
open Filter Real LixiangAnalyticNumberTheory.PrimeDistribution

private lemma sw_decay (D : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, C * exp (-c * Real.sqrt L) * (4*L)^D ≤ 1 := by
  have hD : 0 < (D:ℝ)+1 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (log C + D * log 4)),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
      (div_pos hc hD)] with L hL hl ho
  have hp : 0 < L := by linarith
  change ‖log L‖ ≤ c/((D:ℝ)+1) * ‖L^(1/2:ℝ)‖ at ho
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hL),
    abs_of_pos (Real.rpow_pos_of_pos hp _), ← Real.sqrt_eq_rpow,
    div_mul_eq_mul_div] at ho
  have hm := (le_div_iff₀ hD).mp ho
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [log_mul (by positivity) (by positivity), log_mul hC.ne' (by positivity),
    log_exp, log_pow, log_mul (by norm_num) hp.ne', log_one]
  linarith only [hm, hl]

private lemma sw_log_le {X t : ℕ} (ht : cut X - 1 ≤ t) (ht8 : 8 ≤ t) :
    log X ≤ 4 * log t := by
  have hpow : X ≤ t^4 := calc
    _ ≤ (cut X)^3 := (cut_lower X).le
    _ ≤ (2*t)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*t^3 := by ring
    _ ≤ t*t^3 := Nat.mul_le_mul_right _ ht8
    _ = t^4 := by ring
  by_cases hX : X = 0
  · rw [hX, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have h := Real.log_le_log (by positivity : 0 < (X:ℝ))
    (show (X:ℝ) ≤ (t:ℝ)^4 by exact_mod_cast hpow)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

private lemma sw_theta (t q r : ℕ) :
    (∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then theta x else 0) =
      thetaAP (t:ℝ) q r := by
  rw [thetaAP_eq_sum_Ioc, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : x ≡ r [MOD q] <;> simp [hx, theta]

private lemma sw_threshold (K D : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, 8 ≤ t ∧ (4:ℝ)^K ≤ log t ∧
      C * exp (-c * Real.sqrt (log t)) * (4 * log t)^D ≤ 1 := by
  have h : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8, h.eventually (eventually_ge_atTop ((4:ℝ)^K)),
    h.eventually (sw_decay D hC hc)] with t ht h₁ h₂
  exact ⟨ht, h₁, h₂⟩

theorem arc_sw (K D : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ (t q r : ℕ),
    cut X - 1 ≤ t → t ≤ X → 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K → Nat.Coprime r q →
    |(∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then theta x else 0) - (t:ℝ)/q.totient|
      ≤ (t:ℝ)/(Real.log X)^D := by
  obtain ⟨C, hC, c, hc, hsw⟩ := siegelWalfisz_thetaAP siegelWalfisz
    ((K+1:ℕ):ℝ) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (sw_threshold K D hC hc)
  filter_upwards [eventually_ge_atTop (N^3)] with X hX
  intro t q r ht htX hq hqK hr
  have hroot : N ≤ Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).mpr hX
  have htN : N ≤ t := by unfold cut at ht; omega
  obtain ⟨ht8, hK, hD⟩ := hN t htN
  have hl := sw_log_le ht ht8
  have hlog : 0 < log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlt : 0 < log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hqA : (q:ℝ) ≤ log t ^ ((K+1:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (4 * log t)^K := hqK.trans (pow_le_pow_left₀ hlog.le hl K)
      _ = 4^K * (log t)^K := by rw [mul_pow]
      _ ≤ log t * (log t)^K := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (log t)^(K+1) := (pow_succ' _ _).symm
  rw [sw_theta]
  refine (hsw t q r (by exact_mod_cast (show 2 ≤ t by omega)) hq hqA hr).trans ?_
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ C * t * exp (-c * Real.sqrt (log t)) * (4 * log t)^D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hl D) (by positivity)
    _ = t * (C * exp (-c * Real.sqrt (log t)) * (4 * log t)^D) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) t)

end PF
end

-- ArcCompare
noncomputable section
namespace PF
open Filter
open scoped Classical

abbrev θcmp (t q r : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then theta x else 0

private lemma compare_endpoint {A B x y p F X L : ℝ}
    (hp : 0 ≤ p) (hF : 1 ≤ F) (hL : 0 < L) (hx : x ≤ X)
    (hxy : p * y ≤ x) (hrem : x ≤ p * y + p) (hpX : p ≤ X / L)
    (hA : |A - x/F| ≤ x/L) (hB : |B - y/F| ≤ y/L) :
    |A - p * B| ≤ 3 * (X / L) := by
  have ha := abs_le.mp (hA.trans (div_le_div_of_nonneg_right hx hL.le))
  have hb : |p * (B - y/F)| ≤ X/L := by
    rw [abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ p * (y / L) := mul_le_mul_of_nonneg_left hB hp
      _ = p * y / L := (mul_div_assoc _ _ _).symm
      _ ≤ X/L := div_le_div_of_nonneg_right (hxy.trans hx) hL.le
  have hmain : 0 ≤ x/F - p * (y/F) ∧ x/F - p * (y/F) ≤ X/L := by
    rw [← mul_div_assoc, ← sub_div]
    have hn := sub_nonneg.mpr hxy
    exact ⟨div_nonneg hn (zero_le_one.trans hF),
      (div_le_self hn hF).trans ((sub_le_iff_le_add'.mpr hrem).trans hpX)⟩
  have hb' := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith only [ha.1, ha.2, hb'.1, hb'.2, hmain.1, hmain.2]

private lemma compare_difference {A B C D p S T : ℝ} (hp : 0 < p) (hst : 6 * S ≤ T)
    (ht : |A - p*C| ≤ 3 * S) (hb : |B - p*D| ≤ 3 * S) :
    |(1/p) * (A - B) - (C - D)| ≤ (1/p) * T := by
  have h : |(A - B) - p * (C - D)| ≤ T := by
    have h₁ := abs_le.mp ht
    have h₂ := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hst]
  have he : (1/p) * (A - B) - (C - D) = (1/p) * ((A - B) - p * (C - D)) := by
    rw [mul_sub (1/p) (A-B) (p*(C-D)), ← mul_assoc (1/p) p,
      one_div, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ 1/p by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem arc_compare (K D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (p t q r s : ℕ),
    p ∈ outer X → p * cut X ≤ t → t ≤ X → 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K →
    Nat.Coprime r q → Nat.Coprime s q →
    |(1/(p:ℝ)) * (θcmp t q r - θcmp (p * cut X - 1) q r) -
      (θcmp (t/p) q s - θcmp (cut X - 1) q s)| ≤ (1/(p:ℝ)) * save X D := by
  have htend : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [arc_sw K (D+1), log_pow_lt_cut (D+1),
    htend.eventually (eventually_ge_atTop 6)] with X hsw hcut hl
  intro p t q r s hpo hpt htX hq hqK hr hs
  have hp := (Finset.mem_filter.mp hpo).2.pos
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < Real.log X := by linarith only [hl]
  have hpow := pow_pos hlog (D+1)
  have hpc : cut X ≤ p * cut X := Nat.le_mul_of_pos_left _ hp
  have hpres : (p:ℝ) ≤ (X:ℝ)/(Real.log X)^(D+1) := by
    apply (le_div_iff₀ hpow).mpr
    exact (mul_le_mul_of_nonneg_left hcut.le hp'.le).trans (by exact_mod_cast hpt.trans htX)
  have hpair (x y : ℕ) (hx : cut X - 1 ≤ x) (hy : cut X - 1 ≤ y)
      (hxX : x ≤ X) (hxy : p*y ≤ x) (hrem : x ≤ p*y+p) :
      |θcmp x q r - (p:ℝ) * θcmp y q s| ≤ 3 * save X (D+1) := by
    have hyX := (Nat.le_mul_of_pos_left y hp).trans (hxy.trans hxX)
    exact compare_endpoint hp'.le hφ hpow (by exact_mod_cast hxX)
      (by exact_mod_cast hxy) (by exact_mod_cast hrem) hpres
      (hsw x q r hx hxX hq hqK hr) (hsw y q s hy hyX hq hqK hs)
  have hst : 6 * save X (D+1) ≤ save X D := by
    unfold save
    rw [pow_succ, ← div_div, ← mul_div_assoc]
    apply (div_le_iff₀ hlog).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  apply compare_difference hp' hst
  · have hty : cut X ≤ t/p :=
      (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).le.trans hpt)
    have hmod := Nat.mod_add_div t p
    have hmod' := Nat.mod_lt t hp
    exact hpair t (t/p) (by omega) (by omega) htX (by omega) (by omega)
  · have hc := cut_pos X
    have he : p * (cut X - 1) + p = p * cut X := by
      rw [← Nat.mul_succ, show (cut X - 1).succ = cut X by omega]
    exact hpair (p * cut X - 1) (cut X - 1) (by omega) le_rfl
      (by omega) (by omega) (by omega)

end PF
end

-- ArcRemainder
noncomputable section
namespace PF
open scoped Classical

abbrev θap (t q r : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then theta x else 0

private lemma θap_sub {a b : ℕ} (hab : a ≤ b) (q r : ℕ) :
    (∑ x ∈ Finset.Ioc a b, if x ≡ r [MOD q] then theta x else 0) =
      θap b q r - θap a q r := by
  unfold θap
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]

private lemma coeff_interval {c : ℕ} (hc : 0 < c) (t : ℕ) (w : ℝ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.Ioc 0 t, (if c ≤ x then w else 0) * f x) =
      w * ∑ x ∈ Finset.Ioc (c-1) t, f x := by
  have hi : (Finset.Ioc 0 t).filter (fun x => c ≤ x) = Finset.Ioc (c-1) t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, hi, Finset.mul_sum]

private lemma fiber_interval {X p t q r s : ℕ} (hp : 0 < p)
    (hpq : Nat.Coprime p q) (hs : p * s ≡ r [MOD q]) :
    (∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then fiber X p x else 0) =
      ∑ y ∈ Finset.Ioc (cut X - 1) (t/p), if y ≡ s [MOD q] then theta y else 0 := by
  have hm (y : ℕ) : p*y ≡ r [MOD q] ↔ y ≡ s [MOD q] :=
    ⟨fun h => Nat.ModEq.cancel_left_of_coprime hpq.symm (h.trans hs.symm),
      fun h => (h.mul_left p).trans hs⟩
  have hf := fiber_sum (X := X) (b := t) hp
    (fun x => if x ≡ r [MOD q] then 1 else 0)
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    mul_ite, mul_one, mul_zero, hm] using hf

theorem num_remainder {X t q r : ℕ} (hq : 1 ≤ q) (hqX : q < cut X)
    (hr : Nat.Coprime r q) :
    ∃ s : ℕ → ℕ, (∀ p ∈ outer X, Nat.Coprime (s p) q) ∧
      (∑ x ∈ Finset.Ioc 0 t, if x ≡ r [MOD q] then num X x else 0) =
        ∑ p ∈ outer X, if p * cut X ≤ t then
          (1/(p:ℝ)) * (θap t q r - θap (p * cut X - 1) q r) -
          (θap (t/p) q (s p) - θap (cut X - 1) q (s p)) else 0 := by
  have hpq (p : ℕ) (hp : p ∈ outer X) : Nat.Coprime p q := by
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hp
    exact hprime.coprime_iff_not_dvd.mpr
      (fun hd => (hqX.trans_le (Finset.mem_Icc.mp hm).1).not_ge (Nat.le_of_dvd hq hd))
  have hsol : ∀ p ∈ outer X, ∃ s : ℕ, p*s ≡ r [MOD q] := by
    intro p hp
    obtain ⟨s, _, hs⟩ := Nat.exists_mul_mod_eq_of_coprime r (hpq p hp) (by omega)
    exact ⟨s, hs⟩
  choose! s hs using hsol
  refine ⟨s, ?_, ?_⟩
  · intro p hp
    have h : Nat.Coprime (p*s p) q := (hs p hp).gcd_eq.trans hr
    exact (Nat.coprime_mul_iff_left.mp h).2
  have hnum (x : ℕ) : (if x ≡ r [MOD q] then num X x else 0) =
      ∑ p ∈ outer X, ((if p * cut X ≤ x then 1/(p:ℝ) else 0) *
        (if x ≡ r [MOD q] then theta x else 0) -
        (if x ≡ r [MOD q] then fiber X p x else 0)) := by
    by_cases hx : x ≡ r [MOD q] <;>
      simp [hx, num, coeffB, semi, Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [hnum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpos := (Finset.mem_filter.mp hp).2.pos
  rw [Finset.sum_sub_distrib,
    coeff_interval (Nat.mul_pos hpos (cut_pos X)) t (1/(p:ℝ))
      (fun x => if x ≡ r [MOD q] then theta x else 0),
    fiber_interval hpos (hpq p hp) (hs p hp)]
  by_cases ht : p * cut X ≤ t
  · have hdiv : cut X ≤ t/p :=
      (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_comm _ _).trans_le ht)
    rw [ite_eq_left ht, θap_sub (show p * cut X - 1 ≤ t by omega),
      θap_sub (show cut X - 1 ≤ t/p by omega)]
  · have hdiv : t/p < cut X := by
      rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]
      exact not_le.mp ht
    rw [ite_eq_right ht, Finset.Ioc_eq_empty_of_le (show t ≤ p * cut X - 1 by omega),
      Finset.Ioc_eq_empty_of_le (show t/p ≤ cut X - 1 by omega)]
    simp

end PF
end

-- ArcResidue
noncomputable section
namespace PF
open Filter
open scoped Classical

private lemma outer_sum_bound {X D : ℕ} (hl : 0 < Real.log X)
    (hc : coeffB X X ≤ (Real.log X)^2) (f : ℕ → ℝ)
    (hf : ∀ p ∈ outer X, |f p| ≤ (1/(p:ℝ)) * save X (D+2)) :
    |∑ p ∈ outer X, f p| ≤ save X D := by
  have he : (∑ p ∈ outer X, 1/(p:ℝ)) = coeffB X X := by
    unfold coeffB
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpc := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact (ite_eq_left ((Nat.le_div_iff_mul_le (cut_pos X)).mp hpc)).symm
  calc
    _ ≤ ∑ p ∈ outer X, |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ outer X, 1 / (p:ℝ) * save X (D+2) := Finset.sum_le_sum hf
    _ = coeffB X X * save X (D+2) := by rw [← Finset.sum_mul, he]
    _ ≤ (Real.log X)^2 * save X (D+2) :=
      mul_le_mul_of_nonneg_right hc (by unfold save; positivity)
    _ = _ := by
      unfold save
      rw [pow_add]
      field_simp

theorem major_residue (K D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ q r b : ℕ,
      1 ≤ q → (q:ℝ) ≤ (Real.log X)^K → b ≤ X →
      |∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then num X x else 0| ≤ save X D := by
  filter_upwards [eventually_gt_atTop 1, log_pow_lt_cut K, coeff_bound,
    arc_compare K (D+2)] with X hX hcut hc hcmp
  intro q r b hq hL hb
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hqX : q < cut X := by exact_mod_cast hL.trans_lt hcut
  by_cases hr : Nat.Coprime r q
  · obtain ⟨s, hs, he⟩ := num_remainder (t := b) hq hqX hr
    rw [he]
    refine outer_sum_bound hlog (hc X) _ ?_
    intro p hp
    split
    · rename_i ht
      exact hcmp p b q r (s p) hp ht hb hq hL hr (hs p hp)
    · rw [abs_zero]
      unfold save
      positivity
  · rw [num_nonunit hq hqX hr, abs_zero]
    unfold save
    positivity

end PF
end

-- ArcMajor
namespace PF
open Filter

private theorem major_phase_norm (δ : ℝ) (x : ℕ) : ‖phase δ x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem major_phase_step (δ : ℝ) (x : ℕ) :
    ‖phase δ (x+1) - phase δ x‖ ≤ 8 * |δ| := by
  have h : phase δ (x+1) = phase δ x * Complex.exp (Complex.I * ↑(2*Real.pi*δ)) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, major_phase_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem major_variation {a b X K : ℕ} (hb : b ≤ X) {δ : ℝ}
    (hδ : |δ| * X ≤ 2*(Real.log X)^K) :
    (∑ x ∈ Finset.Ico a b, ‖phase δ (x+1) - phase δ x‖) ≤ 16*(Real.log X)^K := by
  calc
    _ ≤ ∑ _x ∈ Finset.Ico a b, 8 * |δ| :=
      Finset.sum_le_sum fun x _ => major_phase_step δ x
    _ ≤ (X:ℝ) * (8 * |δ|) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hb))
        (by positivity)
    _ ≤ _ := by linarith only [hδ]

private theorem major_interval {a b X : ℕ} {β B : ℝ} {f : ℕ → ℝ}
    (ha : a ≤ b) (hb : b ≤ X)
    (h : ∀ t ≤ X, ‖arcSum β f 0 t‖ ≤ B) :
    ‖arcSum β f a b‖ ≤ B+B := by
  have he : arcSum β f a b = arcSum β f 0 b - arcSum β f 0 a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) ha
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hb) (h _ (ha.trans hb)))

private theorem major_budget {X K D : ℕ} (hL : 34 ≤ Real.log X) :
    ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
      (1 + 16*(Real.log X)^K) ≤ save X D := by
  have hl : 0 < Real.log X := by linarith
  have h₁ := one_le_pow₀ (by linarith : 1 ≤ Real.log X) (n := K)
  have hs : 0 ≤ save X (D+K+K+1) := by unfold save; positivity
  calc
    _ ≤ ((Real.log X)^K * save X (D+K+K+1) + (Real.log X)^K * save X (D+K+K+1)) *
        (17*(Real.log X)^K) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
    _ = 34 * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) := by ring
    _ ≤ Real.log X * ((Real.log X)^K * (Real.log X)^K * save X (D+K+K+1)) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      simp only [save, pow_add, pow_one]
      field_simp

private theorem major_local {X K D : ℕ} {f : ℕ → ℝ} (hL : 34 ≤ Real.log X)
    (hr : ∀ q r b : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log X)^K → b ≤ X →
      |∑ x ∈ Finset.Ioc 0 b, if x ≡ r [MOD q] then f x else 0| ≤ save X (D+K+K+1))
    (α : ℝ) (hα : major X K α) (a b : ℕ) (hab : span X a b) :
    ‖arcSum α f a b‖ ≤ save X D := by
  obtain ⟨q,c,hq,hqK,hδ⟩ := hα
  let β := (c:ℝ)/q
  have hl : 0 < Real.log X := by linarith
  have hp (t : ℕ) (ht : t ≤ X) :
      ‖arcSum β f 0 t‖ ≤ (Real.log X)^K * save X (D+K+K+1) :=
    (arc_rational f c q t _ hq (fun r => hr q r t hq hqK ht)).trans
      (mul_le_mul_of_nonneg_right hqK (by unfold save; positivity))
  have he : arcSum α f a b =
      ∑ x ∈ Finset.Ioc a b, ((f x:ℂ) * phase β x) * phase (α-β) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← phase_add, add_sub_cancel]
  rw [he]
  refine le_trans ?_ (major_budget (K := K) hL)
  refine arc_abel (fun x => (f x:ℂ) * phase β x) (phase (α-β))
    hab.2.1 ?_ (major_phase_norm _ _).le (major_variation hab.2.2 hδ)
  intro t hat htb
  exact major_interval hat (htb.trans hab.2.2) hp

/-- On a major arc, grouping by residue classes costs at most a factor
(log X)^K. Partial summation at the remaining frequency costs another. -/
theorem major_arc (K D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ α : ℝ, major X K α → ∀ a b : ℕ,
      span X a b → ‖arcSum α (num X) a b‖ ≤ save X D := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 34),
    major_residue K (D+K+K+1)] with X hL hr
  exact major_local hL hr

end PF
