import Conjectures.TriangleLogSaving.Pf17.Setup
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.ExponentialSums.VaughanIdentity
import Conjectures.TriangleLogSaving.Pf17.Summation

-- ArcBilin
noncomputable section
namespace PF
open Filter
open LixiangAnalyticNumberTheory.ExponentialSums

private theorem bilin_cut (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^K ≤ ((cut X - 1 : ℕ) : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((K*3:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with X hX hx
  rw [Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Nat.cast_nonneg X)] at hX
  have hcut : (X:ℝ) < (cut X:ℝ)^3 := by exact_mod_cast cut_lower X
  have hlt : 2*(Real.log X)^K < (cut X:ℝ) := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3
    rw [mul_pow, ← pow_mul] at hh
    linarith only [hh, hX, hcut]
  have hc : 2 ≤ cut X := by
    have := cut_lower X
    by_contra! h'
    have he := Nat.pow_le_pow_left (show cut X ≤ 1 by omega) 3
    omega
  have hc' : (2:ℝ) ≤ cut X := by exact_mod_cast hc
  rw [Nat.cast_sub (cut_pos X), Nat.cast_one]
  linarith

private theorem bilin_scalar {X L M N q : ℝ} {D K : ℕ} (hK : (D+5)*2+4 ≤ K)
    (hX : 0 ≤ X) (hl : 91 ≤ L) (hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 < q)
    (hmn : N*M ≤ X) (hmx : M*L^K ≤ X) (hnx : N*L^K ≤ X)
    (hlq : L^K ≤ q) (hqx : q*L^K ≤ X)
    (hlog : Real.log (2*q) ≤ 2*L) :
    M * L^2 * (N*M + 18*N*((N+q)*Real.log (2*q) + N*M/q)) ≤
      (X/L^(D+5))^2 := by
  have hl1 : 1 ≤ L := by linarith
  have hl0 := zero_lt_one.trans_le hl1
  let Y := L^K
  have hy : 0 < Y := pow_pos hl0 K
  have hdiv : N*M/q * Y ≤ X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    exact mul_le_mul hmn hlq hy.le hX
  have hterm : (N+q)*Real.log (2*q)*Y ≤ (X+X)*(2*L) := by
    calc
      _ = (N*Y + q*Y) * Real.log (2*q) := by ring
      _ ≤ (N*Y + q*Y) * (2*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hnx hqx) (by positivity)
  have htot : (M + 18*((N+q)*Real.log (2*q) + N*M/q))*Y ≤ 91*X*L := by
    change M*Y ≤ X at hmx
    linarith only [hmx, hterm, hdiv, mul_le_mul_of_nonneg_left hl1 hX]
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = N*M * L^2 * ((M + 18*((N+q)*Real.log (2*q) + N*M/q))*Y) := by ring
    _ ≤ N*M * L^2 * (91*X*L) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ X * L^2 * (L*X*L) := by gcongr
    _ = (X/L^(D+5))^2 * L^((D+5)*2+4) := by
      rw [pow_add L ((D+5)*2) 4, pow_mul, div_pow, ← mul_assoc _ _ (L^4),
        div_mul_cancel₀ _ (by positivity)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_right₀ hl1 hK

/-- Apply the upstream Type II estimate from the VaughanIdentity module.
The squared norms of the prime indicators cost at most M. The prime-log
weight in the inner sum costs at most log X. -/
private theorem bilin_square {X M M' N b q : ℕ} {α : ℝ} (ha : appr α q)
    (hm : 1 ≤ M) (hu : M' ≤ 2*M) (hb : b ≤ X) :
    ‖∑ p ∈ Finset.Ioc M M', (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc N (b/p), (theta r : ℂ) * phase α (p*r)‖^2 ≤
    (M:ℝ) * (Real.log X)^2 * (((b/M:ℕ):ℝ)*M + 18*((b/M:ℕ):ℝ) *
      ((((b/M:ℕ):ℝ)+q)*Real.log (2*q) + ((b/M:ℕ):ℝ)*M/q)) := by
  obtain ⟨a,hq,hc,he⟩ := ha
  let A (p : ℕ) := if p.Prime then (1:ℂ) else 0
  have hA : (∑ p ∈ Finset.Ioc M M', ‖A p‖^2) ≤ (M:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Finset.Ioc M M', (1:ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        unfold A
        split <;> simp
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact_mod_cast (show M'-M ≤ M by omega)
  have hB (r : ℕ) (hr : r ∈ Finset.Ioc N (⌊(b:ℝ)⌋₊ / M)) :
      ‖(theta r : ℂ)‖ ≤ Real.log X := by
    rw [Nat.floor_natCast] at hr
    have hrX := (Finset.mem_Ioc.mp hr).2.trans ((Nat.div_le_self b M).trans hb)
    rw [Complex.norm_real, Real.norm_eq_abs, theta]
    split
    · rename_i hp
      rw [abs_of_nonneg (Real.log_natCast_nonneg r)]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hrX)
    · rw [abs_zero]
      exact Real.log_natCast_nonneg X
  have ht := typeII_bilinear_exp_sum_bound hq hc he A (fun r => (theta r : ℂ))
    (N := N) hm hu (x := (b:ℝ)) (Nat.cast_nonneg M) (Real.log_natCast_nonneg X) hA hB
  rw [Nat.floor_natCast] at ht
  exact ht

private theorem bilin_minor {D K X : ℕ} (hK : (D+5)*2+4 ≤ K)
    (hc : (Real.log X)^K ≤ ((cut X - 1 : ℕ) : ℝ))
    (hl : 91 ≤ Real.log X) (hx : 2 ≤ X)
    (α : ℝ) (ha : minor X K α) (M M' b : ℕ) (hm : cut X - 1 ≤ M) (hm' : M ≤ X / cut X)
    (hu : M' ≤ 2*M) (hb : b ≤ X) :
    ‖∑ p ∈ Finset.Ioc M M', (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc (cut X - 1) (b/p), (theta r : ℂ) * phase α (p*r)‖ ≤
      save X (D+5) := by
  obtain ⟨q,ha,hq,hq'⟩ := ha
  have hL : 1 ≤ (Real.log X)^K := one_le_pow₀ (by linarith)
  have hM : (Real.log X)^K ≤ (M:ℝ) := hc.trans (Nat.cast_le.mpr hm)
  have hm1 : 1 ≤ M := by exact_mod_cast hL.trans hM
  have hmx : (M:ℝ)*(Real.log X)^K ≤ X := by
    have hc' : (Real.log X)^K ≤ (cut X:ℝ) :=
      hc.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
    apply le_trans (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg M))
    exact_mod_cast (Nat.le_div_iff_mul_le (cut_pos X)).mp hm'
  have hmn : ((b/M:ℕ):ℝ)*M ≤ X := by exact_mod_cast (Nat.div_mul_le_self b M).trans hb
  have hnx : ((b/M:ℕ):ℝ)*(Real.log X)^K ≤ X :=
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans hmn
  have hq0 := zero_lt_one.trans_le (hL.trans hq)
  have hqx : (q:ℝ) ≤ X :=
    (le_mul_of_one_le_right hq0.le hL).trans hq'
  have hlog : Real.log (2*(q:ℝ)) ≤ 2*Real.log X := by
    rw [Real.log_mul (by norm_num) hq0.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by exact_mod_cast hx),
      Real.log_le_log hq0 hqx]
  apply le_of_sq_le_sq _ (show 0 ≤ save X (D+5) from
    div_nonneg (Nat.cast_nonneg X) (pow_nonneg (Real.log_natCast_nonneg X) _))
  exact (bilin_square ha hm1 hu hb).trans
    (bilin_scalar hK (Nat.cast_nonneg X) hl (Nat.cast_nonneg M) (Nat.cast_nonneg _)
      hq0 hmn hmx hnx hq hq' hlog)

/-- Uniform minor arc estimate on one multiplicative block of the semiprime sum. -/
theorem arc_bilin (D : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (α : ℝ), minor X (minorK D) α →
    ∀ (M M' b : ℕ), cut X - 1 ≤ M → M ≤ X / cut X → M' ≤ 2*M → b ≤ X →
      ‖∑ p ∈ Finset.Ioc M M', (if p.Prime then (1:ℂ) else 0) *
        ∑ r ∈ Finset.Ioc (cut X - 1) (b/p), (theta r : ℂ) * phase α (p*r)‖ ≤
        save X (D+5) := by
  filter_upwards [bilin_cut (minorK D),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 91),
    eventually_ge_atTop 2] with X hc hl hx
  exact bilin_minor (D := D) (K := minorK D) (by unfold minorK; omega) hc hl hx

end PF
end

-- ArcMinorPrime
noncomputable section
namespace PF
open scoped Classical
open Filter ArithmeticFunction LixiangAnalyticNumberTheory.ExponentialSums

private theorem amp_phase (α : ℝ) (n : ℕ) : ‖phase α n‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- Only prime powers of exponent at least two contribute to the discrepancy. -/
private theorem amp_error (α : ℝ) (b : ℕ) (hb : 2 ≤ (b:ℝ)) :
    ‖arcSum α vonMangoldt 0 b - arcSum α theta 0 b‖ ≤
      2 * Real.sqrt b * Real.log b := by
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x := b) (by linarith))
  rw [arcSum, arcSum, ← Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta,
    Finset.sum_filter, Nat.floor_natCast, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h : theta n ≤ vonMangoldt n := by
    by_cases hn : n.Prime
    · rw [theta, ite_eq_left hn, vonMangoldt_apply_prime hn]
    · rw [theta, ite_eq_right hn]
      exact vonMangoldt_nonneg
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, amp_phase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_rfl

private theorem amp_vinogradov (α : ℝ) (b q : ℕ) (hb : 2 ≤ (b:ℝ)) (h : appr α q) :
    ‖arcSum α theta 0 b‖ ≤
      10000 * ((b:ℝ) * (q:ℝ)^(-(1/2:ℝ)) + (b:ℝ)^(4/5:ℝ) +
        (b:ℝ)^(1/2:ℝ) * (q:ℝ)^(1/2:ℝ)) * Real.log b ^ 4 + 2 * Real.sqrt b * Real.log b := by
  obtain ⟨a,hq,hc,ha⟩ := h
  have hv := vinogradov_prime_exp_sum_bound hq hc ha hb
  have hi : Finset.Icc 1 b = Finset.Ioc 0 b := by
    ext i
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Nat.floor_natCast, hi] at hv
  have ht := norm_sub_le (arcSum α vonMangoldt 0 b)
    (arcSum α vonMangoldt 0 b - arcSum α theta 0 b)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hv (amp_error α b hb))

open Real

/-- The two restrictions on the denominator also pay for the middle term
in Vinogradov's estimate. -/
private theorem amp_fifth (D : ℕ) (x q L : ℝ) (hL : 1 ≤ L)
    (hq : L^(minorK D) ≤ q) (hxq : q*L^(minorK D) ≤ x) :
    L^(D+5) ≤ x^(1/5:ℝ) := by
  have hl : 0 < L := by linarith
  have h : (L^(D+5))^5 ≤ x := by
    rw [← pow_mul]
    refine (pow_le_pow_right₀ hL (show (D+5)*5 ≤ minorK D + minorK D by
      unfold minorK; omega)).trans ?_
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans hxq
  have ht := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ ((5:ℕ):ℝ)⁻¹ by norm_num)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at ht
  simpa only [one_div, Nat.cast_ofNat] using ht

private theorem amp_middle (D : ℕ) (x b q L : ℝ) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hbx : b ≤ x) (hq : L^(minorK D) ≤ q) (hxq : q*L^(minorK D) ≤ x) :
    b^(4/5:ℝ) ≤ x/L^(D+5) := by
  have hl : 0 < L := by linarith
  have hb' : 0 < b := by linarith
  have hx : 0 < x := hb'.trans_le hbx
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ x^(4/5:ℝ) * x^(1/5:ℝ) :=
      mul_le_mul (rpow_le_rpow hb'.le hbx (by norm_num)) (amp_fifth D x q L hL hq hxq)
        (by positivity) (by positivity)
    _ = x := by rw [← Real.rpow_add hx, show (4/5:ℝ) + 1/5 = 1 by norm_num, rpow_one]

private theorem amp_third (D : ℕ) (x b q L : ℝ) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hbx : b ≤ x) (hq : L^(minorK D) ≤ q) (hxq : q*L^(minorK D) ≤ x) :
    b^(1/2:ℝ) * q^(1/2:ℝ) ≤ x/L^(D+5) := by
  have hl : 0 < L := by linarith
  have hb' : 0 < b := by linarith
  have hx : 0 < x := hb'.trans_le hbx
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hc : q * (L^(D+5))^2 ≤ x := by
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by unfold minorK; omega)) hq'.le).trans hxq
  have hd : sqrt q * L^(D+5) ≤ sqrt x := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hq'.le]
    exact hc
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, le_div_iff₀ (by positivity), mul_assoc]
  exact (mul_le_mul (sqrt_le_sqrt hbx) hd (by positivity) (by positivity)).trans
    (Real.mul_self_sqrt hx.le).le

private theorem amp_first (D : ℕ) (x b q L : ℝ) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hbx : b ≤ x) (hq : L^(minorK D) ≤ q) :
    b * q^(-(1/2:ℝ)) ≤ x/L^(D+5) := by
  have hl : 0 < L := by linarith
  have hb' : 0 < b := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have ht : L^(D+5) ≤ sqrt q := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hL (by unfold minorK; omega)).trans hq
  rw [rpow_neg hq'.le, ← sqrt_eq_rpow, ← div_eq_mul_inv]
  exact div_le_div₀ (hb'.le.trans hbx) hbx (by positivity) ht

private theorem amp_collect (D : ℕ) (x b q : ℝ) (hL : 30002 ≤ log x)
    (hb : 2 ≤ b) (hbx : b ≤ x) (hq : (log x)^(minorK D) ≤ q)
    (hxq : q*(log x)^(minorK D) ≤ x) :
    10000 * (b * q^(-(1/2:ℝ)) + b^(4/5:ℝ) + b^(1/2:ℝ) * q^(1/2:ℝ)) * log b ^ 4 +
       2 * sqrt b * log b ≤ x/(log x)^D := by
  let L := log x
  let W := x/L^(D+5)
  have hl : 1 ≤ L := by unfold L; linarith
  have hl' : 0 < L := by linarith
  have hb' : 1 ≤ b := by linarith
  have hx : 0 < x := by linarith
  have hw : 0 < W := by unfold W; positivity
  have h₁ := amp_first D x b q L hl hb hbx hq
  have h₂ := amp_middle D x b q L hl hb hbx hq hxq
  have h₃ := amp_third D x b q L hl hb hbx hq hxq
  have hs : sqrt b ≤ W := by
    rw [sqrt_eq_rpow]
    exact (rpow_le_rpow_of_exponent_le hb' (by norm_num)).trans h₂
  have hlog : log b ≤ L := log_le_log (by linarith) hbx
  have hpos : 0 ≤ log b := log_nonneg hb'
  have hpow : log b ≤ L^4 := hlog.trans (le_self_pow₀ hl (by decide))
  calc
    _ ≤ 10000 * (W+W+W) * L^4 + 2 * W * L^4 := by
      gcongr
    _ = 30002 * (W * L^4) := by ring
    _ ≤ L * (W * L^4) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = x/(log x)^D := by
      change L * (x/L^(D+5) * L^4) = x/L^D
      rw [pow_add]
      field_simp

theorem minor_theta (D : ℕ) : ∀ᶠ X : ℕ in Filter.atTop,
    ∀ α : ℝ, minor X (minorK D) α → ∀ b : ℕ, X/4-1 ≤ b → b ≤ X →
      ‖arcSum α theta 0 b‖ ≤ save X D := by
  filter_upwards [eventually_ge_atTop 12,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 30002)] with X hX hL
  rintro α ⟨q,ha,hq,hxq⟩ b hbl hbu
  have hb : 2 ≤ (b:ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
  exact (amp_vinogradov α b q hb ha).trans
    (amp_collect D X b q hL hb (Nat.cast_le.mpr hbu) hq hxq)

end PF
end

-- ArcSemi
noncomputable section
namespace PF
open scoped Classical
open Filter

private lemma semi_expand (α : ℝ) (X b : ℕ) :
    arcSum α (semi X) 0 b = ∑ p ∈ Finset.Ioc (cut X - 1) (X / cut X),
      (if p.Prime then (1:ℂ) else 0) *
      ∑ r ∈ Finset.Ioc (cut X - 1) (b/p), (theta r : ℂ) * phase α (p*r) := by
  have hcut := cut_pos X
  have hi : Finset.Icc (cut X) (X / cut X) = Finset.Ioc (cut X - 1) (X / cut X) := by
    ext p
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp only [arcSum, semi, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm, outer, hi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, ite_eq_left hp, one_mul]
    exact fiber_sum hp.pos (phase α)
  · simp [hp]

private lemma semi_dyadic {M U : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (f : ℕ → ℂ)
    (h : ∀ m r : ℕ, M ≤ m → m ≤ U → r ≤ 2*m → ‖∑ p ∈ Finset.Ioc m r, f p‖ ≤ δ)
    (j : ℕ) (hu : U ≤ 2^j * M) :
    ‖∑ p ∈ Finset.Ioc M U, f p‖ ≤ (j:ℝ)*δ := by
  induction j generalizing U with
  | zero =>
    have hU : U ≤ M := by simpa using hu
    simp [Finset.Ioc_eq_empty_of_le hU]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases hU : U ≤ 2^j * M
    · exact (ih h hU).trans (le_add_of_nonneg_right hδ)
    have hM : M ≤ 2^j * M := by
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hN : 2^j * M ≤ U := le_of_not_ge hU
    have ht : U ≤ 2 * (2^j * M) := by simpa only [pow_succ', mul_assoc] using hu
    rw [← Finset.sum_Ioc_consecutive f hM hN]
    exact (norm_add_le _ _).trans (add_le_add
      (ih (fun m r h₁ h₂ => h m r h₁ (h₂.trans hN)) le_rfl) (h _ _ hM hN ht))

private lemma semi_log {X : ℕ} (hx : 0 < X) (hl : 4 ≤ Real.log X) :
    ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ (Real.log X)^5 := by
  have hh : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hlog
  have hc : ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ 3*Real.log X := by
    rw [Nat.cast_add, Nat.cast_one]
    have hhalf : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Nat.log 2 X)), hl, hlog]
  have h₁ : 1 ≤ Real.log X := by linarith only [hl]
  have hr : (3:ℝ) ≤ (Real.log X)^4 :=
    (show (3:ℝ) ≤ Real.log X by linarith only [hl]).trans (le_self_pow₀ h₁ (by decide))
  rw [pow_succ]
  exact hc.trans (mul_le_mul_of_nonneg_right hr (by linarith only [hl]))

private lemma semi_all {X D : ℕ} (hx : 0 < X) (hl : 4 ≤ Real.log X)
    (f : ℕ → ℂ)
    (h : ∀ m r : ℕ, cut X - 1 ≤ m → m ≤ X / cut X → r ≤ 2*m →
      ‖∑ p ∈ Finset.Ioc m r, f p‖ ≤ save X (D+5)) :
    ‖∑ p ∈ Finset.Ioc (cut X - 1) (X / cut X), f p‖ ≤ save X D := by
  have hlog : 0 < Real.log X := by linarith only [hl]
  have hδ : 0 ≤ save X (D+5) := by unfold save; positivity
  have hm : 0 < cut X - 1 := by
    have h₁ : 1 ≤ Nat.nthRoot 3 X :=
      (Nat.le_nthRoot_iff (by decide)).mpr (by simpa)
    unfold cut
    omega
  have hu : X / cut X ≤ 2^(Nat.log 2 X + 1) * (cut X - 1) :=
    (Nat.div_le_self _ _).trans (((Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le).trans
      (Nat.le_mul_of_pos_right _ hm))
  refine (semi_dyadic hδ f h (Nat.log 2 X + 1) hu).trans ?_
  refine (mul_le_mul_of_nonneg_right (semi_log hx hl) hδ).trans_eq ?_
  rw [save, save, pow_add]
  field_simp

theorem minor_semi (D : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ (α : ℝ),
    minor X (minorK D) α → ∀ b : ℕ, b ≤ X → ‖arcSum α (semi X) 0 b‖ ≤ save X D := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [arc_bilin D, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop 4)] with X h hx hl
  intro α hm b hb
  rw [semi_expand]
  apply semi_all hx hl
  exact fun m r h₁ h₂ h₃ => h α hm m r b h₁ h₂ h₃ hb

end PF
end

-- ArcMinor
noncomputable section
namespace PF
open Filter

private theorem arc_short {α : ℝ} {f : ℕ → ℝ} {a b : ℕ} {B : ℝ}
    (hab : a ≤ b) (ha : ‖arcSum α f 0 a‖ ≤ B) (hb : ‖arcSum α f 0 b‖ ≤ B) :
    ‖arcSum α f a b‖ ≤ 2 * B := by
  have heq : arcSum α f a b = arcSum α f 0 b - arcSum α f 0 a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab
  rw [heq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hb ha)

private theorem arc_minor_cost {X : ℕ} (hL : 6 ≤ Real.log X) (D : ℕ) :
    2 * save X (D+5) * ((Real.log X)^2 + (Real.log X)^2) + 2 * save X (D+5) ≤
      save X D := by
  have hpos : 0 < Real.log X := by linarith
  have hs : 0 ≤ save X (D+5) := by unfold save; positivity
  have hl : 1 ≤ Real.log X := by linarith
  have h₂ : 1 ≤ (Real.log X)^2 := one_le_pow₀ hl
  have h₃ : 6 ≤ (Real.log X)^3 := hL.trans (le_self_pow₀ hl (by decide))
  calc
    _ ≤ 6 * ((Real.log X)^2 * save X (D+5)) := by
      linarith only [mul_le_mul_of_nonneg_right h₂ hs]
    _ ≤ (Real.log X)^3 * ((Real.log X)^2 * save X (D+5)) :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [save, save, pow_add]; field_simp

private theorem arc_minor_at {X D : ℕ} {α : ℝ}
    (hL : 6 ≤ Real.log X) (hw : ∀ x : ℕ, coeffB X x ≤ (Real.log X)^2)
    (ht : ∀ b : ℕ, X/4-1 ≤ b → b ≤ X → ‖arcSum α theta 0 b‖ ≤ save X (D+5))
    (hs : ∀ b : ℕ, b ≤ X → ‖arcSum α (semi X) 0 b‖ ≤ save X (D+5))
    (a b : ℕ) (hab : span X a b) : ‖arcSum α (num X) a b‖ ≤ save X D := by
  obtain ⟨ha,hab,hb⟩ := hab
  let s := fun x => (theta x : ℂ) * phase α x
  have hp : ∀ t, a ≤ t → t ≤ b → ‖∑ x ∈ Finset.Ioc a t, s x‖ ≤ 2 * save X (D+5) :=
    fun t hat htb => arc_short hat (ht a ha (hab.trans hb)) (ht t (ha.trans hat) (htb.trans hb))
  have hmain := arc_mono s (coeffB X) hab hp
    (fun x _ => ⟨coeff_nonneg X x, hw x⟩) (Or.inl ((coeff_mono X).monotoneOn _))
  have hsemi := arc_short hab (hs a (hab.trans hb)) (hs b hb)
  have heq : arcSum α (num X) a b =
      (∑ x ∈ Finset.Ioc a b, s x * (coeffB X x : ℂ)) - arcSum α (semi X) a b := by
    rw [arcSum, arcSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold s num
    push_cast
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hmain hsemi).trans (arc_minor_cost hL D))

private theorem arc_minor_cond (D : ℕ)
    (ht : ∀ᶠ X : ℕ in atTop, ∀ α : ℝ, minor X (minorK (D+5)) α →
      ∀ t : ℕ, X/4-1 ≤ t → t ≤ X → ‖arcSum α theta 0 t‖ ≤ save X (D+5))
    (hs : ∀ᶠ X : ℕ in atTop, ∀ α : ℝ, minor X (minorK (D+5)) α →
      ∀ t : ℕ, t ≤ X → ‖arcSum α (semi X) 0 t‖ ≤ save X (D+5)) :
    ∀ᶠ X : ℕ in atTop, ∀ α : ℝ, minor X (minorK (D+5)) α →
      ∀ a b : ℕ, span X a b → ‖arcSum α (num X) a b‖ ≤ save X D := by
  filter_upwards [ht, hs, coeff_bound,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 6)] with X h₁ h₂ h₃ h₄ α hα
  exact arc_minor_at h₄ h₃ (h₁ α hα) (h₂ α hα)

theorem minor_arc (D : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ α : ℝ,
    minor X (minorK (D+5)) α → ∀ a b : ℕ, span X a b →
      ‖arcSum α (num X) a b‖ ≤ save X D :=
  arc_minor_cond D (minor_theta (D+5)) (minor_semi (D+5))

end PF
end
