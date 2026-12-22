import Mathlib
import Conjectures.Goldbach.RoughMixedMarkedForm
import Conjectures.Goldbach.RoughUniformSelbergDenominator

/- Use the mixed diagonal identity from RoughMixedMarkedForm (cediric)
   and the denominator estimate of RoughUniformSelbergDenominator
   (carl-joseph-lee). Integrate the uniform interval estimates to obtain
   the two moments needed for the affine weights. -/

section
noncomputable section
namespace Tilt
open Finset
def μ (d : ℕ) : ℝ := ArithmeticFunction.moebius d
def u (R d : ℕ) := Real.log (d:ℝ) / Real.log R
def c (N R : ℕ) (b : ℝ) (d : ℕ) := μ d * d.totient *
      ∑ k ∈ (Mix.D N R).filter (fun k => d ∣ k), (Mix.ψ k)⁻¹ * (1+b-2*b*u R k)
def M (N R T : ℕ) (a b : ℝ) :=
      ∑ d ∈ Mix.D N R, ∑ e ∈ Mix.D N T, c N R a d * c N T b e /
        ((Nat.lcm d e).totient : ℝ)
end Tilt
end
end

section
noncomputable section
namespace Tilt
namespace Prefix
open Finset Real Filter
open DenEuler (S B)
open scoped Classical

-- The factorisation by k=d*j follows cediric's SelTr.factorSum
-- in RoughSelbergWeightTransfer (d3b1039a4). Here the remaining coprimality
-- with d is included in the base of the new denominator.
lemma factor {M d : ℕ} (R : ℕ) (hd : 0 < d) (hs : Squarefree d) (hc : d.Coprime M) :
    (∑ k ∈ (Mix.D M R).filter (fun k => d ∣ k), (Mix.ψ k)⁻¹) =
      (Mix.ψ d)⁻¹ * Mix.Z (M*d) (R/d) := by
  rw [Mix.Z, mul_sum]
  symm
  refine sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Mix.D, mem_filter, mem_Icc, Nat.coprime_mul_iff_right] at hj ⊢
    obtain ⟨⟨hj, hjR⟩, hsj, hcj, hcjd⟩ := hj
    refine ⟨⟨⟨Nat.mul_pos hd hj, ?_⟩, Nat.squarefree_mul_iff.mpr
      ⟨hcjd.symm, hs, hsj⟩, Nat.coprime_mul_iff_left.mpr ⟨hc, hcj⟩⟩, dvd_mul_right d j⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hjR
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd hij
  · intro k hk
    simp only [Mix.D, mem_filter, mem_Icc] at hk
    obtain ⟨⟨⟨hk, hkR⟩, hsk, hck⟩, ⟨j, rfl⟩⟩ := hk
    refine ⟨j, ?_, rfl⟩
    simp only [Mix.D, mem_filter, mem_Icc, Nat.coprime_mul_iff_right]
    obtain ⟨hdj, _, hsj⟩ := Nat.squarefree_mul_iff.mp hsk
    refine ⟨⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])⟩,
      hsj, (Nat.coprime_mul_iff_left.mp hck).2, hdj.symm⟩
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at hk)
  · intro j hj
    have hcop := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hj).2.2).2.symm
    rw [Mix.ψ, Mix.ψ, Mix.ψ, hcop.primeFactors_mul, prod_union hcop.disjoint_primeFactors, mul_inv]

lemma sing_mul {M d : ℕ} (he : Even M) (hs : Squarefree d) (hc : d.Coprime M) :
    DenEuler.S (M*d) = DenEuler.S M * ((d.totient : ℝ) * (Mix.ψ d)⁻¹) := by
  have he' : d.primeFactors.filter (fun p ↦ 2 < p) = d.primeFactors := by
    refine filter_true_of_mem fun p hp ↦ ?_
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpn : p ≠ 2 := by
      intro heq
      subst p
      have h2 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp he)
      rw [hc.gcd_eq_one] at h2
      exact absurd h2 (by decide)
    omega
  have hprod : (d.totient : ℝ) * (Mix.ψ d)⁻¹ =
      ∏ p ∈ d.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, Nat.cast_prod,
      Mix.ψ, ← prod_inv_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp), Nat.cast_one, div_eq_mul_inv]
  rw [hprod, DenEuler.S, DenEuler.S, hc.symm.primeFactors_mul, filter_union,
    prod_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hc.symm.disjoint_primeFactors),
    he', ← mul_assoc]

lemma floor_log {x : ℝ} (hx : 0 < x) : |log (⌊x⌋₊ : ℝ) - max (log x) 0| ≤ 1 := by
  rcases le_or_gt 1 x with h|h
  · have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr h : 1 ≤ ⌊x⌋₊)
    have hp : (0:ℝ) < ⌊x⌋₊ := zero_lt_one.trans_le h1
    have hi : log (⌊x⌋₊ : ℝ) ≤ log x := Real.log_le_log hp (Nat.floor_le hx.le)
    have hj := Real.log_le_log hx (show x ≤ 2 * (⌊x⌋₊:ℝ) by linarith [Nat.lt_floor_add_one x])
    rw [Real.log_mul (by norm_num) hp.ne'] at hj
    rw [max_eq_left (log_nonneg h), abs_le]
    constructor <;> linarith [Real.log_two_lt_d9]
  · rw [Nat.floor_eq_zero.mpr h, Nat.cast_zero, log_zero, max_eq_right (log_nonpos hx.le h.le)]
    norm_num

lemma sing_pos (n : ℕ) : 0 < S n := by
  have hi : S n = DenEuler.c * DenEuler.corr n := by
    rw [DenEuler.S, DenEuler.corr]
    ring
  rw [hi]
  exact mul_pos DenEuler.Cfac_prod.2 (DenEuler.corr_pos n)

lemma B_bound {N M : ℕ} (hN : 4 ≤ N) (hl : 1 ≤ (log N)) (h : N ≤ M) (h' : M ≤ N^3) :
    DenEuler.B M ≤ 3 * B N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hLM : (log N) ≤ log M := log_le_log hN0 (by exact_mod_cast h)
  have htop := log_le_log hM0 (show (M:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast h')
  rw [log_pow, Nat.cast_ofNat] at htop
  have hbb := log_le_log (zero_lt_one.trans_le (hl.trans hLM)) htop
  rw [Real.log_mul (by norm_num) (show 0 < log N from zero_lt_one.trans_le hl).ne'] at hbb
  unfold DenEuler.B
  have hnn : 0 ≤ log (log N) := Real.log_nonneg hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

lemma numerator {N M T : ℕ} {c : ℝ} (hc : 0 < c)
    (hN : 4 ≤ N) (hl : 1 ≤ (log N)) (h : N ≤ M) (h' : M ≤ N^3) (ht : T ≤ M)
    (hs : DenEuler.S M ≤ c * DenEuler.B M)
    (hz : ∀ T : ℕ, 1 ≤ T → T ≤ M →
      |DenEuler.Z M T - log T / DenEuler.S M| ≤ c * DenEuler.B M ^ 2) :
    |S M * Mix.Z M T - log T| ≤ 27 * c^2 * B N ^ 3 := by
  have ha : 1 ≤ B N := le_add_of_nonneg_right (log_nonneg hl)
  have ha0 := zero_le_one.trans ha
  have hs0 := sing_pos M
  have hb := B_bound hN hl h h'
  have hb0 : 0 ≤ DenEuler.B M := by
    exact nonneg_of_mul_nonneg_right (hs0.le.trans hs) hc
  rcases T.eq_zero_or_pos with rfl|ht0
  · simp only [Mix.Z, Mix.D, Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),
      filter_empty, sum_empty, mul_zero, Nat.cast_zero, Real.log_zero, sub_zero, abs_zero]
    positivity
  calc
    _ = S M * |DenEuler.Z M T - log T / DenEuler.S M| := by
      conv_rhs => rw [← abs_of_pos hs0, ← abs_mul]
      rw [mul_sub, abs_of_pos hs0]
      change |S M * Mix.Z M T - log T| = |S M * Mix.Z M T - S M * (log T / S M)|
      rw [mul_div_cancel₀ _ hs0.ne']
    _ ≤ c * DenEuler.B M * (c * DenEuler.B M ^ 2) :=
      mul_le_mul hs (hz T ht0 ht) (by positivity) (by positivity)
    _ ≤ c * (3 * B N) * (c * (3 * B N)^2) := by gcongr
    _ = _ := by ring

end Prefix
end Tilt
end
end

section
noncomputable section
namespace Tilt
open Finset Real Filter Prefix
open scoped Classical

lemma logp {R : ℕ} (hR : 2 ≤ R) : 0 < Real.log R :=
  Real.log_pos (by exact_mod_cast (show 1 < R by omega))

private lemma trun {R : ℕ} {t : ℝ} (hR : 2 ≤ R) (ht : t ≤ 1) :
    ⌊exp (t * log R)⌋₊ ≤ R := by
  apply Nat.floor_le_of_le
  rw [← Real.le_log_iff_exp_le (show 0 < (R:ℝ) by positivity)]
  exact mul_le_of_le_one_left (logp hR).le ht

private lemma split_sum {N R d : ℕ} {t : ℝ} (he : Even N) (hR : 2 ≤ R)
    (hd : d ∈ Mix.D N R) (ht : t ≤ 1) :
    (∑ k ∈ (Mix.D N R).filter (fun k => d ∣ k),
      if u R k ≤ t then DenEuler.S N * (d.totient : ℝ) * (Mix.ψ k)⁻¹ else 0) =
      DenEuler.S (N*d) * Mix.Z (N*d) (⌊exp (t * log R)⌋₊/d) := by
  obtain ⟨hdR,hs,hc⟩ := mem_filter.mp hd
  have hd₀ := (mem_Icc.mp hdR).1
  have hh : ((Mix.D N R).filter (fun k => d ∣ k)).filter (fun k => u R k ≤ t) =
      (Mix.D N ⌊exp (t * log R)⌋₊).filter (fun k => d ∣ k) := by
    ext k
    simp only [Mix.D,mem_filter,mem_Icc]
    by_cases hk : 1 ≤ k
    · have h : u R k ≤ t ↔ k ≤ ⌊exp (t * log R)⌋₊ := by
        rw [u,div_le_iff₀ (logp hR),Nat.le_floor_iff (exp_pos _).le,
          Real.log_le_iff_le_exp (show 0 < (k:ℝ) by positivity)]
      rw [h]
      exact ⟨fun h' => ⟨⟨⟨hk,h'.2⟩,h'.1.1.2⟩,h'.1.2⟩, fun h' =>
        ⟨⟨⟨⟨hk,h'.1.1.2.trans (trun hR ht)⟩,h'.1.2⟩,h'.2⟩,h'.1.1.2⟩⟩
    simp [hk]
  rw [← sum_filter,hh,← mul_sum,factor _ hd₀ hs hc,sing_mul he hs hc]
  ring

private lemma log_cut {R d : ℕ} {t : ℝ} (hR : 2 ≤ R) (hd : 1 ≤ d) :
    |log (↑(⌊exp (t * log R)⌋₊/d:ℕ):ℝ) - log R * max (t-u R d) 0| ≤ 1 := by
  have hd' : (0:ℝ) < d := by positivity
  rw [← Nat.floor_div_natCast,
    mul_max_of_nonneg _ _ (logp hR).le,mul_zero,mul_sub,u,mul_div_cancel₀ _ (logp hR).ne']
  have h := floor_log (show 0 < exp (t*log R) / d by positivity)
  rw [mul_comm (log R) t]
  rwa [Real.log_div (exp_pos _).ne' hd'.ne',Real.log_exp] at h

theorem sum_prefix : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ N R : ℕ,
    n₀ ≤ N → Even N → 2 ≤ R → R ≤ N → ∀ d ∈ Mix.D N R, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |(∑ k ∈ (Mix.D N R).filter (fun k => d ∣ k),
      if u R k ≤ t then DenEuler.S N * (d.totient : ℝ) * (Mix.ψ k)⁻¹ else 0) -
      Real.log R * max (t-u R d) 0| ≤ C * DenEuler.B N ^ 3 := by
  obtain ⟨C,hC,M,hM⟩ := DenEuler.result
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (hl.eventually_ge_atTop 1)
  refine ⟨27*C^2+1,by positivity,max (max 4 M) n₁,?_⟩
  intro N R hn he hR hRN d hd t _ ht
  obtain ⟨hmax,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hN,hMN⟩ := max_le_iff.mp hmax
  obtain ⟨hd1,hdr⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hnd := Nat.le_mul_of_pos_right N hd1
  have hdn : N*d ≤ N^3 := by
    have hsq : N*d ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (hdr.trans hRN)
    exact hsq.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨hs,hz⟩ := hM (N*d) (hMN.trans hnd) (he.mul_right d)
  have hb : 1 ≤ DenEuler.B N := le_add_of_nonneg_right (Real.log_nonneg (hn₁ _ hn'))
  have htr : ⌊exp (t * log R)⌋₊ / d ≤ N*d :=
    (Nat.div_le_self _ _).trans ((trun hR ht).trans (hRN.trans hnd))
  rw [split_sum he hR hd ht]
  refine (abs_sub_le _ (log (↑(⌊exp (t * log R)⌋₊ / d : ℕ):ℝ)) _).trans ?_
  refine (add_le_add (numerator hC hN (hn₁ _ hn') hnd hdn htr hs hz) (log_cut hR hd1)).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (one_le_pow₀ hb)

end Tilt
end
end

section
noncomputable section
namespace Tilt
open Finset Real
open scoped Classical

lemma u_range {N R d : ℕ} (hR : 2 ≤ R) (hd : d ∈ Mix.D N R) :
    0 ≤ u R d ∧ u R d ≤ 1 ∧ ∀ i ∈ (Mix.D N R).filter (fun k => d ∣ k),
      u R d ≤ u R i ∧ u R i ≤ 1 := by
  obtain ⟨hd₀,hdR⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hpos : (0:ℝ) < d := by positivity
  have hrl := logp hR
  refine ⟨div_nonneg (log_natCast_nonneg _) hrl.le,
    (div_le_one hrl).mpr (log_le_log hpos (by exact_mod_cast hdR)),?_⟩
  intro i hi
  obtain ⟨hi,hdi⟩ := mem_filter.mp hi
  obtain ⟨hi₀,hiR⟩ := mem_Icc.mp (mem_filter.mp hi).1
  have hdi' := Nat.le_of_dvd hi₀ hdi
  exact ⟨div_le_div_of_nonneg_right (log_le_log hpos (by exact_mod_cast hdi')) hrl.le,
    (div_le_one hrl).mpr (log_le_log (by positivity) (by exact_mod_cast hiR))⟩

lemma single_bound {N R d : ℕ} (a E : ℝ) (hd : d ∈ Mix.D N R)
    (ha : |a| ≤ 1) (hE : 0 ≤ E)
    (h₀ : |(∑ i ∈ (Mix.D N R).filter (fun k => d ∣ k),
      DenEuler.S N * (d.totient : ℝ) * (Mix.ψ i)⁻¹) - Real.log R * (1-u R d)| ≤ E)
    (h₁ : |(∑ i ∈ (Mix.D N R).filter (fun k => d ∣ k),
      DenEuler.S N * (d.totient : ℝ) * (Mix.ψ i)⁻¹ * u R i) -
      Real.log R * (1-(u R d)^2)/2| ≤ 2*E) :
    |DenEuler.S N * c N R a d - μ d * Real.log R * (1 - u R d) * (1 - a*u R d)| ≤ 32*E := by
  let I := (Mix.D N R).filter (fun k => d ∣ k)
  let w := fun i : ℕ => DenEuler.S N * (d.totient : ℝ) * (Mix.ψ i)⁻¹
  have hμ : |μ d| = 1 := by
    unfold μ
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (mem_filter.mp hd).2.1
  have hsum : DenEuler.S N * c N R a d =
      μ d * ((1+a) * (∑ i ∈ I, w i) - 2*a * (∑ i ∈ I, w i * u R i)) := by
    simp only [c,I,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold w
    ring
  rw [hsum,show μ d * ((1+a) * (∑ i ∈ I, w i) - 2*a * (∑ i ∈ I, w i * u R i)) -
      μ d * Real.log R * (1-u R d) * (1-a*u R d) = μ d *
      ((1+a) * ((∑ i ∈ I, w i) - Real.log R * (1-u R d)) -
      2*a * ((∑ i ∈ I, w i * u R i) - Real.log R * (1-(u R d)^2)/2)) by ring,
    abs_mul,hμ,one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (2*a)]
  have h₂ : |1+a| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h₃ : |2*a| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  exact (add_le_add (mul_le_mul h₂ h₀ (abs_nonneg _) (by norm_num))
    (mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num))).trans (by linarith)

end Tilt
end
end

section
noncomputable section
namespace Tilt
open Finset MeasureTheory

-- Step integration adapted from our RoughRealArcLogConvolutionExpansion.
namespace Moment
private def dp (j : ℕ) (x : ℝ) := (j:ℝ)*x^(j-1)

private lemma pow_area (j : ℕ) (a b : ℝ) :
    (∫ x in a..b, dp j x) = b^j - a^j := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_pow j x)
    (by unfold dp; exact Continuous.intervalIntegrable (by fun_prop) ..)

private lemma pow_step (j : ℕ) {a b u : ℝ} (hab : a ≤ b) (hau : a ≤ u) :
    (∫ x in a..b, if u ≤ x then dp j x else 0) =
      if u ≤ b then b^j - u^j else 0 := by
  have e : (fun x => if u ≤ x then dp j x else 0) = (Set.Ici u).indicator (dp j) := by
    ext x
    simp [Set.indicator]
  have h : Set.Icc a b ∩ Set.Ici u = Set.Icc u b := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun ⟨⟨_,h⟩,h'⟩ => ⟨h',h⟩,fun ⟨h,h'⟩ => ⟨⟨hau.trans h,h'⟩,h⟩⟩
  rw [e, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, h]
  split_ifs with hub
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hub, pow_area]
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hub), setIntegral_empty]

private lemma step_int (w u v : ℝ) (hv : v ≤ 1) (j : ℕ) :
    IntervalIntegrable (fun t => (if u ≤ t then w else 0) * dp j t) volume v 1 := by
  apply IntervalIntegrable.mul_continuousOn
  · have h : (fun t : ℝ => if u ≤ t then w else 0) =
        (Set.Ici u).indicator (fun _ => w) := by
      funext t
      simp [Set.indicator]
    rw [h, intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mp
      intervalIntegrable_const).indicator measurableSet_Ici
  · unfold dp
    fun_prop

private lemma model (L v : ℝ) (j : ℕ) :
    L*(1-v^(j+1))/((j:ℝ)+1) =
      L*(1-v) - ∫ t in v..1, L*(t-v) * dp j t := by
  have h : ∀ x ∈ Set.uIcc v 1, HasDerivAt (fun t => L*(t-v)) L x := by
    intro x _
    simpa using (((hasDerivAt_id' x).sub_const v).const_mul L)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => L) (v := fun x => x^j) (v' := dp j)
    h (fun x _ => hasDerivAt_pow j x) intervalIntegrable_const
    (Continuous.intervalIntegrable (by unfold dp; fun_prop) ..)
  rw [hi, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, sub_self, mul_zero, zero_mul, mul_one, sub_zero, sub_sub_cancel]
  ring

private lemma calc_moment (I : Finset ℕ) (x w : ℕ → ℝ) (v L E : ℝ) (j : ℕ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hE : 0 ≤ E)
    (hx : ∀ i ∈ I, v ≤ x i ∧ x i ≤ 1)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(∑ i ∈ I, if x i ≤ t then w i else 0) - L * max (t-v) 0| ≤ E)
    (h₀ : |(∑ i ∈ I, w i) - L*(1-v)| ≤ E) :
    |(∑ i ∈ I, w i * (x i)^j) - L*(1-v^(j+1))/((j:ℝ)+1)| ≤ 2*E := by
  let p := fun t : ℝ => ∑ i ∈ I, if x i ≤ t then w i else 0
  have hi : IntervalIntegrable (fun t => p t * dp j t) volume v 1 := by
    unfold p
    simp_rw [sum_mul]
    convert IntervalIntegrable.sum I (fun i _ => step_int (w i) (x i) v hv' j) using 1
    funext t
    exact (Finset.sum_apply t I (fun i u => (if x i ≤ u then w i else 0) * dp j u)).symm
  have hs : (∑ i ∈ I, w i * (x i)^j) = (∑ i ∈ I, w i) -
      ∫ t in v..1, p t * dp j t := by
    unfold p
    simp_rw [sum_mul]
    rw [intervalIntegral.integral_finsetSum, ← sum_sub_distrib]
    · refine sum_congr rfl fun i h => ?_
      have h' (t : ℝ) : (if x i ≤ t then w i else 0) * dp j t =
          w i * (if x i ≤ t then dp j t else 0) := by
        simp only [ite_mul, mul_ite, zero_mul, mul_zero]
      simp_rw [h']
      rw [intervalIntegral.integral_const_mul, pow_step j hv' (hx i h).1,
        ite_eq_left (hx i h).2, one_pow]
      ring
    · exact fun i _ => step_int (w i) (x i) v hv' j
  have hh : |∫ t in v..1, (p t - L*(t-v)) * dp j t| ≤ E := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t => E * dp j t) hv' ?_ (Continuous.intervalIntegrable
        (by unfold dp; fun_prop) ..)).trans ?_
    · filter_upwards with t ht
      have h0 := hv.trans ht.1.le
      have hd : 0 ≤ dp j t := by unfold dp; positivity
      have h := hp t h0 ht.2
      rw [max_eq_left (sub_nonneg.mpr ht.1.le)] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right h hd
    · rw [intervalIntegral.integral_const_mul, pow_area, one_pow]
      exact mul_le_of_le_one_right hE (sub_le_self _ (pow_nonneg hv _))
  simp_rw [sub_mul] at hh
  rw [intervalIntegral.integral_sub hi (Continuous.intervalIntegrable
    (by unfold dp; fun_prop) ..)] at hh
  rw [hs,model,sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h₀ hh)

end Moment

theorem moments (I : Finset ℕ) (x w : ℕ → ℝ) (v L E : ℝ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (_hL : 0 < L) (hE : 0 ≤ E)
    (hx : ∀ i ∈ I, v ≤ x i ∧ x i ≤ 1)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(∑ i ∈ I, if x i ≤ t then w i else 0) - L * max (t-v) 0| ≤ E) :
    |(∑ i ∈ I, w i) - L*(1-v)| ≤ E ∧
    |(∑ i ∈ I, w i * x i) - L*(1-v^2)/2| ≤ 2*E ∧
    |(∑ i ∈ I, w i * (x i)^2) - L*(1-v^3)/3| ≤ 3*E := by
  have h₀ := hp 1 zero_le_one le_rfl
  rw [max_eq_left (sub_nonneg.mpr hv')] at h₀
  rw [sum_congr (s₂ := I) (g := w) rfl (fun i hi => ite_eq_left (hx i hi).2)] at h₀
  have h := fun j => Moment.calc_moment I x w v L E j hv hv' hE hx hp h₀
  refine ⟨h₀, ?_, ?_⟩
  · simpa [one_add_one_eq_two] using h 1
  · have h₂ := h 2
    norm_num at h₂
    exact h₂.trans (by linarith)

end Tilt
end
end

section
noncomputable section
namespace Tilt
open Finset
open Mix (D ψ K)

-- Weighted adaptation of cediric’s Mix.geoExpand, Mix.expand and Mix.first from
-- Conjectures.Goldbach.RoughMixedMarkedForm.
private lemma geo_tilt (N r : ℕ) (b : ℝ) (F : ℕ → ℝ) :
    (∑ d ∈ D N r, c N r b d * F d) =
    ∑ i ∈ D N r, (ψ i)⁻¹ * (1+b-2*b*u r i) *
      ∑ d ∈ i.divisors, Mix.a d * F d := by
  unfold c
  simp only [mul_sum, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hmem, hs, hc⟩ := mem_filter.mp hi
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hmem
  have eq : (D N r).filter (fun d => d ∣ i) = i.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hlo⟩, fun h => ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hlo,(Nat.le_of_dvd hlo h.1).trans hhi⟩,
        hs.squarefree_of_dvd h.1,hc.of_dvd_left h.1⟩,h.1⟩⟩
  rw [← eq, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  unfold μ Mix.a
  split <;> ring

private lemma diag_tilt (N R T : ℕ) (a b : ℝ) (he : Even N) (hrt : R ≤ T) :
    M N R T a b = ∑ i ∈ D N R, (ψ i)⁻¹ * (1+a-2*a*u R i) * (1+b-2*b*u T i) := by
  let F := fun (d e : ℕ) => (1:ℝ) / ((Nat.lcm d e).totient:ℝ)
  have step : M N R T a b = ∑ d ∈ D N R,
      c N R a d * ∑ e ∈ D N T, c N T b e * F d e := by
    simp only [M, F, mul_sum, ← mul_div_assoc, mul_one]
  have ex : M N R T a b = ∑ i ∈ D N R, ∑ j ∈ D N T,
      (ψ i)⁻¹ * (1+a-2*a*u R i) * (1+b-2*b*u T j) * ((ψ j)⁻¹ * K i j 1) := by
    rw [step, geo_tilt]
    simp_rw [geo_tilt N T]
    simp only [mul_sum, div_eq_mul_inv, K, Nat.lcm_one_right]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    unfold F
    simp only [div_eq_mul_inv]
    ring
  rw [ex]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hI,hsq,hc⟩ := mem_filter.mp hi
  have hi' : i ∈ D N T := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hrt⟩,hsq,hc⟩
  rw [sum_eq_single_of_mem i hi']
  · rw [Mix.kDiag i i hsq hsq, ite_eq_left rfl,
        inv_mul_cancel₀ (Mix.psiPos N R i he hi).ne', mul_one]
  · intro j hj hne
    rw [Mix.kDiag i j hsq (mem_filter.mp hj).2.1, ite_eq_right (Ne.symm hne), mul_zero, mul_zero]

theorem mixed (N R T : ℕ) (a b E : ℝ) (he : Even N) (hR : 2 ≤ R) (hrt : R ≤ T)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hE : 0 ≤ E)
    (h₀ : |(∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹) - Real.log R| ≤ E)
    (h₁ : |(∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹ * u R i) - Real.log R / 2| ≤ 2*E)
    (h₂ : |(∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹ * (u R i)^2) - Real.log R / 3| ≤ 3*E) :
    |DenEuler.S N * M N R T a b - Real.log R * (1 + b*(1-u T R) + a*b*u T R/3)| ≤ 32*E := by
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlT : Real.log R ≤ Real.log T := Real.log_le_log
    (show (0:ℝ) < R by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast hrt)
  have hu : |u T R| ≤ 1 := by
    unfold u
    have ht := hlog.trans_le hlT
    rw [abs_of_pos (div_pos hlog ht), div_le_iff₀ ht, one_mul]
    exact hlT
  have hii (i : ℕ) : u T i = u T R * u R i := by
    unfold u
    rw [div_mul_div_comm, mul_comm (Real.log (R:ℝ)), mul_div_mul_right _ _ hlog.ne']
  let A := (1+a)*(1+b)
  let B := 2*a*(1+b)+2*b*u T R*(1+a)
  let C := 4*a*b*u T R
  have ha' : |1+a| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hb' : |1+b| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hA : |A| ≤ 4 := by
    unfold A
    rw [abs_mul]
    exact (mul_le_mul ha' hb' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hB : |B| ≤ 8 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (2:ℝ)*1*2 + 2*1*1*2 := by gcongr
      _ = _ := by norm_num
  have hC : |C| ≤ 4 := by
    unfold C
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    calc
      _ ≤ (4:ℝ)*1*1*1 := by gcongr
      _ = _ := by norm_num
  let s₀ := ∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹
  let s₁ := ∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹ * u R i
  let s₂ := ∑ i ∈ Mix.D N R, DenEuler.S N * (Mix.ψ i)⁻¹ * (u R i)^2
  have hm : DenEuler.S N * M N R T a b = A*s₀ - B*s₁ + C*s₂ := by
    rw [diag_tilt N R T a b he hrt]
    unfold s₀ s₁ s₂
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hii i]
    unfold A B C
    ring
  rw [hm]
  calc
    _ = |A*(s₀ - Real.log R) - B*(s₁ - Real.log R/2) + C*(s₂ - Real.log R/3)| := by
      congr 1
      unfold A B C
      ring
    _ ≤ |A| * |s₀ - Real.log R| + |B| * |s₁ - Real.log R/2| +
        |C| * |s₂ - Real.log R/3| := by
      simp only [← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ 4*E + 8*(2*E) + 4*(3*E) := by
      exact add_le_add (add_le_add (mul_le_mul hA h₀ (abs_nonneg _) (by norm_num))
        (mul_le_mul hB h₁ (abs_nonneg _) (by norm_num)))
        (mul_le_mul hC h₂ (abs_nonneg _) (by norm_num))
    _ = 32*E := by ring

end Tilt
end
end

section
noncomputable section
namespace Tilt
open Finset
open scoped Classical

theorem result : ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ N R T : ℕ,
    n₀ ≤ N → Even N → 2 ≤ R → R ≤ T → T ≤ N →
    ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      let E := A * (1 + Real.log (Real.log N))^3
      (∀ d ∈ Mix.D N R, |DenEuler.S N * c N R a d -
        μ d * Real.log R * (1 - u R d) * (1 - a*u R d)| ≤ E) ∧
      |DenEuler.S N * M N R T a b - Real.log R * (1 + b*(1-u T R) + a*b*u T R/3)| ≤ E := by
  obtain ⟨C,hC,n₀,hp⟩ := sum_prefix
  refine ⟨32*C,by positivity,n₀,?_⟩
  intro N R T hn he hR hrt ht a b ha hb
  let E := C * DenEuler.B N ^ 3
  have hp' := hp N R hn he hR (hrt.trans ht)
  have h1 : 1 ∈ Mix.D N R := by simp [Mix.D,show 1 ≤ R by omega]
  have hE : 0 ≤ E := (abs_nonneg _).trans (hp' 1 h1 0 le_rfl zero_le_one)
  have h (d : ℕ) (hd : d ∈ Mix.D N R) :=
    moments ((Mix.D N R).filter (fun k => d ∣ k)) (u R)
      (fun k => DenEuler.S N * (d.totient : ℝ) * (Mix.ψ k)⁻¹) (u R d) (Real.log R) E
      (u_range hR hd).1 (u_range hR hd).2.1 (logp hR) hE (u_range hR hd).2.2 (hp' d hd)
  dsimp only
  rw [mul_assoc]
  constructor
  · intro d hd
    exact single_bound a E hd ha hE (h d hd).1 (h d hd).2.1
  obtain ⟨h₀,h₁,h₂⟩ := h 1 h1
  have hu : u R 1 = 0 := by simp [u]
  simp [hu] at h₀ h₁ h₂
  exact mixed N R T a b E he hR hrt ha hb hE h₀ h₁ h₂
end Tilt
end
end

section
theorem Conjectures.Goldbach.RoughTiltedSelbergCoefficientsAndMixedRadii : (by
  classical
  exact
    let C := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)
    let D := fun N R : ℕ => (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
    let h := fun d : ℕ => (∏ p ∈ d.primeFactors, ((p:ℝ)-2))⁻¹
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let u := fun R d : ℕ => Real.log (d:ℝ) / Real.log R
    let c := fun (N R : ℕ) (b : ℝ) (d : ℕ) => μ d * d.totient *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), h k * (1+b-2*b*u R k)
    let M := fun (N R T : ℕ) (a b : ℝ) =>
      ∑ d ∈ D N R, ∑ e ∈ D N T, c N R a d * c N T b e /
        ((Nat.lcm d e).totient : ℝ)
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ N R T : ℕ,
      n₀ ≤ N → Even N → 2 ≤ R → R ≤ T → T ≤ N →
      ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      let E := A * (1 + Real.log (Real.log N))^3
      (∀ d ∈ D N R, |S N * c N R a d -
        μ d * Real.log R * (1 - u R d) * (1 - a*u R d)| ≤ E) ∧
      |S N * M N R T a b - Real.log R * (1 + b*(1-u T R) + a*b*u T R/3)| ≤ E) := by
  exact Tilt.result
end
