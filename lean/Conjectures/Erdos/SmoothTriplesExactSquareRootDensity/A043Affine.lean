import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A030Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A031Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.SingleInverse
/-! # A finite inverse criterion for arbitrary cofactor weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {U y : ℝ}

theorem log_ratio_small (hu : 0 < U) {x : ℝ} (hx : U^6 ≤ x) :
    log x / x ≤ 2/U^3 := by
  have h : 0 < x := (by positivity : 0 < U^6).trans_le hx
  have hp := sqrt_pos_of_pos h
  have hl : U^3 ≤ √x := (le_sqrt (by positivity) h.le).mpr (by linarith)
  have he : log x ≤ 2*√x := by
    have e := log_pow (√x) 2
    rw [sq_sqrt h.le,Nat.cast_ofNat] at e
    linarith [log_le_self hp.le]
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ U^3 by positivity),
    mul_le_mul_of_nonneg_left hl hp.le,sq_sqrt h.le]

theorem cost_halasz {C x : ℝ} (hC : 0 < C) (hUC : 7*C ≤ U) (hu : 2 ≤ U)
    (hx : U^6 ≤ x) :
    C * ((4*log U + 1)*exp (-(4*log U)) + log x / x) ≤ 1/U^2 := by
  have hu₀ : 0 < U := by linarith
  have h : exp (-(4*log U)) = 1/U^4 := by
    rw [exp_neg,← show exp (log U)^4 = U^4 from by rw [exp_log hu₀],← exp_nat_mul]
    norm_num
  have h₁ : (4*log U + 1)*exp (-(4*log U)) ≤ 5/U^3 := by
    rw [h]
    field_simp
    linarith [log_le_self hu₀.le]
  calc
    _ ≤ C * (5/U^3 + 2/U^3) := mul_le_mul_of_nonneg_left (add_le_add h₁ (log_ratio_small hu₀ hx)) hC.le
    _ ≤ _ := by rw [← add_div]; field_simp; linarith

/-- Inverse Halász at a flexible threshold. -/
theorem large_smooth_inverse : ∀ᶠ U : ℝ in atTop, ∀ v : ℕ, U^6 ≤ log v →
    ∀ a, CompleteDisk a → (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, a n‖ →
    ∃ t : ℝ, |t| ≤ (log v)^8 ∧ distSq a (arch t) v < 4 * log U := by
  obtain ⟨C,v₀,hC,h⟩ := complete_halasz
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (7*C),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually_ge_atTop v₀]
    with U hu hg ht
  intro v hv a ha hl
  have hf : v₀ ≤ v := (ht.trans hv).trans (log_le_self (Nat.cast_nonneg _))
  by_contra! hn
  have he := h v hf a ha (4*log U) (by have := log_nonneg (show 1 ≤ U by linarith); positivity) hn
  apply hl.not_ge
  exact he.trans (by
    convert mul_le_mul_of_nonneg_left (cost_halasz hC hg hu hv) (Nat.cast_nonneg (α:=ℝ) v) using 1 <;> ring)

theorem inverse_window (hu : 2 ≤ U) (hs : U^8 ≤ log y) :
    2*U ≤ log y ∧ U^6 ≤ log y / U - 1 := by
  have hU : 0 < U := by linarith
  have h₁ : 1 ≤ U := by linarith
  have h₂ : 1 ≤ U^6 := one_le_pow₀ h₁
  have he : U^6 + 1 ≤ U^7 := by rw [pow_succ]; nlinarith
  have hg : U^7 ≤ log y / U := (le_div_iff₀ hU).mpr (by simpa [pow_succ] using hs)
  constructor
  · exact (le_div_iff₀ hU).mp (show 2 ≤ log y / U by linarith)
  linarith

/-- A marked mean above 264/U produces a single candidate on the *full* smooth
prime range, at squared distance at most 7 log U. This holds for all sufficiently
large U independently of all the data, whether U is fixed or growing. -/
theorem single_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (log N)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,hvN,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  refine ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv))
    (log_le_log (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hvN)) 8),?_⟩
  exact (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)

end
end ShiftAffine
end

-- AffineElliott.DiffBand
/-! # Logarithmic moments of divisor coefficients and the final band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B L R : ℝ}

/-- Uniform budget for convolution tails. -/
def MassBound (f : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ N : ℕ, ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n ≤ B

theorem diff_remove_pow (hf : Phase f) (ha : 0 < a) {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    ‖diffCoeff f (a*p^i)‖ ≤ 2*‖diffCoeff f a‖ := by
  rw [diff_norm hf (Nat.mul_pos ha (pow_pos hp.pos _)),Nat.primeFactors_mul ha.ne'
    (pow_pos hp.pos _).ne',Nat.primeFactors_prime_pow hi.ne' hp,union_singleton,
    diff_norm hf ha]
  by_cases h : p ∈ a.primeFactors
  · rw [insert_eq_of_mem h]; linarith [show 0 ≤ ∏ r ∈ a.primeFactors, ‖f r-1‖ by positivity]
  rw [prod_insert h]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [hf.2 _ hp.pos,norm_one]; norm_num)

theorem diff_remove (hf : Phase f) (ha : 0 < a) (d : ℕ) :
    ‖diffCoeff f (a*d)‖ * vonMangoldt d ≤ 2*‖diffCoeff f a‖ * vonMangoldt d := by
  by_cases h : IsPrimePow d
  · obtain ⟨p,i,hp,hi,rfl⟩ := h
    exact mul_le_mul_of_nonneg_right (diff_remove_pow hf ha (Nat.prime_iff.mpr hp) hi)
      vonMangoldt_nonneg
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

theorem log_hyperbola (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n * log n =
      ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/a), F (a*d) * vonMangoldt d := by
  rw [← hyperbola N (fun a d => F (a*d) * vonMangoldt d)]
  refine sum_congr rfl fun n _ => ?_
  rw [← vonMangoldt_sum,← Nat.sum_div_divisors,mul_sum]
  exact sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem diff_total_log (hf : Phase f) (hb : MassBound f B) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖ * log n ≤ 16*B*N := by
  rw [log_hyperbola]
  calc
    _ ≤ 16 * (∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n) * N := by
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun a ha => ?_
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/a by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      have h₀ := (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
      have he := h.trans (mul_le_mul_of_nonneg_right (by linarith : log 4 + 4 ≤ 8)
        (by positivity))
      refine (sum_le_sum (fun d _ => diff_remove hf (mem_Ioc.mp ha).1 d)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
    _ ≤ _ := by gcongr; exact hb N

theorem diff_band {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B)
    (hB : 0 ≤ B) (hL : 0 < L) (hR : 0 ≤ R) (hN : 0 < N)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ L/2 ≤ log d ∧ log N - log d ≤ R) :
    ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ 2*(32*B/L)*(1+R) := by
  refine band_cost (f:=fun d => ‖diffCoeff f d‖) hN hR (by positivity)
    (fun d hd => ⟨(mem_Ioc.mp (ht d hd).1).1,(mem_Ioc.mp (ht d hd).1).2,
      (ht d hd).2.2,norm_nonneg _⟩) ?_
  intro u
  apply le_of_mul_le_mul_right _ (half_pos hL)
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T with d ≤ u, ‖diffCoeff f d‖*log d :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d (mem_filter.mp hd).1).2.1 (norm_nonneg _)
    _ ≤ ∑ d ∈ Ioc 0 u, ‖diffCoeff f d‖*log d := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d hd _ => ?_
      · obtain ⟨e,h⟩ := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (ht d e).1).1,h⟩
      · exact mul_nonneg (norm_nonneg _) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))
    _ ≤ _ := (diff_total_log hf hb u).trans_eq (by field_simp; ring)

end
end ShiftAffine
end

-- AffineElliott.DiffTail
/-! # A first moment for the low-prime convolution tail -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B z R : ℝ}

/-- Any nonnegative sum supported on powers of a fixed prime set admits this bound.
The exponent cutoff N can be very wasteful, since the next estimate is geometric. -/
theorem prime_power_majorant {F : ℕ → ℝ} (h₀ : ∀ d, 0 ≤ F d)
    (hs : ∀ d, 0 < d → F d ≠ 0 → ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, F d ≤ ∑ p ∈ primes z, ∑ i ∈ range N, F (p^(i+1)) := by
  let S := (Ioc 0 N).filter (fun d => F d ≠ 0)
  have he : ∑ d ∈ S, F d = ∑ d ∈ Ioc 0 N, F d := by
    refine sum_subset (filter_subset _ _) fun d hd h => ?_
    exact by_contra fun e => h (mem_filter.mpr ⟨hd,e⟩)
  let e (u : ℕ × ℕ) := u.1 ^ (u.2 + 1)
  have h : S ⊆ ((primes z) ×ˢ range N).image e := by
    intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
    obtain ⟨p,hp,i,rfl⟩ := hs d ha hf
    have k : i+1 < p^(i+1) := Nat.lt_pow_self (mem_filter.mp hp).2.one_lt
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_range.mpr (by dsimp; omega)⟩,rfl⟩
  rw [← he,← sum_product']
  refine (sum_le_sum_of_subset_of_nonneg h (fun d _ _ => h₀ d)).trans ?_
  exact sum_image_le_of_nonneg (fun _ _ => h₀ _)

theorem diff_prime_sum (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hz : 1 ≤ z) (ha : 0 < a) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d ≤
      ‖diffCoeff f a‖/a * (8 * log z) := by
  let F (d : ℕ) := ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d
  have h₀ (d : ℕ) : 0 ≤ F d := mul_nonneg (by positivity) vonMangoldt_nonneg
  have h₁ (d : ℕ) (hd : 0 < d) (h : F d ≠ 0) : ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d := by
    have h' : IsPrimePow d := by
      by_contra e
      exact h (by simp [F,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr e])
    obtain ⟨p,i,hp,hi,rfl⟩ := h'
    have pr := Nat.prime_iff.mpr hp
    have h₂ : diffCoeff f (a*p^i) ≠ 0 := fun e => h (by simp [F,e])
    have hh : p ∈ (a*p^i).primeFactors := Nat.mem_primeFactors.mpr
      ⟨pr,dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _,(Nat.mul_pos ha hd).ne'⟩
    have e : (p:ℝ) ≤ z := le_of_not_gt (fun e =>
      diff_support hf (Nat.mul_pos ha hd) h₂ hh (hs p pr e))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨p,(primes_mem (zero_le_one.trans hz)).mpr ⟨pr,e⟩,j,rfl⟩
  apply (prime_power_majorant h₀ h₁ N).trans
  calc
    _ ≤ 4 * (‖diffCoeff f a‖/a) * ∑ p ∈ primes z, log p / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast pr.one_le)
      calc
        _ ≤ ∑ i ∈ range N, (2 * ‖diffCoeff f a‖/a * log p) * (1/(p:ℝ)^(i+1)) := by
          refine sum_le_sum fun i _ => ?_
          unfold F
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
            ArithmeticFunction.vonMangoldt_apply_prime pr,Nat.cast_mul,Nat.cast_pow]
          exact (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (diff_remove_pow hf ha pr (Nat.succ_pos i)) (by positivity))
            hl).trans_eq (by ring)
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (geom_reciprocal pr N) (by positivity)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (log_prime_budget hz) (by positivity)).trans_eq (by ring)

theorem diff_moment (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n * log n ≤ B * (8 * log z) := by
  rw [log_hyperbola]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb N) (mul_nonneg (by norm_num) (log_nonneg hz)))
  rw [sum_mul]
  exact sum_le_sum fun a ha => diff_prime_sum hf hs hz (mem_Ioc.mp ha).1 _

theorem diff_tail {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (hr : 0 < R)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ R ≤ log d) :
    ∑ n ∈ T, ‖diffCoeff f n‖/n ≤ B * (8 * log z) / R := by
  rw [le_div_iff₀ hr,sum_mul]
  apply le_trans _ (diff_moment hf hb hz hs N)
  exact (sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d hd).2 (by positivity)).trans
    (sum_le_sum_of_subset_of_nonneg (fun d hd => (ht d hd).1) (fun d hd _ =>
      mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))))

end
end ShiftAffine
end

-- AffineElliott.PhaseFactor
/-! # Complete multiplicative phases specified on the primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {f g : ℕ → ℂ} {n p : ℕ}

theorem Phase.mul (hf : Phase f) (hg : Phase g) : Phase (fun n => f n * g n) :=
  ⟨hf.1.mul hg.1,fun n hn => by rw [norm_mul,hf.2 _ hn,hg.2 _ hn,one_mul]⟩

theorem Phase.bar (hf : Phase f) : Phase (fun n => conj (f n)) := by
  refine ⟨⟨by simp [hf.1.1],fun n hn => ?_,fun m n hm hn => ?_⟩,fun n hn => ?_⟩
  · rw [Complex.norm_conj,hf.2 _ hn]
  · simp only [hf.1.2.2 _ _ hm hn,map_mul]
  rw [Complex.norm_conj,hf.2 _ hn]

theorem Phase.cancel (hf : Phase f) (hn : 0 < n) : f n * conj (f n) = 1 := by
  simp [Complex.mul_conj',hf.2 _ hn]

theorem CompleteDisk.pow (hf : CompleteDisk f) (hn : 0 < n) (a : ℕ) :
    f (n^a) = (f n)^a := by
  induction a with
  | zero => simp [hf.1]
  | succ a ih => rw [pow_succ,hf.2.2 _ _ (pow_pos hn _) hn,ih,pow_succ]

/-- The Euler extension only uses the input function at primes. -/
def fromPrimes (f : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => f p ^ e

theorem fromPrimes_prime (f : ℕ → ℂ) (hp : p.Prime) : fromPrimes f p = f p := by
  simp [fromPrimes,Finsupp.prod,Nat.support_factorization,hp.primeFactors,hp.factorization_self]

theorem fromPrimes_mul (f : ℕ → ℂ) {m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    fromPrimes f (n*m) = fromPrimes f n * fromPrimes f m := by
  simp only [fromPrimes,Nat.factorization_mul hn.ne' hm.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p i j => pow_add _ i j)

theorem fromPrimes_phase (h : ∀ p : ℕ, p.Prime → ‖f p‖ = 1) : Phase (fromPrimes f) := by
  have he (n : ℕ) : ‖fromPrimes f n‖ = 1 := by
    rw [fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
    exact prod_eq_one fun p hp => by rw [norm_pow,h p (Nat.mem_primeFactors.mp hp).1,one_pow]
  exact ⟨⟨by simp [fromPrimes],fun n _ => (he n).le,fun _ _ => fromPrimes_mul f⟩,fun n _ => he n⟩

theorem CompleteDisk.product (hf : CompleteDisk f) (hn : 0 < n) :
    f n = fromPrimes f n := by
  rw [← arithmetic_pos f hn,mult_product (arithmetic_mult hf.disk) hn,
    fromPrimes,Finsupp.prod,Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  rw [arithmetic_pos _ (pow_pos h _),hf.pow h]

theorem CompleteDisk.agree (hf : CompleteDisk f) (hg : CompleteDisk g) (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, f p = g p) : f n = g n := by
  rw [hf.product hn,hg.product hn]
  simp only [fromPrimes,Finsupp.prod,Nat.support_factorization]
  exact prod_congr rfl fun p hp => by rw [h _ hp]

theorem arch_add (s t : ℝ) (n : ℕ) : arch (s+t) n = arch s n * arch t n := by
  simp [arch,add_mul,Complex.exp_add]

end
end ShiftAffine
end

-- AffineElliott.FullTwist
/-! # Filling in the conductor primes of a Dirichlet twist -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open DirichletCharacter
variable {n p q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

/-- Assign one to all primes dividing the level. -/
def extendedChar (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  fromPrimes fun p : ℕ => if p ∣ q then 1 else χ p

def fullTwist (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  extendedChar χ n * arch s n

theorem extendedChar_prime (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    extendedChar χ p = if p ∣ q then 1 else χ p := fromPrimes_prime _ hp

theorem char_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : n.Coprime q) :
    ‖χ n‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hn).unit

theorem extendedChar_phase [NeZero q] (χ : DirichletCharacter ℂ q) :
    Phase (extendedChar χ) := by
  refine fromPrimes_phase (fun p hp => ?_)
  split
  · exact norm_one
  · rename_i h
    exact char_unit χ (hp.coprime_iff_not_dvd.mpr h)

theorem fullTwist_phase [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) :
    Phase (fullTwist χ s) := (extendedChar_phase χ).mul (arch_phase s)

theorem extendedChar_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 0 < n)
    (hc : n.Coprime q) : extendedChar χ n = χ n := by
  have hh : CompleteDisk (fun d : ℕ => χ d) := by
    exact ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩
  refine (extendedChar_phase χ).1.agree hh hn (fun p hp => ?_)
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (extendedChar_prime χ pr).trans (ite_eq_right
    (pr.coprime_iff_not_dvd.mp (hc.of_dvd_left dvd)))

theorem fullTwist_unit [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hn : 0 < n) (hc : n.Coprime q) : fullTwist χ t n = twist χ t n := by
  rw [fullTwist,extendedChar_unit χ hn hc,twist,arch_eq hn]

theorem fullTwist_pair [NeZero q] [NeZero b] (hχ : χ.IsPrimitive)
    (ha : Aligned χ (ψ.ringHomComp (starRingEnd ℂ))) (s t : ℝ) (hn : 0 < n) :
    fullTwist χ t n * twist ψ s n = if n.Coprime b then arch (t+s) n else 0 := by
  obtain ⟨hd,he⟩ := ha.descend hχ
  by_cases h : n.Coprime b
  · have e : χ n = conj (ψ n) := (changed_value χ hd h).symm.trans (by rw [he]; rfl)
    rw [ite_eq_left h,fullTwist,extendedChar_unit χ hn (h.of_dvd_right hd),e,twist,
      ← arch_eq hn,arch_add,mul_mul_mul_comm,Complex.conj_mul',char_unit ψ h]
    simp
  · have hz := ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n b).mp h)
    simp [twist,hz,h]

end
end ShiftAffine
end

-- AffineElliott.WindowIntegral
/-! # Endpoint uniformity for the real integral over a dyadic window -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral
variable {u v X : ℝ} {I : Finset ℕ} {φ : ℝ → ℝ}

theorem IntervalPoints.inScale (hi : IntervalPoints u v I) (hu : X ≤ u) (hv : v ≤ 2*X) :
    InScale X I := by
  refine ⟨⟨?_⟩,fun n hn => ⟨hu.trans (hi.1 n hn).1,(hi.1 n hn).2.trans hv⟩⟩
  intro m hm n hn j hj
  rcases (show m ≤ j from hj.1).eq_or_lt with rfl|h
  · exact hm
  rcases (show j ≤ n from hj.2).eq_or_lt with rfl|h'
  · exact hn
  exact hi.2 j ((hi.1 m hm).1.trans_lt (Nat.cast_lt.mpr h))
    ((Nat.cast_lt.mpr h').trans_le (hi.1 n hn).2)

theorem IntervalPoints.short (hi : IntervalPoints u v I) (hu : 0 ≤ u) (he : I = ∅) :
    v ≤ u+1 := by
  by_contra! h
  have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
    (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
  simp [he] at hh

theorem IntervalPoints.edges {m n : ℕ} (hi : IntervalPoints u v (Ico m n))
    (hu : 0 ≤ u) (hn : m < n) : |u - m| ≤ 1 ∧ |v - n| ≤ 1 := by
  obtain ⟨hl,hr⟩ := hi.1 m (mem_Ico.mpr ⟨le_rfl,hn⟩)
  have h₁ : (m:ℝ) ≤ u+1 := by
    by_contra! h
    have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
      (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
    have hm : (m:ℝ) ≤ ((⌊u⌋₊+1:ℕ):ℝ) := Nat.cast_le.mpr (mem_Ico.mp hh).1
    push_cast at hm
    linarith [Nat.floor_le hu]
  have h₂ : v ≤ n := le_of_not_gt fun e => (lt_irrefl _ (mem_Ico.mp
    (hi.2 n (hl.trans_lt (Nat.cast_lt.mpr hn)) e)).2)
  have h₃ := (hi.1 (n-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h₃
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem wave_integrable (hφ : Measurable φ) (u v : ℝ) :
    IntervalIntegrable (wave φ) volume u v := by
  have h : Measurable (wave φ) := by unfold wave; fun_prop
  exact (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' h.aestronglyMeasurable
    (Eventually.of_forall fun x => (wave_norm φ x).le)

theorem wave_integral_bound (φ : ℝ → ℝ) (u v : ℝ) :
    ‖∫ x in u..v, wave φ x‖ ≤ |v-u| := by
  exact (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans_eq (by simp)

theorem cell_endpoints (hφ : Measurable φ) (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖cellIntegral φ I - ∫ x in u..v, wave φ x‖ ≤ 2 := by
  have hu' := hx.trans hu
  rcases eq_empty_or_nonempty I with h|h
  · rw [cellIntegral,h,sum_empty,zero_sub,norm_neg]
    apply (wave_integral_bound _ _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith [hi.short hu' h]
  obtain ⟨m,n,hm,rfl⟩ := (hi.inScale hu hv).endpoints h
  obtain ⟨h₁,h₂⟩ := hi.edges hu' hm
  have e : cellIntegral φ (Ico m n) = ∫ x in (m:ℝ)..n, wave φ x := by
    simpa only [cellIntegral,Nat.cast_add,Nat.cast_one] using
      sum_integral_adjacent_intervals_Ico (a:=fun i => (i:ℝ)) hm.le
        (fun _ _ => wave_integrable hφ _ _)
  rw [e,integral_interval_sub_interval_comm (wave_integrable hφ _ _)
    (wave_integrable hφ _ _) (wave_integrable hφ _ _)]
  exact (norm_sub_le _ _).trans ((add_le_add ((wave_integral_bound _ _ _).trans h₁)
    ((wave_integral_bound _ _ _).trans h₂)).trans_eq (by norm_num))

theorem count_endpoints (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) : |I.card - (v-u)| ≤ 2 := by
  have h := cell_endpoints (φ:=fun _ => 0) measurable_const hx hu hv huv hi
  simpa [cellIntegral,wave,intervalIntegral.integral_const,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub] using h

end
end ShiftAffine
end

-- AffineElliott.PeriodicError
/-! # Endpoint and periodic errors for unweighted phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {q : ℕ} {I : Finset ℕ} {w : ℕ → ℂ} {X u v : ℝ} {χ : DirichletCharacter ℂ q}

theorem periodic_sums (hq : 0 < q) (hw : Weight q w) (m n : ℕ) (h : m ≤ n) :
    ‖∑ x ∈ Ico m n, (w x - cycle q w)‖ ≤ 4*q := by
  have e (x) : w x - cycle q w = discrepancy q w (x+1) - discrepancy q w x := by
    rw [discrepancy_next,add_sub_cancel_left]
  simp_rw [e]
  rw [sum_Ico_sub _ h]
  exact (norm_sub_le _ _).trans ((add_le_add (discrepancy_bound hq hw n)
    (discrepancy_bound hq hw m)).trans_eq (by ring))

theorem periodic_count (hq : 0 < q) (hw : Weight q w) (hi : InScale X I) :
    ‖(∑ n ∈ I, w n) - (I.card:ℂ) * cycle q w‖ ≤ 4*q := by
  have he : I.card * cycle q w = ∑ _ ∈ I, cycle q w := by rw [sum_const,nsmul_eq_mul]
  rw [he,← sum_sub_distrib]
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e]
  exact periodic_sums hq hw _ _ h.le

theorem periodic_window (hq : 0 < q) (hw : Weight q w) (hx : 0 ≤ X)
    (hu : X ≤ u) (hv : v ≤ 2*X) (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖(∑ n ∈ I, w n) - ((v-u:ℝ):ℂ) * cycle q w‖ ≤ 4*q + 2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (I.card * cycle q w) _).trans
    (add_le_add (periodic_count hq hw (hi.inScale hu hv)) ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cycle_norm hq hw.2)).trans
    (count_endpoints hx hu hv huv hi)

theorem char_cycle_zero [NeZero q] (hχ : χ ≠ 1) : cycle q (fun n => χ n) = 0 := by
  rw [cycle,← sum_zmod]
  simp only [ZMod.natCast_zmod_val,MulChar.sum_eq_zero_of_ne_one hχ,zero_div]

theorem char_prefix [NeZero q] (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n‖ ≤ 4*q := by
  have hw : Weight q (fun n => χ n) := ⟨fun n => by simp,fun n => χ.norm_le_one _⟩
  have h := periodic_sums (NeZero.pos _) hw 1 (N+1) (by omega)
  rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega]
  simpa only [char_cycle_zero hχ,sub_zero] using h

end
end ShiftAffine
end
