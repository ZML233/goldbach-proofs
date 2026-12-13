import Mathlib
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.ArcCoefficientSum

open Finset
open scoped Classical

namespace CentralQuarterPrimePowerRemoval

noncomputable section

def window (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun a => n ≤ 4 * a ∧ 4 * a ≤ 3 * n

def primePairs (n : ℕ) : Finset ℕ :=
  (window n).filter fun a => a.Prime ∧ (n - a).Prime

def higherPowers (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun k => IsPrimePow k ∧ ¬ k.Prime

def weight (n a : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a)

def mass (n : ℕ) : ℝ := ∑ a ∈ window n, weight n a

/-- Each central prime pair contributes at least the square of the logarithm
    of the left endpoint of the window. -/
theorem card_mul_log_quarter_sq_le_mass (n : ℕ) (hn : 4 ≤ n) :
    ((primePairs n).card : ℝ) * Real.log ((n : ℝ) / 4)^2 ≤ mass n := by
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) / 4) := Real.log_nonneg (by linarith)
  calc
    _ = ∑ _a ∈ primePairs n, Real.log ((n : ℝ) / 4)^2 := by simp
    _ ≤ ∑ a ∈ primePairs n, weight n a := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haw, hp, hq⟩ := mem_filter.mp ha
      obtain ⟨han, hleft, hright⟩ := mem_filter.mp haw
      have han' : a ≤ n := Nat.le_of_lt_succ (mem_range.mp han)
      have hleft' : (n : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hleft
      have hright' : n ≤ 4 * (n - a) := by omega
      have hright'' : (n : ℝ) ≤ 4 * ((n - a : ℕ) : ℝ) := by exact_mod_cast hright'
      have hpos : (0 : ℝ) < (n : ℝ) / 4 := by linarith
      have hloga := Real.log_le_log hpos (show (n : ℝ) / 4 ≤ a by linarith)
      have hlogb := Real.log_le_log hpos (show (n : ℝ) / 4 ≤ ((n - a : ℕ) : ℝ) by
        linarith)
      rw [weight, ArithmeticFunction.vonMangoldt_apply_prime hp,
        ArithmeticFunction.vonMangoldt_apply_prime hq, pow_two]
      exact mul_le_mul hloga hlogb hl (hl.trans hloga)
    _ ≤ mass n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg)

private lemma mangoldt_le {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simpa using Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)

/-- Each nonzero term comes from two primes or from a higher power on either side. -/
theorem mass_le (n : ℕ) (hn : 1 ≤ n) :
    mass n ≤ ((primePairs n).card + 2 * ((higherPowers n).card : ℝ)) *
      (Real.log (n : ℝ)) ^ 2 := by
  classical
  let active := (window n).filter fun a => weight n a ≠ 0
  let high := higherPowers n
  let reflected := high.image fun k => n - k
  have cover : active ⊆ (primePairs n ∪ high) ∪ reflected := by
    intro a ha
    obtain ⟨haw, hw⟩ := mem_filter.mp ha
    have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp haw).1)
    change ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) ≠ 0 at hw
    have hpowA := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hw)
    have hpowB := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hw)
    by_cases hp : a.Prime
    · by_cases hq : (n - a).Prime
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haw, hp, hq⟩))
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨n - a, mem_filter.mpr ⟨mem_range.mpr (by omega), hpowB, hq⟩, ?_⟩
        omega
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega), hpowA, hp⟩))
  have hc : active.card ≤ (primePairs n).card + 2 * high.card := by
    have h₁ := card_le_card cover
    have h₂ := card_union_le (primePairs n ∪ high) reflected
    have h₃ := card_union_le (primePairs n) high
    have h₄ : reflected.card ≤ high.card := card_image_le
    omega
  have hsum : mass n = ∑ a ∈ active, weight n a := by
    unfold mass
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro a ha h
    by_contra hne
    exact h (mem_filter.mpr ⟨ha, hne⟩)
  rw [hsum]
  calc
    _ ≤ ∑ _a ∈ active, (Real.log (n : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro a ha
      have han : a ≤ n := Nat.lt_succ_iff.mp
        (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      unfold weight
      rw [pow_two]
      exact mul_le_mul (mangoldt_le han hn) (mangoldt_le (Nat.sub_le _ _) hn)
        ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_nonneg (by exact_mod_cast hn))
    _ = (active.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hc

-- Counting argument adapted from Conjectures.Goldbach.LiLiuPrimePowerRemoval.
private lemma higherPowers_card (N : ℕ) : (higherPowers N).card ≤ Nat.sqrt N * Nat.log 2 N := by
  classical
  have hsub : ∀ m ∈ higherPowers N, (m.minFac, m.factorization m.minFac) ∈
      (Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hpp, hnpr⟩
    have hm1 : m ≠ 1 := fun h => by rw [h] at hpp; exact not_isPrimePow_one hpp
    have hmk : m.minFac ^ m.factorization m.minFac = m := hpp.minFac_pow_factorization_eq
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hk0 : m.factorization m.minFac ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hmk
      exact hm1 hmk.symm
    have hk1 : m.factorization m.minFac ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hmk
      exact hnpr (hmk ▸ hp)
    have hk2 : 2 ≤ m.factorization m.minFac := by omega
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmIcc)
    have hp2 : m.minFac * m.minFac ≤ N := by
      calc m.minFac * m.minFac = m.minFac ^ 2 := by ring
        _ ≤ m.minFac ^ m.factorization m.minFac :=
            pow_le_pow_right₀ (Nat.Prime.one_lt hp).le hk2
        _ = m := hmk
        _ ≤ N := hmN
    have hklog : m.factorization m.minFac ≤ Nat.log 2 N := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      calc 2 ^ m.factorization m.minFac ≤ m.minFac ^ m.factorization m.minFac :=
            Nat.pow_le_pow_left (Nat.Prime.two_le hp) _
        _ = m := hmk
        _ ≤ N := hmN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.two_le hp, Nat.le_sqrt.mpr hp2⟩,
       Finset.mem_Icc.mpr ⟨hk2, hklog⟩⟩
  have hinj : ((higherPowers N : Finset ℕ) : Set ℕ).InjOn
      (fun m => (m.minFac, m.factorization m.minFac)) := by
    intro a ha b hb hab
    have hka : a.minFac ^ a.factorization a.minFac = a :=
      (Finset.mem_filter.mp ha).2.1.minFac_pow_factorization_eq
    have hkb : b.minFac ^ b.factorization b.minFac = b :=
      (Finset.mem_filter.mp hb).2.1.minFac_pow_factorization_eq
    have e1 : a.minFac = b.minFac := (Prod.mk.inj hab).1
    have e2 : a.factorization a.minFac = b.factorization b.minFac := (Prod.mk.inj hab).2
    calc a = a.minFac ^ a.factorization a.minFac := hka.symm
      _ = b.minFac ^ b.factorization b.minFac := by rw [e2, e1]
      _ = b := hkb
  have hcard : (higherPowers N).card ≤
      ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card :=
    Finset.card_le_card_of_injOn _ hsub hinj
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hcard
  have hs1 : Nat.sqrt N + 1 - 2 ≤ Nat.sqrt N := by omega
  have hs2 : Nat.log 2 N + 1 - 2 ≤ Nat.log 2 N := by omega
  exact le_trans hcard (Nat.mul_le_mul hs1 hs2)

private lemma higherPowers_card_real {N : ℕ} (hN : 1 ≤ N) :
    ((higherPowers N).card : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
  have hcard := higherPowers_card N
  have hsqrt : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
    have hsq' : ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hsq
    rw [sq]
    exact hsq'
  have hlog : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hN0 : N ≠ 0 := by omega
    have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hN0
    have hlg : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2 hk
    linarith
  calc ((higherPowers N).card : ℝ) ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((Nat.sqrt N : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

open Filter
open scoped Topology

open Conjectures.Goldbach.ArcCoefficientSum (E)

def centralWeight (n k : ℕ) : ℝ :=
  if n ≤ 4 * k ∧ 4 * k ≤ 3 * n then ArithmeticFunction.vonMangoldt k else 0

def centralIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ range (n + 1), (centralWeight n k : ℂ) * E ((k : ℝ) * t)) ^ 2 *
    E (-(n : ℝ) * t)

theorem central_coefficient (n : ℕ) :
    (∫ t in (0 : ℝ)..1, centralIntegrand n t) = (mass n : ℂ) := by
  have hconv : (∑ k ∈ range (n + 1), centralWeight n k * centralWeight n (n - k)) =
      mass n := by
    rw [mass, window, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using (Finset.mem_range.mp hk)
    by_cases hw : n ≤ 4 * k ∧ 4 * k ≤ 3 * n
    · have hw' : n ≤ 4 * (n - k) ∧ 4 * (n - k) ≤ 3 * n := by omega
      simp [centralWeight, weight, hw, hw']
    · simp [centralWeight, hw]
  simpa only [centralIntegrand, hconv] using
    Conjectures.Goldbach.ArcCoefficientSum.coefficient (centralWeight n) n

def arcContribution (n : ℕ) (A : Set ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, A.indicator (centralIntegrand n) t).re

theorem mass_eq_arc_contributions (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    mass n = arcContribution n A + arcContribution n Aᶜ := by
  have hc : Continuous (centralIntegrand n) := by
    unfold centralIntegrand E
    fun_prop
  have hs := Conjectures.Goldbach.ArcCoefficientSum.indicator_integral_split hA
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  rw [central_coefficient] at hs
  simpa only [arcContribution, Complex.add_re, Complex.ofReal_re] using
    (congrArg Complex.re hs).symm

def factor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

def predicted (n : ℕ) : ℝ :=
  ((∏' p, factor p) * ∏ p ∈ n.primeFactors.filter (2 < ·),
    ((p : ℝ)-1)/((p : ℝ)-2)) * n / (Real.log n)^2

theorem fails_of_mass_lt (n : ℕ) (hn : 4 ≤ n)
    (h : mass n < 0.90 * predicted n * Real.log ((n : ℝ) / 4)^2) :
    ((primePairs n).card : ℝ) < 0.90 * predicted n :=
  lt_of_mul_lt_mul_right ((card_mul_log_quarter_sq_le_mass n hn).trans_lt h) (sq_nonneg _)

/-- The combined signed deficit of the two arc contributions must fit the
    weighted lower bound's error budget. -/
theorem mass_lower_of_arc_bounds (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    {majorError minorError : ℝ}
    (hmajor : predicted n * (Real.log n)^2 - majorError ≤ arcContribution n A)
    (hminor : -minorError ≤ arcContribution n Aᶜ)
    (hbudget : majorError + minorError ≤ 0.09 * (predicted n * (Real.log n)^2)) :
    0.91 * predicted n * (Real.log n)^2 ≤ mass n := by
  rw [mass_eq_arc_contributions n hA]
  linarith

private theorem product_lower : (1/2 : ℝ) ≤ ∏' p, factor p := by
  classical
  by_cases h : Multipliable factor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds h.hasProd
    filter_upwards [eventually_ge_atTop ({3,5,7} : Finset ℕ)] with s hs
    let t := s.filter fun p => p.Prime ∧ 2 < p
    have sub : ({3,5,7} : Finset ℕ) ⊆ t := by
      intro p hp
      refine mem_filter.mpr ⟨hs hp, ?_⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    have bound := Conjectures.Goldbach.FiniteSingularProductLower t
      (fun p hp => (mem_filter.mp hp).2) sub
    change (1/2 : ℝ) ≤ ∏ p ∈ s, (if p.Prime ∧ 2 < p then _ else 1)
    rw [← Finset.prod_filter]
    exact le_trans (by norm_num : (1/2 : ℝ) ≤ 75/128) bound
  · rw [tprod_eq_one_of_not_multipliable h]
    norm_num

theorem eventual_error_of_pos {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * ((higherPowers n).card : ℝ) ≤ ε * predicted n := by
  have hev := (isLittleO_log_rpow_rpow_atTop (3 : ℕ)
    (by norm_num : (0 : ℝ) < 1/2)).def (show 0 < ε / 8 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 2] with n h hn
  have hn1 : 1 ≤ n := by omega
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast] at h
  have hc := higherPowers_card_real hn1
  have hfac : (1:ℝ) ≤ ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2) := by
    calc
      (1 : ℝ) = ∏ _p ∈ n.primeFactors.filter (2 < ·), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) ?_
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    apply (le_div_iff₀ (by linarith : (0:ℝ) < p-2)).2
    linarith
  have hmain := mul_le_mul product_lower hfac (by norm_num) (by linarith [product_lower])
  unfold predicted
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  have a := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log n))
  have b := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ))
  have c := mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg n)
  have d := mul_le_mul_of_nonneg_left c hε.le
  have hsquare := congrArg (fun x : ℝ => ε * x) (Real.sq_sqrt (Nat.cast_nonneg n))
  nlinarith

theorem eventual_error : ∀ᶠ n : ℕ in atTop,
    2 * ((higherPowers n).card : ℝ) ≤ predicted n / 100 := by
  filter_upwards [eventual_error_of_pos (by norm_num : (0 : ℝ) < 1/100)] with n h
  linarith

theorem eventual_transfer_of_margin {margin : ℝ} (hmargin : 0 < margin) :
    ∀ᶠ n : ℕ in atTop,
      (0.90 + margin) * predicted n * (Real.log n)^2 ≤ mass n →
      0.90 * predicted n ≤ ((primePairs n).card : ℝ) := by
  filter_upwards [eventual_error_of_pos hmargin, eventually_ge_atTop 2] with n herr hn hmass
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have h := le_of_mul_le_mul_right (hmass.trans (mass_le n (by omega))) (sq_pos_of_pos hl)
  linarith

theorem eventual_transfer : ∀ᶠ n : ℕ in atTop,
    0.91 * predicted n * (Real.log n)^2 ≤ mass n →
    0.90 * predicted n ≤ ((primePairs n).card : ℝ) := by
  have hmargin : (0.90 : ℝ) + 0.01 = 0.91 := by norm_num
  simpa only [hmargin] using eventual_transfer_of_margin (by norm_num : (0 : ℝ) < 0.01)

/-- A mean-square deficit bound controls the number of failures of the prime-pair
    lower bound on any finite set of sufficiently large targets. -/
theorem exception_count_of_mean_square :
    ∃ N : ℕ, ∀ (targets : Finset ℕ) (deficit : ℕ → ℝ) (margin : ℝ),
      0 < margin → (∀ n ∈ targets, N ≤ n) →
      (∀ n ∈ targets,
        0.91 * predicted n * (Real.log n)^2 + margin ≤ mass n + deficit n) →
      (((targets.filter fun n =>
        ((primePairs n).card : ℝ) < 0.90 * predicted n).card : ℝ)) * margin^2 ≤
        ∑ n ∈ targets, (deficit n)^2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventual_transfer
  refine ⟨N, ?_⟩
  intro targets deficit margin hmargin hlarge hmodel
  let bad := targets.filter fun n => ((primePairs n).card : ℝ) < 0.90 * predicted n
  change (bad.card : ℝ) * margin^2 ≤ ∑ n ∈ targets, (deficit n)^2
  calc
    (bad.card : ℝ) * margin^2 = ∑ _n ∈ bad, margin^2 := by simp
    _ ≤ ∑ n ∈ bad, (deficit n)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨htarget, hbad⟩ := Finset.mem_filter.mp hn
      have hmass : mass n < 0.91 * predicted n * (Real.log n)^2 :=
        lt_of_not_ge fun h => (not_lt_of_ge (hN n (hlarge n htarget) h)) hbad
      have hdeficit : margin ≤ deficit n := by linarith [hmodel n htarget]
      simpa only [sq] using mul_self_le_mul_self hmargin.le hdeficit
    _ ≤ ∑ n ∈ targets, (deficit n)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => sq_nonneg _)

/-- Reduction of the cut on multiples of six to the weighted central sum. -/
theorem cut_of_eventual_mass
    (h : ∀ᶠ n : ℕ in atTop,
      Even n → n % 3 = 0 → 0.91 * predicted n * (Real.log n)^2 ≤ mass n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1000000 < n → Even n → n % 3 = 0 →
      (9 / 10 : ℝ) * predicted n ≤
        ({a ∈ range (n + 1) | a.Prime ∧ n ≤ 4 * a ∧
          4 * a ≤ 3 * n ∧ (n - a).Prime}.card : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and eventual_transfer)
  refine ⟨N, fun n hn _ he h3 => ?_⟩
  obtain ⟨hmass, htransfer⟩ := hN n hn
  have hcard := htransfer (hmass he h3)
  have hcoef : (9 / 10 : ℝ) = 0.90 := by norm_num
  simpa only [hcoef, primePairs, window, Finset.filter_filter, and_assoc,
    and_left_comm, and_comm] using hcard

end
end CentralQuarterPrimePowerRemoval

namespace CentralQuarterPrimePowerRemoval
open Filter
theorem eventual_prime_square_loss : ∀ᶠ n : ℕ in atTop,
    (((window n).filter fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ n-p = r^2).card : ℝ)
      ≤ 0.006 * predicted n := by
  filter_upwards [eventual_error_of_pos (by norm_num : (0:ℝ) < 0.012)] with n hn
  let S := (window n).filter fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ n-p = r^2
  have sub : S ⊆ (higherPowers n).image (fun k => n-k) := by
    intro p hp
    obtain ⟨hw, _, r, hr, he⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    refine Finset.mem_image.mpr ⟨n-p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [he]
    exact ⟨⟨r, 2, Nat.prime_iff.mp hr, by decide, rfl⟩, by simp [pow_two, Nat.prime_mul_iff, hr.ne_one]⟩
  have hc : (S.card : ℝ) ≤ (higherPowers n).card := by
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_image_le
  change (S.card : ℝ) ≤ _
  linarith
end CentralQuarterPrimePowerRemoval

namespace CentralQuarterPrimePowerRemoval
theorem prime_product_eq :
    (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ)-1)^2 else 1)
      = ∏' p, factor p := by
  calc
    _ = ∏' p : Nat.Primes, factor p.1 := by
      apply tprod_congr
      intro p
      simp [factor, p.property]
    _ = _ := by
      apply tprod_subtype_eq_of_mulSupport_subset (s := {p : ℕ | p.Prime})
      intro p hp
      by_contra h
      exact hp (by simp [factor, show ¬ p.Prime from h])
end CentralQuarterPrimePowerRemoval
