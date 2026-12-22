import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A015LocalSieve
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.LocalSieve.Prime
/-! # Spacing of the nontrivial prime frequencies -/

noncomputable section
noncomputable section

open Finset ArrayChowla.Law
open scoped ComplexConjugate BigOperators
namespace ArrayChowla.LocalSieve

/-- The prime character of index a. -/
def root (p a : ℕ) : ℂ := e ((a : ℝ) / p)

private abbrev Index (P : ℕ) :=
  (p : primes P) × ↥((range p.val).erase 0)

private def frequency {P : ℕ} (i : Index P) : ℝ := (i.2.val : ℝ) / i.1.val

private theorem fraction_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a < p) (hb : b < q) (ha₀ : a ≠ 0) (k : ℤ)
    (h : (a : ℤ)*q - b*p - k*p*q = 0) : p = q ∧ a = b := by
  have hd : (p : ℤ) ∣ (a : ℤ)*q := ⟨b+k*q, by linarith only [h]⟩
  have hd' : p ∣ a*q := by exact_mod_cast hd
  have hnp : ¬ p ∣ a := fun h => ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd').resolve_left hnp)
  subst q
  have he : (a : ℤ) - b = p*k := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linarith only [h]
  have hmod : b ≡ a [MOD p] := Nat.modEq_iff_dvd.mpr ⟨k,he⟩
  exact ⟨rfl,(hmod.eq_of_lt_of_lt hb ha).symm⟩

private theorem prime_spacing (P : ℕ) :
    Spaced (4*(P : ℝ)^2) (frequency (P := P)) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ hne k
  obtain ⟨⟨_,hp⟩,hp'⟩ := mem_primes.mp p.property
  obtain ⟨⟨_,hq⟩,hq'⟩ := mem_primes.mp q.property
  obtain ⟨ha₀,ha⟩ := mem_erase.mp a.property
  have hb := mem_range.mp (mem_erase.mp b.property).2
  let num := (a.val : ℤ)*q.val - b.val*p.val - k*p.val*q.val
  have hnum : num ≠ 0 := by
    intro he
    obtain ⟨hpq,hab⟩ := fraction_eq hp' hq' (mem_range.mp ha) hb ha₀ k he
    have h : p = q := Subtype.ext hpq
    subst q
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hab)))
  have hnum' := abs_pos.mpr hnum
  have hn : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp'.pos
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast hq'.pos
  have hfrac : (num : ℝ) = ((p.val : ℝ)*q.val) *
      ((a.val : ℝ)/p.val - (b.val : ℝ)/q.val - k) := by
    unfold num
    push_cast
    field_simp
  have hu : (p.val : ℝ)*q.val ≤ 4*(P : ℝ)^2 := by
    have hb' : (p.val : ℝ)*q.val ≤ 2*(P : ℝ)*(2*P) :=
      by exact_mod_cast Nat.mul_le_mul hp.le hq.le
    linarith only [hb']
  rw [hfrac, abs_mul, abs_of_pos (mul_pos hp₀ hq₀)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The finite large sieve over all prime denominators in one dyadic band.
The zero frequency is omitted for each prime. -/
theorem prime_sieve (P : ℕ) {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ p : primes P, ∑ a ∈ (range p.val).erase 0,
      ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2) ≤
      (32*(N : ℝ) + 64*(P : ℝ)^2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have h := large_sieve (by positivity) (prime_spacing P) hN f
  rw [Fintype.sum_sigma, show (16:ℝ) * (4*(P:ℝ)^2) = 64 * P^2 by ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_coe_sort ((range p.val).erase 0)
    (fun a => ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2)).symm

end ArrayChowla.LocalSieve
end
end

-- Chowla.Erase.Budget
/-! # Entropy budgets for prime deletion

The time threshold and the boundedly many concatenated words both fit
within the original tolerance when each word list has sufficiently small
logarithmic size compared with the number of primes.
-/

noncomputable section
noncomputable section
open Filter Finset
namespace ArrayChowla.Law

private lemma price_bound {m d : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < (m : ℝ))
    (h : Real.log (4 * (d : ℝ)) ≤ 2 * t^2 * m) :
    Erase.price m d t ≤ 22 * t := by
  have hdiv := (div_le_iff₀ hm).mpr h
  calc
    _ ≤ 18 * t + 2 * (2 * t^2) / t :=
      (add_le_add) le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (by norm_num)) ht.le)
    _ = 22 * t := by field_simp; ring

private lemma eventually_cutoff_price {t : ℝ} (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, (P : ℝ) ≤ 8 * Real.log P * m →
      0 < (m : ℝ) ∧ Real.log (4 * ((2*P+2 : ℕ) : ℝ)) ≤ t^2 * m := by
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < t^2 / 16 by positivity)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hlog, hnat.eventually (eventually_ge_atTop (16 : ℝ))]
    with P hL hP
  intro m hm
  have hpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (P : ℝ) ^ 2‖ ≤ t^2 / 16 * ‖(P : ℝ)‖ at hL
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hL
  have hh : 2 * Real.log (P : ℝ) ≤ t^2 * m := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hL, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  constructor
  · by_contra! hn
    linarith only [hh, hpos, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]
  · have hs : 4 * ((2 * P + 2 : ℕ) : ℝ) ≤ (P : ℝ)^2 := by
      push_cast
      nlinarith
    have hu := Real.log_le_log (by positivity) hs
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    exact hu.trans hh

/-- Simultaneous price control for one word and the full product of shifted words. -/
theorem eventually_prices (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η t : ℝ, 0 < η ∧ 0 < t ∧ t ≤ 1/3 ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ 8 * Real.log P * (primes P).card → ∀ d : ℕ, 0 < d →
      Real.log d ≤ η*(primes P).card →
        Erase.price (primes P).card d t ≤ ε ∧
        Erase.price (primes P).card ((2*P+2) * d^(2*s.sup id + 1)) t ≤ ε := by
  let t := min (ε / 22) (1/3)
  let k := 2 * s.sup id + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have he : 22 * t ≤ ε := by linarith only [show t ≤ ε/22 from min_le_left _ _]
  refine ⟨t^2 / k, t, by positivity, ht, min_le_right _ _, ?_⟩
  filter_upwards [eventually_cutoff_price ht] with P hP
  intro hp d hd hsize
  obtain ⟨hm,hc⟩ := hP _ hp
  have hkd : (k : ℝ) * Real.log d ≤ t^2 * (primes P).card := by
    refine (mul_le_mul_of_nonneg_left hsize hk'.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']
  have hu : Real.log (4 * (((2 * P + 2) * d^k : ℕ) : ℝ)) ≤
      2 * t^2 * (primes P).card := by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith only [hc, hkd]
  have hsmall : d ≤ (2 * P + 2) * d^k := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ d by omega) (show 1 ≤ k by omega)
  have hl : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (((2*P+2) * d^k : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) (by norm_num))
  exact ⟨(price_bound ht hm (hl.trans hu)).trans he, (price_bound ht hm hu).trans he⟩

end ArrayChowla.Law
end
end
