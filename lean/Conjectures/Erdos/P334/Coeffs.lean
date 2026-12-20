import Conjectures.Erdos.P334.Weights
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

/- Coefficient bounds for the KcThm26.Coeffs predicate in KcTargetThm26BilinearV2.Defs.
   The sieve set uses KcSieveInterior.PA and sieveM_coprime_iff from
   KcTargetThm12Existence.InteriorArithmetic. -/

noncomputable section
open Finset KcSieveInterior
open scoped Classical

namespace PD334

/-- The union defining the sieve set includes small primes dividing the target. -/
lemma coeffs_mem_sieve {N p : ℕ} {ζ : ℝ} (hN : 0 < N) (hp : p.Prime)
    (hpz : (p : ℝ) ≤ zz ζ N) : p ∈ sieveSet ζ N := by
  by_cases hpn : p ∣ N
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hN.ne'⟩)
  · refine mem_union_left _ (mem_filter.mpr ⟨?_, hp, hp.not_dvd_one, hpn⟩)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpz))

lemma coeffs_clean_coprime {N m : ℕ} {ζ : ℝ} (hN : 0 < N)
    (hm : clean (sieveSet ζ N) m) : m.Coprime N :=
  (sieveM_coprime_iff hN.ne' m).mpr fun p hp => hm p (mem_union_right _ hp)

lemma coeffs_clean_minFac {N m : ℕ} {ζ : ℝ} (hN : 0 < N)
    (hm : clean (sieveSet ζ N) m) : m = 1 ∨ zz ζ N < (m.minFac : ℝ) := by
  by_cases h : m = 1
  · exact Or.inl h
  · refine Or.inr (lt_of_not_ge fun hp => ?_)
    exact hm _ (coeffs_mem_sieve hN (Nat.minFac_prime h) hp) (Nat.minFac_dvd m)

lemma coeffs_alpha_bound {N M y : ℕ} {T upper : ℝ} (S : Finset ℕ) (hN : 0 < N)
    (hM : 2 * M ≤ N) (m : ℕ) :
    ‖alpha S (pool N y T upper) M m‖ ≤ 2 := by
  rw [alpha, Complex.norm_real, Real.norm_eq_abs, centered]
  split
  · next hm =>
    have h := mem_Ioc.mp hm.1
    have hmn : m ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, h.2.trans hM⟩
    have hw : wt (pool N y T upper) m ≤ 1 := wt_le_one hmn
    have hw0 : 0 ≤ wt (pool N y T upper) m := Nat.cast_nonneg _
    have hmass : mass (pool N y T upper) ≤ 2 := pool_mass_le hN
    have hmass0 := mass_nonneg (pool N y T upper)
    rw [abs_le]
    constructor <;> linarith
  · norm_num

lemma coeffs_beta_bound (S : Finset ℕ) (B n : ℕ) : ‖beta S B n‖ ≤ 1 := by
  unfold beta
  split <;> simp

/-- Only the first interval requires an upper bound in terms of N. -/
theorem coeffs_of_pool {N M B y : ℕ} {ζ T upper : ℝ}
    (hN : 0 < N) (hM : 2 * M ≤ N) (hL : 2 ≤ Real.log (N : ℝ)) :
    KcThm26.Coeffs N 1 ζ M (2*M) B (2*B)
      (alpha (sieveSet ζ N) (pool N y T upper) M) (beta (sieveSet ζ N) B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    rw [Real.rpow_one]
    exact (coeffs_alpha_bound _ hN hM m).trans hL
  · intro n
    rw [Real.rpow_one]
    exact (coeffs_beta_bound _ _ n).trans (by linarith)
  · intro m hm
    have hz : ¬ (m ∈ Ioc M (2*M) ∧ clean (sieveSet ζ N) m) := by
      rintro ⟨hi, hs⟩
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
      exact hm ⟨h1, h2, coeffs_clean_minFac hN hs, coeffs_clean_coprime hN hs⟩
    rw [alpha, centered, ite_eq_right hz, Complex.ofReal_zero]
  · intro n hn
    have hz : ¬ (n ∈ Ioc B (2*B) ∧ clean (sieveSet ζ N) n) := by
      rintro ⟨hi, hs⟩
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
      exact hn ⟨h1, h2, coeffs_clean_coprime hN hs⟩
    rw [beta, ite_eq_right hz]

/-- Direct specialization to the two boxes of the application. -/
theorem coeffs_of_boxes {N M B : ℕ} (y : ℕ) (T upper : ℝ) (hB : 0 < B)
    (hMB : 4 * M * B < N) (hL : 2 ≤ Real.log (N : ℝ)) :
    KcThm26.Coeffs N 1 (3/4) M (2*M) B (2*B)
      (alpha (sieveSet (3/4) N) (pool N y T upper) M) (beta (sieveSet (3/4) N) B) := by
  have hle : 4*M ≤ 4*M*B := Nat.le_mul_of_pos_right (4*M) hB
  exact coeffs_of_pool (by omega) (by omega) hL

end PD334
