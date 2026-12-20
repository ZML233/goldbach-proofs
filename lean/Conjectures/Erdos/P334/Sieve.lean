import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorArithmetic
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorBrun

/- A pure sieve in one arbitrary residue class. The class need not be a unit.
   The modulus need not be small. Only the sieving primes must avoid it. -/
noncomputable section
open Finset KcSieveParameters KcSieveInterior
open scoped Classical

namespace PD334

def clean (P : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ m

def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

def sifted (P : Finset ℕ) (Q r u v : ℕ) : Finset ℕ :=
  (Ioc u v).filter (fun m => m % Q = r % Q ∧ clean P m)

def sieveSet (ζ : ℝ) (N : ℕ) : Finset ℕ :=
  PA ζ N 1 ∪ N.primeFactors

def away (S : Finset ℕ) (Q : ℕ) : Finset ℕ := S.filter (fun p => ¬ p ∣ Q)

lemma join_class {Q e : ℕ} (h : Q.Coprime e) (r : ℕ) :
    ∃ s : ℕ, ∀ m : ℕ, (m % Q = r % Q ∧ e ∣ m) ↔ m % (Q * e) = s % (Q * e) := by
  let b := Nat.chineseRemainder h r 0
  refine ⟨b.val, fun m => ?_⟩
  change (m ≡ r [MOD Q] ∧ e ∣ m) ↔ m ≡ b.val [MOD Q * e]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun x => ⟨x.1.trans b.property.1.symm, x.2.trans b.property.2.symm⟩,
    fun x => ⟨x.1.trans b.property.1, x.2.trans b.property.2⟩⟩

lemma class_level (Q r u v : ℕ) (hQ : 0 < Q) (huv : u ≤ v) (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ ¬ p ∣ Q) :
    |(((Ioc u v).filter (fun m => m % Q = r % Q ∧ ∀ p ∈ F, p ∣ m)).card : ℝ) -
      ((v - u : ℕ) : ℝ) / (Q : ℝ) * ∏ p ∈ F, (1 : ℝ) / p| ≤ 1 := by
  let e := ∏ p ∈ F, p
  have he : 0 < e := Finset.prod_pos fun p hp => (hF p hp).1.pos
  have hcop : Nat.Coprime Q e := Nat.coprime_prod_right_iff.mpr
    fun p hp => ((hF p hp).1.coprime_iff_not_dvd.mpr (hF p hp).2).symm
  obtain ⟨s, hs⟩ := join_class hcop r
  have hset : (Ioc u v).filter (fun m => m % Q = r % Q ∧ ∀ p ∈ F, p ∣ m) =
      (Icc (u + 1) v).filter (fun m => m % (Q * e) = s % (Q * e)) := by
    ext m
    rw [Finset.Icc_add_one_left_eq_Ioc, mem_filter, mem_filter, ← hs m]
    simp only [e, sieveM_prod_dvd_iff F (fun p hp => (hF p hp).1) m]
  have hprod : (∏ p ∈ F, (1 : ℝ) / p) = 1 / (e : ℝ) := by
    rw [prod_div_distrib, prod_const_one]
    simp only [e, Nat.cast_prod]
  have hb := sieveM_count_class (Q * e) s (u + 1) v (Nat.mul_pos hQ he) (by omega)
  rw [show v + 1 - (u + 1) = v - u by omega, Nat.cast_mul] at hb
  rw [hset, hprod, div_mul_div_comm, mul_one]
  exact hb

lemma sieve_primes {ζ ν H : ℝ} {N : ℕ} (E : Estimates ζ ν H N) :
    ∀ p ∈ sieveSet ζ N, Nat.Prime p ∧ p ≤ N := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · have h' := sieveM_mem_PA h
    exact ⟨h'.1, by exact_mod_cast (h'.2.2.2.trans E.cutoff_le_N)⟩
  · exact ⟨Nat.prime_of_mem_primeFactors h, Nat.le_of_dvd
      (by have := E.large; omega) (Nat.dvd_of_mem_primeFactors h)⟩

/-- The uniform error consists of a relative error and an absolute error. -/
theorem class_sieve {ζ ν H : ℝ} {N : ℕ} (E : Estimates ζ ν H N)
    {P : Finset ℕ} (hP : P ⊆ sieveSet ζ N)
    (Q r u v : ℕ) (hQ : 0 < Q) (huv : u ≤ v) (havoid : clean P Q) :
    |((sifted P Q r u v).card : ℝ) - ((v - u : ℕ) : ℝ) / (Q : ℝ) * density P| ≤
      ((v - u : ℕ) : ℝ) / (Q : ℝ) * (Real.log (N : ℝ)) ^ (-H) + (N : ℝ) ^ ν := by
  let Ω := (Ioc u v).filter (fun m => m % Q = r % Q)
  let D := fun m : ℕ => P.filter (fun p => p ∣ m)
  let L := Real.log (N : ℝ)
  let G := depth ζ L
  let R := KcSieveParameters.rank ζ L
  let X := ((v - u : ℕ) : ℝ) / (Q : ℝ)
  have hX : 0 ≤ X := by unfold X; positivity
  have hpr : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N := fun p hp => sieve_primes E p (hP hp)
  have hG : ∑ p ∈ P, 1 / (p : ℝ) ≤ G := E.pure_density P hpr
  have hGR : 2 * G ≤ (R : ℝ) + 2 := by
    have hlow : 16 * G ≤ (R : ℝ) := E.rank_lower
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hlevel : ∀ F : Finset ℕ, F ⊆ P → F.card ≤ R + 1 →
      |(∑ _m ∈ Ω.filter (fun m => F ⊆ D m), (1 : ℝ)) -
        X * ∏ p ∈ F, (1 : ℝ) / p| ≤ 1 := by
    intro F hF _
    have hset : Ω.filter (fun m => F ⊆ D m) =
        (Ioc u v).filter (fun m => m % Q = r % Q ∧ ∀ p ∈ F, p ∣ m) := by
      ext m
      simp only [Ω, mem_filter]
      constructor
      · rintro ⟨⟨hm, hr⟩, hs⟩
        exact ⟨hm, hr, fun p hp => (mem_filter.mp (hs hp)).2⟩
      · rintro ⟨hm, hr, hs⟩
        exact ⟨⟨hm, hr⟩, fun p hp => mem_filter.mpr ⟨hF hp, hs p hp⟩⟩
    rw [hset, sum_const, nsmul_eq_mul, mul_one]
    exact class_level Q r u v hQ huv F
      (fun p hp => ⟨(hpr p (hF hp)).1, havoid p (hF hp)⟩)
  have hb := brun_pure Ω (fun _ => (1 : ℝ)) (by intros; norm_num)
    P D (fun m _ => filter_subset _ _) (fun p => (1 : ℝ) / p)
    (fun p _ => by positivity) X hX R 1 zero_le_one hlevel G hG hGR
  have heq : Ω.filter (fun m => D m = ∅) = sifted P Q r u v := by
    ext m
    unfold sifted
    rw [mem_filter, mem_filter, mem_filter, and_assoc]
    simp only [D, filter_eq_empty_iff]
    rfl
  rw [heq, sum_const, nsmul_eq_mul, mul_one, one_mul] at hb
  have hN : N ≠ 0 := by have := E.large; omega
  have hc : (P.card : ℝ) + 1 ≤ cutoff ζ L + 2 * L + 2 := by
    have h1 : (P.card : ℝ) ≤ ((PA ζ N 1 ∪ N.primeFactors).card : ℝ) := by
      exact_mod_cast (card_le_card hP)
    have h2 := sieveM_card_P_le (ζ := ζ) N 1 hN
    change ((PA ζ N 1 ∪ N.primeFactors).card : ℝ) ≤ cutoff ζ L + 1 + 2 * L at h2
    linarith
  refine hb.trans (add_le_add ?_ (E.subset_cost_of_le (by positivity) hc))
  rw [mul_comm 3 X, mul_assoc]
  exact mul_le_mul_of_nonneg_left (E.factorial_tail.trans E.logarithmic_tail) hX

lemma clean_away {S : Finset ℕ} {Q r m : ℕ}
    (hr : ∀ p ∈ S, p ∣ Q → ¬ p ∣ r) (hm : m % Q = r % Q) :
    clean S m ↔ clean (away S Q) m := by
  constructor
  · exact fun h p hp => h p (mem_filter.mp hp).1
  · intro h p hp hpm
    by_cases hq : p ∣ Q
    · exact hr p hp hq (((show m ≡ r [MOD Q] from hm).dvd_iff hq).mp hpm)
    · exact h p (mem_filter.mpr ⟨hp, hq⟩) hpm

/-- A lower bound uniform in the primes removed from S. -/
lemma density_lower {N : ℕ} (hN : 2 ≤ N) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N) :
    Real.exp (-(8 * (1 + Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)))) ≤
      density P := by
  have hp2 : ∀ p ∈ P, (1 : ℝ) < p := by
    intro p h
    exact_mod_cast (hp p h).1.one_lt
  have hpos : ∀ p ∈ P, 0 < 1 - 1 / (p : ℝ) := by
    intro p h
    exact sub_pos.mpr ((div_lt_one (by linarith [hp2 p h])).mpr (hp2 p h))
  have hprod : 0 < density P := Finset.prod_pos hpos
  rw [← Real.le_log_iff_exp_le hprod, density, Real.log_prod (fun p h => (hpos p h).ne')]
  refine (neg_le_neg (prime_shifted_reciprocal_mass P hN hp)).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine sum_le_sum fun p h => ?_
  have h1 := hp2 p h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos p h))
  rw [Real.log_inv] at h2
  have hf : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
    have h3 : 0 < (p : ℝ) := by linarith
    have h4 : 0 < (p : ℝ) - 1 := by linarith
    rw [one_sub_div h3.ne']
    field_simp
    ring
  linarith

end PD334
