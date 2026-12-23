import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Weak.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField
namespace SharedDenominator

variable {K : Type*} [Field K] [NumberField K]

theorem positive (s : Finset K) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, IsIntegral ℤ ((n : K) * x) := by
  let : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).mpr inferInstance
  obtain ⟨a,ha,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, fun x hx => ?_⟩
  have h' := h x hx
  rcases Int.natAbs_eq a with e|e
  · rw [zsmul_eq_mul, e, Int.cast_natCast] at h'
    exact h'
  · rw [zsmul_eq_mul, e, Int.cast_neg, Int.cast_natCast, neg_mul] at h'
    simpa only [neg_neg] using h'.neg

theorem cancel_prime (p : Nat.Primes) {x : K}
    (h : IsIntegral ℤ ((p.val : K) * x))
    (hp : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) : IsIntegral ℤ x := by
  apply integral_of_fin
  intro q w
  by_cases he : q = p
  · subst q
    exact hp w
  have hn : ¬ q.val ∣ p.val := by
    intro hdiv
    exact he (Subtype.ext (((Nat.dvd_prime p.prop).mp hdiv).resolve_left q.prop.ne_one))
  have hw : ‖w ((p.val : K) * x)‖ ≤ 1 := finEmb_norm_le_one w ⟨_,h⟩
  rw [map_mul, map_natCast, norm_mul, cp_norm_nat_unit.mpr hn, one_mul] at hw
  exact hw

/-- The least common positive denominator detects precisely the bad primes. -/
theorem support {K : Type*} [Field K] [NumberField K] (s : Finset K) :
    ∃ d : ℕ, 0 < d ∧ (∀ x ∈ s, IsIntegral ℤ ((d : K) * x)) ∧
      ∀ p : Nat.Primes, ¬ p.val ∣ d ↔ ∀ x ∈ s, ∀ v : FinEmb K p, ‖v x‖ ≤ 1 := by
  classical
  let d := Nat.find (positive s)
  obtain ⟨hd,hi⟩ : 0 < d ∧ ∀ x ∈ s, IsIntegral ℤ ((d : K) * x) := Nat.find_spec (positive s)
  refine ⟨d,hd,hi,fun p => ⟨?_,?_⟩⟩
  · intro hp x hx v
    have hv : ‖v ((d : K) * x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_,hi x hx⟩
    rwa [map_mul, map_natCast, norm_mul, cp_norm_nat_unit.mpr hp, one_mul] at hv
  · rintro hu ⟨m,hm⟩
    have hm₀ : 0 < m := Nat.pos_of_ne_zero (by
      intro he
      rw [hm, he, mul_zero] at hd
      exact lt_irrefl _ hd)
    have hm' : m < d := by
      rw [hm]
      exact lt_mul_of_one_lt_left hm₀ p.prop.one_lt
    refine Nat.find_min (positive s) hm' ⟨hm₀,?_⟩
    intro x hx
    apply cancel_prime p
    · have hz := hi x hx
      rwa [hm, Nat.cast_mul, mul_assoc] at hz
    · intro v
      rw [map_mul, map_natCast, norm_mul]
      have h₁ : ‖(m : Cp p)‖ ≤ 1 := by
        simpa only [Int.cast_natCast] using cp_norm_int_le_one p (m : ℤ)
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hu x hx v)
end SharedDenominator

theorem Conjectures.Goldbach.BsdClosurePlaceClearP : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {x : K}, (∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, ‖v x‖ ≤ 1) → ∃ z : ℤ, ‖(z : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 ∧ IsIntegral ℤ ((z : K) * x)) := by
  intro K _ _ p x h
  obtain ⟨d,_,hi,hs⟩ := SharedDenominator.support ({x} : Finset K)
  have hd := (hs p).mpr (by simpa only [Finset.mem_singleton, forall_eq] using h)
  exact ⟨d,by simpa only [Int.cast_natCast] using (cp_norm_nat_unit.mpr hd : ‖(d : Cp p)‖ = 1),
    by simpa only [Int.cast_natCast] using hi x (Finset.mem_singleton_self _)⟩
