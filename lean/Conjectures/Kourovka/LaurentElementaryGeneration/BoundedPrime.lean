import Conjectures.Kourovka.LaurentElementaryGeneration.BoundedDef

noncomputable section

namespace LaurentSteps.Reduction

open Polynomial

variable {A B : Poly}

/-- If A vanished modulo p then the shifts of the nonzero reduction of B
would have bounded degrees. -/
theorem Bounded.map_left_ne_zero (hb : Bounded A B) (p : ℕ) [Fact p.Prime]
    (hn : A.map (Int.castRingHom (ZMod p)) ≠ 0 ∨ B.map (Int.castRingHom (ZMod p)) ≠ 0) :
    A.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro ha
  have hB := hn.resolve_left (fun h => h ha)
  obtain ⟨d, hd⟩ := hb
  obtain ⟨Q, R, he, hr⟩ := hd (X ^ (d + 1))
  let f := Int.castRingHom (ZMod p)
  have hm := congrArg (Polynomial.map f) he
  change A.map f = 0 at ha
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_add,
    Polynomial.map_mul, ha, zero_mul, zero_add] at hm
  have ht : (B.map f * X ^ (d + 1)).natDegree ≤ d := by
    rw [hm]
    exact natDegree_map_le.trans hr
  rw [natDegree_mul_X_pow _ hB] at ht
  omega

/-- A polynomial of bounded degree modulo p has an integral representative
of the same degree. The difference is divisible by p coefficientwise. -/
theorem bounded_lift {p d : ℕ} {Q : Poly}
    (h : (Q.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    ∃ Q₀ Q₁ : Poly, Q = Q₀ + C (p : ℤ) * Q₁ ∧ Q₀.natDegree ≤ d := by
  let f := Int.castRingHom (ZMod p)
  obtain ⟨Q₀, he, hd⟩ := exists_natDegree_eq_of_mem_lifts
    (show Q.map f ∈ lifts f from ⟨Q, rfl⟩)
  have hdiv : C (p : ℤ) ∣ Q - Q₀ := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f ((Q - Q₀).coeff i) = 0
    rw [← coeff_map, Polynomial.map_sub, he, sub_self, coeff_zero]
  obtain ⟨Q₁, hq⟩ := hdiv
  exact ⟨Q₀, Q₁, by rw [← hq]; ring, hd.le.trans h⟩

/-- Remove one prime from the constant without imposing divisibility conditions
on the original integral remainder. -/
theorem Bounded.cancel_prime {p : ℕ} [hp : Fact p.Prime] {c : ℤ}
    (hb : Bounded A (C ((p : ℤ) * c)))
    (ha : A.map (Int.castRingHom (ZMod p)) ≠ 0) : Bounded A (C c) := by
  obtain ⟨d, hd⟩ := hb
  refine ⟨A.natDegree + d, fun P => ?_⟩
  obtain ⟨Q, R, he, hr⟩ := hd P
  let f := Int.castRingHom (ZMod p)
  have hf : f (p : ℤ) = 0 := by simp [f]
  have hm := congrArg (Polynomial.map f) he
  rw [Polynomial.map_mul, map_C, map_mul, hf, zero_mul, C_0, zero_mul,
    Polynomial.map_add, Polynomial.map_mul] at hm
  have hq : (Q.map f).natDegree ≤ d := by
    by_cases h0 : Q.map f = 0
    · simp [h0]
    have hmul : A.map f * Q.map f = -(R.map f) := eq_neg_of_add_eq_zero_left hm.symm
    have ht : (A.map f * Q.map f).natDegree ≤ d := by
      rw [hmul, natDegree_neg]
      exact natDegree_map_le.trans hr
    rw [natDegree_mul ha h0] at ht
    exact (Nat.le_add_left _ _).trans ht
  obtain ⟨Q₀, Q₁, hq', hdeg⟩ := bounded_lift hq
  refine ⟨Q₁, C c * P - A * Q₁, by ring, ?_⟩
  have he' : C (p : ℤ) * (C c * P - A * Q₁) = A * Q₀ + R := by
    rw [map_mul, hq'] at he
    calc
      _ = C (p : ℤ) * C c * P - C (p : ℤ) * A * Q₁ := by ring
      _ = _ := by rw [he]; ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← natDegree_C_mul hp0, he']
  exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le le_rfl hdeg)
    (hr.trans (Nat.le_add_left _ _))

end LaurentSteps.Reduction
