import Mathlib

open Polynomial

private lemma clear_pow {K : Type*} [CommRing K] (u : Kˣ) (n : ℕ) {x y : K}
    (h : x = (u⁻¹ : Kˣ) ^ n * y) : (u : K) ^ n * x = y := by
  rw [h, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul]

private lemma monic_quartic {R : Type*} [CommRing R] (c2 c1 c0 : R) :
    (X ^ 4 + C c2 * X ^ 2 + C c1 * X + C c0 : R[X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hlt : (C c2 * X ^ 2 + C c1 * X + C c0 : R[X]).degree < (X ^ 4 : R[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 c2) (by decide)
      · exact lt_of_le_of_lt (degree_C_mul_X_le c1) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have heq : (X ^ 4 + C c2 * X ^ 2 + C c1 * X + C c0 : R[X]) =
      X ^ 4 + (C c2 * X ^ 2 + C c1 * X + C c0) := by ring
  rw [heq]
  exact (monic_X_pow 4).add_of_left hlt

private lemma monic_quadratic {R : Type*} [CommRing R] (c1 c0 : R) :
    (X ^ 2 + C c1 * X + C c0 : R[X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hlt : (C c1 * X + C c0 : R[X]).degree < (X ^ 2 : R[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le c1) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have heq : (X ^ 2 + C c1 * X + C c0 : R[X]) = X ^ 2 + (C c1 * X + C c0) := by ring
  rw [heq]
  exact (monic_X_pow 2).add_of_left hlt

theorem Conjectures.Bsd.ClosureGalecIntegralChangeCoordinates : (by classical exact ∀ {R : Type*} {K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K] {W W' : WeierstrassCurve R} {v : WeierstrassCurve.VariableChange K}, v • W.map (algebraMap R K) = W'.map (algebraMap R K) → (∃ a : R, algebraMap R K a = ↑v.u) → (∃ r : R, algebraMap R K r = v.r) ∧ (∃ s : R, algebraMap R K s = v.s) ∧ ∃ t : R, algebraMap R K t = v.t) := by
  classical
  intro R K _ _ _ _ W W' v hv ⟨a, ha⟩
  have hb6 : (v.u : K) ^ 6 * (W'.map (algebraMap R K)).b₆ =
      (W.map (algebraMap R K)).b₆ + 2 * v.r * (W.map (algebraMap R K)).b₄ +
        v.r ^ 2 * (W.map (algebraMap R K)).b₂ + 4 * v.r ^ 3 := by
    apply clear_pow v.u 6
    rw [← hv, WeierstrassCurve.variableChange_b₆]
  have hb8 : (v.u : K) ^ 8 * (W'.map (algebraMap R K)).b₈ =
      (W.map (algebraMap R K)).b₈ + 3 * v.r * (W.map (algebraMap R K)).b₆ +
        3 * v.r ^ 2 * (W.map (algebraMap R K)).b₄ + v.r ^ 3 * (W.map (algebraMap R K)).b₂ +
        3 * v.r ^ 4 := by
    apply clear_pow v.u 8
    rw [← hv, WeierstrassCurve.variableChange_b₈]
  have hr_int : IsIntegral R v.r := by
    refine ⟨X ^ 4 + C (-W.b₄) * X ^ 2 + C (-(2 * W.b₆ + a ^ 6 * W'.b₆)) * X +
        C (a ^ 8 * W'.b₈ - W.b₈), monic_quartic _ _ _, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat,
      ← WeierstrassCurve.map_b₄, ← WeierstrassCurve.map_b₆, ← WeierstrassCurve.map_b₈, ha]
    linear_combination hb8 - v.r * hb6
  obtain ⟨rR, hrR⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := R) (A := K)).mp hr_int
  have ha2 : (v.u : K) ^ 2 * (W'.map (algebraMap R K)).a₂ =
      (W.map (algebraMap R K)).a₂ - v.s * (W.map (algebraMap R K)).a₁ + 3 * v.r - v.s ^ 2 := by
    apply clear_pow v.u 2
    rw [← hv, WeierstrassCurve.variableChange_a₂]
  have hs_int : IsIntegral R v.s := by
    refine ⟨X ^ 2 + C W.a₁ * X + C (a ^ 2 * W'.a₂ - W.a₂ - 3 * rR), monic_quadratic _ _, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_mul, map_pow, map_sub, map_ofNat,
      ← WeierstrassCurve.map_a₁, ← WeierstrassCurve.map_a₂, ha, hrR]
    linear_combination ha2
  obtain ⟨sR, hsR⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := R) (A := K)).mp hs_int
  have ha6 : (v.u : K) ^ 6 * (W'.map (algebraMap R K)).a₆ =
      (W.map (algebraMap R K)).a₆ + v.r * (W.map (algebraMap R K)).a₄ +
        v.r ^ 2 * (W.map (algebraMap R K)).a₂ + v.r ^ 3 -
        v.t * (W.map (algebraMap R K)).a₃ - v.t ^ 2 -
        v.r * v.t * (W.map (algebraMap R K)).a₁ := by
    apply clear_pow v.u 6
    rw [← hv, WeierstrassCurve.variableChange_a₆]
  have ht_int : IsIntegral R v.t := by
    refine ⟨X ^ 2 + C (W.a₃ + rR * W.a₁) * X +
        C (a ^ 6 * W'.a₆ - W.a₆ - rR * W.a₄ - rR ^ 2 * W.a₂ - rR ^ 3), monic_quadratic _ _, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_add, map_mul, map_pow, map_sub,
      ← WeierstrassCurve.map_a₁, ← WeierstrassCurve.map_a₂, ← WeierstrassCurve.map_a₃,
      ← WeierstrassCurve.map_a₄, ← WeierstrassCurve.map_a₆, ha, hrR]
    linear_combination ha6
  obtain ⟨tR, htR⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := R) (A := K)).mp ht_int
  exact ⟨⟨rR, hrR⟩, ⟨sR, hsR⟩, ⟨tR, htR⟩⟩
