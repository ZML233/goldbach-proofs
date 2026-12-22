import Mathlib

theorem Conjectures.Bsd.ClosureRingingFixed : (by classical exact ∀ {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M] (U : G →* Module.End R M) (χ : G →* R) (x : M) (s : G), (∀ g k : G, Commute (U g + χ g • U (g⁻¹)) (U k)) → (∀ y : M, (∀ g k : G, U g (U k y) = U k (U g y)) → y = 0) → (∀ g : G, (U (s * g) + χ (s * g) • U ((s * g)⁻¹)) x = (U g + χ g • U (g⁻¹)) x) → U s x = x) := by
  intro G R M _ _ _ _ U χ x s hc hz h
  let T := fun g => U g + χ g • U (g⁻¹)
  have comm (g k : G) (m : M) : T g (U k m) = U k (T g m) :=
    DFunLike.congr_fun (hc g k).eq m
  let D := fun m => U s m - m
  have aux (m : M) (hm : ∀ g : G, T (s * g) m = T g m) (g : G) :
      D (U g m) = χ g • U (g⁻¹) (D m) := by
    have he : D m = m - χ s • U (s⁻¹) m := by
      have e := hm 1
      simp only [T, mul_one, inv_one, map_one, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, one_smul] at e
      exact sub_eq_sub_iff_add_eq_add.mpr e
    have e := hm g
    simp only [T, mul_inv_rev, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp] at e
    rw [he, map_sub, map_smul, smul_sub, ← mul_smul, mul_comm (χ g) (χ s)]
    exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))
  apply sub_eq_zero.mp
  apply hz (D x)
  intro g k
  have ha : ∀ j : G, T (s * j) (U k⁻¹ x) = T j (U k⁻¹ x) := by
    intro j
    rw [comm, comm j, show T (s * j) x = T j x from h j]
  have h1 := aux x h (g⁻¹ * k⁻¹)
  rw [mul_inv_rev, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    aux _ ha, aux x h, inv_inv, inv_inv, map_smul, ← mul_smul] at h1
  have c := congrArg (fun m : M => χ (k * g) • m) h1
  simpa only [← mul_smul, ← map_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel,
    map_one, one_smul] using c
