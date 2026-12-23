import Conjectures.Goldbach.Ogp16DarmonImage.WildLine

/-!
Normalizing a p-element and a moved line, following the invariant-line
argument for GL₂ over the prime field in Luke Sernau's Lib.Group.Dickson
(abc-lean, Copyright 2026 Anthropic, PBC, Apache-2.0). We keep the
normalizing conjugation over the given finite field.
-/

noncomputable section
namespace Large.Wild
open Matrix MulAction
open scoped MatrixGroups Classical
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem cols {v w : Fin 2 → k} (hv : v ≠ 0)
    (hw : ¬ ∃ t : k, t • v = w) :
    ∃ B : GL (Fin 2) k, B.val *ᵥ rep none = v ∧ B.val *ᵥ rep (some 0) = w := by
  let A := !![v 0, w 0; v 1, w 1]
  have hd : A.det ≠ 0 := by
    intro h
    have he : v 0 * w 1 - w 0 * v 1 = 0 := by simpa [A, det_fin_two] using h
    apply hw
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h' => hv (funext (Fin.forall_fin_two.mpr ⟨h0,h'⟩))
      have hw0 : w 0 = 0 := by
        apply (mul_eq_zero.mp (show w 0 * v 1 = 0 by simpa [h0] using he)).resolve_right h1
      refine ⟨w 1 / v 1, funext (Fin.forall_fin_two.mpr ?_)⟩
      simp [h0, hw0, h1]
    · refine ⟨w 0 / v 0, funext (Fin.forall_fin_two.mpr ?_)⟩
      simp [h0]
      field_simp
      linear_combination -he
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hd, ?_, ?_⟩
  · change A *ᵥ rep none = v
    ext i
    fin_cases i <;> simp [A, rep, mulVec, dotProduct, Fin.sum_univ_two]
  · change A *ᵥ rep (some 0) = w
    ext i
    fin_cases i <;> simp [A, rep, mulVec, dotProduct, Fin.sum_univ_two]

private theorem in_basis (g B : GL (Fin 2) k) {x y : Fin 2 → k}
    (h : g.val *ᵥ (B.val *ᵥ x) = B.val *ᵥ y) :
    (MulAut.conj B⁻¹ g).val *ᵥ x = y := by
  rw [MulAut.conj_apply, inv_inv, Units.val_mul, Units.val_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec, Units.inv_mul, one_mulVec]

private theorem upper_of_order {u : GL (Fin 2) k} (hu : orderOf u = p)
    (fix : u.val *ᵥ rep none = rep none) : ∃ t ≠ 0, u = shift t := by
  obtain ⟨pow,ne⟩ := orderOf_eq_prime_iff.mp hu
  have det : u.val.det = 1 := by
    have hp : u.val.det ^ p = 1 := by
      simpa using congrArg (fun g : GL (Fin 2) k => g.val.det) pow
    apply sub_eq_zero.mp
    by_contra h
    exact pow_ne_zero p h (by rw [sub_pow_char, hp, one_pow, sub_self])
  have a : u.val 0 0 = 1 := by
    simpa [mulVec,dotProduct,Fin.sum_univ_two,rep] using congrFun fix 0
  have c : u.val 1 0 = 0 := by
    simpa [mulVec,dotProduct,Fin.sum_univ_two,rep] using congrFun fix 1
  have d : u.val 1 1 = 1 := by simpa [det_fin_two,a,c] using det
  have eq : u = shift (u.val 0 1) := by
    apply Units.ext
    change u.val = !![1,u.val 0 1;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,c,d]
  refine ⟨_, ?_, eq⟩
  intro ht
  rw [ht] at eq
  apply ne
  rw [eq]
  apply Units.ext
  change !![1,(0:k);0,1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem adjust {t : k} (ht : t ≠ 0) :
    ∃ D : GL (Fin 2) k, MulAut.conj D (shift t) = shift 1 ∧
      rho D none = none ∧ rho D (some 0) = some 0 := by
  let D : GL (Fin 2) k := GeneralLinearGroup.mkOfDetNeZero !![1,0;0,t] (by simpa [det_fin_two])
  refine ⟨D, ?_, (rho_none_iff D).mpr rfl, ?_⟩
  · rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change !![1,0;0,t] * !![1,t;0,1] = !![1,1;0,1] * !![1,0;0,t]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · rw [rho_aff (g := D) (by rfl)]
    change some (1/t*0+0/t) = _
    simp

theorem normalize [Finite k] (H : Subgroup (GL (Fin 2) k)) (pd : p ∣ Nat.card H)
    (moves : ∀ v : Fin 2 → k, v ≠ 0 → ∃ g ∈ H, ¬∃ t : k, t • v = g.val *ᵥ v) :
    ∃ C : GL (Fin 2) k, shift 1 ∈ H.map (MulAut.conj C).toMonoidHom ∧
      ∃ g ∈ H.map (MulAut.conj C).toMonoidHom, rho g none = some 0 := by
  let := Fintype.ofFinite k
  obtain ⟨⟨u,hu⟩, order⟩ := exists_prime_orderOf_dvd_card' p pd
  rw [Subgroup.orderOf_mk] at order
  have size : p ∣ Fintype.card (Fin 2 → k) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact dvd_pow ((CharP.cast_eq_zero_iff k p _).mp (FiniteField.cast_card_eq_zero k)) (by decide)
  obtain ⟨v,hv,vne⟩ : ∃ v : Fin 2 → k, u • v = v ∧ v ≠ 0 :=
    Equiv.Perm.exists_fixed_point_of_prime' (p := p) (n := 1) (σ := toPermHom _ _ u) size
      (by rw [← map_pow, pow_one, (orderOf_eq_prime_iff.mp order).1, map_one]) (smul_zero u)
  obtain ⟨g,hg,hm⟩ := moves v vne
  obtain ⟨B,hb,hb'⟩ := cols vne hm
  have fix : (MulAut.conj B⁻¹ u).val *ᵥ rep none = rep none :=
    in_basis u B (by rw [hb]; exact hv)
  obtain ⟨t,ht,et⟩ := upper_of_order ((MulAut.conj B⁻¹).orderOf_eq u |>.trans order) fix
  have go : rho (MulAut.conj B⁻¹ g) none = some 0 := by
    change chart ((MulAut.conj B⁻¹ g).val *ᵥ rep none) = _
    rw [in_basis g B (y := rep (some 0)) (x := rep none) (by rw [hb, hb']), chart_rep]
  obtain ⟨D,he,hd0,hd1⟩ := adjust ht
  have comp (a : GL (Fin 2) k) : MulAut.conj (D * B⁻¹) a =
      MulAut.conj D (MulAut.conj B⁻¹ a) := by rw [map_mul]; rfl
  refine ⟨D*B⁻¹, ⟨u,hu,(comp u).trans (by rw [et,he])⟩, _, ⟨g,hg,rfl⟩, ?_⟩
  change rho (MulAut.conj (D * B⁻¹) g) none = _
  rw [comp, MulAut.conj_apply, map_mul, map_mul, map_inv rho, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, show (rho D)⁻¹ none = none from (rho D).symm_apply_eq.mpr hd0.symm, go, hd1]

end Large.Wild
end
