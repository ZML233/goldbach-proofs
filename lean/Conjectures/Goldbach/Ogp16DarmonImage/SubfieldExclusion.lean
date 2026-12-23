import Mathlib

noncomputable section
namespace Large
open Matrix
open scoped MatrixGroups

namespace Descent
variable {k : Type} [Field k] [Finite k]

-- A generator detects the base field.
theorem of_fixed (F : Subfield k) [Fintype F] {x : k}
    (hx : FiniteField.frobeniusAlgEquivOfAlgebraic F k x = x) : x ∈ F := by
  have h : x ∈ Set.range (algebraMap F k) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro f
    obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F k).2 f
    have step (n : ℕ) : (FiniteField.frobeniusAlgEquivOfAlgebraic F k ^ n) x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih]
    exact step i.val
  obtain ⟨a, rfl⟩ := h
  exact a.property

-- The determinant of the conjugated matrix is already in the base field.
-- If the projective class is rational, Frobenius can therefore change only the sign.
omit [Finite k] in
theorem sign (F : Subfield k) (σ : Gal(k/F)) (M : Matrix (Fin 2) (Fin 2) k)
    (hne : M.det ≠ 0) (hdet : σ M.det = M.det)
    (h : ∃ t : k, t ≠ 0 ∧ ∀ i j, t * M i j ∈ F) :
    σ.toRingHom.mapMatrix M = M ∨ σ.toRingHom.mapMatrix M = -M := by
  obtain ⟨t, ht, he⟩ := h
  have eq : σ.toRingHom.mapMatrix (t • M) = t • M := by
    ext i j
    exact σ.commutes (⟨t * M i j, he i j⟩ : F)
  have hd := (σ.toRingHom.map_det (t • M)).trans (congrArg Matrix.det eq)
  change σ (t • M).det = (t • M).det at hd
  rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow, hdet] at hd
  have hmul : σ t • σ.toRingHom.mapMatrix M = t • M := by
    rw [← eq]
    ext i j
    exact (map_mul σ (t : k) (M i j)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hne hd) with h | h
  · left
    rw [h] at hmul
    exact smul_right_injective _ ht hmul
  · right
    rw [h, neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at hmul
    exact smul_right_injective _ ht hmul

omit [Finite k] in
theorem sign_index {G : Type} [Group G] (A : G →* Matrix (Fin 2) (Fin 2) k)
    (f : k →+* k) (h : ∀ g, f.mapMatrix (A g) = A g ∨ f.mapMatrix (A g) = -(A g)) :
    ∃ J : Subgroup G, J.index ≤ 2 ∧ ∀ g ∈ J, f.mapMatrix (A g) = A g := by
  let J : Subgroup G :=
    { carrier := {g | f.mapMatrix (A g) = A g}
      one_mem' := by change f.mapMatrix (A 1) = A 1; rw [map_one, map_one]
      mul_mem' := by
        intro a b ha hb
        change f.mapMatrix (A a) = A a at ha
        change f.mapMatrix (A b) = A b at hb
        change f.mapMatrix (A (a*b)) = _
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change f.mapMatrix (A a) = A a at ha
        change f.mapMatrix (A a⁻¹) = _
        apply left_inv_eq_right_inv (a := A a)
        · rw [← ha, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
        · rw [← map_mul, mul_inv_cancel, map_one] }
  refine ⟨J, ?_, fun _ h ↦ h⟩
  by_cases hall : ∀ g, g ∈ J
  · have htop : J = ⊤ := eq_top_iff.mpr fun g _ ↦ hall g
    rw [htop, Subgroup.index_top]
    decide
  obtain ⟨a, ha⟩ := not_forall.mp hall
  refine (Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨a, ha, fun b ↦ ?_⟩).le
  by_cases hb : b ∈ J
  · exact Or.inr hb
  left
  change f.mapMatrix (A (b * a)) = A (b * a)
  rw [map_mul, map_mul, (h b).resolve_left hb, (h a).resolve_left ha, neg_mul_neg]

-- Conjugate F² back into the original plane as a proper additive subgroup.
omit [Finite k] in
theorem subplane (F : Subfield k) (hne : F ≠ ⊤) (C : GL (Fin 2) k)
    {H : Subgroup (GL (Fin 2) k)} (J : Subgroup H)
    (hJ : ∀ g : H, g ∈ J → ∀ i j, (C * g.val * C⁻¹).val i j ∈ F) :
    ∃ V : AddSubgroup (Fin 2 → k), V ≠ ⊥ ∧ V ≠ ⊤ ∧
      ∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V := by
  let V : AddSubgroup (Fin 2 → k) :=
    { toAddSubmonoid := AddSubmonoid.mk (AddSubsemigroup.mk {x | ∀ i, (C.val *ᵥ x) i ∈ F} (by
        intro a b ha hb i
        rw [mulVec_add, Pi.add_apply]
        exact F.add_mem (ha i) (hb i))) (by
        intro i
        rw [mulVec_zero]
        exact F.zero_mem)
      neg_mem' := by
        intro a ha i
        rw [mulVec_neg, Pi.neg_apply]
        exact F.neg_mem (ha i) }
  have inv (v : Fin 2 → k) : C.val *ᵥ ((C⁻¹).val *ᵥ v) = v := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro h
    have hv : (C⁻¹).val *ᵥ (1 : Fin 2 → k) ∈ V := by
      intro i
      rw [inv]
      exact F.one_mem
    have hv0 := AddSubgroup.mem_bot.mp (h ▸ hv)
    have hc := inv 1
    rw [hv0, mulVec_zero] at hc
    exact zero_ne_one hc
  · intro h
    apply hne
    apply eq_top_iff.mpr
    intro x _
    have hx : (C⁻¹).val *ᵥ (fun _ : Fin 2 ↦ x) ∈ V := by rw [h]; exact AddSubgroup.mem_top _
    change ∀ i, (C.val *ᵥ ((C⁻¹).val *ᵥ (fun _ ↦ x))) i ∈ F at hx
    rw [inv] at hx
    exact hx 0
  · intro g hg v hv i
    have he : C.val *ᵥ (g.val.val *ᵥ v) =
        (C * g.val * C⁻¹).val *ᵥ (C.val *ᵥ v) := by
      rw [Units.val_mul, Units.val_mul, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc (C.val * g.val.val), Units.inv_mul, Matrix.mul_one]
    rw [he, mulVec, dotProduct]
    exact F.sum_mem fun r _ ↦ F.mul_mem (hJ g hg i r) (hv r)

end Descent

theorem exclude_subfield {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (H : Subgroup (GL (Fin 2) k))
    (det : ∀ g : H, ∃ a : ZMod p, g.val.val.det = algebraMap (ZMod p) k a)
    (irr : ∀ J : Subgroup H, J.index ≤ 12 → ∀ V : AddSubgroup (Fin 2 → k),
      (∀ g : H, g ∈ J → ∀ v ∈ V, g.val.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ¬ ∃ F : Subfield k, F ≠ ⊤ ∧ ∃ C : GL (Fin 2) k,
      ∀ g ∈ H, ∃ t : k, t ≠ 0 ∧ ∀ i j, t * (C * g * C⁻¹).val i j ∈ F := by
  rintro ⟨F, hF, C, hc⟩
  let _ := Fintype.ofFinite F
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F k
  let A : H →* Matrix (Fin 2) (Fin 2) k :=
    (Units.coeHom _).comp ((MulAut.conj C).toMonoidHom.comp H.subtype)
  have fix (x : ZMod p) : σ (algebraMap (ZMod p) k x) = algebraMap (ZMod p) k x := by
    exact DFunLike.congr_fun
      (Subsingleton.elim (σ.toRingHom.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)) x
  have hs (g : H) : σ.toRingHom.mapMatrix (A g) = A g ∨ σ.toRingHom.mapMatrix (A g) = -(A g) := by
    have hd : (A g).det = g.val.val.det := Matrix.det_units_conj C g.val.val
    obtain ⟨a, ha⟩ := det g
    exact Descent.sign F σ (A g) (hd ▸ g.val.det_ne_zero)
      (by rw [hd, ha, fix]) (hc g.val g.property)
  obtain ⟨J, hj, hfix⟩ := Descent.sign_index A σ.toRingHom hs
  obtain ⟨V, hv, hv', hinv⟩ := Descent.subplane F hF C J (fun g hg i j ↦
    Descent.of_fixed F (congrArg (fun M ↦ M i j) (hfix g hg)))
  exact (irr J (le_trans hj (by decide)) V hinv).elim hv hv'

end Large
end
