import Mathlib

theorem Conjectures.Bsd.ClosureAbelianSubextension : (by
  classical
  exact
    ∀ {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K] (g : K ≃ₐ[ℚ] K),
          ∃ (L : IntermediateField ℚ ℂ) (h : L ≤ K), NumberField L ∧
            letI : Algebra L K := (IntermediateField.inclusion h).toRingHom.toAlgebra
            (∀ x y : K ≃ₐ[L] K, x * y = y * x) ∧
            ∃ x : K ≃ₐ[L] K, ∀ a : K, x a = g a) := by
  classical
  intro K _ _ g
  let H : Subgroup (K ≃ₐ[ℚ] K) := Subgroup.zpowers g
  let F : IntermediateField ℚ K := IntermediateField.fixedField H
  let L : IntermediateField ℚ ℂ := IntermediateField.lift F
  have hL : L ≤ K := IntermediateField.lift_le F
  refine ⟨L, hL, ?_, ?_⟩
  · haveI : NumberField F := inferInstance
    exact NumberField.of_ringEquiv F L (IntermediateField.liftAlgEquiv (E := K) F).toRingEquiv
  · letI : Algebra L K := (IntermediateField.inclusion hL).toRingHom.toAlgebra
    constructor
    · intro x y
      letI : IsScalarTower ℚ L K := by
        refine IsScalarTower.of_algebraMap_eq' ?_
        ext r
        rfl
      have memH : ∀ z : K ≃ₐ[L] K, z.restrictScalars ℚ ∈ H := by
        intro z
        rw [← IntermediateField.fixingSubgroup_fixedField (F := ℚ) (E := K) H]
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro a ha
        change z a = a
        let af : F := ⟨a, ha⟩
        let al : L := IntermediateField.liftAlgEquiv (E := K) F af
        have hal : (al : ℂ) = (a : ℂ) := by
          change ((IntermediateField.liftAlgEquiv (E := K) F af : L) : ℂ) = (a : ℂ)
          rw [IntermediateField.liftAlgEquiv_apply]
        have hinc : (IntermediateField.inclusion hL al : K) = a := by
          ext
          exact hal
        have hfix : z (IntermediateField.inclusion hL al) = IntermediateField.inclusion hL al := by
          change z (algebraMap L K al) = algebraMap L K al
          exact z.commutes al
        rw [← hinc]
        exact hfix
      have hx := memH x
      have hy := memH y
      have hcommH : ∀ a b : K ≃ₐ[ℚ] K, a ∈ H → b ∈ H → a * b = b * a := by
        intro a b ha hb
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hb
        rw [← hm, ← hn]
        exact zpow_mul_comm g m n
      apply AlgEquiv.restrictScalars_injective ℚ (S := L)
      change x.restrictScalars ℚ * y.restrictScalars ℚ = y.restrictScalars ℚ * x.restrictScalars ℚ
      exact hcommH (x.restrictScalars ℚ) (y.restrictScalars ℚ) hx hy
    · let x : K ≃ₐ[L] K :=
        { g with
          commutes' := by
            intro al
            obtain ⟨af, rfl⟩ :=
              (IntermediateField.liftAlgEquiv (E := K) F).surjective al
            change g (algebraMap L K (IntermediateField.liftAlgEquiv (E := K) F af)) =
              algebraMap L K (IntermediateField.liftAlgEquiv (E := K) F af)
            change g (IntermediateField.inclusion hL (IntermediateField.liftAlgEquiv (E := K) F af)) =
              IntermediateField.inclusion hL (IntermediateField.liftAlgEquiv (E := K) F af)
            have hinc_eq :
                (IntermediateField.inclusion hL (IntermediateField.liftAlgEquiv (E := K) F af) : K) =
                  af.1 := by
              ext
              change ((IntermediateField.liftAlgEquiv (E := K) F af : L) : ℂ) = ((af.1 : K) : ℂ)
              rw [IntermediateField.liftAlgEquiv_apply]
            rw [hinc_eq]
            have hfixg : g (af.1 : K) = af.1 := by
              have hm := (IntermediateField.mem_fixedField_iff H (af.1 : K)).mp af.2
              exact hm g (Subgroup.mem_zpowers g)
            exact hfixg }
      exact ⟨x, fun a => rfl⟩
