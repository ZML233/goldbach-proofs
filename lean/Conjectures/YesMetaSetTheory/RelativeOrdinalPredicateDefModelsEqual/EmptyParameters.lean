import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnion

/-! # Empty parameters and the ordinary Jensen hierarchy -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- With an empty seed the two recursion equations give the same layer at
every internal index. Use the background model's formula induction so that
the comparison also applies to nonstandard models. -/
theoremₛ ja_value_iff_jh_of_empty_seed_l (hM : M.Models KPi) {S a Y : M.Domain}
    (empty : ∀ t, ¬ M.mem t S) : Relative.Ja_value_d S a Y ↔ Jh_value_d a Y := by
  obtain ⟨kp, ind⟩ := KPi.models_iff_l.mp hM
  let φ : UnarySchema 1 := { code := closedₛ .forallE (.imp
    (Relative.ja_value_m (.bound 2) (.bound 1) .newest) (jh_value_m (.bound 1) .newest)) }
  have read b : φ.denote (Relative.ja_env_l S) b ↔
      ∀ X, Relative.Ja_value_d S b X → Jh_value_d b X := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Relative.ja_value_sat_l, jh_value_sat_l] <;> rfl
  have forward : ∀ b X, Relative.Ja_value_d S b X → Jh_value_d b X := by
    intro b
    refine (read b).mp (ind φ (Relative.ja_env_l S) ?_ b)
    intro c ih
    apply (read c).mpr
    intro X hX
    obtain ⟨U, hU⟩ := jh_value_exists_l hM c
    have eq : X = U := by
      apply kp.1.eq_of_same_members
      intro t
      rw [Relative.ja_equation_l S hM hX t, jh_value_equation_l hM hU t]
      constructor
      · rintro (ht | ⟨d, hd, V, hV, Z, hZ, ht⟩)
        · exact (empty t ht).elim
        · exact ⟨d, hd, V, (read d).mp (ih d hd) V hV, Z, hZ, ht⟩
      · rintro ⟨d, hd, V, hV, Z, hZ, ht⟩
        obtain ⟨W, hW⟩ := Relative.ja_value_exists_l S hM d
        have eq : V = W := jh_value_unique_l hM hV ((read d).mp (ih d hd) W hW)
        subst V
        exact Or.inr ⟨d, hd, W, hW, Z, hZ, ht⟩
    exact eq.symm ▸ hU
  refine ⟨forward a Y, fun hY => ?_⟩
  obtain ⟨Z, hZ⟩ := Relative.ja_value_exists_l S hM a
  exact jh_value_unique_l hM (forward a Z hZ) hY ▸ hZ

/-- The union classes of the empty seed hierarchy and the empty predicate
hierarchy both agree with the constructible class in the same background. -/
theoremₛ empty_parameter_membership_l (hM : M.Models KPi) {S x : M.Domain}
    (empty : ∀ t, ¬ M.mem t S) :
    (Relative.La_d S x ↔ L_d x) ∧ (Ja_member_d S x ↔ L_d x) := by
  constructor
  · constructor
    · rintro ⟨a, Y, ⟨ha, hY⟩, hx⟩
      exact ⟨a, Y, ⟨ha, (ja_value_iff_jh_of_empty_seed_l hM empty).mp hY⟩, hx⟩
    · rintro ⟨a, Y, ⟨ha, hY⟩, hx⟩
      exact ⟨a, Y, ⟨ha, (ja_value_iff_jh_of_empty_seed_l hM empty).mpr hY⟩, hx⟩
  · constructor
    · rintro ⟨a, Y, ha, hY, hx⟩
      exact ⟨a, Y, ⟨ha, ja_empty_l hM empty hY⟩, hx⟩
    · rintro ⟨a, Y, ⟨ha, hY⟩, hx⟩
      obtain ⟨Z, hZ⟩ := ja_value_exists_l hM S a
      have eq : Z = Y := jh_value_unique_l hM (ja_empty_l hM empty hZ) hY
      exact ⟨a, Y, ha, eq ▸ hZ, hx⟩

end YesMetaZFC.SetTheory.InnerModel
