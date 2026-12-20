import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickClubIntersection

/-! # 闭无界集的共尾度切片 -/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 高度的共尾度严格大于 τ 时，club 在任一下界以上含共尾度为 τ 的点。 -/
private theoremₛ club_cf_point_above_l (Z : M.Models ZF) {δ κ τ D β}
    (hcf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (τsmall : M.mem τ κ) (club : Oc_club_d δ D) (βδ : M.mem β δ) :
    ∃ α, M.mem α D ∧ M.mem β α ∧ M.IsCofinality I τ α := by
  obtain ⟨_, sequence⟩ := hcf.hasCofinalSequence
  have δord := sequence.isLimitOrdinal.1
  obtainₛ T, tail := ⟪α ∈ D | β ∈ α⟫
  have subset : M.MemberSubset T δ := fun α hα => club.1.1 α ((tail α).mp hα).1
  have tailUnbounded : Oc_unbounded_d δ T := by
    have above {bound γ} (hbound : M.mem bound δ) (γle : γ = bound ∨ M.mem γ bound)
        (βle : β = bound ∨ M.mem β bound) : ∃ α, M.mem α T ∧ M.mem γ α := by
      obtain ⟨α, αD, boundα⟩ := club.2 bound hbound
      have αord := δord.mem (club.1.1 α αD)
      have βα := βle.elim (fun eq => eq.symm ▸ boundα) (αord.transitive bound boundα β)
      have γα := γle.elim (fun eq => eq.symm ▸ boundα) (αord.transitive bound boundα γ)
      exact ⟨α, (tail α).mpr ⟨αD, βα⟩, γα⟩
    intro γ γδ
    rcases δord.compare_eq_l Z.1 γδ βδ with eq | γβ | βγ
    · exact above βδ (Or.inl eq) (Or.inl rfl)
    · exact above βδ (Or.inr γβ) (Or.inl rfl)
    · exact above γδ (Or.inl rfl) (Or.inr βγ)
  have tailClosed : Oc_closed_d δ T := by
    refine ⟨subset, fun α αδ acc => (tail α).mpr ⟨?_, ?_⟩⟩
    · apply club.1.2 α αδ
      exact ⟨acc.1.imp (fun ξ h => ⟨h.1, ((tail ξ).mp h.2).1⟩),
        fun γ γα => (acc.2 γ γα).imp (fun ξ h => ⟨h.1, h.2.1, ((tail ξ).mp h.2.2).1⟩)⟩
    · obtain ⟨ξ, ξα, ξT⟩ := acc.1
      exact (δord.mem αδ).transitive ξ ξα β ((tail ξ).mp ξT).2
  obtain ⟨f, cf, normal, selection⟩ := ZF.cf_normal_cofinal_l I Z hcf subset tailUnbounded
  have function := cf.isSetFunctionFromTo
  obtain ⟨α, _, τα⟩ := function.2.2 τ τsmall
  obtain ⟨F, _, _, _, initial⟩ := ZF.cf_normal_prefix_l I cf normal regular.isLimitOrdinal τα
  obtainₛ ran, graph := ⟪ranₛ(f)⟫ via function
  have values := oc_normal_range_subset_l I Z cf normal graph tailClosed selection
  have αT := values α ((graph α).mpr ⟨τ, τα⟩)
  obtain ⟨μ, μcf⟩ := ZF.cofinality_exists_l I Z initial.isLimitOrdinal
  have nond : M.IsCofinalNondecreasingOrdinalSequence I F τ α :=
    ⟨initial.isLimitOrdinal,
      ⟨initial.isIncreasing.1, fun i hi j hj ij x y ix jy =>
        Or.inr (initial.isIncreasing.2 i hi j hj ij x y ix jy)⟩,
      initial.isLimit, fun i hi x ix => initial.value_mem hi ix⟩
  have same := nond.cofinality_eq_lengthCofinality Z I regular μcf
  exact ⟨α, ((tail α).mp αT).1, ((tail α).mp αT).2, same.symm ▸ μcf⟩

/-- 闭无界集的共尾度 τ 切片是 τ-闭无界的实际集合。 -/
theoremₛ tau_club_cofinality_trace_l (Z : M.Models ZF) {δ κ τ D}
    (cf : M.IsCofinality I κ δ) (regular : M.IsRegularCardinal I τ)
    (small : M.mem τ κ) (club : Oc_club_d δ D) :
    ∃ T, (∀ η, M.mem η T ↔ M.mem η D ∧ M.IsCofinality I τ η) ∧ Oc_unbounded_d δ T ∧
      ∀ η, M.mem η δ → M.IsCofinality I τ η → Oc_acc_d T η → M.mem η T := by
  obtainₛ T, spec := ⟪η ∈ D | Formula.satisfies_isCofinality_iff(τ, η)⟫ using I
  refine ⟨T, spec, ?_, ?_⟩
  · intro β βδ
    obtain ⟨η, ηD, βη, ηcf⟩ := club_cf_point_above_l I Z cf regular small club βδ
    exact ⟨η, (spec η).mpr ⟨ηD, ηcf⟩, βη⟩
  · intro η ηδ ηcf acc
    have sub : M.MemberSubset T D := fun γ hγ => ((spec γ).mp hγ).1
    have accD : Oc_acc_d D η :=
      ⟨acc.1.imp (fun γ hγ => ⟨hγ.1, sub γ hγ.2⟩),
        fun β hβ => (acc.2 β hβ).imp (fun γ hγ => ⟨hγ.1, hγ.2.1, sub γ hγ.2.2⟩)⟩
    exact (spec η).mpr ⟨club.1.2 η ηδ accD, ηcf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
