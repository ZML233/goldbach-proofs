import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassDiagonal
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedInitialInclusion
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.CofinalTarget

/-! # Cofinal elementary self-maps of the named Jensen class from one normal measure -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 固定原支撑长度的全类初等映射，逐点读取其实际空支撑图。 -/
theoremₛ Sharp_relative_measured_source_m.support_self_map_l {ω κ U a ℓ : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ)
    (lim : M.IsLimitOrdinal ℓ) :
    ∃ e : (ja_model_l (ZFC.models_zf_l C) a).Domain → (ja_model_l (ZFC.models_zf_l C) a).Domain,
      Pe_d e ∧ (∀ x : (ja_model_l (ZFC.models_zf_l C) a).Domain, M.mem x.val source.X → e x = x) ∧
      M.MemberSubset ℓ (e ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩).val ∧
      ∀ x : (ja_model_l (ZFC.models_zf_l C) a).Domain, Nm_class_image_d C ω κ ℓ U x.val (e x).val := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  let crit : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩
  have card := ed_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1 source.measure.ultra source.measure.nonprincipal source.measure.complete
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  have lowName := v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) rank above) source.real
  obtain_dep ⟨N, W, i, j, elementary, inj, full, cofinal, fixed, cover, graph⟩ :=
    nm_support_class_diagonal_l C source.omega card above lim source.measure rank
  obtain_dep ⟨r, rElem, rVal⟩ := sharp_ja_elementary_l (ZFC.models_zf_l C) W j elementary a
  obtain_dep ⟨back, backElem, _, backVal⟩ := sharp_ja_cofinal_inclusion_l (ZFC.models_zf_l C) W i inj full cofinal (fixed a lowName)
  let e (x : L.Domain) : L.Domain := back (r x)
  have read (x : L.Domain) : (e x).val = i (j x.val) := (backVal (r x)).trans (congrArg i (rVal x))
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro n φ closed ρ
    exact (rElem φ closed ρ).trans (backElem φ closed (image_env_l r ρ))
  · intro x hx
    exact Subtype.ext ((read x).trans (fixed x.val (source.rank_subset_l rank x.val hx)))
  · intro β hβ
    exact Eq.mp (congrArg (M.mem β) (read crit).symm) (cover β hβ)
  · intro x
    exact Eq.mp (congrArg (Nm_class_image_d C ω κ ℓ U x.val) (read x).symm) (graph x.val)

/-- Increasing the internal support length moves the original critical point arbitrarily high.
    All these maps fix the same source elementwise, including the original name. -/
theoremₛ Sharp_relative_measured_source_m.cofinal_self_maps_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ) :
    ∀ β, M.IsOrdinal β →
      ∃ e : (ja_model_l (ZFC.models_zf_l C) a).Domain → (ja_model_l (ZFC.models_zf_l C) a).Domain,
        Pe_d e ∧ (∀ x : (ja_model_l (ZFC.models_zf_l C) a).Domain, M.mem x.val source.X → e x = x) ∧
        M.mem β (e ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩).val := by
  intro β oβ
  obtain_dep ⟨ℓ, add, _⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) β (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C)))
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) oβ).limit_value
    (source.omega.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l C))) add
  obtain_dep ⟨zero, empty, zeroω⟩ := source.omega.1.1
  have βℓ := (ZF.ordinalAddition_mem_iff (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C))) add).mpr
    (.inr ⟨zero, zeroω, (ZF.ordinalAddition_zero_iff (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) empty).mpr rfl⟩)
  obtain ⟨e, elementary, fixed, covering, _⟩ := source.support_self_map_l C above lim
  exact ⟨e, elementary, fixed, covering β βℓ⟩

end YesMetaZFC.SetTheory.InnerModel
