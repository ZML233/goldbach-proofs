import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullExistence
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullUncollapse
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurableHeight

/-! # Devlin V.4.2 的全高壳坍塌与严格临界点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- `κ` 的内部单射已经进入尾集时，实际壳坍塌回到原 `κ` 层。 -/
theoremₛ sharp_cardinal_hull_uncollapse_l (ZC : M.Models ZFC) {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (above : M.mem ω κ) (layer : Jh_value_d κ C) (a : ((rt_model_l C hn)).Domain)
    (tail : M.MemberSubset U κ)
    (large : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ U) :
    ∃ X F, SharpOrdinalHull_d hn a U X ∧ Mc_iso_d X C F ∧
      ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ ∀ x, Rd_entry_d (j x).val x.val F := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have cut := jh_uncountable_cardinal_height_l ZC hw card above layer
  have height (x : M.Domain) (ox : M.IsOrdinal x) : M.mem x C ↔ M.mem x κ :=
    ⟨fun hx => (cut x).mpr ⟨hx, ox⟩, fun hx => ((cut x).mp hx).1⟩
  have inside : M.MemberSubset U C := fun x hx => ((cut x).mp (tail x hx)).1
  obtain_dep ⟨X, shell⟩ := sharp_ordinal_hull_exists_l Z hw standard card.1 layer a inside
  obtain ⟨_, f⟩ := large
  obtain ⟨_, g⟩ := ZF.exists_inclusionInjection Z I shell.tail
  obtain_dep ⟨F, iso, j, elem, graph⟩ := sharp_hull_uncollapse_l ZC hw card above layer height
    shell.nonempty hn shell.subset shell.elementary_l (ZF.exists_compositionInjection Z I f g)
  exact ⟨X, F, shell, iso, j, elem, graph⟩

/-- 原嵌入固定生成元并移动 `γ`。逆坍塌固定 `γ` 以下，且把 `γ` 送到壳中第一个更大的序数。 -/
theoremₛ SharpOrdinalHull_d.uncollapse_critical_l (Z : M.Models ZF) {U X F : M.Domain}
    {γ : ((rt_model_l C hn)).Domain} (shell : SharpOrdinalHull_d hn γ U X)
    (tr : M.TransitiveSet C) (iso : Mc_iso_d X C F)
    {e j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (source : Pe_d e) (target : Pe_d j)
    (graph : ∀ x, Rd_entry_d (j x).val x.val F) (ord : M.IsOrdinal γ.val)
    (moved : e γ ≠ γ)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedTail : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val U → e x = x) :
    ¬ M.mem γ.val X ∧
      (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → j x = x) ∧
      M.IsOrdinal (j γ).val ∧ M.mem γ.val (j γ).val ∧ M.mem (j γ).val X ∧
      ∀ x, M.mem x X → M.mem x (j γ).val → M.mem x γ.val := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have absent : ¬ M.mem γ.val X := fun hγ => moved (shell.fixed_l source fixedLower fixedTail γ hγ)
  obtain ⟨imageOrd, inShell, notBelow, least⟩ :=
    sharp_uncollapse_cut_l Z tr iso graph target γ ord shell.lower
  have strict : M.mem γ.val (j γ).val := by
    rcases KP.ordinal_trichotomy_l k ord imageOrd with eq | lt | gt
    · exact (absent (eq.symm ▸ inShell)).elim
    · exact lt
    · exact (notBelow gt).elim
  exact ⟨absent, sharp_uncollapse_fixed_l K tr iso graph ord.transitive shell.lower,
    imageOrd, strict, inShell, least⟩

end YesMetaZFC.SetTheory.InnerModel
