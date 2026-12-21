import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageShortIntersection
import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.DerivedConstructibleCompleteness
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # Devlin V.4.7(i) 的可构造纤维族 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_l_full_l (a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (x : M.Domain) :
    M.mem x a.val ↔ ∃ b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem b a ∧ b.val = x :=
  ⟨fun hx => ⟨⟨x, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a.property hx⟩, hx, rfl⟩,
    fun ⟨_, hx, eq⟩ => eq ▸ hx⟩

include ZC in
/-- 所有纤维补集用 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的替代收集到同一可构造图。背景中只读回该图及精确的补集方程。 -/
private theoremₛ devlin_stage_complement_family_l {γ v g : M.Domain}
    (oγ : M.IsOrdinal γ) (vγ : M.mem v γ) (cg : L_d g) :
    ∃ F B, L_d F ∧ Fn0_d v B F ∧ ∀ i E, Rd_entry_d i E F →
      L_d E ∧ ∀ x, M.mem x E ↔ M.mem x γ ∧ ¬ Rd_entry_d x i g := by
  let a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨γ, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ⟩
  let b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨v, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (oγ.mem vγ)⟩
  let f : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨g, cg⟩
  have native : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Models ZF := (l_model_zf_l (ZFC.models_zf_l ZC))
  obtainₛ P, pow := ⟪𝒫(a)⟫ via (l_model_zf_l (ZFC.models_zf_l ZC))
  obtainₛ F, fn, read := ⟪i ∈ b ↦ E ∈ P | ∀ x, x ∈ E ↔ x ∈ a ∧ ¬ rd_entry0_sat_l(x, i, f)⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  case total =>
    intro i _
    obtainₛ D, cut := ⟪x ∈ a | ¬ rd_entry0_sat_l(x, i, f)⟫ via (l_model_zf_l (ZFC.models_zf_l ZC))
    exact ⟨D, cut⟩
  case unique =>
    intro i _ E D hE hD
    exact (l_model_zf_l (ZFC.models_zf_l ZC)).1.eq_of_same_members E D (fun x => (hE x).trans (hD x).symm)
  case bound =>
    intro i E _ hE
    exact (pow E).mpr (fun x hx => ((hE x).mp hx).1)
  let image : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain := Subtype.val
  have inj : Function.Injective image := fun _ _ h => Subtype.ext h
  have fnM : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F.val v P.val :=
    KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) image inj (devlin_l_full_l ZC) fn
  refine ⟨F.val, P.val, F.property, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fnM, fun i E row => ?_⟩
  let i₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨i, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) b.property (fnM.input_mem_of_pairMember row)⟩
  let E₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨E, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) P.property (fnM.output_mem_of_pairMember row)⟩
  have row₀ := (SharpDerivedLMeasure_m.entry_background_l (Z := (ZFC.models_zf_l ZC)) i₀ E₀ F).mpr row
  have spec := ((read i₀ E₀).mp row₀).2
  refine ⟨E₀.property, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let x₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) E₀.property hx⟩
    exact ⟨((spec x₀).mp hx).1, fun hit =>
      ((spec x₀).mp hx).2 ((SharpDerivedLMeasure_m.entry_background_l (Z := (ZFC.models_zf_l ZC)) x₀ i₀ f).mpr hit)⟩
  · rintro ⟨hx, miss⟩
    let x₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a.property hx⟩
    exact (spec x₀).mpr ⟨hx, fun hit =>
      miss ((SharpDerivedLMeasure_m.entry_background_l (Z := (ZFC.models_zf_l ZC)) x₀ i₀ f).mp hit)⟩

include ZC in
/-- 沿同一相对超滤反证。各纤维的补集由 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的替代组成一个原短图，
    短交与原大集相交，故至少有一个大纤维。 -/
theoremₛ sharp_devlin_source_small_fiber_l {γ P U v g V : M.Domain}
    (oγ : M.IsOrdinal γ) (vγ : M.mem v γ)
    (allowed : ∀ E, M.mem E P ↔ L_d E ∧ M.MemberSubset E γ)
    (ultra : Rel_ultra_d γ P U)
    (short : ∀ F, L_d F → Fn0_d v U F → ∃ H, L_d H ∧ M.mem H U ∧
      ∀ x, M.mem x H ↔ M.mem x γ ∧ ∀ i s, Rd_entry_d i s F → M.mem x s)
    (cg : L_d g) (large : M.mem V U)
    (values : ∀ x, M.mem x V → ∃ i, M.mem i v ∧ Rd_entry_d x i g) :
    ∃ i H, M.mem i v ∧ M.mem H U ∧ ∀ x, M.mem x H → Rd_entry_d x i g := by
  classical
  apply Classical.byContradiction
  intro missing
  obtain_dep ⟨F, B₀, cF, fn, cuts⟩ := devlin_stage_complement_family_l ZC oγ vγ cg
  have largeRow i E (row : Rd_entry_d i E F) : M.mem E U := by
    obtain ⟨cE, cut⟩ := cuts i E row
    have EP := (allowed E).mpr ⟨cE, fun x hx => ((cut x).mp hx).1⟩
    obtain_dep ⟨H, HP, hH⟩ := ultra.field.diff E EP
    apply Classical.byContradiction
    intro notLarge
    have HU := (ultra.complement_l EP HP hH).mpr notLarge
    apply missing
    refine ⟨i, H, (fn.bound_l row).1, HU, fun x hx => ?_⟩
    obtain ⟨xγ, xE⟩ := (hH x).mp hx
    exact Classical.byContradiction (fun miss => xE ((cut x).mpr ⟨xγ, miss⟩))
  have fnU : Fn0_d v U F := fn.retarget_l largeRow
  obtain_dep ⟨H, _, HU, hH⟩ :=
    short F cF fnU
  obtain_dep ⟨D, DU, DV, DH⟩ := ultra.base.meet V H large HU
  obtain ⟨x, hx⟩ := ultra.proper D DU
  obtain ⟨i, iv, gi⟩ := values x (DV x hx)
  obtain_dep ⟨E, _, row⟩ := fnU.2.1 i iv
  have xE := ((hH x).mp (DH x hx)).2 i E row
  exact (((cuts i E row).2 x).mp xE).2 gi

/-- 在大集上落入小序数的构造性代表有一个大纤维。短交使用原异层图的同一测度。 -/
theoremₛ sharp_devlin_stage_small_fiber_l {ω ν α A B j γ γ' P U v g V : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (d : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j) (vγ : M.mem v γ)
    (cg : L_d g) (large : M.mem V U)
    (values : ∀ x, M.mem x V → ∃ i, M.mem i v ∧ Rd_entry_d x i g) :
    ∃ i H, M.mem i v ∧ M.mem H U ∧ ∀ x, M.mem x H → Rd_entry_d x i g :=
  sharp_devlin_source_small_fiber_l ZC oγ vγ d.constructible_power_l d.ultra
    (fun _ cF fnU => sharp_devlin_stage_short_intersection_l ZC hw inf thin oγ small d fixed vγ cF fnU)
    cg large values

include ZC in
/-- 恒等图在 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 内生成，背景的函数图逐行读取同一条对角线。 -/
theoremₛ sharp_devlin_stage_identity_l {γ : M.Domain} (oγ : M.IsOrdinal γ) :
    ∃ f, L_d f ∧ Fn0_d γ γ f ∧ ∀ x, M.mem x γ → Rd_entry_d x x f := by
  let a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨γ, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ⟩
  have native : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Models ZF := (l_model_zf_l (ZFC.models_zf_l ZC))
  obtainₛ F, ident, read := ⟪x ∈ a ↦ y ∈ a | x = y⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  let image : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain := Subtype.val
  have inj : Function.Injective image := fun _ _ h => Subtype.ext h
  have fn := KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) image inj (devlin_l_full_l ZC) ident
  refine ⟨F.val, F.property, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fn, fun x hx => ?_⟩
  let x₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨x, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (oγ.mem hx)⟩
  exact (SharpDerivedLMeasure_m.entry_background_l (Z := (ZFC.models_zf_l ZC)) x₀ x₀ F).mp
    ((read x₀ x₀).mpr ⟨hx, rfl⟩)

end YesMetaZFC.SetTheory.InnerModel
