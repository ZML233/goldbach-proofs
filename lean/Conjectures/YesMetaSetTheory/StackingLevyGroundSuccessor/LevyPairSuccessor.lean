import Conjectures.YesMetaSetTheory.StackingLevyGroundSuccessor.LevyPairRegular
import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 二元 Lévy 坍缩后的地模型后继

从泛型中的坍缩证书读取实际满射，以最小原像得到反向单射，算出旧后继
的扩张内基数。这个后继严格低于扩张内的基数后继。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (Z : M.Models ZF) (gen : Generic_d M B R z U)


/-- 在接受坍缩证书的泛型中，读取两个地集合之间的实际内部满射。 -/
theoremₛ Collapses_d.surjection_in_generic_l {p b X Y : M.Domain}
    (hp : U p) (hb : U b) (cert : Collapses_d B R z p X Y)
    (e : M.Domain → ((extension_l M Z B R z U)).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M B R z U t (e x)) :
    ∃ f, ((extension_l M Z B R z U)).IsSetFunctionFromTo (kpair_interpretation_l (extension_l M Z B R z U) (extension_ext_l O Z gen) (internal_pair_l O Z gen)) f (e X) (e Y) ∧
      ((extension_l M Z B R z U)).IsSetSurjectiveOnto (kpair_interpretation_l (extension_l M Z B R z U) (extension_ext_l O Z gen) (internal_pair_l O Z gen)) f (e X) (e Y) := by
  obtain_dep ⟨c, T, w, hc, pc, checkT, checkW, forced⟩ := cert
  have gc := gen.upward p c hp hc pc
  have read := check_map_change_l O Z gen hb gc e checks
  let φ : Formula 1 2 := .existsE coll_surj_s.code.erase
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => w), fun _ => w⟩
  let ξ : Env (extension_l M Z B R z U) 2 := ⟨Fin.cases (e X) (fun _ => e Y), fun _ => e Y⟩
  have vals : Env_val_d Z ρ ξ := by
    intro v
    cases v with
    | bound i => exact Fin.cases (read X T checkT) (fun _ => read Y w checkW) i
    | free _ => exact read Y w checkW
  have sat := (forcing_truth_l O Z gen φ coll_surj_s.code.closed ρ ξ vals).mp ⟨p, hp, forced⟩
  obtain_dep ⟨f, hf⟩ := (Formula.satisfies_exists_iff ξ coll_surj_s.code.erase).mp sat
  obtain_dep ⟨fn, onto⟩ := (Formula.satisfies_conj_iff (ξ.push f) fn_body_m onto_body_m).mp hf
  have ext := extension_ext_l O Z gen
  exact ⟨f, (Formula.satisfies_isFunctionFromTo_iff (kpair_interpretation_l (extension_l M Z B R z U) (extension_ext_l O Z gen) (internal_pair_l O Z gen)) ext (ξ.push f) .newest (.bound 1) (.bound 2)).mp fn,
    (Formula.satisfies_isSurjectiveOnto_iff (kpair_interpretation_l (extension_l M Z B R z U) (extension_ext_l O Z gen) (internal_pair_l O Z gen)) (ξ.push f) .newest (.bound 1) (.bound 2)).mp onto⟩

end YesMetaZFC.Model.Forcing.Internal

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {B R : M.Domain} {U : M.Domain → Prop}
variable (C : M.Models ZFC) (O : Cond_order_d M B R B) (gen : Generic_d M B R B U)


/-- Stacking §5 的基数计算。旧 κ 仍正则，旧后继的扩张内基数是旧 κ，
    且旧后继严格低于扩张内的基数后继。 -/
theoremₛ levy_pair_ground_successor_l {ω κ Y b : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (Ysucc : M.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Y κ)
    (conditions : ∀ p, M.mem p B ↔ Levy_pair_cond_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ κ Y p)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hb : U b) (e : M.Domain → ((extension_l M (ZFC.models_zf_l C) B R B U)).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M B R B U t (e x))
    (full : ∀ x y, ((extension_l M (ZFC.models_zf_l C) B R B U)).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (inj : Function.Injective e) :
    ((extension_l M (ZFC.models_zf_l C) B R B U)).IsRegularCardinal (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) (e κ) ∧ ((extension_l M (ZFC.models_zf_l C) B R B U)).IsCardinalOf (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) (e κ) (e Y) ∧
      ∃ η, ((extension_l M (ZFC.models_zf_l C) B R B U)).IsCardinalSuccessor (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) η (e κ) ∧ ((extension_l M (ZFC.models_zf_l C) B R B U)).mem (e Y) η := by
  let ZE := preserves_zf_l O (ZFC.models_zf_l C) gen
  let KE := ZF.modelsKP ZE
  have regE := levy_pair_preserves_regular_l C O gen hw wκ reg conditions order hb e checks full inj
  have ordY := (image_ordinal_kp_iff_l e inj full (ZF.modelsKP (ZFC.models_zf_l C)) KE).mp Ysucc.1.1
  have κY := (image_member_l e inj full).mpr Ysucc.2.1
  have cert := levy_pair_forces_surjection_l (ZFC.models_zf_l C) hw wκ reg.isCardinal ⟨κ, Ysucc.2.1⟩
    conditions order O (gen.proper b hb).1
  obtain_dep ⟨f, fn, onto⟩ := Collapses_d.surjection_in_generic_l O (ZFC.models_zf_l C) gen hb hb cert e checks
  obtain_dep ⟨g, back, _⟩ :=
    ZF.exists_rightInverseInjection_of_surjection_from_ordinal ZE (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) regE.isCardinal.1 fn onto
  have incl := ZF.exists_inclusionInjection ZE (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) (ordY.transitive (e κ) κY)
  have size := ZF.equinumerous_of_cardinalLessOrEqual ZE (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) incl ⟨g, back⟩
  obtain_dep ⟨η, succ, _⟩ := ZF.cardinalSuccessor_existsUnique ZE (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) regE.isCardinal.1
  exact ⟨regE, ⟨regE.isCardinal, size⟩, η, succ, ZF.cardinal_succ_mem_l (kpair_interpretation_l (extension_l M (ZFC.models_zf_l C) B R B U) (extension_ext_l O (ZFC.models_zf_l C) gen) (internal_pair_l O (ZFC.models_zf_l C) gen)) ZE succ ordY ⟨g, back⟩⟩

end YesMetaZFC.Model.Forcing.Internal
