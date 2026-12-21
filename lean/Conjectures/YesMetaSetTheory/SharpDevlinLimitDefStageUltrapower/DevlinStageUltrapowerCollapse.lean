import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageUltrapowerWellFounded
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStagePowerSource
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageConstructibility
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Relations.Collapse
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # Devlin V.4.5–4.7 的原函数商、坍塌和常值图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 将已经良基的原函数商实际坍塌，并将所有常值代表复合到坍塌。
    同一构造从精确可构造代数得到全部内部赋值上的 Łoś 方程。 -/
theoremₛ sharp_devlin_power_collapse_l
    {ω γ height X P U c R G d q C T : M.Domain}
    (hw : M.IsOmega ω) (stage : J_d height X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) height)
    (wHeight : M.mem ω height) (γX : M.mem γ X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (allowed : ∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ)
    (ultra : Rel_ultra_d γ P U) (family : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d γ X g)
    (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T) (wf : Wf_rel_d C T) :
    ∃ a Y f b S π,
      (∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g) ∧
      (∀ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t ω G → ∃ E e D,
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E ω X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e ω C ∧ Rs_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R q t e ∧
        Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω D ∧ ∀ z, M.mem z D →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d z e ↔ ∃ Q, M.mem Q U ∧ ∀ v, M.mem v Q →
            ∃ u, M.mem u E ∧ Pe_assign_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R t u v ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c z u)) ∧
      Wc_iso_d C T Y f ∧ J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) := by
  obtain ⟨field, allRep, theory, uniform⟩ :=
    sharp_devlin_stage_power_source_l ZC hw stage reg wHeight γX src allowed
  have reads g : M.mem g G ↔ L_d g ∧ Fn0_d γ X g :=
    (family g).trans ⟨fun ⟨mem, fn⟩ => ⟨⟨height, X, stage, mem⟩, fn⟩,
      fun ⟨cg, fn⟩ => ⟨allRep g cg fn, fn⟩⟩
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2
  obtain_dep ⟨i, hm, graph⟩ :=
    rs_constant_embedding_l (ZFC.models_zf_l ZC) hw trX src theory uniform γX field ultra family power
  have extX : Wc_ext_d X R := by
    intro x xX y yX eq
    apply (ZFC.models_zf_l ZC).1.eq_of_same_members
    intro u
    exact ⟨fun ux => ((src.2 u y).mp ((eq u (trX x xX u ux)).mp
      ((src.2 u x).mpr ⟨trX x xX u ux, xX, ux⟩))).2.2,
      fun uy => ((src.2 u x).mp ((eq u (trX y yX u uy)).mpr
        ((src.2 u y).mpr ⟨trX y yX u uy, yX, uy⟩))).2.2⟩
  have ext := hm.extensional_l (ZFC.models_zf_l ZC) hw src.1 power.code extX
  obtain_dep ⟨Y, f, iso⟩ := wc_iso_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (ZF.separates_l (ZFC.models_zf_l ZC)) wf ext
  obtain_dep ⟨t, tC⟩ := power.code.2.1
  obtain_dep ⟨y, yY, _⟩ := iso.function.2.1 t tC
  obtain_dep ⟨b, S, dst⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨y, yY⟩
  have collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d b C Y f := by
    apply smap_of_iso_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw power.code dst.1 (iso.bijection_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
    intro r s x y rx sy
    obtain ⟨rC, xY⟩ := iso.function.bound_l rx
    obtain ⟨sC, yY⟩ := iso.function.bound_l sy
    exact (iso.member r rC s sC x xY y yY rx sy).trans
      ⟨fun h => (dst.2 x y).mpr ⟨xY, yY, h⟩, fun h => ((dst.2 x y).mp h).2.2⟩
  obtain_dep ⟨π, map, comp⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hm collapse
  let nx : Nonempty {x // M.mem x X} := ⟨⟨γ, γX⟩⟩
  have vl := sharp_devlin_stage_vl_l ZC hw reg.isCardinal wHeight stage.2 nx
  obtain ⟨a, layer⟩ := sharp_devlin_stage_map_jensen_l ZC hw src dst map
    ⟨⟨y, yY⟩⟩ iso.transitive nx vl
  refine ⟨a, Y, f, b, S, π, reads, ?_, iso, layer, dst, map, ?_⟩
  · exact fun t ht => rs_los_assignment_l (ZFC.models_zf_l ZC) hw trX src theory uniform γX field ultra family power ht
  · intro x y
    refine (comp x y).trans (and_congr_right fun xX => ?_)
    constructor
    · rintro ⟨t, ht, ty⟩
      obtain_dep ⟨_, g, gG, const, gt⟩ := (graph x t).mp ht
      exact ⟨g, t, gG, const, gt, ty⟩
    · rintro ⟨g, t, gG, const, gt, ty⟩
      exact ⟨t, (graph x t).mpr ⟨xX, g, gG, const, gt⟩, ty⟩

/-- 全部内部赋值上的 Łoś 方程和实际良基坍塌共用同一个商。
    从原跨层嵌入构造的测度和最初的常值代表会保留到复合图。 -/
theoremₛ sharp_devlin_stage_collapsed_power_l
    {ω ν α A B cA RA cB RB j γ γ' height X : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (stage : J_d height X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) height) (wHeight : M.mem ω height)
    (γX : M.mem γ X) :
    ∃ P U c R G d q C T a Y f b S π,
      DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R ∧
      (∀ g, M.mem g G ↔ L_d g ∧ Fn0_d γ X g) ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ X U R d G q C T ∧ Wf_rel_d C T ∧
      (∀ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t ω G → ∃ E e D,
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E ω X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e ω C ∧ Rs_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R q t e ∧
        Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω D ∧ ∀ z, M.mem z D →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d z e ↔ ∃ Q, M.mem Q U ∧ ∀ v, M.mem v Q →
            ∃ u, M.mem u E ∧ Pe_assign_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω γ X R t u v ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c z u)) ∧
      Wc_iso_d C T Y f ∧ J_d a Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c b X Y π ∧
      (∀ x y, Rd_entry_d x y π ↔ M.mem x X ∧
        ∃ g t, M.mem g G ∧ Rs_const_d γ x g ∧ Rd_entry_d g t q ∧ Rd_entry_d t y f) := by
  obtain_dep ⟨P, U, c, R, G, d, q, C, T, measure, src, family, power, wf⟩ :=
    sharp_devlin_stage_ultrapower_l ZC hw inf og small source thin trB srcA srcB elem row seed stage γX
  obtain_dep ⟨a, Y, f, b, S, π, reads, los, iso, layer, dst, map, graph⟩ :=
    sharp_devlin_power_collapse_l ZC hw stage reg wHeight γX src measure.constructible_power_l
      measure.ultra family power wf
  exact ⟨P, U, c, R, G, d, q, C, T, a, Y, f, b, S, π, measure, src, reads, power, wf,
    los, iso, layer, dst, map, graph⟩

end YesMetaZFC.SetTheory.InnerModel
