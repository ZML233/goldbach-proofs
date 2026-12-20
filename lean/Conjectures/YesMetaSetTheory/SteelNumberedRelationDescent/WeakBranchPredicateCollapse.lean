import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitRaw
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax

/-! # 带谓词分支的隶属直极限

带标号商同时保存隶属边和对角线上的谓词。把对角边从良基性检验中移开，
再沿同一坍塌图恢复谓词。原树可以分岔，选中分支也可以有界。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 从分支上的传递阶段读出商的纯隶属关系。纯隶属商良基时，坍塌图也读回对角谓词。 -/
theorem it_tagged_predicate_collapse_l {α B Q D L G A p H R q C S : M.Domain}
    (family : Fn0_d α D Q)
    (stages : ∀ i, M.mem i B → ∃ c X V W, Rd_entry_d i c Q ∧
      M.TransitiveSet X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V W)
    (system : It_system_d B L Q G A p H R)
    (quotient : Di_limit_d A p H R q C S) (nonempty : ∃ x, M.mem x C) :
    ∃ E, Di_mem_d C S E ∧ Wc_ext_d C E ∧
      (Wf_rel_d C E ↔ ∃ Y F V e W,
        Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y V W ∧
        ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
          (Rd_entry_d a b S ↔ Rd_entry_d x y W)) := by
  obtain ⟨E, pure⟩ := di_mem_exists_l (ZF.modelsKP Z) C S
  have ext : Wc_ext_d C E := di_mem_ext_l system.system quotient pure (by
    intro i a b ai bi same
    have hi := (system.tags.projection.bound_l ai).2
    obtain ⟨c, X, V, W, ic, trans, stage⟩ := stages i hi
    obtain ⟨x, ax, atX⟩ := system.tags.label_l ai
    obtain ⟨y, by', atY⟩ := system.tags.label_l bi
    have hx := (ep_at_read_l family ic stage.1.1).mp atX
    have hy := (ep_at_read_l family ic stage.1.1).mp atY
    have compare (z : M.Domain) (hz : M.mem z X) : M.mem z x ↔ M.mem z y := by
      obtain ⟨w, wz⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i z
      have hw := (system.tags.nodes w).mpr ⟨i, z, hi, wz, c, X, W, ic, stage.1.1, hz⟩
      have wi := (system.tags.index w i z wz).mpr hw
      have tagged {v t : M.Domain} (vt : KPair_d M v i t)
          (vi : Rd_entry_d v i p) (ht : M.mem t X) :
          (Rd_entry_d w v R ∧ w ≠ v) ↔ M.mem z t := by
        have hEdge : Rd_entry_d w v R ↔ Rd_entry_d z t W :=
          (system.tags.relation_l wz vt).trans
            (((and_iff_right (system.tags.projection.bound_l wi).1).trans
              (and_iff_right (system.tags.projection.bound_l vi).1)).trans
              (ep_rel_read_l family ic stage.1.1))
        have hDistinct : w ≠ v ↔ z ≠ t :=
          not_congr ⟨fun eq => (kpair_injective_l M (eq ▸ wz) vt).2,
            fun eq => kpair_unique_l M Z.1 (eq ▸ wz) vt⟩
        exact (and_congr hEdge hDistinct).trans
          ((spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) stage z t).2.trans
            ((and_iff_right hz).trans (and_iff_right ht)))
      exact (tagged ax ai hx).symm.trans ((same w wi).trans (tagged by' bi hy))
    have eq : x = y := Z.1.eq_of_same_members x y fun z =>
      ⟨fun h => (compare z (trans x hx z h)).mp h,
        fun h => (compare z (trans y hy z h)).mpr h⟩
    exact ((kp_pair_l (ZF.modelsKP Z))).unique (eq ▸ ax) by')
  refine ⟨E, pure, ext, ⟨?_, ?_⟩⟩
  · exact di_pred_collapse_l Z nonempty pure ext
  · rintro ⟨Y, F, _, _, _, iso, _, _, _⟩
    exact iso.well_founded_l (ZF.modelsKP Z)

/-- 在实际分支商上构造纯隶属关系。良基的隶属关系恰有实际传递坍塌，
    同一图把商的对角线谓词送到坍塌模型中的集合谓词。 -/
theorem it_branch_predicate_collapse_l {α T Q G B L A p H R q C S d : M.Domain}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (inside : M.MemberSubset B α)
    (system : It_system_d B L Q G A p H R) (quotient : Di_limit_d A p H R q C S)
    (reply : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S)
    (stages : ∀ i c X W, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      ∃ V, M.TransitiveSet X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V W) :
    ∃ E, Di_mem_d C S E ∧ Wc_ext_d C E ∧
      (Wf_rel_d C E ↔ ∃ Y F V e W,
        Wc_iso_d C E Y F ∧ Di_mark_d S Y F V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y V W ∧
        ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
          (Rd_entry_d a b S ↔ Rd_entry_d x y W)) := by
  obtain ⟨_, family⟩ := it_model_family_l (ZF.modelsKP Z) diagram.model_function diagram.model_domain
  refine it_tagged_predicate_collapse_l Z family ?_ system quotient reply.2.1
  intro i hi
  obtain ⟨c, ic⟩ := (diagram.model_domain i).mp (inside i hi)
  obtain ⟨X, W, model⟩ := diagram.models i c ic
  obtain ⟨V, trans, stage⟩ := stages i c X W hi ic model
  exact ⟨c, X, V, W, ic, trans, stage⟩

end YesMetaZFC.SetTheory.LargeCardinal
