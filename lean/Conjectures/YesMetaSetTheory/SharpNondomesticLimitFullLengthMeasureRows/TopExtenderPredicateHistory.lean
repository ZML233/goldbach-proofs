import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderLimit
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderCoherence

/-! # 顶扩张子线性迭代的极限临界点

Stacking mice §0 的线性顶迭代在每个后继用同一序列中的实际扩张子图。
极限临界点下的任意序数由锥的覆盖性拉回较早阶段，再由入腿的逐点固定性
识别为原序数。由此识别同一个临界点像，并搬运全阶段的 Woodin 见证。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 线性顶迭代的模型列、临界点列和有限支撑后继证书。
过渡箭头在扩张语言中保留顶谓词。顶谓词通过后继施加记录与实际测度行对应。 -/
structure Nd_top_predicate_history_d (ω c₀ α T Q G E C : M.Domain) : Prop where
  tree : It_tree_core_d Z ω c₀ α T Q G E
  linear : It_branch_d α T α
  criticals : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) C α
  stages : ∀ i a c, Rd_entry_d i a C → Rd_entry_d i c Q →
    ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ M.mem a X
  predicate_maps : ∀ i j f a b, It_map_d G i j f → Rd_entry_d i a C → Rd_entry_d j b C →
    ∃ c d X R Y S K K' L L' F F' A B,
      Rd_entry_d i c Q ∧ Rd_entry_d j d Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a K X R ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω b K' Y S ∧
      Em_source_d ω a L X F ∧ Em_source_d ω b L' Y F' ∧
      M.IsOrdinal L ∧ M.IsOrdinal L' ∧ M.mem a L ∧ M.mem b L' ∧
      Nd_top_predicate_d X F A ∧ Nd_top_predicate_d Y F' B ∧
      (∀ p, Rd_entry_d i p E → It_payload_d p a L F) ∧
      (∀ p, Rd_entry_d j p E → It_payload_d p b L' F') ∧
      Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B f
  top : ∀ i j a c d X R f, M.SuccessorOf j i → Rd_entry_d i a C → Rd_entry_d i c Q →
    Rd_entry_d j d Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → It_map_d G i j f →
    ∃ K L F p, Rd_entry_d i p E ∧ It_payload_d p a L F ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a K X R ∧ Em_source_d ω a L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω a L X F ∧
      Ea_atoms_d ω a L F ∧ En_source_d ω a L X F ∧ Ep_positive_d ω a X F ∧
      M.IsOrdinal L ∧ M.mem a L ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω a L F c d f

/-- 各阶段的临界点像由原过渡箭头上的顶谓词和两端的实际测度行识别。 -/
theoremₛ Nd_top_predicate_history_d.critical_image {ω c₀ α T Q G E C i j f a b}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (edge : It_map_d G i j f)
    (ia : Rd_entry_d i a C) (jb : Rd_entry_d j b C) : Rd_entry_d a b f := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, src, dst,
    rows, rows', oL, oL', aL, bL, trace, trace', _, _, map⟩ := h.predicate_maps i j f a b edge ia jb
  exact nd_top_critical_image_l Z src dst rows rows' oL oL' aL bL trace trace' map

/-- 从同一箭头的主动谓词得到临界点列所需的全部像等式。 -/
theoremₛ Nd_top_predicate_history_d.to_history_l {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) :
    Nd_top_history_d Z ω c₀ α T Q G E C := by
  exact ⟨h.tree, h.linear, h.criticals, h.stages,
    fun _ _ _ _ _ edge ia jb => h.critical_image Z edge ia jb, h.top⟩

/-- 主动谓词推导极限处共尾的临界点列及各规范入腿的临界点。 -/
theoremₛ Nd_top_predicate_history_d.critical_sequence_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) :
    ∃ ν, M.mem ν N ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      (∀ x, M.mem x ν ↔ ∃ i a, Rd_entry_d i a C ∧ M.mem x a) ∧
      ∀ i a f c X R, Rd_entry_d i a C → Rd_entry_d i f P → Rd_entry_d i c Q →
        Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem a X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f a ν := by
  exact Nd_top_history_d.critical_sequence_l Z (h.to_history_l Z) lim cone mn tn

/-- 由主动谓词的相容性和源阶段的实际见证推出极限中的共尾 Woodin 基数。 -/
theoremₛ Nd_top_predicate_history_d.cone_woodin_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (JN : kpair_convention_l.Interpretation (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1))
    (woodins : ∀ i a c X R, Rd_entry_d i a C → Rd_entry_d i c Q →
      ∀ (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (haX : M.mem a X),
        let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1
        ∃ J : kpair_convention_l.Interpretation U,
          ∀ x : U.Domain, U.mem x ⟨a, haX⟩ →
            ∃ b, U.mem b ⟨a, haX⟩ ∧ U.mem x b ∧ Woodin_d J b) :
    ∃ (ν : M.Domain) (hνN : M.mem ν N), M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1) nd_woodin_m ⟨ν, hνN⟩ := by
  exact Nd_top_history_d.cone_woodin_l Z (h.to_history_l Z) lim cone mn tn JN woodins

end YesMetaZFC.SetTheory.LargeCardinal
