import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongTransport

/-! # 固定强性见证沿实际顶迭代入腿保持

从极限临界点下的界选择一个容纳它的阶段。给定起始秩截段的内部共尾语句，
原过渡图在该阶段得到实际强性见证。其候选序数低于本阶段临界点，由极限入腿
逐点固定。起始截段和这个较晚截段的像由同一个极限秩历史识别。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 较早实际秩截段及其规范入腿记录同一个强性候选序数。 -/
structure Nd_cone_strong_witness_d
    (Q C P U x i a f c X R A μ ν : M.Domain) : Prop where
  critical_row : Rd_entry_d i a C
  stage_row : Rd_entry_d i c Q
  leg_row : Rd_entry_d i f P
  model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R
  transitive : M.TransitiveSet X
  cut : Nd_rank_cut_d X a A
  critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f a ν
  cut_image : Rd_entry_d A U f
  higher : M.mem x μ
  below_source : M.mem μ a
  below_limit : M.mem μ ν
  fixed : Rd_entry_d μ μ f
  source_strong : Nd_cut_strong_d A μ
  limit_strong : Nd_cut_strong_d U μ

/-- 起始阶段的真实秩见证向下一任意极限传递。每个极限下界都有一个来自
较早截段的见证，原规范入腿逐点固定该候选基数。 -/
theoremₛ Nd_top_predicate_history_d.cone_rank_strongs_l
    {ω c₀ α T Q G E C d N W P i₀ a₀ c X R A}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (start : Rd_entry_d i₀ a₀ C) (row : Rd_entry_d i₀ c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (aX : M.mem a₀ X)
    (cut : Nd_rank_cut_d X a₀ A) (strong : Nd_cut_strongs_d A) :
    ∃ (ν U : M.Domain), M.mem ν N ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      Nd_rank_cut_d N ν U ∧ Nd_cut_strongs_d U ∧
      ∀ x, M.mem x ν → ∃ i a f b Y S B μ, Nd_cone_strong_witness_d Z Q C P U x i a f b Y S B μ ν := by
  let diagram := h.tree.diagram
  obtain_dep ⟨ν, νN, cofinal, read, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  have hi₀ := (h.criticals.1.2.2 i₀).mpr ⟨a₀, start⟩
  obtain_dep ⟨f₀, rootLeg⟩ := (cone.domain i₀).mp hi₀
  have j₀ := cone.elementary i₀ f₀ c X R rootLeg row mx.1
  have cr₀ := critical i₀ a₀ f₀ c X R start rootLeg row mx tx aX
  obtain_dep ⟨U, limitCut, AU⟩ := cut.image_l Z h.tree.omega tx tn mx mn j₀ cr₀.image
  have limitStrong := cut.strongs_image_l Z limitCut h.tree.omega tx tn mx mn j₀ AU strong
  have onTail x (xν : M.mem x ν) :
      ∃ i a, Rd_entry_d i a C ∧ Rd_entry_d i₀ i T ∧ M.mem x a := by
    obtain_dep ⟨i, a, ia, xa⟩ := (read x).mp xν
    have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
    rcases h.linear.chain i₀ i hi₀ hi with ahead | back
    · exact ⟨i, a, ia, ahead, xa⟩
    · obtain_dep ⟨b, ib⟩ := (diagram.model_domain i).mp hi
      obtain_dep ⟨Y, S, my, ty, _⟩ := h.stages i a b ia ib
      obtain_dep ⟨g, edge⟩ := diagram.map_l Z back
      have map := diagram.elementary i i₀ g b Y S c X R edge ib row my.1 mx.1
      have aa₀ := h.critical_image Z edge ia start
      have sub := map.ordinal_le_l Z h.tree.omega ty tx my mx aa₀ (h.criticals.2 i hi a ia)
      exact ⟨i₀, a₀, start, diagram.order.refl i₀ hi₀, sub x xa⟩
  refine ⟨ν, U, νN, cofinal, limitCut, limitStrong, ?_⟩
  intro x xν
  obtain_dep ⟨i, a, ia, ahead, xa⟩ := onTail x xν
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  obtain_dep ⟨b, ib⟩ := (diagram.model_domain i).mp hi
  obtain_dep ⟨Y, S, my, ty, aY⟩ := h.stages i a b ia ib
  obtain_dep ⟨g, edge⟩ := diagram.map_l Z ahead
  have transition := diagram.elementary i₀ i g c X R b Y S edge row ib mx.1 my.1
  have a₀a := h.critical_image Z edge start ia
  obtain_dep ⟨B, stageCut, AB⟩ := cut.image_l Z h.tree.omega tx ty mx my transition a₀a
  have stageStrong := cut.strongs_image_l Z stageCut h.tree.omega tx ty mx my transition AB strong
  obtain_dep ⟨μ, μa, xμ, strongμ⟩ := stageCut.strong_above_l Z ty stageStrong xa
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  have leg := cone.elementary i f b Y S hf ib my.1
  have cr := critical i a f b Y S ia hf ib my ty aY
  obtain_dep ⟨V, candidate, BV⟩ := stageCut.image_l Z h.tree.omega ty tn my mn leg cr.image
  have eq : V = U := candidate.hierarchy.unique_l Z tn candidate.member limitCut.member limitCut.hierarchy
  have BU : Rd_entry_d B U f := eq ▸ BV
  have fixed := cr.fixed μ μa
  have μν := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega my mn fixed cr.image).mp μa
  have finalStrong := (stageCut.strong_image_l Z limitCut h.tree.omega ty tn my mn leg BU fixed).mp strongμ
  exact ⟨i, a, f, b, Y, S, B, μ, ia, ib, hf, my, ty, stageCut, cr, BU, xμ, μa, μν, fixed, strongμ, finalStrong⟩

/-- 同一个极限临界点同时界定截段的强性谱和整个阶段的 Woodin 谱。 -/
theoremₛ Nd_top_predicate_history_d.cone_rank_strongs_and_woodins_l
    {ω c₀ α T Q G E C d N W P i₀ a₀ c X R A}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (start : Rd_entry_d i₀ a₀ C) (row : Rd_entry_d i₀ c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (aX : M.mem a₀ X)
    (cut : Nd_rank_cut_d X a₀ A) (strong : Nd_cut_strongs_d A)
    (JN : kpair_convention_l.Interpretation (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1))
    (woodins : ∀ i a b Y S, Rd_entry_d i a C → Rd_entry_d i b Q →
      ∀ (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (haY : M.mem a Y),
        let H := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1
        ∃ J : kpair_convention_l.Interpretation H,
          ∀ x : H.Domain, H.mem x ⟨a, haY⟩ →
            ∃ δ, H.mem δ ⟨a, haY⟩ ∧ H.mem x δ ∧ Woodin_d J δ) :
    ∃ (ν : M.Domain) (νN : M.mem ν N) (U : M.Domain),
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Nd_rank_cut_d N ν U ∧ Nd_cut_strongs_d U ∧
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1) nd_woodin_m ⟨ν, νN⟩ ∧
      ∀ x, M.mem x ν → ∃ i a f b Y S B μ, Nd_cone_strong_witness_d Z Q C P U x i a f b Y S B μ ν := by
  obtain_dep ⟨ν, U, νN, cof, limitCut, limitStrong, witnesses⟩ :=
    h.cone_rank_strongs_l Z lim cone mn tn start row mx tx aX cut strong
  obtain_dep ⟨ν', ν'N, cof', wd⟩ := h.cone_woodin_l Z lim cone mn tn JN woodins
  obtain_dep ⟨D, ran, un⟩ := cof.isLimit.2.2
  obtain_dep ⟨D', ran', un'⟩ := cof'.isLimit.2.2
  have eq : ν' = ν := Z.1.eq_of_same_members ν' ν (fun x => (un' x).trans
    ((exists_congr fun a => and_congr ((ran' a).trans (ran a).symm) Iff.rfl).trans (un x).symm))
  subst ν'
  exact ⟨ν, νN, U, cof, limitCut, limitStrong, wd, witnesses⟩

/-- 类模型的初等入图可读取固定候选在任意两个类模型序数界处的内部见证。 -/
theoremₛ Nd_cone_strong_witness_d.class_bounds_l {L : Structure.{v}}
    {Q C P U x i a f c X R A μ ν}
    (witness : Nd_cone_strong_witness_d Z Q C P U x i a f c X R A μ ν)
    (hU : Nonempty {t : M.Domain // M.mem t U})
    (e : (rt_model_l U hU).Domain → L.Domain) (elem : Pe_d (M := rt_model_l U hU) (N := L) e)
    (J : kpair_convention_l.Interpretation L) (ext : Extensional L)
    {η θ : L.Domain} (hη : L.IsOrdinal η) (hθ : L.IsOrdinal θ) :
    ∃ hμ : M.mem μ U, Nd_bounded_rank_strength_d J (e ⟨μ, hμ⟩) η θ := by
  obtain_dep ⟨hμ, _⟩ := witness.limit_strong
  exact ⟨hμ, Nd_cut_strong_d.class_bounds_l hμ witness.limit_strong e elem J ext hη hθ⟩

end YesMetaZFC.SetTheory.LargeCardinal
