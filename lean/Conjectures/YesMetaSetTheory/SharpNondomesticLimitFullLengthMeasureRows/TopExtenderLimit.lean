import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderSuccessor
import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.TailOrdinalFixation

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
各箭头搬运标记的条件是纯隶属图接收的顶谓词相容性证据。 -/
structure Nd_top_history_d (ω c₀ α T Q G E C : M.Domain) : Prop where
  tree : It_tree_core_d Z ω c₀ α T Q G E
  linear : It_branch_d α T α
  criticals : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) C α
  stages : ∀ i a c, Rd_entry_d i a C → Rd_entry_d i c Q →
    ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ M.mem a X
  critical_image : ∀ i j f a b, It_map_d G i j f → Rd_entry_d i a C → Rd_entry_d j b C →
    Rd_entry_d a b f
  top : ∀ i j a c d X R f, M.SuccessorOf j i → Rd_entry_d i a C → Rd_entry_d i c Q →
    Rd_entry_d j d Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → It_map_d G i j f →
    ∃ K L F p, Rd_entry_d i p E ∧ It_payload_d p a L F ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a K X R ∧ Em_source_d ω a L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω a L X F ∧
      Ea_atoms_d ω a L F ∧ En_source_d ω a L X F ∧ Ep_positive_d ω a X F ∧
      M.IsOrdinal L ∧ M.mem a L ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω a L F c d f

private theoremₛ nd_top_stage_l {ω c₀ α T Q G E C i a}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C) (ia : Rd_entry_d i a C) :
    ∃ c X R, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ M.mem a X := by
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  obtain_dep ⟨c, hc⟩ := (h.tree.diagram.model_domain i).mp hi
  obtain_dep ⟨X, R, mx, tx, ha⟩ := h.stages i a c ia hc
  exact ⟨c, X, R, hc, mx, tx, ha⟩

private theoremₛ nd_top_edge_l {ω c₀ α T Q G E C i j a b c d X R Y S f}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C) (succ : M.SuccessorOf j i)
    (ia : Rd_entry_d i a C) (jb : Rd_entry_d j b C) (ic : Rd_entry_d i c Q)
    (jd : Rd_entry_d j d Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (edge : It_map_d G i j f) :
    Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f a b ∧ M.mem a b := by
  obtain_dep ⟨_, _, _, _, _, _, source, family, coherent, atoms, normal, principal, oL, aL, ultra⟩ :=
    h.top i j a c d X R f succ ia ic jd mx edge
  have oa := h.criticals.2 i ((h.criticals.1.2.2 i).mpr ⟨a, ia⟩) a ia
  have image := h.critical_image i j f a b edge ia jb
  have critical := It_ultra_d.critical_source_l Z source family coherent atoms normal oa oL principal
    aL mx my ultra image
  have bound := It_ultra_d.support_l Z source family coherent atoms normal oa oL mx my ultra image
  exact ⟨critical, bound a aL⟩

private theoremₛ nd_top_index_lt_l {ω c₀ α T Q G E C i j a b}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C) (ij : M.mem i j)
    (ia : Rd_entry_d i a C) (jb : Rd_entry_d j b C) : M.mem a b := by
  let K := ZF.modelsKP Z
  let diagram := h.tree.diagram
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  have hj := (h.criticals.1.2.2 j).mpr ⟨b, jb⟩
  have oi := diagram.order.ordinal.mem hi
  obtain_dep ⟨k, ok, succ⟩ := KP.ordinal_successor_l K oi
  have kj : k = j ∨ M.mem k j := by
    rcases KP.ordinal_trichotomy_l K ok (diagram.order.ordinal.mem hj) with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · rcases (succ j).mp gt with ji | eq
      · exact (KP.mem_irrefl_d K i (oi.transitive j ji i ij)).elim
      · exact (KP.mem_irrefl_d K i (Z.1.eq_of_same_members j i eq ▸ ij)).elim
  have hk : M.mem k α := kj.elim (fun eq => eq.symm ▸ hj) (diagram.order.ordinal.transitive j hj k)
  obtain_dep ⟨v, kv⟩ := (h.criticals.1.2.2 k).mp hk
  obtain_dep ⟨c, X, R, ic, mx, _, _⟩ := nd_top_stage_l Z h ia
  obtain_dep ⟨d, Y, S, kd, my, ty, _⟩ := nd_top_stage_l Z h kv
  obtain_dep ⟨e, U, V, je, mu, tu, _⟩ := nd_top_stage_l Z h jb
  obtain_dep ⟨f, hf⟩ := diagram.map_l Z (h.linear.forward_l diagram.order hi hk (Or.inr succ.predecessor_mem))
  obtain_dep ⟨g, hg⟩ := diagram.map_l Z (h.linear.forward_l diagram.order hk hj kj)
  have rise := (nd_top_edge_l Z h succ ia kv ic kd mx my hf).2
  have map := diagram.elementary k j g d Y S e U V hg kd je my.1 mu.1
  have bound := map.ordinal_le_l Z h.tree.omega ty tu my mu (h.critical_image k j g v b hg kv jb)
    (h.criticals.2 k hk v kv)
  exact bound a rise

include Z in
private theoremₛ nd_linear_pred_l {α T i j} (order : It_order_d α T) (line : It_branch_d α T α)
    (hj : M.mem j α) (succ : M.SuccessorOf j i) : It_pred_d T i j := by
  have hi := order.ordinal.transitive j hj i succ.predecessor_mem
  refine ⟨succ.predecessor_mem, fun t => ⟨?_, ?_⟩⟩
  · intro tj
    rcases order.forward t j tj with eq | lt
    · exact Or.inl eq
    · have ti := ((succ t).mp lt).elim Or.inr (fun e => Or.inl (Z.1.eq_of_same_members t i e))
      exact Or.inr (line.forward_l order (order.bound t j tj).1 hi ti)
  · intro jt
    rcases jt with eq | ti
    · rw [eq]
      exact order.refl j hj
    · exact order.trans t i j ti (line.forward_l order hi hj (Or.inr succ.predecessor_mem))

private theoremₛ nd_cone_fixed_l {ω c₀ α T Q G E C d N W P i a c X R f}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (ia : Rd_entry_d i a C) (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tx : M.TransitiveSet X) (haX : M.mem a X) (hf : Rd_entry_d i f P) :
    ∀ x, M.mem x a → Rd_entry_d x x f := by
  let diagram := h.tree.diagram
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  have stages j b (hj : M.mem j α) (jb : Rd_entry_d j b Q) : It_mem_d (kp_pair_l (ZF.modelsKP Z)) b := by
    obtain_dep ⟨v, jv⟩ := (h.criticals.1.2.2 j).mp hj
    obtain_dep ⟨Y, S, my, ty, _⟩ := h.stages j v b jv jb
    exact ⟨Y, S, my, ty⟩
  refine h.tree.fix_branch_cone_ordinals_l Z h.linear hi ic mx tx stages (h.criticals.2 i hi a ia)
    (fun x hx => tx a haX x hx) ?_ mn tn cone f hf
  intro j k n g x hj hk ij ks pred edge hx
  have same := pred.unique_l Z diagram.order (nd_linear_pred_l Z diagram.order h.linear hk ks) hk
  have succ : M.SuccessorOf k j := same.symm ▸ ks
  obtain_dep ⟨b, jb⟩ := (h.criticals.1.2.2 j).mp hj
  obtain_dep ⟨v, kv⟩ := (h.criticals.1.2.2 k).mp hk
  have xb : M.mem x b := by
    rcases ij with eq | lt
    · have ik : Rd_entry_d j a C := eq ▸ ia
      exact h.criticals.1.2.1.2 j a b ik jb ▸ hx
    · exact (h.criticals.2 j hj b jb).transitive a (nd_top_index_lt_l Z h lt ia jb) x hx
  obtain_dep ⟨c', Y, S, jc, my, _, _⟩ := nd_top_stage_l Z h jb
  obtain_dep ⟨d', U, V, kd, mu, _, _⟩ := nd_top_stage_l Z h kv
  exact (nd_top_edge_l Z h succ jb kv jc kd my mu edge).1.fixed x xb

/-- 任一规范入腿上的临界点像是较早临界点的并。每条规范入腿的
临界点就是其源阶段的标记，而且都把该标记送到同一个上确界。 -/
theoremₛ Nd_top_history_d.critical_sequence_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) :
    ∃ ν, M.mem ν N ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      (∀ x, M.mem x ν ↔ ∃ i a, Rd_entry_d i a C ∧ M.mem x a) ∧
      ∀ i a f c X R, Rd_entry_d i a C → Rd_entry_d i f P → Rd_entry_d i c Q →
        Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem a X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f a ν := by
  let K := ZF.modelsKP Z
  let diagram := h.tree.diagram
  obtain_dep ⟨r, hr⟩ := lim.2.1
  obtain_dep ⟨a₀, ra⟩ := (h.criticals.1.2.2 r).mp hr
  obtain_dep ⟨c₁, X₁, R₁, rc, m₁, t₁, ha₀X⟩ := nd_top_stage_l Z h ra
  obtain_dep ⟨f₀, rf⟩ := (cone.domain r).mp hr
  have rootLeg := cone.elementary r f₀ c₁ X₁ R₁ rf rc m₁.1
  obtain_dep ⟨ν, hνN, start⟩ := rootLeg.1.1.2.2 a₀ ha₀X
  have oν := rootLeg.ordinal_l Z h.tree.omega t₁ tn m₁ mn start (h.criticals.2 r hr a₀ ra)
  have image i a f (ia : Rd_entry_d i a C) (hf : Rd_entry_d i f P) : Rd_entry_d a ν f := by
    have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
    rcases h.linear.chain i r hi hr with ir | ri
    · obtain_dep ⟨e, he⟩ := diagram.map_l Z ir
      exact cone.commute i r e f f₀ he hf rf a a₀ ν (h.critical_image i r e a a₀ he ia ra) start
    · obtain_dep ⟨e, he⟩ := diagram.map_l Z ri
      obtain_dep ⟨c, X, R, ic, mx, _, haX⟩ := nd_top_stage_l Z h ia
      have leg := cone.elementary i f c X R hf ic mx.1
      obtain_dep ⟨t, _, ha_t⟩ := leg.1.1.2.2 a haX
      have rt := cone.commute r i e f₀ f he rf hf a₀ a t (h.critical_image r i e a₀ a he ra ia) ha_t
      exact (rootLeg.1.1.1.2 a₀ t ν rt start) ▸ ha_t
  have less i a (ia : Rd_entry_d i a C) : M.mem a ν := by
    obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i ((h.criticals.1.2.2 i).mpr ⟨a, ia⟩)
    obtain_dep ⟨b, jb⟩ := (h.criticals.1.2.2 j).mp hj
    obtain_dep ⟨c, X, R, jc, mx, tx, _⟩ := nd_top_stage_l Z h jb
    obtain_dep ⟨f, hf⟩ := (cone.domain j).mp hj
    have leg := cone.elementary j f c X R hf jc mx.1
    have bound := leg.ordinal_le_l Z h.tree.omega tx tn mx mn (image j b f jb hf)
      (h.criticals.2 j hj b jb)
    exact bound a (nd_top_index_lt_l Z h ij ia jb)
  have read x : M.mem x ν ↔ ∃ i a, Rd_entry_d i a C ∧ M.mem x a := by
    constructor
    · intro hx
      obtain_dep ⟨i, f, y, hf, yx⟩ := cone.cover x (tn ν hνN x hx)
      obtain_dep ⟨a, ia⟩ := (h.criticals.1.2.2 i).mp ((cone.domain i).mpr ⟨f, hf⟩)
      obtain_dep ⟨c, X, R, ic, mx, tx, haX⟩ := nd_top_stage_l Z h ia
      have leg := cone.elementary i f c X R hf ic mx.1
      have ya := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mx mn yx (image i a f ia hf)).mpr hx
      have yy := nd_cone_fixed_l Z h cone mn tn ia ic mx tx haX hf y ya
      have eq := leg.1.1.1.2 y x y yx yy
      exact ⟨i, a, ia, eq.symm ▸ ya⟩
    · rintro ⟨i, a, ia, xa⟩
      exact oν.transitive a (less i a ia) x xa
  obtainₛ D, ran := ⟪ranₛ(C)⟫ via h.criticals.1.2.1, h.criticals.1.2.2
  have union x : M.mem x ν ↔ ∃ a, M.mem a D ∧ M.mem x a := (read x).trans
    ⟨fun ⟨i, a, ia, xa⟩ => ⟨a, (ran a).mpr ⟨i, ia⟩, xa⟩,
      fun ⟨a, aD, xa⟩ => ((ran a).mp aD).imp fun i ia => ⟨a, ia, xa⟩⟩
  have limν : M.IsLimitOrdinal ν := ⟨oν, ⟨a₀, less r a₀ ra⟩,
    fun x hx => by
      obtain_dep ⟨i, a, ia, xa⟩ := (read x).mp hx
      exact ⟨a, less i a ia, xa⟩⟩
  have inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α :=
    ⟨h.criticals, fun _ _ _ _ ij _ _ ia jb => nd_top_index_lt_l Z h ij ia jb⟩
  refine ⟨ν, hνN, ⟨limν, inc, ⟨oν, h.criticals, D, ran, union⟩, fun i _ a ia => less i a ia⟩, read, ?_⟩
  intro i a f c X R ia hf ic mx tx haX
  exact ⟨h.criticals.2 i ((h.criticals.1.2.2 i).mpr ⟨a, ia⟩) a ia, haX, oν, image i a f ia hf,
    fun eq => KP.mem_irrefl_d K a (eq.symm ▸ less i a ia), nd_cone_fixed_l Z h cone mn tn ia ic mx tx haX hf⟩

/-- 从极限下界拉回较早阶段。该阶段的 Woodin 见证由规范入腿固定，
并通过同一张图对完整阶段公式的初等性验证它在极限中仍是 Woodin。 -/
theoremₛ Nd_top_history_d.cone_woodin_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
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
  obtain_dep ⟨ν, hνN, cof, read, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  have extN := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 tn Z.1
  refine ⟨ν, hνN, cof, (nd_woodin_cofinal_l JN extN ⟨ν, hνN⟩).mpr ?_⟩
  intro x hx
  obtain_dep ⟨i, a, ia, xa⟩ := (read x.val).mp ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 x ⟨ν, hνN⟩).mp hx)
  obtain_dep ⟨c, X, R, ic, mx, tx, haX⟩ := nd_top_stage_l Z h ia
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp ((h.criticals.1.2.2 i).mpr ⟨a, ia⟩)
  have leg := cone.elementary i f c X R hf ic mx.1
  have cr := critical i a f c X R ia hf ic mx tx haX
  let x₀ : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1).Domain := ⟨x.val, tx a haX x.val xa⟩
  obtain_dep ⟨J, stage⟩ := woodins i a c X R ia ic mx haX
  obtain_dep ⟨b, ba, xb, wb⟩ := stage x₀ ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 x₀ ⟨a, haX⟩).mpr xa)
  have ba₀ := (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 b ⟨a, haX⟩).mp ba
  have bb := cr.fixed b.val ba₀
  let bN : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1).Domain :=
    ⟨b.val, leg.1.1.output_mem_of_pairMember bb⟩
  have bn := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mx mn bb cr.image).mp ba₀
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) 1 := ⟨fun _ => b, fun _ => b⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1) 1 := ⟨fun _ => bN, fun _ => bN⟩
  have tr := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mx.1 mn.1 leg
    (woodin_m (𝒞 := kpair_convention_l) (.newest : Term 1)) (woodin_closed_l .newest rfl)
    ρ η (fun _ => bb)
  have wbN := (woodin_sat_l JN extN η .newest).mp
    (tr.mp ((woodin_sat_l J (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 tx Z.1) ρ .newest).mpr wb))
  exact ⟨bN, (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 bN ⟨ν, hνN⟩).mpr bn,
    (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 x bN).mpr ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 x₀ b).mp xb), wbN⟩

end YesMetaZFC.SetTheory.LargeCardinal
