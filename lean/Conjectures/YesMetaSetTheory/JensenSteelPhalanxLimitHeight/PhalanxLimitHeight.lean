import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.RegularSmallUnion

/-! # 稳定 phalanx 的极限高度界

Jensen–Steel 引理 4.8 的极限步。在背景正则基数 Ω 的假定原像之后，
原入腿在 Ω 以下的像是实际的集合。由原序数的初段控制每个集合的大小，
并由同一支的交换律证明这些集合覆盖 Ω。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

private set_predicate Js_phalanx_leg_range_d / js_phalanx_leg_range_m (P i y) in M :=
  ⟪∃ f x, rd_entry0_sat_l(i, f, P) ∧ rd_entry0_sat_l(x, y, f)⟫

/-- 长度小于 Ω 的实际分支极限不含 Ω，只要每个前驱都是高度至多 Ω 的
    传递隶属模型。取 Ω 的原像所在节点以上的入腿，用正则小并排除 Ω。 -/
theoremₛ js_phalanx_cone_ordinal_height_le_l
    {ω Ω α T Q G B d N W P : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω)
    (short : M.mem α Ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω α T Q G) (branch : It_branch_d α T B)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω B Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d N W) (tn : M.TransitiveSet N)
    (earlier : ∀ i c X R, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R →
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R ∧ M.TransitiveSet X ∧ ¬ M.mem Ω X) :
    ¬ M.mem Ω N := by
  intro ΩN
  obtain_dep ⟨a, u, b, au, bΩ⟩ := cone.cover Ω ΩN
  have aB := (cone.domain a).mpr ⟨u, au⟩
  obtainₛ J, tail := ⟪i ∈ B | rd_entry0_sat_l(a, i, T)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have aJ := (tail a).mpr ⟨aB, diagram.order.refl a (branch.subset a aB)⟩
  have transport {i j f g x y : M.Domain}
      (ij : Rd_entry_d i j T) (fi : Rd_entry_d i f P) (gj : Rd_entry_d j g P)
      (xy : Rd_entry_d x y f) : ∃ z, Rd_entry_d z y g := by
    obtain_dep ⟨h, hmap⟩ := diagram.map_l (ZFC.models_zf_l C) ij
    have compound := cone.toIt_embedding_d.comp_l (ZFC.models_zf_l C) diagram branch.subset hmap fi gj
    obtain_dep ⟨z, _, zy⟩ := (compound.2 x y).mp xy
    exact ⟨z, zy⟩
  let φ : BinarySchema 1 := {
    code := closedₛ js_phalanx_leg_range_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => P, fun _ => P⟩
  have read i y : φ.denote ρ i y ↔ Js_phalanx_leg_range_d P i y :=
    readₛ js_phalanx_leg_range_sat_l (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨_, _, F, ff, fibers⟩ := ZF.fiber_function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) φ ρ J Ω
  obtainₛ A, range := ⟪ranₛ(F)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via ff
  have owner y (yΩ : M.mem y Ω) : ∃ i, M.mem i J ∧ φ.denote ρ i y := by
    obtain_dep ⟨i, g, x, ig, xy⟩ := cone.cover y (tn Ω ΩN y yΩ)
    have iB := (cone.domain i).mpr ⟨g, ig⟩
    rcases branch.chain a i aB iB with ai | ia
    · exact ⟨i, (tail i).mpr ⟨iB, ai⟩, (read i y).mpr ⟨g, x, ig, xy⟩⟩
    · obtain_dep ⟨z, zy⟩ := transport ia ig au xy
      exact ⟨a, aJ, (read a y).mpr ⟨u, z, au, zy⟩⟩
  have union : M.IsUnionOf Ω A := by
    intro y
    constructor
    · intro yΩ
      obtain_dep ⟨i, iJ, iy⟩ := owner y yΩ
      obtain_dep ⟨D, _, iD⟩ := ff.2.2 i iJ
      exact ⟨D, (range D).mpr ⟨i, iD⟩, (((fibers i D).mp iD).2 y).mpr ⟨yΩ, iy⟩⟩
    · rintro ⟨D, DA, yD⟩
      obtain_dep ⟨i, iD⟩ := (range D).mp DA
      exact ((((fibers i D).mp iD).2 y).mp yD).1
  have fA : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F J A :=
    ⟨ff.1, ff.2.1, fun i iJ => (ff.2.2 i iJ).imp fun D hD =>
      ⟨(range D).mpr ⟨i, hD.2⟩, hD.2⟩⟩
  have Jsmall : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) J α :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun i hi => branch.subset i ((tail i).mp hi).1)
  have Asmall := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) diagram.order.ordinal Jsmall fA
    (fun D DA => ((range D).mp DA).imp fun i iD => ⟨ff.input_mem_of_pairMember iD, iD⟩)
  have small D (DA : M.mem D A) : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) D μ := by
    obtain_dep ⟨i, iD⟩ := (range D).mp DA
    obtain ⟨iJ, spec⟩ := (fibers i D).mp iD
    obtain ⟨iB, ai⟩ := (tail i).mp iJ
    obtain_dep ⟨g, ig⟩ := (cone.domain i).mp iB
    obtain_dep ⟨μ, μΩg⟩ := transport ai au ig bΩ
    obtain_dep ⟨c, X, R, ic, mx⟩ := diagram.model_l (ZFC.models_zf_l C) (branch.subset i iB)
    obtain ⟨native, tr, noΩ⟩ := earlier i c X R iB ic mx
    have map := cone.elementary i g c X R ig ic mx
    have μX := map.1.1.input_mem_of_pairMember μΩg
    let left : Env M 1 := ⟨fun _ => μ, fun _ => μ⟩
    let right : Env M 1 := ⟨fun _ => Ω, fun _ => Ω⟩
    have ordinalLaw := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw tr tn native mn map (KP.ord0_m (.newest : Term 1))
      (by simp -implicitDefEqProofs) (KP.ord0_delta_l _) left right (fun _ => μΩg)
    have oμ : M.IsOrdinal μ := (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l C)) left .newest).mp
      (ordinalLaw.mpr ((KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l C)) right .newest).mpr regular.isCardinal.1))
    have μsmall : M.mem μ Ω := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) oμ regular.isCardinal.1 with eq | below | above
      · exact (noΩ (eq ▸ μX)).elim
      · exact below
      · exact (noΩ (tr μ μX Ω above)).elim
    obtainₛ h, hf, entries := ⟪y ∈ D ↦ x ∈ μ | rd_entry0_sat_l(x, y, g)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
    case total =>
      intro y yD
      obtain_dep ⟨f, x, iF, xy⟩ := (read i y).mp ((spec y).mp yD).2
      exact ⟨x, (cone.function.2 i f g iF ig) ▸ xy⟩
    case unique => exact fun y _ x z xy zy => map.1.2 x z y xy zy
    case bound =>
      intro y x yD xy
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw native mn map xy μΩg).mpr ((spec y).mp yD).1
    refine ⟨μ, μsmall, h, hf, ?_⟩
    intro y z x yx zx
    exact map.1.1.1.2 x y z ((entries y x).mp yx).2 ((entries z x).mp zx).2
  obtain ⟨μ, μΩ, size⟩ := ZFC.regular_small_union_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw wΩ regular short Asmall union small
  exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular.isCardinal μΩ size

/-- 从真实树的极限节点截出原先行图，用原树映射构成的锥将高度归纳
    传到同一节点，并读出该节点的实际序数高度。 -/
theoremₛ js_phalanx_limit_node_height_le_l
    {ω Ω α T Q G E c₀ β : M.Domain}
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω) (short : M.mem β Ω)
    (tree : It_tree_core_d (ZFC.models_zf_l C) ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c)
    (earlier : ∀ i c X R, M.mem i β → Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X) :
    ∃ c X R δ, Rd_entry_d β c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R ∧ M.TransitiveSet X ∧
      M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧ (∀ x, M.mem x δ ↔ M.mem x X ∧ M.IsOrdinal x) := by
  obtain_dep ⟨U, Q', G', _, B, c, X, R, P, shorter, row, branch, _, cone, _, _, _, models, _, _⟩ :=
    tree.limit_prefix_read_l (ZFC.models_zf_l C) hβ lim
  obtain_dep ⟨Y, V, target, trans⟩ := literal β c row
  obtain ⟨eX, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) target.1 cone.model
  subst Y V
  have noΩ := js_phalanx_cone_ordinal_height_le_l C tree.omega wΩ regular short
    shorter.diagram branch cone target trans (by
      intro i d D S iB id model
      obtain ⟨iβ, oldRow⟩ := (models i d).mp id
      obtain_dep ⟨Y, V, source, tr⟩ := literal i d oldRow
      obtain ⟨eX, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) source.1 model
      subst Y V
      exact ⟨source, tr, earlier i d D S iβ oldRow model.1⟩)
  obtain_dep ⟨δ, od, height⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) trans
  refine ⟨c, X, R, δ, row, target, trans, od, ?_, height⟩
  intro x hx
  obtain ⟨xX, ox⟩ := (height x).mp hx
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) ox regular.isCardinal.1 with eq | below | above
  · exact (noΩ (eq ▸ xX)).elim
  · exact below
  · exact (noΩ (trans x xX Ω above)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
