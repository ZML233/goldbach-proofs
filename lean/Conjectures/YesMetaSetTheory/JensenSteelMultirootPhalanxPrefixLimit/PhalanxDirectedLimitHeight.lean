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

/-- 长度小于 Ω 的实际分支极限不含 Ω。只使用同一组实际入腿之间
    的值传递，适用于根间和模型下降处不定义映射的原多根树。 -/
theoremₛ js_phalanx_directed_cone_ordinal_height_le_l
    {ω Ω α T Q G B d N W P : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω)
    (short : M.mem α Ω) (order : It_order_d α T)
    (inside : M.MemberSubset B α)
    (chain : ∀ i j, M.mem i B → M.mem j B → Rd_entry_d i j T ∨ Rd_entry_d j i T)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω B Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d N W) (tn : M.TransitiveSet N)
    (models : ∀ i, M.mem i B → ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R)
    (transport : ∀ {i j f g x y}, Rd_entry_d i j T → Rd_entry_d i f P → Rd_entry_d j g P →
      Rd_entry_d x y f → ∃ z, Rd_entry_d z y g)
    (earlier : ∀ i c X R, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R →
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R ∧ M.TransitiveSet X ∧ ¬ M.mem Ω X) :
    ¬ M.mem Ω N := by
  intro ΩN
  obtain_dep ⟨a, u, b, au, bΩ⟩ := cone.cover Ω ΩN
  have aB := (cone.domain a).mpr ⟨u, au⟩
  obtainₛ J, tail := ⟪i ∈ B | rd_entry0_sat_l(a, i, T)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have aJ := (tail a).mpr ⟨aB, order.refl a (inside a aB)⟩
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
    rcases chain a i aB iB with ai | ia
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
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun i hi => inside i ((tail i).mp hi).1)
  have Asmall := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) order.ordinal Jsmall fA
    (fun D DA => ((range D).mp DA).imp fun i iD => ⟨ff.input_mem_of_pairMember iD, iD⟩)
  have small D (DA : M.mem D A) : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) D μ := by
    obtain_dep ⟨i, iD⟩ := (range D).mp DA
    obtain ⟨iJ, spec⟩ := (fibers i D).mp iD
    obtain ⟨iB, ai⟩ := (tail i).mp iJ
    obtain_dep ⟨g, ig⟩ := (cone.domain i).mp iB
    obtain_dep ⟨μ, μΩg⟩ := transport ai au ig bΩ
    obtain_dep ⟨c, X, R, ic, mx⟩ := models i iB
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

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
