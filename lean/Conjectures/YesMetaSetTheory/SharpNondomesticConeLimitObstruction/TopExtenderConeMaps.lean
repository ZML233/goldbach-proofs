import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongPersistence

/-! # 同一个实际顶迭代锥的两条初等入图

规范集合图通过 `Smap_d.project_l` 和 `smem_formula_l` 解码为实际传递
集合模型之间的 `Pe_d`。两条入腿共享同一个极限载体，交换律读取原过渡图。
最后将这对入图与原秩截段强性、全阶段 Woodin 共尾语义联立。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_smem_project_graph_l {ω c d X R N W f}
    (hw : M.IsOmega ω) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (nx : Nonempty {x : M.Domain // M.mem x X})
    (nn : Nonempty {x : M.Domain // M.mem x N}) :
    ∃ e : (rt_model_l X nx).Domain → (rt_model_l N nn).Domain,
      Pe_d e ∧ ∀ x y, e x = y ↔ Rd_entry_d x.val y.val f := by
  obtain_dep ⟨e, elementary, values⟩ := map.project_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1
  refine ⟨e, ?_, ?_⟩
  · intro n φ closed ρ
    let σ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) n := ⟨ρ.bound, ρ.free⟩
    exact (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mx nx φ ρ).trans
      ((elementary φ closed σ).trans
        (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mn nn φ
          (image_env_l (M := rt_model_l X nx) (N := rt_model_l N nn) e ρ)).symm)
  · intro x y
    constructor
    · intro equal
      exact equal ▸ values x
    · intro edge
      exact Subtype.ext (map.1.1.1.2 x.val (e x).val y.val (values x) edge)

/-- 所有入图、临界点和交换律都属于同一个实际锥。
`projections` 的目标由 `N` 的实际隶属结构构造。 -/
structure Nd_cone_pair_d (G P N ν i₀ a₀ X₀ i₁ a₁ X₁ f₀ f₁ : M.Domain) : Prop where
  target_member : M.mem ν N
  left_source : M.mem a₀ X₀
  right_source : M.mem a₁ X₁
  left_leg : Rd_entry_d i₀ f₀ P
  right_leg : Rd_entry_d i₁ f₁ P
  left_function : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ X₀ N
  right_function : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ X₁ N
  left_critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X₀ f₀ a₀ ν
  right_critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X₁ f₁ a₁ ν
  critical_lt : M.mem a₀ a₁
  transition : ∃ σ, It_map_d G i₀ i₁ σ ∧ Rd_entry_d a₀ a₁ σ
  projections :
    let A := rt_model_l X₀ ⟨⟨a₀, left_source⟩⟩
    let B := rt_model_l X₁ ⟨⟨a₁, right_source⟩⟩
    let L := rt_model_l N ⟨⟨ν, target_member⟩⟩
    ∃ (e₀ : A.Domain → L.Domain) (e₁ : B.Domain → L.Domain),
      Pe_d e₀ ∧ Pe_d e₁ ∧
      (∀ x y, e₀ x = y ↔ Rd_entry_d x.val y.val f₀) ∧
      (∀ x y, e₁ x = y ↔ Rd_entry_d x.val y.val f₁) ∧
      e₀ ⟨a₀, left_source⟩ = ⟨ν, target_member⟩ ∧
      e₁ ⟨a₁, right_source⟩ = ⟨ν, target_member⟩ ∧
      (e₀ ⟨a₀, left_source⟩).val ≠ a₀ ∧
      (e₁ ⟨a₁, right_source⟩).val ≠ a₁ ∧
      ∀ σ, It_map_d G i₀ i₁ σ → ∀ x y,
        Rd_entry_d x.val y.val σ → e₀ x = e₁ y

/-- 从原主动历史的两个严格有序阶段构造两条规范入图。
临界点及其严格移动由原扩张子历史产生。 -/
theoremₛ Nd_top_predicate_history_d.cone_pair_l
    {ω c₀ α T Q G E C d N W P i₀ a₀ c X R i₁ a₁ b Y S}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (start : Rd_entry_d i₀ a₀ C) (row : Rd_entry_d i₀ c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (aX : M.mem a₀ X)
    (later : Rd_entry_d i₁ a₁ C) (later_row : Rd_entry_d i₁ b Q)
    (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (ty : M.TransitiveSet Y) (aY : M.mem a₁ Y)
    (before : M.mem i₀ i₁) :
    ∃ ν, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧
      ∃ f₀ f₁, Nd_cone_pair_d Z G P N ν i₀ a₀ X i₁ a₁ Y f₀ f₁ := by
  obtain_dep ⟨ν, νN, cofinal, read, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  have hi₀ := (h.criticals.1.2.2 i₀).mpr ⟨a₀, start⟩
  have hi₁ := (h.criticals.1.2.2 i₁).mpr ⟨a₁, later⟩
  obtain_dep ⟨f₀, hf₀⟩ := (cone.domain i₀).mp hi₀
  obtain_dep ⟨f₁, hf₁⟩ := (cone.domain i₁).mp hi₁
  have left := cone.elementary i₀ f₀ c X R hf₀ row mx.1
  have right := cone.elementary i₁ f₁ b Y S hf₁ later_row my.1
  have cr₀ := critical i₀ a₀ f₀ c X R start hf₀ row mx tx aX
  have cr₁ := critical i₁ a₁ f₁ b Y S later hf₁ later_row my ty aY
  obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
    (h.linear.forward_l h.tree.diagram.order hi₀ hi₁ (Or.inr before))
  have image := h.critical_image Z edge start later
  have rise := cofinal.isIncreasing.2 i₀ hi₀ i₁ hi₁ before a₀ a₁ start later
  refine ⟨ν, cofinal, f₀, f₁, νN, aX, aY, hf₀, hf₁, left.1, right.1,
    cr₀, cr₁, rise, ⟨σ, edge, image⟩, ?_⟩
  obtain_dep ⟨e₀, elem₀, read₀⟩ := nd_smem_project_graph_l Z h.tree.omega mx mn left
    ⟨⟨a₀, aX⟩⟩ ⟨⟨ν, νN⟩⟩
  obtain_dep ⟨e₁, elem₁, read₁⟩ := nd_smem_project_graph_l Z h.tree.omega my mn right
    ⟨⟨a₁, aY⟩⟩ ⟨⟨ν, νN⟩⟩
  have moved₀ := (read₀ ⟨a₀, aX⟩ ⟨ν, νN⟩).mpr cr₀.image
  have moved₁ := (read₁ ⟨a₁, aY⟩ ⟨ν, νN⟩).mpr cr₁.image
  refine ⟨e₀, e₁, elem₀, elem₁, read₀, read₁, moved₀, moved₁, ?_, ?_, ?_⟩
  · intro fixed
    exact cr₀.moved (fixed.symm.trans (congrArg Subtype.val moved₀))
  · intro fixed
    exact cr₁.moved (fixed.symm.trans (congrArg Subtype.val moved₁))
  · intro σ edge x y xy
    apply (read₀ x (e₁ y)).mpr
    exact cone.commute i₀ i₁ σ f₀ f₁ edge hf₀ hf₁ x.val y.val (e₁ y).val xy
      ((read₁ y (e₁ y)).mp rfl)

/-- 在同一极限中联立两条实际入图、秩截段的共尾强性和全阶段的
Woodin 共尾语义。每个 strong 候选保留原规范入腿及逐点固定证书。 -/
theoremₛ Nd_top_predicate_history_d.cone_pair_semantics_l
    {ω c₀ α T Q G E C d N W P i₀ a₀ c X R A i₁ a₁ b Y S}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (start : Rd_entry_d i₀ a₀ C) (row : Rd_entry_d i₀ c Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (aX : M.mem a₀ X)
    (cut : Nd_rank_cut_d X a₀ A) (strong : Nd_cut_strongs_d A)
    (later : Rd_entry_d i₁ a₁ C) (later_row : Rd_entry_d i₁ b Q)
    (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (ty : M.TransitiveSet Y) (aY : M.mem a₁ Y)
    (before : M.mem i₀ i₁)
    (JN : kpair_convention_l.Interpretation (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1))
    (woodins : ∀ i a b Y S, Rd_entry_d i a C → Rd_entry_d i b Q →
      ∀ (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S) (haY : M.mem a Y),
        let H := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1
        ∃ J : kpair_convention_l.Interpretation H,
          ∀ x : H.Domain, H.mem x ⟨a, haY⟩ →
            ∃ δ, H.mem δ ⟨a, haY⟩ ∧ H.mem x δ ∧ Woodin_d J δ) :
    ∃ (ν U f₀ f₁ : M.Domain)
      (pair : Nd_cone_pair_d Z G P N ν i₀ a₀ X i₁ a₁ Y f₀ f₁),
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Nd_rank_cut_d N ν U ∧ Nd_cut_strongs_d U ∧
      Nd_cardinals_cofinal_d (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1)
        nd_woodin_m ⟨ν, pair.target_member⟩ ∧
      ∀ x, M.mem x ν → ∃ i a f b Y S B μ,
        Nd_cone_strong_witness_d Z Q C P U x i a f b Y S B μ ν := by
  obtain_dep ⟨ν, νN, U, cof, limitCut, limitStrong, wd, witnesses⟩ :=
    h.cone_rank_strongs_and_woodins_l Z lim cone mn tn start row mx tx aX cut strong JN woodins
  obtain_dep ⟨ν', cof', f₀, f₁, pair⟩ :=
    h.cone_pair_l Z lim cone mn tn start row mx tx aX later later_row my ty aY before
  obtain_dep ⟨D, ran, un⟩ := cof.isLimit.2.2
  obtain_dep ⟨D', ran', un'⟩ := cof'.isLimit.2.2
  have equal : ν' = ν := Z.1.eq_of_same_members ν' ν (fun x => (un' x).trans
    ((exists_congr fun a => and_congr ((ran' a).trans (ran a).symm) Iff.rfl).trans (un x).symm))
  subst ν'
  exact ⟨ν, U, f₀, f₁, pair, cof, limitCut, limitStrong, wd, witnesses⟩

end YesMetaZFC.SetTheory.LargeCardinal
