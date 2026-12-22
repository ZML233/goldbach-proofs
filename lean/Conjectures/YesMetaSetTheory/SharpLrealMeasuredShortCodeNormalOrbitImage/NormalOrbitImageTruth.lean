import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredCode
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage.NormalOrbitImage
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage.WindowParameterBit

/-! # 原短项特征码在正规临界轨道实际像层上的读取

原公式蓝图的位同时解释短项逆坍塌的坐标和正规对角的有限临界轨道。
在原大集上得到的全称读位条件随原对角搬运。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem sharp_lr_pr_window_truth_l (Z : M.Models ZF)
    {X R c B : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (nx : Nonempty {x // M.mem x X}) (bx : M.mem B X)
    {n m : Nat} (a : Fin n → M.Domain) (ax : ∀ i, M.mem (a i) X)
    (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) (φ : LpExpandedFormula (n + m)) :
    let N := rt_model_l X nx
    let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
      a r B ax (fun i => tr B bx (r i) (rb i)) bx
    let ρ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
    lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) ρ φ ↔
      SharpLRWindowParameterTruth_d tr bx a ax r rb φ := by
  dsimp only
  let N := rt_model_l X nx
  let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
    a r B ax (fun i => tr B bx (r i) (rb i)) bx
  let ρ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
  let left (i : Fin n) : N.Domain := ⟨a i, ax i⟩
  let right (i : Fin m) : N.Domain := ⟨r i, tr B bx (r i) (rb i)⟩
  let tuple : Fin (n + m) → N.Domain :=
    Fin.addCases (m := n) (n := m) (motive := fun _ => N.Domain) left right
  let tupleValues : Fin (n + m) → M.Domain :=
    Fin.addCases (m := n) (n := m) (motive := fun _ => M.Domain) a r
  have slots (i : Fin (n + m)) : (ρ.bound i).val = (tuple i).val := by
    change Pr_values_l a r B i.castSucc = (tuple i).val
    simp only [Pr_values_l, Fin.lastCases_castSucc]
    change tupleValues i = (tuple i).val
    refine Fin.addCases (m := n) (n := m) (motive := fun j => tupleValues j = (tuple j).val) ?_ ?_ i
    · intro j
      have point : tuple (Fin.castAdd m j) = left j :=
        Fin.addCases_left (m := n) (n := m) (motive := fun _ => N.Domain)
          (left := left) (right := right) j
      have value : tupleValues (Fin.castAdd m j) = a j :=
        Fin.addCases_left (m := n) (n := m) (motive := fun _ => M.Domain)
          (left := a) (right := r) j
      exact value.trans (congrArg (fun y : N.Domain => y.val) point).symm
    · intro j
      have point : tuple (Fin.natAdd n j) = right j :=
        Fin.addCases_right (m := n) (n := m) (motive := fun _ => N.Domain)
          (left := left) (right := right) j
      have value : tupleValues (Fin.natAdd n j) = r j :=
        Fin.addCases_right (m := n) (n := m) (motive := fun _ => M.Domain)
          (left := a) (right := r) j
      exact value.trans (congrArg (fun y : N.Domain => y.val) point).symm
  let τ : Env N (n + m) := ⟨tuple, ρ.free⟩
  have bound : ρ.bound = tuple := funext (fun i => Subtype.ext (slots i))
  have eq : ρ = τ :=
    congrArg (fun g : Fin (n + m) → N.Domain => (⟨g, ρ.free⟩ : Env N (n + m))) bound
  exact Iff.of_eq (congrArg
    (fun ε : Env N (n + m) => lp_expanded_satisfies_l (fun y : N.Domain => M.mem y.val B) ε φ) eq)

variable (hZFC : M.Models ZFC)

private theorem sharp_lr_measured_uniform_bit_l {ω B S D : M.Domain}
    {seed : Lr_seed_d (ZFC.models_zf_l hZFC) ω B S} {W : SharpSeedMeasuredWindow_m (ZFC.models_zf_l hZFC) ω B S B}
    (blueprint : SharpSeedMeasuredBlueprint_d (ZFC.models_zf_l hZFC) W D)
    {m : Nat} {r : Fin m → M.Domain} {rb : ∀ i, M.mem (r i) B} {p V o x : M.Domain}
    (measured : SharpSeedMeasuredRealCode_d (ZFC.models_zf_l hZFC) seed W D r rb p V o x)
    {n : Nat} (φ : LpExpandedFormula (n + m)) (closed : φ.FreeClosed) :
    let layer := W.fullChart.layer
    let bx := layer.graph.output_mem_of_pairMember (layer.seed_members B seed.2.2.1)
    let sub : M.MemberSubset W.indiscernibles W.target := fun a ha =>
      ((layer.cut a).mp (W.measure.ultra.1.1 W.indiscernibles W.large a ha)).1
    ∃ v, M.mem v ω ∧ ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) W.indiscernibles),
      (∀ i j, i < j → M.mem (a i) (a j)) →
      (M.mem v V ↔ SharpLRWindowParameterTruth_d layer.target_transitive bx a
        (fun i => sub _ (ha i)) r rb φ) := by
  let layer := W.fullChart.layer
  let bx := layer.graph.output_mem_of_pairMember (layer.seed_members B seed.2.2.1)
  let N := rt_model_l W.target layer.target_nonempty
  have hHκ := W.measure.ultra.1.1 W.indiscernibles W.large
  have hHX : M.MemberSubset W.indiscernibles W.target := fun a ha => ((layer.cut a).mp (hHκ a ha)).1
  have hBX := layer.target_transitive B bx
  obtain ⟨_, _, _, _, _, _, _, _, family, bp⟩ := blueprint.tasks
  let name : Term (n + m + 1) := .bound (Fin.last (n + m))
  let slots (i : Fin (n + m)) : Term (n + m + 1) := .bound i.castSucc
  let ψ := sharp_named_formula_m φ name slots
  have cp : ψ.FreeClosed := sharp_named_formula_closed_l φ closed name slots rfl (fun _ => rfl)
  obtain_dep ⟨v, vω, table⟩ := measured.code.read_formula_l (ZFC.models_zf_l hZFC) seed.1.1 W.limit.1 W.source hHκ hHX hBX bx
    family bp blueprint.indiscernible r rb measured.parameters ψ cp layer.target_nonempty
  refine ⟨v, vω, fun a ha inc => ?_⟩
  let η := Internal.pr_env_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (R := W.relation) W.source.1.2.1 a r B
    (fun i => hHX _ (ha i)) (fun i => hBX (r i) (rb i)) bx
  let τ : Env N (n + m + 1) := ⟨η.bound, η.free⟩
  let ρ : Env N (n + m) := ⟨fun i => η.bound i.castSucc, fun _ => ⟨B, bx⟩⟩
  have hname : name.eval τ = (⟨B, bx⟩ : N.Domain) := by
    apply Subtype.ext
    change Pr_values_l a r B (Fin.last (n + m)) = B
    exact Fin.lastCases_last
  have semantic := sharp_named_formula_sat_l (rt_model_ext_l (ZFC.models_zf_l hZFC).1 layer.target_transitive layer.target_nonempty)
    φ closed (⟨B, bx⟩ : N.Domain) name slots τ ρ hname (fun _ => rfl)
  exact (table a ha inc).trans (semantic.trans (sharp_lr_pr_window_truth_l (ZFC.models_zf_l hZFC) W.source
    layer.target_transitive layer.target_nonempty bx a (fun i => hHX _ (ha i)) r rb φ))

/-- 一个原特征图的同一位同时解释给定短阶段的逆坍塌坐标和所有有限正规临界
    轨道初段的递增子列。后者的真值在实际迭代像层中解释。 -/
theorem SharpSeedMeasuredRealCode_d.normal_orbit_image_read_l {ω B S D : M.Domain}
    {seed : Lr_seed_d (ZFC.models_zf_l hZFC) ω B S} {W : SharpSeedMeasuredWindow_m (ZFC.models_zf_l hZFC) ω B S B}
    (blueprint : SharpSeedMeasuredBlueprint_d (ZFC.models_zf_l hZFC) W D)
    {m : Nat} {r : Fin m → M.Domain} {rb : ∀ i, M.mem (r i) B} {p V o x : M.Domain}
    (measured : SharpSeedMeasuredRealCode_d (ZFC.models_zf_l hZFC) seed W D r rb p V o x)
    (above : M.mem ω W.height) (d : M.Domain → M.Domain)
    (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) W.measure.ultra a (d a))
    {n : Nat} (φ : LpExpandedFormula (n + m)) (closed : φ.FreeClosed) :
    let orbit := W.normal_orbit_image_l hZFC seed above d values
    ∃ v, M.mem v ω ∧
      (∀ t (indices : Fin n → Nat) (inside : ∀ i, indices i < t),
        (∀ i j, i < j → indices i < indices j) →
        let a (i : Fin n) := sharp_lr_diagonal_iter_l d (indices i) W.height
        let ax (i : Fin n) := orbit.subset t _ (orbit.orbit _ t (inside i))
        (Rd_entry_d v o x ↔
          SharpLRWindowParameterTruth_d (orbit.transitive t) (orbit.containsName t) a ax r rb φ)) ∧
      ∀ {δ C k E L : M.Domain} (stage : SharpSeedMeasuredStage_d (ZFC.models_zf_l hZFC) W δ C k E L)
        (indices : Fin n → M.Domain), (∀ i, M.mem (indices i) δ) →
        (∀ i j, i < j → M.mem (indices i) (indices j)) →
        ∃ (a s : Fin n → M.Domain) (edges : ∀ i, Rd_entry_d (s i) (a i) k),
          (∀ i, Rd_entry_d (indices i) (a i) E ∧ Rd_entry_d (indices i) (a i) W.enumeration) ∧
          (∀ i, Rd_entry_d (s i) (a i) W.inverse) ∧
          (∀ i t, sharp_lr_diagonal_iter_l d t (a i) = a i) ∧ Rd_entry_d x x k ∧
          let A := stage.stage.layer_l (ZFC.models_zf_l hZFC)
          let bc := A.graph.input_mem_of_pairMember (A.seed_members B seed.2.2.1)
          (Rd_entry_d v o x ↔ SharpLRWindowParameterTruth_d A.source_transitive bc s
            (fun i => A.graph.input_mem_of_pairMember (edges i)) r rb φ) := by
  let orbit := W.normal_orbit_image_l hZFC seed above d values
  let X := sharp_lr_diagonal_iter_l d
  obtain ⟨v, vω, original⟩ := sharp_lr_measured_uniform_bit_l hZFC blueprint measured φ closed
  have fixV : d V = V := orbit.fixedNaturalSubset V (fun a ha => ((measured.code a).mp ha).1)
  have fixv : d v = v := orbit.fixedBelow v (W.limit.1.transitive ω above v vω)
  have bitAt (t : Nat) : ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) (X t W.indiscernibles)),
      (∀ i j, i < j → M.mem (a i) (a j)) →
      (M.mem v V ↔ SharpLRWindowParameterTruth_d (orbit.transitive t) (orbit.containsName t) a
        (fun i => orbit.subset t _ (ha i)) r rb φ) := by
    induction t with
    | zero => exact original
    | succ t ih =>
      exact sharp_lr_window_parameter_bit_image_l (ZFC.models_zf_l hZFC).1 d orbit.delta
        (orbit.transitive t) (orbit.transitive (t + 1)) (orbit.subset t) (orbit.subset (t + 1))
        (orbit.containsName t) (orbit.containsName (t + 1)) orbit.fixedName fixV fixv
        r rb (fun i => orbit.fixedReal (r i) (rb i)) φ closed ih
  refine ⟨v, vω, ?_, ?_⟩
  · intro t indices inside increasing
    let a (i : Fin n) := X (indices i) W.height
    have ha (i : Fin n) : M.mem (a i) (X t W.indiscernibles) := orbit.orbit _ t (inside i)
    exact (measured.bits v).trans (bitAt t a ha (fun i j ij => orbit.increasing _ _ (increasing i j ij)))
  · intro δ C k E L stage indices inside increasing
    have total (i : Fin n) : ∃ a, Rd_entry_d (indices i) a E :=
      (stage.enumerates.1.1.2.2 (indices i) (inside i)).imp (fun _ h => h.2)
    obtain ⟨a, rows⟩ := wt_collect_l total
    have enum (i : Fin n) : Rd_entry_d (indices i) (a i) W.enumeration :=
      ((stage.restrict.2 (indices i) (a i)).mp (rows i)).2
    have ha (i : Fin n) : M.mem (a i) W.indiscernibles :=
      W.enumerates.1.1.output_mem_of_pairMember (enum i)
    have inc (i j : Fin n) (lt : i < j) : M.mem (a i) (a j) :=
      stage.increasing.2 (indices i) (inside i) (indices j) (inside j) (increasing i j lt)
        (a i) (a j) (rows i) (rows j)
    obtain ⟨s, edges⟩ := wt_collect_l (fun i =>
      stage.represented (a i) (stage.enumerates.1.1.output_mem_of_pairMember (rows i)))
    have fix (i : Fin n) (t : Nat) : X t (a i) = a i := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change d (X t (a i)) = a i
        rw [ih]
        exact orbit.fixedBelow (a i) (W.measure.ultra.1.1 W.indiscernibles W.large (a i) (ha i))
    let A := stage.stage.layer_l (ZFC.models_zf_l hZFC)
    have bx := A.graph.output_mem_of_pairMember (A.seed_members B seed.2.2.1)
    let alongFull := stage.stage.into_full_l (ZFC.models_zf_l hZFC) seed.1.1
    refine ⟨a, s, edges, fun i => ⟨rows i, enum i⟩, fun i => alongFull _ _ (edges i), fix,
      measured.fixed_short stage, ?_⟩
    have transfer := sharp_lr_layer_parameter_truth_l (ZFC.models_zf_l hZFC) seed A W.source r rb φ closed s a edges
    have target := sharp_lr_pr_window_truth_l (ZFC.models_zf_l hZFC) W.source A.target_transitive A.target_nonempty
      bx a (fun i => A.graph.output_mem_of_pairMember (edges i)) r rb φ
    exact (measured.bits v).trans ((bitAt 0 a ha inc).trans ((transfer.trans target).symm))

end YesMetaZFC.SetTheory.InnerModel.Relative
