import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubSwitchSet
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 从原树的实际后继读取换源和超幂数据

Neeman 引理 4.2.9 的两种情况比较同一条原树入边上的见证值。
从扩张子所属、前驱和目标三行恢复该边的常值超幂，并把见证值的像送到同一目标。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ It_tree_d.intermediary_ultra_row_l
    {ω root len T Q G E Θ i n s a d b X R Y S P U p κ L F j θᵢ θₛ : M.Domain}
    (tree : It_tree_d Z ω root len T Q G E)
    (witness : It_drop_witness_d Z ω len Q G E Θ)
    (atStage : M.mem s len) (succ : M.SuccessorOf s n) (pred : It_pred_d T i s)
    (ownerRow : Rd_entry_d n a Q) (parentRow : Rd_entry_d i d Q) (targetRow : Rd_entry_d s b Q)
    (edge : It_map_d G i s j) (moveRow : Rd_entry_d n p E) (payload : It_payload_d p κ L F)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R) (ownerTrans : M.TransitiveSet X) (ownerPower : Sc_power_d X)
    (parentModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (parentTrans : M.TransitiveSet Y)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P U) (targetTrans : M.TransitiveSet P)
    (before : Rd_entry_d i θᵢ Θ) (after : Rd_entry_d s θₛ Θ) :
    It_active_d Z ω a d b j p ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F ∧ Ea_agree_d ω κ X Y ∧ M.IsOrdinal κ ∧
    ∃ K y, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K Y S ∧ Em_source_d ω κ L Y F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L Y F ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F d b j ∧ Rd_entry_d θᵢ y j ∧ Sc_inaccessible_d ω P y ∧
      (It_witness_switch_d T G Θ s ↔ M.mem θₛ y) ∧ (¬ It_witness_switch_d T G Θ s ↔ θₛ = y) := by
  let diagram := tree.diagram
  obtain_dep ⟨i', a', d', b', j', p', pred', own', par', tar', edge', move', step⟩ :=
    tree.steps n s atStage succ
  have ei := pred'.unique_l Z diagram.order pred atStage
  subst i'
  have ea := diagram.model_function.2 n a' a own' ownerRow
  subst a'
  have ed := diagram.model_function.2 i d' d par' parentRow
  subst d'
  have eb := diagram.model_function.2 s b' b tar' targetRow
  subst b'
  have ej := diagram.map_unique_l Z edge' edge
  subst j'
  have ep := tree.move_function.2 n p' p move' moveRow
  subst p'
  have active : It_active_d Z ω a d b j p := by
    rcases step with ⟨empty, _, _, _⟩ | real
    · obtain_dep ⟨q, pk, _⟩ := payload
      obtain_dep ⟨x, _, _, _, hx⟩ := pk
      exact (empty x ((hx x).mpr (Or.inl rfl))).elim
    · exact real
  obtain_dep ⟨X', R', Kx, modelX, sourceX⟩ :=
    (tree.sources n a ownerRow).mem_l Z ⟨X, R, ownerModel, ownerTrans⟩
  obtain_dep ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) modelX.1 ownerModel.1
  subst X' R'
  obtain_dep ⟨Y', S', Ky, modelY, sourceY⟩ :=
    (tree.sources i d parentRow).mem_l Z ⟨Y, S, parentModel, parentTrans⟩
  obtain_dep ⟨ey, es⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) modelY.1 parentModel.1
  subst Y' S'
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l Z sourceX sourceY ownerModel parentModel
    targetModel targetTrans payload
  obtain_dep ⟨ord, _⟩ := loc.ordinals_l (ZF.modelsKP Z) ownerTrans sourceX.code
  obtain_dep ⟨_, κX, _, _, short⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) sourceX.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at short
  obtain_dep ⟨K₀, sourceOwn⟩ := sourceX.rebase_l κX (ord.transitive ω short.1.2.2.1)
    (sc_ordinal_small_l Z tree.omega ownerTrans ownerModel sourceX.theory κX ord)
  obtain_dep ⟨K, sourcePar⟩ := agree.subset_l.alphabet_l Z sourceOwn sourceY ord
  have family := (loc.measures_l Z tree.omega (sourceOwn.read_source_l Z) sourceOwn.code
    sourceOwn.theory (fun _ D _ hD _ => ownerPower D hD)).transfer_l agree
  have coherent := (loc.coherent_l Z (sourceOwn.read_source_l Z) sourceOwn.code).transfer_l Z agree
  have elementary := ultra.elementary_l Z parentModel.1 targetModel.1
  have inaccessible := witness.inaccessible i d Y S θᵢ parentRow parentModel before
  have heightMem : M.mem θᵢ Y := by
    obtain ⟨_, heightMem, _⟩ := inaccessible
    exact heightMem
  obtain_dep ⟨y, _, image⟩ := elementary.1.1.2.2 θᵢ heightMem
  have inaccessibleImage := inaccessible.map_l Z tree.omega parentTrans targetTrans parentModel targetModel elementary image
  obtain_dep ⟨Switch, readSwitch, cases⟩ := witness.switch_set_l Z diagram
  obtain_dep ⟨drop, keep⟩ := cases s n i j θᵢ θₛ y succ pred edge before after image
  exact ⟨active, loc, agree, ord, K, y, sourcePar, family, coherent, ultra, image, inaccessibleImage,
    (readSwitch s).symm.trans drop, (not_congr (readSwitch s).symm).trans keep⟩

end YesMetaZFC.SetTheory.LargeCardinal
