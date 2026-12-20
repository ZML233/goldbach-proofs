import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.TailOrdinalFixation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # Steel 比较枝在截点以下的固定性

从原操作行取得活动短扩张子及其实际超幂，计算这条后继箭头的临界点。
对空操作，从初始节点到该边前驱的箭头证明所需序数仍在定义域内。
两种后继情形都固定截点以下的序数，故实际枝极限的入腿也固定它们。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ steel_active_fixed_l {ω c d b f p κ L F X R Y S N W K K'}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N W)
    (tn : M.TransitiveSet N) (power : Sc_power_d X)
    (payload : It_payload_d p κ L F) (active : It_active_d Z ω c d b f p) :
    ∀ x, M.mem x κ → Rd_entry_d x x f := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨localExtender, agreement, ultra⟩ :=
    active.read_l Z owner parent mx my mn tn payload
  have oκ := (localExtender.ordinals_l k owner.transitive owner.code).1
  obtain_dep ⟨_, κX, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp localExtender
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have κL : M.mem κ L := pre.1.2.2.2.2.1
  obtain_dep ⟨K₀, ownerκ⟩ := owner.rebase_l κX (oκ.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive mx owner.theory κX oκ)
  obtain_dep ⟨K₁, parentκ⟩ := agreement.subset_l.alphabet_l Z ownerκ parent oκ
  have reverse : Ea_agree_d ω κ Y X := fun n D A hn space sub =>
    (agreement n D A hn space sub).symm
  have family := (localExtender.measures_l Z owner.omega (ownerκ.read_source_l Z) ownerκ.code
    ownerκ.theory (fun _ D _ hD _ => power D hD)).transfer_l agreement
  have map := ultra.elementary_l Z my.1 mn.1
  obtain_dep ⟨κ', _, image⟩ := map.1.1.2.2 κ parentκ.cardinal_mem
  exact (ultra.critical_l Z parentκ family ownerκ reverse localExtender κL my mn image).fixed

/-- 记录一条来自比较树的实际共尾枝入腿。每条活动边的临界点界从同一操作行读取。 -/
def Steel_above_cut_leg_d (ω δ X C f : M.Domain) : Prop :=
  ∃ c₀ α T Q G E B a c R d W P,
    It_tree_d Z ω c₀ α T Q G E ∧ It_branch_d α T B ∧
    M.mem a B ∧ Rd_entry_d a c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧
    (∀ i q, M.mem i α → Rd_entry_d i q Q →
      ∃ Y S, Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S ∧ M.TransitiveSet Y ∧ Sc_power_d Y) ∧
    (∀ i j n p κ L F, M.mem i B → M.mem j B → (a = i ∨ M.mem a i) →
      M.SuccessorOf j n → It_pred_d T i j → Rd_entry_d n p E → It_payload_d p κ L F →
      M.MemberSubset δ κ) ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) d C W ∧ M.TransitiveSet C ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d C W P ∧ Rd_entry_d a f P

/-- 截点以下的序数在实际极限入腿中逐个取恒等值。 -/
theoremₛ Steel_above_cut_leg_d.fixed_l {ω δ X C f : M.Domain}
    (h : Steel_above_cut_leg_d Z ω δ X C f)
    (ordinal : M.IsOrdinal δ) (low : M.MemberSubset δ X) :
    ∀ x, M.mem x δ → Rd_entry_d x x f := by
  obtain_dep ⟨c₀, α, T, Q, G, E, B, a, c, R, d, W, P, tree, branch, ha, row, mx, tx, stages,
    above, target, tc, cone, leg⟩ := h
  let k := ZF.modelsKP Z
  let diagram := tree.diagram
  have sourceAt {i q} (hi : M.mem i α) (iq : Rd_entry_d i q Q) :
      ∃ Y S K, Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S ∧ Sc_power_d Y := by
    obtain_dep ⟨Y, S, model, trans, power⟩ := stages i q hi iq
    obtain_dep ⟨U, V, K, other, source⟩ := (tree.sources i q iq).mem_l Z ⟨Y, S, model, trans⟩
    obtain_dep ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) other.1 model.1
    subst U V
    exact ⟨Y, S, K, model, source, power⟩
  have branchStages i q (hi : M.mem i B) (iq : Rd_entry_d i q Q) : It_mem_d (kp_pair_l (ZF.modelsKP Z)) q := by
    obtain_dep ⟨Y, S, model, trans, _⟩ := stages i q (branch.subset i hi) iq
    exact ⟨Y, S, model, trans⟩
  have successorFixed i j n g x (hi : M.mem i B) (hj : M.mem j B)
      (ai : a = i ∨ M.mem a i) (succ : M.SuccessorOf j n) (pred : It_pred_d T i j)
      (arrow : It_map_d G i j g) (hx : M.mem x δ) : Rd_entry_d x x g := by
    have hiα := branch.subset i hi
    have hjα := branch.subset j hj
    obtain_dep ⟨i₀, owner, parent, child, g₀, p, pred₀, ownerRow, parentRow, childRow,
      originalArrow, move, step⟩ := tree.steps n j hjα succ
    have samePred := pred₀.unique_l Z diagram.order pred hjα
    subst i₀
    have sameArrow := diagram.map_unique_l Z originalArrow arrow
    subst g₀
    obtain_dep ⟨Y, S, K, my, parentSource, _⟩ := sourceAt hiα parentRow
    obtain_dep ⟨N, U, mn, tn, _⟩ := stages j child hjα childRow
    rcases step with ⟨_, _, _, identity⟩ | activity
    · obtain_dep ⟨v, av⟩ := diagram.map_l Z (branch.forward_l diagram.order ha hi ai)
      have incoming := diagram.elementary a i v c X R parent Y S av row parentRow mx.1 my.1
      obtain_dep ⟨y, hy, xy⟩ := incoming.1.1.2.2 x (low x hx)
      have ox := ordinal.mem hx
      have oy := incoming.ordinal_l Z tree.omega tx parentSource.transitive mx my xy ox
      have xyOrd := incoming.ordinal_le_l Z tree.omega tx parentSource.transitive mx my xy ox
      have xY := KP.ordinal_mem_transitive_of_subset_l k ox oy xyOrd parentSource.transitive hy
      have outgoing := diagram.elementary i j g parent Y S child N U arrow parentRow childRow my.1 mn.1
      obtain_dep ⟨z, _, xz⟩ := outgoing.1.1.2.2 x xY
      have sameValue := identity x z xz
      subst z
      exact xz
    · have coordinates : ∃ κ L F, It_payload_d p κ L F := by
        obtain_dep ⟨κ, L, F, _, _, _, _, payload, _⟩ := activity
        exact ⟨κ, L, F, payload⟩
      obtain_dep ⟨κ, L, F, payload⟩ := coordinates
      have hnα := diagram.order.ordinal.transitive j hjα n succ.predecessor_mem
      obtain_dep ⟨A, V, K₀, mo, ownerSource, power⟩ := sourceAt hnα ownerRow
      exact steel_active_fixed_l Z ownerSource parentSource mo my mn tn power payload activity
        x (above i j n p κ L F hi hj ai succ pred move payload x hx)
  exact tree.toIt_tree_core_d.fix_branch_cone_ordinals_l Z branch ha row mx tx branchStages
    ordinal low successorFixed target tc cone f leg

end YesMetaZFC.SetTheory.LargeCardinal
