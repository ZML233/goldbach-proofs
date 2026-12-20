import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.DropWitness
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # Neeman 定义 4.2.6 的换源集合

从原树的后继节点、实际树前驱与入腿分离严格见证下降的位置。
同一个节点的前驱、入腿与见证值唯一，因此判据能在任意给定的实际边上读回。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate It_witness_switch_d / it_witness_switch_m (T G Θ s) in M using Z.1 :=
  ⟪∃ n k f θₖ θₛ y, KP.succ0_sat_l(s, n) ∧ it_pred_sat_l(T, k, s) ∧
    it_map_sat_l(G, k, s, f) ∧ rd_entry0_sat_l(k, θₖ, Θ) ∧
    rd_entry0_sat_l(s, θₛ, Θ) ∧ rd_entry0_sat_l(θₖ, y, f) ∧ θₛ ∈ y⟫

/-- 从给定见证构造完整的换源集合，并在实际后继边上分别读出严格下降与等号。 -/
theoremₛ It_drop_witness_d.switch_set_l {ω α T Q G E Θ}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) :
    ∃ S, (∀ s, M.mem s S ↔ It_witness_switch_d T G Θ s) ∧
      ∀ s n k f θₖ θₛ y, M.SuccessorOf s n → It_pred_d T k s → It_map_d G k s f →
        Rd_entry_d k θₖ Θ → Rd_entry_d s θₛ Θ → Rd_entry_d θₖ y f →
        (M.mem s S ↔ M.mem θₛ y) ∧ (¬ M.mem s S ↔ θₛ = y) := by
  obtainₛ S, separate := ⟪s ∈ α | It_witness_switch_d(T, G, Θ, s)⟫
  have readS s : M.mem s S ↔ It_witness_switch_d T G Θ s := by
    refine (separate s).trans ⟨And.right, ?_⟩
    intro descent
    have inside : M.mem s α := by
      obtain_dep ⟨_, k, f, _, _, _, _, _, edge, _⟩ := descent
      exact (diagram.order.bound k s (diagram.map_bound_l Z edge)).2
    exact ⟨inside, descent⟩
  refine ⟨S, readS, ?_⟩
  intro s n k f θₖ θₛ y successor pred edge source target value
  have strict : M.mem s S ↔ M.mem θₛ y := by
    constructor
    · intro hs
      obtain_dep ⟨_, k', f', θₖ', θₛ', y', _, pred', edge', source', target', value', lt⟩ :=
        (readS s).mp hs
      obtain_dep ⟨hk, hsα⟩ := diagram.order.bound k s (diagram.map_bound_l Z edge)
      have predEq := It_pred_d.unique_l Z diagram.order pred' pred hsα
      subst k'
      have mapEq := diagram.map_unique_l Z edge' edge
      subst f'
      have sourceEq := witness.function.2 k θₖ' θₖ source' source
      have targetEq := witness.function.2 s θₛ' θₛ target' target
      subst θₖ' θₛ'
      obtain_dep ⟨a, X, R, ha, mx⟩ := diagram.model_l Z hk
      obtain_dep ⟨b, Y, U, hb, my⟩ := diagram.model_l Z hsα
      have map := diagram.elementary k s f a X R b Y U edge ha hb mx my
      exact map.1.1.1.2 θₖ y' y value' value ▸ lt
    · intro lt
      exact (readS s).mpr ⟨n, k, f, θₖ, θₛ, y, successor, pred, edge, source, target, value, lt⟩
  refine ⟨strict, ?_⟩
  constructor
  · intro outside
    exact (witness.nondecreasing k s θₖ θₛ f y edge source target value).elim id
      (fun lt => (outside (strict.mpr lt)).elim)
  · intro eq hs
    exact KP.mem_irrefl_d (ZF.modelsKP Z) y (eq ▸ strict.mp hs)

end YesMetaZFC.SetTheory.LargeCardinal
