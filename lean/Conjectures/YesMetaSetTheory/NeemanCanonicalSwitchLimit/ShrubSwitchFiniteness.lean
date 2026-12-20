import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.WitnessStabilization
import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.ShrubLimitTail
import YesMetaZFC.SetTheory.MembershipInduction

/-! # Neeman §4.2 的换源集内部有限性

对原树的序数节点做对象模型的成员归纳。后继处换源点来自其树前驱及
该前驱自身。极限处利用实际入腿给出的见证稳定点得到同样的控制。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 如果换源只发生在实际后继步的严格见证下降处，则每条极限枝上的
换源集在背景 ZF 模型内部有限。 -/
theoremₛ It_drop_witness_d.finite_switches_l {ω c₀ α T Q G E Θ S}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (switches : ∀ s, M.mem s S →
      ∃ n k f θₖ θₛ y, M.SuccessorOf s n ∧ It_pred_d T k s ∧ It_map_d G k s f ∧
        Rd_entry_d k θₖ Θ ∧ Rd_entry_d s θₛ Θ ∧ Rd_entry_d θₖ y f ∧ M.mem θₛ y) :
    It_shrub_switches_d Z ω α T S := by
  let K := ZF.modelsKP Z
  let order := tree.diagram.order
  let ρ : Env M 4 :=
    ⟨Fin.cases α (Fin.cases ω (Fin.cases T (fun _ => S))), fun _ => α⟩
  let φ : UnarySchema 4 := { code := closedₛ (
    .imp (.mem .newest (.bound 1))
      (.existsE (.conj (finite_m kpair_convention_l (.bound 3) .newest)
        (.forallE (.iff (.mem .newest (.bound 1))
          (.conj (.mem .newest (.bound 2))
            (.conj (rd_entry0_m .newest (.bound 2) (.bound 5))
              (.mem .newest (.bound 6))))))))) }
  have read δ : φ.denote ρ δ ↔ M.mem δ α →
      ∃ D, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D ∧
        ∀ i, M.mem i D ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i S := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, finite_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1, rd_entry0_sat_l Z.1] <;> rfl
  have step δ (ih : ∀ a, M.mem a δ → φ.denote ρ a) : φ.denote ρ δ := by
    apply (read δ).mpr
    intro hδ
    obtainₛ D, readD := ⟪i ∈ δ | Rd_entry_d(i, δ, T) ∧ i ∈ S⟫
    have fromPred (a : M.Domain) (aδ : M.mem a δ)
        (le : ∀ i, M.mem i D → Rd_entry_d i a T) : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D := by
      have aα := order.ordinal.transitive δ hδ a aδ
      obtain_dep ⟨A, finiteA, readA⟩ := (read a).mp (ih a aδ) aα
      obtainₛ H, readH := ⟪A ∪ {a}⟫
      have finiteH : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω H := ZF.finite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega finiteA readH
      apply ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z finiteH
      intro i hi
      have ia := le i hi
      rcases order.forward i a ia with eq | lt
      · exact (readH i).mpr (Or.inr eq)
      · exact (readH i).mpr (Or.inl ((readA i).mpr ⟨lt, ia, ((readD i).mp hi).2.2⟩))
    refine ⟨D, ?_, readD⟩
    rcases (order.ordinal.mem hδ).classify Z.1 with empty | ⟨b, _, succ⟩ | lim
    · exact ZF.finite_empty_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega (fun i hi => empty i ((readD i).mp hi).1)
    · obtain_dep ⟨a, pred⟩ := order.predecessor b δ hδ succ
      apply fromPred a pred.1
      intro i hi
      obtain_dep ⟨iδ, edge, _⟩ := (readD i).mp hi
      rcases (pred.2 i).mp edge with eq | ia
      · exact (KP.mem_irrefl_d K δ (eq ▸ iδ)).elim
      · exact ia
    · obtain_dep ⟨B, a, readB, ha, bounded⟩ :=
        witness.switches_bounded_l Z tree hδ lim literal switches
      obtain_dep ⟨aδ, edgeA⟩ := (readB a).mp ha
      apply fromPred a aδ
      intro i hi
      obtain_dep ⟨iδ, edgeI, iS⟩ := (readD i).mp hi
      rcases order.chain i a δ edgeI edgeA with ia | ai
      · exact ia
      rcases order.forward a i ai with eq | lt
      · rw [← eq]
        exact order.refl a (order.ordinal.transitive δ hδ a aδ)
      · exact ((bounded i ((readB i).mpr ⟨iδ, edgeI⟩) lt) iS).elim
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain_dep ⟨n, k, f, _, _, _, succ, _, edge, _⟩ := switches s hs
    exact ⟨(order.bound k s (tree.diagram.map_bound_l Z edge)).2, n, succ⟩
  · intro δ hδ _
    exact (read δ).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ step δ) hδ

end YesMetaZFC.SetTheory.LargeCardinal

