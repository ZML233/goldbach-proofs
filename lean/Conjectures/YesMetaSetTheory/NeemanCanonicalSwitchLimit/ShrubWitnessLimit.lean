import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubSwitchFiniteness
import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.BranchConeLimit
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead

/-! # Neeman §4.2 的无换源尾段直极限

严格见证下降给出内部有限的换源集。沿原树截取共尾尾段后，
原有末端腿在实际的带标号阶段系统上仍实现同一个直极限。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际树和见证构造无换源尾段、各阶段的末端腿和极限投影。 -/
theoremₛ It_drop_witness_d.limit_above_switches_l {ω c₀ α T Q G E Θ S β}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (switches : ∀ s, M.mem s S →
      ∃ n k f θₖ θₛ y, M.SuccessorOf s n ∧ It_pred_d T k s ∧ It_map_d G k s f ∧
        Rd_entry_d k θₖ Θ ∧ Rd_entry_d s θₛ Θ ∧ Rd_entry_d θₖ y f ∧ M.mem θₛ y)
    (hβ : M.mem β α) (lim : M.IsLimitOrdinal β) :
    ∃ D C L d N W P A p H R q, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D ∧
      (∀ i, M.mem i D ↔ M.mem i β ∧ Rd_entry_d i β T ∧ M.mem i S) ∧
      (∀ i, M.mem i C ↔ M.mem i β ∧ Rd_entry_d i β T ∧ ∀ s, M.mem s D → M.mem s i) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i C ∧ M.mem j C ∧ Rd_entry_d i j T) ∧
      (∀ i, M.mem i β → ∃ j, M.mem j C ∧ M.mem i j) ∧
      (∀ i s, M.mem i C → Rd_entry_d i s T → M.mem s β → Rd_entry_d s β T → ¬ M.mem s S) ∧
      Rd_entry_d β d Q ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d N W P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i C ∧ It_map_d G i β f) ∧
      It_system_d C L Q G A p H R ∧ Di_limit_d A p H R q N W ∧
      ∀ a i x y, KPair_d M a i x →
        (Rd_entry_d a y q ↔ M.mem a A ∧ ∃ f, Rd_entry_d i f P ∧ Rd_entry_d x y f) := by
  let order := tree.diagram.order
  have shrub := witness.finite_switches_l Z tree literal switches
  obtain_dep ⟨D, C, L, finite, readD, readC, directed, orderRead, cofinal, _, noSwitch⟩ :=
    shrub.limit_tail_l Z order tree.omega hβ lim
  obtain_dep ⟨_, Q', G', _, B, d, N, W, P₀, _, row, _, readB, cone, readP₀, _, _, readQ, readG, _⟩ :=
    tree.limit_prefix_read_l Z hβ lim
  have inβ {i} (hi : M.mem i C) : M.mem i β := ((readC i).mp hi).1
  have edgeβ {i} (hi : M.mem i C) : Rd_entry_d i β T := ((readC i).mp hi).2.1
  have inα : M.MemberSubset C α := fun i hi => order.ordinal.transitive β hβ i (inβ hi)
  obtainₛ P, restriction := ⟪P₀ ↾ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readP i f : Rd_entry_d i f P ↔ M.mem i C ∧ It_map_d G i β f := by
    refine (restriction.2 i f).trans ⟨fun ⟨hi, hf⟩ => ⟨hi, ((readP₀ i f).mp hf).2⟩, ?_⟩
    rintro ⟨hi, hf⟩
    exact ⟨hi, (readP₀ i f).mpr ⟨(readB i).mpr ⟨inβ hi, edgeβ hi⟩, hf⟩⟩
  have above {i j} (hi : M.mem i B) (hj : M.mem j C) (ij : M.mem i j) : Rd_entry_d i j T := by
    rcases order.chain i j β ((readB i).mp hi).2 (edgeβ hj) with edge | back
    · exact edge
    rcases order.forward j i back with eq | lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((lim.1.mem (inβ hj)).transitive i ij j lt)).elim
  have tail : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G d N W P := by
    refine ⟨⟨cone.model, restriction.isSetFunction cone.function, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      refine ⟨?_, fun ⟨f, hf⟩ => ((readP i f).mp hf).1⟩
      intro hi
      obtain_dep ⟨f, hf⟩ := tree.diagram.map_l Z (edgeβ hi)
      exact ⟨f, (readP i f).mpr ⟨hi, hf⟩⟩
    · intro i f a X V hf ha model
      obtain_dep ⟨hi, hf₀⟩ := (restriction.2 i f).mp hf
      exact cone.elementary i f a X V hf₀ ((readQ i a).mpr ⟨inβ hi, ha⟩) model
    · intro i j f g k hf hg hk x y z xy yz
      obtain_dep ⟨_, hg₀⟩ := (restriction.2 i g).mp hg
      obtain_dep ⟨hj, hk₀⟩ := (restriction.2 j k).mp hk
      exact cone.commute i j f g k ((readG i j f).mpr ⟨inβ hj, hf⟩) hg₀ hk₀ x y z xy yz
    · intro y hy
      obtain_dep ⟨i, f, x, hf, xy⟩ := cone.cover y hy
      obtain_dep ⟨hi, orig⟩ := (readP₀ i f).mp hf
      obtain_dep ⟨j, hj, ij⟩ := cofinal i ((readB i).mp hi).1
      obtain_dep ⟨g, hg⟩ := tree.diagram.map_l Z (above hi hj ij)
      obtain_dep ⟨k, hk⟩ := tree.diagram.map_l Z (edgeβ hj)
      obtain_dep ⟨a, X, V, ha, mx⟩ := tree.diagram.model_l Z
        (order.ordinal.transitive β hβ i ((readB i).mp hi).1)
      obtain_dep ⟨b, Y, U, hb, my⟩ := tree.diagram.model_l Z (inα j hj)
      have incoming := tree.diagram.elementary i β f a X V d N W orig ha row mx cone.model
      have step := tree.diagram.elementary i j g a X V b Y U hg ha hb mx my
      have final := tree.diagram.elementary j β k b Y U d N W hk hb row my cone.model
      obtain_dep ⟨z, hz, xz⟩ := step.1.1.2.2 x (incoming.1.1.input_mem_of_pairMember xy)
      obtain_dep ⟨y', _, zy⟩ := final.1.1.2.2 z hz
      have same := incoming.1.1.1.2 x y' y
        (tree.diagram.comp i j β g k f hg hk orig x z y' xz zy) xy
      exact ⟨j, k, z, (readP j k).mpr ⟨hj, hk⟩, same ▸ zy⟩
  obtain_dep ⟨A, p, H, R, q, system, limit, readProjection⟩ :=
    tail.direct_limit_l Z tree.omega tree.diagram inα directed orderRead
  exact ⟨D, C, L, d, N, W, P, A, p, H, R, q, finite, readD, readC, orderRead, cofinal, noSwitch,
    row, tail, readP, system, limit, readProjection⟩

end YesMetaZFC.SetTheory.LargeCardinal

