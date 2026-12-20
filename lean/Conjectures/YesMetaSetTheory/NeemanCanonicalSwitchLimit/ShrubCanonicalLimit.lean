import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubSwitchSet
import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubWitnessLimit

/-! # 从见证构造换源集合及其上方的直极限

用定义 4.2.6 条件 7 的等价关系确定整个换源集合。
然后在给定极限原枝的共尾无换源尾段上构造实际末端锥和直极限。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 换源集合、有限换源点和末端腿均从原树及同一个见证取得。 -/
theoremₛ It_drop_witness_d.canonical_switch_limit_l {ω c₀ α T Q G E Θ β}
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (hβ : M.mem β α) (lim : M.IsLimitOrdinal β) :
    ∃ S D C L d N W P A p H R q,
      (∀ s, M.mem s S ↔ It_witness_switch_d T G Θ s) ∧
      (∀ s n k f θₖ θₛ y, M.SuccessorOf s n → It_pred_d T k s → It_map_d G k s f →
        Rd_entry_d k θₖ Θ → Rd_entry_d s θₛ Θ → Rd_entry_d θₖ y f →
        (M.mem s S ↔ M.mem θₛ y) ∧ (¬ M.mem s S ↔ θₛ = y)) ∧
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω D ∧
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
  obtain_dep ⟨S, readS, cases⟩ := witness.switch_set_l Z tree.diagram
  obtain_dep ⟨D, C, L, d, N, W, P, A, p, H, R, q, tail⟩ :=
    witness.limit_above_switches_l Z tree literal (fun s hs => (readS s).mp hs) hβ lim
  exact ⟨S, D, C, L, d, N, W, P, A, p, H, R, q, readS, cases, tail⟩

end YesMetaZFC.SetTheory.LargeCardinal
