import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveTables

/-! # 拟树树长的原数字顺序

根实码的坍塌载体可以含树长以外的节点。树长关系只取坍塌到树长成员
的编号，并在这些编号上读严格序。 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 实际枚举的坐标恰为树长根实码的原坐标。两张数字关系分别读取
    序数上的严格顺序和拟树的树边。 -/
theorem it_weak_raw_length_numbering_l {ω l α t J q g T Q G : M.Domain}
    (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α)
    (tables : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G) :
    ∃ D L e, M.MemberSubset D ω ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) L D ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α ∧
      (∀ a i, Rd_entry_d a i e ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a i) ∧
      ∀ a b i j, Rd_entry_d a i e → Rd_entry_d b j e →
        (Rd_entry_d a b L ↔ M.mem i j) ∧
        (Rd_entry_d i j T ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b) := by
  obtainₛ D, domain := ⟪a ∈ ω | ∃ i, Rc_numbered_member_d(ω,l,α,a,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ e, fn, coordinates := ⟪a ∈ D ↦ i ∈ α | Rc_numbered_member_d(ω,l,α,a,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro a _ i j ai aj
    exact (ai.coordinate_eq_l Z aj).mp rfl
  case bound =>
    intro a i _ ai
    exact ai.2.1
  have read a i : Rd_entry_d a i e ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a i :=
    (coordinates a i).trans ⟨And.right, fun ai => ⟨(domain a).mpr ⟨ai.1, i, ai⟩, ai⟩⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α := by
    refine ⟨⟨fn, ?_⟩, ?_⟩
    · intro a b i ai bi
      exact (((read a i).mp ai).coordinate_eq_l Z ((read b i).mp bi)).mpr rfl
    · intro i hi
      obtain ⟨a, ai⟩ := length.numbered_member_l Z hi
      exact ⟨a, (domain a).mpr ⟨ai.1, i, ai⟩, (read a i).mpr ai⟩
  obtainₛ L, rel, edge := ⟪a, b ∈ D | ∃ i j, rd_entry0_sat_l(a,i,e) ∧
    rd_entry0_sat_l(b,j,e) ∧ i ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨D, L, e, fun a ha => ((domain a).mp ha).1, rel, bij, read, ?_⟩
  intro a b i j ai bj
  refine ⟨⟨?_, ?_⟩, (tables.2.1 i j).trans
    (it_weak_raw_tree_edge_iff_l Z ((read a i).mp ai) ((read b j).mp bj))⟩
  · intro ab
    obtain ⟨_, _, u, v, au, bv, uv⟩ := (edge a b).mp ab
    have eu := fn.1.2 a u i au ai
    have ev := fn.1.2 b v j bv bj
    exact eu ▸ ev ▸ uv
  · intro ij
    exact (edge a b).mpr ⟨fn.input_mem_of_pairMember ai, fn.input_mem_of_pairMember bj, i, j, ai, bj, ij⟩

end YesMetaZFC.SetTheory.LargeCardinal
