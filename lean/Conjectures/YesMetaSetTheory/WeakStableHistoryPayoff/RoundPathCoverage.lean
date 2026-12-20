import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.SuccessorPaths
import YesMetaZFC.SetTheory.Ord.Natural

/-! # 相邻稳定轮次的迭代图覆盖任意后继轮次 -/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem round_le_trans_l {ω i j k : M.Domain} (ord : M.IsOrdinal ω) (hk : M.mem k ω)
    (ij : i = j ∨ M.mem i j) (jk : j = k ∨ M.mem j k) : i = k ∨ M.mem i k := by
  rcases ij with rfl | ij
  · exact jk
  rcases jk with rfl | jk
  · exact Or.inr ij
  exact Or.inr ((ord.mem hk).transitive j jk i ij)

include Z in
private theorem round_path_forward_l {ω D A p E T : M.Domain} (ord : M.IsOrdinal ω)
    (inside : M.MemberSubset D ω) (index : Fn0_d A D p)
    (tagged : ∀ a b, Rd_entry_d a b E →
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ M.SuccessorOf j i)
    (paths : Di_step_closure_d A E T) {x y i j : M.Domain}
    (xi : Rd_entry_d x i p) (yj : Rd_entry_d y j p) (xy : Rd_entry_d x y T) :
    i = j ∨ M.mem i j := by
  obtainₛ U, read := ⟪a ∈ A | ∃ k ∈ D, Rd_entry_d(a, k, p) ∧ (i = k ∨ i ∈ k)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have fn := fn0_function_l (ZF.modelsKP Z) index
  have stable (a : M.Domain) (ha : M.mem a U) (b : M.Domain) (hb : M.mem b A)
      (ab : Rd_entry_d a b E) : M.mem b U := by
    obtain ⟨_, k, _, ak, ik⟩ := (read a).mp ha
    obtain ⟨k', l, ak', bl, step⟩ := tagged a b ab
    have same := fn.1.2 a k' k ak' ak
    subst k'
    have lD := (index.bound_l bl).2
    have il := round_le_trans_l ord (inside l lD) ik (Or.inr step.predecessor_mem)
    exact (read b).mpr ⟨hb, l, lD, bl, il⟩
  have xU := (read x).mpr ⟨(index.bound_l xi).1, i, (index.bound_l xi).2, xi, Or.inl rfl⟩
  have yU := paths.invariant x y U xy (fun a ha => ((read a).mp ha).1) stable xU
  obtain ⟨_, k, _, yk, ik⟩ := (read y).mp yU
  exact fn.1.2 y k j yk yj ▸ ik

include Z in
private theorem round_path_total_l {ω D A p E T n : M.Domain} (hω : M.IsOmega ω)
    (rounds : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (index : Fn0_d A D p) (paths : Di_step_closure_d A E T)
    (stepTotal : ∀ x i j, Rd_entry_d x i p → M.mem j D → M.SuccessorOf j i →
      ∃ y, Rd_entry_d y j p ∧ Rd_entry_d x y E) {x i j : M.Domain}
    (xi : Rd_entry_d x i p) (jD : M.mem j D) (ij : i = j ∨ M.mem i j) :
    ∃ y, Rd_entry_d y j p ∧ Rd_entry_d x y T := by
  apply Classical.byContradiction
  intro absent
  obtainₛ W, read := ⟪b ∈ D | (i = b ∨ i ∈ b) ∧
    ¬ ∃ v ∈ A, Rd_entry_d(v, b, p) ∧ Rd_entry_d(x, v, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have jW := (read j).mpr ⟨jD, ij, fun ⟨v, _, vj, xv⟩ => absent ⟨v, vj, xv⟩⟩
  obtain ⟨b, bW, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j, jW⟩
  obtain ⟨bD, ib, noPath⟩ := (read b).mp bW
  have xA := (index.bound_l xi).1
  rcases ib with same | ib
  · exact noPath ⟨x, xA, same ▸ xi, paths.identity x xA⟩
  obtain ⟨a, aω, step⟩ := hω.exists_predecessor_of_mem_of_nonempty Z ((rounds b).mp bD).1 ⟨i, ib⟩
  have ia : i = a ∨ M.mem i a := by
    rcases (step i).mp ib with lt | same
    · exact Or.inr lt
    · exact Or.inl (Z.1.eq_of_same_members i a same)
  have ni := ((rounds i).mp (index.bound_l xi).2).2
  have aD := (rounds a).mpr ⟨aω, round_le_trans_l (hω.isOrdinal (ZF.modelsKP Z)) aω ni ia⟩
  have earlier : ∃ v, M.mem v A ∧ Rd_entry_d v a p ∧ Rd_entry_d x v T := by
    apply Classical.byContradiction
    intro missing
    exact first a ((read a).mpr ⟨aD, ia, missing⟩) step.predecessor_mem
  obtain ⟨v, vA, va, xv⟩ := earlier
  obtain ⟨w, wb, vw⟩ := stepTotal v a b va bD step
  have wA := (index.bound_l wb).1
  exact noPath ⟨w, wA, wb, paths.comp x v w xv (paths.step v w vA wA vw)⟩

include Z in
/-- 从相邻轮次的实际一步图构造路径图。某个轮次可到达当且仅当它不早于起点。 -/
theorem di_round_paths_l {ω D A p E n : M.Domain} (hω : M.IsOmega ω)
    (rounds : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (index : Fn0_d A D p)
    (tagged : ∀ a b, Rd_entry_d a b E →
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ M.SuccessorOf j i)
    (stepTotal : ∀ x i j, Rd_entry_d x i p → M.mem j D → M.SuccessorOf j i →
      ∃ y, Rd_entry_d y j p ∧ Rd_entry_d x y E) :
    ∃ T, Di_step_closure_d A E T ∧
      (∀ x y i j, Rd_entry_d x i p → Rd_entry_d y j p → Rd_entry_d x y T → i = j ∨ M.mem i j) ∧
      ∀ x i j, Rd_entry_d x i p → M.mem j D →
        ((∃ y, Rd_entry_d y j p ∧ Rd_entry_d x y T) ↔ i = j ∨ M.mem i j) := by
  obtain ⟨T, paths⟩ := di_step_closure_l Z A E
  have forward (x y i j : M.Domain) (xi : Rd_entry_d x i p) (yj : Rd_entry_d y j p)
      (xy : Rd_entry_d x y T) : i = j ∨ M.mem i j :=
    round_path_forward_l Z (hω.isOrdinal (ZF.modelsKP Z)) (fun k hk => ((rounds k).mp hk).1) index tagged paths xi yj xy
  refine ⟨T, paths, forward, fun x i j xi jD => ⟨fun ⟨y, yj, xy⟩ => forward x y i j xi yj xy, ?_⟩⟩
  exact round_path_total_l Z hω rounds index paths stepTotal xi jD

end YesMetaZFC.SetTheory.Internal
