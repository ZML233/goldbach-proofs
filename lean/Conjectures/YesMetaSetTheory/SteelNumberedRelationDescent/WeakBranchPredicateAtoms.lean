import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 从带对角标记的过渡图读回两个原子 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (k : M.Models KP)


/-- 带谓词代码的过渡如果逐边保持原图并且为单射，就保持隶属及谓词。
    两个图像相等当且仅当原像相等，故可逐边剔除对角标记。 -/
theorem it_predicate_graph_atoms_l {c d X Y A B R S f : M.Domain}
    (source : Spred_d (kp_pair_l k) c X A R) (target : Spred_d (kp_pair_l k) d Y B S)
    (injection : M.IsSetInjectionFromTo (kp_pair_l k) f X Y)
    (rel : ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (Rd_entry_d x y R ↔ Rd_entry_d u v S)) :
    (∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (M.mem x y ↔ M.mem u v)) ∧
    (∀ x u, Rd_entry_d x u f → (M.mem x A ↔ M.mem u B)) := by
  constructor
  · intro x y u v xu yv
    have hx := injection.1.input_mem_of_pairMember xu
    have hy := injection.1.input_mem_of_pairMember yv
    have hu := injection.1.output_mem_of_pairMember xu
    have hv := injection.1.output_mem_of_pairMember yv
    have reflectsEq : x = y ↔ u = v :=
      ⟨fun eq => injection.1.1.2 y u v (eq ▸ xu) yv,
        fun eq => injection.2 x y v (eq ▸ xu) yv⟩
    have sourceRel := ((spred_read_l (kp_pair_l k) k source x y).2).trans
      ((and_iff_right hx).trans (and_iff_right hy))
    have targetRel := ((spred_read_l (kp_pair_l k) k target u v).2).trans
      ((and_iff_right hu).trans (and_iff_right hv))
    exact sourceRel.symm.trans ((and_congr (rel x y u v xu yv) (not_congr reflectsEq)).trans targetRel)
  · intro x u xu
    exact ((spred_read_l (kp_pair_l k) k source x x).1).symm.trans
      ((rel x x u u xu xu).trans (spred_read_l (kp_pair_l k) k target u u).1)

end YesMetaZFC.SetTheory.LargeCardinal
