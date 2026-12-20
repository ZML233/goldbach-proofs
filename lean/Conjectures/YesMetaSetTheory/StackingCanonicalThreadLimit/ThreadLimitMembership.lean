import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate

/-! # 分离谓词对角后的直极限

规范坍塌层把谓词记录在对角关系上。分离对角后，各过渡映射仍保持
严格隶属关系，并由同一规范商投影得到隶属关系的直极限。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}}

/-- 删除对角后保留同一系统、同一规范商及逐代表读取。 -/
theorem di_membership_direct_limit_l (K : M.Models KP) {J L A p T R q C S : M.Domain}
    (system : Di_system_d J L A p T R) (limit : Di_limit_d A p T R q C S) :
    ∃ U E, Di_mem_d A R U ∧ Di_mem_d C S E ∧
      Di_system_d J L A p T U ∧ Di_limit_d A p T U q C E := by
  obtain ⟨U, stageMembership⟩ := di_mem_exists_l K A R
  obtain ⟨E, limitMembership⟩ := di_mem_exists_l K C S
  have read {x y i : M.Domain} (xi : Rd_entry_d x i p) (yi : Rd_entry_d y i p) :
      Rd_entry_d x y U ↔ Rd_entry_d x y R ∧ x ≠ y :=
    (stageMembership.2 x y).trans ((and_iff_right (system.index.bound_l xi).1).trans
      (and_iff_right (system.index.bound_l yi).1))
  have strict : Di_system_d J L A p T U := { system with
    locality := fun x y xy => system.locality x y ((stageMembership.2 x y).mp xy).2.2.1
    relation := by
      intro x y i a b j xi yi aj bj xa yb
      have eq : x = y ↔ a = b :=
        ⟨fun same => system.unique x a b j aj bj xa (same.symm ▸ yb),
          fun same => system.injective x y a i xi yi xa (same.symm ▸ yb)⟩
      exact (read xi yi).trans
        ((and_congr (system.relation x y i a b j xi yi aj bj xa yb) (not_congr eq)).trans
          (read aj bj).symm) }
  refine ⟨U, E, stageMembership, limitMembership, strict, ⟨limit.projection, limit.range,
    limit.kernel, ?_, fun x y xy => ?_, limitMembership.1⟩⟩
  · intro x y a b xa yb
    obtain ⟨i, v, w, vi, wi, xv, yw⟩ := system.common_l
      (limit.projection.bound_l xa).1 (limit.projection.bound_l yb).1
    exact (di_mem_at_l system limit limitMembership xa yb vi wi xv yw).trans
      ((read vi wi).symm.trans (strict.rel_at_l vi wi xv yw).symm)
  · obtain ⟨hx, hy, _⟩ := (limitMembership.2 x y).mp xy
    exact ⟨hx, hy⟩

end YesMetaZFC.SetTheory.Internal
