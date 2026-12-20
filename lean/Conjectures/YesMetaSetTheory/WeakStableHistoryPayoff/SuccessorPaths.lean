import YesMetaZFC.Model.SetTheory.DirectedSystem.Basic

/-! # 对象模型内的后继迭代路径

给定一步图，从包含起点的所有不变子集读出整个路径关系。
证明路径可接合，且正长度的路径可读出最后一条一步边。
-/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Di_step_closed_d / di_step_closed_m (A E U) in M :=
  ⟪U ⊆ A ∧ ∀ a ∈ U, ∀ b ∈ A, Rd_entry_d(a, b, E) → b ∈ U⟫

private set_predicate Di_step_path_d / di_step_path_m (A E x y) in M :=
  ⟪∀ U, Di_step_closed_d(A, E, U) → x ∈ U → y ∈ U⟫

structure Di_step_closure_d (A E T : M.Domain) : Prop where
  bound : ∀ x y, Rd_entry_d x y T → M.mem x A ∧ M.mem y A
  identity : ∀ x, M.mem x A → Rd_entry_d x x T
  comp : ∀ x y z, Rd_entry_d x y T → Rd_entry_d y z T → Rd_entry_d x z T
  step : ∀ x y, M.mem x A → M.mem y A → Rd_entry_d x y E → Rd_entry_d x y T
  last : ∀ x y, Rd_entry_d x y T → x = y ∨ ∃ z, Rd_entry_d x z T ∧ Rd_entry_d z y E
  invariant : ∀ x y U, Rd_entry_d x y T → M.MemberSubset U A →
    (∀ a, M.mem a U → ∀ b, M.mem b A → Rd_entry_d a b E → M.mem b U) →
    M.mem x U → M.mem y U

/-- 一步图的反身传递闭包是对象模型内的实际集合，带最后一步的分解。 -/
theorem di_step_closure_l (Z : M.Models ZF) (A E : M.Domain) :
    ∃ T, Di_step_closure_d A E T := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ T, _graph, read := ⟪x, y ∈ A | Di_step_path_d(A, E, x, y)⟫ using I
  have initial (x : M.Domain) : Di_step_path_d A E x x := fun _ _ hx => hx
  have append {x y z : M.Domain} (path : Di_step_path_d A E x y) (hz : M.mem z A)
      (edge : Rd_entry_d y z E) : Di_step_path_d A E x z :=
    fun U closed hx => closed.2 y (path U closed hx) z hz edge
  refine ⟨T, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y xy
    obtain ⟨hx, hy, _⟩ := (read x y).mp xy
    exact ⟨hx, hy⟩
  · intro x hx
    exact (read x x).mpr ⟨hx, hx, initial x⟩
  · intro x y z xy yz
    obtain ⟨hx, _, px⟩ := (read x y).mp xy
    obtain ⟨_, hz, py⟩ := (read y z).mp yz
    exact (read x z).mpr ⟨hx, hz, fun U closed start => py U closed (px U closed start)⟩
  · intro x y hx hy edge
    exact (read x y).mpr ⟨hx, hy, append (initial x) hy edge⟩
  · intro x y xy
    obtain ⟨hx, _, path⟩ := (read x y).mp xy
    obtainₛ U, members := ⟪v ∈ A | v = x ∨ ∃ z ∈ A, Di_step_path_d(A, E, x, z) ∧ Rd_entry_d(z, v, E)⟫ using I
    have contained (v : M.Domain) (hv : M.mem v U) : Di_step_path_d A E x v := by
      obtain ⟨vA, eq | ⟨z, _, pz, zv⟩⟩ := (members v).mp hv
      · exact eq.symm ▸ initial x
      · exact append pz vA zv
    have closed : Di_step_closed_d A E U := by
      refine ⟨fun v hv => ((members v).mp hv).1, ?_⟩
      intro a ha b hb ab
      exact (members b).mpr ⟨hb, Or.inr ⟨a, ((members a).mp ha).1, contained a ha, ab⟩⟩
    have yU := path U closed ((members x).mpr ⟨hx, Or.inl rfl⟩)
    rcases ((members y).mp yU).2 with eq | ⟨z, hz, xz, zy⟩
    · exact Or.inl eq.symm
    · exact Or.inr ⟨z, (read x z).mpr ⟨hx, hz, xz⟩, zy⟩
  · intro x y U xy sub stable hx
    exact ((read x y).mp xy).2.2 U ⟨sub, stable⟩ hx

end YesMetaZFC.SetTheory.Internal
