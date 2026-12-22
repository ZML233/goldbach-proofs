import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
theorem Conjectures.Bsd.ClosureRixPi : (by classical exact ∀ {R : Type} [CommRing R] {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (X Y : ∀ i, Submodule R (V i)), (Submodule.pi Set.univ X).toAddSubgroup.relIndex (Submodule.pi Set.univ Y).toAddSubgroup = ∏ i, (X i).toAddSubgroup.relIndex (Y i).toAddSubgroup) := by
  classical
  intro R _ ι _ V _ _ X Y
  let f : (∀ i, (Y i).toAddSubgroup) →+ (Submodule.pi Set.univ Y).toAddSubgroup :=
    { toFun := fun x => ⟨fun i => (x i : V i),fun i _ => (x i).property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    exact ⟨fun i => ⟨y.val i, y.property i (Set.mem_univ i)⟩,rfl⟩
  simp only [AddSubgroup.relIndex]
  rw [← AddSubgroup.index_comap_of_surjective _ hf]
  change (AddSubgroup.pi Set.univ (fun i => (X i).toAddSubgroup.addSubgroupOf
    (Y i).toAddSubgroup)).index = _
  simp_rw [AddSubgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientAddGroup.leftRel_pi]
