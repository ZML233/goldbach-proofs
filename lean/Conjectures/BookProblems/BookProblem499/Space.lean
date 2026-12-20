import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Local499

private theorem compactU (t : TopologicalSpace O) (g : Plan) (r : Rows)
    (h : ∀ x, Good g r x (r x)) (hop : ∀ A, IsOpen A ↔ Op r A) (x : O) :
    ∀ k, IsCompact ((r x).U k) := by
  classical
  induction x using (wellFounded_lt (α := O)).induction with
  | h x ih =>
    intro k
    apply isCompact_iff_finite_subcover.mpr
    intro ι V hV hcov
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ((h x).base.self k))
    obtain ⟨m, hm⟩ := (hop _).mp (hV i) x hi
    obtain ⟨F, hF, hrest⟩ := (h x).base.finite k m
    let S := ⋃ q ∈ (F : Set (O × ℕ)), (r q.1).U q.2
    have hS : IsCompact S := F.finite_toSet.isCompact_biUnion
      (f := fun q => (r q.1).U q.2) fun q hq => ih q.1 (hF q hq).1 q.2
    have hsub : S ⊆ (r x).U k := by
      intro y hy
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
      exact (hF q hq).2 hyq
    obtain ⟨t, ht⟩ := hS.elim_finite_subcover V hV (hsub.trans hcov)
    refine ⟨insert i t, ?_⟩
    intro y hy
    by_cases hym : y ∈ (r x).U m
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hm hym⟩
    · obtain ⟨q, hq, hyq⟩ := hrest y hy hym
      have hyS : y ∈ S := mem_iUnion₂.mpr ⟨q, hq, hyq⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (ht hyS)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hyj⟩

theorem makeSpace (g : Plan) (r : Rows) (h : ∀ x, Good g r x (r x)) :
    ∃ t : TopologicalSpace O, (∀ A, @IsOpen O t A ↔ Op r A) ∧ @T2Space O t ∧
      @LocallyCompactSpace O t := by
  let t : TopologicalSpace O := {
    IsOpen := Op r
    isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
    isOpen_inter := by
      intro A B hA hB x hx
      obtain ⟨i, hi⟩ := hA x hx.1
      obtain ⟨j, hj⟩ := hB x hx.2
      have ha := (h x).base.anti
      exact ⟨max i j, subset_inter ((ha (le_max_left i j)).trans hi)
        ((ha (le_max_right i j)).trans hj)⟩
    isOpen_sUnion := by
      intro s hs x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨k, hk⟩ := hs A hA x hxA
      exact ⟨k, hk.trans (subset_sUnion_of_mem hA)⟩
  }
  have hop (A : Set O) : IsOpen A ↔ Op r A := Iff.rfl
  have openU (x : O) (k : ℕ) : IsOpen ((r x).U k) := by
    apply (hop _).mpr
    intro y hy
    by_cases he : y = x
    · subst y
      exact ⟨k, Subset.rfl⟩
    · exact (h x).base.refineU k y hy he
  refine ⟨t, hop, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨k, hk⟩ := (h y).base.avoidU x hlt
      exact ⟨_, _, openU x 0, openU y k, (h x).base.self 0, (h y).base.self k, hk.symm⟩
    · obtain ⟨k, hk⟩ := (h x).base.avoidU y hgt
      exact ⟨_, _, openU x k, openU y 0, (h x).base.self k, (h y).base.self 0, hk⟩
  · intro x n hn
    obtain ⟨A, hAn, hA, hx⟩ := mem_nhds_iff.mp hn
    obtain ⟨k, hk⟩ := (hop A).mp hA x hx
    exact ⟨_, (openU x k).mem_nhds ((h x).base.self k), hk.trans hAn,
      compactU t g r h hop x k⟩

end Local499
