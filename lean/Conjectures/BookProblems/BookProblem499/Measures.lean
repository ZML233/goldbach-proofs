import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Local499

theorem makeShrink : ShrinkGoal := by
  intro g r x h y hy J ε hε
  have base := (h y hy).base
  have exclude (z : O) : ∀ᶠ k : ℕ in atTop, z ∉ (r y).U k \ {y} := by
    by_cases hz : z < y
    · obtain ⟨j, hj⟩ := base.avoidU z hz
      filter_upwards [eventually_ge_atTop j] with k hk
      intro hmem
      exact Set.disjoint_left.mp hj (base.anti hk hmem.1)
        ((h z (hz.trans hy)).base.self 0)
    · exact Eventually.of_forall fun k hmem => hz (base.lower k z hmem.1 hmem.2).1
  suffices ∀ᶠ k : ℕ in atTop, ∀ i ∈ J, ∀ m : ℕ,
      mass (g.p i) m ((r y).U k \ {y}) ≤ ε from this.exists
  apply J.eventually_all.mpr
  intro i _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (null_tag (g.p i) (base.thin 0) ε hε)
  have early : ∀ᶠ k : ℕ in atTop, ∀ m ∈ Finset.range M, ∀ z ∈ (g.p i).s m,
      z ∉ (r y).U k \ {y} := by
    apply (Finset.range M).eventually_all.mpr
    intro m _
    exact ((g.p i).s m).eventually_all.mpr fun z _ => exclude z
  filter_upwards [early] with k hk
  intro m
  rcases lt_or_ge m M with hm | hm
  · have empty : region (g.p i) m ((r y).U k \ {y}) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro t ⟨_, z, hz, hs, _⟩
      exact hk m (Finset.mem_range.mpr hm) z hs hz
    simpa [mass, empty] using hε.le
  · have sub : (r y).U k \ {y} ⊆ (r y).U 0 :=
      Set.sdiff_subset.trans (base.anti (Nat.zero_le k))
    exact (mass_mono (g.p i) m sub).trans (hM m hm).le

end Local499
