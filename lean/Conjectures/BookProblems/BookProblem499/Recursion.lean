import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Local499

private theorem relClosed_of_agree {r s : Rows} {x : O} {A : Set O}
    (he : ∀ y < x, r y = s y) (ha : RelClosed r x A) : RelClosed s x A := by
  intro y hy hya
  obtain ⟨k, hk⟩ := ha y hy hya
  refine ⟨k, ?_⟩
  rw [← he y hy]
  exact hk

private theorem basic_of_agree {g : Plan} {r s : Rows} {x : O} {U : ℕ → Set O}
    (he : ∀ y < x, r y = s y) (h : Basic g r x U) : Basic g s x U := by
  refine ⟨h.self, h.anti, h.lower, ?_, ?_, ?_, ?_, h.control, h.thin, h.hit⟩
  · intro k y hy hne
    rw [← he y (h.lower k y hy hne).1]
    exact h.refineU k y hy hne
  · intro k m
    obtain ⟨F, hF, hcov⟩ := h.finite k m
    refine ⟨F, ?_, ?_⟩
    · intro q hq
      rw [← he q.1 (hF q hq).1]
      exact hF q hq
    · intro y hy hym
      obtain ⟨q, hq, hmem⟩ := hcov y hy hym
      refine ⟨q, hq, ?_⟩
      rw [← he q.1 (hF q hq).1]
      exact hmem
  · intro y hy
    rw [← he y hy]
    exact h.avoidU y hy
  · intro y hy
    rw [← he y hy]
    exact h.avoidC y hy

private theorem good_of_agree {g : Plan} {r s : Rows} {x : O} {v : Row}
    (he : ∀ y < x, r y = s y) (h : Good g r x v) : Good g s x v := by
  refine ⟨basic_of_agree he h.base, ?_, h.small, h.avoid, ?_⟩
  · obtain ⟨hsub, hclosed, hopen⟩ := h.guard
    refine ⟨hsub, relClosed_of_agree he hclosed, ?_⟩
    intro y hy
    rw [← he y (hsub hy)]
    exact hopen y hy
  · rintro ⟨hsub, hthin, hclosed⟩
    exact h.cover ⟨hsub, hthin, relClosed_of_agree (fun y hy => (he y hy).symm) hclosed⟩

private theorem exists_good_row (hc : CutGoal) (hb : BaseGoal) (g : Plan)
    (r : Rows) (x : O) (hp : Past g r x) : ∃ v, Good g r x v := by
  have cut : ∃ C, Guard r x C ∧ Thin g C ∧ (Target g r x (g.cover x) → g.cover x ⊆ C) := by
    by_cases ht : Target g r x (g.cover x)
    · obtain ⟨C, hg, hs, hsub⟩ := hc g r x hp (g.cover x) ht
      exact ⟨C, hg, hs, fun _ => hsub⟩
    · refine ⟨∅, ?_, ?_, fun h => (ht h).elim⟩
      · simp [Guard, RelClosed, Avoid]
      · intro n δ hδ
        refine ⟨⊥, hδ, fun i _ => null_tag (g.p i) ?_⟩
        simp
  obtain ⟨C, hg, hs, hcov⟩ := cut
  obtain ⟨U, hu, hsep⟩ := hb g r x hp C hg hs
  exact ⟨{ U := U, C := C }, hu, hg, hs, hsep, hcov⟩

theorem makeRows (hc : CutGoal) (hb : BaseGoal) : ExistsRows := by
  classical
  intro g
  let emptyRow : Row := { U := fun _ => ∅, C := ∅ }
  have build (x : O) (f : ∀ y : O, y < x → Row) :
      ∃ v, ∀ r : Rows, (∀ y (hy : y < x), r y = f y hy) → Past g r x → Good g r x v := by
    let s : Rows := fun y => if hy : y < x then f y hy else emptyRow
    by_cases hp : Past g s x
    · obtain ⟨v, hv⟩ := exists_good_row hc hb g s x hp
      refine ⟨v, fun r hr _ => good_of_agree ?_ hv⟩
      intro y hy
      exact (dite_eq_left hy).trans (hr y hy).symm
    · refine ⟨emptyRow, ?_⟩
      intro r hr hpr
      have he (y : O) (hy : y < x) : r y = s y := (hr y hy).trans (dite_eq_left hy).symm
      apply (hp ?_).elim
      intro y hy
      rw [← he y hy]
      exact good_of_agree (fun z hz => he z (hz.trans hy)) (hpr y hy)
  choose step hstep using build
  let wf : WellFounded ((· < ·) : O → O → Prop) := wellFounded_lt
  let r : Rows := wf.fix step
  refine ⟨r, ?_⟩
  intro x
  induction x using wf.induction with
  | h x ih =>
    have eq : r x = step x (fun y _ => r y) := wf.fix_eq step x
    rw [eq]
    exact hstep x _ r (fun _ _ => rfl) ih

end Local499
