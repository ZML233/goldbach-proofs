import Mathlib

theorem Conjectures.Goldbach.Hpz57sLargest : (by
  classical
  exact
    ∀ (X : Finset ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) (w : ℕ → ℕ → ℚ),
      let ok := fun S : Finset ℕ => S ⊆ X ∧ ∀ i ∈ S, ∀ j ∈ X, R i j → j ∈ S
      let evalAt := fun (t : ℕ) (S : Finset ℕ) => ∑ i ∈ S, w t i
      (∀ s t : ℕ, s ≤ t → t < n → ∀ i ∈ X, w t i ≤ w s i) →
      ∃ p : ℕ → ℕ, (∀ i ∈ X, p i ≤ n) ∧ ∀ t < n,
        let U := X.filter (fun i => t < p i)
        ok U ∧ ∀ S : Finset ℕ, ok S →
          evalAt t S ≤ evalAt t U ∧ (evalAt t S = evalAt t U → S ⊆ U)) := by
  classical
  intro X R n w ok evalAt hw
  let F := X.powerset.filter ok
  have mem (S : Finset ℕ) : S ∈ F ↔ ok S := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩⟩
  have ne : F.Nonempty := ⟨∅, (mem ∅).mpr (by simp [ok])⟩
  let best (t : ℕ) (A : Finset ℕ) := ok A ∧ ∀ S, ok S → evalAt t S ≤ evalAt t A
  -- Break ties by cardinality, then prove that the choice contains every maximizer.
  have pick (t : ℕ) : ∃ A, best t A ∧ ∀ S, best t S → S.card ≤ A.card := by
    obtain ⟨B, hb, hmax⟩ := Finset.exists_max_image F (evalAt t) ne
    have b : best t B := ⟨(mem B).mp hb, fun S h => hmax S ((mem S).mpr h)⟩
    obtain ⟨A, ha, hc⟩ := Finset.exists_max_image (F.filter (best t)) Finset.card
      ⟨B, Finset.mem_filter.mpr ⟨hb, b⟩⟩
    exact ⟨A, (Finset.mem_filter.mp ha).2,
      fun S h => hc S (Finset.mem_filter.mpr ⟨(mem S).mpr h.1, h⟩)⟩
  choose U hu hc using pick
  have nested (s t : ℕ) (hst : s ≤ t) (ht : t < n) (B : Finset ℕ)
      (hb : best t B) : B ⊆ U s := by
    let A := U s
    have ha : best s A := hu s
    have un : ok (A ∪ B) := by
      refine ⟨Finset.union_subset ha.1.1 hb.1.1, ?_⟩
      intro i hi j hj hij
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp
        (fun h => ha.1.2 i h j hj hij) (fun h => hb.1.2 i h j hj hij))
    have inter : ok (A ∩ B) := by
      refine ⟨(Finset.inter_subset_left).trans ha.1.1, ?_⟩
      intro i hi j hj hij
      obtain ⟨hia, hib⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨ha.1.2 i hia j hj hij, hb.1.2 i hib j hj hij⟩
    have gain : 0 ≤ ∑ i ∈ B \ A, w t i := by
      have e := Finset.sum_sdiff (f := w t) (show A ∩ B ⊆ B from Finset.inter_subset_right)
      rw [Finset.sdiff_inter_self_right] at e
      have h := hb.2 _ inter
      unfold evalAt at h
      linarith
    have gain' : 0 ≤ ∑ i ∈ B \ A, w s i :=
      gain.trans (Finset.sum_le_sum fun i hi =>
        hw s t hst ht i (hb.1.1 (Finset.mem_sdiff.mp hi).1))
    have he : evalAt s A ≤ evalAt s (A ∪ B) := by
      unfold evalAt
      have e := Finset.sum_sdiff (f := w s) (show A ⊆ A ∪ B from Finset.subset_union_left)
      rw [Finset.union_sdiff_left] at e
      rw [← e]
      exact le_add_of_nonneg_left gain'
    have hbest : best s (A ∪ B) := ⟨un, fun S h => (ha.2 S h).trans he⟩
    have heq : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hc s _ hbest)
    exact (show B ⊆ A ∪ B from Finset.subset_union_right).trans heq.ge
  let p (i : ℕ) := ((Finset.range n).filter (fun t => i ∈ U t)).sup (fun t => t+1)
  refine ⟨p, fun i _ => Finset.sup_le fun t ht =>
    Finset.mem_range.mp (Finset.mem_filter.mp ht).1, ?_⟩
  intro t ht V
  have hv : V = U t := by
    ext i
    simp only [V, Finset.mem_filter, p, Finset.lt_sup_iff, Finset.mem_range]
    constructor
    · rintro ⟨_, u, ⟨hu', hi⟩, htu⟩
      exact nested t u (by omega) hu' _ (hu u) hi
    · intro hi
      exact ⟨(hu t).1.1 hi, t, ⟨ht, hi⟩, Nat.lt_succ_self _⟩
  rw [hv]
  refine ⟨(hu t).1, fun S hs => ⟨(hu t).2 S hs, fun h => ?_⟩⟩
  exact nested t t le_rfl ht S ⟨hs, fun T hT => ((hu t).2 T hT).trans h.ge⟩
