import Conjectures.BookProblems.BookProblem428.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
private theorem countable_boxes {s : O → Step X} (h : FiberSequence s) (b : O) :
    (Boxes s b).Countable := by
  have hp : (Prev s b).Countable :=
    (O.countable_Iio b).biUnion fun i _ => h.co i
  refine ((countable_ofPred_finite_subset hp).image
    (fun t : Set (Set X) => ⋂ V ∈ t, V)).mono ?_
  rintro G ⟨F, hF, rfl⟩
  exact ⟨↑F, ⟨F.finite_toSet, hF⟩, rfl⟩

omit [T2Space X] [CompactSpace X] in
private theorem exists_box_limit {s : O → Step X} (h : FiberSequence s) (r : Set X → O) :
    ∃ a : O, Limit a ∧ ∀ b < a, ∀ G ∈ Boxes s b, r G < a := by
  have step : ∀ t : O, ∃ u : O, t < u ∧ ∀ b ≤ t, ∀ G ∈ Boxes s b, r G < u := by
    intro t
    have hc : (⋃ b ≤ t, Boxes s b).Countable :=
      (O.countable_Iic t).biUnion fun b _ => countable_boxes h b
    obtain ⟨v, hv⟩ := O.bddAbove_of_countable ((hc.image r).insert t)
    obtain ⟨u, hu⟩ := exists_gt v
    refine ⟨u, lt_of_le_of_lt (hv (mem_insert t _)) hu, ?_⟩
    intro b hb G hG
    exact lt_of_le_of_lt (hv (mem_insert_of_mem _ (mem_image_of_mem r
      (mem_iUnion₂.mpr ⟨b, hb, hG⟩)))) hu
  choose next hnext using step
  let f : ℕ → O := Nat.rec ⊥ (fun _ t => next t)
  let a := sSup (range f)
  have hbdd := O.bddAbove_of_countable (countable_range f)
  have hlt (n : ℕ) : f n < a :=
    lt_of_lt_of_le (hnext (f n)).1 (le_csSup hbdd (mem_range_self (n + 1)))
  have hcof (b : O) (hb : b < a) : ∃ n, b < f n := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty f) hb
    exact ⟨n, hn⟩
  refine ⟨a, ⟨hlt 0, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨n, hn⟩ := hcof b hb
    exact ⟨f n, hlt n, hn⟩
  · intro b hb G hG
    obtain ⟨n, hn⟩ := hcof b hb
    exact lt_trans ((hnext (f n)).2 b hn.le G hG) (hlt (n + 1))

theorem impossible (hh : HL X) (s : O → Step X) (h : FiberSequence s)
    (hne : ∀ a, (s a).K.Nonempty) (U V W : O → Set X) (q : Rects s U V W) : False := by
  let cover (G : Set X) (i : O) := ⋃ _ : (s i).x ∈ G, W i
  have hopen (G : Set X) (i : O) : IsOpen (cover G i) :=
    isOpen_iUnion fun _ => q.op i
  choose r hr using fun G => hh (cover G) (hopen G)
  obtain ⟨a, ha, hbound⟩ := exists_box_limit h r
  obtain ⟨b, hb, G, hG, hxa, hsub⟩ := q.neigh a ha
  obtain ⟨y, hy⟩ := hne a
  have hyG : y ∈ cover G a := mem_iUnion.mpr ⟨hxa, q.kmem a hy⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hr G a hyG)
  obtain ⟨hxi, hyW⟩ := mem_iUnion.mp hyi
  have hia := lt_of_le_of_lt hi (hbound b hb G hG)
  exact q.dis a i (hsub ⟨hxi, (h.earlier i a hia).1⟩) (q.transfer a i hia y hy hyW)

end Squares428
