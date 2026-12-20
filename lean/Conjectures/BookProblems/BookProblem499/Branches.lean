import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Local499

variable {p : O → Sample} {A B C : Set O} {g : Plan} {r : Rows} {x y z : O}

private lemma smallSubset (hb : Small p B) (h : A ⊆ B) : Small p A := by
  intro δ hd
  obtain ⟨b, hbδ, hn⟩ := hb δ hd
  refine ⟨b, hbδ, fun i hi => (hn i hi).mono ?_⟩
  exact fun _ ha => ⟨⟨h ha.1.1, ha.1.2⟩, ha.2⟩

private lemma smallUnion (ha : Small p A) (hb : Small p B) : Small p (A ∪ B) := by
  intro δ hd
  obtain ⟨a, haδ, na⟩ := ha δ hd
  obtain ⟨b, hbδ, nb⟩ := hb δ hd
  refine ⟨max a b, max_lt haδ hbδ, fun i hi => ((na i hi).union (nb i hi)).mono ?_⟩
  rintro t ⟨⟨ht | ht, hδ⟩, h⟩
  · exact Or.inl ⟨⟨ht, hδ⟩, fun hta => h (le_trans hta (le_max_left a b))⟩
  · exact Or.inr ⟨⟨ht, hδ⟩, fun htb => h (le_trans htb (le_max_right a b))⟩

private lemma smallOfTags (p : O → Sample) (h : (closure (tag '' A)).Countable) :
    Small p A := by
  intro δ hd
  exact ⟨⊥, hd, fun i _ => (null_tag (p i) h).mono fun _ ht => ht.1.1⟩

private lemma smallFiniteUnion {ι : Type} (s : Finset ι) (D : ι → Set O)
    (h : ∀ j, Small p (D j)) : Small p (⋃ j ∈ s, D j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    apply smallOfTags
    simp
  | @insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact smallUnion (h j) ih

private lemma eventuallyAvoid (hz : Good g r z (r z)) (h : Avoid r z A) :
    ∀ᶠ k in atTop, Disjoint ((r z).U k) A := by
  obtain ⟨m, hm⟩ := h
  exact eventually_atTop.mpr ⟨m, fun _ hk => hm.mono_left (hz.base.anti hk)⟩

private lemma avoidOldC (past : Past g r x) (hy : y < x) (hz : z < x)
    (h : z ∉ (r y).C) : ∀ᶠ k in atTop, Disjoint ((r z).U k) (r y).C := by
  apply eventuallyAvoid (past z hz)
  rcases lt_trichotomy z y with hzy | rfl | hyz
  · exact (past y hy).guard.2.1 z hzy h
  · exact (past z hz).avoid
  · exact (past z hz).base.avoidC y hyz

private lemma avoidOldU (past : Past g r x) (hz : z < x) (hy : y < x) (m : ℕ)
    (h : z ∉ (r y).U m) : ∀ᶠ k in atTop, Disjoint ((r z).U k) ((r y).U m) := by
  induction y using WellFoundedLT.induction generalizing m with
  | ind y ih =>
    have by' := (past y hy).base
    have bz := (past z hz).base
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · obtain ⟨n, hn⟩ := by'.avoidU z hzy
      obtain ⟨F, hF, cover⟩ := by'.finite m n
      have hf : ∀ᶠ k in atTop, ∀ q ∈ F, Disjoint ((r z).U k) ((r q.1).U q.2) := by
        apply (eventually_all_finset F).mpr
        intro q hq
        obtain ⟨hlt, hsub⟩ := hF q hq
        exact ih q.1 hlt (hlt.trans hy) q.2 (fun ht => h (hsub ht))
      filter_upwards [hf] with k hk
      refine Set.disjoint_left.mpr fun t ht htm => ?_
      have htn := Set.disjoint_left.mp hn.symm (bz.anti (Nat.zero_le k) ht)
      obtain ⟨q, hq, htq⟩ := cover t htm htn
      exact Set.disjoint_left.mp (hk q hq) ht htq
    · exact (h (bz.self m)).elim
    · apply eventuallyAvoid (past z hz)
      obtain ⟨n, hn⟩ := bz.avoidU y hyz
      exact ⟨n, hn.mono_right (by'.anti (Nat.zero_le m))⟩

private def oldSets (r : Rows) (y : O) : Set O := (r y).U 0 ∪ (r y).C

private lemma chooseCenter (past : Past g r x) (hc : Thin g C)
    (ha : ¬ Small g.p A) {n : ℕ} (level : ∀ z ∈ A, g.level z = n)
    (e : ℕ → O) (he : ∀ j, e j < x) (i : ℕ) :
    ∃ z ∈ A, z ∉ C ∧ ∀ j ∈ Finset.range i, z ∉ oldSets r (e j) := by
  let S := {z | g.level z = n}
  let D := fun j => oldSets r (e j) ∩ S
  have hd (j : ℕ) : Small g.p (D j) := by
    have good := past (e j) (he j)
    change Small g.p (((r (e j)).U 0 ∪ (r (e j)).C) ∩ S)
    rw [union_inter_distrib_right]
    exact smallUnion (smallSubset (smallOfTags _ (good.base.thin 0)) inter_subset_left)
      (good.small n)
  have hs := smallUnion (hc n) (smallFiniteUnion (Finset.range i) D hd)
  obtain ⟨z, hz, hout⟩ := Set.not_subset.mp (fun h => ha (smallSubset hs h))
  have hzS : z ∈ S := level z hz
  refine ⟨z, hz, fun h => hout (Or.inl ⟨h, hzS⟩), ?_⟩
  intro j hj h
  exact hout (Or.inr (mem_iUnion₂.mpr ⟨j, hj, h, hzS⟩))

private lemma controlTuple {U : ℕ → Set O} {n : ℕ} (h : Controlled n U) (i : ℕ) :
    ∃ w : Fin (3^n) → L, ∃ m, ∀ t ∈ U m, ∃ j, dist (tag t) (w j) < rad i := by
  obtain ⟨f, hf, cover⟩ := h
  obtain ⟨m, hm⟩ := cover _ (radpos i)
  let a : Fin f.card → L := fun j => (f.equivFin.symm j).val
  refine ⟨Function.extend (Fin.castLE hf) a (fun _ => 0), m, ?_⟩
  intro t ht
  obtain ⟨u, hu, htu⟩ := hm t ht
  refine ⟨Fin.castLE hf (f.equivFin ⟨u, hu⟩), ?_⟩
  rw [(Fin.castLE_injective hf).extend_apply]
  simpa only [a, Equiv.symm_apply_apply] using htu

private lemma chooseStage (past : Past g r x) (guard : Guard r x C) (hc : Thin g C)
    (sub : A ⊆ Iio x) (ha : ¬ Small g.p A) {n : ℕ} (level : ∀ z ∈ A, g.level z = n)
    (e : ℕ → O) (he : ∀ j, e j < x) (i : ℕ) :
    ∃ (q : O × ℕ) (w : Fin (3^n) → L), q.1 ∈ A ∧ Disjoint ((r q.1).U q.2) C ∧
      (∀ j ∈ Finset.range i, Disjoint ((r q.1).U q.2) (oldSets r (e j))) ∧
      ∀ t ∈ (r q.1).U q.2, ∃ j, dist (tag t) (w j) < rad i := by
  obtain ⟨z, hz, hzc, hout⟩ := chooseCenter past hc ha level e he i
  have hzx : z < x := sub hz
  have good := past z hzx
  have sep := eventuallyAvoid good (guard.2.1 z hzx hzc)
  have avoid : ∀ᶠ k in atTop, ∀ j ∈ Finset.range i,
      Disjoint ((r z).U k) (oldSets r (e j)) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hu := avoidOldU past hzx (he j) 0 (fun h => hout j hj (Or.inl h))
    have hC := avoidOldC past (he j) hzx (fun h => hout j hj (Or.inr h))
    filter_upwards [hu, hC] with k hku hkc
    exact Set.disjoint_union_right.mpr ⟨hku, hkc⟩
  have ctrl := good.base.control
  rw [level z hz] at ctrl
  obtain ⟨w, m, hm⟩ := controlTuple ctrl i
  obtain ⟨k, hk, hsep, hav⟩ := ((eventually_ge_atTop m).and (sep.and avoid)).exists
  exact ⟨(z, k), w, hz, hsep, hav, fun t ht => hm t (good.base.anti hk ht)⟩

private lemma limitOfTuples {N : ℕ} (w : ℕ → Fin N → L) (U : ℕ → Set O)
    (hw : ∀ i, ∀ t ∈ U i, ∃ j, dist (tag t) (w i j) < rad i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Finset L, F.card ≤ N ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ U (φ i), ∃ a ∈ F, dist (tag t) a < ε := by
  classical
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq w
  refine ⟨φ, hφ, Finset.univ.image v, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro ε hε
  have hclose : ∀ᶠ i in atTop, ∀ j, dist (w (φ i) j) (v j) < ε / 2 := by
    apply eventually_all.mpr
    intro j
    exact Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hv j) _ (half_pos hε)
  have hr := hφ.tendsto_atTop.eventually (radlim.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [hclose, hr] with i hi hri
  intro t ht
  obtain ⟨j, hj⟩ := hw (φ i) t ht
  refine ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j), ?_⟩
  exact (dist_triangle _ (w (φ i) j) _).trans_lt
    ((add_lt_add (hj.trans hri) (hi j)).trans_eq (add_halves ε))

theorem makeFan : FanGoal := by
  intro g r x past C guard hc A sub ha level
  have hA : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact ha (smallOfTags _ (by simp [h]))
  obtain ⟨z, hz⟩ := hA
  have same (t : O) (ht : t ∈ A) : g.level t = g.level z :=
    Nat.add_right_cancel ((level t ht).trans (level z hz).symm)
  obtain ⟨e, he⟩ := (O.countable_Iio x).exists_eq_range ⟨z, sub hz⟩
  have earlier (j : ℕ) : e j < x := by
    change e j ∈ Iio x
    rw [he]
    exact mem_range_self j
  choose q w mem sep avoid approx using chooseStage past guard hc sub ha same e earlier
  obtain ⟨φ, hφ, F, hF, hlim⟩ :=
    limitOfTuples w (fun i => (r (q i).1).U (q i).2) approx
  have old (y : O) (hy : y < x) :
      ∀ᶠ i in atTop, Disjoint ((r (q (φ i)).1).U (q (φ i)).2) (oldSets r y) := by
    obtain ⟨j, rfl⟩ := (show y ∈ range e by rw [← he]; exact hy)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop j)] with i hi
    exact avoid (φ i) j (Finset.mem_range.mpr hi)
  refine ⟨q ∘ φ, fun i => mem (φ i), fun i => sep (φ i), ?_, ?_, F, ?_, hlim⟩
  · exact fun y hy => (old y hy).mono fun _ h => (Set.disjoint_union_right.mp h).1
  · exact fun y hy => (old y hy).mono fun _ h => (Set.disjoint_union_right.mp h).2
  · rw [← level z hz, pow_succ]
    have hpos : 0 < (3 : ℕ) ^ g.level z := by positivity
    omega

end Local499
