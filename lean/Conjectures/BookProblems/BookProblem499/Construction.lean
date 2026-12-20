import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Local499

private def piece (r : Rows) (q : O × ℕ) : Set O :=
  (r q.1).U q.2

private def merged (r : Rows) (x : O) (s t : ℕ → O × ℕ) (k : ℕ) : Set O :=
  {y | y = x ∨ ∃ i ≥ k, y ∈ piece r (s i) ∪ piece r (t i)}

private lemma thinUnion (S : ℕ → Set L) (hc : ∀ i, (closure (S i)).Countable)
    (F : Finset L)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ S i, ∃ a ∈ F, dist z a < ε) :
    (closure (⋃ i, S i)).Countable := by
  refine (F.countable_toSet.union (countable_iUnion hc)).mono ?_
  intro z hz
  by_cases h : z ∈ (F : Set L)
  · exact Or.inl h
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp F.finite_toSet.isClosed.isOpen_compl z h
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hl _ (half_pos he))
  let E := ⋃ i ∈ Iio n, closure (S i)
  have hE : IsClosed E := (finite_Iio n).isClosed_biUnion fun _ _ => isClosed_closure
  have hs : (⋃ i, S i) ⊆ E ∪ (Metric.ball z (ε / 2))ᶜ := by
    intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    rcases lt_or_ge i n with hin | hin
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, hin, subset_closure hi⟩)
    right
    intro hwz
    obtain ⟨a, ha, hwa⟩ := hn i hin w hi
    apply hb (show a ∈ Metric.ball z ε from ?_) ha
    rw [Metric.mem_ball] at hwz ⊢
    rw [dist_comm] at hwa
    exact (dist_triangle a w z).trans_lt (by linarith)
  have hzE : z ∈ E := (closure_minimal hs (hE.union Metric.isOpen_ball.isClosed_compl) hz).resolve_right
    (fun h' => h' (Metric.mem_ball_self (half_pos he)))
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hzE
  exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)

variable {g : Plan} {r : Rows} {x : O} {C A : Set O} {s t : ℕ → O × ℕ}

private lemma fanThin (hp : Past g r x) (ha : A ⊆ Iio x) (hs : Fan g r x C A s) :
    (closure (⋃ i, tag '' piece r (s i))).Countable := by
  obtain ⟨F, _, hl⟩ := hs.lim
  refine thinUnion _ (fun i => (hp _ (ha (hs.mem i))).base.thin (s i).2) F ?_
  intro ε he
  filter_upwards [hl ε he] with i hi
  rintro _ ⟨y, hy, rfl⟩
  exact hi y hy

private lemma mergedThin (hp : Past g r x) (hd : Demand g x)
    (hs : Fan g r x C (g.left x) s) (ht : Fan g r x C (g.right x) t) (k : ℕ) :
    (closure (tag '' merged r x s t k)).Countable := by
  have hsub : tag '' merged r x s t k ⊆
      {tag x} ∪ ((⋃ i, tag '' piece r (s i)) ∪ (⋃ i, tag '' piece r (t i))) := by
    rintro _ ⟨y, rfl | ⟨i, _, hy | hy⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hy⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hy⟩))
  apply Countable.mono (closure_mono hsub)
  rw [closure_union, closure_singleton, closure_union]
  exact (countable_singleton _).union ((fanThin hp hd.1 hs).union (fanThin hp hd.2.1 ht))

private lemma mergedAvoid {D : Set O} (hx : x ∉ D)
    (hs : ∀ᶠ i in atTop, Disjoint (piece r (s i)) D)
    (ht : ∀ᶠ i in atTop, Disjoint (piece r (t i)) D) :
    ∃ k, Disjoint (merged r x s t k) D := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.and ht)
  refine ⟨k, Set.disjoint_left.mpr ?_⟩
  rintro y (rfl | ⟨i, hi, hy | hy⟩)
  · exact hx
  · exact Set.disjoint_left.mp (hk i hi).1 hy
  · exact Set.disjoint_left.mp (hk i hi).2 hy

private lemma mergedControl (hs : Fan g r x C (g.left x) s) (ht : Fan g r x C (g.right x) t) :
    Controlled (g.level x) (merged r x s t) := by
  classical
  obtain ⟨F, hf, hF⟩ := hs.lim
  obtain ⟨G, hg, hG⟩ := ht.lim
  refine ⟨insert (tag x) (F ∪ G), ?_, ?_⟩
  · have hu := Finset.card_union_le F G
    have hi := Finset.card_insert_le (tag x) (F ∪ G)
    omega
  intro ε he
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((hF ε he).and (hG ε he))
  refine ⟨k, ?_⟩
  rintro y (rfl | ⟨i, hi, hy | hy⟩)
  · exact ⟨_, Finset.mem_insert_self _ _, by simpa using he⟩
  · obtain ⟨a, ha, hd⟩ := (hk i hi).1 y hy
    exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl ha)), hd⟩
  · obtain ⟨a, ha, hd⟩ := (hk i hi).2 y hy
    exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr ha)), hd⟩

private lemma mergedFinite (hd : Demand g x)
    (hs : Fan g r x C (g.left x) s) (ht : Fan g r x C (g.right x) t) (k m : ℕ) :
    ∃ F : Finset (O × ℕ),
      (∀ q ∈ F, q.1 < x ∧ piece r q ⊆ merged r x s t k) ∧
      ∀ y ∈ merged r x s t k, y ∉ merged r x s t m → ∃ q ∈ F, y ∈ piece r q := by
  let I := Finset.Ico k m
  refine ⟨I.image s ∪ I.image t, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hd.1 (hs.mem i), fun _ hy => Or.inr ⟨i, (Finset.mem_Ico.mp hi).1, Or.inl hy⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hd.2.1 (ht.mem i), fun _ hy => Or.inr ⟨i, (Finset.mem_Ico.mp hi).1, Or.inr hy⟩⟩
  intro y hy hym
  obtain ⟨i, hi, h⟩ := hy.resolve_left (fun he => hym (Or.inl he))
  have hiI : i ∈ I := Finset.mem_Ico.mpr ⟨hi, lt_of_not_ge fun him => hym (Or.inr ⟨i, him, h⟩)⟩
  rcases h with h | h
  · exact ⟨s i, Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem s hiI)), h⟩
  · exact ⟨t i, Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem t hiI)), h⟩

private lemma earlierPiece (hd : Demand g x)
    (hs : Fan g r x C (g.left x) s) (ht : Fan g r x C (g.right x) t)
    {k : ℕ} {y : O} (hy : y ∈ merged r x s t k) (hne : y ≠ x) :
    ∃ q : O × ℕ, q.1 < x ∧ g.level q.1 < g.level x ∧
      y ∈ piece r q ∧ piece r q ⊆ merged r x s t k := by
  obtain ⟨i, hi, h⟩ := hy.resolve_left hne
  have hl := hd.2.2.2.2
  rcases h with h | h
  · refine ⟨s i, hd.1 (hs.mem i), ?_, h, fun _ hz => Or.inr ⟨i, hi, Or.inl hz⟩⟩
    exact Nat.lt_of_succ_le (hl _ (Or.inl (hs.mem i))).le
  · refine ⟨t i, hd.2.1 (ht.mem i), ?_, h, fun _ hz => Or.inr ⟨i, hi, Or.inr hz⟩⟩
    exact Nat.lt_of_succ_le (hl _ (Or.inr (ht.mem i))).le

private lemma outsideU (hp : Past g r x) {y : O} (hy : y < x) : x ∉ (r y).U 0 :=
  fun h => (not_lt_of_ge hy.le) ((hp y hy).base.lower 0 x h hy.ne').1

private lemma outsideGuard (hc : Guard r x C) : x ∉ C :=
  fun h => lt_irrefl x (hc.1 h)

private lemma mergedBasic (hp : Past g r x) (hd : Demand g x)
    (hs : Fan g r x C (g.left x) s) (ht : Fan g r x C (g.right x) t) :
    Basic g r x (merged r x s t) where
  self _ := Or.inl rfl
  anti := by
    intro k m hkm y hy
    rcases hy with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hkm.trans hi, h⟩
  lower := by
    intro k y hy hne
    obtain ⟨q, hq, hl, h, _⟩ := earlierPiece hd hs ht hy hne
    by_cases he : y = q.1
    · exact he.symm ▸ (show q.1 < x ∧ g.level q.1 < g.level x from ⟨hq, hl⟩)
    obtain ⟨hyq, hly⟩ := (hp _ hq).base.lower q.2 y h he
    exact ⟨hyq.trans hq, hly.trans hl⟩
  refineU := by
    intro k y hy hne
    obtain ⟨q, hq, _, h, sub⟩ := earlierPiece hd hs ht hy hne
    by_cases he : y = q.1
    · subst y
      exact ⟨q.2, sub⟩
    obtain ⟨j, hj⟩ := (hp _ hq).base.refineU q.2 y h he
    exact ⟨j, hj.trans sub⟩
  finite := mergedFinite hd hs ht
  avoidU y hy := mergedAvoid (outsideU hp hy) (hs.avoidU y hy) (ht.avoidU y hy)
  avoidC y hy := mergedAvoid (fun h => hy.asymm ((hp y hy).guard.1 h))
    (hs.avoidC y hy) (ht.avoidC y hy)
  control := mergedControl hs ht
  thin := mergedThin hp hd hs ht
  hit := by
    intro _ k
    have h₁ := (hp _ (hd.1 (hs.mem k))).base.self (s k).2
    have h₂ := (hp _ (hd.2.1 (ht.mem k))).base.self (t k).2
    exact ⟨⟨_, Or.inr ⟨k, le_rfl, Or.inl h₁⟩, hs.mem k⟩,
      ⟨_, Or.inr ⟨k, le_rfl, Or.inr h₂⟩, ht.mem k⟩⟩

private lemma singletonBasic (hp : Past g r x) (hd : ¬ Demand g x) :
    Basic g r x (fun _ => {x}) where
  self _ := rfl
  anti := antitone_const
  lower _ _ h hn := (hn h).elim
  refineU _ _ h hn := (hn h).elim
  finite _ _ := ⟨∅, by simp, fun _ h hn => (hn h).elim⟩
  avoidU _ hy := ⟨0, Set.disjoint_singleton_left.mpr (outsideU hp hy)⟩
  avoidC y hy := ⟨0, Set.disjoint_singleton_left.mpr fun h => hy.asymm ((hp y hy).guard.1 h)⟩
  control := by
    refine ⟨{tag x}, ?_, ?_⟩
    · rw [Finset.card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
    intro ε he
    refine ⟨0, ?_⟩
    rintro y (rfl : y = x)
    exact ⟨_, Finset.mem_singleton_self _, by simpa using he⟩
  thin _ := by simp
  hit h := (hd h).elim

theorem makeBase (hf : FanGoal) : BaseGoal := by
  intro g r x hp C hc hsmall
  by_cases hd : Demand g x
  · obtain ⟨s, hs⟩ := hf g r x hp C hc hsmall (g.left x) hd.1 hd.2.2.1
      (fun y hy => hd.2.2.2.2 y (Or.inl hy))
    obtain ⟨t, ht⟩ := hf g r x hp C hc hsmall (g.right x) hd.2.1 hd.2.2.2.1
      (fun y hy => hd.2.2.2.2 y (Or.inr hy))
    exact ⟨merged r x s t, mergedBasic hp hd hs ht, mergedAvoid (outsideGuard hc)
      (Eventually.of_forall hs.sep) (Eventually.of_forall ht.sep)⟩
  exact ⟨_, singletonBasic hp hd, 0, Set.disjoint_singleton_left.mpr (outsideGuard hc)⟩

end Local499
