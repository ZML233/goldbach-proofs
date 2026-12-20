import Conjectures.BookProblems.BookProblem499.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Local499

variable {g : Plan} {r : Rows} {x : O}

private lemma avoidEventually (past : Past g r x) {y : O} (hy : y < x) {B : Set O}
    (h : Avoid r y B) : ∀ᶠ k in atTop, Disjoint ((r y).U k) B := by
  obtain ⟨j, hj⟩ := h
  filter_upwards [eventually_ge_atTop j] with k hk
  exact hj.mono_left ((past y hy).base.anti hk)

private lemma closedNeighborhood (past : Past g r x) (a : O) (ha : a < x) (j : ℕ) :
    RelClosed r x ((r a).U j) := by
  induction a using WellFoundedLT.induction generalizing j with
  | ind a ih =>
    intro y hy hout
    have ba := (past a ha).base
    rcases lt_trichotomy a y with h | h | h
    · obtain ⟨k, hk⟩ := (past y hy).base.avoidU a h
      exact ⟨k, hk.mono_right (ba.anti (Nat.zero_le j))⟩
    · subst y
      exact (hout (ba.self j)).elim
    obtain ⟨m, hm⟩ := ba.avoidU y h
    obtain ⟨F, hF, cover⟩ := ba.finite j m
    have ev : ∀ᶠ k in atTop, ∀ q ∈ F, Disjoint ((r y).U k) ((r q.1).U q.2) := by
      apply (eventually_all_finset F).mpr
      intro q hq
      obtain ⟨hlt, hsub⟩ := hF q hq
      exact avoidEventually past hy
        (ih q.1 hlt (hlt.trans ha) q.2 y hy fun hz => hout (hsub hz))
    obtain ⟨k, hk⟩ := ev.exists
    refine ⟨k, Set.disjoint_left.mpr ?_⟩
    intro z hz hzj
    have hzm : z ∉ (r a).U m := Set.disjoint_left.mp hm.symm
      ((past y hy).base.anti (Nat.zero_le k) hz)
    obtain ⟨q, hq, hzq⟩ := cover z hzj hzm
    exact Set.disjoint_left.mp (hk q hq) hz hzq

private lemma nullSeries (p : Sample) (B : ℕ → Set O)
    (hn : ∀ j, Null p (B j))
    (hb : ∀ᶠ j in atTop, ∀ m, mass p m (B j) ≤ rad j - rad (j + 1)) :
    Null p (⋃ j, B j) := by
  let P (n : ℕ) := ⋃ j < n, B j
  have step (n : ℕ) : P (n+1) = P n ∪ B n := Set.biUnion_lt_succ B n
  have init (n : ℕ) : Null p (P n) := by
    induction n with
    | zero =>
      intro ε he
      exact Eventually.of_forall fun m => by simpa [P, mass, region] using he
    | succ n ih =>
      rw [step]
      exact ih.union (hn n)
  intro ε he
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  obtain ⟨N, hsmall, htail⟩ := ((radlim.eventually (gt_mem_nhds (half_pos he))).and
    (eventually_ge_atTop M)).exists
  have bound (n : ℕ) (hnN : N ≤ n) (m : ℕ) :
      mass p m (P n) + rad n ≤ mass p m (P N) + rad N := by
    induction n, hnN using Nat.le_induction with
    | base => exact le_rfl
    | succ n hnN ih =>
      have b := hM n (htail.trans hnN) m
      rw [step]
      linarith [mass_union p m (P n) (B n)]
  filter_upwards [init N _ (half_pos he)] with m hm
  have ev : ∀ᶠ n in atTop, ∀ a ∈ p.s m, a ∈ (⋃ j, B j) → a ∈ P n := by
    apply (eventually_all_finset (p.s m)).mpr
    intro a _
    by_cases ha : a ∈ ⋃ j, B j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ha
      filter_upwards [eventually_gt_atTop j] with n hn'
      exact fun _ => mem_iUnion₂.mpr ⟨j, hn', hj⟩
    · exact Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨n, hnN, hcov⟩ := ((eventually_ge_atTop N).and ev).exists
  have sub : region p m (⋃ j, B j) ⊆ region p m (P n) := by
    rintro t ⟨ht, a, ha, hs, hd⟩
    exact ⟨ht, a, hcov a hs ha, hs, hd⟩
  refine (measureReal_mono sub (reg_fin p m (P n))).trans_lt ?_
  change mass p m (P n) < ε
  change rad N < ε / 2 at hsmall
  linarith [bound n hnN m, radpos n]

private lemma closedUnion (past : Past g r x) (V : ℕ → Set O)
    (hv : ∀ j, RelClosed r x (V j))
    (ht : ∀ y < x, y ∉ (⋃ j, V j) → ∃ l, ∀ᶠ j in atTop, Disjoint ((r y).U l) (V j)) :
    RelClosed r x (⋃ j, V j) := by
  intro y hy hout
  obtain ⟨l, hl⟩ := ht y hy hout
  obtain ⟨N, hN⟩ := eventually_atTop.mp hl
  have ev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range N, Disjoint ((r y).U k) (V j) := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact avoidEventually past hy (hv j y hy fun h => hout (mem_iUnion.mpr ⟨j, h⟩))
  obtain ⟨k, hkl, hk⟩ := ((eventually_ge_atTop l).and ev).exists
  refine ⟨k, Set.disjoint_iUnion_right.mpr fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact hk j (Finset.mem_range.mpr hj)
  · exact (hN j hj).mono_left ((past y hy).base.anti hkl)

private lemma thinExtension {A C : Set O} (hA : Thin g A) (hc : C ⊆ Iio x)
    (hn : ∀ i < x, Null (g.p i) (C \ A)) : Thin g C := by
  intro n δ hδ
  rcases lt_or_ge x δ with h | h
  · refine ⟨x, h, fun i _ => ?_⟩
    apply (null_tag (g.p i) (A := ∅) (by simp)).mono
    rintro y ⟨⟨⟨hy, _⟩, _⟩, hnot⟩
    exact (hnot (mem_Iic.mpr (mem_Iio.mp (hc hy)).le)).elim
  obtain ⟨b, hb, hsmall⟩ := hA n δ hδ
  refine ⟨b, hb, fun i hi => ((hsmall i hi).union (hn i (hi.trans_le h))).mono ?_⟩
  rintro y ⟨⟨⟨hy, hlevel⟩, hlt⟩, hnot⟩
  by_cases ha : y ∈ A
  · exact Or.inl ⟨⟨⟨ha, hlevel⟩, hlt⟩, hnot⟩
  · exact Or.inr ⟨hy, ha⟩

private lemma selectNeighborhood (hs : ShrinkGoal) (past : Past g r x)
    {A : Set O} (hsub : A ⊆ Iio x) (w : O → ℕ)
    (hw : ∀ y < x, y ∉ A → Disjoint ((r y).U (w y)) A)
    (a : O) (ha : a ∈ A) (J : Finset O) (j : ℕ) :
    ∃ k, (∀ y ∈ J, y < x → y ∉ A → Disjoint ((r y).U (w y)) ((r a).U k)) ∧
      ∀ i ∈ J, ∀ m, mass (g.p i) m ((r a).U k \ {a}) ≤ rad j - rad (j+1) := by
  have hax : a < x := hsub ha
  have ev : ∀ᶠ k in atTop, ∀ y ∈ J, y < x → y ∉ A →
      Disjoint ((r y).U (w y)) ((r a).U k) := by
    apply (eventually_all_finset J).mpr
    intro y _
    by_cases hy : y < x ∧ y ∉ A
    · have hout := Set.disjoint_left.mp (hw y hy.1 hy.2).symm ha
      have hav := closedNeighborhood past y hy.1 (w y) a hax hout
      filter_upwards [avoidEventually past hax hav] with k hk
      exact fun _ _ => hk.symm
    · exact Eventually.of_forall fun _ h1 h2 => (hy ⟨h1, h2⟩).elim
  have hpos : 0 < rad j - rad (j+1) := by
    apply sub_pos.mpr
    unfold rad
    apply one_div_lt_one_div_of_lt (by positivity)
    simp
  obtain ⟨l, hl⟩ := hs g r x past a hax J _ hpos
  obtain ⟨k, hkl, hk⟩ := ((eventually_ge_atTop l).and ev).exists
  refine ⟨k, hk, fun i hi m => le_trans (mass_mono _ _ ?_) (hl i hi m)⟩
  exact fun _ h => ⟨(past a hax).base.anti hkl h.1, h.2⟩

theorem makeCut (hs : ShrinkGoal) : CutGoal := by
  classical
  intro g r x past A target
  obtain ⟨hsub, hthin, hclosed⟩ := target
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨A, ⟨hsub, hclosed, by simp [h]⟩, hthin, Subset.rfl⟩
  obtain ⟨a, ha⟩ := ((O.countable_Iio x).mono hsub).exists_eq_range h
  have haA (j : ℕ) : a j ∈ A := ha.symm ▸ mem_range_self j
  have hax (j : ℕ) : a j < x := hsub (haA j)
  obtain ⟨e, he⟩ := (O.countable_Iio x).exists_eq_range (h.mono hsub)
  let J (j : ℕ) := (Finset.range j).image e
  have hj (i : O) (hi : i < x) : ∀ᶠ j in atTop, i ∈ J j := by
    obtain ⟨n, rfl⟩ := mem_range.mp (he ▸ (show i ∈ Iio x from hi) : i ∈ range e)
    filter_upwards [eventually_gt_atTop n] with j hnj
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hnj)
  unfold RelClosed Avoid at hclosed
  choose! w hw using hclosed
  choose k hsep hmass using fun j =>
    selectNeighborhood hs past hsub w hw (a j) (haA j) (J j) j
  let V (j : ℕ) := (r (a j)).U (k j)
  let C := ⋃ j, V j
  have contains : A ⊆ C := by
    intro y hy
    obtain ⟨j, rfl⟩ := mem_range.mp (ha ▸ hy : y ∈ range a)
    exact mem_iUnion.mpr ⟨j, (past _ (hax j)).base.self (k j)⟩
  have below : C ⊆ Iio x := by
    intro y hy
    obtain ⟨j, hjy⟩ := mem_iUnion.mp hy
    by_cases heq : y = a j
    · exact heq.symm ▸ hax j
    · exact ((past _ (hax j)).base.lower (k j) y hjy heq).1.trans (hax j)
  refine ⟨C, ⟨below, ?_, ?_⟩, thinExtension hthin below ?_, contains⟩
  · apply closedUnion past V (fun j => closedNeighborhood past _ (hax j) (k j))
    intro y hy hout
    refine ⟨w y, ?_⟩
    filter_upwards [hj y hy] with j hyj
    exact hsep j y hyj hy fun hya => hout (contains hya)
  · intro y hy
    obtain ⟨j, hjy⟩ := mem_iUnion.mp hy
    by_cases heq : y = a j
    · subst y
      exact ⟨k j, subset_iUnion V j⟩
    obtain ⟨l, hl⟩ := (past _ (hax j)).base.refineU (k j) y hjy heq
    exact ⟨l, hl.trans (subset_iUnion V j)⟩
  · intro i hi
    let B (j : ℕ) := V j \ {a j}
    have hn (j : ℕ) : Null (g.p i) (B j) :=
      (null_tag _ ((past _ (hax j)).base.thin (k j))).mono Set.sdiff_subset
    have hb : ∀ᶠ j in atTop, ∀ m, mass (g.p i) m (B j) ≤ rad j - rad (j+1) :=
      (hj i hi).mono fun j hij => hmass j i hij
    apply (nullSeries (g.p i) B hn hb).mono
    rintro y ⟨hy, hout⟩
    obtain ⟨j, hjy⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨j, hjy, ?_⟩
    exact fun heq => hout ((mem_singleton_iff.mp heq).symm ▸ haA j)

end Local499
