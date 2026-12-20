import Conjectures.BookProblems.BookProblem499.Base

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Deklan Webster. All rights reserved.
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Copyright (c) 2026 David R. MacIver. All rights reserved.
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
The interval product argument is adapted from BookProblem489.lean.
-/
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Local499

private def ClosedShrink (X : Type) [TopologicalSpace X] : Prop :=
  ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → (⋂ n, F n) = ∅ →
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, F n ⊆ U n) ∧ (⋂ n, U n) = ∅

private theorem shrinkOfNormalProduct {X : Type} [TopologicalSpace X]
    [NormalSpace (X × unitInterval)] : ClosedShrink X := by
  intro F hc ha hn
  obtain ⟨t, ht, hpos, lim⟩ := exists_seq_strictAnti_tendsto' (show (0 : unitInterval) < 1 by exact zero_lt_one)
  let S : Set (X × unitInterval) := {p | ∃ n, p.1 ∈ F n ∧ p.2 = t n}
  let B : Set (X × unitInterval) := Prod.snd ⁻¹' {0}
  have sep : Disjoint (closure S) B := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,s⟩ hs (hz : s = 0)
    subst s
    obtain ⟨n, hx⟩ := not_forall.mp (fun h => (show x ∉ ⋂ n, F n by rw [hn]; exact notMem_empty _)
      (mem_iInter.mpr h))
    obtain ⟨p, ⟨h1,h2⟩, i, hp, hi⟩ := mem_closure_iff.mp hs
      ((F n)ᶜ ×ˢ Iio (t n)) ((hc n).isOpen_compl.prod isOpen_Iio) ⟨hx,(hpos n).1⟩
    have hlt : t i < t n := hi ▸ (show p.2 < t n from h2)
    have hni : n < i := lt_of_not_ge fun h => hlt.not_ge (ht.antitone h)
    exact h1 (ha hni.le hp)
  obtain ⟨U, V, ho, hv, hS, hB, dis⟩ := normal_separation isClosed_closure
    (isClosed_singleton.preimage continuous_snd) sep
  refine ⟨fun n => (fun x => (x,t n)) ⁻¹' U,
    fun n => ho.preimage (continuous_id.prodMk continuous_const),
    fun n x hx => hS (subset_closure (show (x,t n) ∈ S from ⟨n,hx,rfl⟩)), ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hl : Tendsto (fun n => (x,t n)) atTop (𝓝 (x,0)) := tendsto_const_nhds.prodMk_nhds lim
  obtain ⟨n, hn⟩ := (hl.eventually (hv.eventually_mem (hB (show (x,0) ∈ B from rfl)))).exists
  exact disjoint_left.mp dis (mem_iInter.mp hx n) hn

section
variable {g : Plan} {r : Rows} {t : TopologicalSpace O}
  (hg : Rich g) (h : ∀ x, Good g r x (r x)) (ho : ∀ A, IsOpen A ↔ Op r A)

private def slice (g : Plan) (F : Set O) (n : ℕ) : Set O :=
  F ∩ {y | g.level y = n}

include ho in
private theorem closedAvoid {F : Set O} (hc : IsClosed F) {x : O} (hx : x ∉ F) :
    Avoid r x F := by
  obtain ⟨k, hk⟩ := (ho _).mp hc.isOpen_compl x hx
  exact ⟨k, disjoint_left.mpr fun _ hy => hk hy⟩

include hg h ho in
private theorem meetNext {F G : Set O} (hf : IsClosed F) (hk : IsClosed G) {n : ℕ}
    (ha : ∃ A ⊆ slice g F n, A.Countable ∧ ¬ Small g.p A)
    (hb : ∃ B ⊆ slice g G n, B.Countable ∧ ¬ Small g.p B) (b : O) :
    ∃ x > b, x ∈ slice g F (n + 1) ∧ x ∈ G := by
  obtain ⟨A, asub, ac, ans⟩ := ha
  obtain ⟨B, bsub, bc, bns⟩ := hb
  obtain ⟨c, hc⟩ := O.bddAbove_of_countable (ac.union bc)
  obtain ⟨x, hlt, hx, hl, hr⟩ := hg.2.1 A B ac bc n (max b c)
  have low : A ∪ B ⊆ Iio x := fun _ hy => (hc hy).trans_lt ((le_max_right b c).trans_lt hlt)
  have hd : Demand g x := by
    unfold Demand
    rw [hl, hr]
    refine ⟨subset_union_left.trans low, subset_union_right.trans low, ans, bns, ?_⟩
    rintro y (hy | hy)
    · exact (congrArg Nat.succ (asub hy).2).trans hx.symm
    · exact (congrArg Nat.succ (bsub hy).2).trans hx.symm
  have hit := (h x).base.hit hd
  rw [hl, hr] at hit
  refine ⟨x, (le_max_left b c).trans_lt hlt, ⟨?_, hx⟩, ?_⟩
  · by_contra hn
    obtain ⟨k, hdj⟩ := closedAvoid ho hf hn
    obtain ⟨y, hu, hy⟩ := (hit k).1
    exact disjoint_left.mp hdj hu (asub hy).1
  · by_contra hn
    obtain ⟨k, hdj⟩ := closedAvoid ho hk hn
    obtain ⟨y, hu, hy⟩ := (hit k).2
    exact disjoint_left.mp hdj hu (bsub hy).1

include hg h ho in
private theorem nextUncountable {F : Set O} (hf : IsClosed F) {n : ℕ}
    (ha : ∃ A ⊆ slice g F n, A.Countable ∧ ¬ Small g.p A) :
    ¬ (slice g F (n + 1)).Countable := by
  intro hc
  obtain ⟨b, hb⟩ := O.bddAbove_of_countable hc
  obtain ⟨x, hlt, hx, _⟩ := meetNext hg h ho hf hf ha ha b
  exact hlt.not_ge (hb hx)

include hg h ho in
private theorem higherUncountable {F : Set O} (hf : IsClosed F) {n : ℕ}
    (ha : ¬ (slice g F n).Countable) {m : ℕ} (hm : n ≤ m) :
    ¬ (slice g F m).Countable := by
  induction m, hm using Nat.le_induction with
  | base => exact ha
  | succ i _ ih => exact nextUncountable hg h ho hf (hg.1 _ ih)

private theorem someSlice {F : Set O} (g : Plan) (hf : ¬ F.Countable) :
    ∃ n, ¬ (slice g F n).Countable := by
  by_contra! hc
  have hu : (⋃ n, slice g F n).Countable := countable_iUnion hc
  apply hf
  apply hu.mono
  intro x hx
  exact mem_iUnion.mpr ⟨g.level x, hx, rfl⟩

include hg h ho in
private theorem oneCountable {F G : Set O} (hf : IsClosed F) (hk : IsClosed G)
    (hd : Disjoint F G) : F.Countable ∨ G.Countable := by
  by_contra! hn
  obtain ⟨n, hfn⟩ := someSlice g hn.1
  obtain ⟨m, hgm⟩ := someSlice g hn.2
  have hf' := higherUncountable hg h ho hf hfn (le_max_left n m)
  have hg' := higherUncountable hg h ho hk hgm (le_max_right n m)
  obtain ⟨x, _, hx, hy⟩ := meetNext hg h ho hf hk (hg.1 _ hf') (hg.1 _ hg') ⊥
  exact disjoint_left.mp hd hx.1 hy

include hg h ho in
private theorem clopenCover {F : Set O} (hf : IsClosed F) (hc : F.Countable) :
    ∃ C : Set O, C.Countable ∧ IsClopen C ∧ F ⊆ C := by
  have thin : Thin g F := by
    intro n
    by_contra hn
    have ha : ∃ A ⊆ slice g F n, A.Countable ∧ ¬ Small g.p A :=
      ⟨_, subset_rfl, hc.mono inter_subset_left, hn⟩
    exact nextUncountable hg h ho hf ha (hc.mono inter_subset_left)
  obtain ⟨b, hb⟩ := O.bddAbove_of_countable hc
  obtain ⟨x, hlt, hx⟩ := hg.2.2.1 F hc b
  have target : Target g r x (g.cover x) := by
    rw [hx]
    exact ⟨fun _ hy => (hb hy).trans_lt hlt, thin, fun _ _ hy => closedAvoid ho hf hy⟩
  have sub := (h x).cover target
  rw [hx] at sub
  obtain ⟨low, rel, op⟩ := (h x).guard
  refine ⟨(r x).C, (O.countable_Iio x).mono low, ⟨?_, (ho _).mpr op⟩, sub⟩
  apply isOpen_compl_iff.mp
  apply (ho _).mpr
  intro y hy
  have av : Avoid r y (r x).C := by
    rcases lt_trichotomy y x with hlt' | rfl | hgt
    · exact rel y hlt' hy
    · exact (h y).avoid
    · exact (h y).base.avoidC x hgt
  obtain ⟨k, hk⟩ := av
  exact ⟨k, fun _ hu => disjoint_left.mp hk hu⟩

private theorem separateInClopen {X : Type} [TopologicalSpace X] [RegularSpace X]
    {F G C : Set X} (hf : IsClosed F) (hk : IsClosed G) (hd : Disjoint F G)
    (hc : C.Countable) (hop : IsClopen C) (hs : F ⊆ C) : SeparatedNhds F G := by
  let : Countable C := hc.to_subtype
  let f : C → X := Subtype.val
  have cf : Continuous f := continuous_subtype_val
  obtain ⟨U, V, ou, ov, hu, hv, duv⟩ :=
    normal_separation (hf.preimage cf) (hk.preimage cf) (hd.preimage f)
  refine ⟨f '' U, f '' V ∪ Cᶜ, hop.isOpen.isOpenMap_subtype_val _ ou,
    (hop.isOpen.isOpenMap_subtype_val _ ov).union hop.isClosed.isOpen_compl, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hs hx⟩, hu hx, rfl⟩
  · intro x hx
    by_cases hxc : x ∈ C
    · exact Or.inl ⟨⟨x, hxc⟩, hv hx, rfl⟩
    · exact Or.inr hxc
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ (hy | hy)
    · exact disjoint_left.mp duv hx (Subtype.val_injective.mem_set_image.mp hy)
    · exact hy x.property

include hg h ho in
private theorem normalRows [RegularSpace O] : NormalSpace O where
  normal F G hf hk hd := by
    rcases oneCountable hg h ho hf hk hd with hc | hc
    · obtain ⟨C, cc, op, sub⟩ := clopenCover hg h ho hf hc
      exact separateInClopen hf hk hd cc op sub
    · obtain ⟨C, cc, op, sub⟩ := clopenCover hg h ho hk hc
      exact (separateInClopen hk hf hd.symm cc op sub).symm

include hg h ho in
private theorem failShrink : ¬ ClosedShrink O := by
  let F : ℕ → Set O := fun n => {x | n ≤ g.level x}
  have closed (n : ℕ) : IsClosed (F n) := by
    apply isOpen_compl_iff.mp
    apply (ho _).mpr
    intro x hx
    refine ⟨0, ?_⟩
    intro y hy
    by_cases he : y = x
    · exact he.symm ▸ hx
    · exact fun hn => hx (hn.trans ((h x).base.lower 0 y hy he).2.le)
  have large (n : ℕ) : ¬ (F n).Countable := by
    have hz : ¬ (slice g univ 0).Countable := by
      simpa only [slice, univ_inter] using hg.2.2.2
    intro hc
    exact higherUncountable hg h ho isClosed_univ hz (Nat.zero_le n)
      (hc.mono fun _ hy => le_of_eq hy.2.symm)
  have anti : Antitone F := fun _ _ hle _ hx => hle.trans hx
  have empty : (⋂ n, F n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact Nat.not_succ_le_self _ (mem_iInter.mp hx (g.level x + 1))
  intro shrink
  obtain ⟨U, op, sub, hu⟩ := shrink F closed anti empty
  have count (n : ℕ) : (U n)ᶜ.Countable := by
    have hd : Disjoint (F n) (U n)ᶜ := disjoint_left.mpr fun _ hx hy => hy (sub n hx)
    exact (oneCountable hg h ho (closed n) (op n).isClosed_compl hd).resolve_left (large n)
  have total : (⋃ n, (U n)ᶜ).Countable := countable_iUnion count
  rw [← compl_iInter, hu, compl_empty] at total
  exact not_countable_univ total

end

theorem conclude (g : Plan) (r : Rows) (hg : Rich g) (h : ∀ x, Good g r x (r x))
    (t : TopologicalSpace O) (ho : ∀ A, @IsOpen O t A ↔ Op r A)
    (ht : @T2Space O t) (hl : @LocallyCompactSpace O t) : Want := by
  let : NormalSpace O := normalRows hg h ho
  refine ⟨O, t, ⟨inferInstance, ?_⟩, hl⟩
  intro hp
  exact failShrink hg h ho shrinkOfNormalProduct

end Local499
