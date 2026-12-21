import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Dense

/- SPDX-License-Identifier: Apache-2.0

Thin an arbitrary uncountable family to a well ordered subfamily on
which the common finite-coordinate description has increasing parameters.
No assumption on the size of the continuum is needed.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

variable {I : Type} [LinearOrder I]

def Wide (S : Set I) : Prop :=
  ¬ S.Countable ∧ ∀ i ∈ S, (Iic i).Countable

theorem wide_exists (h : ¬Countable I) (hw : WellFounded ((· < ·) : I → I → Prop)) :
    ∃ S : Set I, Wide S := by
  let S : Set I := {i | (Iic i).Countable}
  refine ⟨S, ?_, fun _ hi => hi⟩
  intro hs
  by_cases e : Sᶜ.Nonempty
  · obtain ⟨a,ha,hm⟩ := hw.has_min _ e
    have hsub : Iio a ⊆ S :=
      fun i hi => by_contra fun he => hm i he hi
    apply ha
    change (Iic a).Countable
    rw [← insert_Iio]
    exact (hs.mono hsub).insert _
  · apply h
    apply countable_univ_iff.mp
    exact hs.mono (fun i _ => by_contra fun he => e ⟨i,he⟩)

variable {S T : Set I}

theorem Wide.nonempty (h : Wide S) : S.Nonempty := by
  by_contra e
  exact h.1 (not_nonempty_iff_eq_empty.mp e ▸ countable_empty)

theorem Wide.above (h : Wide S) (hT : T ⊆ S) (hc : T.Countable) :
    ∃ i ∈ S, ∀ j ∈ T, j < i := by
  have he : (⋃ j ∈ T, Iic j).Countable := hc.biUnion fun j hj => h.2 _ (hT hj)
  obtain ⟨i,hi,hout⟩ := not_subset.mp (fun k => h.1 (he.mono k))
  exact ⟨i,hi,fun j hj => not_le.mp fun e => hout (mem_iUnion₂.mpr ⟨j,hj,e⟩)⟩

theorem Wide.upper (h : Wide S) (f : ℕ → ↥S) : ∃ i : ↥S, ∀ k, f k < i := by
  obtain ⟨i,hi,he⟩ := h.above (T := range (fun k => (f k).val))
    (range_subset_iff.mpr fun k => (f k).property) (countable_range _)
  exact ⟨⟨i,hi⟩,fun k => he _ (mem_range_self k)⟩

theorem Wide.constant {α : Type} [Countable α] (h : Wide S) (f : I → α) :
    ∃ a, ∃ T ⊆ S, Wide T ∧ ∀ i ∈ T, f i = a := by
  let T (a : α) := {i ∈ S | f i = a}
  have hc : ∃ a, ¬(T a).Countable := by
    by_contra! he
    apply h.1
    have ht : (⋃ a, T a).Countable := countable_iUnion he
    apply ht.mono
    intro i hi
    apply mem_iUnion.mpr
    exact ⟨f i,hi,rfl⟩
  obtain ⟨a,ha⟩ := hc
  exact ⟨a,T a,fun _ hi => hi.1,⟨ha,fun _ hi => h.2 _ hi.1⟩,fun _ hi => hi.2⟩

theorem Wide.thin (h : Wide S) (f : I → Cut) :
    ∃ T ⊆ S, Wide T ∧ MonotoneOn f T := by
  let T := {i ∈ S | ∀ j ∈ S, i ≤ j → f i ≤ f j}
  have hT : T ⊆ S := fun _ h => h.1
  refine ⟨T,hT,⟨?_,fun _ hi => h.2 _ (hT hi)⟩,fun _ hi _ hj e => hi.2 _ hj.1 e⟩
  intro hc
  obtain ⟨i,hi,he⟩ := h.above hT hc
  have hne : (f '' (S ∩ Ici i)).Nonempty := ⟨_,i,⟨hi,le_refl i⟩,rfl⟩
  obtain ⟨_,⟨j,⟨hj,e⟩,rfl⟩,hm⟩ := Cut.exists_min _ hne
  exact (he j ⟨hj,fun k hk l => hm _ ⟨k,⟨hk,le_trans e l⟩,rfl⟩⟩).not_ge e

theorem Wide.finite (h : Wide S) (v : I → VectorC) (s : Finset ℕ) :
    ∃ T ⊆ S, Wide T ∧ ∀ k ∈ s, MonotoneOn (fun i => v i k) T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,h,fun k hk => (Finset.notMem_empty _ hk).elim⟩
  | @insert k s _ ih =>
    obtain ⟨T,ht,hw,hm⟩ := ih
    obtain ⟨U,hu,hw',hk⟩ := hw.thin (fun i => v i k)
    refine ⟨U,hu.trans ht,hw',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact hk
    exact (hm j e).mono hu

theorem Wide.sparse {d : Code} {v : I → VectorC}
    (h : Wide S) (hv : ∀ i ∈ S, Sparse d (v i)) :
    ∃ T ⊆ S, Wide T ∧ MonotoneOn v T := by
  obtain ⟨T,ht,hw,hm⟩ := h.finite v (active d)
  refine ⟨T,ht,hw,?_⟩
  intro i hi j hj e k
  by_cases hk : k ∈ active d
  · exact hm k hk hi hj e
  rw [hv _ (ht hi) k hk,hv _ (ht hj) k hk]

/-- Every countable sequence has a strict upper bound. -/
def Tall (I : Type) [LinearOrder I] := ∀ f : ℕ → I, ∃ j, ∀ k, f k < j

theorem Tall.later (h : Tall I) (i : I) : ∃ j, i < j := by
  obtain ⟨j,hj⟩ := h (fun _ => i)
  exact ⟨_,hj 0⟩

def tracing (v : I → VectorC) (hv : Monotone v) (u : ℕ → I) (hu : StrictMono u) : Track :=
  fun j => ⟨fun n => v (u n) j, fun _ _ h => hv (hu.monotone h) j⟩

theorem sample_tracing (v : I → VectorC) (hv : Monotone v) (u : ℕ → I)
    (hu : StrictMono u) (n : ℕ) : sample (tracing v hv u hu) n = v (u n) := rfl

/-- By putting consecutive counterexamples into a single track, some
starting index j must work for all later endpoints x. -/
theorem one_jump (ht : Tall I) (v : I → VectorC) (hv : Monotone v)
    (i : I) (P : Track → ℕ → Prop) (hp : ∀ h, ∀ᶠ s in atTop, P h s) :
    ∃ j, i < j ∧ ∀ x, j < x → ∃ h s, P h s ∧ sample h s = v j ∧ sample h (s+1) = v x := by
  by_contra e
  have bad (j : I) (hj : i < j) :
      ∃ x, j < x ∧ ∀ h s, P h s → sample h s = v j → sample h (s+1) ≠ v x := by
    by_contra! hb
    exact e ⟨j,hj,hb⟩
  choose next hstep hbad using bad
  obtain ⟨j,hj⟩ := ht.later i
  let a : ℕ → ↥(Ioi i) := Nat.rec (motive := fun _ => ↥(Ioi i)) ⟨j,hj⟩
    (fun _ t => ⟨next t.val t.property, lt_trans t.property (hstep t.val t.property)⟩)
  let u (n : ℕ) := (a n).val
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n => hstep _ (a n).property
  let f := tracing v hv u hu
  obtain ⟨n,hn⟩ := (hp f).exists
  exact hbad _ (a n).property f n hn rfl rfl

end CellBound
