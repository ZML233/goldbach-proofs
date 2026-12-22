import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.WellFounded
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function

open Filter
noncomputable section
namespace FreshSource

def limU {A X : Type*} [LinearOrder A] [Inhabited X] (U : A → Ultrafilter X) :
    Ultrafilter X := by
  classical
  exact if _ : Nonempty A then (Ultrafilter.of (atTop : Filter A)).bind U else default

lemma tail {A X : Type*} [LinearOrder A] [Inhabited X] (U : A → Ultrafilter X)
    (i : A) (P : X → Prop) (p : Prop) (h : ∀ j, i ≤ j → ((∀ᶠ x in U j, P x) ↔ p)) :
    (∀ᶠ x in limU U, P x) ↔ p := by
  have hA : Nonempty A := ⟨i⟩
  unfold limU
  rw [dite_eq_left hA]
  change (∀ᶠ j in (Ultrafilter.of (atTop : Filter A)), ∀ᶠ x in U j, P x) ↔ p
  have he : ∀ᶠ j in (Ultrafilter.of (atTop : Filter A)), i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  exact (eventually_congr (he.mono h)).trans eventually_const

variable {K C : Type*} [LinearOrder C]
abbrev X (K C : Type*) := C → Finset K
abbrev U (K C : Type*) := Ultrafilter (X K C)

def push (i : C) (u : U K C) : U K C :=
  (Ultrafilter.of (atTop : Filter (Finset K))).bind
    fun a => u.map (fun x => Function.update x i a)

lemma keep (i : C) (u : U K C) (P : X K C → Prop)
    (h : ∀ x y, (∀ j, j < i → x j = y j) → (P x ↔ P y)) :
    (∀ᶠ x in push i u, P x) ↔ (∀ᶠ x in u, P x) := by
  change (∀ᶠ a in (Ultrafilter.of (atTop : Filter (Finset K))),
    ∀ᶠ x in u, P (Function.update x i a)) ↔ _
  refine Iff.trans (b := ∀ᶠ _a : Finset K in (Ultrafilter.of (atTop : Filter (Finset K))), ∀ᶠ x in u, P x) ?_ eventually_const
  exact eventually_congr (Eventually.of_forall fun a =>
    eventually_congr (Eventually.of_forall fun x =>
      h _ _ fun _ hj => Function.update_of_ne hj.ne _ _))

variable [WellFoundedLT C]

def stage (i : C) (v : ∀ j : C, j < i → U K C) : U K C :=
  push i (limU (fun j : Set.Iio i => v j j.property))

def tower (K : Type*) (i : C) : U K C :=
  WellFoundedLT.fix (motive := fun _ : C => U K C) stage i

lemma unroll (i : C) : tower K i =
    push i (limU (fun j : Set.Iio i => tower K j.val)) :=
  WellFoundedLT.fix_eq (motive := fun _ : C => U K C) stage i

lemma compat (l : C) : ∀ i, i ≤ l → ∀ P : X K C → Prop,
    (∀ x y, (∀ j, j ≤ i → x j = y j) → (P x ↔ P y)) →
    ((∀ᶠ x in tower K l, P x) ↔ (∀ᶠ x in tower K i, P x)) := by
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro i hil P h
    rcases hil.eq_or_lt with rfl|hlt
    · exact Iff.rfl
    rw [unroll l, keep _ _ _ (fun x y he => h x y fun j hj => he j (hj.trans_lt hlt))]
    exact tail _ (⟨i,hlt⟩ : Set.Iio l) _ _
      (fun j hj => ih j.val j.property i hj P h)

lemma agree (i : C) (P : X K C → Prop)
    (h : ∀ x y, (∀ j, j ≤ i → x j = y j) → (P x ↔ P y)) :
    (∀ᶠ x in limU (tower K (C := C)), P x) ↔ (∀ᶠ x in tower K i, P x) :=
  tail _ i _ _ (fun j hj => compat j i hj P h)

end FreshSource
open FreshSource

theorem Conjectures.Bsd.ClosureFreshSource : (by classical exact ∀ (K C : Type*) [LinearOrder C] [WellFoundedLT C] [Nonempty C], (∀ f : K → C, ∃ i : C, ∀ k : K, f k < i) → ∃ uf : Ultrafilter (C → Finset K), ∀ (i : C) (p : Finset K → (C → Finset K) → Prop), (∀ (a : Finset K) (x y : C → Finset K), (∀ j : C, j < i → x j = y j) → (p a x ↔ p a y)) → ∀ s : Finset K, (∀ a : Finset K, s ≤ a → ∀ᶠ x in (uf : Filter (C → Finset K)), p a x) → ∀ᶠ x in (uf : Filter (C → Finset K)), p (x i) x) := by
  classical
  intro K C _ _ _ _
  refine ⟨limU (tower K (C := C)), ?_⟩
  intro i p hp s hs
  apply (agree i (fun x => p (x i) x) ?_).mpr
  · rw [unroll i]
    let u := limU (fun j : Set.Iio i => tower K j.val)
    change ∀ᶠ a in (Ultrafilter.of (atTop : Filter (Finset K))),
      ∀ᶠ x in u, p (Function.update x i a i) (Function.update x i a)
    have ha : ∀ᶠ a in (Ultrafilter.of (atTop : Filter (Finset K))), s ≤ a :=
      (eventually_ge_atTop s).filter_mono (Ultrafilter.of_le _)
    refine ha.mono fun a hsa => ?_
    have h := (agree i (p a) (fun x y he => hp a x y fun j hj => he j hj.le)).mp (hs a hsa)
    rw [unroll i,keep _ _ _ (hp a)] at h
    refine h.mono fun x hx => ?_
    rw [Function.update_self]
    exact (hp a _ _ (fun j hj => Function.update_of_ne hj.ne _ _)).mpr hx
  · intro x y h
    rw [h i le_rfl]
    exact hp _ _ _ (fun j hj => h j hj.le)
