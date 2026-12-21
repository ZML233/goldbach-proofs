import Mathlib

/- SPDX-License-Identifier: Apache-2.0

Countably generated cuts and increasing sequences of cuts.
The order topology is used through its separating family of membership tests.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

structure Letter where
  value : Set ℝ

instance : LinearOrder Letter := IsWellOrder.linearOrder WellOrderingRel

theorem letter_min (s : Set Letter) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, a ≤ b := by
  obtain ⟨a, ha, h⟩ := WellOrderingRel.isWellOrder.wf.has_min s hs
  exact ⟨a, ha, fun b hb => not_lt.mp (h b hb)⟩

structure Cut where
  mem : Set Letter
  down : ∀ {a b : Letter}, a ≤ b → b ∈ mem → a ∈ mem
  small : ∃ s : Set Letter, s.Countable ∧ s ⊆ mem ∧ ∀ a ∈ mem, ∃ b ∈ s, a ≤ b

namespace Cut

instance : Membership Letter Cut := ⟨fun t b => b ∈ t.mem⟩

theorem ext {x y : Cut} (h : ∀ b : Letter, b ∈ x ↔ b ∈ y) : x = y := by
  cases x
  cases y
  congr 1
  exact Set.ext h

instance : LinearOrder Cut where
  le x y := x.mem ⊆ y.mem
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans h k
  le_antisymm _ _ h k := ext fun _ => ⟨fun a => h a, fun b => k b⟩
  le_total x y := by
    by_cases e : x.mem ⊆ y.mem
    · exact Or.inl e
    · obtain ⟨a, ha, h⟩ := Set.not_subset.mp e
      refine Or.inr ?_
      intro b hb
      exact x.down (le_of_not_ge (fun l => h (y.down l hb))) ha
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem incl {x y : Cut} (h : x ≤ y) {b : Letter} (hb : b ∈ x) : b ∈ y :=
  h hb

theorem below {x y : Cut} (h : ∀ b : Letter, b ∈ x → b ∈ y) : x ≤ y := fun _ => h _

theorem exists_min (s : Set Cut) (hs : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  by_cases h : {b : Letter | ∃ y ∈ s, b ∉ y}.Nonempty
  · obtain ⟨b, ⟨x, hx, hbx⟩, hb⟩ := letter_min _ h
    refine ⟨x, hx, fun y hy => below fun a ha => ?_⟩
    exact by_contra fun e => hbx (x.down (hb a ⟨y, hy, e⟩) ha)
  · obtain ⟨x, hx⟩ := hs
    exact ⟨x, hx, fun y hy => below fun a _ => by_contra fun e => h ⟨a, y, hy, e⟩⟩

def principal (a : Letter) : Cut where
  mem := Iic a
  down h k := le_trans h k
  small := ⟨{a}, countable_singleton a, singleton_subset_iff.mpr (le_refl a),
    fun _ h => ⟨a, rfl, h⟩⟩

theorem principal_inj : Injective principal := by
  intro x y h
  have hx : x ∈ principal y := h ▸ (show x ∈ principal x from le_refl x)
  have hy : y ∈ principal x := h.symm ▸ (show y ∈ principal y from le_refl y)
  exact le_antisymm (show x ≤ y from hx) hy

def zero : Cut where
  mem := ∅
  down _ h := False.elim h
  small := ⟨∅, countable_empty, Subset.rfl, fun _ h => False.elim h⟩

instance : Inhabited Cut := ⟨zero⟩

def gen (x : Cut) := x.small.choose
theorem gen_countable (x : Cut) : x.gen.Countable := x.small.choose_spec.1
theorem gen_subset (x : Cut) {b : Letter} (hb : b ∈ x.gen) : b ∈ x := x.small.choose_spec.2.1 hb
theorem gen_cover (x : Cut) {b : Letter} (hb : b ∈ x) : ∃ a ∈ x.gen, b ≤ a :=
  x.small.choose_spec.2.2 b hb

def union (u : ℕ → Cut) : Cut where
  mem := ⋃ n, (u n).mem
  down hab hb := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨i, (u i).down hab hi⟩
  small := by
    refine ⟨⋃ n, (u n).gen, countable_iUnion fun _ => gen_countable _, ?_, ?_⟩
    · intro b hb
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨i, (u i).gen_subset hi⟩
    · intro b hb
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      obtain ⟨a, ha, hba⟩ := (u i).gen_cover hi
      exact ⟨a, mem_iUnion.mpr ⟨i, ha⟩, hba⟩

theorem mem_union {u : ℕ → Cut} {b : Letter} : b ∈ union u ↔ ∃ n, b ∈ u n :=
  mem_iUnion

theorem le_union (u : ℕ → Cut) (n : ℕ) : u n ≤ union u :=
  below fun _ hb => mem_union.mpr ⟨n, hb⟩

theorem mem_max {b : Letter} {x y : Cut} : b ∈ max x y ↔ b ∈ x ∨ b ∈ y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact (or_iff_right_of_imp (incl h)).symm
  · rw [max_eq_left h]
    exact (or_iff_left_of_imp (incl h)).symm

theorem mem_min {b : Letter} {x y : Cut} : b ∈ min x y ↔ b ∈ x ∧ b ∈ y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    exact (and_iff_left_of_imp (incl h)).symm
  · rw [min_eq_right h]
    exact (and_iff_right_of_imp (incl h)).symm

def Conv (v : ℕ → Cut) (x : Cut) : Prop :=
  ∀ b : Letter, ∀ᶠ i in atTop, (b ∈ v i ↔ b ∈ x)

theorem conv_const (x : Cut) : Conv (fun _ => x) x :=
  fun _ => Eventually.of_forall fun _ => Iff.rfl

theorem Conv.max {v w : ℕ → Cut} {x y : Cut} (h : Conv v x) (k : Conv w y) :
    Conv (fun i => max (v i) (w i)) (max x y) := by
  intro b
  filter_upwards [h b, k b] with i hi ki
  rw [mem_max, mem_max, hi, ki]

theorem Conv.min {v w : ℕ → Cut} {x y : Cut} (h : Conv v x) (k : Conv w y) :
    Conv (fun i => min (v i) (w i)) (min x y) := by
  intro b
  filter_upwards [h b, k b] with i hi ki
  rw [mem_min, mem_min, hi, ki]

theorem Conv.unique {v : ℕ → Cut} {x y : Cut} (h : Conv v x) (k : Conv v y) :
    x = y := by
  apply ext
  intro b
  obtain ⟨i, hi, ki⟩ := ((h b).and (k b)).exists
  exact hi.symm.trans ki

end Cut

structure Run where
  val : ℕ → Cut
  mono : Monotone val

namespace Run

def lim (f : Run) := Cut.union f.val

def valAt (f : Run) : Option ℕ → Cut
  | none => f.lim
  | some k => f.val k

def fixed (x : Cut) : Run := ⟨fun _ => x, monotone_const⟩

instance : Inhabited Run := ⟨fixed default⟩

theorem ext {f g : Run} (h : ∀ k, f.val k = g.val k) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

theorem le_lim (f : Run) (i : ℕ) : f.val i ≤ f.lim := Cut.le_union _ _

theorem mem_lim {f : Run} {b : Letter} : b ∈ f.lim ↔ ∃ n, b ∈ f.val n :=
  Cut.mem_union

def Conv (u : ℕ → Run) (f : Run) : Prop :=
  ∀ k, Cut.Conv (fun i => (u i).valAt k) (f.valAt k)

theorem Conv.val {u : ℕ → Run} {f : Run} (h : Conv u f) (k : ℕ) :
    Cut.Conv (fun i => (u i).val k) (f.val k) := h (some k)

theorem Conv.lim {u : ℕ → Run} {f : Run} (h : Conv u f) :
    Cut.Conv (fun i => (u i).lim) f.lim := h none

theorem conv_const (f : Run) : Conv (fun _ => f) f :=
  fun _ => Cut.conv_const _

theorem Conv.diag {u : ℕ → Run} {f : Run} (h : Conv u f)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Cut.Conv (fun i => (u i).val (j i)) f.lim := by
  intro b
  by_cases e : b ∈ f.lim
  · obtain ⟨k, hk⟩ := mem_lim.mp e
    filter_upwards [h.val k b, hj.eventually (eventually_ge_atTop k)] with i h1 h2
    exact iff_of_true (Cut.incl ((u i).mono h2) (h1.mpr hk)) e
  · filter_upwards [h.lim b] with i hi
    exact iff_of_false (fun e' => e (hi.mp (Cut.incl ((u i).le_lim _) e'))) e

end Run

end CellBound
