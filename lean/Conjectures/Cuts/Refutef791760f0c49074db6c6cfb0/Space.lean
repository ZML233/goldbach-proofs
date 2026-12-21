import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Channels

/- SPDX-License-Identifier: Apache-2.0

The topology is specified by a countable decreasing weak base. Sets in the
weak base contain only the point and an appropriate tail of its children.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

abbrev Site := Zone × Control

structure Tower where
  level : ℕ
  site : Site

def Step (a : Site) (r : ℕ) (b : Site) : Prop :=
  ∃ x, a.2.val.piece r x ∧ Wire a.1 r x b.1 b.2.val.base

def Reach (P Q : Set Site) : Prop :=
  ∀ a ∈ P, ∀ᶠ r in atTop, ∀ b, Step a r b → b ∈ Q

def Follows (P Q : Set Site) : Prop :=
  ∀ a, ∀ᶠ r in atTop, ∀ b, Step a r b → (b ∈ Q ↔ a ∈ P)

def slice (U : Set Tower) (n : ℕ) : Set Site := {a | Tower.mk n a ∈ U}

instance topology : TopologicalSpace Tower where
  IsOpen U := ∀ n, Reach (slice U n) (slice U (n+1))
  isOpen_univ := fun _ _ _ => Eventually.of_forall fun _ _ _ => trivial
  isOpen_inter := by
    intro U V hU hV n a ha
    filter_upwards [hU n a ha.1, hV n a ha.2] with r h k
    exact fun b hb => ⟨h b hb, k b hb⟩
  isOpen_sUnion := by
    intro S hS n a ha
    obtain ⟨U,hU,hu⟩ := mem_sUnion.mp ha
    filter_upwards [hS U hU n a hu] with r hr
    exact fun b hb => mem_sUnion.mpr ⟨U,hU,hr b hb⟩

theorem open_iff {U : Set Tower} :
    IsOpen U ↔ ∀ n, Reach (slice U n) (slice U (n+1)) := Iff.rfl

def familySet (P : ℕ → Set Site) : Set Tower := {x | x.site ∈ P x.level}

theorem clopen_family {P : ℕ → Set Site} (h : ∀ n, Follows (P n) (P (n+1))) :
    IsClopen (familySet P) := by
  constructor
  · refine ⟨open_iff.mpr ?_⟩
    intro n a ha
    filter_upwards [h n a] with r hr
    exact fun b hb he => ha ((hr b hb).mp he)
  · apply open_iff.mpr
    intro n a ha
    filter_upwards [h n a] with r hr
    exact fun b hb => (hr b hb).mpr ha

def basic (x : Tower) (m : ℕ) : Set Tower :=
  {y | y = x ∨ (y.level = x.level+1 ∧ ∃ r ≥ m, Step x.site r y.site)}

theorem weak_base :
    ∃ B : Tower → ℕ → Set Tower,
      (∀ x, Antitone (B x) ∧ ∀ n, x ∈ B x n) ∧
      ∀ U : Set Tower, (IsOpen U ↔ (∀ x ∈ U, ∃ n, B x n ⊆ U)) := by
  refine ⟨basic, fun x => ⟨?_, fun _ => Or.inl rfl⟩, ?_⟩
  · intro m n h y hy
    rcases hy with e|⟨e,r,hr,hs⟩
    · exact Or.inl e
    · exact Or.inr ⟨e,r,h.trans hr,hs⟩
  intro U
  rw [open_iff]
  constructor
  · rintro h ⟨n,a⟩ ha
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h n a ha)
    refine ⟨m,?_⟩
    rintro ⟨k,b⟩ (e|⟨e,r,hr,hs⟩)
    · rw [e]
      exact ha
    · change k = n+1 at e
      subst k
      exact hm r hr b hs
  · intro h n a ha
    obtain ⟨m,hm⟩ := h ⟨n,a⟩ ha
    filter_upwards [eventually_ge_atTop m] with r hr
    exact fun b hb => hm (show Tower.mk (n+1) b ∈ basic ⟨n,a⟩ m from
      Or.inr ⟨rfl,r,hr,hb⟩)

theorem step_avoid (a b : Site) : ∀ᶠ r in atTop, ∀ y, Step a r y → y ≠ b := by
  obtain ⟨m, hm⟩ := incoming_bound b.1
  filter_upwards [eventually_ge_atTop m] with r hr
  rintro y ⟨x,_,hx⟩ rfl
  exact (hm _ _ _ _ hx).not_ge hr

theorem from_empty (b : Site) : Follows ∅ {b} := by
  intro a
  filter_upwards [step_avoid a b] with r hr
  exact fun y hy => ⟨fun e => hr y hy e, False.elim⟩

instance towerT1 : T1Space Tower where
  t1 x := by
    refine ⟨open_iff.mpr ?_⟩
    intro n a _
    filter_upwards [step_avoid a x.site] with r hr
    exact fun b hb he => hr b hb (congrArg Tower.site (mem_singleton_iff.mp he))

theorem t35_of_clopen (h : ∀ x : Tower, ∀ U : Set Tower, IsOpen U → x ∈ U →
    ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U) : T35Space Tower := by
  have : CompletelyRegularSpace Tower := by
    apply completelyRegularSpace_iff_isOpen.mpr
    intro x U hU hx
    obtain ⟨V,hV,hxV,hVU⟩ := h x U hU hx
    refine ⟨Vᶜ.indicator 1, hV.compl.continuous_indicator continuous_const,
      indicator_of_notMem (notMem_compl_iff.mpr hxV) _, ?_⟩
    exact fun y hy => indicator_of_mem (compl_subset_compl.mpr hVU hy) _
  exact T35Space.mk

/-- A positive label includes every possible child control at the target. -/
def Covered (Q : Set Site) (c r : ℕ) (x : Label) : Prop :=
  ∀ b : Site, Wire c r x b.1 b.2.val.base → b ∈ Q

def Full (P : Set Site) (c : Zone) (t : Label) : Prop :=
  ∀ a : Control, a.val.base = t → (c,a) ∈ P

theorem Reach.uniform {P Q : Set Site} (h : Reach P Q) {c : Zone} {t : Label}
    (ht : Full P c t) {u : ℕ → Label} (hu : Converges u t)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ∀ᶠ i in atTop, Covered Q c (r i) (u i) := by
  apply catch_all (A := Covered Q c) _ hu hr
  intro a ha
  filter_upwards [h _ (ht a ha)] with k hk
  exact fun x hx b hb => hk b ⟨x,hx,hb⟩

theorem Reach.tail {P Q : Set Site} (h : Reach P Q) {c : Zone} {t : Label}
    (ht : Full P c t) : ∀ᶠ r in atTop, Covered Q c r t :=
  h.uniform ht (converges_const _) tendsto_id

end CellBound
