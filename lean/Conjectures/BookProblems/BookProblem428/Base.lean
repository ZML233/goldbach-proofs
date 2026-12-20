import Mathlib
/- The countable ordinal lemmas and the interval product argument are adapted
from Conjectures.BookProblems.BookProblem489, Apache-2.0.
Copyright (c) 2026 Deklan Webster, Lucas Wiman and David R. MacIver. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Ordinal
namespace Squares428
def O : Type := (ω₁ : Ordinal.{0}).ToType

namespace O

noncomputable instance : LinearOrder O :=
  inferInstanceAs (LinearOrder (ω₁ : Ordinal.{0}).ToType)

instance : WellFoundedLT O :=
  inferInstanceAs (WellFoundedLT (ω₁ : Ordinal.{0}).ToType)

noncomputable def mk : Set.Iio (ω₁ : Ordinal.{0}) ≃o O :=
  Ordinal.ToType.mk

noncomputable def toOrd (x : O) : Ordinal.{0} :=
  (mk.symm x : Ordinal.{0})

theorem toOrd_lt_omega_one (x : O) : toOrd x < ω₁ :=
  (mk.symm x).property

theorem toOrd_mk (o : Set.Iio (ω₁ : Ordinal.{0})) : toOrd (mk o) = o := by
  simp [toOrd]

theorem mk_toOrd (x : O) : mk ⟨toOrd x, toOrd_lt_omega_one x⟩ = x :=
  mk.apply_symm_apply x

theorem toOrd_strictMono : StrictMono toOrd := fun _ _ h ↦ mk.symm.strictMono h

theorem toOrd_lt_toOrd {x y : O} : toOrd x < toOrd y ↔ x < y :=
  toOrd_strictMono.lt_iff_lt

theorem toOrd_le_toOrd {x y : O} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  toOrd_strictMono.le_iff_le

theorem toOrd_injective : Function.Injective toOrd :=
  toOrd_strictMono.injective

noncomputable instance : OrderBot O where
  bot := mk ⟨0, Ordinal.omega_pos 1⟩
  bot_le x := mk.le_symm_apply.1 (show (0 : Ordinal) ≤ toOrd x from zero_le)

noncomputable instance : ConditionallyCompleteLinearOrderBot O :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot O

noncomputable instance : SuccOrder O :=
  SuccOrder.ofLinearWellFoundedLT O

instance instUncountable : Uncountable O := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change Cardinal.aleph0 < Cardinal.mk (ω₁ : Ordinal.{0}).ToType
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_Iio (a : O) : (Iio a).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one (toOrd_lt_omega_one a)).preimage
    toOrd_injective).mono fun _ hx ↦ toOrd_lt_toOrd.2 hx

theorem countable_Iic (a : O) : (Iic a).Countable := by
  rw [← insert_Iio]
  exact (countable_Iio a).insert a

theorem bddAbove_of_countable {s : Set O} (hs : s.Countable) : BddAbove s := by
  have := hs.to_subtype
  have ho : ⨆ x : s, toOrd x < ω₁ := Ordinal.iSup_lt_omega_one fun x ↦ toOrd_lt_omega_one x
  exact ⟨mk ⟨_, ho⟩, fun x hx ↦ mk.symm_apply_le.1 <|
    Ordinal.le_iSup (fun x : s ↦ toOrd x) ⟨x, hx⟩⟩

instance instNoMaxOrder : NoMaxOrder O :=
  ⟨fun a ↦ by
    by_contra! h
    exact not_countable_univ ((countable_Iic a).mono fun b _ ↦ h b)⟩

end O

variable {X : Type} [TopologicalSpace X]

def HL (X : Type) [TopologicalSpace X] : Prop :=
  ∀ V : O → Set X, (∀ a, IsOpen (V a)) →
    ∃ b : O, ∀ a, V a ⊆ ⋃ i ≤ b, V i

def SigmaOpen (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n

structure Step (X : Type) where
  x : X
  H : Set X
  K : Set X
  tests : Set (Set X)

def Prev (s : O → Step X) (a : O) : Set (Set X) := ⋃ b < a, (s b).tests

def Tracked (T : Set (Set X)) (x y : X) := ∀ V ∈ T, x ∈ V → y ∈ closure V

def Refines (T : Set (Set X)) (K : Set X) : Prop :=
  ∀ V : Set X, IsOpen V → K ⊆ V → ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧
    ∀ x y : X, Tracked T x y → y ∈ W → x ∈ V

structure FiberSequence (s : O → Step X) : Prop where
  co : ∀ a, (s a).tests.Countable
  op : ∀ a, ∀ U ∈ (s a).tests, IsOpen U
  closedH : ∀ a, IsClosed (s a).H
  outside : ∀ a, (s a).x ∉ (s a).H
  earlier : ∀ b a, b < a → (s b).x ∈ (s a).H ∧ (s b).H ⊆ (s a).H
  hit : ∀ a, ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ Prev s a →
    (∀ U ∈ F, (s a).x ∈ U) → ((s a).H ∩ ⋂ U ∈ F, U).Nonempty
  fiber : ∀ a, (s a).K = {y ∈ (s a).H | Tracked (Prev s a) (s a).x y}
  separate : ∀ a, ∃ V ∈ (s a).tests, (s a).x ∈ V ∧ Disjoint (closure V) (s a).H
  reverse : ∀ a, ∃ V ∈ (s a).tests, (s a).H ⊆ V ∧ (s a).x ∉ closure V
  refines : ∀ a, Refines (s a).tests (s a).K

def Cloud (s : O → Step X) : Set (X × X) := {p | ∃ a, p.1 = (s a).x ∧ p.2 ∈ (s a).K}

def Limit (a : O) := ⊥ < a ∧ ∀ b < a, ∃ c < a, b < c

def Boxes (s : O → Step X) (b : O) : Set (Set X) :=
  {U | ∃ F : Finset (Set X), (↑F : Set (Set X)) ⊆ Prev s b ∧ U = ⋂ V ∈ F, V}

structure Rects (s : O → Step X) (U V W : O → Set X) : Prop where
  op : ∀ a, IsOpen (W a)
  xmem : ∀ a, (s a).x ∈ U a
  kmem : ∀ a, (s a).K ⊆ W a
  dis : ∀ a b, (s b).x ∈ V a → (s a).x ∉ V b
  transfer : ∀ a b, b < a → ∀ y ∈ (s a).K, y ∈ W b → (s a).x ∈ V b
  neigh : ∀ a, Limit a → ∃ b < a, ∃ G ∈ Boxes s b, (s a).x ∈ G ∧ G ∩ (s a).H ⊆ V a

end Squares428
