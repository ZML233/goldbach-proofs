import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact2
import Conjectures.Bsd.ClosureExportRadcomC04Exact
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-!
BSD desk Book2: P20-extension feasibility slice over C04Full3/C04Exact/C04Exact2/C02/C03V2.

Carrier: the positivity step of Binary.card_pos (C02/Book/Enc.lean:26-29)
inlined as a Mathlib-only power positivity fact.

Exports (all provable from the carrier's C02 BookData and C03V2 Coh):
* Wire.card / Wire.eq (C02/Book/Page.lean:35-42; re-proved here because the
  carrier only exports Wire/zip/par/swap/pad);
* Binary and its basic API (C02/Book/Enc.lean: Binary, card_pos, finite, nonempty,
  equiv, unique, bool, wire, prod, pi, arrow, labeling);
* Coh.Book.Enc structure (C02/Book/Enc.lean:60) and the helpers
  Enc.binary/finite/nonempty, Enc.relabel/box_relabel, Enc.perm;
* carrier.

Not exported (see REPORT): Enc.Laws/EncAPI, Enc.decode/encode/unit/prod/move/flip/
arrow/read; Reading; Pages/Paged; BookData.Creation/Casting/Compact; all need the
HeckeWeil.G/C14-back/C03-casting/Mold layers absent from the carrier.
-/

noncomputable section

open scoped BigOperators Classical

namespace Conjectures.Bsd

/-- Carrier: powers of two are positive. -/
theorem ClosureExportRadcomBook2 (n : ℕ) : 0 < 2 ^ n := pow_pos (by decide) n

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC02.BookData

lemma wire_card (n : ℕ) : Nat.card (Wire n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Bool) = 2 ^ n
  simp

lemma wire_eq {n m : ℕ} (g : Wire n ≃ Wire m) : n = m := by
  have h : (2 : ℕ) ^ n = 2 ^ m := by
    have e : Nat.card (Wire n) = Nat.card (Wire m) := Nat.card_congr g
    rwa [wire_card, wire_card] at e
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h

/-- Finite with power-of-two cardinal. -/
def Binary (α : Type*) : Prop := ∃ n : ℕ, Nat.card α = 2 ^ n

namespace Binary

variable {α β : Type*}

lemma card_pos (h : Binary α) : 0 < Nat.card α := by
  obtain ⟨n, e⟩ := h
  rw [e]; exact pow_pos (by decide) _

lemma finite (h : Binary α) : Finite α := (Nat.card_pos_iff.mp h.card_pos).2

lemma nonempty (h : Binary α) : Nonempty α := (Nat.card_pos_iff.mp h.card_pos).1

lemma equiv (h : Binary α) (e : α ≃ β) : Binary β :=
  h.imp fun _ hn => (Nat.card_congr e.symm).trans hn

lemma unique (α : Type*) [Unique α] : Binary α := ⟨0, by simp⟩

lemma bool : Binary Bool := ⟨1, by simp⟩

lemma wire (n : ℕ) : Binary (Wire n) := ⟨n, wire_card n⟩

lemma prod (h : Binary α) (k : Binary β) : Binary (α × β) := by
  obtain ⟨m, em⟩ := h; obtain ⟨n, en⟩ := k
  exact ⟨m + n, by rw [Nat.card_prod, pow_add, em, en]⟩

lemma pi {β : α → Type*} [Finite α] (h : ∀ i, Binary (β i)) : Binary (∀ i, β i) := by
  cases nonempty_fintype α
  choose n e using h
  exact ⟨∑ i, n i, by rw [Nat.card_pi]; simp_rw [e, Finset.prod_pow_eq_pow_sum]⟩

lemma arrow (h : Binary β) (α : Type*) [Finite α] : Binary (α → β) := pi fun _ => h

lemma labeling (h : Binary α) : ∃ n : ℕ, Nonempty (α ≃ Wire n) := by
  have := h.finite
  obtain ⟨n, e⟩ := h
  exact ⟨n, Finite.card_eq.mp (e.trans (wire_card n).symm)⟩

end Binary

end Conjectures.Bsd.SeedC02.BookData

namespace Conjectures.Bsd.SeedC03.Coh.Book

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet (Arr)

variable {W : Coh} [W.Metric]

/-- Encoding a finite label alphabet as a binary register (C02/Book/Enc.lean:60). -/
structure Enc (B : W.Book) (α : Type) where
  n : ℕ
  label : α ≃ Wire n
  box : W.C.Ob
  link : W.C.Arr
  on : Arr.On link box (B.bit ^ n)
  iso : link.Iso

namespace Enc

variable {B : W.Book} {α β : Type}

lemma binary (e : Enc B α) : Binary α := (Binary.wire e.n).equiv e.label.symm

lemma finite (e : Enc B α) : Finite α := (binary e).finite

lemma nonempty (e : Enc B α) : Nonempty α := (binary e).nonempty

/-- Relabel while keeping the same box. -/
def relabel (e : Enc B α) (g : α ≃ β) : Enc B β :=
  { e with label := g.symm.trans e.label }

@[simp] lemma box_relabel (e : Enc B α) (g : α ≃ β) : (e.relabel g).box = e.box := rfl

/-- Extend the book action to heterogeneous wire lengths (necessarily equal). -/
def perm (B : W.Book) {n m} (g : Wire n ≃ Wire m) : W.C.Arr :=
  B.perm (g.trans (Equiv.cast (congrArg Wire (wire_eq g).symm)))

end Enc

end Conjectures.Bsd.SeedC03.Coh.Book
