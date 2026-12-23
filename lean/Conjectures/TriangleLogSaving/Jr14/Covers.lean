import Conjectures.TriangleLogSaving.Jr14.Board

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset

def Checked (check : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → check i = true

lemma checked_range {f : ℕ → Bool} {a b : ℕ}
    (h : ∀ j : Fin (b - a), f (a + j.val) = true) : Checked f a b := by
  intro i hi hj
  have hh := h ⟨i-a,by omega⟩
  rwa [show a + (i-a) = i by omega] at hh

lemma Checked.merge {f : ℕ → Bool} {a b c : ℕ} (h : Checked f a b) (g : Checked f b c) :
    Checked f a c := by
  intro i hi hj
  rcases lt_or_ge i b with h'|h'
  · exact h i hi h'
  · exact g i h' hj

end TLS14
