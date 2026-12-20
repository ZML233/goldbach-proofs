import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.Witness

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticStructuredWitness : (∀ (m n q₁ q₂ : ℕ) (a : ℤ) (allowed : ℕ → Prop),
    0 < n → n < m → (n : ZMod m) = (a : ZMod m) ^ 4 →
    q₁ ∣ n → ¬ q₁ ^ 2 ∣ n → q₂ ∣ m - n → ¬ q₂ ^ 2 ∣ m - n →
    (∀ k, allowed k → (q₁ ∣ k → q₁ ^ 2 ∣ k) ∧ (q₂ ∣ k → q₂ ^ 2 ∣ k)) →
    QuarticWitness.IsHeilbronnWitness m a allowed) := by
  intro m n q₁ q₂ a allowed hn hnm ha hq₁ hsq₁ hq₂ hsq₂ hnorm
  have hsub : m - n < m := by omega
  have hneg : ((m - n : ℕ) : ZMod m) = -(a : ZMod m) ^ 4 := by
    rw [Nat.cast_sub (le_of_lt hnm), ZMod.natCast_self, zero_sub, ha]
  have eq_of_cast {k l : ℕ} (hk : k < m) (hl : l < m)
      (h : (k : ZMod m) = (l : ZMod m)) : k = l := by
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] using hv
  rw [QuarticWitness.isHeilbronnWitness_iff]
  intro k _ hk _ hallowed
  constructor
  · intro h
    have he := eq_of_cast hk hnm (h.trans ha.symm)
    subst k
    exact hsq₁ ((hnorm n hallowed).1 hq₁)
  · intro h
    have he := eq_of_cast hk hsub (h.trans hneg.symm)
    subst k
    exact hsq₂ ((hnorm (m - n) hallowed).2 hq₂)
