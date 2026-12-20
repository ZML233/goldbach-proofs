import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.PolynomialBack
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankExclusion
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedPair

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- ZeroSlots.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC.Rank

theorem no_slots {n : ℕ} {s : Fin n → Bool} (h : slots s = 0) (i : Fin n) :
    s i ≠ true := by
  intro hi
  have hp : 0 < slots s := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  exact h.not_gt hp

theorem below_one : Below 1 := by
  intro M K _ _ _ _ _ _ _ _ f h n s hs x hx
  let : Algebra M K := f.toAlgebra
  have hem : ∀ z, algebraMap M K (E z) = E (algebraMap M K z) := h.exp
  obtain ⟨P,hc,hz,hr⟩ := hx
  obtain ⟨ι,_,b,hb,_,ht⟩ := regular_selection h.laws E hem s P x hc hz hr
  have : IsEmpty ι := ⟨fun j => no_slots (Nat.lt_one_iff.mp hs) (b j) (hb j)⟩
  have htr : Algebra.trdeg M (generated M s E x) = 0 := by
    simpa only [Fintype.card_eq_zero,Nat.cast_zero,nonpos_iff_eq_zero] using ht
  have ha := trdeg_eq_zero_iff.mp htr
  have exists_coordinate (i : Fin n) : ∃ y : M, f y = x i := by
    let u : generated M s E x := ⟨x i,mem_generated M s E x i⟩
    have hu := (ha.isAlgebraic u).algHom (generated M s E x).val
    exact algebraic_range h.a h.dm h.b h.dk h.mono hu
  choose y hy using exists_coordinate
  exact ⟨y,funext hy⟩

end TarskiDC.Reg.Signed
end
end
