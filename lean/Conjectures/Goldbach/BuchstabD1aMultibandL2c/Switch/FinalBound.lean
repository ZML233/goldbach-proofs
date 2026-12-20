import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Start
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Tail

/- SPDX-License-Identifier: Apache-2.0
Sum the disjoint odd ranks. The first and third budgets change together
on the central interval.
-/
open MeasureTheory Finset
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Star

private theorem split_stops {Fs : Finset (Finset ℕ)} {f : Finset ℕ → ℝ}
    (ho : ∀ s ∈ Fs, Odd s.card) :
    (∑ s ∈ Fs, f s) = (∑ s ∈ Fs with s.card = 1, f s) +
      (∑ s ∈ Fs with s.card = 3, f s) + (∑ s ∈ Fs with s.card = 5, f s) +
      (∑ s ∈ Fs with s.card = 7, f s) + (∑ s ∈ Fs with 9 ≤ s.card, f s) := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨k,hk⟩ := ho s hs
  have he : s.card = 1 ∨ s.card = 3 ∨ s.card = 5 ∨ s.card = 7 ∨ 9 ≤ s.card := by omega
  rcases he with h|h|h|h|h
  · norm_num [h]
  · norm_num [h]
  · norm_num [h]
  · norm_num [h]
  · simp [h,show s.card ≠ 1 by omega,show s.card ≠ 3 by omega,
      show s.card ≠ 5 by omega,show s.card ≠ 7 by omega]

private theorem pull_price {a b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal b) : a ≤ b :=
  (ENNReal.ofReal_le_ofReal_iff hb).mp h

theorem finish
    (h3 : ∀ {ν : ℝ}, 0.0699 ≤ ν → ν ≤ 0.33334 →
      ((3+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 3) ≤
        ENNReal.ofReal (if middle ν then 0.00455 else 0.0415))
    (h5 : ∀ {ν : ℝ}, 0.0699 ≤ ν → ν ≤ 0.33334 →
      ((5+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 5) ≤
        ENNReal.ofReal (if middle ν then 0.003 else 0.009))
    (h7 : ∀ {ν : ℝ}, 0.0699 ≤ ν → ν ≤ 0.33334 →
      ((7+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 7) ≤
        ENNReal.ofReal 0.0147) : Certificate := by
  intro ν hν hν' P Fs x w f hm hs
  have hs' (g : Finset ℕ → Prop) [DecidablePred g] :
      ∀ s ∈ Fs.filter g, Bad ν P x w f s :=
    fun s h => hs s (mem_filter.mp h).1
  have h₁ := one_budget _ hm.nn hm.cap hm.moment (hs' (fun s => s.card = 1))
    (fun s h => (mem_filter.mp h).2)
  have he (m : ℕ) := Pyramid.rank_bound _ hm (hs' (fun s => s.card = m))
    (fun s h => (mem_filter.mp h).2)
  have h₃ := pull_price (b := if middle ν then 0.00455 else 0.0415)
    (by split <;> norm_num) ((he 3).trans (h3 hν hν'))
  have h₅ := pull_price (b := if middle ν then 0.003 else 0.009)
    (by split <;> norm_num) ((he 5).trans (h5 hν hν'))
  have h₇ := pull_price (b := 0.0147) (by norm_num) ((he 7).trans (h7 hν hν'))
  have h₉ := tail_bound_strong hm (hs' (fun s => 9 ≤ s.card))
    (fun s h => (mem_filter.mp h).2)
  rw [split_stops (fun s h => (hs s h).odd)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₃) h₅) h₇) h₉).trans ?_
  by_cases hc : middle ν <;> norm_num [oneBudget,hc]

end EXBrick.SW613.Star
end

