import Conjectures.TriangleLogSaving.J12.Columns
import Conjectures.TriangleLogSaving.J12.Recovery
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace J12
open Finset
open scoped Classical

private theorem encoded_family (D S : Finset ℕ) (cols : Finset ℕ → Finset ℕ)
    (realize : ∀ U ⊆ D, Even (U ∩ S).card →
      ∃ V ⊆ Finset.range 170, cols V = U ∨ cols V = D \ U)
    (K : Finset (Finset ℕ)) (hK : ∀ U ∈ K, U ⊆ D ∧ Even (U ∩ S).card)
    (hn : K.card ≤ 173) :
    ∃ H : Finset (Finset ℕ), H ⊆ (Finset.range 170).powerset ∧ H.card ≤ 173 ∧
      ∀ w v : ℕ → ℝ, (∀ V ∈ H,
        (∑ x ∈ D, if x ∈ cols V then -w x else w x)^2 =
        (∑ x ∈ D, if x ∈ cols V then -v x else v x)^2) →
        ∀ U ∈ K, (∑ x ∈ D, if x ∈ U then -w x else w x)^2 =
                   (∑ x ∈ D, if x ∈ U then -v x else v x)^2 := by
  have hr (U : ↥K) := realize U.val (hK U.val U.property).1 (hK U.val U.property).2
  choose f hf he using hr
  refine ⟨K.attach.image f, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨U, _, rfl⟩ := mem_image.mp hV
    exact mem_powerset.mpr (hf U)
  · exact card_image_le.trans (by simpa only [card_attach] using hn)
  · intro w v hv U hU
    let u : ↥K := ⟨U, hU⟩
    have h := hv _ (mem_image_of_mem f (mem_attach K u))
    have hx : cols (f u) = U ∨ cols (f u) = D \ U := he u
    rcases hx with h0 | h0
    · rw [h0] at h
      exact h
    · have flip (g : ℕ → ℝ) :
          (∑ x ∈ D, if x ∈ D \ U then -g x else g x) =
          -(∑ x ∈ D, if x ∈ U then -g x else g x) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro x hx
        by_cases e : x ∈ U <;> simp [hx, e]
      rw [h0, flip w, flip v, neg_sq, neg_sq] at h
      exact h

end J12

open J12

theorem Conjectures.TriangleLogSaving.J12 : (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 170 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
let Q := rows 16814
let C := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
∃ H : Finset (Finset ℕ), H ⊆ (Finset.range 170).powerset ∧
  H.card ≤ 173 ∧ recovers Q C H) := by
  classical
  obtain ⟨f,hf⟩ := exists_indexing SS ssCard
  obtain ⟨H,hH,hn,hrec⟩ := encoded_family QQ SS C (span basis) (masks QQ SS f)
    (fun _ h => masks_valid sub hf h) (masks_card f qcard_eq ssCard sub)
  refine ⟨H, hH, hn, ?_⟩
  intro w v hw hv hr
  have all := hrec w v hr
  exact works qcard_eq ssCard sub hf hw hv
    (fun x hx => all _ (single_mem f hx))
    (fun r hr' j hj => all _ (edge_mem QQ SS f hr' hj))
    (all _ (block_mem QQ SS f (Or.inl rfl)))
    (all _ (block_mem QQ SS f (Or.inr rfl)))
