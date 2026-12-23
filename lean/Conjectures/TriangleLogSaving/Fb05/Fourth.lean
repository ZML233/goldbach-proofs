import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset
open scoped Classical

-- The change in the potential is bounded by a linear term in the rounding step.
private theorem fourth_move (r V z a : ℝ) (hV : 0 ≤ V) (ha : a^2 ≤ 1) :
    ((r + a*z)^2 + 4*V)^2 ≤ (r^2 + 4*(z^2 + V))^2 + a * (4*z*r*(r^2 + 4*V)) := by
  have hz : (a*z)^2 ≤ z^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ha
  calc
    _ ≤ (r^2 + 4*((a*z)^2 + V))^2 + a * (4*z*r*(r^2 + 4*V)) := by
      have h : 0 ≤ 2*(r*(a*z) - (a*z)^2)^2 + 13*(a*z)^4 + 24*V*(a*z)^2 := by positivity
      linear_combination h
    _ ≤ _ := by gcongr

-- One common choice works for all rows after summing the linear terms.
private theorem fourth_choice {ι : Type} (J : Finset ι) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (r V z : ι → ℝ) (hV : ∀ i, 0 ≤ V i) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      (∑ i ∈ J, ((r i + (b-p)*z i)^2 + 4*V i)^2) ≤
      ∑ i ∈ J, ((r i)^2 + 4*((z i)^2 + V i))^2 := by
  let d : ℝ := ∑ i ∈ J, 4*z i*r i*((r i)^2 + 4*V i)
  obtain ⟨b, hb, ha, hd⟩ : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ (b-p)^2 ≤ 1 ∧ (b-p)*d ≤ 0 := by
    rcases le_total 0 d with h | h
    · refine ⟨0, Or.inl rfl, ?_, mul_nonpos_of_nonpos_of_nonneg (by linarith [hp.1]) h⟩
      nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
    · refine ⟨1, Or.inr rfl, ?_, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) h⟩
      nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2), hp.1]
  refine ⟨b, hb, ?_⟩
  refine le_trans (sum_le_sum (fun i (_ : i ∈ J) =>
    fourth_move (r i) (V i) (z i) (b-p) (hV i) ha)) ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_of_nonpos_right hd

private theorem fourth_aux {ι : Type} (J : Finset ι) (U : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) (f : ι → ℕ → ℝ) (r : ι → ℝ) :
    ∃ S ⊆ U, (∑ i ∈ J, (r i + (∑ x ∈ S, f i x) - ∑ x ∈ U, p x * f i x)^4) ≤
      ∑ i ∈ J, ((r i)^2 + 4*(∑ x ∈ U, (f i x)^2))^2 := by
  induction U using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨∅, Subset.rfl, le_of_eq (sum_congr rfl ?_)⟩
    intro i _
    simp only [sum_empty, add_zero, sub_zero, mul_zero]
    ring
  | @insert x U hx ih =>
    let V := fun i => ∑ y ∈ U, (f i y)^2
    have hV : ∀ i, 0 ≤ V i := fun _ => sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨b, hb, hmove⟩ := fourth_choice J (p x) (hp x (mem_insert_self x U))
      r V (fun i => f i x) hV
    let r' := fun i => r i + (b-p x)*f i x
    obtain ⟨S, hS, h⟩ := ih (fun y hy => hp y (mem_insert_of_mem hy)) r'
    obtain ⟨T, hT, hsum⟩ : ∃ T ⊆ insert x U,
        ∀ i, (∑ y ∈ T, f i y) = b * f i x + ∑ y ∈ S, f i y := by
      rcases hb with h₀ | h₁
      · exact ⟨S, hS.trans (subset_insert _ _), fun i => by rw [h₀, zero_mul, zero_add]⟩
      · have hxS : x ∉ S := fun hxs => hx (hS hxs)
        exact ⟨insert x S, insert_subset_insert x hS, fun i => by rw [sum_insert hxS, h₁, one_mul]⟩
    refine ⟨T, hT, ?_⟩
    calc
      _ = (∑ i ∈ J, (r' i + (∑ y ∈ S, f i y) - ∑ y ∈ U, p y * f i y)^4) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [hsum, sum_insert hx]
        unfold r'
        ring
      _ ≤ _ := h.trans (hmove.trans_eq (by
        refine sum_congr rfl (fun i _ => ?_)
        rw [sum_insert hx]))

theorem round_fourth {ι : Type} (J : Finset ι) (U : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ x ∈ U, 0 ≤ p x ∧ p x ≤ 1) (f : ι → ℕ → ℝ) :
    ∃ S ⊆ U, ∀ i ∈ J, |(∑ x ∈ S, f i x) - ∑ x ∈ U, p x * f i x|^4 ≤
      16 * ∑ j ∈ J, (∑ x ∈ U, (f j x)^2)^2 := by
  obtain ⟨S, hS, h⟩ := fourth_aux J U p hp f (fun _ => 0)
  refine ⟨S, hS, fun i hi => ?_⟩
  simp only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_pow, show (4:ℝ)^2 = 16 by norm_num,
    ← mul_sum] at h
  rw [← abs_pow, abs_of_nonneg (by positivity)]
  refine le_trans ?_ h
  exact single_le_sum (f := fun j => ((∑ x ∈ S, f j x) - ∑ x ∈ U, p x * f j x)^4)
    (fun _ _ => by positivity) hi

end Band
end
