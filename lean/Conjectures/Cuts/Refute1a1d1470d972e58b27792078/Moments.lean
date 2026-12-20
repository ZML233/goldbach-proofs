import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Basic

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def same (a b c : Pt) : ℕ := if color a b = color a c then 1 else 0
def mono (a b c : Pt) : ℕ :=
  if color a b = color a c ∧ color a c = color b c then 1 else 0
def wedge (s : Bool) (a : Pt) : ℕ := ∑ b ∈ side s, ∑ c ∈ side s, same a b c
def other (s : Bool) (a : Pt) : ℕ := ∑ b ∈ side s, ∑ c ∈ side s, same b a c
def mass (s : Bool) (a : Pt) : ℕ := ∑ b ∈ side s, ∑ c ∈ side s, mono a b c

theorem mono_id (a b c : Pt) :
    2 * mono a b c + 1 = same a b c + same b a c + same c a b := by
  simp only [mono, same, color_sym b a, color_sym c a, color_sym c b]
  cases color a b <;> cases color a c <;> cases color b c <;> decide

theorem mass_id (s : Bool) (a : Pt) :
    2 * mass s a + N*N = wedge s a + other s a + other s a := by
  have h := sum_congr (s₁ := side s) rfl (fun b _ =>
    sum_congr (s₁ := side s) rfl (fun c _ => mono_id a b c))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, side_card] at h
  rw [show (∑ b ∈ side s, ∑ c ∈ side s, same c a b) = other s a from sum_comm] at h
  exact h

theorem row_same (s : Bool) (a b : Pt) :
    ∑ c ∈ side s, same a b c =
      if color a b = true then ((side s).filter fun c => color a c = true).card
      else N - ((side s).filter fun c => color a c = true).card := by
  have e := card_filter_add_card_filter_not (s := side s) (fun c => color a c = true)
  rw [side_card] at e
  cases h : color a b
  · simp only [Bool.false_eq_true, ite_false]
    rw [show N - ((side s).filter fun c => color a c = true).card =
        ((side s).filter fun c => ¬ color a c = true).card by omega]
    rw [card_filter]
    apply sum_congr rfl
    intro c _
    unfold same
    rw [h]
    cases color a c <;> decide
  · rw [ite_eq_left rfl, card_filter]
    apply sum_congr rfl
    intro c _
    unfold same
    rw [h]
    cases color a c <;> decide

theorem wedge_id (s : Bool) (a : Pt) :
    wedge s a = (N*N / 2) + (if flaw (label a) then 2*K*K else 0) := by
  let d := ((side s).filter fun c => color a c = true).card
  have eq : wedge s a = d*d + (N-d)*(N-d) := by
    have e := card_filter_add_card_filter_not (s := side s) (fun c => color a c = true)
    rw [side_card] at e
    have comp : ((side s).filter fun c => ¬ color a c = true).card = N-d :=
      Nat.eq_sub_of_add_eq' e
    calc
      _ = ∑ b ∈ side s, ((if color a b = true then d else 0) +
          (if ¬ color a b = true then N-d else 0)) := by
        apply sum_congr rfl
        intro b _
        rw [row_same]
        change (if color a b = true then d else N-d) = _
        by_cases hb : color a b = true
        · rw [ite_eq_left hb,ite_eq_left hb, ite_eq_right (not_not.mpr hb), Nat.add_zero]
        · rw [ite_eq_right hb,ite_eq_right hb,ite_eq_left hb,Nat.zero_add]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, comp,
          smul_eq_mul, smul_eq_mul]
  rw [eq]
  unfold d
  rw [red_card,N_eq]
  split <;> decide

theorem other_range (s : Bool) (a : Pt) :
    N * (N/2-K) ≤ other s a ∧ other s a ≤ N * (N/2+K) := by
  have h (b : Pt) :
      N/2-K ≤ ∑ c ∈ side s, same b a c ∧ ∑ c ∈ side s, same b a c ≤ N/2+K := by
    rw [row_same, red_card,N_eq]
    split_ifs <;> decide
  have lo := sum_le_sum (s := side s) (fun b _ => (h b).1)
  have hi := sum_le_sum (s := side s) (fun b _ => (h b).2)
  rw [sum_const, smul_eq_mul, side_card] at lo hi
  exact ⟨lo, hi⟩

theorem mass_range (s : Bool) (a : Pt) :
    N*N/4 - N*K ≤ mass s a ∧ mass s a ≤ N*N/4 + 2*N*K := by
  have h := mass_id s a
  rw [wedge_id] at h
  obtain ⟨lo,hi⟩ := other_range s a
  unfold K at *
  simp only [N_eq] at *
  split at h <;> omega

theorem mass_total (s : Bool) :
    2 * (∑ a ∈ side s, mass s a) + N*(N*N) =
      3 * (N*(N*N/2) + (shortfall*K)*(2*K*K)) := by
  have w : ∑ a ∈ side s, wedge s a = N*(N*N/2) + (shortfall*K)*(2*K*K) := by
    simp only [wedge_id, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, side_card,loss_count]
  have o : ∑ a ∈ side s, other s a = ∑ a ∈ side s, wedge s a := by
    unfold other wedge
    rw [sum_comm]
  have h := sum_congr (s₁ := side s) rfl (fun a _ => mass_id s a)
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, side_card,
    sum_add_distrib, sum_add_distrib, o, w] at h
  rw [h]
  ring

end
end ScarLift
