import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Moments
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Pairs

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def bit (i j : Cls) : ℕ := if i = j then 1 else 0
def tripleWeight (i j k : Cls) : ℕ :=
  if ({i,j,k} : Finset Cls) = {0,1,2} then 1 else 0
def corr (a b c : Pt) : ℕ := tripleWeight (cls a) (cls b) (cls c)
def correction (s : Bool) (a : Pt) : ℕ := ∑ b ∈ side s, ∑ c ∈ side s, corr a b c
def W : ℕ := 3600*K

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem weight_formula : ∀ i j k : Cls, tripleWeight i j k =
    bit i 0*(bit j 1*bit k 2 + bit j 2*bit k 1) +
    bit i 1*(bit j 0*bit k 2 + bit j 2*bit k 0) +
    bit i 2*(bit j 0*bit k 1 + bit j 1*bit k 0) := by decide +kernel

theorem bit_count (s : Bool) (i : Cls) :
    ∑ a ∈ side s, bit (cls a) i = size i * K := by
  rw [← class_card,card_filter]
  rfl

theorem correction_eq (s : Bool) (a : Pt) :
    correction s a = (bit (cls a) 0 + bit (cls a) 1 + bit (cls a) 2)*(2*W*W) := by
  have h0 : size 0 * K = W := rfl
  have h1 : size 1 * K = W := rfl
  have h2 : size 2 * K = W := rfl
  unfold correction corr
  simp only [weight_formula, sum_add_distrib, ← mul_sum, ← sum_mul, bit_count, h0,h1,h2]
  ring

theorem correction_range (s : Bool) (a : Pt) : correction s a ≤ 2*W*W := by
  rw [correction_eq]
  have h : ∀ i : Cls, bit i 0 + bit i 1 + bit i 2 ≤ 1 := by decide +kernel
  exact (Nat.mul_le_mul_right _ (h (cls a))).trans (one_mul _).le

theorem correction_total (s : Bool) :
    (∑ a ∈ side s, correction s a) = (W+W+W)*(2*W*W) := by
  simp only [correction_eq, ← sum_mul, sum_add_distrib, bit_count]
  rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem special_color :
    ∀ i j k : Cls, ({i,j,k} : Finset Cls) = {0,1,2} →
      colors i j = [true] ∧ colors i k = [true] ∧ colors j k = [true] := by decide +kernel

theorem corr_special (a b c : Pt) :
    special cls {a,b,c} ↔ ({cls a,cls b,cls c} : Finset Cls) = {0,1,2} := by
  simp only [special, image_insert, image_singleton]

theorem corr_le (a b c : Pt) : corr a b c ≤ mono a b c := by
  unfold corr tripleWeight
  split
  · rename_i h
    obtain ⟨ab,ac,bc⟩ := special_color _ _ _ h
    have x := color_valid a b
    have y := color_valid a c
    have z := color_valid b c
    rw [ab,List.mem_singleton] at x
    rw [ac,List.mem_singleton] at y
    rw [bc,List.mem_singleton] at z
    simp [mono,x,y,z]
  · exact Nat.zero_le _

theorem mono_exact (a b c : Pt) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    atom a b c + corr a b c = mono a b c := by
  have h3 : ({a,b,c} : Bl).card = 3 := by simp [hab,hac,hbc]
  have le := corr_le a b c
  unfold atom
  simp only [C_mem,h3,true_and,mixed3 color color_sym a b c hab hac hbc,
    corr_special]
  unfold corr tripleWeight mono at *
  by_cases h : ({cls a,cls b,cls c} : Finset Cls) = {0,1,2}
  · rw [ite_eq_left h] at le
    simp only [h,or_true,not_true_eq_false,ite_false,ite_true,zero_add]
    split at le
    · exact (ite_eq_left (by assumption)).symm
    · omega
  · simp only [h,or_false,ite_false,add_zero]
    cases color a b <;> cases color a c <;> cases color b c <;> decide

def err (a b c : Pt) : ℕ :=
  (if a = b then 1 else 0) + (if a = c then 1 else 0) + (if b = c then 1 else 0)

theorem mono_le (a b c : Pt) :
    atom a b c + corr a b c ≤ mono a b c ∧
    mono a b c ≤ atom a b c + corr a b c + err a b c := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [mono_exact a b c h.1 h.2.1 h.2.2]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  have n : ({a,b,c} : Bl) ∉ C := fun he => h (triple_ne he)
  rw [atom,ite_eq_right n,zero_add]
  refine ⟨corr_le _ _ _, ?_⟩
  have h1 : mono a b c ≤ 1 := by unfold mono; split <;> decide
  have h2 : 1 ≤ err a b c := by
    unfold err
    split_ifs <;> first | decide | exact False.elim (h ⟨by assumption,by assumption,by assumption⟩)
  omega

theorem err_le (s : Bool) (a : Pt) :
    (∑ b ∈ side s, ∑ c ∈ side s, err a b c) ≤ 3*N := by
  unfold err
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, side_card]
  simp only [← mul_sum, sum_ite_eq]
  have e : ∑ b ∈ side s, (if b ∈ side s then 1 else 0 : ℕ) = N := by
    rw [sum_congr rfl (fun b hb => ite_eq_left (α := ℕ) (t := 1) (e := 0) hb),
      sum_const, smul_eq_mul, side_card, mul_one]
  rw [e]
  split <;> omega

theorem link_mass (s : Bool) (a : Pt) :
    2*(link (side s) a).card + correction s a ≤ mass s a ∧
    mass s a ≤ 2*(link (side s) a).card + correction s a + 3*N := by
  have lo := sum_le_sum (s := side s) fun b _ =>
    sum_le_sum (s := side s) fun c _ => (mono_le a b c).1
  have hi := sum_le_sum (s := side s) fun b _ =>
    sum_le_sum (s := side s) fun c _ => (mono_le a b c).2
  simp only [sum_add_distrib] at lo hi
  rw [link_count]
  exact ⟨lo,hi.trans (Nat.add_le_add_left (err_le s a) _)⟩

end
end ScarLift
