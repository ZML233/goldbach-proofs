import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Finset
namespace MultiCompare

def bd (S : Finset ℕ) (a : ℕ → ℂ) := ∀ i ∈ S, ‖a i‖ ≤ 1

def cut (S T : Finset ℕ) (F : ℕ → ℕ → ℂ) (B : ℝ) :=
  ∀ a b : ℕ → ℂ, bd S a → bd T b → ‖∑ i ∈ S, ∑ j ∈ T, F i j * a i * b j‖ ≤ B

lemma signed {S : Finset ℕ} {a : ℕ → ℂ} (ha : bd S a) (p : ℕ → Prop) [DecidablePred p] :
    bd S (fun i => if p i then a i else -a i) := by
  intro i hi
  dsimp only
  split <;> simpa using ha i hi

lemma mask {S : Finset ℕ} {a : ℕ → ℂ} (ha : bd S a) (p : ℕ → Prop) [DecidablePred p] :
    bd S (fun i => if p i then a i else 0) := by
  intro i hi
  dsimp only
  split
  · exact ha i hi
  · simp

lemma twice (x y z v : ℂ) (A B : ℝ) (eq : x+x=y+z+(v+v))
    (hy : ‖y‖ ≤ A) (hz : ‖z‖ ≤ A) (hv : ‖v‖ ≤ B) : ‖x‖ ≤ A+B := by
  have h := norm_add_le (y+z) (v+v)
  rw [← eq,← two_mul, norm_mul] at h
  have t : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [t] at h
  linarith [norm_add_le y z, norm_add_le v v]

set_option maxHeartbeats 1200000 in
theorem one {S T : Finset ℕ} {F : ℕ → ℕ → ℂ} {B : ℝ} (h : cut S T F B)
    (K : ℕ) (f g : ℕ → ℕ) (hf : ∀ i ∈ S, f i < 2^K) (hg : ∀ j ∈ T, g j < 2^K) :
    cut S T (fun i j => if f i ≤ g j then F i j else 0) (((K : ℝ)+1)*B) := by
  induction K generalizing f g with
  | zero =>
    intro a b ha hb
    simp only [Nat.cast_zero, zero_add, one_mul]
    convert h a b ha hb using 2
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [if_pos (show f i ≤ g j by have := hf i hi; simp at this; omega)]
  | succ k ih =>
    intro a b ha hb
    let d := 2^k
    let l := fun x : ℕ => if x < d then x else x-d
    have hl : ∀ x, x < 2^(k+1) → l x < d := by
      intro x hx
      rw [pow_succ] at hx
      change x < d*2 at hx
      unfold l
      split <;> omega
    have low := ih (fun i => l (f i)) (fun j => l (g j))
      (fun i hi => hl _ (hf i hi)) (fun j hj => hl _ (hg j hj))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine twice _ _ _ _ _ _ ?_ (low a b ha hb)
      (low _ _ (signed ha (fun i => f i < d)) (signed hb (fun j => g j < d)))
      (h _ _ (mask ha (fun i => f i < d)) (mask hb (fun j => ¬g j < d)))
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [l]
    by_cases u : f i < d <;> by_cases v : g j < d <;>
      simp only [u,v,if_true,if_false,not_true,not_false_eq_true] <;>
      split_ifs <;> first | omega | ring

end MultiCompare
