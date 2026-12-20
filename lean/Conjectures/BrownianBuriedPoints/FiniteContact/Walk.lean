import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
-/

namespace Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
open Finset
noncomputable section

/-- The walk starts at a level between 0 and n. At level 0 a downward step
is reflected to 0. At level n the walk exits with probability 1/x, and
otherwise returns to n-1. On each upward step a fresh mark is obtained
with probability p. D records which levels still need their mark. -/
def delta (D : Finset ℕ) : ℝ := if D = ∅ then 1 else 0

def weight (p x : ℝ) : ℝ := (1-p) / (p*x + (1-p))
def height (p x : ℝ) : ℝ := 1 + x / (p*x + (1-p))

def belowTop (p : ℝ) (n : ℕ) (v : Finset ℕ → ℝ → ℕ → ℝ)
    (D : Finset ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  v (D.erase n) (x+1) i -
    if n ∈ D then weight p x * v (D.erase n) (height p x) i else 0

def value (p : ℝ) : ℕ → Finset ℕ → ℝ → ℕ → ℝ
  | 0, D, _, _ => delta D
  | n+1, D, x, i =>
    if i ≤ n then belowTop p n (value p n) D x i
    else delta D / x + (1 - 1/x) * belowTop p n (value p n) D x n

variable {p x : ℝ} {n i : ℕ} {D : Finset ℕ}

lemma denom_ge (hp : 0 < p) (hx : 1 ≤ x) : 1 ≤ p*x + (1-p) := by nlinarith
lemma height_ge (hp : 0 < p) (hx : 1 ≤ x) : 1 ≤ height p x := by
  have hd := denom_ge hp hx
  unfold height
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith))

lemma height_le (hp : 0 < p) (hx : 1 ≤ x) : height p x ≤ x + 1 := by
  have hd := denom_ge hp hx
  unfold height
  rw [add_comm x]
  gcongr
  exact div_le_self (by linarith) hd

lemma height_bound (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x) : height p x ≤ 1 + 1 / p := by
  have hd := denom_ge hp hx
  unfold height
  apply add_le_add_right
  rw [div_le_div_iff₀ (by linarith) hp]
  nlinarith

lemma weight_nn (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x) : 0 ≤ weight p x :=
  div_nonneg (sub_nonneg.mpr hp') (zero_le_one.trans (denom_ge hp hx))

lemma val_le (p : ℝ) (D : Finset ℕ) (x : ℝ) (hi : i ≤ n) :
    value p (n+1) D x i = belowTop p n (value p n) D x i := by
  rw [value, ite_eq_left hi]

lemma top (p : ℝ) (D : Finset ℕ) (x : ℝ) (n : ℕ) :
    value p (n+1) D x (n+1) =
      delta D / x + (1 - 1/x) * value p (n+1) D x n := by
  rw [val_le p D x (le_refl n), value, ite_eq_right (by omega : ¬ n + 1 ≤ n)]

lemma delta_erase (h : n ∉ D) : delta (D.erase n) = delta D := by
  rw [erase_eq_of_notMem h]

lemma slope (p : ℝ) (D : Finset ℕ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    2 * value p n D (1+b) n - value p n D (1+b) (n-1) =
      (1 - 1/b) * value p n D (1+b) n + delta D / b := by
  have hb' : 0 < 1 + b := by linarith
  cases n with
  | zero => simp only [value]; field_simp; ring
  | succ n =>
    rw [Nat.succ_sub_one, top]
    field_simp
    ring

lemma harmonic_equation (hp : 0 < p) (hx : 1 ≤ x) (hi : i < n) (D : Finset ℕ) :
    2 * value p n D x i = value p n D x (i-1) + (1-p) * value p n D x (i+1) +
      p * value p n (D.erase i) x (i+1) := by
  induction n generalizing x i D with
  | zero => omega
  | succ n ih =>
    have hi' : i ≤ n := by omega
    rcases hi'.eq_or_lt with he | hl
    · subst i
      have hX : 0 < x := by linarith
      have hd : 0 < p*x + (1-p) := lt_of_lt_of_le zero_lt_one (denom_ge hp hx)
      have hs := slope p (D.erase n) n hX
      rw [add_comm 1 x] at hs
      rw [top, top p (D.erase n), val_le p D x (le_refl n), val_le p D x (Nat.sub_le n 1),
        val_le p (D.erase n) x (le_refl n)]
      by_cases hm : n ∈ D
      · have hzero : delta D = 0 := by
          unfold delta
          exact ite_eq_right (ne_empty_of_mem hm)
        have hs' := slope p (D.erase n) n (div_pos hX hd)
        change 2 * value p n (D.erase n) (height p x) n -
          value p n (D.erase n) (height p x) (n-1) =
          (1 - 1 / (x / (p*x + (1-p)))) * value p n (D.erase n) (height p x) n +
          delta (D.erase n) / (x / (p*x + (1-p))) at hs'
        simp only [belowTop, hm, ↓reduceIte, notMem_erase, erase_idem, hzero]
        rw [show value p n (D.erase n) (x+1) (n-1) =
          2 * value p n (D.erase n) (x+1) n -
          ((1 - 1/x) * value p n (D.erase n) (x+1) n + delta (D.erase n) / x) by linarith only [hs]]
        rw [show value p n (D.erase n) (height p x) (n-1) =
          2 * value p n (D.erase n) (height p x) n -
          ((1 - 1 / (x / (p*x + (1-p)))) * value p n (D.erase n) (height p x) n +
          delta (D.erase n) / (x / (p*x + (1-p)))) by linarith only [hs']]
        unfold weight
        field_simp [hd.ne']
        linear_combination (p-1) * delta (D.erase n) * (mul_inv_cancel₀ hd.ne')
      · simp only [belowTop, hm, ↓reduceIte, sub_zero,
          erase_eq_of_notMem hm] at hs ⊢
        linarith only [hs]
    · have hi1 : i + 1 ≤ n := hl
      rw [val_le p D x hi', val_le p D x ((Nat.sub_le i 1).trans hi'), val_le p D x hi1,
        val_le p (D.erase i) x hi1]
      have he : n ∈ D.erase i ↔ n ∈ D := by simp [hl.ne']
      have h1 := ih (x := x+1) (by linarith) hl (D.erase n)
      have h2 := ih (height_ge hp hx) hl (D.erase n)
      simp only [belowTop, he, erase_right_comm (a := i) (b := n)]
      split <;> linarith only [h1, congrArg (fun t : ℝ => weight p x * t) h2]

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
