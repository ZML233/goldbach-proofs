import Conjectures.Goldbach.FctBalanced.Base

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Energy

variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])

inductive PayGP (k : Cover) : ℝ → ℝ → Prop
  | iso {w g : ℝ} {f h : ℝ → ℝ}
      (hf : Segment (Two F s) w 1 2 f) (hh : Segment (One F s) w 2 3 h)
      (hg : g ≤ amount 1 2 f + amount 2 3 h) : PayGP k w g
  | dyad {w g : ℝ} {f h : ℝ → ℝ} (hp : p.val = 2)
      (hf : Segment (Three F s) w 1 (3/2) f)
      (hh : Segment (Two F s) w (3/2) 2 h)
      (hg : g ≤ amount 1 (3/2) f + amount (3/2) 2 h) : PayGP k w g

def BGP (_k : Cover) := log 2 + log 3

def scalarGP (k : Cover) (p : Nat.Primes) := overlapGP k p.val + overlapGP k (p.val^2 : ℕ)

lemma scalar_nonnegGP (k : Cover) (p : Nat.Primes) : 0 ≤ scalarGP k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarGP overlapGP; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [DLGP,DH]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

lemma envelopeGP (hs : VExact p s c) (_hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayGP F s k w g) :
    g ≤ scalarGP k p+BGP k/2*w ∧ g ≤ scalarGP k p+RGP k*c-BGP k/2*w := by
  have hh := scalar_nonnegGP k p
  cases h with
  | iso hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_one hs (by norm_num) (by norm_num) hw hh'
    rw [BGP,R_val]
    norm_num at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | dyad hp hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_three hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh'
    rw [BGP,R_val]
    norm_num [hp,scalarGP,overlapGP,intersection,DLGP,DH] at h₁ h₂ h₃ h₄ ⊢
    rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h₁ h₂ h₃ h₄
    constructor <;> linarith

end OrderTriple.Column
end
