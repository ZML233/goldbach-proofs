import Conjectures.Goldbach.FctBalanced.Payment

/-
SPDX-License-Identifier: Apache-2.0
The four integral charts on the square, including both short directions.
-/
noncomputable section
namespace SquareProfile
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral
open scoped Matrix

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d g : ℝ}

lemma Chart.direct (h : JBound t c d) : Chart t 0 c d := by
  let A := Shape.bare !![1,0;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.inverse (ht : t ≠ 0) (h : JBound t⁻¹ c d) : Chart t 0 c d := by
  let A := Shape.bare !![0,-1;1,0] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row,ht]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h.neg

lemma Chart.right (h : JBound (t-1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.left (h : JBound (t+1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,-1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.change (h : Chart t c g d) {g' d' : ℝ} (hv : g' ≤ g) (hd : d' ≤ d) :
    Chart t c g' d' := by
  obtain ⟨A,h₁,h₂,h₃⟩ := h
  exact ⟨A,h₁,h₂,h₃.mono hv hd⟩

lemma Gain.net (h : Gain p t g) (hv : VExact p.val t 0) : Net p t g := by
  rw [Net,show padVal t = 0 from hv.log_eq,abs_zero,zero_div,add_zero]
  exact h

lemma Gain.adjust (h : Gain p t g) (hv : VExact p.val t c) :
    Net p t (g - |c|/2) := by
  rw [Net,show padVal t = c from hv.log_eq,sub_add_cancel]
  exact h

end SquareProfile
end
