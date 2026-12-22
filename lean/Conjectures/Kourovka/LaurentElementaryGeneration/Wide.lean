import Conjectures.Kourovka.LaurentElementaryGeneration.Remainders
import Conjectures.Kourovka.LaurentElementaryGeneration.Bounded
import Conjectures.Kourovka.LaurentElementaryGeneration.Multiplicity

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

lemma impossible (h : Bad A B) : False := by
  obtain ⟨k,P,Q,t,f,g,d⟩ := first_short h
  have hc := g.bezout t (Nat.succ_pos k) f.low (d.trans (Nat.le_succ k))
  have hm := bounded_monic (f.bounded g d) (fun _ _ => g.nonzero _) hc
    (by rw [coeff_to_lead f.low f.pos.ne']; exact f.pos)
  have y : Main k P := ⟨f.low,(coeff_to_lead f.low f.pos.ne').symm.trans hm⟩
  obtain ⟨b,W,v,e⟩ := choose_second g d (f.second_ne g d t)
  exact e.impossible y v t

lemma pure_power (n : ℕ) : Split (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Split.one
  | succ k ih =>
    rw [pow_succ']
    simpa [lin] using Split.cons (show IsCoprime (1:ℤ) 0 from ⟨1,0,by ring⟩) ih

end Reduction

open Reduction

theorem wide : Wide := by
  intro M n h
  have y : Gen lines (box (M 0 0) (M 1 0) (M 0 1) (M 1 1)) := by
    by_contra k
    apply impossible (A:=M 0 0) (B:=M 1 0)
    refine ⟨M 0 1,M 1 1,?_,k⟩
    rw [Matrix.det_fin_two,mul_comm (M 0 1) (M 1 0)] at h
    rw [h]
    exact pure_power n
  convert y using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [box]

end LaurentSteps
