import Conjectures.Goldbach.FctBalanced.DyadMark

/-
SPDX-License-Identifier: Apache-2.0
Estimates at the prime two. The contact at the long direction has a
different derivative cost for the first positive cube valuation.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open OrderTriple OrderTriple.Column Spectral Jets

def score (h k : ℝ) := 0.18061*k - 0.09266*min 0 h - 0.30

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c k h d : ℝ}

lemma joint_gain (hp : p.val = 2) (ht : Chart (p:=p) t c k d)
    (hk : 0 ≤ k) (hd : d ≤ 0) (hb : 1/2+d ≤ k/2) :
    Gain p t (1/7 + 3/7*d) := by
  refine ht.dyad hp hk ?_
  have hv : d+1/2 ≤ joint (1/2) 0 k d := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [min_eq_right hd]
  linarith

lemma short_low (hp : p.val = 2) (ht : Chart (p:=p) t 0 (1/2) (1/2-5/4))
    (ht' : |padVal t| = 1/2) : Net p t (score (-3/4) (-3/2)) := by
  rw [Net,ht',score]
  apply (joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).mono
  norm_num

lemma short_high (ht : Chart (p:=p) t 0 c (c-1)) (ht' : |padVal t| = c)
    (hc : c = -1-2*h) (hh : h ≤ -3/2) : Net p t (score h (2*h)) := by
  rw [Net,ht',score,min_eq_right (by linarith)]
  by_cases hg : 6 ≤ c
  · exact (ht.short (by linarith) (by linarith)).mono (by linarith)
  by_cases he : 3 ≤ c
  · exact (ht.short3 (by linarith) (by linarith)).mono (by linarith)
  exact (ht.short2 (by linarith) (by linarith)).mono (by linarith)

lemma long_low (hp : p.val = 2)
    (ht : Chart (p:=p) t (log 2/2) (9/4) (9/4-9/4)) (hv : VExact p.val t 0) :
    Net p t (score (1/2) (9/4)) := by
  exact ((joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).net hv).mono
    (by norm_num [score])

lemma long_high (ht : Chart (p:=p) t (log 2/2) k (k-3/2))
    (hv : VExact p.val t 0) (hk : 3 ≤ k) : Net p t (score (1/2) k) := by
  rw [score,min_eq_left (by norm_num)]
  by_cases he : 9/2 ≤ k
  · exact ((ht.long (by linarith) (by linarith)).net hv).mono (by linarith)
  exact ((ht.long2 (by linarith) (by linarith)).net hv).mono (by linarith)

end SquareProfile.Dyad
end
