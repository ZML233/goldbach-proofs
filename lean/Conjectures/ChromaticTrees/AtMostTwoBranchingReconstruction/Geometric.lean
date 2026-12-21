import Mathlib
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Formula

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

open Polynomial
abbrev Uni := Polynomial ℂ
abbrev Bi := Polynomial Uni
abbrev u : Uni := Polynomial.X
abbrev Xv : Bi := Polynomial.C u
abbrev Yv : Bi := Polynomial.X
variable {L M N P : Multiset ℕ} {d k l : ℕ}

def factors (L : Multiset ℕ) : Uni := (L.map (row u)).prod
def good (L : Multiset ℕ) := ∀ i ∈ L, 0 < i

@[simp] theorem factors_cons (l : ℕ) (L : Multiset ℕ) :
    factors (l ::ₘ L) = row u l * factors L := by simp [factors]

theorem row_eval (z : ℂ) (i : ℕ) : eval z (row u i) = row z i := by
  unfold row
  rw [eval_finsetSum]
  simp [u]

theorem eval_factors (z : ℂ) (L : Multiset ℕ) :
    eval z (factors L) = (L.map (row z)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp [factors]
  | cons i L ih => rw [factors_cons,eval_mul,row_eval,ih,Multiset.map_cons,Multiset.prod_cons]

theorem row_zero (hl : 0 < l) : eval (0:ℂ) (row u l) = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [row_eval,row_succ',zero_mul,add_zero]

theorem row_ne (hl : 0 < l) : row u l ≠ 0 := by
  intro h
  have := row_zero hl
  rw [h,eval_zero] at this
  exact zero_ne_one this

theorem good.tail (h : good (l ::ₘ L)) : good L :=
  fun i hi => h _ (Multiset.mem_cons_of_mem hi)

theorem factors_zero (h : good L) : eval (0:ℂ) (factors L) = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [factors]
  | cons l L ih =>
    rw [factors_cons,eval_mul,row_zero (h l (Multiset.mem_cons_self _ _)),ih h.tail,one_mul]

theorem factors_ne (h : good L) : factors L ≠ 0 := by
  intro he
  have := factors_zero h
  rw [he,eval_zero] at this
  exact zero_ne_one this

theorem divisor {i : ℕ} (h : good L) (hm : good M) (he : factors L = factors M) (hi : i ∈ L)
    (hb : ∀ j ∈ M, j ≤ i) (hc : L.card = M.card) : i ∈ M := by
  have hp := h i hi
  by_cases hh : 1 < i
  · have hz := Complex.isPrimitiveRoot_exp i hp.ne'
    let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑i)
    have h1 : eval z (factors L) = 0 := by
      rw [eval_factors]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i,hi,hz.geom_sum_eq_zero hh⟩)
    rw [he,eval_factors,Multiset.prod_eq_zero_iff] at h1
    obtain ⟨j,hj,heq⟩ := Multiset.mem_map.mp h1
    have h2 : z^j = 1 := by
      have ht := geom_sum_mul z j
      rw [show (∑ k ∈ range j,z^k) = 0 from heq,zero_mul] at ht
      exact sub_eq_zero.mp ht.symm
    have h3 := Nat.le_of_dvd (hm j hj) (hz.dvd_of_pow_eq_one _ h2)
    exact (le_antisymm h3 (hb j hj)) ▸ hj
  obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < M.card from hc ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨i,hi⟩)
  have := hm j hj
  have := hb j hj
  rwa [show i = j by omega]

end
end TwigTree
