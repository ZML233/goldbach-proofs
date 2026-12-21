import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Reading

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

open Polynomial
variable {L M N P : Multiset ℕ} {d k l : ℕ}

def tailSum (L M : Multiset ℕ) (k : ℕ) :=
  loose Xv Yv (L + M) + spine Xv Yv k +
    (Yv * row Xv (k+1) * Xv) * (fan Xv Yv L + fan Xv Yv M)

def model (L M : Multiset ℕ) (k : ℕ) :=
  tailSum L M k + Xv^(k+2) * fan Xv Yv (L + M)

theorem model_deg (hl : 2 ≤ L.card) (hm : 2 ≤ M.card) (k : ℕ) :
    Leading (model L M k) (k+2) (L+M) := by
  refine ⟨tailSum L M k,?_,rfl⟩
  have h1 : (Yv * row Xv (k+1) * Xv).natDegree ≤ 1 := by
    rw [row_xv]
    refine natDegree_mul_le.trans ?_
    have h : (Yv * Polynomial.C (row u (k+1))).natDegree ≤ 1 := by
      refine natDegree_mul_le.trans ?_
      simp [Yv]
    simpa only [Xv,natDegree_C,add_zero] using h
  have h2 := (natDegree_add_le _ _).trans (max_le_max (fan_deg L) (fan_deg M))
  have h3 := (natDegree_add_le _ _).trans (max_le (loose_deg (L+M)) (spine_deg k))
  have h4 := natDegree_mul_le.trans (add_le_add h1 h2)
  unfold tailSum
  rw [Multiset.card_add]
  exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le_max h3 h4)) (by omega)

theorem row_xv_ne (k : ℕ) : row Xv (k+1) ≠ 0 := by
  rw [row_xv]
  exact Polynomial.C_ne_zero.mpr (row_ne (by omega))

theorem separate (hL : good L) (hM : good M) (hN : good N) (hP : good P)
    (hl : 2 ≤ L.card) (hm : 2 ≤ M.card) (hn : 2 ≤ N.card) (hp : 2 ≤ P.card)
    (he : model L M k = model N P l) :
    k = l ∧ ((L = N ∧ M = P) ∨ (L = P ∧ M = N)) := by
  have h0 := model_deg hl hm k
  rw [he] at h0
  obtain ⟨h1,h2⟩ := h0.read (model_deg hn hp l) (hL.join hM) (hN.join hP)
  have h3 : k = l := by omega
  subst l
  rw [model,model,tailSum,tailSum,h2] at he
  have hx : Xv ≠ 0 := Polynomial.C_ne_zero.mpr X_ne_zero
  have hy : Yv ≠ 0 := X_ne_zero
  have h4 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hy (row_xv_ne k)) hx)
    (add_left_cancel (add_right_cancel he))
  have h5 := congrArg (fan Xv Yv) h2
  simp only [fan,Multiset.map_add,Multiset.prod_add] at h5
  change fan Xv Yv L * fan Xv Yv M = fan Xv Yv N * fan Xv Yv P at h5
  have h6 : (fan Xv Yv L - fan Xv Yv N) * (fan Xv Yv L - fan Xv Yv P) = 0 := by
    linear_combination fan Xv Yv L * h4 - h5
  refine ⟨rfl,?_⟩
  rcases mul_eq_zero.mp h6 with h|h
  · have e := fan_inj hL hN (by omega) (by omega) (sub_eq_zero.mp h)
    subst N
    exact Or.inl ⟨rfl,add_left_cancel h2⟩
  have e := fan_inj hL hP (by omega) (by omega) (sub_eq_zero.mp h)
  subst P
  rw [add_comm N] at h2
  exact Or.inr ⟨rfl,add_left_cancel h2⟩

end
end TwigTree
