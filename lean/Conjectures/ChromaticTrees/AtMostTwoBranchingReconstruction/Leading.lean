import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Geometric

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

open Polynomial
variable {L M N P : Multiset ℕ} {d k l : ℕ}

theorem row_xv (k : ℕ) : row Xv k = Polynomial.C (row u k) := by
  simp [row,Xv]

theorem leg_lin (k : ℕ) : leg Xv Yv k = Polynomial.C (u^k) + Yv * Polynomial.C (row u k) := by
  rw [leg,row_xv,map_pow]

theorem leg_deg (k : ℕ) : (leg Xv Yv k).natDegree ≤ 1 := by
  rw [leg_lin]
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
  · simp
  simp [Yv]

theorem fan_deg (L : Multiset ℕ) : (fan Xv Yv L).natDegree ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [fan]
  | cons l L ih =>
    rw [fan,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    exact natDegree_mul_le.trans (by have := leg_deg l;unfold fan at ih;omega)

theorem fan_top (L : Multiset ℕ) : (fan Xv Yv L).coeff L.card = factors L := by
  induction L using Multiset.induction_on with
  | empty => simp [fan,factors]
  | cons l L ih =>
    have e : fan Xv Yv (l ::ₘ L) = leg Xv Yv l * fan Xv Yv L := by simp [fan]
    rw [e,Multiset.card_cons,leg_lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (show (fan Xv Yv L).natDegree < L.card+1 from
          Nat.lt_succ_of_le (fan_deg L)),mul_zero,zero_add]
    rw [show Yv = Polynomial.X from rfl,coeff_X_mul,coeff_C_mul,ih,factors_cons]

theorem rest_deg (k : ℕ) : (rest Xv Yv k).natDegree ≤ 2 := by
  induction k with
  | zero => simp [rest]
  | succ k ih =>
    rw [rest]
    apply (natDegree_add_le _ _).trans (max_le ih ?_)
    have he : (leg Xv Yv (k+1) - Yv).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (leg_deg _) natDegree_X_le)
    exact natDegree_mul_le.trans (add_le_add natDegree_X_le he)

theorem loose_deg (L : Multiset ℕ) : (loose Xv Yv L).natDegree ≤ 2 := by
  induction L using Multiset.induction_on with
  | empty => simp [loose]
  | cons l L ih =>
    rw [loose,Multiset.map_cons,Multiset.sum_cons]
    exact (natDegree_add_le _ _).trans (max_le (rest_deg _) ih)

theorem spine_deg (k : ℕ) : (spine Xv Yv k).natDegree ≤ 2 := by
  induction k with
  | zero => simp [spine]
  | succ k ih =>
    rw [spine,row_xv]
    apply (natDegree_add_le _ _).trans (max_le ih ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    refine natDegree_mul_le.trans ?_
    simp [Xv,Yv]

end
end TwigTree
