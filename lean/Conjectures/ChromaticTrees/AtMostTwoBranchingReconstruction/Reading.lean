import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.GeometricUnique
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Leading

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

open Polynomial
variable {L M N P : Multiset ℕ} {d k l : ℕ}

/-- The largest cut is obtained by truncating every leg simultaneously. -/
def Leading (p : Bi) (k : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ q : Bi, q.natDegree < L.card ∧ p = q + Xv^k * fan Xv Yv L

theorem Leading.coeff {p : Bi} (hp : Leading p k L) :
    p.coeff L.card = u^k * factors L := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt hq,zero_add,
    show Xv^k = Polynomial.C (u^k) by simp [Xv],coeff_C_mul,fan_top]

theorem Leading.bound {p : Bi} (hp : Leading p k L) : p.natDegree ≤ L.card := by
  obtain ⟨q,hq,rfl⟩ := hp
  refine (natDegree_add_le _ _).trans (max_le hq.le (natDegree_mul_le.trans ?_))
  rw [show Xv^k = Polynomial.C (u^k) by simp [Xv],natDegree_C,zero_add]
  exact fan_deg _

theorem Leading.read {p : Bi} (hp : Leading p k L) (hq : Leading p l M)
    (h : good L) (hm : good M) : k = l ∧ L = M := by
  have hb {P : Multiset ℕ} {t : ℕ} (hP : Leading p t P) (h' : good P) :
      p.natDegree = P.card := by
    refine le_antisymm hP.bound (le_of_not_gt ?_)
    intro e
    have he := coeff_eq_zero_of_natDegree_lt e
    rw [hP.coeff] at he
    exact mul_ne_zero (pow_ne_zero t (show u ≠ 0 from X_ne_zero)) (factors_ne h') he
  have hc := (hb hp h).symm.trans (hb hq hm)
  have eq := hp.coeff
  rw [hc,hq.coeff] at eq
  obtain ⟨h1,h2⟩ := recover_shift h hm eq.symm
  exact ⟨h1,factors_inj h hm hc h2⟩

theorem fan_inj (hl : good L) (hm : good M) (hp : 0 < L.card) (hq : 0 < M.card)
    (he : fan Xv Yv L = fan Xv Yv M) : L = M := by
  have hu (A : Multiset ℕ) (ha : 0 < A.card) : Leading (fan Xv Yv A) 0 A :=
    ⟨0,by simpa using ha,by simp⟩
  have h1 := hu L hp
  rw [he] at h1
  exact (h1.read (hu _ hq) hl hm).2

theorem good.join (hl : good L) (hm : good M) : good (L+M) := by
  intro i hi
  exact (Multiset.mem_add.mp hi).elim (hl i) (hm i)

theorem one_leading (L : Multiset ℕ) (h : 3 ≤ L.card) :
    Leading (Xv * fan Xv Yv L + loose Xv Yv L) 1 L :=
  ⟨loose Xv Yv L,(loose_deg _).trans_lt (show 2 < L.card by omega),by rw [pow_one,add_comm]⟩

end
end TwigTree
