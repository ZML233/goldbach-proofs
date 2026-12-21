import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Geometric

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

open Polynomial
variable {L M N P : Multiset ℕ} {d k l : ℕ}

theorem common_leg (h : good L) (hm : good M) (hc : L.card = M.card) (he : factors L = factors M)
    (hp : 0 < L.card) : ∃ i, i ∈ L ∧ i ∈ M := by
  let S := (L + M).toFinset
  obtain ⟨l,hl⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  have hs : S.Nonempty := ⟨l,Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hl))⟩
  let i := S.max' hs
  have hi : ∀ j ∈ L + M, j ≤ i := fun j hj => le_max' S _ (Multiset.mem_toFinset.mpr hj)
  refine ⟨i,?_⟩
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp (max'_mem S hs)) with h1 | h2
  · exact ⟨h1,divisor h hm he h1 (fun j hj => hi _ (Multiset.mem_add.mpr (Or.inr hj))) hc⟩
  exact ⟨divisor hm h he.symm h2 (fun j hj => hi _ (Multiset.mem_add.mpr (Or.inl hj))) hc.symm,h2⟩

theorem factors_inj (h : good L) (hm : good M) (hc : L.card = M.card)
    (he : factors L = factors M) : L = M := by
  suffices ∀ k, ∀ A B, good A → good B → Multiset.card A = k → A.card = B.card →
      factors A = factors B → A = B from this _ L M h hm rfl hc he
  intro k
  induction k with
  | zero =>
    intro A B _ _ ha he _
    rw [Multiset.card_eq_zero.mp ha,Multiset.card_eq_zero.mp (he.symm.trans ha)]
  | succ k ih =>
    intro A B ha hb h1 h2 he
    obtain ⟨i,hA,hB⟩ := common_leg ha hb h2 he (by omega)
    have hz := row_ne (ha i hA)
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem hA
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hB
    rw [factors_cons,factors_cons] at he
    simp only [Multiset.card_cons,Nat.add_right_cancel_iff] at h1 h2
    rw [ih _ _ ha.tail hb.tail h1 h2 (mul_left_cancel₀ hz he)]

theorem recover_shift (hl : good L) (hm : good M)
    (he : u^k * factors L = u^l * factors M) : k = l ∧ factors L = factors M := by
  have cmp {i j : ℕ} {V W : Multiset ℕ} (hv : good V)
      (eq : u^i * factors V = u^j * factors W) : j ≤ i := by
    by_contra! hh
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh.le
    have hp : 0 < r := by omega
    rw [hr,pow_add,mul_assoc] at eq
    have ht := mul_left_cancel₀ (pow_ne_zero i (show u ≠ 0 from X_ne_zero)) eq
    have h0 := factors_zero hv
    rw [ht,eval_mul,eval_pow,show eval 0 u = 0 from eval_X,zero_pow hp.ne',zero_mul] at h0
    exact zero_ne_one h0
  have hh := le_antisymm (cmp hm he.symm) (cmp hl he)
  subst l
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero k (show u ≠ 0 from X_ne_zero)) he⟩

end
end TwigTree
