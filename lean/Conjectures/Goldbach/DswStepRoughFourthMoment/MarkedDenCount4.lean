import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- MarkedDenCount4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem window_residue_ne (M W U : K[X]) (hw : W≠0) (hm : W.natDegree<M.natDegree) : W+M*U≠0 := by
  intro h
  by_cases hz : U=0
  · exact hw (by simpa [hz] using h)
  have hn : M≠0 := by rintro rfl; simp at hm
  have he : W=-(M*U) := eq_neg_of_add_eq_zero_left h
  have hg := congrArg natDegree he
  rw [natDegree_neg,natDegree_mul hn hz] at hg; omega



theorem marked_count (M W U : K[X]) (T As : Finset K[X]) (c k L : ℕ) (hk : 0<k)
    (hw : W≠0) (hm : W.natDegree<M.natDegree)
    (hd : ∀ S ∈ T, (W+M*(S-U)).natDegree ≤ L)
    (hs : ∀ C ∈ As, C ∈ Mi.M K c ∧ ∃ S∈T,C ∣ W+M*(S-U)) :
    As.card ≤ T.card*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  classical
  let A := fun S : K[X] => (Mi.M K c).filter fun C => C ∣ W+M*(S-U)
  have hsub : As ⊆ T.biUnion A := by
    intro C hc; obtain ⟨hC,S,hS,hdiv⟩ := hs C hc
    exact mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hC,hdiv⟩⟩
  calc As.card ≤ (T.biUnion A).card := card_le_card hsub
       _ ≤ ∑ S ∈ T, (A S).card := card_biUnion_le
       _ ≤ ∑ _S ∈ T, ((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
         apply sum_le_sum
         intro S hS
         have v := DSWWeak.monic_divisor_count (W+M*(S-U)) (window_residue_ne M W (S-U) hw hm) c k hk
         exact v.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (hd S hS)) _)
           (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hd S hS))))
       _ = _ := by simp
end
end Score4DSW
end
