import Mathlib

open Finset

namespace FixedSample
lemma spread {α : Type} [DecidableEq α] {a : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (T U : Finset α) (ht : T ⊆ U) (d : ℕ) (hd : (d:ℝ) ≤ a * U.card) :
    (((U.powersetCard d).filter (T ⊆ ·)).card : ℝ) ≤ a^T.card * (U.card.choose d : ℝ) := by
  induction T using Finset.induction_on generalizing U d with
  | empty => simp [card_powersetCard]
  | @insert x T hx ih =>
    have hxu := ht (mem_insert_self x T)
    have hs := insert_subset_iff.mp ht
    have hr : T ⊆ U.erase x := fun i hi =>
      mem_erase.mpr ⟨fun e => hx (e ▸ hi), hs.2 hi⟩
    cases d with
    | zero =>
      rw [powersetCard_zero,filter_eq_empty_iff.mpr (by intro V hv; rw [mem_singleton.mp hv]; simp)]
      simp [ha.le, pow_nonneg]
    | succ d =>
      have hc : U.card = (U.erase x).card + 1 := (card_erase_add_one hxu).symm
      have hd' : (d:ℝ) ≤ a * (U.erase x).card := by
        rw [hc] at hd
        push_cast at hd
        linarith
      have hsub : ((U.powersetCard (d+1)).filter (insert x T ⊆ ·)).card ≤
          (((U.erase x).powersetCard d).filter (T ⊆ ·)).card := by
        apply card_le_card_of_injOn (fun V => V.erase x)
        · intro V hv
          obtain ⟨h1,h2⟩ := mem_filter.mp hv
          obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
          obtain ⟨h5,h6⟩ := insert_subset_iff.mp h2
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ h3,?_⟩,?_⟩
          · rw [card_erase_of_mem h5,h4,Nat.add_sub_cancel]
          exact fun i hi => mem_erase.mpr ⟨fun e => hx (e ▸ hi),h6 hi⟩
        intro V hv W hw he
        have hV : x ∈ V := (mem_filter.mp hv).2 (mem_insert_self ..)
        have hW : x ∈ W := (mem_filter.mp hw).2 (mem_insert_self ..)
        exact (insert_erase hV).symm.trans ((congrArg (insert x) he).trans (insert_erase hW))
      have hchoose : (((U.erase x).card.choose d):ℝ) ≤ a * (U.card.choose (d+1):ℝ) := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < U.card by exact_mod_cast card_pos.mpr ⟨x,hxu⟩)
        have he : (U.card:ℝ) * ((U.erase x).card.choose d:ℝ) =
            (U.card.choose (d+1):ℝ) * ((d+1:ℕ):ℝ) := by
          exact_mod_cast (by rw [hc,Nat.add_one_mul_choose_eq] :
            U.card * (U.erase x).card.choose d = U.card.choose (d+1) * (d+1))
        rw [he]
        exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (U.card.choose (d+1):ℝ))).trans_eq
          (by ring)
      refine le_trans (Nat.cast_le.mpr hsub) ((ih _ hr d hd').trans ?_)
      rw [card_insert_of_notMem hx,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left hchoose (by positivity)
end FixedSample

theorem Conjectures.ArxivProblems.CoverSpreadpadding : (∀ (k m : ℕ) (a : ℝ), k ≤ m → 0 < a → k ≤ a*m →
∀ T : Finset (Fin m), ∀ d ≤ k,
let C := (Finset.univ : Finset (Fin m)).powersetCard d
((C.filter (fun X => T ⊆ X)).card : ℝ) ≤ a^T.card * C.card) := by
  intro k m a _ ha hk T d hd C
  by_cases hu : a ≤ 1
  · have h := FixedSample.spread ha hu T univ (subset_univ _) d
    rw [show C.card = m.choose d by simp [C,card_powersetCard]]
    rw [card_univ,Fintype.card_fin] at h
    apply h
    simpa using (Nat.cast_le.mpr hd).trans hk
  exact le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_of_not_ge hu)))
