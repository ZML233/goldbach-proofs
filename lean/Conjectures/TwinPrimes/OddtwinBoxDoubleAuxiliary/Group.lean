import Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary.Weight

open Finset EightSecondProof
open scoped Classical

namespace BoxDual
noncomputable section

def piece (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, dY < mWt n m x) ∧ (∑ x ∈ U, mWt n m x) ∈ Set.Ico l e then
      ((∑ x ∈ U, mWt n m x) - 425/1000) * (-1 : ℝ)^Uᶜ.card *
        (∑ V : Finset ↥(mLabels m),
          if V.Nonempty ∧ Disjoint V U ∧ (∑ x ∈ V, mWt n m x) ≤ R/2 then
            (-1 : ℝ)^V.card * lam (∑ x ∈ V, x.1.1) else 0)^2
    else 0

def clipped (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (K : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    (if (8 : ℝ)^S.card ≤ K then
      mark l e dY R lam n (fun x : ↥(mLabels m) => x.1.1) S else 0) * (-1 : ℝ)^Sᶜ.card

private def triple (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ)
    (U V J : Finset ↥(mLabels m)) : ℝ :=
  if ((∀ x ∈ U, dY < mWt n m x) ∧ (∑ x ∈ U, mWt n m x) ∈ Set.Ico l e) ∧
      (V.Nonempty ∧ Disjoint V U ∧ (∑ x ∈ V, mWt n m x) ≤ R/2) ∧
      (J.Nonempty ∧ Disjoint J U ∧ (∑ x ∈ J, mWt n m x) ≤ R/2) then
    ((∑ x ∈ U, mWt n m x) - 425/1000) * lam (∑ x ∈ V, x.1.1) *
      lam (∑ x ∈ J, x.1.1) * (-1 : ℝ)^(V ∩ J).card
  else 0

private lemma ite_sum_zero {α : Type} [Fintype α] (p : Prop) [Decidable p] (f : α → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma expand_mark (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ)
    (S : Finset ↥(mLabels m)) :
    mark l e dY R lam n (fun x : ↥(mLabels m) => x.1.1) S =
      ∑ U, ∑ V, ∑ J, if U ∪ V ∪ J = S then triple l e dY R lam n m U V J else 0 := by
  have hp : S.powerset = univ.filter (fun t => t ⊆ S) := by
    ext t
    simp
  simp only [mark, hp, sum_filter, ite_sum_zero]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => sum_congr rfl fun J _ => ?_
  by_cases heq : U ∪ V ∪ J = S
  · have hu : U ⊆ S := heq ▸ subset_union_left.trans subset_union_left
    have hv : V ⊆ S := heq ▸ subset_union_right.trans subset_union_left
    have hj : J ⊆ S := heq ▸ subset_union_right
    simp only [hu, hv, hj, heq, triple, mWt, and_true, ↓reduceIte]
    exact if_congr Iff.rfl rfl rfl
  · simp only [heq, and_false, ↓reduceIte, ite_self]

private lemma group_by_union (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ)
    (f : Finset ↥(mLabels m) → ℝ) :
    (∑ S, mark l e dY R lam n (fun x : ↥(mLabels m) => x.1.1) S * f S) =
      ∑ U, ∑ V, ∑ J, triple l e dY R lam n m U V J * f (U ∪ V ∪ J) := by
  simp_rw [expand_mark l e dY R lam n m, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private lemma overlap_sign {α : Type} [DecidableEq α] [Fintype α] {U V J : Finset α}
    (hv : Disjoint V U) (hj : Disjoint J U) :
    (-1 : ℝ)^Uᶜ.card * (-1 : ℝ)^V.card * (-1 : ℝ)^J.card =
      (-1 : ℝ)^(V ∩ J).card * (-1 : ℝ)^(U ∪ V ∪ J)ᶜ.card := by
  have hc : (U ∪ V ∪ J).card = U.card + (V ∪ J).card := by
    rw [union_assoc, card_union_of_disjoint (disjoint_union_right.mpr ⟨hv.symm, hj.symm⟩)]
  have h₁ := card_add_card_compl U
  have h₂ := card_add_card_compl (U ∪ V ∪ J)
  have h₃ := card_union_add_card_inter V J
  have hex : Uᶜ.card + V.card + J.card =
      (V ∩ J).card + (U ∪ V ∪ J)ᶜ.card + 2 * (V ∪ J).card := by omega
  rw [← pow_add, ← pow_add, hex, pow_add, pow_mul]
  norm_num [pow_add]

lemma piece_eq (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (K : ℝ) (m : Multiset ℕ)
    (h : (8 : ℝ)^m.card ≤ K) :
    piece l e dY R lam n m = clipped l e dY R lam n K m := by
  have hle (S : Finset ↥(mLabels m)) : (8 : ℝ)^S.card ≤ K := by
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) ?_).trans h
    simpa only [Fintype.card_coe, card_mLabels] using card_le_univ S
  unfold clipped
  simp only [hle, ↓reduceIte]
  rw [group_by_union l e dY R lam n m]
  unfold piece
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : (∀ x ∈ U, dY < mWt n m x) ∧ (∑ x ∈ U, mWt n m x) ∈ Set.Ico l e
  · rw [ite_eq_left hu, sq]
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun V _ => sum_congr rfl fun J _ => ?_
    by_cases hv : V.Nonempty ∧ Disjoint V U ∧ (∑ x ∈ V, mWt n m x) ≤ R/2
    · by_cases hj : J.Nonempty ∧ Disjoint J U ∧ (∑ x ∈ J, mWt n m x) ≤ R/2
      · rw [ite_eq_left hv, ite_eq_left hj, triple, ite_eq_left ⟨hu, hv, hj⟩]
        rw [mul_assoc _ ((-1 : ℝ)^(V ∩ J).card), ← overlap_sign hv.2.1 hj.2.1]
        ring
      · simp [triple, hj]
    · simp [triple, hv]
  · simp only [triple, hu, false_and, ↓reduceIte, zero_mul, sum_const_zero]

lemma clipped_bound (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (K : ℝ) (m : Multiset ℕ)
    (hl : 0 < l) (he : e < 1/2) (hb : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) :
    |clipped l e dY R lam n K m| ≤ (8 : ℝ)^m.card := by
  let f (S : Finset ↥(mLabels m)) := if (8 : ℝ)^S.card ≤ K then (-1 : ℝ)^Sᶜ.card else 0
  have hf (S : Finset ↥(mLabels m)) : |f S| ≤ 1 := by
    unfold f
    split <;> simp [abs_pow]
  have hsum : clipped l e dY R lam n K m =
      ∑ U, ∑ V, ∑ J, triple l e dY R lam n m U V J * f (U ∪ V ∪ J) := by
    rw [← group_by_union]
    unfold clipped
    exact sum_congr rfl fun S _ => by simp [f, ite_mul, mul_ite]
  have hcount : (∑ _U : Finset ↥(mLabels m), ∑ _V : Finset ↥(mLabels m),
      ∑ _J : Finset ↥(mLabels m), (1 : ℝ)) = (8 : ℝ)^m.card := by
    simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [hsum, ← hcount]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun V _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans ?_
  unfold triple
  split
  · rename_i h
    have hmass := h.1.2
    have h₀ : |(∑ x ∈ U, mWt n m x) - 425/1000| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hmass.1, hmass.2]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul]
    have hlam (j : ℕ) : |lam j| ≤ 1 := by rw [abs_of_nonneg (hb j).1]; exact (hb j).2
    exact (mul_le_of_le_one_right (by positivity) (hlam _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hlam _)).trans h₀)
  · simp

end
end BoxDual
