import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Weight

namespace Hat

open Finset EightSecondProof
open scoped Classical

noncomputable section

private def triple (j b : ℕ) (cut h k gap : ℝ) (n : ℕ) (m : Multiset ℕ)
    (U V J : Finset ↥(mLabels m)) : ℝ :=
  if ((∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ mass n m U ∈ box j) ∧
      Disjoint V U ∧ Disjoint J U then
    hat j b (mass n m U) *
      ramp h gap (mass n m V) * ramp k gap (mass n m J) *
      (-1 : ℝ)^(V ∩ J).card
  else 0

private lemma ite_sum_zero {α : Type} [Fintype α] (p : Prop) [Decidable p] (f : α → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma expand_mark (j b : ℕ) (cut h k gap : ℝ) (n : ℕ) (m : Multiset ℕ)
    (S : Finset ↥(mLabels m)) :
    mark j b cut h k gap n (fun x : ↥(mLabels m) => x.1.1) S =
      ∑ U, ∑ V, ∑ J, if U ∪ V ∪ J = S then triple j b cut h k gap n m U V J else 0 := by
  have hp : S.powerset = univ.filter (fun t => t ⊆ S) := by
    ext t
    simp
  simp only [mark, hp, sum_filter, ite_sum_zero]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => sum_congr rfl fun J _ => ?_
  by_cases heq : U ∪ V ∪ J = S
  · have hu : U ⊆ S := heq ▸ subset_union_left.trans subset_union_left
    have hv : V ⊆ S := heq ▸ subset_union_right.trans subset_union_left
    have hj : J ⊆ S := heq ▸ subset_union_right
    simp only [hu, hv, hj, heq, triple, mass, and_true, ↓reduceIte] <;>
      exact if_congr Iff.rfl rfl rfl
  · simp only [heq, and_false, ↓reduceIte, ite_self]

private lemma group_by_union (j b : ℕ) (cut h k gap : ℝ) (n : ℕ) (m : Multiset ℕ)
    (f : Finset ↥(mLabels m) → ℝ) :
    (∑ S, mark j b cut h k gap n (fun x : ↥(mLabels m) => x.1.1) S * f S) =
      ∑ U, ∑ V, ∑ J, triple j b cut h k gap n m U V J * f (U ∪ V ∪ J) := by
  simp_rw [expand_mark j b cut h k gap n m, sum_mul]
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

lemma piece_eq (j b : ℕ) (cut h k gap : ℝ) (hg : 0 < gap) (n : ℕ) (m : Multiset ℕ) :
    piece j b cut h k gap n m = Z (mark j b cut h k gap) n m := by
  clear hg
  unfold Z
  rw [group_by_union j b cut h k gap n m]
  unfold piece
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : (∀ x ∈ U, cut ≤ (x.1.1 : ℝ) / n) ∧ mass n m U ∈ box j
  · rw [ite_eq_left hu, mul_assoc]
    unfold P
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun V _ => sum_congr rfl fun J _ => ?_
    by_cases hv : Disjoint V U
    · by_cases hj : Disjoint J U
      · rw [ite_eq_left hv, ite_eq_left hj, triple, ite_eq_left ⟨hu, hv, hj⟩]
        rw [mul_assoc _ ((-1 : ℝ)^(V ∩ J).card), ← overlap_sign hv hj]
        ring
      · simp only [triple, hj, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [triple, hv, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
  · simp only [triple, hu, false_and, ↓reduceIte, zero_mul, sum_const_zero]

lemma clipped_bound (j b : ℕ) (cut h k gap : ℝ) (hg : 0 < gap) (K : ℝ) (n : ℕ)
    (m : Multiset ℕ) :
    |Z (clip (mark j b cut h k gap) K) n m| ≤ (8 : ℝ)^m.card := by
  let f (S : Finset ↥(mLabels m)) := if (8 : ℝ)^S.card ≤ K then (-1 : ℝ)^Sᶜ.card else 0
  have hf (S : Finset ↥(mLabels m)) : |f S| ≤ 1 := by
    unfold f
    split <;> simp [abs_pow]
  have hsum : Z (clip (mark j b cut h k gap) K) n m =
      ∑ U, ∑ V, ∑ J, triple j b cut h k gap n m U V J * f (U ∪ V ∪ J) := by
    rw [← group_by_union]
    unfold Z clip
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
  · rename_i hv
    have hr (r t : ℝ) : |ramp r gap t| ≤ 1 := by
      obtain ⟨hr0, hr1⟩ := ramp_bound r gap t hg
      rwa [abs_of_nonneg hr0]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hr _ _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hr _ _)).trans (hat_bound j b hv.1.2))
  · simp

end
end Hat
