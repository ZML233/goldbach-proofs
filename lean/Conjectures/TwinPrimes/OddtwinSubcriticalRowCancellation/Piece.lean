import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Weight
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Truncate

namespace SubCompress
open Hat SubRectSelected EightSecondProof Finset
open scoped Classical
noncomputable section

private lemma inside_w_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    {t : ℝ} (ht : t ∈ I) : |w c t| ≤ 1 := by
  have hb := hi t ht
  exact w_bound c hc _ ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) hb.1,
    hb.2.trans (by norm_num)⟩

def coeff (c : ℝ) (I : Set ℝ) : Mark :=
  fun n {_} [_] deg S => ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ J ∈ S.powerset,
    if ((∀ x ∈ U, 1/10 ≤ (deg x : ℝ) / n) ∧ (∑ x ∈ U, (deg x : ℝ) / n) ∈ I) ∧
        Disjoint V U ∧ Disjoint J U ∧ U ∪ V ∪ J = S then
      w c (∑ x ∈ U, (deg x : ℝ) / n) * ramp (1/100) (1/100) (∑ x ∈ V, (deg x : ℝ) / n) *
        ramp (1/100) (1/100) (∑ x ∈ J, (deg x : ℝ) / n) * (-1 : ℝ) ^ (V ∩ J).card
    else 0

private lemma bound_subset_sum {ι : Type} {S : Finset ι} {g : Finset ι → ℝ} {B : ℝ}
    (h : ∀ U, |g U| ≤ B) : |∑ U ∈ S.powerset, g U| ≤ (2 : ℝ)^S.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U _ => h U).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]

lemma coeff_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) (n : ℕ)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |coeff c I n deg S| ≤ (8 : ℝ)^S.card := by
  have h8 : (8 : ℝ)^S.card = 2^S.card * (2^S.card * (2^S.card * 1)) := by
    rw [mul_one, ← mul_pow, ← mul_pow]
    norm_num
  rw [h8, coeff]
  refine bound_subset_sum fun U => bound_subset_sum fun V => bound_subset_sum fun J => ?_
  split
  next hvalid =>
    have hv := ramp_bound (1/100) (1/100) (∑ x ∈ V, (deg x : ℝ) / n) (by norm_num)
    have hj := ramp_bound (1/100) (1/100) (∑ x ∈ J, (deg x : ℝ) / n) (by norm_num)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul,
      abs_of_nonneg hv.1, abs_of_nonneg hj.1]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hv.1) hj.2).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans (inside_w_bound c hc I hi hvalid.1.2)
  next => norm_num

lemma coeff_valid (c : ℝ) (I : Set ℝ) (hi : Inside I) :
    Valid (6/25) (44/100) (coeff c I) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hi := Finset.image_injective hf
    unfold coeff
    rw [powerset_image, sum_image hi.injOn]
    refine sum_congr rfl fun U _ => ?_
    rw [sum_image hi.injOn]
    refine sum_congr rfl fun V _ => ?_
    rw [sum_image hi.injOn]
    refine sum_congr rfl fun J _ => ?_
    simp only [Function.comp_apply, sum_image hf.injOn, forall_mem_image, disjoint_image hf,
      ← image_union, image_inj hf, ← image_inter V J hf, card_image_of_injective _ hf]
  · intro n ι _ deg S hnz
    have hsum (A B : Finset ι) :
        (∑ x ∈ A ∪ B, (deg x : ℝ) / n) ≤
          (∑ x ∈ A, (deg x : ℝ) / n) + ∑ x ∈ B, (deg x : ℝ) / n := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
    by_contra hout
    apply hnz
    unfold coeff
    refine sum_eq_zero fun U hu => sum_eq_zero fun V _ => sum_eq_zero fun J _ => ?_
    split
    next hvalid =>
      obtain ⟨⟨_, hU⟩, _, _, hS⟩ := hvalid
      by_cases hV : 1/100 ≤ ∑ x ∈ V, (deg x : ℝ) / n
      · rw [ramp_zero (1/100) (1/100) _ hV, mul_zero, zero_mul, zero_mul]
      by_cases hJ : 1/100 ≤ ∑ x ∈ J, (deg x : ℝ) / n
      · rw [ramp_zero (1/100) (1/100) _ hJ, mul_zero, zero_mul]
      exfalso
      apply hout
      constructor
      · exact (hi _ hU).1.trans (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hu)
          (fun _ _ _ => by positivity))
      · rw [← hS]
        linarith only [hsum U V, hsum (U ∪ V) J, (hi _ hU).2, lt_of_not_ge hV, lt_of_not_ge hJ]
    next => rfl

private def triple (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ)
    (U V J : Finset ↥(mLabels m)) : ℝ :=
  if ((∀ x ∈ U, 1/10 ≤ (x.1.1 : ℝ) / n) ∧ mass n m U ∈ I) ∧
      Disjoint V U ∧ Disjoint J U then
    w c (mass n m U) *
      ramp (1/100) (1/100) (mass n m V) * ramp (1/100) (1/100) (mass n m J) *
      (-1 : ℝ)^(V ∩ J).card
  else 0

private lemma ite_sum_zero {α : Type} [Fintype α] (p : Prop) [Decidable p] (f : α → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma expand_coeff (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ)
    (S : Finset ↥(mLabels m)) :
    coeff c I n (fun x : ↥(mLabels m) => x.1.1) S =
      ∑ U, ∑ V, ∑ J, if U ∪ V ∪ J = S then triple c I n m U V J else 0 := by
  have hp : S.powerset = univ.filter (fun t => t ⊆ S) := by
    ext t
    simp
  simp only [coeff, hp, sum_filter, ite_sum_zero]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => sum_congr rfl fun J _ => ?_
  by_cases heq : U ∪ V ∪ J = S
  · have hu : U ⊆ S := heq ▸ subset_union_left.trans subset_union_left
    have hv : V ⊆ S := heq ▸ subset_union_right.trans subset_union_left
    have hj : J ⊆ S := heq ▸ subset_union_right
    simp only [hu, hv, hj, heq, triple, mass, and_true, ↓reduceIte] <;>
      exact if_congr Iff.rfl rfl rfl
  · simp only [heq, and_false, ↓reduceIte, ite_self]

private lemma group_by_union (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ)
    (f : Finset ↥(mLabels m) → ℝ) :
    (∑ S, coeff c I n (fun x : ↥(mLabels m) => x.1.1) S * f S) =
      ∑ U, ∑ V, ∑ J, triple c I n m U V J * f (U ∪ V ∪ J) := by
  simp_rw [expand_coeff c I n m, sum_mul]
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

lemma piece_eq (c : ℝ) (I : Set ℝ) : SubCompress.piece c I = Hat.Z (coeff c I) := by
  funext n m
  unfold Z
  rw [group_by_union c I n m]
  unfold SubCompress.piece
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : (∀ x ∈ U, 1/10 ≤ (x.1.1 : ℝ) / n) ∧ mass n m U ∈ I
  · rw [ite_eq_left hu, sq]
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

lemma clipped_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) (K : ℝ) (n : ℕ)
    (m : Multiset ℕ) :
    |Z (clip (coeff c I) K) n m| ≤ (8 : ℝ)^m.card := by
  let f (S : Finset ↥(mLabels m)) := if (8 : ℝ)^S.card ≤ K then (-1 : ℝ)^Sᶜ.card else 0
  have hf (S : Finset ↥(mLabels m)) : |f S| ≤ 1 := by
    unfold f
    split <;> simp [abs_pow]
  have hsum : Z (clip (coeff c I) K) n m =
      ∑ U, ∑ V, ∑ J, triple c I n m U V J * f (U ∪ V ∪ J) := by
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
    have hr (r t : ℝ) : |ramp r (1/100) t| ≤ 1 := by
      obtain ⟨hr0, hr1⟩ := ramp_bound r (1/100) t (by norm_num)
      rwa [abs_of_nonneg hr0]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hr _ _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hr _ _)).trans (inside_w_bound c hc I hi hv.1.2))
  · simp

lemma piece_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) (n : ℕ)
    (m : Multiset ℕ) : |SubCompress.piece c I n m| ≤ (8:ℝ)^m.card := by
  rw [SubCompress.piece_eq, ← Hat.Z_clip_eq (coeff c I) ((8:ℝ)^m.card) n m le_rfl]
  exact SubCompress.clipped_bound c hc I hi _ n m

private lemma label_ge (cut : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n) (x : ↥(mLabels m)) :
    cut ≤ (x.1.1:ℝ)/n := by
  have hx : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
  exact hm _ (Multiset.count_pos.mp (by omega))

lemma p_one (cut h gap : ℝ) (hg : 0 < gap) (hgh : gap ≤ h)
    (hh : h < cut) (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n)
    (U : Finset ↥(mLabels m)) : P h gap n m U = 1 := by
  unfold P
  rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
  · have h1 : 1 ≤ h/gap := (one_le_div hg).mpr hgh
    simp [mass, ramp, max_eq_left (hg.le.trans hgh), min_eq_left h1]
  · intro V _ hV
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hV
    have hmass : (x.1.1:ℝ)/n ≤ mass n m V :=
      single_le_sum (f := fun y : ↥(mLabels m) => (y.1.1:ℝ)/n)
        (fun _ _ => by positivity) hx
    have ht : h ≤ mass n m V := hh.le.trans ((label_ge cut n m hm x).trans hmass)
    simp [ramp, max_eq_right (sub_nonpos.mpr ht)]
  · simp

lemma piece_eq_of_min (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ)
    (hmin : ∀ j ∈ m, 1/10 ≤ (j:ℝ)/n) : SubCompress.piece c I n m = B c I n m := by
  unfold SubCompress.piece B raw
  refine sum_congr rfl fun U _ => ?_
  have hc : ∀ x ∈ U, 1/10 ≤ (x.1.1:ℝ)/n := fun x _ => label_ge _ n m hmin x
  rw [p_one (1/10) (1/100) (1/100) (by norm_num) le_rfl (by norm_num) n m hmin U,
    one_pow, mul_one]
  exact if_congr (and_iff_right hc) rfl rfl

end
end SubCompress
