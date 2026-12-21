import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat
open Finset
open scoped Classical
noncomputable section

def mark (j b : ℕ) (cut h k gap : ℝ) : Mark :=
  fun n {_} [_] deg S => ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ J ∈ S.powerset,
    if ((∀ x ∈ U, cut ≤ (deg x : ℝ) / n) ∧ (∑ x ∈ U, (deg x : ℝ) / n) ∈ box j) ∧
        Disjoint V U ∧ Disjoint J U ∧ U ∪ V ∪ J = S then
      hat j b (∑ x ∈ U, (deg x : ℝ) / n) * ramp h gap (∑ x ∈ V, (deg x : ℝ) / n) *
        ramp k gap (∑ x ∈ J, (deg x : ℝ) / n) * (-1 : ℝ) ^ (V ∩ J).card
    else 0

lemma ramp_zero (h gap t : ℝ) (ht : h ≤ t) : ramp h gap t = 0 := by
  rw [ramp, max_eq_right (sub_nonpos.mpr ht), zero_div, min_eq_right zero_le_one]

private lemma bound_subset_sum {ι : Type} {S : Finset ι} {g : Finset ι → ℝ} {B : ℝ}
    (h : ∀ U, |g U| ≤ B) : |∑ U ∈ S.powerset, g U| ≤ (2 : ℝ)^S.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U _ => h U).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]

lemma mark_bound (j b : ℕ) (cut h k gap : ℝ) (hg : 0 < gap) (n : ℕ)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |mark j b cut h k gap n deg S| ≤ (8 : ℝ)^S.card := by
  have h8 : (8 : ℝ)^S.card = 2^S.card * (2^S.card * (2^S.card * 1)) := by
    rw [mul_one, ← mul_pow, ← mul_pow]
    norm_num
  rw [h8, mark]
  refine bound_subset_sum fun U => bound_subset_sum fun V => bound_subset_sum fun J => ?_
  split
  next hvalid =>
    have hv := ramp_bound h gap (∑ x ∈ V, (deg x : ℝ) / n) hg
    have hj := ramp_bound k gap (∑ x ∈ J, (deg x : ℝ) / n) hg
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul,
      abs_of_nonneg hv.1, abs_of_nonneg hj.1]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hv.1) hj.2).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans (hat_bound j b hvalid.1.2)
  next => norm_num

lemma mark_valid (j b : ℕ) (cut h k gap : ℝ) (hh : 0 < h) (hk : 0 < k) (hg : 0 < gap) :
    Valid ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200 + h + k) (mark j b cut h k gap) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hi := Finset.image_injective hf
    unfold mark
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
    unfold mark
    refine sum_eq_zero fun U hu => sum_eq_zero fun V _ => sum_eq_zero fun J _ => ?_
    split
    next hvalid =>
      obtain ⟨⟨_, hU⟩, _, _, hS⟩ := hvalid
      by_cases hV : h ≤ ∑ x ∈ V, (deg x : ℝ) / n
      · rw [ramp_zero h gap _ hV, mul_zero, zero_mul, zero_mul]
      by_cases hJ : k ≤ ∑ x ∈ J, (deg x : ℝ) / n
      · rw [ramp_zero k gap _ hJ, mul_zero, zero_mul]
      exfalso
      apply hout
      constructor
      · exact hU.1.trans (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hu)
          (fun _ _ _ => by positivity))
      · rw [← hS]
        linarith only [hsum U V, hsum (U ∪ V) J, hU.2, lt_of_not_ge hV, lt_of_not_ge hJ]
    next => rfl

end
end Hat
