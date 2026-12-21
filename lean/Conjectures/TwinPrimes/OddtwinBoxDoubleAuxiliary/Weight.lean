import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseWeight

namespace BoxDual
open Finset
open scoped Classical
noncomputable section

def mark (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) {ι : Type} [DecidableEq ι]
    (deg : ι → ℕ) (S : Finset ι) : ℝ :=
  ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ J ∈ S.powerset,
    if ((∀ x ∈ U, dY < (deg x : ℝ) / n) ∧ (∑ x ∈ U, (deg x : ℝ) / n) ∈ Set.Ico l e) ∧
        (V.Nonempty ∧ Disjoint V U ∧ (∑ x ∈ V, (deg x : ℝ) / n) ≤ R / 2) ∧
        (J.Nonempty ∧ Disjoint J U ∧ (∑ x ∈ J, (deg x : ℝ) / n) ≤ R / 2) ∧
        U ∪ V ∪ J = S then
      ((∑ x ∈ U, (deg x : ℝ) / n) - 425/1000) * lam (∑ x ∈ V, deg x) *
        lam (∑ x ∈ J, deg x) * (-1 : ℝ)^(V ∩ J).card
    else 0

private lemma bound_subset_sum {ι : Type} {S : Finset ι} {g : Finset ι → ℝ} {B : ℝ}
    (h : ∀ U, |g U| ≤ B) : |∑ U ∈ S.powerset, g U| ≤ (2 : ℝ)^S.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U _ => h U).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]

lemma mark_bound (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ)
    (hl : 0 < l) (he : e < 1/2) (hb : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |mark l e dY R lam n deg S| ≤ (8 : ℝ)^S.card := by
  have h8 : (8 : ℝ)^S.card = 2^S.card * (2^S.card * (2^S.card * 1)) := by
    rw [mul_one, ← mul_pow, ← mul_pow]
    norm_num
  rw [h8, mark]
  refine bound_subset_sum fun U => bound_subset_sum fun V => bound_subset_sum fun J => ?_
  split
  · next h =>
      have ht := h.1.2
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, abs_mul,
        abs_of_nonneg (hb _).1, abs_of_nonneg (hb _).1]
      refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hb _).1) (hb _).2).trans ?_
      refine (mul_le_of_le_one_right (abs_nonneg _) (hb _).2).trans ?_
      rw [abs_le]
      constructor <;> linarith only [hl, he, ht.1, ht.2]
  · norm_num

lemma mark_map (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ)
    {ι η : Type} [DecidableEq ι] [DecidableEq η]
    (f : ι → η) (deg : η → ℕ) (S : Finset ι) (hf : Function.Injective f) :
    mark l e dY R lam n (deg ∘ f) S = mark l e dY R lam n deg (S.image f) := by
  have hi := Finset.image_injective hf
  unfold mark
  rw [powerset_image, sum_image hi.injOn]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_image hi.injOn]
  refine sum_congr rfl fun V _ => ?_
  rw [sum_image hi.injOn]
  refine sum_congr rfl fun J _ => ?_
  simp only [Function.comp_apply, sum_image hf.injOn, forall_mem_image, image_nonempty,
    disjoint_image hf, ← image_union, image_inj hf, ← image_inter V J hf,
    card_image_of_injective _ hf]

lemma mark_supp (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι)
    (h : mark l e dY R lam n deg S ≠ 0) :
    (∑ x ∈ S, (deg x : ℝ) / n) ∈ Set.Icc l (e + R) := by
  have hsum (A B : Finset ι) :
      (∑ x ∈ A ∪ B, (deg x : ℝ) / n) ≤
        (∑ x ∈ A, (deg x : ℝ) / n) + ∑ x ∈ B, (deg x : ℝ) / n := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  by_contra hout
  apply h
  unfold mark
  refine sum_eq_zero fun U hu => sum_eq_zero fun V _ => sum_eq_zero fun J _ => ?_
  refine if_neg fun hvalid => hout ?_
  obtain ⟨⟨_, hU⟩, ⟨_, _, hV⟩, ⟨_, _, hJ⟩, hS⟩ := hvalid
  constructor
  · exact hU.1.trans (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hu)
      (fun _ _ _ => by positivity))
  · rw [← hS]
    linarith only [hsum U V, hsum (U ∪ V) J, hU.2, hV, hJ]

end
end BoxDual
