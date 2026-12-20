import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.UniformPair

/-! Convert the masked correlation estimates into actual counts.
The comparison constant depends only on the rough-model height
and the one-dimensional sieve loss. -/

namespace GN06.EdgeCorrelation
open GN06.EdgeFourier GN06.ResidueMask Finset

noncomputable section

variable {I J : Finset ℤ} {f g f₁ f₂ g₁ g₂ : ℤ → ℝ} {t r : ℤ}
  {q N k M : ℕ} {L B w a b : ℝ}

def slice (I : Finset ℤ) (q : ℕ) (r : ℤ) : Finset ℤ := I.filter fun x => (q:ℤ) ∣ x-r

theorem corr_slice (I J : Finset ℤ) (f g : ℤ → ℝ) (q : ℕ) (r t : ℤ) :
    corr I J (keep q r f) g t =
    ∑ x ∈ slice (candidates I J f g t) q r, f x * g (x+t) := by
  rw [corr_candidates]
  have he : candidates I J (keep q r f) g t = slice (candidates I J f g t) q r := by
    ext x
    rw [candidates,slice,candidates,mem_filter,mem_filter,mem_filter]
    by_cases h : (q:ℤ) ∣ x-r <;> simp [keep,h]
  rw [he]
  refine sum_congr rfl fun x hx => ?_
  rw [keep,ite_eq_left (mem_filter.mp hx).2]

theorem model_bound (h₁ : ∀ x ∈ I, 0 ≤ g₁ x ∧ g₁ x ≤ B)
    (h₂ : ∀ y ∈ J, 0 ≤ g₂ y ∧ g₂ y ≤ B)
    (hs : (slice I q r).card * q ≤ 2*N) :
    corr I J (keep q r g₁) g₂ t * q ≤ 2 * N * B^2 := by
  have h : corr I J (keep q r g₁) g₂ t ≤ (slice I q r).card * B^2 := by
    rw [corr_slice]
    have sub : slice (candidates I J g₁ g₂ t) q r ⊆ slice I q r :=
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (sq_nonneg B))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hi,hj,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    rw [sq]
    exact mul_le_mul (h₁ x hi).2 (h₂ _ hj).2 (h₂ _ hj).1 ((h₁ x hi).1.trans (h₁ x hi).2)
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg B)

theorem masked_lower (hw : 0 < w)
    (h₁ : ∀ x ∈ I, f₁ x ≠ 0 → w ≤ f₁ x)
    (h₂ : ∀ y ∈ J, f₂ y ≠ 0 → w ≤ f₂ y) :
    (slice (candidates I J f₁ f₂ t) q r).card * w^2 ≤ corr I J (keep q r f₁) f₂ t := by
  rw [corr_slice, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,hj,hu,hv⟩ := mem_filter.mp (mem_filter.mp hx).1
  rw [sq]
  exact mul_le_mul (h₁ x hi hu) (h₂ _ hj hv) hw.le (hw.le.trans (h₁ x hi hu))

theorem full_upper (h₁ : ∀ x ∈ I, f₁ x ≠ 0 → w ≤ f₁ x ∧ f₁ x ≤ 3*w)
    (h₂ : ∀ y ∈ J, f₂ y ≠ 0 → w ≤ f₂ y ∧ f₂ y ≤ 3*w) (hw : 0 < w) :
    corr I J f₁ f₂ t ≤ (candidates I J f₁ f₂ t).card * (3*w)^2 := by
  rw [corr_candidates,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,hj,hu,hv⟩ := mem_filter.mp hx
  rw [sq]
  exact mul_le_mul (h₁ x hi hu).2 (h₂ _ hj hv).2 (hw.le.trans (h₂ _ hj hv).1) (by positivity)

theorem lower_from_model (hL : 0 < L) (hk : L ≤ (k:ℝ)^21)
    (hm : 2*((N:ℝ)/L) ≤ b) (he : |a-b| * (k:ℝ)^21 ≤ N) :
    (N:ℝ) ≤ a*L := by
  have h := (mul_le_mul_of_nonneg_left hk (abs_nonneg (a-b))).trans he
  have he' := (mul_le_mul_of_nonneg_right (neg_le_abs (a-b)) hL.le).trans h
  have hf := (div_le_iff₀ hL).mp (show 2*(N:ℝ)/L ≤ b by rwa [mul_div_assoc])
  linarith only [he',hf]

theorem upper_from_model (hq : q ≤ k^21) (hm : b*q ≤ 2 * N * B^2)
    (he : |a-b| * (k:ℝ)^21 ≤ N) : a*q ≤ N * (2*B^2+1) := by
  have h := (mul_le_mul_of_nonneg_left
    (show (q:ℝ) ≤ (k:ℝ)^21 by exact_mod_cast hq) (abs_nonneg (a-b))).trans he
  have he' := (mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (Nat.cast_nonneg q)).trans h
  linarith only [he',hm]

theorem proportion {n m : ℕ} (hw : 0 < w) (hL : 0 < L)
    (hN : (N:ℝ) ≤ a*L) (ht : a ≤ m*(3*w)^2) (hc : n*w^2 ≤ b)
    (hb : b*q ≤ N*(2*B^2+1)) :
    (n:ℝ)*q ≤ (m:ℝ)*(9*L*(2*B^2+1)) := by
  apply le_of_mul_le_mul_right _ (pow_pos hw 2)
  calc
    _ = n*w^2*q := by ring
    _ ≤ b*q := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg q)
    _ ≤ _ := hb
    _ ≤ m*(3*w)^2*L*(2*B^2+1) := mul_le_mul_of_nonneg_right
      (hN.trans (mul_le_mul_of_nonneg_right ht hL.le)) (by positivity)
    _ = _ := by ring

end
end GN06.EdgeCorrelation
