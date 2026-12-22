import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open Polynomial Finset in
lemma spin23 : (by classical exact ∀ {K : Type*} [Field K] {n : ℕ} [NeZero n] [CharZero K] [IsAlgClosed K]
    (i : ℕ), ∑ a ∈ Polynomial.nthRootsFinset n (1 : K), a ^ i = if n ∣ i then (n : K) else 0) := by
  classical
  intro K _ n _ _ _ i
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hp := NeZero.pos n
  by_cases h : n ∣ i
  · rw [ite_eq_left h]
    obtain ⟨l,rfl⟩ := h
    have he (a : K) (ha : a ∈ nthRootsFinset n (1:K)) : a^(n*l) = 1 := by
      rw [pow_mul, (mem_nthRootsFinset hp _).mp ha,one_pow]
    rw [sum_congr rfl he,sum_const,hu.card_nthRootsFinset,nsmul_eq_mul,mul_one]
  · rw [ite_eq_right h]
    have hn : u^i ≠ 1 := fun he => h (hu.dvd_of_pow_eq_one i he)
    let S := nthRootsFinset n (1 : K)
    have hi : Set.InjOn (fun a : K => u*a) S := by
      intro a _ b _ he
      exact mul_left_cancel₀ (hu.isUnit (NeZero.ne n)).ne_zero he
    have hs : S.image (fun a => u*a) = S := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hi).symm.le
      intro a ha
      apply (mem_nthRootsFinset hp _).mpr
      rw [mul_pow,hu.pow_eq_one,(mem_nthRootsFinset hp _).mp ha,one_mul]
    have he : u^i * (∑ a ∈ S, a^i) = ∑ a ∈ S, a^i := by
      rw [mul_sum]
      simp only [← mul_pow]
      exact (sum_image (f := fun a : K => a^i) hi).symm.trans (by rw [hs])
    exact (mul_eq_zero.mp (show (u^i-1)*(∑ a ∈ S, a^i) = 0 by
      rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)

open Polynomial Finset in
theorem Conjectures.Bsd.ClosureSpinSumResolution : (by classical exact ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} [NeZero n] [CharZero K] [IsAlgClosed K] (T : Module.End K V), ∑ a ∈ Polynomial.nthRootsFinset n (1 : K), (n : K)⁻¹ • (∑ i ∈ Finset.range n, (a⁻¹) ^ i • T ^ i) = 1) := by
  classical
  intro K V _ _ _ n _ _ _ T
  let S := nthRootsFinset n (1:K)
  have hp := NeZero.pos n
  have hi : Set.InjOn (fun a : K => a⁻¹) S := inv_injective.injOn
  have hs : S.image (fun a => a⁻¹) = S := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hi).symm.le
    intro a ha
    apply (mem_nthRootsFinset hp _).mpr
    rw [inv_pow,(mem_nthRootsFinset hp _).mp ha,inv_one]
  have he (i : ℕ) : (∑ a ∈ S, (a⁻¹)^i) = if n ∣ i then (n:K) else 0 := by
    rw [← sum_image (f := fun a : K => a^i) hi,hs]
    exact spin23 i
  rw [← Finset.smul_sum,Finset.sum_comm]
  change (n : K)⁻¹ • (∑ i ∈ range n, ∑ a ∈ S, (a⁻¹) ^ i • T ^ i) = 1
  simp only [← Finset.sum_smul, he]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [smul_smul, hp.ne']
  · intro i hi hz
    have h := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) (mem_range.mp hi)
    simp [h]
