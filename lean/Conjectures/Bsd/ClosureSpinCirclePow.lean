import Mathlib

open Finset
namespace CircleSums

lemma avg {K : Type*} [Field K] {n : ℕ} [NeZero n] [CharZero K] [IsAlgClosed K]
    (f : K → K) (hp : ∀ z : K, ∀ j : ℕ, f (z ^ j) = f z ^ j)
    (hf : ∀ z : K, IsPrimitiveRoot z n → IsPrimitiveRoot (f z) n) (i : ℕ) :
    ∑ a ∈ Polynomial.nthRootsFinset n (1:K), f a ^ i = if n ∣ i then (n:K) else 0 := by
  classical
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have he : Polynomial.nthRootsFinset n (1:K) = (range n).image (fun j => z ^ j) := by
    ext a
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos n),mem_image]
    simp only [mem_range]
    exact ⟨hz.eq_pow_of_pow_eq_one,by rintro ⟨j,_,rfl⟩; rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩
  rw [he,sum_image (fun x hx y hy => hz.pow_inj (mem_range.mp hx) (mem_range.mp hy))]
  simp_rw [hp,pow_right_comm (f z) _ i]
  split_ifs with h
  · simp [((hf z hz).pow_eq_one_iff_dvd i).mpr h]
  · rw [geom_sum_eq (mt ((hf z hz).pow_eq_one_iff_dvd i).mp h),pow_right_comm,
      (hf z hz).pow_eq_one,one_pow,sub_self,zero_div]

end CircleSums

theorem Conjectures.Bsd.ClosureSpinCirclePow : (by classical exact ∀ {K : Type*} [Field K] {n : ℕ} [NeZero n] [CharZero K] [IsAlgClosed K] (i : ℕ), ∑ a ∈ Polynomial.nthRootsFinset n (1 : K), a ^ i = if n ∣ i then (n : K) else 0) := by
  intro K _ n _ _ _ i
  exact CircleSums.avg (n := n) (fun z : K => z) (by intros; rfl) (fun _ h => h) i
