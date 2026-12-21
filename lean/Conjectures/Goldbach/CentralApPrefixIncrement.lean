import Mathlib

namespace Round32PrefixIncrement
noncomputable section
open Finset

/-- Reindex the central integer positions `p=L+j+1` as the AP interval `(L,t]`. -/
theorem central_index_sum_reindex {N L k i : ℕ} (hbound : L + i + 1 ≤ N) :
    (∑ j ∈ range (i+1),
      if k ∣ N - (L + j + 1) then
        (if (L + j + 1).Prime then Real.log ((L + j + 1 : ℕ) : ℝ) else 0) else 0) =
      ∑ p ∈ (Ioc L (L + i + 1)).filter (fun p => p % k = N % k),
        (if p.Prime then Real.log (p : ℝ) else 0) := by
  classical
  let s := (range (i+1)).filter (fun j => k ∣ N - (L + j + 1))
  have hindicator :
      (∑ j ∈ range (i+1),
        if k ∣ N - (L + j + 1) then
          (if (L + j + 1).Prime then Real.log ((L + j + 1 : ℕ) : ℝ) else 0) else 0) =
        ∑ j ∈ s, (if (L + j + 1).Prime then Real.log ((L + j + 1 : ℕ) : ℝ) else 0) := by
    simp [s, Finset.sum_filter]
  rw [hindicator]
  apply Finset.sum_bij (fun j _ => L + j + 1)
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj, hdiv⟩
    apply Finset.mem_filter.mpr
    constructor
    · simp only [Finset.mem_Ioc]
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    · have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpN : L + j + 1 ≤ N := by omega
      exact (Nat.modEq_iff_dvd' (n := k) (a := L + j + 1) (b := N) hpN).mpr hdiv
  · intro j₁ hj₁ j₂ hj₂ heq
    omega
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hres⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨hpL, hpU⟩
    refine ⟨p - L - 1, Finset.mem_filter.mpr ?_, ?_⟩
    · constructor
      · simp only [Finset.mem_range]
        omega
      · have hrestore : L + (p - L - 1) + 1 = p := by omega
        rw [hrestore]
        exact (Nat.modEq_iff_dvd' (n := k) (a := p) (b := N) (by omega)).mp hres
    · omega
  · intro j hj
    rfl

end
end Round32PrefixIncrement

theorem Conjectures.Goldbach.CentralApPrefixIncrement :
    (by
  classical
  exact ∀ (N k i : ℕ), N/3 + i + 1 ≤ N →
    (∑ j ∈ Finset.range (i+1),
      ((if k ∣ N - (N/3 + j + 1) then
          (if (N/3 + j + 1).Prime then Real.log ((N/3 + j + 1 : ℕ) : ℝ) else 0) else 0) -
        1/(k.totient : ℝ)))
    = (∑ p ∈ (Finset.Ioc (N/3) (N/3 + i + 1)).filter (fun p => p % k = N % k),
        (if p.Prime then Real.log (p : ℝ) else 0)) -
      ((i + 1 : ℕ) : ℝ) / (k.totient : ℝ)) := by
  intro N k i hbound
  rw [Finset.sum_sub_distrib]
  have hconst :
      (∑ j ∈ Finset.range (i+1), (1:ℝ)/(k.totient : ℝ)) =
        ((i+1:ℕ):ℝ)/(k.totient:ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hconst]
  rw [Round32PrefixIncrement.central_index_sum_reindex (N := N) (L := N/3) (k := k) (i := i) hbound]
