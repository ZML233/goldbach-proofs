import Conjectures.BrownianBuriedPoints.FiniteContact.Renewal

/-
SPDX-License-Identifier: Apache-2.0
Adapts the harmonic sum estimates and renewal argument of the Goldbach
community module BrownianBuriedPoints.FiniteContact.Renewal, Apache-2.0.
-/
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open Finset Filter Topology FiniteContactAux.Walk
noncomputable section
variable {p : ℝ}

private lemma harmonic_inv (n : ℕ) :
    ∑ j ∈ range n, 1 / ((n-j : ℕ) : ℝ) ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← sum_range_reflect (fun j : ℕ => (↑(j+1) : ℝ)⁻¹) n]
  exact le_of_eq (sum_congr rfl fun j hj => by
    rw [show n - 1 - j + 1 = n - j by have := mem_range.mp hj; omega])

private lemma small_indices (hp : 0 < p) (hp' : p ≤ 1) {k : ℕ}
    (hk : 2 ≤ k) (hkp : 8/p ≤ k) :
    ∑ j ∈ range k, (1 / ((k^2-j : ℕ) : ℝ)) * (success p j (1 + 1/p) / p) ≤ 1/4 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hK : (0:ℝ) < (k:ℝ)^2 - k := by nlinarith
  have hx : (1:ℝ) ≤ 1 + 1/p := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∑ _j ∈ range k, (1 / ((k:ℝ)^2 - k)) * (1 / p) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have hjle : j ≤ k^2 := by nlinarith
      have hnk : (k:ℝ)^2 - k ≤ ((k^2-j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjle,Nat.cast_pow]
        gcongr
      exact mul_le_mul (one_div_le_one_div_of_le hK hnk)
        (div_le_div_of_nonneg_right (upper hp hp' hx Subset.rfl (Nat.zero_le j)) hp.le)
        (div_nonneg (lower hp hp' hx Subset.rfl (Nat.zero_le j)) hp.le) (by positivity)
    _ ≤ 1/4 := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have ht := (div_le_iff₀ hp).mp hkp
      field_simp
      rw [div_le_iff₀ (by linarith : (0:ℝ) < k - 1)]
      nlinarith


/-- If one number bounds every success probability from k on, it already
has to be of order at least the reciprocal of log k. No monotonicity of
the marked walk itself is required. -/
theorem renewal_lower (hp : 0 < p) (hp' : p ≤ 1) {d k : ℕ} (hd : 1/p ≤ d)
    (hk : 2 ≤ k) (hkm : 8/p ≤ k) {M : ℝ}
    (hs : ∀ n : ℕ, k ≤ n → success p n 1 ≤ M) :
    p^d*p/8 ≤ (1 + Real.log k)*M := by
  by_contra! hsmall
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkn : k ≤ k^2 := by nlinarith
  have hlog := Real.log_nonneg hk'
  have h1 : 0 < 1 + Real.log k := by linarith
  have hlate : ∀ j : ℕ, k ≤ j → success p j (1+1/p) / p ≤ 1 / (8*(1+Real.log k)) := by
    intro j hj
    have hm : success p j (1+1/p) ≤ success p j (1+(d:ℝ)) :=
      height_mono hp hp' (le_add_of_nonneg_right (by positivity))
        (by gcongr) Subset.rfl (Nat.zero_le j)
    have he := (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le d)).trans
      (extend hp hp' le_rfl j d)

    have hmul := mul_le_mul_of_nonneg_left (he.trans (hs (j+d) (by omega))) h1.le
    rw [div_le_div_iff₀ hp (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hp d)
    linarith only [hmul,hsmall]
  have htail : ∑ j ∈ Ico k (k^2), (1 / ((k^2-j : ℕ) : ℝ)) *
      (success p j (1+1/p) / p) ≤ 1/4 := by
    calc
      _ ≤ ∑ j ∈ Ico k (k^2), (1 / ((k^2-j : ℕ) : ℝ)) * (1 / (8*(1+Real.log k))) := by
        exact sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hlate j (mem_Ico.mp hj).1) (by positivity)
      _ ≤ ∑ j ∈ range (k^2), (1 / ((k^2-j : ℕ) : ℝ)) * (1 / (8*(1+Real.log k))) :=
        sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
          (fun _ _ _ => by positivity)
      _ ≤ 1 / 4 := by
        rw [← sum_mul, mul_one_div, div_le_iff₀ (by positivity)]
        have h := harmonic_inv (k^2)
        rw [Nat.cast_pow,Real.log_pow] at h
        norm_num only [Nat.cast_ofNat] at h
        linarith
  have hrenew := renewal hp hp' (k^2)
  rw [← sum_range_add_sum_Ico _ hkn] at hrenew
  have hs1 := small_indices hp hp' hk hkm

  have hk2 := hs (k^2) hkn
  have hv : 0 ≤ success p (k^2) 1 := lower hp hp' le_rfl Subset.rfl (Nat.zero_le _)
  have hpw : p^d ≤ 1 := pow_le_one₀ hp.le hp'
  linarith only [hrenew,htail,hs1,hk2,hsmall,mul_nonneg hlog (hv.trans hk2),
    (mul_le_mul_of_nonneg_right hpw hp.le).trans (show 1*p ≤ 1 by simpa using hp')]

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
