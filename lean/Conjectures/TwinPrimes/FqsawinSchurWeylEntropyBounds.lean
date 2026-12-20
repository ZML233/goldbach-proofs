import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2400000 in
theorem Conjectures.TwinPrimes.FqsawinSchurWeylEntropyBounds : (by
  classical
  exact let psi : ℝ → ℝ → ℝ := fun u v =>
        (2 / v) * ((1 - v) * Real.binEntropy (u / (1 - v)) +
          (2 - v) * Real.binEntropy ((2 - 2 * v) / (2 - v)))
      let entRes : ℝ → ℝ → Prop := fun u v =>
        1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ v ≤ (3 - 2 * u) / 5
      (∀ (m d t r : ℕ), d < m → d ≤ r →
        (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * m.choose j * (t + j).choose r) =
        ∑ s ∈ Finset.range (d + 1),
          (m.choose s : ℤ) * t.choose (r - s) * (m - s - 1).choose (d - s)) ∧
      (∀ u v : ℝ, entRes u v → 3 / 8 ≤ v → Real.exp (psi u v) < 1087) ∧
      (∀ u v : ℝ, entRes u v → 1 ≤ 5 * v - 3 * u → Real.exp (psi u v) < 625)) := by
  intro psi entRes
  constructor
  · intro m d t r hm hr
    have vand (k : ℕ) (hk : k ≤ r) :
        (m.choose k : ℤ) * (t + k).choose r =
        ∑ s ∈ Finset.range (k+1), (m.choose s : ℤ) * t.choose (r-s) * (m-s).choose (k-s) := by
      have hv : (t+k).choose r = ∑ s ∈ Finset.range (k+1), k.choose s * t.choose (r-s) := by
        rw [Nat.add_comm t k, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
        intro s _ hs
        rw [Nat.choose_eq_zero_of_lt (show k < s by
          rw [Finset.mem_range] at hs
          omega), zero_mul]
      rw [hv, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hsk := Finset.mem_range_succ_iff.mp hs
      have hu := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_mul (n := m) hsk)
      simp only [Nat.cast_mul] at hu ⊢
      rw [← mul_assoc, hu]
      ring
    induction d with
    | zero => simp
    | succ d ih =>
      have prev := ih (by omega) (by omega)
      have step : (∑ j ∈ Finset.range (d+1), (-1 : ℤ) ^ (d+1-j) * m.choose j * (t+j).choose r) =
          -(∑ j ∈ Finset.range (d+1), (-1 : ℤ) ^ (d-j) * m.choose j * (t+j).choose r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d+1-j = (d-j)+1 by omega, pow_succ]
        ring
      rw [Finset.sum_range_succ, step, prev, Nat.sub_self, pow_zero, one_mul, vand (d+1) hr]
      rw [neg_add_eq_sub, sub_eq_iff_eq_add]
      rw [Finset.sum_range_succ (n := d+1), Finset.sum_range_succ (n := d+1)]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_right_comm (∑ s ∈ Finset.range (d+1), (m.choose s : ℤ) * t.choose (r-s) *
        (m-s-1).choose (d+1-s)), ← Finset.sum_add_distrib]
      apply congrArg (· + (m.choose (d+1) : ℤ) * t.choose (r-(d+1)))
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have hp : (m-s).choose (d+1-s) = (m-s-1).choose (d-s) + (m-s-1).choose (d+1-s) := by
        simpa only [show (m-s-1)+1 = m-s by omega, show d-s+1 = d+1-s by omega] using
          Nat.choose_succ_succ' (m-s-1) (d-s)
      rw [hp, Nat.cast_add]
      ring
  have tangent (x A : ℝ) (hx : 0 < x) (hA : 0 < A) :
      x * Real.log x⁻¹ ≤ x * Real.log A + A⁻¹ - x := by
    have h := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hx) hA)
    rw [Real.log_div (inv_pos.mpr hx).ne' hA.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_sub, ← mul_div_assoc, mul_inv_cancel₀ hx.ne', one_div, mul_one] at h'
    linarith only [h']
  have entropy (x z A B : ℝ) (hx : 0 < x) (hz : x < z) (ha : 0 < A) (hb : 0 < B)
      (hab : A⁻¹ + B⁻¹ = 1) :
      z * Real.binEntropy (x / z) ≤ x * Real.log A + (z - x) * Real.log B := by
    have hz' := hx.trans hz
    have hp := div_pos hx hz'
    have ht := sub_pos.mpr ((div_lt_one hz').mpr hz)
    have h : Real.binEntropy (x / z) ≤ x / z * Real.log A + (1 - x / z) * Real.log B := by
      unfold Real.binEntropy
      linarith only [tangent _ _ hp ha, tangent _ _ ht hb, hab]
    refine (mul_le_mul_of_nonneg_left h hz'.le).trans_eq ?_
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hz'.ne', ← mul_assoc z, mul_sub, mul_one,
      mul_div_cancel₀ _ hz'.ne']
  have finish (u v U V A B C D K : ℝ) (he : entRes u v) (hu : U ≤ u) (hv : V ≤ v)
      (ha : 0 < A) (hab : A ≤ B) (hb : 1 ≤ B) (hc : 1 ≤ C) (hd : 0 < D)
      (hp : A⁻¹ + B⁻¹ = 1) (hq : C⁻¹ + D⁻¹ = 1) (hk : D ^ 2 ≤ K)
      (crit : 2 * (U * Real.log A + (1-V-U) * Real.log B +
        ((2-2*V) * Real.log C + V * Real.log D)) < V * Real.log K) :
      Real.exp (psi u v) < K := by
    obtain ⟨h1,h2,_h3,h4⟩ := he
    have vp : 0 < v := by linarith only [h1,h2]
    have e1 := entropy u (1-v) A B (by linarith only [h1])
      (by linarith only [h1,h2,h4]) ha (ha.trans_le hab) hp
    have e2 := entropy (2-2*v) (2-v) C D (by linarith only [h1,h4])
      (by linarith only [vp]) (zero_lt_one.trans_le hc) hd hq
    have hk' := Real.log_le_log (pow_pos hd 2) hk
    rw [Real.log_pow, Nat.cast_ofNat] at hk'
    have b1 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (Real.log_le_log ha hab))
    have b2 := mul_nonneg (sub_nonneg.mpr hv) (Real.log_nonneg hb)
    have b3 := mul_nonneg (sub_nonneg.mpr hv) (Real.log_nonneg hc)
    have b4 := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hk')
    apply (Real.lt_log_iff_exp_lt ((pow_pos hd 2).trans_le hk)).mp
    dsimp only [psi]
    rw [div_mul_eq_mul_div, div_lt_iff₀ vp]
    linarith only [crit, e1, e2, b1, b2, b3, b4]
  constructor
  · intro u v he hv
    have hu : 11/32 ≤ u := by linarith only [he.2.2.1,hv]
    refine finish u v (11/32) (3/8) (20/11) (20/9) (13/10) (13/3) 1087 he hu hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    have h := Real.log_lt_log
      (show 0 < (20/11 : ℝ)^11 * (20/9)^9 * (13/10)^40 * (13/3)^12 by positivity)
      (show (20/11 : ℝ)^11 * (20/9)^9 * (13/10)^40 * (13/3)^12 < 1087^6 by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    simp only [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h]
  · intro u v he hh
    have hv : 7/17 ≤ v := by linarith only [he.2.2.1,hh]
    have hu : 6/17 ≤ u := by linarith only [he.2.2.1,hv]
    refine finish u v (6/17) (7/17) (5/3) (5/2) (27/20) (27/7) 625 he hu hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    have h := Real.log_lt_log
      (show 0 < (5/3 : ℝ)^12 * (5/2)^8 * (27/20)^40 * (27/7)^14 by positivity)
      (show (5/3 : ℝ)^12 * (5/2)^8 * (27/20)^40 * (27/7)^14 < 625^7 by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    simp only [Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h]
