import Conjectures.Erdos.P114.M0464
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open scoped BigOperators
namespace EHP
def quarticPairMajorant (j k : ℕ) : ℝ :=
  if (j : ZMod 4) = (k : ZMod 4) ∧ 5 < j+k then
    (1+4/((j:ℝ)+(k:ℝ)-1) +
      (1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)|)/min (((j:ℝ)+(k:ℝ)-5)/4) 1)*(4/5:ℝ)^(j+k)
  else 0
theorem quartic_rpow_weight_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) (j k : ℕ) :
    s^(-((j:ℝ)+(k:ℝ))*(1/4:ℝ)) ≤ (4/5:ℝ)^(j+k) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hu4 : (s^(-(1/4:ℝ)))^4 = 1/s := by
    rw [← Real.rpow_natCast (s^(-(1/4:ℝ))) 4, ← Real.rpow_mul hs0.le]
    norm_num
    exact Real.rpow_neg_one s
  have hu : s^(-(1/4:ℝ)) ≤ (4/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [hu4]
    rw [show (4/5:ℝ)^4 = 256/625 by norm_num]
    exact (div_le_iff₀ hs0).mpr (by linarith)
  have he : s^(-((j:ℝ)+(k:ℝ))*(1/4:ℝ)) = (s^(-(1/4:ℝ)))^(j+k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact pow_le_pow_left₀ (by positivity) hu _
theorem quarticPairMajorant_nonneg (j k : ℕ) : 0 ≤ quarticPairMajorant j k := by
  unfold quarticPairMajorant
  split_ifs with h
  · have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h.2
    have hd : 0 < min (((j:ℝ)+(k:ℝ)-5)/4) 1 := lt_min (by linarith) zero_lt_one
    have hm1 : 0 < (j:ℝ)+(k:ℝ)-1 := by linarith
    positivity
  · rfl
theorem quartic_highPairKernel_le (s : ℝ) (hs : (625/256:ℝ) ≤ s) (j k : ℕ) :
    highPairKernel 4 (1/4) s j k ≤ quarticPairMajorant j k := by
  have he : 1 < ((j:ℝ)+(k:ℝ)-1)*(1/4:ℝ) ↔ 5 < j+k := by
    constructor
    · intro h; have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by linarith
      exact_mod_cast hm
    · intro h; have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h
      linarith
  unfold highPairKernel quarticPairMajorant
  simp only [he]
  split_ifs with h
  · have hm : (5:ℝ) < (j:ℝ)+(k:ℝ) := by exact_mod_cast h.2
    have hd : 0 < min (((j:ℝ)+(k:ℝ)-5)/4) 1 := lt_min (by linarith) zero_lt_one
    have hk : curvedRayKernelBound (((j:ℝ)+(k:ℝ)-1)*(1/4)) |((j:ℝ)-(k:ℝ))*(1/4)| ≤
        1+4/((j:ℝ)+(k:ℝ)-1)+(1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)|)/
          min (((j:ℝ)+(k:ℝ)-5)/4) 1 := by
      unfold curvedRayKernelBound
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
      have hden : ((j:ℝ)+(k:ℝ)-1)*(1/4)-1 = ((j:ℝ)+(k:ℝ)-5)/4 := by ring
      have hinv : 1/(((j:ℝ)+(k:ℝ)-1)*(1/4)) = 4/((j:ℝ)+(k:ℝ)-1) := by
        field_simp
      rw [hden, hinv]
      gcongr
      nlinarith [Real.pi_lt_d4, abs_nonneg ((j:ℝ)-(k:ℝ))]
    have hm1 : 0 < (j:ℝ)+(k:ℝ)-1 := by linarith
    exact mul_le_mul hk (quartic_rpow_weight_bound s hs j k)
      (Real.rpow_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ)<625/256) hs).le _)
      (by positivity)
  · rfl
theorem quarticPairMajorant_coarse (j k : ℕ) :
    quarticPairMajorant j k ≤ (6+2*((j:ℝ)+(k:ℝ)))*(4/5:ℝ)^(j+k) := by
  unfold quarticPairMajorant
  split_ifs with h
  · have hm : (6:ℝ) ≤ (j:ℝ)+(k:ℝ) := by exact_mod_cast (show 6 ≤ j+k by omega)
    have hden : (1/4:ℝ) ≤ min (((j:ℝ)+(k:ℝ)-5)/4) 1 := le_min (by linarith) (by norm_num)
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have habs : |(j:ℝ)-(k:ℝ)| ≤ (j:ℝ)+(k:ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hi : 4/((j:ℝ)+(k:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := div_le_div_of_nonneg_left
      (show 0 ≤ 1+(11/28:ℝ)*|(j:ℝ)-(k:ℝ)| by positivity) (by norm_num : (0:ℝ)<1/4) hden
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [hr, habs, abs_nonneg ((j:ℝ)-(k:ℝ))]
  · positivity
end EHP
