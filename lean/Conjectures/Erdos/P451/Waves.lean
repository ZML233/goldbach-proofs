import Conjectures.Erdos.P451.Defs

/-!
Finite Fourier expansion and interval sums for Erdős 451.
The harmonic estimates follow Section 4 of Adam Henriksson,
Short intervals for the prime avoidance problem of Erdős (2026),
https://zenodo.org/records/25166155.
-/

noncomputable section
namespace Erdos451
open Filter Finset Real

private lemma wave_unit (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp_mul_I]

private lemma wave_nat_mul (x : ℝ) (t : ℕ) : wave (x * t) = wave x ^ t := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma wave_reduce (x : ℝ) :
    wave x = Complex.exp (Complex.I * ((2 * Real.pi * (x - round x) : ℝ) : ℂ)) := by
  have h : Complex.I * ((2 * Real.pi * (x - round x) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * x * Complex.I -
        (round x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold wave
  rw [h, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma wave_chord (x : ℝ) : 4 * gap x ≤ ‖wave x - 1‖ := by
  have hp := Real.pi_pos
  have h : |Real.pi * (x - round x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round x) hp.le
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  rw [wave_reduce, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * (x - round x) / 2 = Real.pi * (x - round x) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold gap
  linarith

theorem waveSum_mul_gap_le (M N : ℕ) (x : ℝ) :
    ‖waveSum M N x‖ * (2 * gap x) ≤ 1 := by
  have hgeom : waveSum M N x * (wave x - 1) = wave x ^ (M + N) - wave x ^ M := by
    simpa only [waveSum, wave_nat_mul] using geom_sum_Ico_mul (wave x) (Nat.le_add_right M N)
  have htop : ‖waveSum M N x‖ * ‖wave x - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    apply (norm_sub_le _ _).trans
    simp only [norm_pow, wave_unit, one_pow]
    norm_num
  have hl := mul_le_mul_of_nonneg_left (wave_chord x) (norm_nonneg (waveSum M N x))
  linarith

theorem waveSum_far (M N : ℕ) (x : ℝ) (hx : 0 < gap x) :
    ‖waveSum M N x‖ ≤ 1 / gap x := by
  rw [le_div_iff₀ hx]
  linarith [waveSum_mul_gap_le M N x]

theorem waveSum_bound (M N : ℕ) (x : ℝ) :
    ‖waveSum M N x‖ ≤ (N : ℝ) := by
  unfold waveSum
  apply (norm_sum_le _ _).trans
  simp [wave_unit]

private lemma wave_prod {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i, wave (f i)) = wave (∑ i, f i) := by
  unfold wave
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]

theorem prod_expand (P : Finset ℕ) [∀ p : ↥P, NeZero p.val] (R M N : ℕ)
    (c : (p : ↥P) → ZMod p.val → ℂ) :
    (∑ t ∈ Ico M (M+N), ∏ p : ↥P, localSum (c p) (R*t)) =
    ∑ h : Freq P, prodCoeff c h * waveSum M N (theta R h) := by
  classical
  unfold localSum
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro h _
  unfold waveSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.prod_mul_distrib, wave_prod]
  unfold prodCoeff theta
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

end Erdos451
