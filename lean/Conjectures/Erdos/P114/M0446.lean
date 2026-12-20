import Conjectures.Erdos.P114.M0431
import Conjectures.Erdos.P114.M0428
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
open Polynomial Complex Finset MeasureTheory
open scoped ENNReal
namespace EHP
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0 ≤ x)
    (ht : x ≤ (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a ≤ x ∧ x ≤ (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a ≤ x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩
theorem nonsplit_grid_height_sum_le_lineDeficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p)
    (N : ℕ) (hN : 0<N) (H : ℕ → ℝ)
    (hH : ∀ i < N, 0 ≤ H i)
    (hbad : ∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i → ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) :
    (2*(Real.pi/N)) * ∑ i ∈ range N, H i ≤ lineDeficit p := by
  classical
  let a := Real.pi/(N:ℝ)
  let bad (θ h : ℝ) := ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp [a]; field_simp
  have hsep (i j : ℕ) (h : i ≠ j) :
      Disjoint ((Set.Ioo ((i:ℝ)*a) ((i+1:ℕ)*a)) ×ˢ Set.Ioo (-(H i)) (H i))
        ((Set.Ioo ((j:ℝ)*a) ((j+1:ℕ)*a)) ×ˢ Set.Ioo (-(H j)) (H j)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨θ,t⟩ hi hj
    rcases lt_or_gt_of_ne h with hij|hji
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hij : ((i+1:ℕ):ℝ) ≤ j)
        ha.le)) (hj.1.1.trans hi.1.2)
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hji : ((j+1:ℕ):ℝ) ≤ i)
        ha.le)) (hi.1.1.trans hj.1.2)
  have h := rectangle_area_le_region (range N)
    (fun i : ℕ => (i:ℝ)*a) (fun i : ℕ => (i+1:ℕ)*a) (fun i => -(H i)) H bad
    (fun i hi => ⟨by positivity, hNa ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi : ((i+1:ℕ):ℝ) ≤ N) ha.le⟩)
    (fun i _ j _ hij => hsep i j hij)
    (fun i hi θ hθ t ht => hbad i (mem_range.mp hi) (by linarith only [ht.1,ht.2])
      θ ⟨hθ.1.le,hθ.2.le⟩ t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
  have harea := h.trans (lineDeficit_ge_nonsplit_slice_area p hp hn hc bad (fun _ _ hb => hb))
  have hone (i : ℕ) (hi : i ∈ range N) :
      ENNReal.ofReal (((i+1:ℕ):ℝ)*a - i*a) * ENNReal.ofReal (H i- -H i) =
        ENNReal.ofReal (2*a*H i) := by
    have he : ((i+1:ℕ):ℝ)*a-i*a = a := by push_cast; ring
    rw [he,←ENNReal.ofReal_mul ha.le]; congr 1; ring
  rw [sum_congr rfl hone, ←ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (by positivity) (hH i (mem_range.mp hi))),
    ←mul_sum] at harea
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp harea
end EHP
