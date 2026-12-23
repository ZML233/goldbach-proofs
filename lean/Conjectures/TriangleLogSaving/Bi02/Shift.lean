import Conjectures.TriangleLogSaving.Bi02.Defs

noncomputable section
namespace VariationBI
open scoped Classical
open MeasureTheory Set

/-! Rectangular contour shift. Its two short horizontal sides contribute at most
a constant times n⁴ (1 + log(1 + T)), uniformly over the choice of n. -/

def height (T : ℝ) : ℝ := 1 + Real.log (1 + T)

lemma height_ge_one {T : ℝ} (hT : 0 ≤ T) : 1 ≤ height T :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

lemma height_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : height x ≤ height y := by
  unfold height
  exact add_le_add_right (Real.log_le_log (by linarith) (by linarith)) _

theorem cpow_vert_at (n : ℕ) (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (vert σ t) = (((n : ℝ) ^ σ : ℝ) : ℂ) * wave n t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [vert, Complex.cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hn0 ((t : ℂ) * Complex.I), wave,
    Complex.ofReal_mul, Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  congr 2
  ring

def moment (D : ℂ → ℂ) (σ : ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, D (vert σ t) * (n : ℂ) ^ (vert σ t)

theorem shiftBI (D : ℂ → ℂ) (σ K : ℝ) (hσ : 0 < σ) (hs : σ ≤ 4) (hK : 0 < K)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → DifferentiableAt ℂ D s)
    (hbound : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → ‖D s‖ ≤ K * height |s.im|)
    (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 0 < T) :
    ‖moment D σ n T - moment D 4 n T‖ ≤ 8 * K * height T * (n : ℝ)^4 := by
  let f : ℂ → ℂ := fun s => D s * (n : ℂ) ^ s
  let J : ℝ → ℂ := fun t => ∫ x in σ..4, f (vert x t)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hrec : DifferentiableOn ℂ f
      (Set.uIcc (vert σ 0).re (vert 4 T).re ×ℂ Set.uIcc (vert σ 0).im (vert 4 T).im) := by
    intro s h
    rw [Complex.mem_reProdIm, vert_re, vert_re, Set.uIcc_of_le hs] at h
    exact ((hd s h.1.1 h.1.2).mul
      (differentiableAt_id.const_cpow (Or.inl hn0))).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (vert σ 0) (vert 4 T) hrec
  simp only [vert_re, vert_im, smul_eq_mul] at he
  change J 0 - J T + Complex.I * moment D 4 n T - Complex.I * moment D σ n T = 0 at he
  have heq : Complex.I * (moment D σ n T - moment D 4 n T) = J 0 - J T := by
    linear_combination -he
  have hside (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) :
      ‖J t‖ ≤ K * height T * (n : ℝ)^4 * 4 := by
    have htg := height_ge_one hT.le
    have hpt : 0 < height T := by linarith
    have hb (x : ℝ) (hx : x ∈ Set.uIoc σ 4) :
        ‖f (vert x t)‖ ≤ K * height T * (n : ℝ)^4 := by
      rw [Set.uIoc_of_le hs] at hx
      have h1 := hbound (vert x t) (by simpa using hx.1.le) (by simpa using hx.2)
      rw [vert_im, abs_of_nonneg ht] at h1
      change ‖D (vert x t) * (n : ℂ) ^ (vert x t)‖ ≤ _
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < n from hn), vert_re]
      refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (height_mono ht ht') hK.le))
        ?_ (by positivity) (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (show x ≤ (4:ℕ) by norm_num; exact hx.2)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity))
  calc
    _ = ‖Complex.I * (moment D σ n T - moment D 4 n T)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖J 0 - J T‖ := by rw [heq]
    _ ≤ ‖J 0‖ + ‖J T‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [hside 0 le_rfl hT.le, hside T hT.le le_rfl]

end VariationBI
end
