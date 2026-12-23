import Conjectures.TriangleLogSaving.Fb03.Shift

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

variable {X : ℕ}

private def transform (f : Z X → ℂ) (k : Z X) : ℂ :=
  𝔼 z, f z * ZMod.stdAddChar (k*z)

private theorem spec_star (f : Z X → ℂ) :
    star (𝔼 z, f z) = 𝔼 z, star (f z) := by
  simp only [expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum, map_natCast]

private theorem spec_expand (f : Z X → ℂ) (s k : Z X) :
    ZMod.stdAddChar (k*s) * ((‖transform f k‖^2:ℝ):ℂ) =
    𝔼 x, 𝔼 y, (f x * star (f y)) * ZMod.stdAddChar (k*(x+s-y)) := by
  have hR : 0 < ringChar (Z X) := by
    rw [ringChar.eq (ZMod (4*X+1)) (4*X+1)]
    omega
  have hstar (j : Z X) : star (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) :=
    AddChar.starComp_apply (φ := ZMod.stdAddChar) hR j
  have h (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * star z := by
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' z).symm
  rw [h, transform, spec_star, Finset.expect_mul, Finset.mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [Finset.mul_expect, Finset.mul_expect]
  refine expect_congr rfl fun y _ => ?_
  rw [star_mul, hstar, mul_sub, mul_add, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

private theorem spec_select (g : Z X → ℂ) (u : Z X) :
    (𝔼 y, ∑ k : Z X, g y * ZMod.stdAddChar (k*(u-y))) = g u := by
  simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single_of_mem u (mem_univ _)]
  · rw [sub_self, ite_eq_left rfl]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨(0 : Z X)⟩).ne')
  · intro y _ hy
    rw [ite_eq_right (mt sub_eq_zero.mp (Ne.symm hy)), Nat.cast_zero, mul_zero]

private theorem spec_shift (f : Z X → ℂ) (s : Z X) :
    (∑ k : Z X, ZMod.stdAddChar (k*s) * ((‖transform f k‖^2:ℝ):ℂ)) =
      𝔼 x, f x * star (f (x+s)) := by
  simp_rw [spec_expand]
  rw [← Finset.expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← Finset.expect_sum_comm]
  exact spec_select (fun y => f x * star (f y)) (x+s)

private theorem spec_parseval (f : Z X → ℂ) :
    (∑ k, ‖transform f k‖^2) = 𝔼 z, ‖f z‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simpa only [mul_zero, AddChar.map_zero_eq_one, one_mul, add_zero, Complex.star_def,
    Complex.mul_conj', Complex.ofReal_pow] using spec_shift f 0

private theorem spec_real (f : Z X → ℝ) :
    (∑ k, ‖tf f k‖^2) = 𝔼 z, (f z)^2 := by
  simpa only [tf, transform, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    spec_parseval (fun z => (f z:ℂ))

private theorem spec_corr (h f : Z X → ℝ) :
    (𝔼 s, h s * (𝔼 z, f z * f (z+s))) = ∑ k, (tf h k).re * ‖tf f k‖^2 := by
  have hh (s : Z X) : (𝔼 z, f z * f (z+s)) =
      ∑ k : Z X, (ZMod.stdAddChar (k*s)).re * ‖tf f k‖^2 := by
    simpa only [tf, transform, Complex.re_expect, Complex.re_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      congrArg Complex.re (spec_shift (fun z => (f z:ℂ)) s).symm
  simp_rw [hh, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tf
  rw [Complex.re_expect, Finset.expect_mul]
  refine expect_congr rfl fun s _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]

private theorem spec_mod (f : Z X → ℝ) (k r : Z X) :
    transform (fun s => tf (diff f s) k) r = tf f (k-r) * tf f r := by
  unfold transform tf
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun s => ?_
  change ((diff f s x : ℂ) * ZMod.stdAddChar (k*x)) * ZMod.stdAddChar (r*s) =
    ((f x:ℂ) * ZMod.stdAddChar ((k-r)*x)) *
      ((f (x+s):ℂ) * ZMod.stdAddChar (r*(x+s)))
  have he : ZMod.stdAddChar (k*x) * ZMod.stdAddChar (r*s) =
      ZMod.stdAddChar ((k-r)*x) * ZMod.stdAddChar (r*(x+s)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (f x:ℂ) * (f (x+s):ℂ) * (ZMod.stdAddChar (k*x) * ZMod.stdAddChar (r*s)) := by
      rw [diff, Complex.ofReal_mul, mul_assoc]
    _ = _ := by rw [he]; ring

private theorem spec_prod (f : Z X → ℝ) (k : Z X) (S : ℝ) (hs : ∀ j, ‖tf f j‖ ≤ S) :
    (𝔼 s, ‖tf (diff f s) k‖^2) ≤ S^2 * (𝔼 z, (f z)^2) := by
  rw [← spec_parseval (fun s => tf (diff f s) k), ← spec_real f, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [spec_mod, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs _) 2) (sq_nonneg _)

private theorem spec_point (f : Z X → ℝ) (s k : Z X) :
    ‖tf (diff f s) k‖ ≤ 𝔼 z, (f z)^2 := by
  have hshift : (𝔼 z, (f (z+s))^2) = 𝔼 z, (f z)^2 :=
    Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ => rfl
  unfold tf
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  calc
    _ ≤ 𝔼 z, ((f z)^2 + (f (z+s))^2)/2 := by
      refine expect_le_expect fun z _ => ?_
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, diff, abs_mul]
      nlinarith only [sq_nonneg (|f z| - |f (z+s)|), sq_abs (f z), sq_abs (f (z+s))]
    _ = _ := by rw [← Finset.expect_div, expect_add_distrib, hshift]; ring

theorem spectral (X : ℕ) : Spectral X := ⟨spec_real, spec_corr, spec_prod, spec_point⟩

end Rect
end
