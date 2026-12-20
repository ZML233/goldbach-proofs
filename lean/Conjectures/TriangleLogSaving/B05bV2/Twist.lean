import Conjectures.TriangleLogSaving.B05bV2.Kernel

/-! Uniform estimates for each initial part of a grid. -/

noncomputable section
namespace TLSJoin
open Real Finset

def rho (y : ℝ) : ℂ := 1/2 + (y:ℂ)*Complex.I

@[simp] theorem rho_re (y : ℝ) : (rho y).re = 1/2 := by simp [rho]
@[simp] theorem rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

theorem rho_ne (y : ℝ) : rho y ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem rho_inj : Function.Injective rho :=
  fun _ _ h => by simpa using congrArg Complex.im h

def weight (s : ℂ) (y : ℝ) := (s-rho y)⁻¹

def twist (s : ℂ) (u y : ℝ) := wave (y*u) * weight s y

theorem weight_small {s : ℂ} {y : ℝ} (hy : 0 < |y|) (hs : 2*|s.im| ≤ |y|) :
    s-rho y ≠ 0 ∧ ‖weight s y‖ ≤ 2/|y| := by
  have hl : |y| ≤ 2*‖s-rho y‖ := by
    have hi := Complex.abs_im_le_norm (s-rho y)
    rw [Complex.sub_im,rho_im] at hi
    have hh := abs_sub s.im (s.im-y)
    rw [sub_sub_cancel] at hh
    linarith
  have hn : 0 < ‖s-rho y‖ := by linarith
  refine ⟨norm_pos_iff.mp hn, ?_⟩
  rw [weight, norm_inv, ← one_div, div_le_div_iff₀ hn hy]
  linarith

theorem twist_small {s : ℂ} {u y : ℝ} (hy : 0 < |y|) (hs : 2*|s.im| ≤ |y|) :
    ‖twist s u y‖ ≤ 2/|y| := by
  rw [twist,norm_mul,norm_wave,one_mul]
  exact (weight_small hy hs).2

private theorem weight_diff {s : ℂ} {ε a b : ℝ} (he : |ε| = 1)
    (ha : 0 < a) (hab : a ≤ b) (hs : 2*|s.im| ≤ a) :
    ‖weight s (ε*b) - weight s (ε*a)‖ ≤ 4/a - 4/b := by
  have hb := ha.trans_le hab
  have ax : |ε*a| = a := by rw [abs_mul, he, abs_of_pos ha, one_mul]
  have bx : |ε*b| = b := by rw [abs_mul, he, abs_of_pos hb, one_mul]
  have h₁ := weight_small (y := ε*a) (by rwa [ax]) (s := s) (by rwa [ax])
  have h₂ := weight_small (y := ε*b) (by rwa [bx]) (s := s) (by rw [bx]; exact hs.trans hab)
  rw [ax] at h₁
  rw [bx] at h₂
  have hh : ‖rho (ε*b)-rho (ε*a)‖ = b-a := by
    rw [rho, rho, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      he, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [show weight s (ε*b) - weight s (ε*a) =
        (rho (ε*b)-rho (ε*a))*weight s (ε*b)*weight s (ε*a) by
    unfold weight
    have hn := h₁.1
    have hn' := h₂.1
    field_simp
    ring, norm_mul, norm_mul, hh]
  calc
    _ ≤ (b-a)*(2/b)*(2/a) := by
      have ha' := h₁.2
      have hb' := h₂.2
      have := sub_nonneg.mpr hab
      gcongr
    _ = _ := by field_simp; ring

theorem partial_summation (V f : ℕ → ℂ) (m : ℕ) :
    ∑ i ∈ range m, (V i - V (i+1)) * f i =
    V 0 * f 0 - V m * f m + ∑ i ∈ range m, V (i+1) * (f (i+1) - f i) := by
  have hid := Finset.sum_range_sub' (fun i => V i * f i) m
  simp only [sub_mul, mul_sub, sum_sub_distrib] at hid ⊢
  rw [← hid]
  ring

theorem wave_sign {ε : ℝ} (he : |ε| = 1) (x : ℝ) :
    ‖1-wave (ε*x)‖ = ‖1-wave x‖ := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h
  · rw [h,one_mul]
  rw [h,neg_one_mul,wave_neg]
  simpa using (norm_star (1 - wave x))

set_option maxHeartbeats 400000 in
theorem twist_grid {s : ℂ} {ε A d u B : ℝ} (he : |ε| = 1) (hA : 0 < A)
    (hd : 0 < d) (hs : 2*|s.im| ≤ A) (hb : 1 ≤ B*‖1-wave (d*u)‖) (m : ℕ) :
    ‖∑ k ∈ range m, twist s u (ε*grid A d k)‖ ≤ 8*B/A := by
  let v := grid A d
  let V := fun i => wave (ε*v i*u)
  let f := fun i => weight s (ε*v i)
  have hV (i : ℕ) : ‖V i‖ = 1 := norm_wave _
  have hv (i : ℕ) : A ≤ v i := grid_lower _ hd _
  have hfp (i : ℕ) : ‖V i * f i‖ ≤ 2/A := by
    have ha : |ε*v i| = v i :=
      by rw [abs_mul, he, one_mul, abs_of_pos (hA.trans_le (hv i))]
    rw [norm_mul, hV, one_mul]
    have hx := weight_small (y := ε*v i) (by rw [ha]; exact hA.trans_le (hv i))
      (s := s) (by rw [ha]; exact hs.trans (hv i))
    rw [ha] at hx
    exact hx.2.trans (div_le_div_of_nonneg_left (by norm_num) hA (hv i))
  have hvar : ‖∑ i ∈ range m, V (i+1) * (f (i+1)-f i)‖ ≤ 4/A := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range m, (4/v i - 4/v (i+1)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, hV, one_mul]
        exact weight_diff he (hA.trans_le (hv i))
          ((grid_strict _ hd).monotone (Nat.le_succ i)) (hs.trans (hv i))
      _ = 4/v 0 - 4/v m := sum_range_sub' (fun i => 4/v i) m
      _ ≤ 4/A := by
        rw [show v 0 = A from grid_zero A d]
        exact sub_le_self _ (div_nonneg (by norm_num) (hA.trans_le (hv _)).le)
  have hmain : ‖∑ i ∈ range m, (V i - V (i+1)) * f i‖ ≤ 8/A := by
    rw [partial_summation]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (hfp 0) (hfp m))) hvar).trans ?_
    exact le_of_eq (by ring)
  let W := ∑ k ∈ range m, twist s u (ε*grid A d k)
  have hid : W * (1-wave (ε*(d*u))) = ∑ i ∈ range m, (V i - V (i+1)) * f i := by
    rw [show W = ∑ i ∈ range m, V i * f i from rfl, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    have hh : V (i+1) = V i * wave (ε*(d*u)) := by
      unfold V v
      rw [grid_succ, ← wave_add]
      congr 1
      ring
    rw [hh]
    ring
  rw [← hid, norm_mul, wave_sign he] at hmain
  have hB := (norm_nonneg _).trans (pole_control hb).2
  calc
    ‖W‖ ≤ ‖W‖ * (B*‖1-wave (d*u)‖) := le_mul_of_one_le_right (norm_nonneg _) hb
    _ = (‖W‖*‖1-wave (d*u)‖) * B := by ring
    _ ≤ (8/A)*B := mul_le_mul_of_nonneg_right hmain hB
    _ = _ := by ring

end TLSJoin
