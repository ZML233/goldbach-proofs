import Conjectures.Goldbach.ZwsAll.BetaSharpPart01

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/
/- Copyright 2026 Change of Basis Project. Apache-2.0. Modified for this proof. -/

/- BetaSharpPart02 -/
section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace DirichletPoisson

def poisson_kernel (σ R : ℝ) (z : ℂ) : ℂ :=
  ((σ : ℂ) - z)⁻¹ - ((R : ℂ) - z)⁻¹

def poisson_base (σ R d x : ℝ) : ℝ :=
  Real.exp (-σ * max 0 (x - d)) - Real.exp (-R * max 0 (x - d))

def poisson_window (σ R d T x : ℝ) : ℝ :=
  poisson_base σ R d x -
    (Real.exp (-σ * T) + Real.exp (-R * T)) * poisson_base σ R (d + T) x +
    Real.exp (-σ * T - R * T) * poisson_base σ R (d + 2 * T) x

theorem poisson_window_continuous (σ R d T : ℝ) : Continuous (poisson_window σ R d T) := by
  have hb (v : ℝ) : Continuous (poisson_base σ R v) := by
    unfold poisson_base
    fun_prop
  exact ((hb d).sub (continuous_const.mul (hb (d + T)))).add
    (continuous_const.mul (hb (d + 2 * T)))

private theorem poisson_base_eq_zero {σ R d x : ℝ} (hx : x ≤ d) : poisson_base σ R d x = 0 := by
  simp [poisson_base, max_eq_left (sub_nonpos.mpr hx)]

private theorem poisson_base_eq_exp {σ R d x : ℝ} (hx : d ≤ x) :
    poisson_base σ R d x = Real.exp (-σ * (x - d)) - Real.exp (-R * (x - d)) := by
  simp [poisson_base, max_eq_right (sub_nonneg.mpr hx)]

private theorem poisson_exp_shift (p x d T : ℝ) :
    Real.exp (-p * (x - (d + T))) = Real.exp (p * T) * Real.exp (-p * (x - d)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem poisson_exp_shift_twice (p x d T : ℝ) :
    Real.exp (-p * (x - (d + 2 * T))) = Real.exp (p * T) ^ 2 * Real.exp (-p * (x - d)) := by
  rw [show d + 2 * T = d + T + T by ring, poisson_exp_shift, poisson_exp_shift p x d T]
  ring

private theorem poisson_window_left {σ R d T x : ℝ} (hT : 0 ≤ T) (hx : x ≤ d) :
    poisson_window σ R d T x = 0 := by
  simp [poisson_window, poisson_base_eq_zero hx,
    poisson_base_eq_zero (show x ≤ d + T by linarith),
    poisson_base_eq_zero (show x ≤ d + 2 * T by linarith)]

private theorem poisson_window_right {σ R d T x : ℝ} (hT : 0 ≤ T) (hx : d + 2 * T ≤ x) :
    poisson_window σ R d T x = 0 := by
  rw [poisson_window, poisson_base_eq_exp (show d ≤ x by linarith),
    poisson_base_eq_exp (show d + T ≤ x by linarith), poisson_base_eq_exp hx]
  simp_rw [poisson_exp_shift _ x d T, poisson_exp_shift_twice, sub_eq_add_neg, Real.exp_add]
  have hexp (p : ℝ) : Real.exp (-p * T) * Real.exp (p * T) = 1 := by
    rw [← Real.exp_add, show -p * T + p * T = 0 by ring, Real.exp_zero]
  calc
    _ = (1 - Real.exp (-σ * T) * Real.exp (σ * T)) *
          (1 - Real.exp (-R * T) * Real.exp (σ * T)) * Real.exp (-σ * (x - d)) -
        (1 - Real.exp (-σ * T) * Real.exp (R * T)) *
          (1 - Real.exp (-R * T) * Real.exp (R * T)) * Real.exp (-R * (x - d)) := by ring
    _ = 0 := by rw [hexp σ, hexp R]; ring

theorem poisson_window_support {σ R d T : ℝ} (hT : 0 ≤ T) :
    tsupport (poisson_window σ R d T) ⊆ Icc d (d + 2 * T) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (poisson_window_left hT h.le)),
    le_of_not_gt (fun h => hx (poisson_window_right hT h.le))⟩

def poisson_laplace (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (w x : ℂ) * Complex.exp (z * (x : ℂ))

private theorem poisson_exp_integral {p d : ℝ} {z : ℂ} (hp : z.re < p) :
    let f := (Ioi d).indicator (fun x : ℝ =>
      Complex.exp ((p * d : ℝ) : ℂ) * Complex.exp ((z - (p : ℂ)) * (x : ℂ)))
    Integrable f ∧ (∫ x : ℝ, f x) = Complex.exp (z * (d : ℂ)) * ((p : ℂ) - z)⁻¹ := by
  dsimp only
  have hneg : (z - (p : ℂ)).re < 0 := by simpa using sub_neg.mpr hp
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_complex_Ioi hneg d).const_mul _), ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi hneg]
  rw [show (p : ℂ) - z = -(z - (p : ℂ)) by ring, ← neg_inv]
  simp only [div_eq_mul_inv, neg_mul, mul_neg, neg_inj]
  rw [← mul_assoc, ← Complex.exp_add]
  have he : ((p * d : ℝ) : ℂ) + (z - (p : ℂ)) * (d : ℂ) = z * (d : ℂ) := by push_cast; ring
  rw [he]

private theorem poisson_base_integral {σ R d : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    Integrable (fun x : ℝ => (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ))) ∧
    poisson_laplace (poisson_base σ R d) z = Complex.exp (z * (d : ℂ)) * poisson_kernel σ R z := by
  obtain ⟨hσi, hσL⟩ := poisson_exp_integral (d := d) hσ
  obtain ⟨hRi, hRL⟩ := poisson_exp_integral (d := d) hR
  have he (x : ℝ) : (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) =
      (Ioi d).indicator (fun u : ℝ => Complex.exp ((σ * d : ℝ) : ℂ) *
        Complex.exp ((z - (σ : ℂ)) * (u : ℂ))) x -
      (Ioi d).indicator (fun u : ℝ => Complex.exp ((R * d : ℝ) : ℂ) *
        Complex.exp ((z - (R : ℂ)) * (u : ℂ))) x := by
    have hex (p : ℝ) : (Real.exp (-p * (x - d)) : ℂ) * Complex.exp (z * (x : ℂ)) =
        Complex.exp ((p * d : ℝ) : ℂ) * Complex.exp ((z - (p : ℂ)) * (x : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    by_cases hx : d < x
    · simp only [indicator_of_mem (show x ∈ Ioi d from hx), poisson_base_eq_exp hx.le,
        Complex.ofReal_sub, sub_mul, hex]
    · simp [indicator_of_notMem (show x ∉ Ioi d from hx), poisson_base_eq_zero (le_of_not_gt hx)]
  refine ⟨(hσi.sub hRi).congr (Eventually.of_forall fun x => (he x).symm), ?_⟩
  unfold poisson_laplace
  simp_rw [he]
  rw [integral_sub hσi hRi, hσL, hRL, ← mul_sub, poisson_kernel]

theorem poisson_window_laplace {σ R d T : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    poisson_laplace (poisson_window σ R d T) z =
      Complex.exp (z * (d : ℂ)) * (1 - Complex.exp ((z - (σ : ℂ)) * (T : ℂ))) *
        (1 - Complex.exp ((z - (R : ℂ)) * (T : ℂ))) * poisson_kernel σ R z := by
  obtain ⟨hi₁, hL₁⟩ := poisson_base_integral (d := d) hσ hR
  obtain ⟨hi₂, hL₂⟩ := poisson_base_integral (d := d + T) hσ hR
  obtain ⟨hi₃, hL₃⟩ := poisson_base_integral (d := d + 2 * T) hσ hR
  let A : ℂ := ((Real.exp (-σ * T) + Real.exp (-R * T) : ℝ) : ℂ)
  let B : ℂ := ((Real.exp (-σ * T - R * T) : ℝ) : ℂ)
  have he (x : ℝ) : (poisson_window σ R d T x : ℂ) * Complex.exp (z * (x : ℂ)) =
      (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) -
        A * ((poisson_base σ R (d + T) x : ℂ) * Complex.exp (z * (x : ℂ))) +
        B * ((poisson_base σ R (d + 2 * T) x : ℂ) * Complex.exp (z * (x : ℂ))) := by
    push_cast [poisson_window, A, B]
    ring
  unfold poisson_laplace at hL₁ hL₂ hL₃ ⊢
  simp_rw [he]
  have hi₄ : Integrable (fun x : ℝ =>
      (poisson_base σ R d x : ℂ) * Complex.exp (z * (x : ℂ)) -
        A * ((poisson_base σ R (d + T) x : ℂ) * Complex.exp (z * (x : ℂ)))) := hi₁.sub (hi₂.const_mul A)
  rw [integral_add hi₄ (hi₃.const_mul B),
    integral_sub hi₁ (hi₂.const_mul A), integral_const_mul, integral_const_mul, hL₁, hL₂, hL₃]
  dsimp [A, B]
  push_cast
  simp_rw [sub_mul]
  have h₂ : z * ((d : ℂ) + T) = z * d + z * T := by ring
  have h₃ : z * ((d : ℂ) + 2 * (T : ℂ)) = z * d + (z * T + z * T) := by ring
  rw [h₂, h₃]
  simp_rw [sub_eq_add_neg, Complex.exp_add]
  ring

private def poisson_length (n : ℕ) : ℝ := (n : ℝ) + 1

private def poisson_shift (n : ℕ) : ℝ := (poisson_length n)⁻¹

private theorem poisson_length_pos (n : ℕ) : 0 < poisson_length n := by
  unfold poisson_length
  positivity

private theorem poisson_shift_pos (n : ℕ) : 0 < poisson_shift n :=
  inv_pos.mpr (poisson_length_pos n)

private theorem poisson_shift_le (n : ℕ) : poisson_shift n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  unfold poisson_length
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem poisson_length_tendsto : Tendsto poisson_length atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem poisson_shift_tendsto : Tendsto poisson_shift atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp poisson_length_tendsto

private def poisson_approximant (σ R : ℝ) (n : ℕ) : ℝ → ℝ :=
  poisson_window σ R (poisson_shift n) (poisson_length n)

private theorem poisson_window_tendsto (σ R x : ℝ) :
    Tendsto (fun n => poisson_approximant σ R n x) atTop (𝓝 (poisson_base σ R 0 x)) := by
  have hc : Continuous (fun d : ℝ => poisson_base σ R d x) := by
    unfold poisson_base
    fun_prop
  refine ((hc.tendsto 0).comp poisson_shift_tendsto).congr' ?_
  filter_upwards [poisson_length_tendsto.eventually (eventually_ge_atTop x)] with n hn
  have hd := (poisson_shift_pos n).le
  have hT := (poisson_length_pos n).le
  simp [poisson_approximant, poisson_window,
    poisson_base_eq_zero (show x ≤ poisson_shift n + poisson_length n by linarith),
    poisson_base_eq_zero (show x ≤ poisson_shift n + 2 * poisson_length n by linarith)]

private theorem poisson_window_laplace_tendsto {σ R : ℝ} {z : ℂ}
    (hσ : z.re < σ) (hR : z.re < R) :
    Tendsto (fun n => poisson_laplace (poisson_approximant σ R n) z) atTop (𝓝 (poisson_kernel σ R z)) := by
  have hcut {v : ℝ} (hv : z.re < v) :
      Tendsto (fun n => Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))) atTop (𝓝 0) := by
    apply Complex.tendsto_exp_nhds_zero_iff.mpr
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re] using tendsto_const_nhds.neg_mul_atTop (sub_neg.mpr hv) poisson_length_tendsto
  have hshift : Tendsto (fun n => Complex.exp (z * (poisson_shift n : ℂ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.mul poisson_shift_tendsto.ofReal).cexp
  have hOne : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := ((hshift.mul (hOne.sub (hcut hσ))).mul
      (hOne.sub (hcut hR))).mul_const (poisson_kernel σ R z)
  simpa [poisson_approximant, poisson_window_laplace hσ hR] using hlim

private theorem poisson_window_laplace_bound {σ R : ℝ} {z : ℂ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : z.re ≤ 1) (n : ℕ) :
    ‖poisson_laplace (poisson_approximant σ R n) z‖ ≤
      (4 * Real.exp 1) * ‖poisson_kernel σ R z‖ := by
  have hcut {v : ℝ} (hv : 1 < v) :
      ‖1 - Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have he : ‖Complex.exp ((z - (v : ℂ)) * (poisson_length n : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.trans hv.le)) (poisson_length_pos n).le
    simpa only [norm_one, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) he
  have hs : ‖Complex.exp (z * (poisson_shift n : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      z.re * poisson_shift n ≤ 1 * poisson_shift n :=
        mul_le_mul_of_nonneg_right hz (poisson_shift_pos n).le
      _ ≤ 1 := by simpa using poisson_shift_le n
  rw [poisson_approximant, poisson_window_laplace (hz.trans_lt hσ) (hz.trans_lt hR)]
  simp only [norm_mul]
  calc
    _ ≤ Real.exp 1 * 2 * 2 * ‖poisson_kernel σ R z‖ := by
      have h₁ := hcut hσ
      have h₂ := hcut hR
      gcongr
    _ = _ := by ring

private theorem poisson_base_bound {σ R d x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) :
    ‖poisson_base σ R d x‖ ≤ Real.exp (-σ * (x - d)) := by
  unfold poisson_base
  have hmax : 0 ≤ max 0 (x - d) := le_max_left _ _
  have hp : Real.exp (-R * max 0 (x - d)) ≤ Real.exp (-σ * max 0 (x - d)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσR) hmax)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
  exact (sub_le_self _ (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr hσ)))

private theorem poisson_window_bound {σ R d T x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) (hT : 0 ≤ T) :
    ‖poisson_window σ R d T x‖ ≤ 4 * Real.exp (-σ * (x - d)) := by
  let A := Real.exp (-σ * T)
  let B := Real.exp (-R * T)
  let E := Real.exp (σ * T)
  let F := Real.exp (-σ * (x - d))
  have hBA : B ≤ A := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσR) hT)
  have hAE : A * E = 1 := by
    dsimp [A, E]
    rw [← Real.exp_add, show -σ * T + σ * T = 0 by ring, Real.exp_zero]
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hF : 0 ≤ F := (Real.exp_pos _).le
  unfold poisson_window
  rw [show Real.exp (-σ * T - R * T) = A * B by
    dsimp [A, B]
    simp only [sub_eq_add_neg, Real.exp_add, neg_mul]]
  calc
    _ ≤ ‖poisson_base σ R d x‖ + (A + B) * ‖poisson_base σ R (d + T) x‖ +
        A * B * ‖poisson_base σ R (d + 2 * T) x‖ := by
      refine (norm_add_le _ _).trans ?_
      have h₁ := norm_sub_le (poisson_base σ R d x) ((A + B) * poisson_base σ R (d + T) x)
      rw [norm_mul, Real.norm_eq_abs (A + B), abs_of_nonneg (by positivity)] at h₁
      rw [norm_mul, Real.norm_eq_abs (A * B), abs_of_nonneg (by positivity)]
      exact add_le_add h₁ le_rfl
    _ ≤ F + (A + A) * (E * F) + A * A * (E ^ 2 * F) := by
      have h₁ := poisson_base_bound (d := d) (x := x) hσ hσR
      have h₂ := poisson_base_bound (d := d + T) (x := x) hσ hσR
      have h₃ := poisson_base_bound (d := d + 2 * T) (x := x) hσ hσR
      rw [poisson_exp_shift σ x d T] at h₂
      rw [poisson_exp_shift_twice] at h₃
      change ‖poisson_base σ R d x‖ ≤ F at h₁
      change ‖poisson_base σ R (d + T) x‖ ≤ E * F at h₂
      change ‖poisson_base σ R (d + 2 * T) x‖ ≤ E ^ 2 * F at h₃
      gcongr
    _ = F + 2 * (A * E) * F + (A * E) ^ 2 * F := by ring
    _ = _ := by rw [hAE]; ring

private theorem poisson_approximant_bound {σ R x : ℝ} (hσ : 0 ≤ σ) (hσR : σ ≤ R) (n : ℕ) :
    ‖poisson_approximant σ R n x‖ ≤ (4 * Real.exp σ) * Real.exp (-σ * x) := by
  refine (poisson_window_bound hσ hσR (poisson_length_pos n).le).trans ?_
  rw [show -σ * (x - poisson_shift n) = σ * poisson_shift n + -σ * x by ring, Real.exp_add]
  have h : Real.exp (σ * poisson_shift n) ≤ Real.exp σ :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (poisson_shift_le n) hσ)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos (-σ * x)).le)
    (show (0 : ℝ) ≤ 4 by norm_num)]

private theorem poisson_laplace_dominated {ι : Type*} {m z : ι → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1) (n : ℕ) (i : ι) :
    ‖m i * poisson_laplace (poisson_approximant σ R n) (z i)‖ ≤
      (4 * Real.exp 1) * ‖m i * poisson_kernel σ R (z i)‖ := by
  by_cases hi : m i = 0
  · simp [hi]
  · simpa only [norm_mul, mul_left_comm] using
      mul_le_mul_of_nonneg_left (poisson_window_laplace_bound hσ hR (hz i hi) n) (norm_nonneg (m i))

private theorem poisson_laplace_sum_tendsto {ι : Type*} {m z : ι → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hR : 1 < R) (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1)
    (hs : Summable (fun i => ‖m i * poisson_kernel σ R (z i)‖)) :
    Tendsto (fun n => ∑' i, m i * poisson_laplace (poisson_approximant σ R n) (z i)) atTop
      (𝓝 (∑' i, m i * poisson_kernel σ R (z i))) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (4 * Real.exp 1))
  · intro i
    by_cases hi : m i = 0
    · simp [hi]
    · exact (poisson_window_laplace_tendsto ((hz i hi).trans_lt hσ)
        ((hz i hi).trans_lt hR)).const_mul _
  · exact Eventually.of_forall (poisson_laplace_dominated hσ hR hz)

private theorem poisson_sample_sum_tendsto {ι : Type*} {c : ι → ℂ} {x : ι → ℝ} {σ R : ℝ}
    (hσ : 0 ≤ σ) (hσR : σ ≤ R)
    (hc : Summable (fun i => ‖c i * (Real.exp (-σ * x i) : ℂ)‖)) :
    Tendsto (fun n => ∑' i, c i * (poisson_approximant σ R n (x i) : ℂ)) atTop
      (𝓝 (∑' i, c i * (poisson_base σ R 0 (x i) : ℂ))) := by
  apply tendsto_tsum_of_dominated_convergence (hc.mul_left (4 * Real.exp σ))
  · exact fun i => (poisson_window_tendsto σ R (x i)).ofReal.const_mul _
  · apply Eventually.of_forall
    intro n i
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _), mul_left_comm (4 * Real.exp σ)]
    exact mul_le_mul_of_nonneg_left (poisson_approximant_bound hσ hσR n) (norm_nonneg _)

theorem poisson_explicit_of_compact {ι κ : Type*} {c : ℕ → ℂ} {x : ℕ → ℝ}
    {m z : ι → ℂ} {t : κ → ℂ} {σ R : ℝ}
    (hσ : 1 < σ) (hσR : σ ≤ R)
    (hz : ∀ i, m i ≠ 0 → (z i).re ≤ 1) (ht : ∀ i, (t i).re ≤ 1)
    (hc : Summable (fun i => ‖c i * (Real.exp (-σ * x i) : ℂ)‖))
    (hsZ : Summable (fun i => ‖m i * poisson_kernel σ R (z i)‖))
    (hsT : Summable (fun i => ‖poisson_kernel σ R (t i)‖))
    (hcompact : ∀ (w : ℝ → ℝ), Continuous w → ∀ {a b : ℝ}, 0 < a → tsupport w ⊆ Icc a b →
      Summable (fun i => ‖m i * poisson_laplace w (z i)‖) →
      (∑' i, c i * (w (x i) : ℂ)) =
        -(∑' i, poisson_laplace w (t i)) - ∑' i, m i * poisson_laplace w (z i)) :
    (∑' i, c i * (poisson_base σ R 0 (x i) : ℂ)) =
      -(∑' i, poisson_kernel σ R (t i)) - ∑' i, m i * poisson_kernel σ R (z i) := by
  have hR := hσ.trans_le hσR
  have hl := poisson_sample_sum_tendsto (x := x) (by linarith : 0 ≤ σ) hσR hc
  have hZ := poisson_laplace_sum_tendsto hσ hR hz hsZ
  have hT := poisson_laplace_sum_tendsto (m := fun _ => (1 : ℂ)) hσ hR (fun i _ => ht i)
    (by simpa only [one_mul] using hsT)
  simp only [one_mul] at hT
  refine tendsto_nhds_unique hl ((hT.neg.sub hZ).congr fun n => ?_)
  have hbound := poisson_laplace_dominated hσ hR hz n
  have hsum := (hsZ.mul_left (4 * Real.exp 1)).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact (hcompact _ (poisson_window_continuous _ _ _ _) (poisson_shift_pos n)
    (poisson_window_support (poisson_length_pos n).le) hsum).symm

private def poisson_digamma (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

private theorem poisson_log_gamma_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (poisson_digamma x) x := by
  have hg := (Complex.hasDerivAt_Gamma_of_re_pos (s := (x : ℂ)) (by simpa using hx))
  have hr : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    rw [hg.deriv]
    simpa only [Complex.Gamma_ofReal, Complex.ofReal_re] using hg.real_of_complex
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have hh : HasDerivAt (Real.log ∘ Real.Gamma)
      ((deriv Complex.Gamma (x : ℂ)).re / Real.Gamma x) x := hr.log hG
  simpa only [poisson_digamma, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,
    Complex.div_ofReal_re] using hh

private theorem poisson_digamma_mono : MonotoneOn poisson_digamma (Ioi 0) := by
  have hm := Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx =>
    (poisson_log_gamma_deriv (mem_Ioi.mp hx)).differentiableAt
  intro x hx y hy hxy
  simpa only [(poisson_log_gamma_deriv (mem_Ioi.mp hx)).deriv,
    (poisson_log_gamma_deriv (mem_Ioi.mp hy)).deriv] using hm hx hy hxy

private theorem poisson_digamma_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    poisson_digamma (x + n) = poisson_digamma x + ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ := by
  have hn (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have he := congrArg Complex.re (Complex.digamma_apply_add_nat hn n)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv,
    Complex.add_re, Complex.re_sum, Complex.ofReal_re] at he
  exact he

private theorem poisson_digamma_gap_tendsto {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Tendsto (fun n : ℕ => poisson_digamma (y + n) - poisson_digamma (x + n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (y - x)
  have hupper (n : ℕ) : poisson_digamma (y + n) - poisson_digamma (x + n) ≤ (k : ℝ) / (x + n) := by
    have hn : 0 < x + (n : ℝ) := by positivity
    have hy : 0 < y + (n : ℝ) := by linarith
    have hkn : 0 < x + (n : ℝ) + (k : ℝ) := by positivity
    have hmono := poisson_digamma_mono (mem_Ioi.mpr hy) (mem_Ioi.mpr hkn)
      (show y + (n : ℝ) ≤ x + n + k by linarith)
    rw [poisson_digamma_step hn] at hmono
    calc
      _ ≤ ∑ j ∈ Finset.range k, (x + (n : ℝ) + (j : ℝ))⁻¹ := by linarith
      _ ≤ ∑ _j ∈ Finset.range k, (x + (n : ℝ))⁻¹ := by
        exact Finset.sum_le_sum fun j _ => inv_anti₀ hn (le_add_of_nonneg_right (Nat.cast_nonneg j))
      _ = _ := by simp [div_eq_mul_inv]
  have hlow (n : ℕ) : 0 ≤ poisson_digamma (y + n) - poisson_digamma (x + n) := by
    apply sub_nonneg.mpr
    apply poisson_digamma_mono
    · exact mem_Ioi.mpr (by positivity)
    · exact mem_Ioi.mpr (by linarith : 0 < y + (n : ℝ))
    · exact add_le_add hxy le_rfl
  have ht : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (k : ℝ))
    hlow hupper

private theorem poisson_digamma_series {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : Summable (fun n : ℕ => (x + (n : ℝ))⁻¹ - (y + (n : ℝ))⁻¹)) :
    (∑' n : ℕ, ((x + (n : ℝ))⁻¹ - (y + (n : ℝ))⁻¹)) = poisson_digamma y - poisson_digamma x := by
  have h := (tendsto_const_nhds (x := poisson_digamma y - poisson_digamma x)).sub
    (poisson_digamma_gap_tendsto hx hxy)
  simp only [sub_zero] at h
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  refine h.congr fun n => ?_
  rw [Finset.sum_sub_distrib, poisson_digamma_step hx, poisson_digamma_step (hx.trans_le hxy)]
  ring

private theorem poisson_kernel_div {σ R : ℝ} {z : ℂ} (hσ : z.re < σ) (hR : z.re < R) :
    poisson_kernel σ R z = ((R : ℂ) - σ) / (((σ : ℂ) - z) * ((R : ℂ) - z)) := by
  have hh {p : ℝ} (hp : z.re < p) : (p : ℂ) - z ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  unfold poisson_kernel
  field_simp [hh hσ, hh hR]; ring

private theorem poisson_square_norm {a p : ℝ} {z : ℂ} (ha : 0 < a) (hp : a ≤ p - z.re) :
    a ^ 2 + z.im ^ 2 ≤ ‖(p : ℂ) - z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p - z.re + a by linarith)]

private theorem poisson_kernel_norm_le {σ R a : ℝ} {z : ℂ} (ha : 0 < a)
    (hσ : a ≤ σ - z.re) (hR : a ≤ R - z.re) :
    ‖poisson_kernel σ R z‖ ≤ |R - σ| / (a ^ 2 + z.im ^ 2) := by
  rw [poisson_kernel_div (by linarith : z.re < σ) (by linarith : z.re < R), norm_div, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg z.im)
  apply div_le_div_of_nonneg_left (abs_nonneg _) h
  rcases le_total ‖(σ : ℂ) - z‖ ‖(R : ℂ) - z‖ with hle | hle
  · exact (poisson_square_norm ha hσ).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  · exact (poisson_square_norm ha hR).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem poisson_zero_envelope {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    Summable (fun z : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℝ) * (C / (A ^ 2 + z.val.im ^ 2))) := by
  let K (t : ℝ) := C / (A ^ 2 + t ^ 2)
  have h₀ : 0 < C / A ^ 2 := div_pos hC (sq_pos_of_pos hA)
  have h₁ : 0 < C / A := div_pos hC hA
  have hK (t : ℝ) (_ : 0 ≤ t) : 0 ≤ K t := div_nonneg hC.le (by positivity)
  have hK₀ (t : ℝ) (_ : 0 ≤ t) : K t ≤ C / A ^ 2 :=
    div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hA) (le_add_of_nonneg_right (sq_nonneg t))
  have hK₁ (t : ℝ) (ht : 0 < t) : K t ≤ (C / A) / t := by
    rw [div_div]
    have hd : A * t ≤ A ^ 2 + t ^ 2 := by
      nlinarith only [sq_nonneg (A - t), mul_nonneg hA.le ht.le]
    exact div_le_div_of_nonneg_left hC.le (mul_pos hA ht) hd
  have hK₂ (t : ℝ) (ht : 0 < t) : K t ≤ C / t ^ 2 :=
    div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht) (le_add_of_nonneg_left (sq_nonneg A))
  have hs := (spectrum_weighted_tsum_le χ hχ 0 K h₀ h₁ hC hK hK₀ hK₁ hK₂).1
  simpa only [K, sub_zero, sq_abs] using hs

private def poisson_multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then (analyticOrderNatAt χ.LFunction z : ℂ) else 0

private theorem poisson_multiplicity_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) :
    poisson_multiplicity χ z * W z = GoldbachR581.dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hs : z.re ∈ Ioo (0 : ℝ) 1
  · have hne : z ≠ 1 := by intro he; simpa [he] using hs.2
    have ha := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (Or.inl hne)
    by_cases hz : χ.LFunction z = 0
    · have hfinite : analyticOrderAt χ.LFunction z ≠ ⊤ := by
        intro he
        exact (GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z) (by rw [ha.meromorphicOrderAt_eq, he]; rfl)
      have hm : GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
        apply WithTop.coe_injective
        rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfinite]
        simp
      simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs, hs.1, hs.2, hz, hm]
    · have hm : GoldbachR581.dirichletOrder χ z = 0 := by
        simp [GoldbachR581.dirichletOrder, GoldbachR581.order_eq_zero_of_analytic_nonzero ha hz]
      simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs, hz, hm]
  · simp [poisson_multiplicity, GoldbachR581.dirichletCriticalZeroTerm, hs,
      show ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from fun h => hs ⟨h.1, h.2.1⟩]

private theorem poisson_kernel_sum_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    Summable (fun z : ℂ => ‖poisson_multiplicity χ z * poisson_kernel σ R z‖) := by
  classical
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) *
    ((|R - σ| + 1) / ((σ - 1) ^ 2 + z.im ^ 2))
  have hS : Summable (S.indicator G) := (summable_subtype_iff_indicator (s := S)).mp
    (poisson_zero_envelope hχ (A := σ - 1) (C := |R - σ| + 1) (by linarith) (by positivity))
  refine hS.of_nonneg_of_le (fun z => norm_nonneg _) fun z => ?_
  by_cases hz : z ∈ S
  · have hz' : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
    rw [poisson_multiplicity, ite_eq_left hz', norm_mul, Complex.norm_natCast, indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (poisson_kernel_norm_le (a := σ - 1) (by linarith) (by linarith [hz'.2.1])
      (by linarith [hz'.2.1])).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have hn : ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
    simp [poisson_multiplicity, hn, indicator_of_notMem hz]

private def poisson_parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := by
  classical
  exact if χ.Even then 0 else 1

private theorem poisson_parity_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) : 0 ≤ poisson_parity χ := by
  classical
  unfold poisson_parity
  split_ifs <;> norm_num

private theorem poisson_trivial_zero {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    GoldbachR581.dirichletTrivialZero χ n = -((poisson_parity χ + 2 * (n : ℝ) : ℝ) : ℂ) := by
  classical
  by_cases he : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero, poisson_parity, hq, he, add_comm]

private theorem poisson_trivial_sum_norm {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    Summable (fun n : ℕ => ‖poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)‖) := by
  have hs : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine (hs.mul_left |R - σ|).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [poisson_trivial_zero hq]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hχ := poisson_parity_nonneg χ
  have hB : 0 < (n : ℝ) + 1 := by positivity
  have h := poisson_kernel_norm_le (σ := σ) (R := R)
    (z := -((poisson_parity χ + 2 * (n : ℝ) : ℝ) : ℂ)) hB
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
    (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)
  simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), div_eq_mul_inv] using h

private theorem poisson_euler_term {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℝ) (n : ℕ) :
    LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) n =
      SmoothingLimit.smoothlimit_gm_coefficient χ n * (Real.exp (-p * Real.log (n : ℝ)) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [SmoothingLimit.smoothlimit_gm_coefficient]
  · have hf : SmoothingLimit.smoothlimit_gm_coefficient χ 0 = 0 := by
      simp [SmoothingLimit.smoothlimit_gm_coefficient]
    have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      Complex.ofReal_exp]
    push_cast
    ring_nf

private theorem poisson_euler_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) n) :=
  χ.LSeriesSummable_twist_vonMangoldt (s := (p : ℂ)) (by simpa using hp)

private theorem poisson_euler_logderiv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ} (hp : 1 < p) :
    LSeries (SmoothingLimit.smoothlimit_gm_coefficient χ) (p : ℂ) = -logDeriv χ.LFunction (p : ℂ) := by
  have ht : 1 < (p : ℂ).re := by simpa using hp
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries ht, χ.LFunction_eq_LSeries ht, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq ht

private theorem poisson_euler_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hR : 1 < R) :
    (∑' n : ℕ, SmoothingLimit.smoothlimit_gm_coefficient χ n *
      (poisson_base σ R 0 (Real.log (n : ℝ)) : ℂ)) =
      -logDeriv χ.LFunction (σ : ℂ) + logDeriv χ.LFunction (R : ℂ) := by
  have h (n : ℕ) : SmoothingLimit.smoothlimit_gm_coefficient χ n *
      (poisson_base σ R 0 (Real.log (n : ℝ)) : ℂ) =
     LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (σ : ℂ) n -
      LSeries.term (SmoothingLimit.smoothlimit_gm_coefficient χ) (R : ℂ) n := by
    rw [poisson_base_eq_exp (Real.log_natCast_nonneg n), sub_zero, Complex.ofReal_sub, mul_sub,
      poisson_euler_term χ σ n, poisson_euler_term χ R n]
  simp_rw [h]
  rw [(poisson_euler_summable χ hσ).tsum_sub (poisson_euler_summable χ hR)]
  change LSeries _ (σ : ℂ) - LSeries _ (R : ℂ) = _
  rw [poisson_euler_logderiv χ hσ, poisson_euler_logderiv χ hR, sub_neg_eq_add]

private theorem poisson_explicit_actual {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z) =
      logDeriv χ.LFunction (σ : ℂ) - logDeriv χ.LFunction (R : ℂ) -
        ∑' n : ℕ, poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n) := by
  have hc := (poisson_euler_summable χ hσ).norm
  simp_rw [poisson_euler_term] at hc
  have hz (z : ℂ) (h : poisson_multiplicity χ z ≠ 0) : z.re ≤ 1 := by
    classical
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact hz.2.1.le
    · exact (h (by simp [poisson_multiplicity, hz])).elim
  have ht (n : ℕ) : (GoldbachR581.dirichletTrivialZero χ n).re ≤ 1 :=
    (GoldbachR581.dirichletTrivialZero_re_nonpos χ n).trans (by norm_num)
  have hf := poisson_explicit_of_compact hσ hσR hz ht hc (poisson_kernel_sum_norm hχ hσ hσR)
    (poisson_trivial_sum_norm hq χ hσ hσR)
  have he := hf (by
    intro w hw a b ha hs hsum
    let v : ℝ → ℂ := fun x => (w x : ℂ)
    have hv : Continuous v := Complex.continuous_ofReal.comp hw
    have hsv : tsupport v ⊆ Icc a b := by
      refine (closure_mono ?_).trans hs
      intro x hx hwx
      exact hx (by simp [v, hwx])
    have hW : SmoothingLimit.smoothlimit_laplace v = poisson_laplace w := rfl
    have hsum' : Summable (fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ
        (SmoothingLimit.smoothlimit_laplace v) z‖) := by
      simpa only [hW, ← poisson_multiplicity_term] using hsum
    have he := SmoothingLimit.smoothlimit_gm_continuous_formula hgrh hχ hv ha hsv hsum'
    simpa only [SmoothingLimit.smoothlimit_primeSum, v, hq, ite_false, hW, zero_sub,
      ← poisson_multiplicity_term] using he)
  rw [poisson_euler_sum χ hσ (hσ.trans_le hσR)] at he
  linear_combination he

private theorem poisson_trivial_real_term {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    (σ R : ℝ) (n : ℕ) :
    (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re =
      (1 / 2) * ((((σ + poisson_parity χ) / 2) + (n : ℝ))⁻¹ -
        (((R + poisson_parity χ) / 2) + (n : ℝ))⁻¹) := by
  simp only [poisson_kernel, poisson_trivial_zero hq, sub_neg_eq_add, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re]
  have he (p : ℝ) : p + (poisson_parity χ + 2 * (n : ℝ)) =
      2 * ((p + poisson_parity χ) / 2 + (n : ℝ)) := by ring
  rw [he σ, he R, mul_inv_rev, mul_inv_rev]
  ring

private theorem poisson_trivial_real_tsum {q : ℕ} (hq : q ≠ 1) (χ : DirichletCharacter ℂ q)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' n : ℕ, poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re =
      (logDeriv χ.gammaFactor (R : ℂ)).re - (logDeriv χ.gammaFactor (σ : ℂ)).re := by
  classical
  let u := (σ + poisson_parity χ) / 2
  let v := (R + poisson_parity χ) / 2
  let f (n : ℕ) := (u + (n : ℝ))⁻¹ - (v + (n : ℝ))⁻¹
  have hu : 0 < u := by dsimp [u]; linarith [poisson_parity_nonneg χ]
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have ht := (poisson_trivial_sum_norm hq χ hσ hσR).of_norm
  have ht' : Summable (fun n : ℕ => (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re) :=
    Complex.reCLM.summable ht
  have hterm (n : ℕ) : (poisson_kernel σ R (GoldbachR581.dirichletTrivialZero χ n)).re = (1 / 2) * f n :=
    poisson_trivial_real_term hq χ σ R n
  have hf : Summable f := ((ht'.congr hterm).mul_left (2 : ℝ)).congr (fun n => by ring)
  have hΓ {p : ℝ} (hp : 0 < p) : (logDeriv χ.gammaFactor (p : ℂ)).re =
      (-(Complex.log (Real.pi : ℂ)).re + poisson_digamma ((p + poisson_parity χ) / 2)) / 2 := by
    rw [GoldbachR581.logDeriv_gammaFactor_eq_digamma
      (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (z := (p : ℂ)) (by simpa using hp))]
    have he : ((p : ℂ) + (if χ.Even then (0 : ℂ) else 1)) / 2 =
        (((p + poisson_parity χ) / 2 : ℝ) : ℂ) := by
      by_cases hp : χ.Even <;> simp [poisson_parity, hp]
    rw [he, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, poisson_digamma]
  rw [Complex.re_tsum ht, tsum_congr hterm, hf.tsum_mul_left, poisson_digamma_series hu huv hf,
    hΓ (by linarith : 0 < σ), hΓ (by linarith : 0 < R)]
  dsimp [u, v]
  ring

theorem poisson_completed_logderiv {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) {p : ℝ} (hp : 1 < p) :
    logDeriv (DirichletCharacter.completedLFunction χ) (p : ℂ) =
      logDeriv χ.LFunction (p : ℂ) + logDeriv χ.gammaFactor (p : ℂ) := by
  have hp' : 1 < (p : ℂ).re := by simpa using hp
  have hne : (p : ℂ) ≠ 1 := fun h => by simp [h] at hp'
  have hG := GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hp')
  have hD : Differentiable ℂ (fun z => (χ.gammaFactor z)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hΓd : DifferentiableAt ℂ χ.gammaFactor (p : ℂ) := by
    have h := (hD (p : ℂ)).inv (inv_ne_zero hG)
    change DifferentiableAt ℂ (fun z => ((χ.gammaFactor z)⁻¹)⁻¹) (p : ℂ) at h
    simpa only [inv_inv] using h
  have hl : χ.LFunction = (fun z => DirichletCharacter.completedLFunction χ z / χ.gammaFactor z) :=
    funext (fun z => χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hq))
  have he : logDeriv χ.LFunction (p : ℂ) =
      logDeriv (DirichletCharacter.completedLFunction χ) (p : ℂ) - logDeriv χ.gammaFactor (p : ℂ) := by
    rw [hl, logDeriv_fun_div (p : ℂ) (χ.completedLFunction_ne_zero_of_one_le_re (Or.inr hne) hp'.le)
      hG (χ.differentiableAt_completedLFunction _ (Or.inr hq) (Or.inl hne)) hΓd]
  linear_combination -he

def poisson_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℝ) : ℝ :=
  ∑' z : spectrum_zeros χ,
    (analyticOrderNatAt χ.LFunction z.val : ℝ) * (A / (A ^ 2 + z.val.im ^ 2))

private theorem poisson_critical_transfer {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    let k := fun z : spectrum_zeros χ =>
      (analyticOrderNatAt χ.LFunction z.val : ℂ) * poisson_kernel σ R z.val
    Summable k ∧ (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z) = ∑' z, k z := by
  classical
  dsimp only
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let F (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℂ) * poisson_kernel σ R z
  have hterm (z : ℂ) : poisson_multiplicity χ z * poisson_kernel σ R z = S.indicator F z := by
    by_cases hz : z ∈ S
    · have hr : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
      simp [F, poisson_multiplicity, hr, indicator_of_mem hz]
    · have hr : ¬ (0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
      simp [poisson_multiplicity, hr, indicator_of_notMem hz]
  have hs := (poisson_kernel_sum_norm hχ hσ hσR).of_norm.congr hterm
  simp_rw [hterm]
  refine ⟨(summable_subtype_iff_indicator (s := S)).2 hs, ?_⟩
  rw [← tsum_subtype]
  rfl

private theorem poisson_inverse_re {z : ℂ} (hz : z.re = 1 / 2) (p : ℝ) :
    (((p : ℂ) - z)⁻¹).re = (p - 1 / 2) / ((p - 1 / 2) ^ 2 + z.im ^ 2) := by
  simp [Complex.inv_re, Complex.normSq_apply, hz, pow_two]

private theorem poisson_critical_real_tsum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    (∑' z : ℂ, poisson_multiplicity χ z * poisson_kernel σ R z).re =
      poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) := by
  obtain ⟨hs, ht⟩ := poisson_critical_transfer hχ hσ hσR
  rw [ht, Complex.re_tsum hs]
  have he (z : spectrum_zeros χ) :
      ((analyticOrderNatAt χ.LFunction z.val : ℂ) * poisson_kernel σ R z.val).re =
        (analyticOrderNatAt χ.LFunction z.val : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + z.val.im ^ 2)) -
        (analyticOrderNatAt χ.LFunction z.val : ℝ) *
          ((R - 1 / 2) / ((R - 1 / 2) ^ 2 + z.val.im ^ 2)) := by
    have hz : z.val.re = 1 / 2 := GoldbachR581.Triangular.re_eq_half_of_grh hgrh hχ
      z.property.1 z.property.2.1 z.property.2.2
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      poisson_kernel, Complex.sub_re, poisson_inverse_re hz, mul_sub]
  simp_rw [he]
  exact (poisson_zero_envelope hχ (A := σ - 1 / 2) (C := σ - 1 / 2) (by linarith) (by linarith)).tsum_sub
    (poisson_zero_envelope hχ (A := R - 1 / 2) (C := R - 1 / 2) (by linarith) (by linarith))

private theorem poisson_difference_ordered {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hσR : σ ≤ R) :
    poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re -
        (logDeriv (DirichletCharacter.completedLFunction χ) (R : ℂ)).re := by
  have h := congrArg Complex.re (poisson_explicit_actual hq hχ hgrh hσ hσR)
  simp only [Complex.sub_re] at h
  rw [poisson_critical_real_tsum hχ hgrh hσ hσR, poisson_trivial_real_tsum hq χ hσ hσR] at h
  rw [poisson_completed_logderiv hq χ hσ, poisson_completed_logderiv hq χ (hσ.trans_le hσR),
    Complex.add_re, Complex.add_re]
  linarith only [h]

theorem poisson_difference {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : q ≠ 1) (hχ : χ.IsPrimitive) (hgrh : SmoothingLimit.smoothlimit_grh)
    {σ R : ℝ} (hσ : 1 < σ) (hR : 1 < R) :
    poisson_mass χ (σ - 1 / 2) - poisson_mass χ (R - 1 / 2) =
      (logDeriv (DirichletCharacter.completedLFunction χ) (σ : ℂ)).re -
        (logDeriv (DirichletCharacter.completedLFunction χ) (R : ℂ)).re := by
  rcases le_total σ R with h | h
  · exact poisson_difference_ordered hq hχ hgrh hσ h
  · linarith only [poisson_difference_ordered hq hχ hgrh hR h]

end DirichletPoisson

end

namespace PrimitiveQuadratic

open MeasureTheory
open scoped BigOperators

noncomputable def primitive_beta (z : ℂ) : ℂ :=
  ((z + 1) * (z + 2))⁻¹

private theorem primitive_beta_polynomial (t : ℝ) :
    ((193 / 100 : ℝ) ^ 2 + t ^ 2) ^ 2 ≤
      ((3 / 2 : ℝ) ^ 2 + t ^ 2) * ((5 / 2 : ℝ) ^ 2 + t ^ 2) := by
  nlinarith only [sq_nonneg t]

theorem primitive_beta_norm_le (z : ℂ) (hz : z.re = 1 / 2) :
    ‖primitive_beta z‖ ≤ 1 / ((193 / 100 : ℝ) ^ 2 + z.im ^ 2) := by
  have hnorm : (193 / 100 : ℝ) ^ 2 + z.im ^ 2 ≤ ‖(z + 1) * (z + 2)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
    simpa only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, show (2 : ℂ).re = (2 : ℝ) by norm_num,
      show (2 : ℂ).im = 0 by norm_num, add_zero, hz, pow_two,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num] using primitive_beta_polynomial z.im
  rw [primitive_beta, norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hnorm

end PrimitiveQuadratic
end
