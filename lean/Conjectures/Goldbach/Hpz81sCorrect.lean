import Mathlib

namespace Hpz81sCorrectAux

private lemma norm_exp_I_sub_one (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (t / 2)
      have h1 : 2 * (t / 2) = t := by ring
      rw [h1] at h2
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have habs : |Real.sin (t / 2)| ^ 2 = Real.sin (t / 2) ^ 2 := sq_abs _
    nlinarith [hcos, hsin, habs]
  have h1 : 0 ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (t / 2)| := mul_nonneg (by norm_num) (abs_nonneg _)
  nlinarith

private lemma norm_exp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  rw [norm_exp_I_sub_one]
  have h : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma abs_arg_le_of_unit (z : ℂ) (hz : ‖z‖ = 1) :
    |Complex.arg z| ≤ (Real.pi / 2) * ‖z - 1‖ := by
  set θ : ℝ := Complex.arg z
  have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  have hnorm : ‖z - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [← hz_eq]
    exact norm_exp_I_sub_one θ
  have hθ_le : |θ| ≤ Real.pi :=
    abs_le.mpr ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩
  have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
    by_cases h0 : 0 ≤ θ / 2
    · rw [abs_of_nonneg h0]
      have hle : θ / 2 ≤ Real.pi := by linarith [abs_of_nonneg h0, hhalf_le, Real.pi_pos]
      exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hle)).symm
    · have hlt : θ / 2 < 0 := lt_of_not_ge h0
      rw [abs_of_neg hlt, Real.sin_neg]
      have hpos : 0 ≤ -(θ / 2) := by linarith
      have hle : -(θ / 2) ≤ Real.pi := by linarith [abs_of_neg hlt, hhalf_le, Real.pi_pos]
      have hsn : 0 ≤ Real.sin (-(θ / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
      rw [Real.sin_neg] at hsn
      have hneg : Real.sin (θ / 2) ≤ 0 := by linarith
      exact (abs_of_nonpos hneg).symm
  have hjordan : 2 / Real.pi * |θ / 2| ≤ Real.sin |θ / 2| :=
    Real.mul_le_sin (abs_nonneg _) hhalf_le
  rw [hsin_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hjordan
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : Real.pi * (2 / Real.pi * (|θ| / 2)) ≤ Real.pi * |Real.sin (θ / 2)| :=
    mul_le_mul_of_nonneg_left hjordan (le_of_lt hpi)
  have hsimp : Real.pi * (2 / Real.pi * (|θ| / 2)) = |θ| := by
    field_simp [ne_of_gt hpi]
  rw [hsimp] at hmul
  rw [hnorm]
  linarith

private lemma real_eq_zero_of_exp_I_eq_one {s : ℝ}
    (hexp : Complex.exp ((s : ℂ) * Complex.I) = 1) (hsmall : |s| < 2 * Real.pi) : s = 0 := by
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcast : (s : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℂ) := by
    apply mul_right_cancel₀ hI
    calc
      (s : ℂ) * Complex.I = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      _ = ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
  have hs : s = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_inj.mp (by simpa using hcast)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have habs : |s| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hs, abs_mul, abs_of_pos h2pi]
    have hge : 2 * Real.pi ≤ |s| := by
      rw [habs]
      nlinarith [Real.pi_pos]
    linarith
  rw [hs, hk0]
  simp

end Hpz81sCorrectAux

theorem Conjectures.Goldbach.Hpz81sCorrect : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (g : ZMod n → ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 1/10 →
      (∀ x, ‖g x‖ = 1) → (∀ x y, ‖g (x+y) - g x*g y‖ ≤ δ) →
      ∃ h : ZMod n → ℂ, (∀ x, ‖h x‖ = 1) ∧ (∀ x y, h (x+y) = h x*h y) ∧
        ∀ x, ‖h x - g x‖ ≤ 2*δ) := by
  classical
  intro n hn g δ hδ0 hδ10 hg_norm hg_mul
  have hg_ne : ∀ x, g x ≠ 0 := fun x hx => by
    have := hg_norm x
    rw [hx, norm_zero] at this
    norm_num at this
  let c : ZMod n → ZMod n → ℂ := fun x y => g (x + y) * (g x * g y)⁻¹
  have hc_norm : ∀ x y, ‖c x y‖ = 1 := by
    intro x y
    simp [c, hg_norm]
  have hc_close : ∀ x y, ‖c x y - 1‖ ≤ δ := by
    intro x y
    have hfact : c x y - 1 = (g (x + y) - g x * g y) * (g x * g y)⁻¹ := by
      dsimp only [c]
      rw [sub_mul, mul_inv_cancel₀ (mul_ne_zero (hg_ne x) (hg_ne y))]
    rw [hfact, norm_mul, norm_inv, norm_mul, hg_norm x, hg_norm y]
    simp [hg_mul x y]
  let θ : ZMod n → ZMod n → ℝ := fun x y => Complex.arg (c x y)
  have hexp_θ : ∀ x y, Complex.exp ((θ x y : ℂ) * Complex.I) = c x y := by
    intro x y
    have h := Complex.norm_mul_exp_arg_mul_I (c x y)
    rw [hc_norm x y, Complex.ofReal_one, one_mul] at h
    exact h
  have hθ_bound : ∀ x y, |θ x y| ≤ 2 * δ := by
    intro x y
    have h1 : |θ x y| ≤ (Real.pi / 2) * ‖c x y - 1‖ :=
      Hpz81sCorrectAux.abs_arg_le_of_unit (c x y) (hc_norm x y)
    have h2 : (Real.pi / 2) * ‖c x y - 1‖ ≤ (Real.pi / 2) * δ :=
      mul_le_mul_of_nonneg_left (hc_close x y) (by linarith [Real.pi_pos])
    have h3 : (Real.pi / 2) * δ ≤ 2 * δ :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hδ0
    exact le_trans h1 (le_trans h2 h3)
  have hcocycle : ∀ x y z : ZMod n, θ x y + θ (x + y) z = θ y z + θ x (y + z) := by
    intro x y z
    set s : ℝ := θ x y + θ (x + y) z - θ y z - θ x (y + z)
    have hexp_s : Complex.exp ((s : ℂ) * Complex.I) = 1 := by
      have hsplit : (s : ℂ) * Complex.I =
          ((θ x y : ℂ) * Complex.I + (θ (x + y) z : ℂ) * Complex.I) -
          ((θ y z : ℂ) * Complex.I + (θ x (y + z) : ℂ) * Complex.I) := by
        dsimp only [s]; push_cast; ring
      rw [hsplit, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
          hexp_θ, hexp_θ, hexp_θ, hexp_θ]
      have heq : c x y * c (x + y) z = c y z * c x (y + z) := by
        dsimp only [c]
        have h1 := hg_ne x; have h2 := hg_ne y; have h3 := hg_ne z
        have h12 := hg_ne (x + y); have h23 := hg_ne (y + z)
        rw [add_assoc]
        field_simp [h1, h2, h3, h12, h23]
      rw [heq, div_self]
      intro hz0
      have := congr_arg norm hz0
      simp [hc_norm] at this
    have hsmall : |s| < 2 * Real.pi := by
      have h1 : |s| ≤ |θ x y| + |θ (x + y) z| + |θ y z| + |θ x (y + z)| := by
        dsimp only [s]
        have a1 := abs_sub (θ x y + θ (x + y) z - θ y z) (θ x (y + z))
        have a2 := abs_sub (θ x y + θ (x + y) z) (θ y z)
        have a3 := abs_add_le (θ x y) (θ (x + y) z)
        linarith
      have h2 : |s| ≤ 8 * δ := by
        linarith [h1, hθ_bound x y, hθ_bound (x + y) z, hθ_bound y z, hθ_bound x (y + z)]
      linarith [Real.pi_gt_three]
    have hs0 : s = 0 := Hpz81sCorrectAux.real_eq_zero_of_exp_I_eq_one hexp_s hsmall
    dsimp only [s] at hs0
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let φ : ZMod n → ℝ := fun x => (∑ z : ZMod n, θ x z) / (n : ℝ)
  have hφ_eq : ∀ x y : ZMod n, θ x y = φ x + φ y - φ (x + y) := by
    intro x y
    have hsum : ∑ z : ZMod n, (θ x y + θ (x + y) z) = ∑ z : ZMod n, (θ y z + θ x (y + z)) :=
      Finset.sum_congr rfl fun z _ => hcocycle x y z
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card n,
      nsmul_eq_mul] at hsum
    have hshift : (∑ z : ZMod n, θ x (y + z)) = ∑ z : ZMod n, θ x z :=
      Fintype.sum_equiv (Equiv.addLeft y) (fun z => θ x (y + z)) (fun z => θ x z) (fun _ => rfl)
    rw [hshift] at hsum
    dsimp only [φ]
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]
    linarith
  have hφ_bound : ∀ x : ZMod n, |φ x| ≤ 2 * δ := by
    intro x
    dsimp only [φ]
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc
      |∑ z : ZMod n, θ x z| ≤ ∑ z : ZMod n, |θ x z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : ZMod n, (2 * δ) := Finset.sum_le_sum fun z _ => hθ_bound x z
      _ = 2 * δ * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card n, nsmul_eq_mul, mul_comm]
  let h : ZMod n → ℂ := fun x => g x * Complex.exp ((φ x : ℂ) * Complex.I)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x
    dsimp only [h]
    rw [norm_mul, hg_norm x, Complex.norm_exp_ofReal_mul_I, one_mul]
  · intro x y
    dsimp only [h]
    have hgx : g (x + y) = g x * g y * c x y := by
      dsimp only [c]
      rw [mul_comm (g (x + y)), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (hg_ne x) (hg_ne y)),
          one_mul]
    rw [hgx, ← hexp_θ x y, mul_assoc, ← Complex.exp_add]
    have hexp_eq : (θ x y : ℂ) * Complex.I + (φ (x + y) : ℂ) * Complex.I =
        (φ x : ℂ) * Complex.I + (φ y : ℂ) * Complex.I := by
      have hreal : θ x y + φ (x + y) = φ x + φ y := by linarith [hφ_eq x y]
      have hcast : ((θ x y + φ (x + y) : ℝ) : ℂ) = ((φ x + φ y : ℝ) : ℂ) := by rw [hreal]
      push_cast at hcast
      linear_combination hcast * Complex.I
    rw [hexp_eq, Complex.exp_add]
    ring
  · intro x
    dsimp only [h]
    have hfact : g x * Complex.exp ((φ x : ℂ) * Complex.I) - g x =
        g x * (Complex.exp ((φ x : ℂ) * Complex.I) - 1) := by ring
    rw [hfact, norm_mul, hg_norm x, one_mul]
    exact le_trans (Hpz81sCorrectAux.norm_exp_I_sub_one_le (φ x)) (hφ_bound x)
