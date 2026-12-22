import Mathlib

namespace BsdErEulerAnglesProdAux

private lemma hasSum_pnat_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z ^ (k : ℕ) / (k : ℂ)) (-Complex.log (1 - z)) := by
  have h0 : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz
  let e : ℕ+ ≃ ℕ :=
    { toFun := fun k => k.val - 1
      invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
      right_inv := fun n => Nat.add_sub_cancel n 1 }
  have heq : (fun k : ℕ+ => z ^ (k : ℕ) / (k : ℂ)) =
      (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) ∘ e := by
    ext k
    change z ^ (k.val) / (k.val : ℂ) = z ^ ((k.val - 1) + 1) / (((k.val - 1) + 1 : ℕ) : ℂ)
    rw [Nat.sub_add_cancel k.pos]
  rw [heq]
  exact (e.hasSum_iff).mpr h0

private lemma hasProd_cexp_of_hasSum {ι : Type*} {g : ι → ℂ} {L : ℂ} (hg : HasSum g L) :
    HasProd (fun i => Complex.exp (g i)) (Complex.exp L) := by
  rw [HasProd]
  have h1 : Filter.Tendsto (fun t : Finset ι => Complex.exp (∑ i ∈ t, g i))
      Filter.atTop (nhds (Complex.exp L)) :=
    (Complex.continuous_exp.tendsto L).comp hg
  refine h1.congr fun t => ?_
  exact Complex.exp_sum t g

private lemma two_mul_cos_eq_exp (x : ℝ) :
    (2 : ℂ) * ((Real.cos x : ℝ) : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
  have h2 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma factor_identity {p : ℕ} (hp : p.Prime) (θ : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) :
    let w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
    1 - ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) +
        (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2 =
      (1 - Complex.exp (Complex.I * (θ : ℂ)) * w) *
        (1 - Complex.exp (-(Complex.I * (θ : ℂ))) * w) ∧
    ‖w‖ ≤ (2 : ℝ)⁻¹ ∧
    ‖w‖ = (p : ℝ) ^ (-(s.re + 1 / 2)) := by
  intro w
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog_eq : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log hp_pos.le).symm
  have hcpow : (p : ℂ) ^ (-(1 + s)) =
      Complex.exp (-(1 + s) * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, hlog_eq, mul_comm]
  have hsqrt : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) =
      Complex.exp ((1 / 2 : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
    have h1 : Real.sqrt (p : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (p : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [h1, Complex.ofReal_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hp_exp : (p : ℂ) = Complex.exp ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp_pos, Complex.ofReal_natCast]
  have hsw : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) = w := by
    rw [hsqrt, hcpow, ← Complex.exp_add]
    dsimp only [w]
    congr 1; ring
  have hpw2 : (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2 = w ^ 2 := by
    rw [hcpow]
    conv_lhs => arg 1; rw [hp_exp]
    rw [sq, sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hcos := two_mul_cos_eq_exp θ
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnorm_w : ‖w‖ = (p : ℝ) ^ (-(s.re + 1 / 2)) := by
    dsimp only [w]
    rw [Complex.norm_exp, Real.rpow_def_of_pos hp_pos]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re]
    ring
  have hnorm_le : ‖w‖ ≤ (2 : ℝ)⁻¹ := by
    rw [hnorm_w]
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc (p : ℝ) ^ (-(s.re + 1 / 2))
        ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one (p : ℝ)
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
  refine ⟨?_, hnorm_le, hnorm_w⟩
  have hterm1 : ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) =
      ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * w := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc (2 : ℂ) * ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s))
        = ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s))) := by ring
      _ = ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * w := by rw [hsw]
  rw [hterm1, hpw2, hcos]
  linear_combination -w ^ 2 * hexp_mul

private lemma cos_exp_term_eq (p : ℕ) (θ : ℝ) (s : ℂ) (k : ℕ+) :
    let w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
    (Complex.exp (Complex.I * (θ : ℂ)) * w) ^ (k : ℕ) / (k : ℂ) +
        (Complex.exp (-(Complex.I * (θ : ℂ))) * w) ^ (k : ℕ) / (k : ℂ) =
      (((2 * Real.cos (k.val * θ) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by
  intro w
  have hw_k : w ^ (k : ℕ) = Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [mul_pow, mul_pow, hw_k, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hcos_k : Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) +
      Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ))) =
      (2 : ℂ) * ((Real.cos ((k.val : ℝ) * θ) : ℝ) : ℂ) := by
    rw [two_mul_cos_eq_exp ((k.val : ℝ) * θ)]
    congr 2 <;> (rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring)
  rw [Complex.ofReal_div, Complex.ofReal_mul (2 : ℝ), Complex.ofReal_ofNat, Complex.ofReal_natCast]
  calc Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) / (k.val : ℂ) +
        Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ))) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) / (k.val : ℂ)
      = (Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) +
          Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ)))) / (k.val : ℂ) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by ring
    _ = (2 : ℂ) * ((Real.cos ((k.val : ℝ) * θ) : ℝ) : ℂ) / (k.val : ℂ) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by rw [hcos_k]

private lemma local_exp_eq {p : ℕ} (hp : p.Prime) (θ : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) :
    let den := 1 - ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) +
        (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2
    let term : ℕ+ → ℂ := fun k =>
      (((2 * Real.cos (k.val * θ) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ))
    den⁻¹ = Complex.exp (∑' k : ℕ+, term k) := by
  intro den term
  set w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
  obtain ⟨hfac, hw_le, _⟩ := factor_identity hp θ s hs
  set z₁ := Complex.exp (Complex.I * (θ : ℂ)) * w
  set z₂ := Complex.exp (-(Complex.I * (θ : ℂ))) * w
  have hz₁_norm : ‖z₁‖ < 1 := by
    dsimp only [z₁]
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  have hz₂_norm : ‖z₂‖ < 1 := by
    dsimp only [z₂]
    rw [norm_mul, show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by simp [mul_comm],
      Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  have hsum_add := (hasSum_pnat_neg_log hz₁_norm).add (hasSum_pnat_neg_log hz₂_norm)
  have hterm_eq : (fun k : ℕ+ => z₁ ^ (k : ℕ) / (k : ℂ) + z₂ ^ (k : ℕ) / (k : ℂ)) = term := by
    ext k
    exact cos_exp_term_eq p θ s k
  rw [hterm_eq] at hsum_add
  rw [hsum_add.tsum_eq, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have hne₁ : 1 - z₁ ≠ 0 := by
    intro h0
    have : z₁ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hz₁_norm
    linarith
  have hne₂ : 1 - z₂ ≠ 0 := by
    intro h0
    have : z₂ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hz₂_norm
    linarith
  rw [Complex.exp_log hne₁, Complex.exp_log hne₂, ← mul_inv, ← hfac]

private lemma summable_double_angle (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    letI := Classical.decPred (· ∈ S)
    Summable (fun q : Nat.Primes × ℕ+ =>
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
      Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))) := by
  classical
  let F : Nat.Primes × ℕ+ → ℂ := fun q =>
    (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
    Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))
  let B : Nat.Primes × ℕ+ → ℝ := fun q =>
    2 * ((q.1.val : ℝ) ^ (-(s.re + 1 / 2))) ^ q.2.val
  have hnorm_le : ∀ q : Nat.Primes × ℕ+, ‖F q‖ ≤ B q := by
    intro ⟨p, k⟩
    dsimp only [F, B]
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hexp_norm : ‖Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))‖ =
        ((p.val : ℝ) ^ (-(s.re + 1 / 2))) ^ k.val := by
      rw [Complex.norm_exp, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re]
      ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm]
    have hpow_nn : 0 ≤ ((p.val : ℝ) ^ (-(s.re + 1 / 2))) ^ k.val := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hpow_nn
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast k.pos
      have hcos : |Real.cos (k.val * θ p)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (by linarith : (0 : ℝ) < k.val)]
      calc 2 * |Real.cos (k.val * θ p)| / (k.val : ℝ)
          ≤ 2 * 1 / 1 := div_le_div₀ (by norm_num) (by linarith) one_pos hk1
        _ = 2 := by norm_num
    · rw [if_neg hpS]
      norm_num
  have hB_nn : ∀ q, 0 ≤ B q := fun q => by dsimp only [B]; positivity
  have hB_row : ∀ p : Nat.Primes,
      Summable (fun k : ℕ+ => B (p, k)) ∧ (∑' k : ℕ+, B (p, k)) ≤ 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2)) := by
    intro p
    set r : ℝ := (p.val : ℝ) ^ (-(s.re + 1 / 2))
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hr_le : r ≤ 1 / 2 := by
      have h2le : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
      calc (p.val : ℝ) ^ (-(s.re + 1 / 2))
          ≤ (p.val : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (p.val : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
        _ = 1 / 2 := by norm_num
    have hgeom : HasSum (fun n : ℕ => 2 * r * r ^ n) (2 * r * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nn (by linarith)).mul_left (2 * r)
    let e : ℕ+ ≃ ℕ :=
      { toFun := fun k => k.val - 1
        invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
        right_inv := fun n => Nat.add_sub_cancel n 1 }
    have hrow_hs : HasSum (fun k : ℕ+ => B (p, k)) (2 * r * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ+ => B (p, k)) = (fun n : ℕ => 2 * r * r ^ n) ∘ e := by
        ext k
        change 2 * r ^ k.val = 2 * r * r ^ (k.val - 1)
        have hsucc : k.val = (k.val - 1) + 1 := (Nat.sub_add_cancel k.pos).symm
        conv_lhs => rw [hsucc, pow_succ']
        ring
      rw [heq]
      exact (e.hasSum_iff).mpr hgeom
    refine ⟨hrow_hs.summable, ?_⟩
    rw [hrow_hs.tsum_eq]
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc 2 * r * (1 - r)⁻¹ ≤ 2 * r * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * r := by ring
  have houter_dom : Summable (fun p : Nat.Primes => 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2))) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re + 1 / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hsub : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ (s.re + 1 / 2))⁻¹) :=
      hnat.comp_injective Subtype.val_injective
    have heq : (fun p : Nat.Primes => 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2))) =
        fun p : Nat.Primes => 4 * ((p.val : ℝ) ^ (s.re + 1 / 2))⁻¹ := by
      ext p; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    rw [heq]
    exact hsub.mul_left 4
  have houter : Summable (fun p : Nat.Primes => ∑' k : ℕ+, B (p, k)) :=
    Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => hB_nn (p, k))
      (fun p => (hB_row p).2) houter_dom
  have hB_sum : Summable B :=
    (summable_prod_of_nonneg hB_nn).mpr ⟨fun p => (hB_row p).1, houter⟩
  exact Summable.of_norm_bounded hB_sum hnorm_le

end BsdErEulerAnglesProdAux

open BsdErEulerAnglesProdAux

theorem Conjectures.Bsd.ClosureErEulerAnglesProd : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ),
        let den : ℂ → Nat.Primes → ℂ := fun s p =>
          (letI : Fact p.val.Prime := ⟨p.property⟩
           ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)).eval₂
              (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))
        let lf : ℂ → Nat.Primes → ℂ := fun s p => (den s p)⁻¹
        (∀ p : Nat.Primes, p ∈ S → ∀ s : ℂ,
          den s p = 1 - ((2 * Real.sqrt p.val * Real.cos (θ p) : ℝ) : ℂ) * (p.val : ℂ) ^ (-s)
            + (p.val : ℂ) * ((p.val : ℂ) ^ (-s))^2) →
        ∀ (hS : Sᶜ.Finite), ∀ s : ℂ, 1/2 < s.re →
          HasProd (lf (1+s))
            ((∏ p ∈ hS.toFinset, lf (1+s) p) *
             Complex.exp (∑' q : Nat.Primes × ℕ+,
                (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
                Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))))) := by
  classical
  intro E S θ den lf hden hS s hs
  let F : Nat.Primes × ℕ+ → ℂ := fun q =>
    (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
    Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))
  have hF_sum : Summable F := summable_double_angle S θ s hs
  let g : Nat.Primes → ℂ := fun p => ∑' k : ℕ+, F (p, k)
  have hmk_inj : ∀ p : Nat.Primes, Function.Injective (fun k : ℕ+ => (p, k)) :=
    fun _ _ _ h => (Prod.mk.inj h).2
  have hg_sum : Summable g := by
    have hnorm : Summable (fun q : Nat.Primes × ℕ+ => ‖F q‖) := hF_sum.norm
    have houter : Summable (fun p : Nat.Primes => ∑' k : ℕ+, ‖F (p, k)‖) :=
      ((summable_prod_of_nonneg (fun q => norm_nonneg (F q))).mp hnorm).2
    refine Summable.of_norm_bounded houter fun p => ?_
    exact norm_tsum_le_tsum_norm (hnorm.comp_injective (hmk_inj p))
  have hg_hasSum : HasSum g (∑' q : Nat.Primes × ℕ+, F q) := by
    have heq : (∑' q : Nat.Primes × ℕ+, F q) = ∑' p : Nat.Primes, g p :=
      hF_sum.tsum_prod' (fun p => hF_sum.comp_injective (hmk_inj p))
    rw [heq]
    exact hg_sum.hasSum
  have hprod_exp : HasProd (fun p : Nat.Primes => Complex.exp (g p))
      (Complex.exp (∑' q : Nat.Primes × ℕ+, F q)) :=
    hasProd_cexp_of_hasSum hg_hasSum
  have hexp_eq_lf : ∀ p : Nat.Primes, p ∈ S → Complex.exp (g p) = lf (1 + s) p := by
    intro p hpS
    have hden_p := hden p hpS (1 + s)
    dsimp only [lf, g, F]
    rw [hden_p]
    have hterm_eq : (fun k : ℕ+ =>
        (((if p ∈ S then (2 * Real.cos (k.val * θ p)) / k.val else 0) : ℝ) : ℂ) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) =
        (fun k : ℕ+ =>
        (((2 * Real.cos (k.val * θ p) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) := by
      ext k; simp [hpS]
    rw [hterm_eq]
    exact (local_exp_eq p.property (θ p) s hs).symm
  have hexp_eq_one : ∀ p : Nat.Primes, p ∉ S → Complex.exp (g p) = 1 := by
    intro p hpS
    dsimp only [g, F]
    have hzero : (fun k : ℕ+ =>
        (((if p ∈ S then (2 * Real.cos (k.val * θ p)) / k.val else 0) : ℝ) : ℂ) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) = fun _ => 0 := by
      ext k; simp [hpS]
    rw [hzero, tsum_zero, Complex.exp_zero]
  rw [HasProd] at hprod_exp ⊢
  have htend : Filter.Tendsto
      (fun t : Finset Nat.Primes => (∏ p ∈ hS.toFinset, lf (1 + s) p) * (∏ p ∈ t, Complex.exp (g p)))
      Filter.atTop
      (nhds ((∏ p ∈ hS.toFinset, lf (1 + s) p) * Complex.exp (∑' q : Nat.Primes × ℕ+, F q))) :=
    hprod_exp.const_mul (∏ p ∈ hS.toFinset, lf (1 + s) p)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop hS.toFinset] with t ht
  have hcompl_eq : ∏ p ∈ t \ hS.toFinset, Complex.exp (g p) = ∏ p ∈ t \ hS.toFinset, lf (1 + s) p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_not : p ∉ hS.toFinset := (Finset.mem_sdiff.mp hp).2
    have hpS : p ∈ S := by
      by_contra hns
      exact hp_not (hS.mem_toFinset.mpr hns)
    exact hexp_eq_lf p hpS
  have hfin_one : ∏ p ∈ hS.toFinset, Complex.exp (g p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    exact hexp_eq_one p (hS.mem_toFinset.mp hp)
  have h1 : (∏ p ∈ t \ hS.toFinset, Complex.exp (g p)) * (∏ p ∈ hS.toFinset, Complex.exp (g p)) =
      ∏ p ∈ t, Complex.exp (g p) := Finset.prod_sdiff ht
  have h2 : (∏ p ∈ t \ hS.toFinset, lf (1 + s) p) * (∏ p ∈ hS.toFinset, lf (1 + s) p) =
      ∏ p ∈ t, lf (1 + s) p := Finset.prod_sdiff ht
  rw [← h1, hfin_one, mul_one, hcompl_eq, mul_comm, h2]
