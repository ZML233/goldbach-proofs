import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

namespace Landau

/-!
# Analytic `A₁` log-integral component on the certificate grid

The integer certificate bounds the `A₁` cell contribution by the fixed-point
value `a1Lower = mulDown (mulDown omegaLower alphaGammaLower) commonLogLower`,
where `commonLogLower` is the outward-rounded right-endpoint Riemann sum for
`∫ dβ/β` on the common domain `[γ(α_i), τ(α_{i+1})]`.  The archived modules
take the resulting real inequality as a hypothesis.  This draft supplies the
missing analytic side for that one component:

* the explicit endpoint integral lemma `∫_a^b dβ/β = log b - log a` together
  with its one-sided endpoint bounds;
* the endpoint comparison between the grid sum and that integral;
* the rational rounding steps; and
* the pointwise inequality
  `(a1Lower : ℝ) / scale ≤ u₋ · (α/γ(α)) · ∫_{γ(α)}^{τ(α)} dβ/β`
  for every `α` in the cell, which is exactly the `A₁` hypothesis of
  `LandauRecursiveSixTermTransfer` for the genuine analytic term of eq. (H)
  of the paper.

The Fundamental Proposition II lower bound `u₋/γ` on the common one-prime
domain, the linear-sieve weights, and the Type-I/II estimates remain external
inputs of the paper and are not re-proved here.
-/

/-! ## Real-valued switching parameters of the paper -/

/-- `α_i = (14n+i)/(12n) = 7/6 + i/(12n)`, the lower endpoint of the `i`-th
α-cell. -/
noncomputable def alphaCellLoR (n i : Nat) : ℝ := ((14 * n + i : Nat) : ℝ) / ((12 * n : Nat) : ℝ)

/-- `α_{i+1} = (14n+i+1)/(12n)`, the upper endpoint of the `i`-th α-cell. -/
noncomputable def alphaCellHiR (n i : Nat) : ℝ :=
  ((14 * n + i + 1 : Nat) : ℝ) / ((12 * n : Nat) : ℝ)

/-- `γ(α) = (5 - 4α)/3`, the real-valued form of `switchingGammaQ`. -/
noncomputable def switchingGammaR (alpha : ℝ) : ℝ := (5 - 4 * alpha) / 3

/-- `τ(α) = (3/2 - α)/2`, the real-valued form of `switchingTauQ`. -/
noncomputable def switchingTauR (alpha : ℝ) : ℝ := (3 / 2 - alpha) / 2

/-- The `k`-th common-grid endpoint `β_k = commonBetaNum n b i k / (72nb)`. -/
noncomputable def commonBetaR (n b i k : Nat) : ℝ :=
  ((commonBetaNum n b i k : Nat) : ℝ) / ((72 * n * b : Nat) : ℝ)

theorem alphaCellLoR_nonneg (n i : Nat) : 0 ≤ alphaCellLoR n i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The cell endpoint agrees with the `7/6 + i·h` grid used by
`LandauRecursiveActiveCellIntegral`, where `h = 1/(12n)`. -/
theorem alphaCellLoR_eq_grid (n i : Nat) (hn : 0 < n) :
    alphaCellLoR n i = 7 / 6 + (i : ℝ) / (12 * (n : ℝ)) := by
  unfold alphaCellLoR
  have hnq : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [hnq] <;> ring

theorem alphaCellHiR_eq_grid (n i : Nat) (hn : 0 < n) :
    alphaCellHiR n i = 7 / 6 + ((i : ℝ) + 1) / (12 * (n : ℝ)) := by
  unfold alphaCellHiR
  have hnq : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [hnq] <;> ring

theorem alphaCellHiR_lt_five_quarters (n i : Nat) (hn : 0 < n) (hi : i + 1 < n) :
    alphaCellHiR n i < 5 / 4 := by
  unfold alphaCellHiR
  push_cast
  have hnq : (0 : ℝ) < 12 * (n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
  apply (div_lt_iff₀ hnq).2
  have hlt : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
  linarith

/-- On `α < 5/4` the prefactor `α/γ(α) = 3α/(5-4α)` is increasing, so the
lower endpoint of a cell is the proof-adverse choice for the positive `A₁`
prefactor. -/
theorem alpha_div_gammaR_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b < 5 / 4) :
    a / switchingGammaR a ≤ b / switchingGammaR b := by
  have hb' : 0 < switchingGammaR b := by
    unfold switchingGammaR
    linarith
  have hgamma : switchingGammaR b ≤ switchingGammaR a := by
    unfold switchingGammaR
    linarith
  calc
    a / switchingGammaR a ≤ b / switchingGammaR a :=
      div_le_div_of_nonneg_right hab (hb'.trans_le hgamma).le
    _ ≤ b / switchingGammaR b := div_le_div_of_nonneg_left (ha0.trans hab) hb' hgamma

/-! ## The missing explicit endpoint integral lemmas -/

theorem intervalIntegrable_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  exact continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne'

/-- The genuine real logarithm behind `∫ dβ/β`: on a positive interval the
interval integral of `1/β` is `log b - log a`. -/
theorem integral_inv_eq_log_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) = Real.log b - Real.log a := by
  have hb : 0 < b := ha.trans_le hab
  calc
    (∫ x in a..b, x⁻¹) = Real.log (b / a) := integral_inv_of_pos ha hb
    _ = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'

theorem integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) = Real.log (b / a) :=
  integral_inv_of_pos ha (ha.trans_le hab)

/-- Right-endpoint (lower) bound for the decreasing integrand `1/β`. -/
theorem rightEndpoint_le_integral_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ ∫ x in a..b, x⁻¹ := by
  have hb : 0 < b := ha.trans_le hab
  calc
    (b - a) / b = ∫ _ in a..b, b⁻¹ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ x in a..b, x⁻¹ := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (intervalIntegrable_inv_of_pos ha hab) ?_
      intro x hx
      exact (inv_le_inv₀ hb (ha.trans_le hx.1)).2 hx.2

/-- Left-endpoint (upper) bound for the decreasing integrand `1/β`.  This is
the endpoint inequality on the containing domain used by the `A₂` component;
it is recorded here as the companion of the `A₁` direction. -/
theorem integral_inv_le_leftEndpoint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) ≤ (b - a) / a := by
  calc
    (∫ x in a..b, x⁻¹) ≤ ∫ _ in a..b, a⁻¹ := by
      refine intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_of_pos ha hab)
        intervalIntegrable_const ?_
      intro x hx
      exact (inv_le_inv₀ (ha.trans_le hx.1) ha).2 hx.1
    _ = (b - a) / a := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-! ## Generic endpoint bounds for a monotone positive grid -/

theorem monotone_of_succ_le {a : ℕ → ℝ} (hmono : ∀ k, a k ≤ a (k + 1)) (k j : ℕ) :
    a k ≤ a (k + j) := by
  induction j with
  | zero => simp
  | succ j ih => exact le_trans ih (hmono (k + j))

/-- The right-endpoint Riemann sum of `1/β` over a positive increasing grid
is a lower bound for the real integral. -/
theorem rightEndpointSum_le_integral {a : ℕ → ℝ} (j : ℕ)
    (hpos : ∀ k, 0 < a k) (hmono : ∀ k, a k ≤ a (k + 1)) :
    (∑ k ∈ Finset.range j, (a (k + 1) - a k) / a (k + 1)) ≤ ∫ x in a 0..a j, x⁻¹ := by
  calc
    _ ≤ ∑ k ∈ Finset.range j, ∫ x in a k..a (k + 1), x⁻¹ :=
      Finset.sum_le_sum fun k _ => rightEndpoint_le_integral_inv (hpos k) (hmono k)
    _ = ∫ x in a 0..a j, x⁻¹ :=
      intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ => intervalIntegrable_inv_of_pos (hpos k) (hmono k))

/-- Shrinking the integration interval lowers the integral of `1/β`. -/
theorem integral_inv_mono_endpoints {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    (∫ x in a₂..b₁, x⁻¹) ≤ ∫ x in a₁..b₂, x⁻¹ := by
  refine intervalIntegral.integral_mono_interval ha hab hb ?_
    (intervalIntegrable_inv_of_pos ha₁ (ha.trans (hab.trans hb)))
  exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx =>
    inv_nonneg.mpr (ha₁.trans hx.1).le

/-! ## The common β-grid of the certificate -/

theorem commonBetaNum_pos (n b i k : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i + 1 < n) :
    0 < commonBetaNum n b i k := by
  unfold commonBetaNum
  have hni : 0 < n - i := by omega
  have hbase : 0 < 8 * b * (n - i) := Nat.mul_pos (Nat.mul_pos (by decide) hb) hni
  omega

theorem commonBetaR_pos (n b i k : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i + 1 < n) :
    0 < commonBetaR n b i k := by
  unfold commonBetaR
  exact div_pos (Nat.cast_pos.mpr (commonBetaNum_pos n b i k hn hb hi))
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hn) hb))

theorem commonBetaR_succ (n b i k : Nat) (hin : i ≤ n) (hwidth : 3 ≤ 4 * n + 5 * i) :
    commonBetaR n b i (k + 1) = commonBetaR n b i k +
      ((4 * n + 5 * i - 3 : Nat) : ℝ) / ((72 * n * b : Nat) : ℝ) := by
  unfold commonBetaR commonBetaNum
  push_cast [Nat.cast_sub hin, Nat.cast_sub hwidth]
  ring

theorem commonBetaR_le_succ (n b i k : Nat) (hin : i ≤ n) (hwidth : 3 ≤ 4 * n + 5 * i) :
    commonBetaR n b i k ≤ commonBetaR n b i (k + 1) := by
  rw [commonBetaR_succ n b i k hin hwidth]
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The common domain starts exactly at `γ(α_i)`. -/
theorem commonBetaR_zero_eq_gamma_lo (n b i : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i ≤ n) :
    commonBetaR n b i 0 = switchingGammaR (alphaCellLoR n i) := by
  have hwidth : 3 ≤ 4 * n + 5 * i := by omega
  have hnq : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hbq : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold commonBetaR commonBetaNum switchingGammaR alphaCellLoR
  push_cast [Nat.cast_sub hi, Nat.cast_sub hwidth]
  field_simp [hnq, hbq] <;> ring

/-- The common domain ends exactly at `τ(α_{i+1})`. -/
theorem commonBetaR_last_eq_tau_hi (n b i : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i + 1 < n) :
    commonBetaR n b i b = switchingTauR (alphaCellHiR n i) := by
  have hin : i ≤ n := by omega
  have hwidth : 3 ≤ 4 * n + 5 * i := by omega
  have hnq : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hbq : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold commonBetaR commonBetaNum switchingTauR alphaCellHiR
  push_cast [Nat.cast_sub hin, Nat.cast_sub hwidth]
  field_simp [hnq, hbq] <;> ring

/-- The common domain `[γ(α_i), τ(α_{i+1})]` is a genuine interval. -/
theorem commonDomain_le (n b i : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i + 1 < n) :
    switchingGammaR (alphaCellLoR n i) ≤ switchingTauR (alphaCellHiR n i) := by
  have hin : i ≤ n := by omega
  rw [← commonBetaR_zero_eq_gamma_lo n b i hn hb hin,
    ← commonBetaR_last_eq_tau_hi n b i hn hb hi]
  exact monotone_nat_of_le_succ
    (fun k => commonBetaR_le_succ n b i k hin (by omega)) (Nat.zero_le b)

theorem switchingGammaR_alphaCellLoR_pos (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    0 < switchingGammaR (alphaCellLoR n i) := by
  have hin : i ≤ n := by omega
  rw [← commonBetaR_zero_eq_gamma_lo n b i hn hb hin]
  exact commonBetaR_pos n b i 0 hn hb hi

/-- One right-endpoint rectangle of the common grid, written with the
integer numerator and denominator used by the certificate. -/
theorem commonRightEndpointTerm_eq (n b i k : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    ((4 * n + 5 * i - 3 : Nat) : ℝ) / (commonBetaNum n b i (k + 1) : ℝ) =
      (commonBetaR n b i (k + 1) - commonBetaR n b i k) / commonBetaR n b i (k + 1) := by
  have hin : i ≤ n := by omega
  have hwidth : 3 ≤ 4 * n + 5 * i := by omega
  have hsub : commonBetaR n b i (k + 1) - commonBetaR n b i k =
      ((4 * n + 5 * i - 3 : Nat) : ℝ) / ((72 * n * b : Nat) : ℝ) := by
    rw [commonBetaR_succ n b i k hin hwidth]
    ring
  have hd : ((72 * n * b : Nat) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hn) hb)).ne'
  rw [hsub]
  unfold commonBetaR
  exact (div_div_div_cancel_right₀ hd _ _).symm

/-- `R⁻_B` of the paper is a lower bound for the real log-integral on the
common domain. -/
theorem commonRightEndpointSum_le_integral (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    (∑ k ∈ Finset.range b,
        ((4 * n + 5 * i - 3 : Nat) : ℝ) / (commonBetaNum n b i (k + 1) : ℝ)) ≤
      ∫ x in commonBetaR n b i 0..commonBetaR n b i b, x⁻¹ := by
  have hin : i ≤ n := by omega
  have hwidth : 3 ≤ 4 * n + 5 * i := by omega
  have h := rightEndpointSum_le_integral (a := commonBetaR n b i) b
    (fun k => commonBetaR_pos n b i k hn hb hi)
    (fun k => commonBetaR_le_succ n b i k hin hwidth)
  have hsum : (∑ k ∈ Finset.range b,
        ((4 * n + 5 * i - 3 : Nat) : ℝ) / (commonBetaNum n b i (k + 1) : ℝ)) =
      ∑ k ∈ Finset.range b,
        (commonBetaR n b i (k + 1) - commonBetaR n b i k) / commonBetaR n b i (k + 1) :=
    Finset.sum_congr rfl fun k _ => commonRightEndpointTerm_eq n b i k hn hb hi
  rw [hsum]
  exact h

/-! ## Fixed-point quantities of the certificate and their real rounding -/

/-- The certificate's `alphaGammaLower = floorScaled (3·α_lo numerator)
(4·(n-i))`. -/
def alphaGammaLowerInt (n i : Nat) : Nat := floorScaled (3 * (14 * n + i)) (4 * (n - i))

/-- The certificate's `commonLogLower`, the outward-rounded right-endpoint
sum for `∫ dβ/β` on the common domain. -/
def commonLogLowerInt (n b i : Nat) : Nat :=
  (List.range b).foldl (fun total k =>
    total + floorScaled (4 * n + 5 * i - 3) (commonBetaNum n b i (k + 1))) 0

/-- The certificate's `a1Lower`. -/
def a1LowerComponent (n b i : Nat) : Nat :=
  mulDown (mulDown omegaLower (alphaGammaLowerInt n i)) (commonLogLowerInt n b i)

/-- Real-valued twin of `floorScaled_spec`. -/
theorem floorScaled_le_real (num den : Nat) (hden : 0 < den) :
    ((floorScaled num den : Nat) : ℝ) / (scale : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have hdenq : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hsc : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  apply (div_le_div_iff₀ hsc hdenq).2
  have h := Nat.div_mul_le_self (scale * num) den
  have h' : floorScaled num den * den ≤ num * scale := by
    simpa [floorScaled, Nat.mul_comm] using h
  exact_mod_cast h'

/-- Real-valued twin of `mulDown_spec`. -/
theorem mulDown_le_real (x y : Nat) :
    ((mulDown x y : Nat) : ℝ) / (scale : ℝ) ≤
      ((x : ℝ) / (scale : ℝ)) * ((y : ℝ) / (scale : ℝ)) := by
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by norm_num [scale] : (0 : ℝ) < (scale : ℝ))
    (by norm_num [scale] : (0 : ℝ) < (scale : ℝ) * (scale : ℝ))).2
  have h := Nat.div_mul_le_self (x * y) scale
  have h' : mulDown x y * (scale * scale) ≤ x * y * scale := by
    simpa [mulDown, Nat.mul_assoc] using Nat.mul_le_mul_right scale h
  exact_mod_cast h'

theorem mulDown_mulDown_le {x y z : Nat} {X Z : ℝ}
    (hxy : ((mulDown x y : Nat) : ℝ) / (scale : ℝ) ≤ X)
    (hz : ((z : Nat) : ℝ) / (scale : ℝ) ≤ Z) (hX : 0 ≤ X) :
    ((mulDown (mulDown x y) z : Nat) : ℝ) / (scale : ℝ) ≤ X * Z := by
  calc ((mulDown (mulDown x y) z : Nat) : ℝ) / (scale : ℝ)
      ≤ ((mulDown x y : Nat) : ℝ) / (scale : ℝ) * (((z : Nat) : ℝ) / (scale : ℝ)) :=
        mulDown_le_real _ _
    _ ≤ X * Z := mul_le_mul hxy hz (div_nonneg (Nat.cast_nonneg _) (by norm_num [scale])) hX

theorem foldl_add_range_eq_sum (f : ℕ → ℕ) (b : ℕ) :
    (List.range b).foldl (fun total k => total + f k) 0 = ∑ k ∈ Finset.range b, f k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.foldl_append]
    have hcons : [b].foldl (fun total k => total + f k)
        ((List.range b).foldl (fun total k => total + f k) 0) =
        (List.range b).foldl (fun total k => total + f k) 0 + f b := rfl
    rw [hcons, ih, Finset.sum_range_succ]

/-- Rational rounding: the fixed-point log sum is below the exact
right-endpoint sum. -/
theorem commonLogLowerInt_le_rightEndpointSum (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    ((commonLogLowerInt n b i : ℝ) / (scale : ℝ)) ≤
      ∑ k ∈ Finset.range b,
        ((4 * n + 5 * i - 3 : Nat) : ℝ) / (commonBetaNum n b i (k + 1) : ℝ) := by
  have hfold : commonLogLowerInt n b i =
      ∑ k ∈ Finset.range b,
        floorScaled (4 * n + 5 * i - 3) (commonBetaNum n b i (k + 1)) :=
    foldl_add_range_eq_sum
      (fun k => floorScaled (4 * n + 5 * i - 3) (commonBetaNum n b i (k + 1))) b
  rw [hfold, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun k _ =>
    floorScaled_le_real _ _ (commonBetaNum_pos n b i (k + 1) hn hb hi)

/-- The fixed-point log sum is below the real log-integral on the common
domain `[γ(α_i), τ(α_{i+1})]`. -/
theorem commonLogLowerInt_le_commonLogIntegral (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    ((commonLogLowerInt n b i : ℝ) / (scale : ℝ)) ≤
      ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹ := by
  have hin : i ≤ n := by omega
  have h1 := commonLogLowerInt_le_rightEndpointSum n b i hn hb hi
  have h2 := commonRightEndpointSum_le_integral n b i hn hb hi
  rw [commonBetaR_zero_eq_gamma_lo n b i hn hb hin,
    commonBetaR_last_eq_tau_hi n b i hn hb hi] at h2
  exact le_trans h1 h2

/-- The fixed-point prefactor is below the exact `α_i/γ(α_i)`. -/
theorem alphaGammaLowerInt_le (n i : Nat) (hn : 0 < n) (hi : i + 1 < n) :
    ((alphaGammaLowerInt n i : ℝ) / (scale : ℝ)) ≤
      alphaCellLoR n i / switchingGammaR (alphaCellLoR n i) := by
  have hin : i ≤ n := by omega
  have hnq : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hgap : (n : ℝ) - (i : ℝ) ≠ 0 := by
    have hlt : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
    linarith
  have hden : 5 - 4 * alphaCellLoR n i = 4 * ((n : ℝ) - (i : ℝ)) / (12 * (n : ℝ)) := by
    unfold alphaCellLoR
    push_cast
    field_simp [hnq] <;> ring
  have hratio :
      ((3 * (14 * n + i) : Nat) : ℝ) / ((4 * (n - i) : Nat) : ℝ) =
        alphaCellLoR n i / switchingGammaR (alphaCellLoR n i) := by
    unfold switchingGammaR
    rw [hden]
    unfold alphaCellLoR
    push_cast [Nat.cast_sub hin]
    field_simp [hnq, hgap] <;> ring
  unfold alphaGammaLowerInt
  rw [← hratio]
  exact floorScaled_le_real _ _ (by omega)

/-! ## The analytic `A₁` term and the fixed-point size relation -/

/-- The paper's `A₁,i⁻ = u₋ · (α_i/γ(α_i)) · ∫_{γ(α_i)}^{τ(α_{i+1})} dβ/β`
on the common cell domain. -/
noncomputable def analyticA1Cell (n i : Nat) : ℝ :=
  ((omegaLower : ℝ) / (scale : ℝ)) *
    ((alphaCellLoR n i / switchingGammaR (alphaCellLoR n i)) *
      ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹)

/-- The pointwise analytic `A₁` term of eq. (H),
`u₋ · (α/γ(α)) · L(α)` with `L(α) = ∫_{γ(α)}^{τ(α)} dβ/β`. -/
noncomputable def analyticA1 (alpha : ℝ) : ℝ :=
  ((omegaLower : ℝ) / (scale : ℝ)) *
    ((alpha / switchingGammaR alpha) *
      ∫ x in switchingGammaR alpha..switchingTauR alpha, x⁻¹)

theorem scale_cast_eq_ten_pow_twelve : (scale : ℝ) = 10 ^ 12 := by
  norm_num [scale]

/-- The fixed-point `a1Lower` is below the analytic cell term `A₁,i⁻`. -/
theorem a1LowerComponent_le_analyticA1Cell (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) :
    ((a1LowerComponent n b i : ℝ) / (scale : ℝ)) ≤ analyticA1Cell n i := by
  have h1 : ((mulDown omegaLower (alphaGammaLowerInt n i) : Nat) : ℝ) / (scale : ℝ) ≤
      ((omegaLower : ℝ) / (scale : ℝ)) * ((alphaGammaLowerInt n i : ℝ) / (scale : ℝ)) :=
    mulDown_le_real _ _
  have h2 : ((commonLogLowerInt n b i : ℝ) / (scale : ℝ)) ≤
      ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹ :=
    commonLogLowerInt_le_commonLogIntegral n b i hn hb hi
  have h3 : ((alphaGammaLowerInt n i : ℝ) / (scale : ℝ)) ≤
      alphaCellLoR n i / switchingGammaR (alphaCellLoR n i) :=
    alphaGammaLowerInt_le n i hn hi
  have hu : (0 : ℝ) ≤ (omegaLower : ℝ) / (scale : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num [scale])
  have hy : (0 : ℝ) ≤ (alphaGammaLowerInt n i : ℝ) / (scale : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num [scale])
  have hgamma_pos : 0 < switchingGammaR (alphaCellLoR n i) :=
    switchingGammaR_alphaCellLoR_pos n b i hn hb hi
  have hcommon : switchingGammaR (alphaCellLoR n i) ≤
      switchingTauR (alphaCellHiR n i) := commonDomain_le n b i hn hb hi
  have hI : 0 ≤ ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i),
      x⁻¹ :=
    intervalIntegral.integral_nonneg hcommon fun x hx =>
      inv_nonneg.mpr (hgamma_pos.trans_le hx.1).le
  unfold a1LowerComponent
  calc ((mulDown (mulDown omegaLower (alphaGammaLowerInt n i))
          (commonLogLowerInt n b i) : Nat) : ℝ) / (scale : ℝ)
      ≤ (((omegaLower : ℝ) / (scale : ℝ)) * ((alphaGammaLowerInt n i : ℝ) / (scale : ℝ))) *
          ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹ :=
        mulDown_mulDown_le h1 h2 (mul_nonneg hu hy)
    _ = ((omegaLower : ℝ) / (scale : ℝ)) *
          (((alphaGammaLowerInt n i : ℝ) / (scale : ℝ)) *
            ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹) := by
        exact mul_assoc _ _ _
    _ ≤ ((omegaLower : ℝ) / (scale : ℝ)) *
          ((alphaCellLoR n i / switchingGammaR (alphaCellLoR n i)) *
            ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i), x⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hI) hu
    _ = analyticA1Cell n i := rfl

/-- The cell term `A₁,i⁻` is below the pointwise analytic term on the whole
cell. -/
theorem analyticA1Cell_le_analyticA1 (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) {alpha : ℝ}
    (halpha : alpha ∈ Set.Icc (alphaCellLoR n i) (alphaCellHiR n i)) :
    analyticA1Cell n i ≤ analyticA1 alpha := by
  have hhi : alphaCellHiR n i < 5 / 4 := alphaCellHiR_lt_five_quarters n i hn hi
  have hlo : alphaCellLoR n i ≤ alpha := halpha.1
  have hup : alpha ≤ alphaCellHiR n i := halpha.2
  have hratio : alphaCellLoR n i / switchingGammaR (alphaCellLoR n i) ≤
      alpha / switchingGammaR alpha :=
    alpha_div_gammaR_mono (alphaCellLoR_nonneg n i) hlo (hup.trans_lt hhi)
  have hgamma_lo_pos : 0 < switchingGammaR (alphaCellLoR n i) :=
    switchingGammaR_alphaCellLoR_pos n b i hn hb hi
  have htau_hi_pos : 0 < switchingTauR (alphaCellHiR n i) := by
    rw [← commonBetaR_last_eq_tau_hi n b i hn hb hi]
    exact commonBetaR_pos n b i b hn hb hi
  have hgamma_alpha_pos : 0 < switchingGammaR alpha := by
    unfold switchingGammaR
    linarith
  have hgamma_le : switchingGammaR alpha ≤ switchingGammaR (alphaCellLoR n i) := by
    unfold switchingGammaR
    linarith
  have htau_ge : switchingTauR (alphaCellHiR n i) ≤ switchingTauR alpha := by
    unfold switchingTauR
    linarith
  have hcommon : switchingGammaR (alphaCellLoR n i) ≤
      switchingTauR (alphaCellHiR n i) := commonDomain_le n b i hn hb hi
  have hint : (∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i),
      x⁻¹) ≤ ∫ x in switchingGammaR alpha..switchingTauR alpha, x⁻¹ :=
    integral_inv_mono_endpoints hgamma_alpha_pos hgamma_le hcommon htau_hi_pos htau_ge
  have hI : 0 ≤ ∫ x in switchingGammaR (alphaCellLoR n i)..switchingTauR (alphaCellHiR n i),
      x⁻¹ :=
    intervalIntegral.integral_nonneg hcommon fun x hx =>
      inv_nonneg.mpr (hgamma_lo_pos.trans_le hx.1).le
  have hratio_alpha : 0 ≤ alpha / switchingGammaR alpha :=
    div_nonneg (le_trans (alphaCellLoR_nonneg n i) hlo) hgamma_alpha_pos.le
  unfold analyticA1Cell analyticA1
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hratio hint hI hratio_alpha)
    (div_nonneg (Nat.cast_nonneg _) (by norm_num [scale]))

/-- The fixed-point size relation required for `A₁` by the six-term
transfer, for the genuine analytic term and for every `α` of the cell. -/
theorem a1LowerComponent_le_analyticA1 (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) {alpha : ℝ}
    (halpha : alpha ∈ Set.Icc (alphaCellLoR n i) (alphaCellHiR n i)) :
    ((a1LowerComponent n b i : ℝ) / (scale : ℝ)) ≤ analyticA1 alpha :=
  le_trans (a1LowerComponent_le_analyticA1Cell n b i hn hb hi)
    (analyticA1Cell_le_analyticA1 n b i hn hb hi halpha)

theorem analyticA1_eq_log {alpha : ℝ} (hgamma : 0 < switchingGammaR alpha)
    (hord : switchingGammaR alpha ≤ switchingTauR alpha) :
    analyticA1 alpha =
      ((omegaLower : ℝ) / (scale : ℝ)) *
        ((alpha / switchingGammaR alpha) *
          Real.log (switchingTauR alpha / switchingGammaR alpha)) := by
  unfold analyticA1
  rw [integral_inv_eq_log_div hgamma hord]

theorem analyticA1Cell_eq_log (n b i : Nat) (hn : 0 < n) (hb : 0 < b) (hi : i + 1 < n) :
    analyticA1Cell n i =
      ((omegaLower : ℝ) / (scale : ℝ)) *
        ((alphaCellLoR n i / switchingGammaR (alphaCellLoR n i)) *
          Real.log (switchingTauR (alphaCellHiR n i) /
            switchingGammaR (alphaCellLoR n i))) := by
  have hgamma_pos : 0 < switchingGammaR (alphaCellLoR n i) :=
    switchingGammaR_alphaCellLoR_pos n b i hn hb hi
  have hcommon : switchingGammaR (alphaCellLoR n i) ≤
      switchingTauR (alphaCellHiR n i) := commonDomain_le n b i hn hb hi
  unfold analyticA1Cell
  rw [integral_inv_eq_log_div hgamma_pos hcommon]

/-- Literal `u₋ · (α/γ(α)) · log(τ(α)/γ(α))` form of the fixed-point size
relation. -/
theorem a1LowerComponent_le_analyticA1_log (n b i : Nat) (hn : 0 < n) (hb : 0 < b)
    (hi : i + 1 < n) {alpha : ℝ}
    (halpha : alpha ∈ Set.Icc (alphaCellLoR n i) (alphaCellHiR n i))
    (hgamma : 0 < switchingGammaR alpha)
    (hord : switchingGammaR alpha ≤ switchingTauR alpha) :
    ((a1LowerComponent n b i : ℝ) / (scale : ℝ)) ≤
      ((omegaLower : ℝ) / (scale : ℝ)) *
        ((alpha / switchingGammaR alpha) *
          Real.log (switchingTauR alpha / switchingGammaR alpha)) := by
  refine le_trans (a1LowerComponent_le_analyticA1 n b i hn hb hi halpha) ?_
  rw [analyticA1_eq_log hgamma hord]

end Landau
