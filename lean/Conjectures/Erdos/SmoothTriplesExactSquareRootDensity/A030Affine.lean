import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A001PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A011Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Agreement
/-! # Comparison of character twists at a common level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open DirichletCharacter
open ArrayChowla.PrimeTwist.Spectrum (conj_char)

variable {q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

/-- Equality as characters after lifting both to the product level. -/
def Aligned (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) : Prop :=
  changeLevel (dvd_mul_right q b) χ = changeLevel (dvd_mul_left b q) ψ

def quotientChar (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (q*b) :=
  changeLevel (dvd_mul_right q b) χ * (changeLevel (dvd_mul_left b q) ψ)⁻¹

theorem quotient_principal : quotientChar χ ψ = 1 ↔ Aligned χ ψ :=
  mul_inv_eq_one

theorem Aligned.conductors [NeZero q] [NeZero b] (h : Aligned χ ψ) :
    χ.conductor = ψ.conductor := by
  rw [← χ.conductor_changeLevel (dvd_mul_right q b),h,
      ψ.conductor_changeLevel (dvd_mul_left b q)]

theorem Aligned.descend [NeZero q] [NeZero b] (h : Aligned χ ψ) (hχ : χ.IsPrimitive) :
    ∃ hd : q ∣ b, changeLevel hd χ = ψ := by
  have hd : q ∣ b := by rw [← (isPrimitive_def χ).mp hχ,h.conductors]; exact ψ.conductor_dvd_level
  refine ⟨hd,changeLevel_injective (dvd_mul_left b q) ?_⟩
  rw [← changeLevel_trans]
  exact h

theorem Aligned.unique [NeZero q] (h : Aligned χ ψ) (hχ : χ.IsPrimitive)
    [NeZero b] (hψ : ψ.IsPrimitive) : q = b ∧ HEq χ ψ := by
  have e : q = b := ((isPrimitive_def χ).mp hχ).symm.trans
    (h.conductors.trans ((isPrimitive_def ψ).mp hψ))
  subst b
  exact ⟨rfl,heq_of_eq (changeLevel_injective (dvd_mul_left q q) h)⟩

theorem changed_value (χ : DirichletCharacter ℂ q) (hd : q ∣ b) {n : ℕ} (hn : n.Coprime b) :
    changeLevel hd χ n = χ n := by
  have h := χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hn)
  rwa [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd] at h

theorem primitive_value (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ.primitiveCharacter n = χ n := by
  rw [← changed_value _ χ.conductor_dvd_level hn,χ.changeLevel_primitiveCharacter]

theorem arch_quotient (s t : ℝ) (n : ℕ) : arch (s-t) n = arch s n * conj (arch t n) := by
  simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub]
  congr 1
  ring

theorem twist_quotient [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b)
    (s t : ℝ) {n : ℕ} (hn : 0 < n) (hc : n.Coprime (q*b)) :
    twist (quotientChar χ ψ) (s-t) n = twist χ s n * conj (twist ψ t n) := by
  have h := conj_char (changeLevel (dvd_mul_left b q) ψ) (n : ZMod (q*b))
  simp only [twist,← arch_eq hn,quotientChar,MulChar.mul_apply,← h,
    changed_value _ _ hc,arch_quotient,map_mul]
  ring

/-- Triangle bound with a disk-valued common center, including at nonunits. -/
theorem discrepancy_triangle {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    1-(b*conj c).re ≤ 2*(1-(a*conj b).re) + 2*(1-(a*conj c).re) := by
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re*z.re + z.im*z.im ≤ 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [hn a ha,hn b hb,hn c hc,sq_nonneg (2*a.re-b.re-c.re),
    sq_nonneg (2*a.im-b.im-c.im)]

theorem discrepancy_symm (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end
end ShiftAffine
end

-- AffineElliott.PrimeIntegral
/-! # The continuous main term and a unit-cell error for logarithmic weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory
open intervalIntegral

/-- The archimedean factor of the twist, now on real arguments. -/
def powerPhase (t v : ℝ) : ℂ := (v:ℂ)^((t:ℂ)*Complex.I)

/-- The integrand in the principal term of Lemma 3.1. -/
def primeDensity (t v : ℝ) : ℂ := powerPhase t v / (log v:ℂ)

theorem powerPhase_norm (t : ℝ) {v : ℝ} (hv : 0 < v) : ‖powerPhase t v‖ = 1 := by
  rw [powerPhase, Complex.norm_cpow_eq_rpow_re_of_pos hv]
  simp

theorem powerPhase_integrable (t : ℝ) (a b : ℝ) :
    IntervalIntegrable (powerPhase t) volume a b :=
  intervalIntegrable_cpow' (by simp)

theorem powerPhase_integral (t a b : ℝ) :
    (∫ v in a..b, powerPhase t v) =
      ((b:ℂ)^((t:ℂ)*Complex.I+1) - (a:ℂ)^((t:ℂ)*Complex.I+1)) /
        ((t:ℂ)*Complex.I+1) :=
  integral_cpow (Or.inl (by simp))

theorem powerPhase_integral_norm (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ v in a..b, powerPhase t v‖ ≤ b-a := by
  have h : ∀ v ∈ Set.uIoc a b, ‖powerPhase t v‖ ≤ 1 := by
    rw [Set.uIoc_of_le hab]
    exact fun v hv => (powerPhase_norm t (ha.trans hv.1)).le
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using norm_integral_le_of_norm_le_const h

theorem primeDensity_integrable (t : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (primeDensity t) volume a b := by
  have h : ∀ v ∈ Set.uIcc a b, 1 < v := fun _ hv => (lt_min ha hb).trans_le hv.1
  have hc : ContinuousOn (fun v => ((log v:ℝ):ℂ)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ ?_ (fun v hv => Complex.ofReal_ne_zero.mpr (log_pos (h v hv)).ne')
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_log.mono (fun v hv => (zero_lt_one.trans (h v hv)).ne'))
  unfold primeDensity
  simpa only [div_eq_mul_inv, Complex.ofReal_inv] using
    (powerPhase_integrable t a b).mul_continuousOn hc

theorem primeDensity_norm (t : ℝ) {v : ℝ} (hv : 1 < v) :
    ‖primeDensity t v‖ = (log v)⁻¹ := by
  rw [primeDensity,norm_div,powerPhase_norm t (by linarith),Complex.norm_real,
    Real.norm_of_nonneg (log_pos hv).le,one_div]

theorem log_inv_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (log b)⁻¹ ≤ (log a)⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le (log_pos ha) (log_le_log (by linarith) hab)

theorem primeDensity_short (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : b ≤ a+1) : ‖∫ v in a..b, primeDensity t v‖ ≤ (log 2)⁻¹ := by
  have hc : ∀ v ∈ Set.uIoc a b, ‖primeDensity t v‖ ≤ (log 2)⁻¹ := by
    rw [Set.uIoc_of_le hab]
    intro v hv
    rw [primeDensity_norm t (by linarith [hv.1])]
    exact log_inv_anti (by norm_num) (ha.trans hv.1.le)
  refine (norm_integral_le_of_norm_le_const hc).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (log_pos (by norm_num : (1:ℝ)<2)).le)
    (by linarith)

/-- The error from freezing the inverse logarithm at the right endpoint
is bounded by the drop of that weight across the unit interval. -/
theorem primeDensity_cell (t : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖((log (x+1))⁻¹:ℝ) * (∫ v in x..x+1, powerPhase t v) -
      ∫ v in x..x+1, primeDensity t v‖ ≤ (log x)⁻¹ - (log (x+1))⁻¹ := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((powerPhase_integrable t x (x+1)).const_mul _)
    (primeDensity_integrable t hx (by linarith))]
  have hc : ∀ v ∈ Set.uIoc x (x+1),
      ‖(((log (x+1))⁻¹:ℝ):ℂ) * powerPhase t v - primeDensity t v‖ ≤
        (log x)⁻¹ - (log (x+1))⁻¹ := by
    rw [Set.uIoc_of_le (by linarith)]
    intro v hv
    have h := hx.trans hv.1
    rw [primeDensity,div_eq_mul_inv,mul_comm (powerPhase t v),← Complex.ofReal_inv,
      ← sub_mul,← Complex.ofReal_sub,norm_mul,powerPhase_norm t (by linarith),mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (log_inv_anti h hv.2)),
      neg_sub]
    exact sub_le_sub (log_inv_anti hx hv.1.le) le_rfl
  simpa using norm_integral_le_of_norm_le_const hc

end
end ShiftAffine
end

-- AffineElliott.TwistKernel
/-! # A scalable main term for power sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral
variable {x y : ℝ}

/-- The mean of the continuous phase up to a positive endpoint. -/
def waveAverage (t x : ℝ) := powerPhase t x / ((t:ℂ)*Complex.I+1)

theorem power_exp (t : ℝ) (hx : 0 < x) :
    powerPhase t x = Complex.exp ((↑(t*log x):ℂ) * Complex.I) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.ofReal_mul]
  congr 1
  ring

theorem power_nat (t : ℝ) {n : ℕ} (hn : 0 < n) : powerPhase t n = arch t n :=
  power_exp t (Nat.cast_pos.mpr hn)

theorem power_mul (t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    powerPhase t (x*y) = powerPhase t x * powerPhase t y := by
  rw [power_exp t (mul_pos hx hy),power_exp t hx,power_exp t hy,log_mul hx.ne' hy.ne',
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_scale (t : ℝ) {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    arch t d * waveAverage t (x/d) = waveAverage t x := by
  have h : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [waveAverage,← mul_div_assoc,← power_nat _ hd,← power_mul t h (by positivity),
    mul_div_cancel₀ _ h.ne']
  rfl

theorem wave_average_bound (t : ℝ) (hx : 0 < x) : ‖waveAverage t x‖ ≤ 1 := by
  have h : 1 ≤ ‖(t:ℂ)*Complex.I+1‖ := by
    simpa using Complex.re_le_norm ((t:ℂ)*Complex.I+1)
  rw [waveAverage,norm_div,powerPhase_norm t hx]
  exact one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)

theorem wave_zero (hx : 0 < x) : waveAverage 0 x = 1 := by
  simp [waveAverage,power_exp _ hx]

theorem wave_primitive (t : ℝ) (a : ℝ) (hx : 0 < x) :
    (∫ v in a..x, powerPhase t v) =
      (x:ℂ) * waveAverage t x - (a:ℂ)^((t:ℂ)*Complex.I+1)/((t:ℂ)*Complex.I+1) := by
  rw [powerPhase_integral,sub_div,Complex.cpow_add _ _
    (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),Complex.cpow_one,waveAverage,powerPhase]
  ring

theorem power_difference (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖powerPhase t y - powerPhase t x‖ ≤ |t| * (log y - log x) := by
  have hy := hx.trans_le hxy
  have he : powerPhase t y - powerPhase t x =
      (Complex.exp (Complex.I * (↑(t*(log y-log x)):ℂ)) - 1) * powerPhase t x := by
    rw [sub_mul,one_mul,power_exp t hx,power_exp t hy,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,powerPhase_norm t hx,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy))]

theorem power_cell (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖arch t (n+1) - ∫ v in (n:ℝ)..↑(n+1:ℕ), powerPhase t v‖ ≤
      |t| * (log (n+1:ℕ)-log n) := by
  let y : ℝ := ↑(n+1:ℕ)
  have h : y = n+1 := by simp [y]
  have hl : (n:ℝ) ≤ y := by linarith
  have he : (∫ _ in (n:ℝ)..y, powerPhase t y) = arch t (n+1) := by
    rw [intervalIntegral.integral_const,show y - n = 1 by linarith,one_smul]
    exact power_nat t (Nat.succ_pos n)
  have hb : ∀ v ∈ Set.uIoc (n:ℝ) y, ‖powerPhase t y - powerPhase t v‖ ≤ |t| * (log y-log n) := by
    rw [Set.uIoc_of_le hl]
    intro v hv
    have hv' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    exact (power_difference t (hv'.trans hv.1) hv.2).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log hv' hv.1.le) _) (abs_nonneg _))
  rw [← he,← integral_sub (intervalIntegrable_const) (powerPhase_integrable _ _ _)]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by
    rw [show (y - n : ℝ) = 1 by linarith,abs_one,mul_one])

theorem power_sum (t : ℝ) (hx : 1 ≤ x) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, arch t n) - (x:ℂ) * waveAverage t x‖ ≤ 3 + |t| * log x := by
  have hi (n : ℕ) (hn : 0 < n) :
      ‖(∑ j ∈ Ioc 0 n, arch t j) - ∫ v in (1:ℝ)..n, powerPhase t v‖ ≤ 1 + |t| * log n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h,arch]
      have h₀ := Nat.pos_of_ne_zero h
      rw [sum_Ioc_succ_top (Nat.zero_le n),
        ← integral_add_adjacent_intervals (powerPhase_integrable t 1 n)
          (powerPhase_integrable t n (↑(n+1:ℕ))),add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (ih h₀) (power_cell t h₀)).trans_eq (by ring))
  have hN : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hP : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr hN
  have ha := Nat.floor_le (zero_le_one.trans hx)
  have hw := powerPhase_integral_norm t hP ha
  have hh : ‖∫ v in (⌊x⌋₊:ℝ)..x, powerPhase t v‖ ≤ 1 := hw.trans (by linarith [Nat.lt_floor_add_one x])
  have h₁ := wave_primitive t 1 (zero_lt_one.trans_le hx)
  rw [← integral_add_adjacent_intervals (powerPhase_integrable t 1 ⌊x⌋₊)
    (powerPhase_integrable t ⌊x⌋₊ x),Complex.ofReal_one,Complex.one_cpow] at h₁
  have h₂ : ‖1/((t:ℂ)*Complex.I+1)‖ ≤ 1 := by
    simpa [waveAverage,powerPhase] using wave_average_bound t (x:=1) zero_lt_one
  have h₃ := (hi _ hN).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (log_le_log hP ha) (abs_nonneg t)) (1:ℝ))
  rw [← sub_add_cancel ((x:ℂ)*waveAverage t x) (1/((t:ℂ)*Complex.I+1)),← h₁,
    ← sub_sub,← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ hh)) h₂).trans_eq (by ring))

end
end ShiftAffine
end

-- AffineElliott.PrimeEnds
/-! # Rounding both endpoints and allowing every choice of open or closed interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Integer points in a real interval of either endpoint convention.
An interval consisting of one point and an empty interval are both allowed. -/
def IntervalPoints (a b : ℝ) (S : Finset ℕ) :=
  (∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b) ∧
    ∀ n : ℕ, a < n → (n:ℝ) < b → n ∈ S

theorem norm_single_cut (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {S T : Finset ℕ} (h : #(S \ T) ≤ 1) :
    ‖(∑ n ∈ S with n.Prime, c n) - ∑ n ∈ S ∩ T with n.Prime, c n‖ ≤ 1 := by
  rw [sum_filter,sum_filter,← sum_sdiff_eq_sub (inter_subset_left),sdiff_inter_self_left]
  refine le_trans (b := ∑ _n ∈ S \ T, (1:ℝ)) (norm_sum_le_of_le _ ?_) ?_
  · intro n _
    split
    · exact hc n ‹_›
    · simp
  · simpa using (show ((#(S \ T)):ℝ) ≤ 1 by exact_mod_cast h)

theorem prime_end_change (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {S : Finset ℕ} (hS : IntervalPoints a b S) :
    ‖(∑ n ∈ S with n.Prime, c n) -
      ∑ n ∈ Icc (⌊a⌋₊+1) ⌊b⌋₊ with n.Prime, c n‖ ≤ 2 := by
  let T := Icc (⌊a⌋₊+1) ⌊b⌋₊
  have hl : ∀ n ∈ S \ T, (n:ℝ) = a := by
    intro n hn
    obtain ⟨hm,ht⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := hS.1 n hm
    exact le_antisymm (le_of_not_gt (fun h =>
      ht (mem_Icc.mpr ⟨(Nat.floor_lt ha).mpr h,Nat.le_floor hnr⟩))) hnl
  have hr : ∀ n ∈ T \ S, (n:ℝ) = b := by
    intro n hn
    obtain ⟨ht,hm⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := mem_Icc.mp ht
    exact le_antisymm ((show (n:ℝ) ≤ ⌊b⌋₊ by exact_mod_cast hnr).trans
      (Nat.floor_le (ha.trans hab))) (le_of_not_gt (fun h =>
      hm (hS.2 n ((Nat.floor_lt ha).mp hnl) h)))
  have h₁ := norm_single_cut c hc (S:=S) (T:=T)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hl i hi).trans (hl j hj).symm))
  have h₂ := norm_single_cut c hc (S:=T) (T:=S)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hr i hi).trans (hr j hj).symm))
  rw [inter_comm T S,norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

theorem prime_end_integral (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∫ v in (⌊a⌋₊:ℝ)..(⌊b⌋₊:ℝ), primeDensity t v) -
      ∫ v in a..b, primeDensity t v‖ ≤ 2*(log 2)⁻¹ := by
  have hc : ∀ {x : ℝ}, 2 ≤ x → 2 ≤ (⌊x⌋₊:ℝ) := fun {x} hx => by
    exact_mod_cast (Nat.le_floor (show ((2:ℕ):ℝ) ≤ x by simpa using hx))
  have ha' := hc ha
  have hb' := hc (ha.trans hab)
  have hsa := primeDensity_short t ha' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have hsb := primeDensity_short t hb' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < a by linarith))
    (primeDensity_integrable t (show 1 < a by linarith) (show 1 < b by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < (⌊b⌋₊:ℝ) by linarith))
    (primeDensity_integrable t (show 1 < (⌊b⌋₊:ℝ) by linarith) (show 1 < b by linarith))
  rw [two_mul]
  apply le_trans _ (add_le_add hsa hsb)
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
  linear_combination (norm:=abel) h2 - h1

end
end ShiftAffine
end

-- AffineElliott.CosinePrimitive
/-! # A bounded primitive inequality for the uniform cosine lower bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral

variable {u x a b t D c : ℝ}

/-- This bounded antiderivative minorant also works at zero frequency. -/
def cosMinor (u : ℝ) := (3 + sin u)/(1+u)
def cosSlope (u : ℝ) := (cos u * (1+u) - (3+sin u))/(1+u)^2

theorem cosMinor_range (hu : 0 ≤ u) : 0 ≤ cosMinor u ∧ cosMinor u ≤ 4 := by
  unfold cosMinor
  exact ⟨div_nonneg (by linarith [neg_one_le_sin u]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [sin_le_one u])⟩

theorem cosMinor_deriv (hu : 0 ≤ u) : HasDerivAt cosMinor (cosSlope u) u := by
  have h := (((hasDerivAt_sin u).const_add 3).div ((hasDerivAt_id' u).const_add 1) (by dsimp; positivity))
  simp only [mul_one] at h
  exact h

theorem cosSlope_bound (hu : 0 ≤ u) : u * cosSlope u ≤ cos u := by
  rw [cosSlope,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : -(1+u) * cos u ≤ u * (3+sin u) := by
    rcases le_total u 1 with h|h
    · have h' : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h').trans
        (mul_nonneg hu (by linarith [neg_one_le_sin u]))
    nlinarith [neg_one_le_cos u,neg_one_le_sin u]
  linarith only [hh]

def bandPrimitive (D c t x : ℝ) :=
  D * (log (log x) + c * cosMinor (|t| * log x))

def bandSlope (D c t x : ℝ) :=
  D / (x * log x) * (1 + c * (|t| * log x * cosSlope (|t| * log x)))

theorem band_deriv (hx : 1 < x) (D c t : ℝ) :
    HasDerivAt (bandPrimitive D c t) (bandSlope D c t x) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := hasDerivAt_log hp.ne'
  have h₁ := h.const_mul |t|
  have h₂ := (cosMinor_deriv (mul_nonneg (abs_nonneg t) hl.le)).comp x h₁
  convert ((h.log hl.ne').add (h₂.const_mul c)).const_mul D using 1
  all_goals first | rfl | (unfold bandSlope; field_simp)

theorem bandSlope_le (hD : 1 < D) (hd : D ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandSlope D c t x ≤ (1+c*cos (t * log x))/log x := by
  have hl := log_pos (hD.trans_le hd)
  have hp := zero_lt_one.trans (hD.trans_le hd)
  have he : cos (|t| * log x) = cos (t * log x) := by
    rw [← abs_of_pos hl,← abs_mul,cos_abs,abs_of_pos hl]
  have h := cosSlope_bound (mul_nonneg (abs_nonneg t) hl.le)
  rw [he] at h
  have hs : 0 ≤ 1+c*cos (t*log x) := by nlinarith [neg_one_le_cos (t*log x)]
  unfold bandSlope
  calc
    _ ≤ D / (x*log x) * (1 + c*cos (t*log x)) := by
      have : 0 < D := by linarith
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hc))
        (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hl]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs) hl.le]

end
end ShiftAffine
end

-- AffineElliott.CosineBand
/-! # A lower estimate for the principal terms over any prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral
variable {D b t c x : ℝ}

theorem powerPhase_re (t : ℝ) (hx : 0 < x) :
    (powerPhase t x).re = cos (t * log x) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,← Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul]
  congr 2
  ring

def cosinePair (c t x : ℝ) := primeDensity 0 x + (c:ℂ) * primeDensity t x

theorem cosinePair_re (c t : ℝ) (hx : 0 < x) :
    (cosinePair c t x).re = (1 + c*cos (t*log x))/log x := by
  rw [cosinePair,Complex.add_re,Complex.re_ofReal_mul,primeDensity,primeDensity,
    Complex.div_ofReal_re,Complex.div_ofReal_re,powerPhase_re 0 hx,powerPhase_re t hx,
    zero_mul,cos_zero,add_div,mul_div_assoc]

theorem cosine_integral (hD : 1 < D) (hb : D ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandPrimitive D c t b - bandPrimitive D c t D ≤
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
  have h₀ := primeDensity_integrable 0 hD (hD.trans_le hb)
  have h₁ := primeDensity_integrable t hD (hD.trans_le hb)
  have hi : IntervalIntegrable (cosinePair c t) volume D b :=
    h₀.add (h₁.const_mul _)
  have he : (∫ x in D..b, (cosinePair c t x).re) =
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h₀ (h₁.const_mul _),
      integral_of_le hb,integral_of_le hb]
    exact Complex.reCLM.integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi)
  rw [← he]
  apply sub_le_integral_of_hasDeriv_right_of_le (g':=bandSlope D c t) hb
  · exact fun x hx => (band_deriv (hD.trans_le hx.1) _ _ _).continuousAt.continuousWithinAt
  · exact fun x hx => (band_deriv (hD.trans hx.1) _ _ _).hasDerivWithinAt
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hi).re
  intro x hx
  rw [cosinePair_re _ _ (zero_lt_one.trans (hD.trans hx.1))]
  exact bandSlope_le hD hx.1.le hc hc' t

end
end ShiftAffine
end

-- AffineElliott.RoughCount
/-! # A rough count from the cofactor injection and Chebyshev -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

variable {N : ℕ} {y : ℝ}

/-- A cofactor divisor of a rough number is still rough. -/
theorem large_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (h : smooth y n = 1) :
    smooth y (n/d) = 1 := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  apply ((smooth_mul_eq_one hd' (Nat.div_pos (Nat.le_of_dvd hn hd) hd')).mp _).2
  rwa [Nat.mul_div_cancel' hd]

theorem sum_log_large_le (y : ℝ) (N : ℕ) :
    ∑ d ∈ largeParts y N, log d ≤ (log 4 + 4) * N * ∑ d ∈ largeParts y N, 1 / (d:ℝ) := by
  let F (d u : ℕ) := if smooth y d = 1 then vonMangoldt u else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show largeParts y N ⊆ Ioc 0 N from filter_subset _ _) (fun n _ _ =>
          sum_nonneg (fun d _ => by unfold F; split; exact vonMangoldt_nonneg; exact le_rfl)))
      refine sum_le_sum fun n hn => le_of_eq ?_
      rw [← vonMangoldt_sum,← Nat.sum_div_divisors]
      refine sum_congr rfl fun d hd => ?_
      have h : smooth y d = 1 := by
        have e := large_div (mem_large.mp hn).1.1 (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
          (mem_large.mp hn).2
        rwa [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (mem_large.mp hn).1.1.ne'] at e
      simp [F,h]
    _ = ∑ d ∈ largeParts y N, ∑ u ∈ Ioc 0 (N/d), vonMangoldt u := by
      rw [hyperbola,largeParts,sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : smooth y d = 1 <;> simp [F,h]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_large.mp hd).1.1
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/d by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      exact h.trans_eq (by ring)

theorem rough_count_aux (hN : 0 < N) (y : ℝ) :
    ((largeParts y N).card:ℝ) * log N ≤
      ∑ d ∈ largeParts y N, log d + 2 * N := by
  have h := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h
  have he : ∑ d ∈ largeParts y N, (log N-log d) ≤ ∑ d ∈ Ioc 0 N, (log N-log d) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hd).1)
        (Nat.cast_le.mpr (mem_Ioc.mp hd).2))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero] at he
  linarith

def roughTail (y : ℝ) (N : ℕ) := (largeParts y N).erase 1

theorem mem_roughTail {d : ℕ} :
    d ∈ roughTail y N ↔ 1 < d ∧ d ≤ N ∧ smooth y d = 1 := by
  rw [roughTail,mem_erase,mem_large]
  omega

/-- Uniform in the cutoff, including when there is no nontrivial cofactor. -/
theorem rough_count (hy : 1 ≤ y) (hl : 1 ≤ log y) (N : ℕ) :
    ((roughTail y N).card:ℝ) ≤ (32 / log y) * N := by
  have hy0 := zero_lt_one.trans_le hy
  have hl0 := zero_lt_one.trans_le hl
  by_cases he : y ≤ N
  · have hn := hy.trans he
    have hN := rough_count_aux (show 0 < N by exact_mod_cast hn) y
    have h := large_harmonic hy he hl
    have e := sum_log_large_le y N
    have g : log 4 + 4 ≤ 9 := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
    have ho : (0:ℝ) ≤ log 4 + 4 := by positivity
    have hp := log_le_log hy0 he
    have hx := zero_lt_one.trans_le (hl.trans hp)
    have hcard : ((roughTail y N).card:ℝ) ≤ (largeParts y N).card :=
      Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    apply hcard.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl0]
    apply le_of_mul_le_mul_right _ hx
    have he' := mul_le_mul_of_nonneg_left h (mul_nonneg ho (Nat.cast_nonneg N))
    have he'' := mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg N) hx.le)
    have hs := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_right (hN.trans (add_le_add_left e _)) hl0.le,
      he',he'',hs,mul_pos (Nat.cast_pos.mpr (show 0 < N by exact_mod_cast hn)) hx]
  · have h : roughTail y N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨h,k,l⟩ := mem_roughTail.mp hd
      rw [smooth_of_le (by omega) ((Nat.cast_le.mpr k).trans (le_of_not_ge he))] at l
      omega
    rw [h,card_empty,Nat.cast_zero]
    positivity

end
end ShiftAffine
end

-- AffineElliott.BandCost
/-! # Reciprocal mass on a logarithmic interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N : ℕ} {y R B : ℝ}

theorem nat_div_cast_le (a b : ℕ) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  by_cases h : 0 < b
  · exact (le_div_iff₀ (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  simp [show b = 0 by omega]

/-- A initialSegment estimate is only needed for the selected d. In particular they
can be restricted to a range where the estimate is known. -/
theorem band_cost {T : Finset ℕ} {f : ℕ → ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : ∀ d ∈ T, 0 < d ∧ d ≤ N ∧ log N - log d ≤ R ∧ 0 ≤ f d)
    (hc : ∀ u : ℕ, ∑ d ∈ T with d ≤ u, f d ≤ B*u) :
    ∑ d ∈ T, f d / d ≤ 2 * B * (1+R) := by
  let W := ⌊exp R⌋₊
  let A := Ioc 0 W
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ (d : ℕ) (hd : d ∈ T) :
      f d / d * N ≤ 2 * ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
    obtain ⟨e,l,r,k⟩ := h d hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hl : N/d ≤ W := by
      apply Nat.le_floor
      refine (nat_div_cast_le _ _).trans ?_
      rw [← log_le_iff_le_exp (by positivity),log_div h₀.ne' hd₀.ne']
      exact r
    have ha : A.filter (fun u => d ≤ N/u) = Ioc 0 (N/d) := by
      ext u
      simp only [A,mem_filter,mem_Ioc]
      by_cases hu : 0 < u
      · rw [Nat.le_div_iff_mul_le hu,Nat.le_div_iff_mul_le e,mul_comm d]
        have he : u*d ≤ N ↔ u ≤ N/d := (Nat.le_div_iff_mul_le e).symm
        exact ⟨fun h => ⟨hu,h.2⟩,fun h => ⟨⟨hu,(he.mp h.2).trans hl⟩,h.2⟩⟩
      simp [hu]
    rw [← sum_filter,ha,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
    have hn : N ≤ 2 * (N/d)*d := by
      apply (Nat.lt_mul_div_succ N e).le.trans
      rw [mul_comm _ d]
      exact Nat.mul_le_mul_left d (by have := Nat.div_pos l e; omega)
    rw [div_mul_eq_mul_div,div_le_iff₀ hd₀]
    linarith only [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ 2 * (↑(N/d : ℕ):ℝ)*d by
      exact_mod_cast hn) k]
  have h₂ : ∑ u ∈ A, 1/(u:ℝ) ≤ 1+R := by
    have hW : 1 ≤ W := Nat.le_floor (by simpa using one_le_exp_iff.mpr hR)
    rw [harmonic_prefix]
    refine (harmonic_le_one_add_log W).trans (by
      have hl := log_le_log (show (0:ℝ)<W by positivity) (Nat.floor_le (exp_pos R).le)
      rw [log_exp] at hl
      linarith)
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ ≤ 2 * ∑ d ∈ T, ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
      rw [sum_mul,mul_sum]
      exact sum_le_sum h₁
    _ ≤ 2 * ∑ u ∈ A, (B*N)*(1/(u:ℝ)) := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
      rw [← sum_filter]
      exact (hc _).trans ((mul_le_mul_of_nonneg_left (nat_div_cast_le _ _) hB).trans_eq (by ring))
    _ ≤ _ := by rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hB h₀.le)]

/-- Reciprocal cost of nontrivial rough parts in the last R logarithmic units. -/
theorem rough_band {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ roughTail y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
  have hs := zero_lt_one.trans_le hl
  refine le_trans (band_cost (f:=fun _ => 1) hN hR (B:=32/log y) (by positivity) ?_ ?_)
    (by exact le_of_eq (by ring))
  · intro d hd
    obtain ⟨l,r,_⟩ := mem_roughTail.mp (h d hd).1
    exact ⟨by omega,r,(h d hd).2,zero_le_one⟩
  · intro u
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (rough_count hy hl u)
    intro d hd
    obtain ⟨e,l⟩ := mem_filter.mp hd
    obtain ⟨r,_,k⟩ := mem_roughTail.mp (h d e).1
    exact mem_roughTail.mpr ⟨r,l,k⟩

theorem rough_window {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 1 + 64 * (1+R) / log y := by
  have e : ∑ d ∈ T.erase 1, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
    refine rough_band hy hl hN hR (fun d hd => ?_)
    obtain ⟨l,r⟩ := mem_erase.mp hd
    exact ⟨mem_erase.mpr ⟨l,(h d r).1⟩,(h d r).2⟩
  by_cases h₁ : 1 ∈ T
  · rw [← sum_erase_add _ _ h₁,Nat.cast_one,div_one]
    linarith
  rw [erase_eq_of_notMem h₁] at e
  linarith

end
end ShiftAffine
end

-- AffineElliott.SmoothTail
/-! # A first-moment substitute for the smooth upper tail -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N : ℕ} {y R : ℝ}

theorem smooth_log (hy : 1 ≤ y) {n : ℕ} (hn : 0 < n) :
    log (smooth y n) = ∑ p ∈ primes y, (n.factorization p:ℝ) * log p := by
  have e : log (smooth y n) =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), (n.factorization p:ℝ) * log p := by
    unfold smooth
    rw [Nat.cast_prod,log_prod (by
      intro p hp
      have h := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
      positivity)]
    simp [log_pow]
  rw [e]
  have hy' := zero_le_one.trans hy
  refine sum_subset ?_ ?_
  · intro p hp
    exact (primes_mem hy').mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2⟩
  · intro p hp h
    obtain ⟨e,g⟩ := (primes_mem hy').mp hp
    have hd : ¬ p ∣ n := fun h₁ => h (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨e,h₁,hn.ne'⟩,g⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem valuation_budget {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) ≤ 2*N/(p:ℝ) := by
  have hs : Ioc 0 N = Ico 1 (N+1) := by ext; simp; omega
  have h := Nat.factorization_factorial_le_div_pred hp N
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs,le_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
  have he : p ≤ 2 * (p-1) := by have := hp.two_le; omega
  have e : (∑ n ∈ Ico 1 (N+1), n.factorization p) * p ≤ 2*N := by
    apply (Nat.mul_le_mul h he).trans
    rw [← mul_assoc,mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N _)
  exact_mod_cast e

theorem smooth_log_total (hy : 1 ≤ y) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log (smooth y n) ≤ 4*N*log y := by
  calc
    _ = ∑ p ∈ primes y, ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) * log p := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => smooth_log hy (mem_Ioc.mp hn).1
    _ ≤ 2*N * ∑ p ∈ primes y, log p / (p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := (mem_filter.mp hp).2
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (valuation_budget h N)
        (log_nonneg (by exact_mod_cast h.one_le))).trans_eq (by ring)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (log_prime_budget hy) (Nat.cast_nonneg (α:=ℝ) N)]

theorem log_width_total (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y) :
    ∑ d ∈ largeParts y N, ((smallParts y (N/d)).card:ℝ) * (log N - log d) ≤ 6*N*log y := by
  have e := cofactor_sum y N fun d _ => log N - log d
  simp only [sum_const,nsmul_eq_mul] at e
  rw [← e]
  have h : ∑ n ∈ Ioc 0 N, (log N - log (rough y n)) =
      ∑ n ∈ Ioc 0 N, (log (smooth y n) + (log N - log n)) := by
    refine sum_congr rfl fun n hn => ?_
    have h := (mem_Ioc.mp hn).1
    obtain ⟨hu,hv⟩ := parts_pos y h
    have k := log_mul (show (0:ℝ) < _ from Nat.cast_pos.mpr hu).ne' (show (0:ℝ) < _ from Nat.cast_pos.mpr hv).ne'
    rw [← Nat.cast_mul,parts_mul _ h] at k
    linarith
  rw [h,sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  have g := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at g
  linarith [smooth_log_total hy N,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

/-- If the remaining initialSegment is exceptionally long, its cofactor mass is small.
The same estimate handles a fixed threshold and the growing one of Section 3. -/
theorem long_tail {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y)
    (hR : 0 < R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ R * log y ≤ log N - log d) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 6/R * N := by
  have hl' := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_right _ (mul_pos hR hl')
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) * (log N - log d) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd).2 (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show T ⊆ largeParts y N from fun d hd => (h d hd).1)
      fun d hd _ => mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log
        (Nat.cast_pos.mpr (mem_large.mp hd).1.1) (Nat.cast_le.mpr (mem_large.mp hd).1.2)))
    _ ≤ _ := log_width_total hN hy hl
    _ = _ := by field_simp

end
end ShiftAffine
end

-- AffineElliott.TwistedMean
/-! # Exact twisted means and finite convolutions at real cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x y : ℝ} {f g h : ℕ → ℂ}

/-- One-variable mean with an arbitrary real endpoint, using n^it. -/
def tmean (t x : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n) / x

theorem tmean_zero (x : ℝ) (f : ℕ → ℂ) :
    tmean 0 x f = (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) / x := by simp [tmean,arch]

theorem tmean_bound (t : ℝ) (hx : 0 < x) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖tmean t x f‖ ≤ 1 := by
  rw [tmean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx,one_mul]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simpa using Nat.floor_le hx.le
  intro n hn
  have h := (mem_Ioc.mp hn).1
  rw [norm_mul,(arch_phase _).2 _ h,mul_one]
  exact hf _ h

theorem tmean_congr (t x : ℝ) (h : ∀ n, 0 < n → f n = g n) :
    tmean t x f = tmean t x g := by
  unfold tmean
  congr 1
  exact sum_congr rfl fun n hn => by rw [h n (mem_Ioc.mp hn).1]

theorem tmean_sub (t x : ℝ) (z : ℂ) (f g : ℕ → ℂ) :
    tmean t x (fun n => f n - z*g n) = tmean t x f - z*tmean t x g := by
  simp only [tmean,sub_mul,sum_sub_distrib,sub_div,mul_assoc,← mul_sum,mul_div_assoc]

theorem tmean_one (t : ℝ) (hx : 1 ≤ x) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ (3+|t| * log x)/x := by
  have h := zero_lt_one.trans_le hx
  have he : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [tmean,one_mul]
  rw [div_sub' he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact div_le_div_of_nonneg_right (power_sum t hx) h.le

/-- An identity on positive integers suffices for all normalized sums. -/
def Convolves (g h f : ℕ → ℂ) : Prop :=
  ∀ n, 0 < n → f n = ∑ d ∈ n.divisors, g d * h (n/d)

theorem tmean_convolution (t : ℝ) (hx : 0 < x) (e : Convolves g h f) :
    tmean t x f =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (g d / d) * arch t d * tmean t (x/d) h := by
  let F := fun d n : ℕ => g d * arch t d * (h n * arch t n)
  have he : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d (n/d) := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Ioc.mp hn).1
    rw [e n hn',sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have dd := (Nat.mem_divisors.mp hd).1
    have ha := (arch_phase t).1.2.2 _ _ hd' (Nat.div_pos (Nat.le_of_dvd hn' dd) hd')
    rw [Nat.mul_div_cancel' dd] at ha
    rw [ha]
    unfold F
    ring
  rw [tmean,he,hyperbola,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast]
  unfold F
  rw [← mul_sum]
  field_simp

theorem marked_tmean (t : ℝ) (hx : 0 < x) (y : ℝ) (f B : ℕ → ℂ) :
    tmean t x (marked y f B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (B d / d) * arch t d *
      tmean t (x/d) (fun n => if smooth y n = n then f n else 0) := by
  rw [tmean,group_marked _ _ _ _ _ (arch_phase t).1.2.2,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_large.mp hd).1.1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp only [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast,
    ite_mul,zero_mul,← sum_filter,smallParts]
  field_simp

end
end ShiftAffine
end

-- AffineElliott.Central
/-! # Localization to a single smooth sum with large mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N : ℕ} {y U : ℝ} {f B w : ℕ → ℂ}

theorem smallParts_le (N : ℕ) (y : ℝ) : ((smallParts y N).card:ℝ) ≤ N := by
  exact_mod_cast (card_le_card (show smallParts y N ⊆ Ioc 0 N from filter_subset _ _)).trans
    (by simp)

theorem div_log_lower {d : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    log N - log d - 1 ≤ log (N/d : ℕ) := by
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr (hd.trans_le hn)
  have h₁ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₂ : (0:ℝ) < ↑(N/d : ℕ) := Nat.cast_pos.mpr (Nat.div_pos hn hd)
  have he : N ≤ 2 * d * (N/d) := by
    apply (Nat.lt_mul_div_succ N hd).le.trans
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left d (by have := Nat.div_pos hn hd; omega)
  have h := log_le_log h₀ (show (N:ℝ) ≤ 2 * d * ↑(N/d : ℕ) by exact_mod_cast he)
  rw [log_mul (by positivity) h₂.ne',log_mul (by positivity) h₁.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem short_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d < log y / U) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 128/U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he : ∑ d ∈ T, 1/(d:ℝ) ≤ 64 * (1+log y/U) / log y := by
    refine rough_band hy (by linarith) hN (by positivity) ?_
    intro d hd
    obtain ⟨e,r⟩ := h d hd
    refine ⟨mem_erase.mpr ⟨?_,e⟩,r.le⟩
    rintro rfl
    rw [Nat.cast_one,log_one,sub_zero] at r
    exact r.not_ge hL
  have hk : 64 * (1+log y/U) / log y ≤ 128/U := by
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (smallParts_le _ _).trans
    ((nat_div_cast_le N d).trans_eq (by ring))

theorem middle_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ U * log y) :
    ∑ d ∈ T, ((N/d:ℕ):ℝ) ≤ 130 * U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he := rough_window hy (by linarith) hN (show 0 ≤ U * log y by positivity) h
  have hk : 1 + 64 * (1+U*log y)/log y ≤ 130*U := by
    field_simp
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (nat_div_cast_le N d).trans_eq (by ring)

theorem central_charge {g : ℕ → ℝ}
    (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ largeParts y N, g d ≤ (smallParts y (N/d)).card)
    (hc : ∀ d ∈ largeParts y N, log y / U ≤ log N - log d →
      log N - log d < U * log y → g d ≤ (↑(N/d:ℕ):ℝ) / U^2) :
    ∑ d ∈ largeParts y N, g d ≤ 264 / U * N := by
  have hu : 0 < U := by linarith
  let T := (largeParts y N).filter fun d : ℕ => ¬ log N - log d < log y / U
  let E := (largeParts y N).filter fun d : ℕ => log N - log d < log y / U
  let C := T.filter fun d : ℕ => log N - log d < U*log y
  let D := T.filter fun d : ℕ => ¬ log N - log d < U*log y
  have h₁ : ∑ d ∈ E, g d ≤ 128/U*N :=
    (sum_le_sum fun d hd => h d (mem_filter.mp hd).1).trans
      (short_mass hN hy hU hs hL fun _ hd => mem_filter.mp hd)
  have h₂ : ∑ d ∈ D, g d ≤ 6/U*N := by
    refine (sum_le_sum fun d hd => h d (mem_filter.mp (mem_filter.mp hd).1).1).trans
      (long_tail hN hy (by linarith) hu ?_)
    intro d hd
    obtain ⟨e,k⟩ := mem_filter.mp hd
    exact ⟨(mem_filter.mp e).1,le_of_not_gt k⟩
  have h₃ : ∑ d ∈ C, g d ≤ 130/U*N := by
    calc
      _ ≤ ∑ d ∈ C, (↑(N/d:ℕ):ℝ)/U^2 := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨e,k⟩ := mem_filter.mp hd
        have l := mem_filter.mp e
        exact hc d l.1 (le_of_not_gt l.2) k
      _ ≤ 130*U*N/U^2 := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (middle_mass hN hy hU hs (fun _ hd =>
          ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2.le⟩)) (by positivity)
      _ = _ := by field_simp
  have ht : ∑ d ∈ largeParts y N, g d =
      (∑ d ∈ E, g d) + ((∑ d ∈ C, g d) + ∑ d ∈ D, g d) := by
    unfold C D
    rw [sum_filter_add_sum_filter_not]
    unfold E T
    rw [sum_filter_add_sum_filter_not]
  rw [ht]
  exact (add_le_add h₁ (add_le_add h₃ h₂)).trans_eq (by ring)

/-- Finite inverse step for a single marked mean. No multiplicativity is needed
for f here and B is unrestricted apart from its norm. -/
theorem central_smooth (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (hw : CompleteDisk w)
    (hl : 264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * w n‖) :
    ∃ v : ℕ, 0 < v ∧ v ≤ N ∧ log y / U - 1 ≤ log v ∧
      (v:ℝ) / U^2 < ‖∑ n ∈ smallParts y v, f n * w n‖ := by
  rw [group_marked _ _ _ _ _ hw.2.2] at hl
  by_contra! h
  apply hl.not_ge
  apply le_trans (norm_sum_le _ _)
  refine le_trans (sum_le_sum (g:=fun d => ‖∑ u ∈ smallParts y (N/d), f u * w u‖)
    (fun d hd => ?_)) (central_charge hN hy hU hs hL ?_ ?_)
  · have hd' := (mem_large.mp hd).1.1
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 d hd')).trans (hB d hd'))
  · intro d _
    apply le_trans (norm_sum_le _ _)
    apply sum_le_card_nsmul _ _ 1 (fun n hn => ?_) |>.trans
    · simp
    have hn' := (mem_small.mp hn).1.1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n hn')).trans (hf n hn')
  · intro d hd e _
    obtain ⟨⟨r,t⟩,_⟩ := mem_large.mp hd
    exact h _ (Nat.div_pos t r) (Nat.div_le_self _ _) (by linarith [div_log_lower r t])

end
end ShiftAffine
end

-- AffineElliott.Moebius
/-! # Inclusion-exclusion on the rough part -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArithmeticFunction (moebius abs_moebius_le_one)

def muC (d : ℕ) : ℂ := moebius d

def roughMu (y : ℝ) (d : ℕ) := if smooth y d = 1 then muC d else 0

theorem mu_norm (d : ℕ) : ‖muC d‖ ≤ 1 := by
  simpa [muC] using (show |(moebius d:ℝ)| ≤ 1 by exact_mod_cast
    (show |moebius d| ≤ 1 from abs_moebius_le_one))

theorem mu_sum (n : ℕ) : ∑ d ∈ n.divisors, muC d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,muC] using h

theorem rough_divisors (y : ℝ) {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => smooth y d = 1) = (rough y n).divisors := by
  ext d
  have hr := (parts_pos y hn).2
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩
    have hp := Nat.pos_of_dvd_of_pos hd hn
    have he := rough_mul y hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
    rw [Nat.mul_div_cancel' hd,rough_of_large hp h] at he
    exact ⟨⟨_,he⟩,hr.ne'⟩
  · rintro ⟨h,_⟩
    have hp := Nat.pos_of_dvd_of_pos h hr
    have e := smooth_mul_eq_one (y:=y) hp (Nat.div_pos (Nat.le_of_dvd hr h) hp)
    rw [Nat.mul_div_cancel' h] at e
    exact ⟨⟨dvd_trans h ⟨_,(parts_mul y hn).symm.trans (mul_comm _ _)⟩,hn.ne'⟩,
      (e.mp (smooth_rough y hn)).1⟩

def smoothTest (y : ℝ) (n : ℕ) : ℂ := if smooth y n = n then 1 else 0

theorem smooth_convolution (y : ℝ) : Convolves (roughMu y) (fun _ => 1) (smoothTest y) := by
  intro n hn
  have h : smooth y n = n ↔ rough y n = 1 :=
    ⟨rough_of_small hn,fun e => by simpa [e] using parts_mul y hn⟩
  simp only [roughMu,mul_one,← sum_filter,rough_divisors y hn,mu_sum,smoothTest,h]

theorem smooth_mean (t y : ℝ) {x : ℝ} (hx : 0 < x) :
    tmean t x (smoothTest y) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (muC d / d) * arch t d * tmean t (x/d) (fun _ => 1) := by
  rw [tmean_convolution t hx (smooth_convolution y),largeParts,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : smooth y d = 1 <;> simp [roughMu,h]

theorem smooth_size (t x y : ℝ) (hx : 0 < x) :
    ‖tmean t x (smoothTest y)‖ ≤ ((smallParts y ⌊x⌋₊).card:ℝ)/x := by
  simp only [tmean,smoothTest,ite_mul,one_mul,zero_mul,← sum_filter,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,smallParts]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hx.le
  exact (sum_le_card_nsmul _ _ 1 (fun n hn =>
    ((arch_phase t).2 n (mem_Ioc.mp (mem_filter.mp hn).1).1).le)).trans_eq (by simp)

end
end ShiftAffine
end

-- AffineElliott.MeanCompare
/-! # Transferring a mean estimate through a finite divisor sum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {x x' y t ε δ : ℝ} {g h : ℕ → ℂ} {S T : Finset ℕ}

/-- Contribution of a fixed outer divisor to a twisted mean. -/
def outerTerm (g h : ℕ → ℂ) (t x : ℝ) (d : ℕ) :=
  g d / d * arch t d * tmean t (x/d) h

theorem outer_norm (g h : ℕ → ℂ) (t x : ℝ) {d : ℕ} (hd : 0 < d) :
    ‖outerTerm g h t x d‖ = ‖g d‖/d * ‖tmean t (x/d) h‖ := by
  rw [outerTerm,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d hd,mul_one]

theorem outer_bound (t : ℝ) (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (hh : ∀ n, 0 < n → ‖h n‖ ≤ 1) :
    ‖outerTerm g h t x d‖ ≤ ‖g d‖/d := by
  rw [outer_norm _ _ _ _ hd]
  exact mul_le_of_le_one_right (by positivity) (tmean_bound _ (by positivity) hh)

theorem outer_drift (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (he : ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d‖ ≤ ‖g d‖/d * ε := by
  have e : outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d =
      (g d / d * arch t d) *
      (tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h) := by
    simp only [outerTerm,show arch 0 d = 1 by simp [arch],mul_one,mul_sub]
    rw [← mul_assoc _ (waveAverage t (x/d)),mul_assoc _ (arch t d) (waveAverage t (x/d)),wave_scale _ hd hx]
    ring
  rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 _ hd,mul_one]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem compare_main (hx : 0 < x)
    (he : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖(∑ d ∈ T, outerTerm g h t x d) - waveAverage t x * ∑ d ∈ T, outerTerm g h 0 x' d‖ ≤
      (∑ d ∈ T, ‖g d‖/d) * ε := by
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun d hd => outer_drift hx (he d hd).1 (he d hd).2)

theorem sum_restrict {f : ℕ → ℂ} (h : T ⊆ S) :
    ‖(∑ d ∈ S, f d) - ∑ d ∈ T, f d‖ ≤ ∑ d ∈ S \ T, ‖f d‖ := by
  rw [← sum_sdiff_eq_sub h]
  exact norm_sum_le _ _

theorem compare_three {a b c d z : ℂ} {δ' : ℝ} (hz : ‖z‖ ≤ 1)
    (ha : ‖a-b‖ ≤ δ) (hb : ‖b-z*c‖ ≤ ε) (hc : ‖d-c‖ ≤ δ') :
    ‖a-z*d‖ ≤ δ + ε + δ' := by
  have hd : ‖z*c-z*d‖ ≤ δ' := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hc
  rw [show a-z*d = (a-b)+(b-z*c)+(z*c-z*d) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hd)

theorem sum_rough_late {R : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hx : 1 ≤ x)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y ⌊x⌋₊ ∧ d ≠ 1 ∧ log x - log d ≤ R) :
    ∑ d ∈ T, 1/(d:ℝ) ≤ 64*(1+R)/log y := by
  have h₁ := Nat.floor_pos.mpr hx
  refine rough_band hy hl h₁ hR fun d hd => ?_
  obtain ⟨e,k,l⟩ := h d hd
  exact ⟨mem_erase.mpr ⟨k,e⟩, by
    linarith [log_le_log (Nat.cast_pos.mpr h₁) (Nat.floor_le (zero_le_one.trans hx))]⟩

theorem log_floor_iff {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    d ≤ ⌊x⌋₊ ↔ log d ≤ log x := by
  rw [log_le_log_iff (Nat.cast_pos.mpr hd) hx,Nat.le_floor_iff hx.le]

end
end ShiftAffine
end

-- AffineElliott.DirichletDiff
/-! # Divisor coefficients for multiplicative factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArithmeticFunction (moebius zeta)
variable {f : ℕ → ℂ} {n p d a : ℕ}

/-- The zero extension as an arithmetic function. -/
def arithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨positivePart f,by simp [positivePart]⟩

theorem arithmetic_pos (f : ℕ → ℂ) (hn : 0 < n) : arithmetic f n = f n := by
  change positivePart f n = _
  simp [positivePart,hn.ne']

theorem arithmetic_mult (hf : MultiplicativeDisk f) : (arithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨(arithmetic_pos f one_pos).trans hf.1,?_⟩
  intro m n hm hn e
  have hm' := Nat.pos_of_ne_zero hm
  have hn' := Nat.pos_of_ne_zero hn
  rw [arithmetic_pos f (Nat.mul_pos hm' hn'),arithmetic_pos f hm',arithmetic_pos f hn',
    hf.2.2 _ _ hm' hn' e]

/-- Dirichlet convolution with the Möbius function. -/
def diffFun (f : ℕ → ℂ) := arithmetic f * (moebius : ArithmeticFunction ℂ)

def diffCoeff (f : ℕ → ℂ) (n : ℕ) : ℂ := diffFun f n

theorem diff_mult (hf : MultiplicativeDisk f) : (diffFun f).IsMultiplicative :=
  (arithmetic_mult hf).mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem diff_sum (f : ℕ → ℂ) (hn : 0 < n) : ∑ d ∈ n.divisors, diffCoeff f d = f n := by
  unfold diffCoeff diffFun
  rw [← ArithmeticFunction.coe_mul_zeta_apply,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,
    mul_one,arithmetic_pos f hn]

theorem diff_one (hf : MultiplicativeDisk f) : diffCoeff f 1 = 1 := (diff_mult hf).map_one

theorem diff_prime_pow (f : ℕ → ℂ) (hp : p.Prime) (a : ℕ) :
    diffCoeff f (p^(a+1)) = f (p^(a+1)) - f (p^a) := by
  have h := diff_sum f (pow_pos hp.pos (a+1))
  have g := diff_sum f (pow_pos hp.pos a)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at g
  rw [g] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

theorem diff_prime_norm (hf : Phase f) (hp : p.Prime) (ha : 0 < a) :
    ‖diffCoeff f (p^a)‖ = ‖f p - 1‖ := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [diff_prime_pow _ hp,pow_succ,hf.1.2.2 _ _ (pow_pos hp.pos _) hp.pos,
    ← mul_sub_one,norm_mul,hf.2 _ (pow_pos hp.pos _),one_mul]

theorem mult_product {R : Type*} [CommMonoidWithZero R] {F : ArithmeticFunction R}
    (hf : F.IsMultiplicative) (hn : 0 < n) :
    F n = ∏ p ∈ n.primeFactors, F (p^n.factorization p) := by
  simpa only [Finsupp.prod,Nat.support_factorization] using hf.multiplicative_factorization F hn.ne'

theorem prime_power_pos (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem diff_product (hf : MultiplicativeDisk f) (hn : 0 < n) :
    diffCoeff f n = ∏ p ∈ n.primeFactors, diffCoeff f (p^n.factorization p) :=
  mult_product (diff_mult hf) hn

theorem diff_norm (hf : Phase f) (hn : 0 < n) :
    ‖diffCoeff f n‖ = ∏ p ∈ n.primeFactors, ‖f p - 1‖ := by
  rw [diff_product hf.1.disk hn,norm_prod]
  exact prod_congr rfl fun p hp =>
    diff_prime_norm hf (Nat.mem_primeFactors.mp hp).1 (prime_power_pos hp)

theorem diff_support (hf : Phase f) (hn : 0 < n)
    (h : diffCoeff f n ≠ 0) (hp : p ∈ n.primeFactors) : f p ≠ 1 := by
  have e := (norm_ne_zero_iff.mpr h)
  rw [diff_norm hf hn] at e
  intro hh
  exact e (prod_eq_zero hp (by simp [hh]))

theorem diff_abs_bound (hf : MultiplicativeDisk f) (hn : 0 < n) :
    ‖diffCoeff f n‖ ≤ 2^n.primeFactors.card := by
  rw [diff_product hf hn,norm_prod,← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have pr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (prime_power_pos hp).ne'
  rw [ha,diff_prime_pow _ pr]
  exact (norm_sub_le _ _).trans ((add_le_add (hf.2.1 _ (pow_pos pr.pos _))
    (hf.2.1 _ (pow_pos pr.pos _))).trans_eq (by norm_num))

end
end ShiftAffine
end

-- AffineElliott.SmoothDrift
/-! # Uniform power twists of the smooth counting function -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {K x x' y t L : ℝ}

def smoothDensity (y L : ℝ) :=
  ∑ d ∈ largeParts y ⌊exp L⌋₊, muC d / (d:ℂ)

theorem smooth_inner (hl' : 0 ≤ L) (hx : 0 < x) (hL : L ≤ log x) (t y : ℝ) :
    ‖(∑ d ∈ largeParts y ⌊exp L⌋₊, outerTerm muC (fun _ => 1) t x d) -
      waveAverage t x * smoothDensity y L‖ ≤
    exp L * ((3+|t| * log x)/x) := by
  have h₀ : exp L ≤ x := (le_log_iff_exp_le hx).mp hL
  have hl : 0 ≤ log x := hl'.trans hL
  rw [smoothDensity,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((3+|t| * log x)/x) ?_).trans ?_)
  · intro d hd
    obtain ⟨⟨h,l⟩,_⟩ := mem_large.mp hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hx' : 1 ≤ x / d := (one_le_div hd₀).mpr
      (((Nat.le_floor_iff (exp_pos L).le).mp l).trans h₀)
    have e : outerTerm muC (fun _ => 1) t x d - waveAverage t x * (muC d / d) =
        (muC d / d * arch t d) * (tmean t (x/d) (fun _ => 1) - waveAverage t (x/d)) := by
      rw [outerTerm,mul_sub,mul_assoc _ (arch t d) (waveAverage _ _),wave_scale _ h hx]
      ring
    rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d h,mul_one]
    calc
      _ ≤ 1/(d:ℝ) * ((3 + |t| * log x)/(x/d)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right (mu_norm _) hd₀.le)
          ((tmean_one t hx').trans ?_) (norm_nonneg _) (by positivity)
        gcongr
        exact div_le_self hx.le (by exact_mod_cast h)
      _ = _ := by field_simp
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (Nat.floor_le (exp_pos L).le)
    exact_mod_cast (card_le_card (show largeParts y ⌊exp L⌋₊ ⊆ Ioc 0 ⌊exp L⌋₊ from
      filter_subset _ _)).trans (by simp)

theorem smooth_approx (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hl : 0 ≤ L) (h₁ : L + K ≤ log x) (h₂ : log x ≤ L+2*K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * smoothDensity y L‖ ≤
      200*K/log y := by
  let S := largeParts y ⌊x⌋₊
  let T := largeParts y ⌊exp L⌋₊
  let a := outerTerm muC (fun _ => 1) t x
  have h₀ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith)
  have hl₁ : L ≤ log x := by linarith
  have h₃ := (le_log_iff_exp_le hx).mp hl₁
  have hsub : T ⊆ S := filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h₃))
  have hb : ∑ d ∈ S \ T, 1/(d:ℝ) ≤ 64*(1+2*K)/log y := by
    refine sum_rough_late hy hly h₀ (by linarith) fun d hd => ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hd
    obtain ⟨⟨g,_⟩,l⟩ := mem_large.mp h
    have hv : exp L < d := lt_of_not_ge fun u => h' (mem_large.mpr ⟨⟨g,Nat.le_floor u⟩,l⟩)
    have hw := log_lt_log (exp_pos _) hv
    rw [log_exp] at hw
    refine ⟨h,?_,by linarith⟩
    rintro rfl
    simp at hw
    linarith
  have hv : ‖tmean t x (smoothTest y) - ∑ d ∈ T, a d‖ ≤ 64*(1+2*K)/log y := by
    rw [smooth_mean _ _ hx]
    refine (sum_restrict (f:=a) hsub).trans (le_trans (sum_le_sum fun d hd => ?_) hb)
    exact (outer_bound t hx (mem_large.mp (mem_sdiff.mp hd).1).1.1
      (h:=fun _ => 1) (fun _ _ => by simp)).trans
        (div_le_div_of_nonneg_right (mu_norm _) (by positivity))
  have hc : exp L * ((3+|t| * log x)/x) ≤ 1/log y := by
    have he := (exp_le_exp.mpr h₁)
    rw [exp_add,exp_log hx] at he
    rw [← mul_div_assoc,div_le_div_iff₀ hx (by linarith : 0 < log y),one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (exp_pos L).le).trans he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ d ∈ T, a d) _).trans
  refine (add_le_add hv ((smooth_inner hl hx hl₁ t y).trans hc)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem smooth_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hx' : 0 < x') (h₁ : 2*K ≤ log x') (h₂ : |log x-log x'| ≤ K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * tmean 0 x' (smoothTest y)‖ ≤
      400*K/log y := by
  let L := min (log x) (log x') - K
  rw [abs_le] at h₂
  have hl : 0 ≤ L := sub_nonneg.mpr (le_min (by linarith) (by linarith))
  have h : L + K ≤ log x ∧ L + K ≤ log x' ∧ log x ≤ L+2*K ∧ log x' ≤ L+2*K := by
    unfold L
    rcases le_total (log x) (log x') with e|e
    · rw [min_eq_left e]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    rw [min_eq_right e]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have a := smooth_approx hy hly hk hx hl h.1 h.2.2.1 ht
  have h₃ : (3+|(0:ℝ)| * log x')*log y ≤ exp K := by
    rw [abs_zero,zero_mul,add_zero]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg t) (show 0 ≤ log x by linarith))) (show 0 ≤ log y by linarith)) ht
  have b := smooth_approx hy hly hk hx' hl h.2.1 h.2.2.2 h₃
  rw [wave_zero hx',one_mul] at b
  exact (compare_three (wave_average_bound t hx) a (show ‖waveAverage t x * smoothDensity y L - waveAverage t x * smoothDensity y L‖ ≤ 0 by simp)
    b).trans_eq (by ring)

end
end ShiftAffine
end

-- AffineElliott.EulerCost
/-! # Factorial majorant for weighted divisor expansions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {f : ℕ → ℂ} {Y : ℝ}

theorem factorial_majorant {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤
      ∏ p ∈ N.factorial.primeFactors,
        ∑ i ∈ range (N.factorial.factorization p + 1), F (p^i) := by
  have hm := hf.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R:=ℝ))
  have h := mult_product hm (Nat.factorial_pos N)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  calc
    _ ≤ ∑ n ∈ N.factorial.divisors, F n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => hpos d
      exact fun n hn => Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
        (Nat.factorial_pos _).ne'⟩
    _ = _ := h.trans (prod_congr rfl (fun p hp => by
      rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.sum_divisors_prime_pow (Nat.mem_primeFactors.mp hp).1]))

theorem prefix_product {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) {G : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ G p)
    (hl : ∀ p : ℕ, p.Prime → ∀ a : ℕ, ∑ i ∈ range (a+1), F (p^i) ≤ exp (G p))
    (hs : ∀ p : ℕ, p.Prime → Y < p → G p = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤ exp (∑ p ∈ primes Y, G p) := by
  apply (factorial_majorant hf hpos N).trans
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors, exp (G p) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hpos _)
        (fun p hp => hl p (Nat.mem_primeFactors.mp hp).1 _)
    _ ≤ _ := by
      rw [← Real.exp_sum,exp_le_exp]
      let S := N.factorial.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ Y)
      have e : ∑ p ∈ S, G p = ∑ p ∈ N.factorial.primeFactors, G p := by
        refine sum_subset (filter_subset _ _) ?_
        exact fun p hp h => hs p (Nat.mem_primeFactors.mp hp).1
          (lt_of_not_ge fun h₁ => h (mem_filter.mpr ⟨hp,h₁⟩))
      rw [← e]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => hg p (mem_filter.mp hp).2
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact (primes_mem ((Nat.cast_nonneg _).trans b)).mpr ⟨(Nat.mem_primeFactors.mp a).1,b⟩

theorem geometric_half {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ 2 := by
  have h : 0 ≤ ∑ i ∈ range n, r^i := by positivity
  linarith [geom_sum_mul r n,pow_nonneg hr n,mul_le_mul_of_nonneg_left hu h]

theorem geom_reciprocal {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range a, 1/((p:ℝ)^(i+1)) ≤ 2/(p:ℝ) := by
  have e : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  have k := geometric_half (show 0 ≤ 1/(p:ℝ) by positivity)
    (one_div_le_one_div_of_le (by norm_num) e) a
  simp only [pow_succ,← div_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.le
  simpa [div_pow] using k

def diffWeight (f : ℕ → ℂ) : ArithmeticFunction ℝ :=
  ⟨fun d => ‖diffCoeff f d‖/(d:ℝ),by simp⟩

theorem diffWeight_mult (hf : MultiplicativeDisk f) : (diffWeight f).IsMultiplicative := by
  refine ⟨show ‖diffCoeff f 1‖/(↑(1:ℕ):ℝ) = 1 by simp [diff_one hf],?_⟩
  intro n m h
  change ‖diffFun f (n*m)‖/(↑(n*m):ℝ) = ‖diffFun f n‖/n * (‖diffFun f m‖/m)
  rw [(diff_mult hf).map_mul_of_coprime h,norm_mul,Nat.cast_mul,div_mul_div_comm]

theorem diff_local (hf : Phase f) (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range (a+1), diffWeight f (p^i) ≤ exp (2 * ‖f p - 1‖ / p) := by
  rw [sum_range_succ',pow_zero,(diffWeight_mult hf.1.disk).map_one]
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  calc
    _ = ‖f p - 1‖ * ∑ i ∈ range a, 1/(p:ℝ)^(i+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change ‖diffCoeff f (p^(i+1))‖/((p^(i+1):ℕ):ℝ) = _
      rw [diff_prime_norm hf hp (by omega),Nat.cast_pow,← mul_div_assoc,mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (geom_reciprocal hp a) (norm_nonneg _)).trans_eq (by ring)

/-- The cutoff N may exceed Y and need not be related to the scale of the fit. -/
theorem diff_mass (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → Y < p → f p = 1) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f d‖/d ≤ exp (∑ p ∈ primes Y, 2*‖f p - 1‖/p) := by
  refine prefix_product (diffWeight_mult hf.1.disk)
    (fun n => show 0 ≤ ‖diffCoeff f n‖/n by positivity)
    (G:=fun p => 2*‖f p - 1‖/p) (fun p _ => by positivity) (diff_local hf) ?_ N
  exact fun p hp h => by simp [hs p hp h]

end
end ShiftAffine
end
