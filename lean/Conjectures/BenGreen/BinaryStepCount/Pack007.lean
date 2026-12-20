import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/HermiteWickProduct.lean
section
open Finset
open scoped BigOperators
namespace Green17
namespace HermiteWick
open Polynomial

noncomputable def raise : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ where
  toFun p := X*p - derivative p
  map_add' p q := by simp only [mul_add,map_add]; ring
  map_smul' c p := by
    simp only [map_smul, smul_sub, mul_smul_comm, RingHom.id_apply]

@[simp] theorem raise_apply (p : Polynomial ℤ) : raise p = X*p - derivative p := rfl

theorem derivative_raise (p : Polynomial ℤ) :
    derivative (raise p) = raise (derivative p) + p := by
  simp only [raise_apply,map_sub,derivative_mul,derivative_X,one_mul]
  ring

theorem raise_hermite (n : ℕ) : raise (hermite n) = hermite (n+1) := by
  rw [raise_apply,hermite_succ]

 
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n+1)) = (n+1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← raise_hermite, derivative_raise, ih, map_nsmul, raise_hermite]
    simp only [add_nsmul,one_nsmul]

theorem derivative_hermite (n : ℕ) :
    derivative (hermite n) = n • hermite (n-1) := by
  cases n with
  | zero => simp
  | succ n => exact derivative_hermite_succ n

theorem raise_iterate_nsmul (d c : ℕ) (p : Polynomial ℤ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (c • p) =
      c • (raise : Polynomial ℤ → Polynomial ℤ)^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]

theorem raise_iterate_hermite (d n : ℕ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (hermite n) = hermite (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih,raise_hermite]; rfl

theorem derivative_iterate_hermite (n k : ℕ) :
    (derivative : Polynomial ℤ → Polynomial ℤ)^[k] (hermite n) =
      n.descFactorial k • hermite (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,derivative_hermite,smul_smul,Nat.descFactorial_succ]
    rw [Nat.mul_comm (n.descFactorial k)]
    congr 2

 
theorem hermite_mul_succ_rule (n : ℕ) (p : Polynomial ℤ) :
    hermite (n+1) * p = raise (hermite n * p) + hermite n * derivative p := by
  rw [hermite_succ,raise_apply,derivative_mul]
  ring

 
theorem hermite_mul_normal_order (m : ℕ) (p : Polynomial ℤ) :
    hermite m * p =
      ∑ k ∈ range (m+1), m.choose k •
        (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
          ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [hermite_mul_succ_rule,ih p,ih (derivative p),map_sum]
    simp_rw [map_nsmul]
    let F (k : ℕ) := (raise : Polynomial ℤ → Polynomial ℤ)^[m+1-k]
      ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p)
    have hr :
        (∑ k ∈ range (m+1), m.choose k •
          raise ((raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p))) =
        ∑ k ∈ range (m+2), m.choose k • F k := by
      rw [sum_range_succ (fun k => m.choose k • F k) (m+1)]
      have hz : m.choose (m+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [hz,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      have hh : m+1-k = m-k+1 := by have := mem_range.mp hk; omega
      simp only [F,hh,Function.iterate_succ_apply']
    have hd :
        (∑ k ∈ range (m+1), m.choose k •
          (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] (derivative p))) =
        ∑ k ∈ range (m+2), (if k = 0 then 0 else m.choose (k-1)) • F k := by
      rw [sum_range_succ' (fun k => (if k = 0 then 0 else m.choose (k-1)) • F k) (m+1)]
      simp only [ite_true,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,F,Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply]
    rw [hr,hd,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change m.choose k • F k + (if k = 0 then 0 else m.choose (k-1)) • F k =
      (m+1).choose k • F k
    rw [←add_nsmul]
    congr 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ]; ac_rfl

 
theorem hermite_mul_linearization (m n : ℕ) :
    hermite m * hermite n =
      ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite (m+n-2*k) := by
  rw [hermite_mul_normal_order]
  calc
    _ = ∑ k ∈ range (m+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      apply sum_congr rfl
      intro k _
      rw [derivative_iterate_hermite,raise_iterate_nsmul,raise_iterate_hermite,
        smul_smul,Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      ac_rfl
    _ = ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      symm
      apply sum_subset (range_mono (by omega : min m n+1 ≤ m+1))
      intro k hk hnot
      have hm : k < m+1 := mem_range.mp hk
      have hn : n < k := by
        have h : ¬ k < min m n+1 := fun h => hnot (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hn,mul_zero,zero_nsmul]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      congr 2
      have hh := mem_range.mp hk
      omega

 
theorem eval₂_hermite_mul_linearization {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    (hermite m).eval₂ (Int.castRingHom R) x * (hermite n).eval₂ (Int.castRingHom R) x =
      ∑ k ∈ range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
        (hermite (m+n-2*k)).eval₂ (Int.castRingHom R) x := by
  let e := eval₂RingHom (Int.castRingHom R) x
  change e (hermite m) * e (hermite n) = _
  rw [← map_mul,hermite_mul_linearization,map_sum]
  simp only [map_nsmul]
  rfl

noncomputable def hermiteAt {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  (hermite n).eval₂ (Int.castRingHom R) x

 
theorem multivariate_hermite_mul_linearization {I R : Type*}
    [Fintype I] [DecidableEq I] [CommRing R] (m n : I → ℕ) (x : I → R) :
    (∏ i, hermiteAt (m i) (x i)) * (∏ i, hermiteAt (n i) (x i)) =
      ∑ k : (i : I) → Fin (min (m i) (n i)+1),
        (∏ i, ((k i).val.factorial * (m i).choose (k i).val * (n i).choose (k i).val : ℕ) •
          hermiteAt (m i+n i-2*(k i).val) (x i)) := by
  rw [← prod_mul_distrib, ← Fintype.prod_sum
    (fun (i : I) (k : Fin (min (m i) (n i)+1)) =>
      (k.val.factorial * (m i).choose k.val * (n i).choose k.val : ℕ) •
        hermiteAt (m i+n i-2*k.val) (x i))]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (k.factorial * (m i).choose k * (n i).choose k) • hermiteAt (m i+n i-2*k) (x i))]
  exact eval₂_hermite_mul_linearization (x i) (m i) (n i)

end HermiteWick
end Green17
end

-- Green17/HermiteGaussian.lean
section
open Polynomial MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators
namespace Green17.HermiteGaussian
noncomputable def w (x : ℝ) := Real.exp (-(1/2:ℝ) * x^2)
noncomputable def H (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n)
theorem integrable_poly_weight (p : ℝ[X]) : Integrable fun x => p.eval x * w x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun x => (p+q).eval x * w x) =
        (fun x => p.eval x * w x) + (fun x => q.eval x * w x) := by
      funext x
      change (p+q).eval x * w x = p.eval x * w x + q.eval x * w x
      rw [eval_add, add_mul]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    have h : Integrable fun x : ℝ => x^n * w x := by
      simpa only [w, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)))
    simpa only [eval_monomial,mul_assoc] using h.const_mul c
theorem tendsto_poly_weight (p : ℝ[X]) :
    Tendsto (fun x => p.eval x * w x) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul, zero_add] using hp.add hq
  | monomial n c =>
    have h : Tendsto (fun x : ℝ => x^n * w x) (cocompact ℝ) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun x : ℝ => |x|^n * w x)
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      · simpa only [w,Real.rpow_natCast] using
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) n)
    simpa only [eval_monomial,mul_assoc,mul_zero] using (tendsto_const_nhds (x := c)).mul h
theorem H_eval_map (n : ℕ) (x : ℝ) :
    H n x = ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  rw [H,aeval_def, eval₂_eq_eval_map]
  rfl
theorem integrable_H_weight (n : ℕ) : Integrable fun x => H n x * w x := by
  simp_rw [H_eval_map]
  exact integrable_poly_weight _
theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => H n y * w y) (-(H (n+1) x * w x)) x := by
  have hw : HasDerivAt w (-x * w x) x := by
    have hi := (hasDerivAt_id x).pow 2 |>.const_mul (-(1/2:ℝ))
    convert hi.exp using 1
    · rfl
    · simp [w]; ring
  have h := ((hermite n).hasDerivAt_aeval x).mul hw
  convert h using 1
  · rfl
  change -(aeval x (hermite (n+1)) * w x) = _
  rw [← HermiteWick.raise_hermite, HermiteWick.raise_apply]
  simp only [map_sub,map_mul,aeval_X]
  change -((x * aeval x (hermite n) - aeval x (derivative (hermite n))) * w x) = _
  change _ = aeval x (derivative (hermite n)) * w x + aeval x (hermite n) * (-x * w x)
  ring
theorem integral_H_succ_weight (n : ℕ) : (∫ x, H (n+1) x * w x) = 0 := by
  have hlim : Tendsto (fun x => H n x * w x) (cocompact ℝ) (𝓝 0) := by
    simp_rw [H_eval_map]
    exact tendsto_poly_weight _
  rw [cocompact_eq_atBot_atTop] at hlim
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_H_weight n)
    (integrable_H_weight (n+1)).neg (hlim.mono_left le_sup_left) (hlim.mono_left le_sup_right)
  rw [integral_neg,sub_self,neg_eq_zero] at h
  exact h
theorem standardPDF (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * w x := by
  unfold gaussianPDFReal w
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  congr 1
  ring
theorem integrable_poly_standard (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [toReal_gaussianPDF, standardPDF, smul_eq_mul, mul_assoc, mul_left_comm (w _) _ _,
    mul_comm (w _) _] using (integrable_poly_weight p).const_mul ((√(2*π))⁻¹)
theorem integrable_H_standard (n : ℕ) :
    Integrable (H n) (gaussianReal 0 1) := by
  change Integrable (fun x => H n x) (gaussianReal 0 1)
  simp_rw [H_eval_map]
  exact integrable_poly_standard _
theorem integrable_H_mul_standard (m n : ℕ) :
    Integrable (fun x => H m x * H n x) (gaussianReal 0 1) := by
  simp_rw [H_eval_map, ← eval_mul]
  exact integrable_poly_standard _
theorem integral_H_standard (n : ℕ) :
    (∫ x, H n x ∂gaussianReal 0 1) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [H]
  | succ n =>
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [standardPDF, smul_eq_mul, mul_assoc, mul_comm (w _) (H _ _)]
    rw [integral_const_mul, integral_H_succ_weight, mul_zero, ite_eq_right (Nat.succ_ne_zero n)]
theorem integral_H_mul_standard (m n : ℕ) :
    (∫ x, H m x * H n x ∂gaussianReal 0 1) = if m = n then (m.factorial : ℝ) else 0 := by
  classical
  change (∫ x, (hermite m).eval₂ (Int.castRingHom ℝ) x *
    (hermite n).eval₂ (Int.castRingHom ℝ) x ∂gaussianReal 0 1) = _
  simp_rw [HermiteWick.eval₂_hermite_mul_linearization]
  change (∫ x, ∑ k ∈ Finset.range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
    H (m+n-2*k) x ∂gaussianReal 0 1) = _
  rw [integral_finsetSum]
  · simp_rw [nsmul_eq_mul, integral_const_mul, integral_H_standard]
    by_cases h : m = n
    · subst n
      rw [ite_eq_left rfl, Finset.sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro k hk hkm
        have hk' := Finset.mem_range.mp hk
        simp [show m + m - 2 * k ≠ 0 by omega]
      · simp
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp [show m+n-2*k ≠ 0 by omega]
  · intro k hk
    simp only [nsmul_eq_mul]
    exact (integrable_H_standard _).const_mul _

end Green17.HermiteGaussian
end

-- Green17/HermiteProduct.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Green17.HermiteProduct
open HermiteGaussian
variable {ι : Type*} [Fintype ι]

noncomputable def std (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

noncomputable def raw (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, H (a i) (x i)

noncomputable def factorialWeight (a : ι → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)

theorem factorialWeight_pos (a : ι → ℕ) : 0 < factorialWeight a :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)

theorem integrable_raw_mul (a b : ι → ℕ) :
    Integrable (fun x => raw a x * raw b x) (std ι) := by
  simpa only [raw, std, Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i : ι => integrable_H_mul_standard (a i) (b i)))

theorem integral_raw_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, raw a x * raw b x ∂std ι) = if a = b then factorialWeight a else 0 := by
  unfold raw std
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => H (a i) x * H (b i) x)]
  simp_rw [integral_H_mul_standard]
  by_cases h : a = b
  · subst b
    simp [factorialWeight]
  · have he : ∃ i : ι, a i ≠ b i := by
      by_contra! nh
      exact h (funext nh)
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def ψ (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt (factorialWeight a))⁻¹ * raw a x

theorem continuous_raw (a : ι → ℕ) : Continuous (raw a) := by
  unfold raw
  apply continuous_finsetProd
  intro i _
  simp only [H_eval_map]
  exact (Polynomial.continuous _).comp (continuous_apply i)

theorem continuous_ψ (a : ι → ℕ) : Continuous (ψ a) :=
  continuous_const.mul (continuous_raw a)

theorem integrable_ψ_mul (a b : ι → ℕ) :
    Integrable (fun x => ψ a x * ψ b x) (std ι) := by
  convert (integrable_raw_mul a b).const_mul
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) using 1
  funext x
  simp only [ψ]
  ring

theorem integral_ψ_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, ψ a x * ψ b x ∂std ι) = if a = b then 1 else 0 := by
  have he : ∀ x, ψ a x * ψ b x =
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
        (raw a x * raw b x) := by intro x; simp only [ψ]; ring
  simp_rw [he, integral_const_mul, integral_raw_mul]
  split_ifs with h
  · subst b
    have hp := factorialWeight_pos a
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp

theorem memLp_ψ (a : ι → ℕ) : MemLp (ψ a) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_ψ a).aestronglyMeasurable]
  simpa only [pow_two] using integrable_ψ_mul a a

noncomputable def ψL2 (a : ι → ℕ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_ψ a).toLp (ψ a)

theorem orthonormal_ψL2 : Orthonormal ℝ (ψL2 (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (integral_ψ_mul a b)
  filter_upwards [(memLp_ψ a).coeFn_toLp, (memLp_ψ b).coeFn_toLp] with x hax hbx
  rw [ψL2,ψL2,hax,hbx]
  exact mul_comm _ _

noncomputable def synthesis :
    lp (fun _ : ι → ℕ => ℝ) 2 →ₗᵢ[ℝ] ((ι → ℝ) →₂[std ι] ℝ) :=
  (orthonormal_ψL2 (ι := ι)).orthogonalFamily.linearIsometry

theorem synthesis_apply (c : lp (fun _ : ι → ℕ => ℝ) 2) :
    synthesis c = ∑' a, c a • ψL2 a := rfl

theorem inner_synthesis (c d : lp (fun _ : ι → ℕ => ℝ) 2) :
    inner ℝ (synthesis c) (synthesis d) = ∑' a, c a * d a := by
  rw [LinearIsometry.inner_map_map, lp.inner_eq_tsum]
  congr 1
  funext a
  exact mul_comm _ _

section Independent
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}

theorem joint_standard (hind : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    μ.map (fun ω i => X i ω) = std ι := by
  rw [hind.map_fun_eq_pi_map hmeas]
  simp_rw [hlaw]
  rfl

theorem integrable_ψ_mul_independent (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (a b : ι → ℕ) : Integrable (fun ω => ψ a (fun i => X i ω) * ψ b (fun i => X i ω)) μ := by
  have h := integrable_ψ_mul a b
  rw [← joint_standard hind hmeas hlaw] at h
  exact h.comp_aemeasurable (AEMeasurable.of_eval hmeas)

theorem integral_ψ_mul_independent [DecidableEq (ι → ℕ)] (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (a b : ι → ℕ) :
    (∫ ω, ψ a (fun i => X i ω) * ψ b (fun i => X i ω) ∂μ) = if a = b then 1 else 0 := by
  have hc : Continuous (fun x => ψ a x * ψ b x) := (continuous_ψ a).mul (continuous_ψ b)
  rw [← integral_map (AEMeasurable.of_eval hmeas) hc.aestronglyMeasurable,
    joint_standard hind hmeas hlaw]
  exact integral_ψ_mul a b
end Independent

end Green17.HermiteProduct
end

-- Green17/SymmetricChaos.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

def multiplicity (u : Fin d → ι) (i : ι) : ℕ := Fintype.card {s // u s = i}

abbrev Multi (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  ↥(Finset.univ.image (multiplicity (ι := ι) (d := d)))

def profile (u : Fin d → ι) : Multi ι d :=
  ⟨multiplicity u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def copies (α : Multi ι d) : ℕ := Fintype.card {u // profile u = α}

theorem copies_pos (α : Multi ι d) : 0 < copies α := by
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp α.property
  exact Fintype.card_pos_iff.mpr ⟨⟨u, Subtype.ext hu⟩⟩

noncomputable def representative (α : Multi ι d) : {u // profile u = α} :=
  Classical.choice (Fintype.card_pos_iff.mp (copies_pos α))

def Symmetric (A : (Fin d → ι) → ℝ) : Prop :=
  ∀ (u : Fin d → ι) (σ : Equiv.Perm (Fin d)), A (u ∘ σ) = A u

omit [Fintype ι] in
theorem multiplicity_comp (u : Fin d → ι) (σ : Equiv.Perm (Fin d)) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))

omit [Fintype ι] in
theorem exists_perm_of_multiplicity {u v : Fin d → ι} (h : multiplicity u = multiplicity v) :
    ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v := by
  classical
  let e (i : ι) : {s // v s = i} ≃ {s // u s = i} :=
    Fintype.equivOfCardEq (congrFun h.symm i)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, ?_⟩
  funext s
  exact (e (v s) ⟨s, rfl⟩).property

theorem symmetric_eq_of_profile_eq {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    {u v : Fin d → ι} (h : profile u = profile v) : A u = A v := by
  have he : multiplicity u = multiplicity v := congrArg Subtype.val h
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiplicity he
  rw [← hσ]
  exact (hA u σ).symm

noncomputable def chaos (A : (Fin d → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ u, A u * raw (multiplicity u) x

noncomputable def amplitude (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  ∑ u : {u // profile u = α}, A u.val

theorem sum_profile {M : Type*} [AddCommMonoid M] (f : (Fin d → ι) → M) :
    (∑ u, f u) = ∑ α : Multi ι d, ∑ u : {u // profile u = α}, f u.val := by
  let e := Equiv.sigmaFiberEquiv (profile (ι := ι) (d := d))
  trans ∑ z : Σ α : Multi ι d, {u // profile u = α}, f z.2.val
  · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact Fintype.sum_sigma _

theorem chaos_grouped (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, amplitude A α * raw α.val x := by
  unfold chaos amplitude
  rw [sum_profile]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu : multiplicity u.val = α.val := congrArg Subtype.val u.property
  rw [hu]

theorem amplitude_eq_copies_mul {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (α : Multi ι d) : amplitude A α = (copies α : ℝ) * A (representative α).val := by
  unfold amplitude
  calc
    _ = ∑ _ : {u // profile u = α}, A (representative α).val := by
      apply Finset.sum_congr rfl
      intro u _
      exact symmetric_eq_of_profile_eq hA (u.property.trans (representative α).property.symm)
    _ = _ := by simp [copies,nsmul_eq_mul]

theorem orbit_iff_profile (u v : Fin d → ι) :
    v ∈ MulAction.orbit (Equiv.Perm (Fin d))ᵈᵐᵃ u ↔ profile v = profile u := by
  change (∃ g : (Equiv.Perm (Fin d))ᵈᵐᵃ, g • u = v) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    exact multiplicity_comp u (DomMulAct.mk.symm g)
  · intro h
    have he : multiplicity u = multiplicity v := congrArg Subtype.val h.symm
    obtain ⟨g, hg⟩ := exists_perm_of_multiplicity he
    exact ⟨DomMulAct.mk g, hg⟩

theorem copies_factorial_nat (α : Multi ι d) :
    copies α * (∏ i, (α.val i).factorial) = d.factorial := by
  classical
  let u := (representative α).val
  have hu : profile u = α := (representative α).property
  have hm : multiplicity u = α.val := congrArg Subtype.val hu
  let G := (Equiv.Perm (Fin d))ᵈᵐᵃ
  let eG : G ≃ Equiv.Perm (Fin d) := DomMulAct.mk.symm
  let : Fintype G := Fintype.ofEquiv _ eG.symm
  let eO : MulAction.orbit G u ≃ {v // profile v = α} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun v => by simpa only [Equiv.refl_apply, hu] using orbit_iff_profile u v)
  let eS : MulAction.stabilizer G u ≃ {g : Equiv.Perm (Fin d) // u ∘ g = u} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  let : Fintype (MulAction.stabilizer G u) := Fintype.ofEquiv _ eS.symm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) u
  rw [Fintype.card_congr eO, Fintype.card_congr eS, DomMulAct.stabilizer_card,
    Fintype.card_congr eG, Fintype.card_perm,
    Fintype.card_fin] at h
  change copies α * (∏ i, (multiplicity u i).factorial) = d.factorial at h
  rwa [hm] at h
theorem copies_factorial (α : Multi ι d) :
    (copies α : ℝ) * factorialWeight α.val = (d.factorial : ℝ) := by
  unfold factorialWeight
  rw [← Nat.cast_prod, ← Nat.cast_mul, copies_factorial_nat]

noncomputable def coefficient (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  amplitude A α * Real.sqrt (factorialWeight α.val)

theorem chaos_normalized (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, coefficient A α * ψ α.val x := by
  rw [chaos_grouped]
  apply Finset.sum_congr rfl
  intro α _
  have h := Real.sqrt_ne_zero'.mpr (factorialWeight_pos α.val)
  simp only [coefficient, ψ, mul_assoc]
  rw [mul_inv_cancel_left₀ h]

theorem coefficient_div_sqrt_factorial {A : (Fin d → ι) → ℝ} (hA : Symmetric A) (α : Multi ι d) :
    coefficient A α / Real.sqrt (d.factorial : ℝ) =
      Real.sqrt (copies α : ℝ) * A (representative α).val := by
  have hc : 0 < (copies α : ℝ) := by exact_mod_cast copies_pos α
  have hw := factorialWeight_pos α.val
  rw [← copies_factorial α, Real.sqrt_mul hc.le, coefficient, amplitude_eq_copies_mul hA]
  have hcs := Real.sqrt_ne_zero'.mpr hc
  have hws := Real.sqrt_ne_zero'.mpr hw
  field_simp
  rw [Real.sq_sqrt hc.le, mul_comm]

theorem integrable_chaos_mul (A B : (Fin d → ι) → ℝ) :
    Integrable (fun x => chaos A x * chaos B x) (std ι) := by
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
  convert h using 1
  funext x
  ring

theorem integral_chaos_mul_coefficients (A B : (Fin d → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      ∑ α : Multi ι d, coefficient A α * coefficient B α := by
  classical
  have hp (α β : Multi ι d) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β), Finset.sum_eq_single α]
  · have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B α * ψ α.val x) =
        (coefficient A α * coefficient B α) * (ψ α.val x * ψ α.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp
  · intro β _ hne
    have hne' : α.val ≠ β.val := fun h => hne (Subtype.ext h.symm)
    have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
        (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp [hne']
  · simp

theorem integral_chaos_mul_symmetric {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) = (d.factorial : ℝ) * ∑ u, A u * B u := by
  rw [integral_chaos_mul_coefficients, sum_profile (fun u => A u * B u), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [coefficient, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hw := factorialWeight_pos α.val
  have he : (∑ u : {u // profile u = α}, A u.val * B u.val) =
      (copies α : ℝ) * (A (representative α).val * B (representative α).val) := by
    calc
      _ = ∑ _ : {u // profile u = α}, A (representative α).val * B (representative α).val := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h := u.property.trans (representative α).property.symm
        rw [symmetric_eq_of_profile_eq hA h, symmetric_eq_of_profile_eq hB h]
      _ = _ := by simp [copies,nsmul_eq_mul]
  rw [he, ← copies_factorial α]
  calc
    _ = (copies α : ℝ)^2 * (Real.sqrt (factorialWeight α.val))^2 *
        (A (representative α).val * B (representative α).val) := by ring
    _ = _ := by rw [Real.sq_sqrt hw.le]; ring

theorem multiplicity_total (u : Fin d → ι) : ∑ i, multiplicity u i = d := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  simpa only [Fintype.card_sigma, Fintype.card_fin, multiplicity] using h

theorem profile_total (α : Multi ι d) : ∑ i, α.val i = d := by
  have h : multiplicity (representative α).val = α.val :=
    congrArg Subtype.val (representative α).property
  rw [← h, multiplicity_total]

theorem integral_chaos_mul_different_degrees {e : ℕ} (hne : d ≠ e)
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) = 0 := by
  classical
  have hp (α : Multi ι d) (β : Multi ι e) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  have hne' : α.val ≠ β.val := by
    intro h
    apply hne
    rw [← profile_total α, ← profile_total β, h]
  have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
      (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
  simp_rw [he, integral_const_mul, integral_ψ_mul]
  simp [hne']

end Green17.SymmetricChaos
end

-- Green17/WickContraction.lean
section
open scoped BigOperators
namespace Green17.WickContraction
open HermiteProduct HermiteGaussian
variable {ι : Type*} [Fintype ι]

abbrev Pattern (a b : ι → ℕ) := (i : ι) → Fin (min (a i) (b i)+1)

def order {a b : ι → ℕ} (k : Pattern a b) : ℕ := ∑ i, (k i).val

def degree (a : ι → ℕ) : ℕ := ∑ i, a i

def residual {a b : ι → ℕ} (k : Pattern a b) (i : ι) : ℕ :=
  a i + b i - 2 * (k i).val

def ways {a b : ι → ℕ} (k : Pattern a b) : ℕ :=
  ∏ i, (k i).val.factorial * (a i).choose (k i).val * (b i).choose (k i).val

omit [Fintype ι] in
theorem pointwise_bound {a b : ι → ℕ} (k : Pattern a b) (i : ι) :
    (k i).val ≤ a i ∧ (k i).val ≤ b i := by
  have h : (k i).val ≤ min (a i) (b i) := Nat.lt_succ_iff.mp (k i).isLt
  exact ⟨h.trans (min_le_left ..), h.trans (min_le_right ..)⟩

theorem order_bounds {a b : ι → ℕ} (k : Pattern a b) : order k ≤ min (degree a) (degree b) := by
  exact le_min (Finset.sum_le_sum fun i _ => (pointwise_bound k i).1)
    (Finset.sum_le_sum fun i _ => (pointwise_bound k i).2)

theorem degree_residual_add {a b : ι → ℕ} (k : Pattern a b) :
    degree (residual k) + 2 * order k = degree a + degree b := by
  unfold degree order
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := pointwise_bound k i
  unfold residual
  omega

theorem degree_residual {a b : ι → ℕ} (k : Pattern a b) :
    degree (residual k) = degree a + degree b - 2 * order k := by
  have h := degree_residual_add k
  omega

theorem raw_mul [DecidableEq ι] (a b : ι → ℕ) (x : ι → ℝ) :
    raw a x * raw b x =
      ∑ k : Pattern a b, (ways k : ℝ) * raw (residual k) x := by
  have h := HermiteWick.multivariate_hermite_mul_linearization a b x
  have hH (n : ℕ) (x : ℝ) : HermiteWick.hermiteAt n x = H n x := rfl
  simp only [hH, nsmul_eq_mul, Finset.prod_mul_distrib, ← Nat.cast_prod] at h
  simpa only [raw, ways, residual, Finset.prod_mul_distrib] using h

noncomputable def normalizedWeight {a b : ι → ℕ} (k : Pattern a b) : ℝ :=
  (ways k : ℝ) * Real.sqrt (factorialWeight (residual k)) /
    (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))

theorem ψ_mul [DecidableEq ι] (a b : ι → ℕ) (x : ι → ℝ) :
    ψ a x * ψ b x = ∑ k : Pattern a b, normalizedWeight k * ψ (residual k) x := by
  have h : ψ a x * ψ b x =
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
      (raw a x * raw b x) := by simp only [ψ]; ring
  rw [h, raw_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hR := Real.sqrt_ne_zero'.mpr (factorialWeight_pos (residual k))
  simp only [normalizedWeight, ψ, div_eq_mul_inv, mul_inv]
  calc
    _ = (ways k : ℝ) *
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
      (Real.sqrt (factorialWeight (residual k)) *
       (Real.sqrt (factorialWeight (residual k)))⁻¹) * raw (residual k) x := by
         rw [mul_inv_cancel₀ hR]; ring
    _ = _ := by ring

def noPair (a b : ι → ℕ) : Pattern a b := fun _ => ⟨0, Nat.zero_lt_succ _⟩

theorem order_eq_zero_iff {a b : ι → ℕ} (k : Pattern a b) : order k = 0 ↔ k = noPair a b := by
  constructor
  · intro h
    funext i
    exact Fin.ext ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i))
  · rintro rfl
    simp [order, noPair]

omit [Fintype ι] in
theorem noPair_residual (a b : ι → ℕ) : residual (noPair a b) = a + b := by
  funext i
  simp [residual, noPair]

theorem noPair_ways (a b : ι → ℕ) : ways (noPair a b) = 1 := by
  simp [ways, noPair]

def allPair (a : ι → ℕ) : Pattern a a :=
  fun i => ⟨a i, by simp⟩

omit [Fintype ι] in
theorem allPair_residual (a : ι → ℕ) : residual (allPair a) = 0 := by
  funext i
  change a i + a i - 2 * a i = 0
  omega

theorem allPair_ways (a : ι → ℕ) : (ways (allPair a) : ℝ) = factorialWeight a := by
  simp [ways,allPair,factorialWeight]

theorem raw_zero (x : ι → ℝ) : raw (0 : ι → ℕ) x = 1 := by
  simp [raw,H]

theorem ψ_zero (x : ι → ℝ) : ψ (0 : ι → ℕ) x = 1 := by
  simp [ψ,raw_zero,factorialWeight]

theorem full_pair_term (a : ι → ℕ) (x : ι → ℝ) :
    normalizedWeight (allPair a) * ψ (residual (allPair a)) x = 1 := by
  rw [allPair_residual, ψ_zero, mul_one]
  unfold normalizedWeight
  have h := factorialWeight_pos a
  rw [allPair_ways, allPair_residual, ← pow_two, Real.sq_sqrt h.le]
  have hz : factorialWeight (0 : ι → ℕ) = 1 := by simp [factorialWeight]
  rw [hz, Real.sqrt_one, mul_one, div_self h.ne']

omit [Fintype ι] in
theorem residual_eq_zero {a b : ι → ℕ} (k : Pattern a b) (h : residual k = 0) :
    a = b ∧ ∀ i, (k i).val = a i := by
  have h' (i) : a i + b i - 2 * (k i).val = 0 := congrFun h i
  constructor
  · funext i
    have := pointwise_bound k i
    have := h' i
    omega
  · intro i
    have := pointwise_bound k i
    have := h' i
    omega

theorem zero_pair_term (a b : ι → ℕ) (x : ι → ℝ) :
    normalizedWeight (noPair a b) * ψ (residual (noPair a b)) x =
      (Real.sqrt (factorialWeight (a+b)) /
        (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))) * ψ (a+b) x := by
  simp [normalizedWeight, noPair_residual, noPair_ways]

theorem all_of_both_orders {a b : ι → ℕ} (k : Pattern a b)
    (ha : order k = degree a) (hb : order k = degree b) :
    ∃ h : a = b, h ▸ k = allPair b := by
  have hR : degree (residual k) = 0 := by
    rw [degree_residual, ← ha, ← hb]
    omega
  have hz : residual k = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff.mp hR) i (Finset.mem_univ i)
  obtain ⟨h, hk⟩ := residual_eq_zero k hz
  subst b
  refine ⟨rfl, ?_⟩
  funext i
  exact Fin.ext (hk i)

theorem ψ_mul_disjoint [DecidableEq ι] (a b : ι → ℕ)
    (hab : ∀ i, min (a i) (b i) = 0) (x : ι → ℝ) :
    ψ a x * ψ b x =
      (Real.sqrt (factorialWeight (a+b)) /
        (Real.sqrt (factorialWeight a) * Real.sqrt (factorialWeight b))) * ψ (a+b) x := by
  rw [ψ_mul]
  rw [Finset.sum_eq_single (noPair a b)]
  · exact zero_pair_term a b x
  · intro k _ hne
    exfalso
    apply hne
    funext i
    apply Fin.ext
    have h := (k i).isLt
    change (k i).val = 0
    have he := hab i
    omega
  · simp

theorem finite_expansion_mul [DecidableEq ι] {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ι → ℕ) (b : B → ι → ℕ) (c : A → ℝ) (d : B → ℝ) (x : ι → ℝ) :
    (∑ i, c i * ψ (a i) x) * (∑ j, d j * ψ (b j) x) =
      ∑ i, ∑ j, ∑ k : Pattern (a i) (b j),
        (c i * d j * normalizedWeight k) * ψ (residual k) x := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = (c i * d j) * (ψ (a i) x * ψ (b j) x) := by ring
    _ = _ := by rw [ψ_mul, Finset.mul_sum]; simp_rw [mul_assoc]

end Green17.WickContraction
end

-- Green17/ContractionProfile.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}

omit [Fintype ι] in
theorem multiplicity_reindex {p q : ℕ} (σ : Fin p ≃ Fin q) (u : Fin q → ι) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  let e : {s : Fin p // (u ∘ σ) s = i} ≃ {s : Fin q // u s = i} :=
    σ.subtypeEquiv (fun _ => Iff.rfl)
  simpa only [multiplicity] using Fintype.card_congr e

def appendWord (u : Fin d → ι) (v : Fin e → ι) : Fin (d+e) → ι :=
  Sum.elim u v ∘ finSumFinEquiv.symm

def appendWordEquiv :
    (Fin d → ι) × (Fin e → ι) ≃ (Fin (d+e) → ι) where
  toFun uv := appendWord uv.1 uv.2
  invFun w :=
    (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by ext i <;> simp [appendWord]
  right_inv w := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [appendWord]

omit [Fintype ι] in
theorem multiplicity_appendWord (u : Fin d → ι) (v : Fin e → ι) :
    multiplicity (appendWord u v) = multiplicity u + multiplicity v := by
  funext i
  let p : Fin d ⊕ Fin e → Prop := fun s => Sum.elim u v s = i
  let es : {s : Fin (d+e) // appendWord u v s = i} ≃ {s // p s} :=
    finSumFinEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)
  let ep : {s // p s} ≃ ({s // u s = i} ⊕ {t // v t = i}) := {
    toFun s := match s with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
      | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
    invFun s := match s with
      | Sum.inl x => ⟨Sum.inl x.val, x.property⟩
      | Sum.inr y => ⟨Sum.inr y.val, y.property⟩
    left_inv s := by rcases s with ⟨x,hx⟩; cases x <;> rfl
    right_inv s := by cases s <;> rfl }
  simpa only [multiplicity, Pi.add_apply] using
    (Fintype.card_congr (es.trans ep)).trans Fintype.card_sum

theorem realize_multiplicity (a : ι → ℕ) (ha : ∑ i, a i = d) :
    ∃ u : Fin d → ι, multiplicity u = a := by
  classical
  have hx : Fintype.card (Fin d) = Fintype.card (Σ i, Fin (a i)) := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using ha.symm
  let e : Fin d ≃ (Σ i, Fin (a i)) := Fintype.equivOfCardEq hx
  refine ⟨fun s => (e s).1, ?_⟩
  funext i
  let e₁ : {s : Fin d // (e s).1 = i} ≃ {p : (Σ i, Fin (a i)) // p.1 = i} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  let e₂ : {p : (Σ i, Fin (a i)) // p.1 = i} ≃ Fin (a i) := {
    toFun p := p.property ▸ p.val.2
    invFun j := ⟨⟨i, j⟩, rfl⟩
    left_inv p := by rcases p with ⟨⟨j,k⟩,h⟩; cases h; rfl
    right_inv j := rfl }
  simpa only [multiplicity] using
    (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_fin _)

theorem mem_image_multiplicity_iff (a : ι → ℕ) :
    a ∈ Finset.univ.image (multiplicity (d := d)) ↔ (∑ i, a i) = d := by
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact multiplicity_total u
  · intro h
    obtain ⟨u, hu⟩ := realize_multiplicity a h
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩

noncomputable def pairWays (a b c : ι → ℕ) : ℝ :=
  ∏ i, ((c i).factorial * (a i).choose (c i) * (b i).choose (c i) : ℝ)

omit [DecidableEq ι] in
theorem pairWays_factorial (a b c u v : ι → ℕ) (ha : a = u+c)
    (hb : b = v+c) :
    pairWays a b c * HermiteProduct.factorialWeight u * HermiteProduct.factorialWeight v *
      HermiteProduct.factorialWeight c =
      HermiteProduct.factorialWeight a * HermiteProduct.factorialWeight b := by
  unfold pairWays HermiteProduct.factorialWeight
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hai : c i ≤ a i := by rw [ha]; exact Nat.le_add_left _ _
  have hbi : c i ≤ b i := by rw [hb]; exact Nat.le_add_left _ _
  have ha' : a i - c i = u i := by rw [ha]; exact Nat.add_sub_cancel _ _
  have hb' : b i - c i = v i := by rw [hb]; exact Nat.add_sub_cancel _ _
  have ha'' := Nat.choose_mul_factorial_mul_factorial hai
  have hb'' := Nat.choose_mul_factorial_mul_factorial hbi
  rw [ha'] at ha''
  rw [hb'] at hb''
  have haR : ((a i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((u i).factorial : ℝ) =
      ((a i).factorial : ℝ) := by exact_mod_cast ha''
  have hbR : ((b i).choose (c i) : ℝ) * ((c i).factorial : ℝ) * ((v i).factorial : ℝ) =
      ((b i).factorial : ℝ) := by exact_mod_cast hb''
  rw [← haR, ← hbR]
  ring

theorem contraction_block_count {d e r : ℕ} (hd : r ≤ d) (he : r ≤ e)
    (a : Multi ι d) (b : Multi ι e) (c : Multi ι r)
    (u : Multi ι (d-r)) (v : Multi ι (e-r)) (ha : a.val = u.val+c.val) (hb : b.val = v.val+c.val) :
    (d.choose r : ℝ) * (e.choose r : ℝ) * (r.factorial : ℝ) * (copies u : ℝ) *
      (copies v : ℝ) * (copies c : ℝ) =
      (copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val := by
  let w : (ι → ℕ) → ℝ := HermiteProduct.factorialWeight
  have hw := mul_pos (mul_pos (HermiteProduct.factorialWeight_pos u.val)
    (HermiteProduct.factorialWeight_pos v.val)) (HermiteProduct.factorialWeight_pos c.val)
  apply mul_right_cancel₀ hw.ne'
  have hpair := pairWays_factorial a.val b.val c.val u.val v.val ha hb
  have hd' : (d.choose r : ℝ) * (r.factorial : ℝ) * ((d-r).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd
  have he' : (e.choose r : ℝ) * (r.factorial : ℝ) * ((e-r).factorial : ℝ) = (e.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial he
  change _ * (w u.val * w v.val * w c.val) = _
  calc
    _ = ((d.choose r : ℝ) * (e.choose r : ℝ)) *
        ((copies u : ℝ) * w u.val) * ((copies v : ℝ) * w v.val) *
        ((copies c : ℝ) * w c.val) * (r.factorial : ℝ) := by ring
    _ = (d.factorial : ℝ) * (e.factorial : ℝ) := by
      dsimp only [w]
      rw [copies_factorial u, copies_factorial v, copies_factorial c, ← hd', ← he']
      ring
    _ = _ := by
      rw [← copies_factorial a, ← copies_factorial b]
      calc
        _ = ((copies a : ℝ) * (copies b : ℝ)) *
            (HermiteProduct.factorialWeight a.val * HermiteProduct.factorialWeight b.val) := by ring
        _ = _ := by rw [← hpair]; ring

end Green17.SymmetricChaos
end
