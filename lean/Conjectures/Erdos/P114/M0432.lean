import Conjectures.Erdos.P114.M0148
import Conjectures.Erdos.P114.M0406
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0030
section
noncomputable section
open Complex Metric Set
open scoped BigOperators ComplexConjugate
namespace EHP
set_option maxHeartbeats 600000 in
theorem analytic_root_pair_hasSum (n : ℕ) [NeZero n] (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (q : ℂ) (hq : ‖q‖ < 1) :
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0)
      (((∑ ν : ZMod n, ‖H (q*ZMod.stdAddChar ν)‖^2 : ℝ) : ℂ)/(n : ℂ)) := by
  classical
  dsimp only
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  let f : ZMod n → ℕ → ℂ := fun ν j => (q*ZMod.stdAddChar ν)^j*a j
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hs (ν : ZMod n) : HasSum (f ν) (H (q*ZMod.stdAddChar ν)) := by
    apply analytic_taylor_hasSum_on_disk H r hr (hH.mono (closedBall_subset_ball hr1))
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hqr
  have hsc (ν : ZMod n) : HasSum (fun j => conj (f ν j)) (conj (H (q*ZMod.stdAddChar ν))) :=
    (hs ν).map (starRingEnd ℂ) continuous_star
  have pairSum {u v : ℕ → ℂ} {x y : ℂ} (hu : HasSum u x) (hv : HasSum v y) :
      HasSum (fun jk : ℕ × ℕ => u jk.1 * v jk.2) (x * y) :=
    hu.mul hv (summable_mul_of_summable_norm hu.summable.norm hv.summable.norm)
  have hprod (ν : ZMod n) : HasSum (fun jk : ℕ × ℕ => f ν jk.1*conj (f ν jk.2))
      (H (q*ZMod.stdAddChar ν)*conj (H (q*ZMod.stdAddChar ν))) :=
    pairSum (u := f ν) (v := fun j => conj (f ν j)) (hs ν) (hsc ν)
  have havg := (hasSum_sum (s := Finset.univ) (fun ν _ => hprod ν)).div_const (n : ℂ)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hc (j : ℕ) (ν : ZMod n) : (ZMod.stdAddChar ν : ℂ)^j =
      ZMod.stdAddChar ((j : ZMod n)*ν) := by
    simpa only [nsmul_eq_mul] using (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j ν).symm
  have hterm (jk : ℕ × ℕ) : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2))/(n : ℂ) =
      if (jk.1 : ZMod n) = (jk.2 : ZMod n)
        then (q^jk.1*a jk.1)*conj (q^jk.2*a jk.2) else 0 := by
    have he : (∑ ν : ZMod n, f ν jk.1*conj (f ν jk.2)) =
        ((q^jk.1*a jk.1)*conj (q^jk.2*a jk.2)) *
          ∑ ν : ZMod n, ZMod.stdAddChar ((jk.1 : ZMod n)*ν)*
            conj (ZMod.stdAddChar ((jk.2 : ZMod n)*ν)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      simp only [f, mul_pow, hc, map_mul]
      ring
    rw [he, sum_stdAddChar_mul_conj]
    split_ifs <;> simp [hn]
  simp only [hterm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at havg
  exact havg
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology BigOperators ENNReal NNReal ComplexConjugate
namespace EHP
def polarInverseRoot (n : ℕ) (ρ θ : ℝ) : ℂ :=
  ((ρ^((n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I)
theorem polarInverseRoot_norm (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    ‖polarInverseRoot n ρ θ‖ = ρ^((n : ℝ)⁻¹) := by
  simp only [polarInverseRoot, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ _)]
theorem polarInverseRoot_pow (n : ℕ) (hn : 0 < n) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)^n = (ρ : ℂ)*Complex.exp ((θ : ℂ)*I) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : (ρ^((n : ℝ)⁻¹))^n = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, inv_mul_cancel₀ hnR, Real.rpow_one]
  rw [polarInverseRoot, mul_pow, ← Complex.ofReal_pow, hp, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp [hnC]
theorem polarInverseRoot_inv (n : ℕ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    (polarInverseRoot n ρ θ)⁻¹ =
      ((ρ^(-(n : ℝ)⁻¹) : ℝ) : ℂ)*Complex.exp (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
  rw [polarInverseRoot, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv,
    ← Real.rpow_neg hρ.le]
  have he : -(((θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) = (((-θ*(n : ℝ)⁻¹ : ℝ) : ℂ)*I) := by
    push_cast
    ring
  rw [he, mul_comm]
theorem exterior_inverse_speed_polar (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let q : ℂ := ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)
    inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I)) =
      ENNReal.ofReal (ρ^(x-1)*((∑ ν : ZMod p.natDegree, ‖H (q*ZMod.stdAddChar ν)‖^2)/p.natDegree)) := by
  dsimp only
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw : 1 < ‖polarInverseRoot p.natDegree ρ θ‖ := by
    rw [polarInverseRoot_norm _ _ _ hρ0]
    exact Real.one_lt_rpow hρ (inv_pos.mpr hnR)
  have hh := exterior_inverse_speed_root_sum p hn hcv g H hg0 hga hg hH hp
    (polarInverseRoot p.natDegree ρ θ) hw
  rw [polarInverseRoot_pow _ hn _ _ hρ0, inverse_root_direction_sum,
    polarInverseRoot_inv _ _ _ hρ0, polarInverseRoot_norm _ _ _ hρ0] at hh
  have he : (ρ^((p.natDegree : ℝ)⁻¹))^(p.natDegree-1) =
      ρ^(1-(p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le,
      Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
    congr 1
    field_simp
  rw [he] at hh
  rw [hh]
  congr 1
  rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hρ0.le, neg_sub]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def polarTaylorPoint (x ρ θ : ℝ) : ℂ :=
  ((ρ^(-x) : ℝ) : ℂ)*Complex.exp (((-θ*x : ℝ) : ℂ)*I)
theorem polarTaylorPoint_pow (x ρ θ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
    (polarTaylorPoint x ρ θ)^j =
      ((ρ^(-(j : ℝ)*x) : ℝ) : ℂ)*Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I) := by
  have hr : (ρ^(-x))^j = ρ^(-(j : ℝ)*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [polarTaylorPoint, mul_pow, ← Complex.ofReal_pow, hr, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring
theorem polarTaylorPoint_conj (x ρ θ : ℝ) :
    conj (polarTaylorPoint x ρ θ) = polarTaylorPoint x ρ (-θ) := by
  simp only [polarTaylorPoint, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  congr 1
  congr 1
  push_cast
  ring
theorem polar_pair_term (x ρ θ : ℝ) (hρ : 0 < ρ) (a b : ℂ) (j k : ℕ) :
    ((ρ^(x-1) : ℝ) : ℂ)*
      ((polarTaylorPoint x ρ θ)^j*a)*conj ((polarTaylorPoint x ρ θ)^k*b) =
      a*conj b*((ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) : ℝ) : ℂ)*
        Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
  rw [map_mul, map_pow, polarTaylorPoint_conj,
    polarTaylorPoint_pow x ρ θ hρ j, polarTaylorPoint_pow x ρ (-θ) hρ k]
  have hr : ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) =
      ρ^(-1-((j : ℝ)+(k : ℝ)-1)*x) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have he : Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
      Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I) =
      Complex.exp (((-((j : ℝ)-(k : ℝ))*x*θ : ℝ) : ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = a*conj b*((ρ^(x-1)*ρ^(-(j : ℝ)*x)*ρ^(-(k : ℝ)*x) : ℝ) : ℂ) *
        (Complex.exp (((-(j : ℝ)*x*θ : ℝ) : ℂ)*I)*
         Complex.exp (((-(k : ℝ)*x*(-θ) : ℝ) : ℂ)*I)) := by push_cast; ring
    _ = _ := by rw [hr, he]
theorem exterior_inverse_speed_pair_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (ρ θ : ℝ) (hρ : 1 < ρ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk : ℕ × ℕ =>
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        a jk.1*conj (a jk.2)*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
      else 0)
      ((inverseSpeed p ((ρ : ℂ)*Complex.exp ((θ : ℂ)*I))).toReal : ℂ) := by
  classical
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  have hq : ‖polarTaylorPoint x ρ θ‖ < 1 := by
    simp only [polarTaylorPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_neg_of_pos hx)
  have hs := (analytic_root_pair_hasSum p.natDegree H hHa
    (polarTaylorPoint x ρ θ) hq).mul_left ((ρ^(x-1) : ℝ) : ℂ)
  have ht (jk : ℕ × ℕ) :
      ((ρ^(x-1) : ℝ) : ℂ)*
        (if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree)
        then ((polarTaylorPoint x ρ θ)^jk.1*(iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ)))*
          conj ((polarTaylorPoint x ρ θ)^jk.2*(iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))) else 0) =
      if (jk.1 : ZMod p.natDegree) = (jk.2 : ZMod p.natDegree) then
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))*
          conj (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ))*
          ((ρ^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
          Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I) else 0 := by
    split_ifs
    · simpa only [mul_assoc] using polar_pair_term x ρ θ hρ0
        (iteratedDeriv jk.1 H 0/(jk.1.factorial : ℂ))
        (iteratedDeriv jk.2 H 0/(jk.2.factorial : ℂ)) jk.1 jk.2
    · exact mul_zero _
  simp only [ht] at hs
  have he := exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH ρ θ hρ
  dsimp only at he
  rw [he, ENNReal.toReal_ofReal (by positivity)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    x, polarTaylorPoint] using hs
end EHP
end
end
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem separated_series_integral {ι α : Type*} [Countable ι]
    [MeasurableSpace α] (μ : Measure α) (F : ι → α → ℂ) (f : α → ℂ)
    (a : ι → ℝ) (b : α → ℝ) (ha : Summable a) (hb : Integrable b μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) (hmf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ z ∂μ, ∀ i, ‖F i z‖ ≤ a i*b z)
    (hsum : ∀ᵐ z ∂μ, HasSum (fun i => F i z) (f z)) :
    Integrable f μ ∧ HasSum (fun i => ∫ z, F i z ∂μ) (∫ z, f z ∂μ) := by
  have hnorm : ∀ᵐ z ∂μ, ‖f z‖ ≤ (∑' i, a i)*b z := by
    filter_upwards [hbound, hsum] with z hz hs
    have hN : Summable (fun i => ‖F i z‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hz (ha.mul_right (b z))
    calc
      ‖f z‖ = ‖∑' i, F i z‖ := by rw [hs.tsum_eq]
      _ ≤ ∑' i, ‖F i z‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' i, a i*b z := Summable.tsum_le_tsum hz hN (ha.mul_right (b z))
      _ = _ := tsum_mul_right
  refine ⟨(hb.const_mul (∑' i, a i)).mono' hmf hnorm, ?_⟩
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i z => a i*b z) hm
  · intro i
    filter_upwards [hbound] with z hz
    exact hz i
  · exact Eventually.of_forall (fun z => ha.mul_right (b z))
  · simpa only [tsum_mul_right] using hb.const_mul (∑' i, a i)
  · exact hsum
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
def inversePairTerm (a : ℕ → ℂ) (x r θ : ℝ) (jk : ℕ × ℕ) : ℂ :=
  a jk.1*conj (a jk.2)*
    ((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
def curvedPairTerm (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if (jk.1 : ZMod n) = (jk.2 : ZMod n) then
    inversePairTerm a x r (θ+ε*Real.arcsin (τ*r)) jk /
      (Real.sqrt (1-(τ*r)^2) : ℂ)
  else 0
theorem inversePairTerm_norm (a : ℕ → ℂ) (x r θ : ℝ) (hr : 0 < r) (jk : ℕ × ℕ) :
    ‖inversePairTerm a x r θ jk‖ =
      ‖a jk.1‖*‖a jk.2‖*r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) := by
  simp only [inversePairTerm, norm_mul, norm_conj, norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have he : r^(x-1)*r^(-(jk.1 : ℝ)*x)*r^(-(jk.2 : ℝ)*x) =
      r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  rw [← he]
  ring
theorem curvedPairTerm_measurable (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) : Measurable (curvedPairTerm n a x τ θ ε jk) := by
  unfold curvedPairTerm
  split_ifs
  · unfold inversePairTerm
    fun_prop
  · exact measurable_const
theorem curvedPairTerm_bound (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s r : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s)
    (hr : s ≤ r) (hrt : r < 1/τ) (jk : ℕ × ℕ) :
    ‖curvedPairTerm n a x τ θ ε jk r‖ ≤
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))*
        ((1/τ)^(x+1)*curvedRayWeight τ 2 r) := by
  have hr0 : 0 < r := hs.trans_le hr
  have hT : 0 < 1/τ := one_div_pos.mpr hτ
  have hy : 0 ≤ τ*r := by positivity
  have hy1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hd : 0 < 1-(τ*r)^2 := by nlinarith
  have hg : 0 < Real.sqrt (1-(τ*r)^2) := Real.sqrt_pos.mpr hd
  have hj : r^(-(jk.1 : ℝ)*x) ≤ s^(-(jk.1 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hk : r^(-(jk.2 : ℝ)*x) ≤ s^(-(jk.2 : ℝ)*x) :=
    Real.rpow_le_rpow_of_nonpos hs hr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx.le)
  have hmain : r^(x-1) ≤ (1/τ)^(x+1)*r^(-2 : ℝ) := by
    calc
      _ = r^(x+1)*r^(-2 : ℝ) := by rw [← Real.rpow_add hr0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr0.le hrt.le (by linarith)) (Real.rpow_nonneg hr0.le _)
  unfold curvedPairTerm
  split_ifs
  · rw [norm_div, inversePairTerm_norm a x r _ hr0 jk,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    calc
      _ ≤ (‖a jk.1‖*‖a jk.2‖*((1/τ)^(x+1)*r^(-2 : ℝ))*
          s^(-(jk.1 : ℝ)*x)*s^(-(jk.2 : ℝ)*x))/Real.sqrt (1-(τ*r)^2) := by
        gcongr
      _ = _ := by unfold curvedRayWeight; ring
  · rw [norm_zero]
    unfold curvedRayWeight
    positivity
theorem curved_pair_series_integral (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ)
    (ha : Summable (fun j => ‖a j‖*s^(-(j : ℝ)*x)))
    (f : ℝ → ℂ) (hmf : AEStronglyMeasurable f (volume.restrict (Ioo s (1/τ))))
    (hseries : ∀ r ∈ Ioo s (1/τ), HasSum (fun jk => curvedPairTerm n a x τ θ ε jk r) (f r)) :
    IntegrableOn f (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), curvedPairTerm n a x τ θ ε jk r)
        (∫ r in Ioo s (1/τ), f r) := by
  have hprod : Summable (fun jk : ℕ × ℕ =>
      (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))) :=
    ha.mul_of_nonneg ha (fun j => by positivity) (fun j => by positivity)
  obtain ⟨hiW, _⟩ := curvedRayWeight_integral_bound τ 2 s hτ (by norm_num) hs hst
  have hi : IntegrableOn (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) (Ioo s (1/τ)) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hiW).mono_set
      Ioo_subset_Ioc_self).const_mul _
  apply separated_series_integral (volume.restrict (Ioo s (1/τ)))
    (fun jk r => curvedPairTerm n a x τ θ ε jk r) f
    (fun jk : ℕ × ℕ => (‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x)))
    (fun r => (1/τ)^(x+1)*curvedRayWeight τ 2 r) hprod hi
    (fun jk => (curvedPairTerm_measurable n a x τ θ ε jk).aestronglyMeasurable) hmf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro jk
    exact curvedPairTerm_bound n a x τ θ ε s r hx hτ hs hr.1.le hr.2 jk
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hseries r hr
end EHP
end
end
