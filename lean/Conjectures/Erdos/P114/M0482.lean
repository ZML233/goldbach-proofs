import Conjectures.Erdos.P114.M0449
import Conjectures.Erdos.P114.M0466
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace EHP
theorem curvedPairTerm_integrable (n : ℕ) (a : ℕ → ℂ) (x τ θ ε s : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (hst : s < 1/τ) (jk : ℕ × ℕ) :
    IntegrableOn (curvedPairTerm n a x τ θ ε jk) (Ioo s (1/τ)) := by
  obtain ⟨hiW, _⟩ := curvedRayWeight_integral_bound τ 2 s hτ (by norm_num) hs hst
  have hi := (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hiW).mono_set
    Ioo_subset_Ioc_self).const_mul ((1/τ)^(x+1))
  have hm := (hi.const_mul
    ((‖a jk.1‖*s^(-(jk.1 : ℝ)*x))*(‖a jk.2‖*s^(-(jk.2 : ℝ)*x))))
  apply Integrable.mono' hm (curvedPairTerm_measurable n a x τ θ ε jk).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact curvedPairTerm_bound n a x τ θ ε s r hx hτ hs hr.1.le hr.2 jk
theorem curvedPairTerm_zero_pair (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ)
    (ha0 : a 0 = 1) :
    curvedPairTerm n a x τ θ ε (0,0) r =
      ((r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
  simp only [curvedPairTerm, inversePairTerm, ha0, Nat.cast_zero, ite_true,
    map_one, one_mul, zero_add, sub_self, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [show -1-((0 : ℝ)-1)*x = x-1 by ring, Complex.ofReal_div]
def relativeCurvedPairTerm (n : ℕ) (a : ℕ → ℂ) (x τ θ ε : ℝ)
    (jk : ℕ × ℕ) (r : ℝ) : ℂ :=
  if jk = (0,0) then 0 else curvedPairTerm n a x τ θ ε jk r
def curvedInverseRelativeDensity (p : ℂ[X]) (τ θ ε r : ℝ) : ℝ :=
  curvedInverseDensity p τ θ ε r - r^((p.natDegree : ℝ)⁻¹-1)/Real.sqrt (1-(τ*r)^2)
theorem exterior_curved_relative_integral_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ θ ε s : ℝ) (hτ : 0 < τ) (hs : 1 < s) (hst : s < 1/τ) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    IntegrableOn (curvedInverseRelativeDensity p τ θ ε) (Ioo s (1/τ)) ∧
      HasSum (fun jk => ∫ r in Ioo s (1/τ), relativeCurvedPairTerm p.natDegree a x τ θ ε jk r)
        ((∫ r in Ioo s (1/τ), curvedInverseRelativeDensity p τ θ ε r : ℝ) : ℂ) := by
  dsimp only
  let x : ℝ := (p.natDegree : ℝ)⁻¹
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have hx : 0 < x := inv_pos.mpr (by exact_mod_cast hn)
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ θ ε s hτ hs hst
  have hi0 := curvedPairTerm_integrable p.natDegree a x τ θ ε s hx hτ
    (zero_lt_one.trans hs) hst (0,0)
  have hfun0 : curvedPairTerm p.natDegree a x τ θ ε (0,0) =
      fun r : ℝ => ((r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
    funext r
    exact curvedPairTerm_zero_pair _ _ _ _ _ _ _ ha0
  rw [hfun0] at hi0
  have hiM : IntegrableOn (fun r : ℝ => r^(x-1)/Real.sqrt (1-(τ*r)^2)) (Ioo s (1/τ)) := by
    simpa using hi0.re
  refine ⟨hi.sub hiM, ?_⟩
  have hh := hasSum_ite_sub_hasSum hsum (0,0)
  have hzero : (∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε (0,0) r) =
      ((∫ r in Ioo s (1/τ), r^(x-1)/Real.sqrt (1-(τ*r)^2) : ℝ) : ℂ) := by
    simp_rw [curvedPairTerm_zero_pair _ _ _ _ _ _ _ ha0]
    rw [integral_complex_ofReal]
  have he (jk : ℕ × ℕ) :
      (if jk = (0,0) then 0 else ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r) =
        ∫ r in Ioo s (1/τ), relativeCurvedPairTerm p.natDegree a x τ θ ε jk r := by
    unfold relativeCurvedPairTerm
    by_cases h : jk = (0,0) <;> simp only [h, ite_true, ite_false, integral_zero]
  change HasSum (fun jk : ℕ × ℕ => if jk = (0,0) then 0 else
    ∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε jk r)
    (((∫ r in Ioo s (1/τ), curvedInverseDensity p τ θ ε r : ℝ) : ℂ) -
    (∫ r in Ioo s (1/τ), curvedPairTerm p.natDegree a x τ θ ε (0,0) r)) at hh
  simp only [he, hzero, ← Complex.ofReal_sub, ← integral_sub hi hiM] at hh
  exact hh
end EHP
