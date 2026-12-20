import Conjectures.Erdos.P114.M0525
import Conjectures.Erdos.P114.M0529
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal ComplexConjugate
namespace EHP
theorem lintegral_upper_half_twice_le (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hc : ∀ z, g (conj z) = g z) :
    2 * (∫⁻ z in {z : ℂ | 0 < z.im}, g z) ≤ ∫⁻ z : ℂ, g z := by
  let H : Set ℂ := {z | 0 < z.im}
  let L : Set ℂ := {z | z.im < 0}
  have hH : MeasurableSet H := (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi).preimage Complex.measurable_im
  have hL : MeasurableSet L := (show MeasurableSet (Iio (0 : ℝ)) from measurableSet_Iio).preimage Complex.measurable_im
  have he (z : ℂ) : H.indicator g (conj z) = L.indicator g z := by
    classical
    by_cases hz : z.im < 0 <;> simp [Set.indicator, H, L, hc, hz]
  have hh := Complex.conjLIE.measurePreserving.lintegral_comp (hg.indicator hH)
  have hsym : (∫⁻ z in L, g z) = ∫⁻ z in H, g z := by
    rw [← lintegral_indicator hL, ← lintegral_indicator hH]
    simpa only [Complex.conjLIE_apply, he] using hh
  have hdis : Disjoint H L := Set.disjoint_left.mpr (fun z hz hzl =>
    lt_asymm (show 0 < z.im from hz) (show z.im < 0 from hzl))
  change 2 * (∫⁻ z in H, g z) ≤ _
  rw [two_mul]
  nth_rw 2 [← hsym]
  rw [← lintegral_union hL hdis]
  simpa only [Measure.restrict_univ] using
    (lintegral_mono_set (μ := volume) (f := g) (Set.subset_univ (H ∪ L)))
theorem real_pair_defect_conj (t : ℝ) (z : ℂ) :
    weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) (conj z) =
      weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z := by
  simp only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, one_smul, one_mul]
  have h0 : 1/(conj z) = conj (1/z) := by simp
  have h1 : 1/(conj z-1) = conj (1/(z-1)) := by simp
  have hs : t • conj (1/z) + conj (1/(z-1)) =
      conj (t • (1/z) + 1/(z-1)) := by simp [Complex.real_smul]
  rw [h0,h1,hs]
  simp only [Complex.norm_conj]
theorem elliptic_pair_energy_integral_lower (t : ℝ) :
    2 * (∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 *
        weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
          (ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)))) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect
        (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z) := by
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hconj : ∀ z, g (conj z) = g z := fun z => congrArg ENNReal.ofReal (real_pair_defect_conj t z)
  apply le_trans _ (lintegral_upper_half_twice_le g hg hconj)
  gcongr
  have hs := lintegral_complex_image ellipticStrip measurableSet_ellipticStrip
    ellipticMap (fun z => Complex.sinh z/2) (fun z _ => ellipticMap_hasDerivAt z)
    ellipticMap_injOn g
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (‖Complex.sinh z/2‖^2) * g (ellipticMap z)) := by
    have h₁ : Measurable (fun z : ℂ => ENNReal.ofReal (‖Complex.sinh z/2‖^2)) := by fun_prop
    have h₂ : Measurable (fun z : ℂ => g (ellipticMap z)) :=
      hg.comp (show Measurable ellipticMap from by unfold ellipticMap; fun_prop)
    simpa only [Pi.mul_apply] using! h₁.mul h₂
  have he := lintegral_complex_rectangle (Ioi (0 : ℝ)) (Ioo (0 : ℝ) Real.pi)
    measurableSet_Ioi measurableSet_Ioo _ hm
  change (∫⁻ z in ellipticStrip, ENNReal.ofReal (‖Complex.sinh z/2‖^2)*g (ellipticMap z)) = _ at he
  rw [he] at hs
  simp_rw [g, ← ENNReal.ofReal_mul (sq_nonneg _)] at hs
  rw [← hs]
  apply lintegral_mono_set
  rintro _ ⟨z,hz,rfl⟩
  exact ellipticMap_im_pos hz
end EHP
