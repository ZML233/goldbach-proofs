import Mathlib
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
/- Bounded real observations on compact spaces are determined by
their moments, by the exponential series. For one projection the
full even moments and the negative hemisphere moments determine
the law of the square on each half. Restore the sign separately
and apply uniqueness of characteristic functions. -/
namespace HemisphereProjection
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → ℝ}

lemma series (μ : Measure X) [IsFiniteMeasure μ] (hf : Continuous f) (z : ℂ) :
    HasSum (fun j : ℕ => z^j * (Complex.ofReal (∫ x, f x ^ j ∂μ)) / j.factorial)
      (complexMGF f μ z) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let B (j : ℕ) (_ : X) := (‖z‖ * C)^j / j.factorial
  let g (j : ℕ) x := (z * (f x : ℂ))^j / j.factorial
  have he (j : ℕ) : (∫ x, g j x ∂μ) = z^j * (Complex.ofReal (∫ x, f x ^ j ∂μ)) / j.factorial := by
    simp only [g,mul_pow,integral_div,integral_const_mul,←Complex.ofReal_pow,integral_complex_ofReal]
  simp_rw [← he]
  apply hasSum_integral_of_dominated_convergence (μ := μ) (F := g) (f := fun x => Complex.exp (z * f x)) B
  · intro j
    unfold g
    fun_prop
  · intro j
    refine Eventually.of_forall fun x => ?_
    simp only [g,B,norm_div,norm_pow,norm_mul,Complex.norm_real,Complex.norm_natCast]
    have hi := hC x (mem_univ x)
    gcongr
  · exact Eventually.of_forall fun x =>
      (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * C)).summable
  · exact integrable_const (μ := μ) (∑' j : ℕ, (‖z‖*C)^j / j.factorial)
  · exact Eventually.of_forall fun x => by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _

lemma mapped (hf : Continuous f) (h : ∀ j : ℕ, (∫ x, f x ^ j ∂μ) = ∫ x, f x ^ j ∂ν) :
    μ.map f = ν.map f := by
  refine Measure.ext_of_complexMGF_eq hf.aemeasurable hf.aemeasurable (funext fun z => ?_)
  have e := series μ hf z
  simp_rw [h] at e
  exact e.unique (series ν hf z)

lemma paired (hf : Continuous f) (h : ∀ j : ℕ, (∫ x, f x ^ (2*j) ∂μ) = ∫ x, f x ^ (2*j) ∂ν)
    (hs : ∀ j : ℕ, (∫ x, f x ^ (2*j) ∂(μ.restrict {x | f x ≤ 0})) =
      ∫ x, f x ^ (2*j) ∂(ν.restrict {x | f x ≤ 0})) :
    μ.map f = ν.map f := by
  let g x := (f x)^2
  have hg : Continuous g := hf.pow _
  let S := {x | f x ≤ 0}
  have hm : MeasurableSet S := measurableSet_le hf.measurable measurable_const
  have hall : μ.map g = ν.map g := mapped hg (by simpa [g,pow_mul] using h)
  have hn : (μ.restrict S).map g = (ν.restrict S).map g :=
    mapped hg (by simpa [S,g,pow_mul] using hs)
  have split (m : Measure X) (u : X → ℝ) (hu : Continuous u) :
      (m.restrict S).map u + (m.restrict Sᶜ).map u = m.map u := by
    rw [← Measure.map_add _ _ hu.measurable, Measure.restrict_add_restrict_compl hm]
  have hp : (μ.restrict Sᶜ).map g = (ν.restrict Sᶜ).map g := by
    rw [← split μ _ hg,← split ν _ hg,hn] at hall
    exact (Measure.add_right_inj _ _ _).mp hall
  have neg (m : Measure X) : (m.restrict S).map f =
      ((m.restrict S).map g).map (fun y => -Real.sqrt y) := by
    rw [Measure.map_map (by fun_prop) hg.measurable]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hm] with x hx
    simpa [g,Real.sqrt_sq_eq_abs,abs_of_nonpos (show f x ≤ 0 from hx)]
  have pos (m : Measure X) : (m.restrict Sᶜ).map f =
      ((m.restrict Sᶜ).map g).map Real.sqrt := by
    rw [Measure.map_map (by fun_prop) hg.measurable]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hm.compl] with x hx
    have h' := lt_of_not_ge (show ¬ f x ≤ 0 from hx)
    simp [g, Real.sqrt_sq h'.le]
  rw [← split μ _ hf,← split ν _ hf,neg μ,neg ν,pos μ,pos ν,hn,hp]

end HemisphereProjection
end

open MeasureTheory HemisphereProjection
theorem Conjectures.Bsd.ClosureSphereHemisphereEvenMoments : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ξ η : MeasureTheory.Measure (Metric.sphere (0 : E) 1)) [MeasureTheory.IsFiniteMeasure ξ] [MeasureTheory.IsFiniteMeasure η], (∀ (z v : E) (j : ℕ), (∫ x, inner ℝ (x : E) z ^ (2 * j) ∂(ξ.restrict {x : Metric.sphere (0 : E) 1 | inner ℝ (x : E) v ≤ 0})) = ∫ x, inner ℝ (x : E) z ^ (2 * j) ∂(η.restrict {x : Metric.sphere (0 : E) 1 | inner ℝ (x : E) v ≤ 0})) → ξ = η) := by
  intro E _ _ _ _ _ ξ η _ _ h
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hi := MeasurableEmbedding.subtype_coe
    (show MeasurableSet (Metric.sphere (0 : E) 1) from Metric.isClosed_sphere.measurableSet)
  apply hi.map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_map_eq_charFun_map_inner_one hi.measurable.aemeasurable,
    charFun_map_eq_charFun_map_inner_one hi.measurable.aemeasurable]
  have eq : ξ.map (fun x : Metric.sphere (0 : E) 1 => inner ℝ (x:E) z) = η.map (fun x : Metric.sphere (0 : E) 1 => inner ℝ (x:E) z) := by
    refine paired (by fun_prop) ?_ (h z z)
    intro j
    simpa using h z 0 j
  rw [eq]
