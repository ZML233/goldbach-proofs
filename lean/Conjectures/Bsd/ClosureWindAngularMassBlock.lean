import Mathlib
import Conjectures.Bsd.ClosureErNormalizerLower
import Conjectures.Bsd.ClosureErNormalizerUpper

open MeasureTheory
open scoped ENNReal

theorem Conjectures.Bsd.ClosureWindAngularMassBlock : (by
  classical
  exact
    let rootTau : ℝ := Real.sqrt (2 * Real.pi)
        let normalizer : ℕ → ℝ := fun n =>
          (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((r / rootTau) ^ n *
              ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal
        let dir : ∀ (ι : Type), (ι → ℝ) → Option ι → ℝ := fun _ x =>
          fun | none => 1 | some i => x i
        let radius : ∀ (ι : Type) [Fintype ι], (Option ι → ℝ) → ℝ := fun ι _ p =>
          ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option ι))‖
        let dens : ∀ (ι : Type) [Fintype ι], ℝ → ℝ := fun ι _ r =>
          normalizer (Fintype.card (Option ι)) / r ^ (Fintype.card (Option ι) + 1)
        let angular : ∀ (ι : Type) [Fintype ι], MeasureTheory.Measure (ι → ℝ) :=
          fun ι _ => (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).withDensity
            (fun x => ENNReal.ofReal (dens ι (radius ι (dir ι x))))
        ∀ (ι : Type) [Fintype ι],
          (∀ (p : Option ι → ℝ), radius ι p ^ 2 = ∑ i, p i ^ 2) ∧
          (∀ x : ι → ℝ, 1 ≤ radius ι (dir ι x)) ∧
          (∀ r t : ℝ, 0 < r → r ≤ t → dens ι t ≤ dens ι r) ∧
          (∀ r : ℝ, 0 < r → 0 < dens ι r) ∧
          (∀ (s : Set (ι → ℝ)), MeasurableSet s → ∀ (R : ℝ), 0 < R →
            (∀ x ∈ s, radius ι (dir ι x) ≤ R) →
              dens ι R * MeasureTheory.volume.real s ≤ (angular ι).real s) ∧
          (∀ (s : Set (ι → ℝ)), MeasurableSet s →
            (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) s ≠ ⊤ →
            ∀ (R : ℝ), 0 < R → (∀ x ∈ s, R ≤ radius ι (dir ι x)) →
              (angular ι).real s ≤ dens ι R * MeasureTheory.volume.real s) ∧
          normalizer (Fintype.card (Option ι)) ≤
            ((Fintype.card (Option ι) : ℕ) : ℝ) ^ (Fintype.card (Option ι) + 1)) := by
  intro rootTau normalizer dir radius dens angular ι inst
  have hN : 0 < normalizer (Fintype.card (Option ι)) := by
    exact lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 10) _)
      (Conjectures.Bsd.ClosureErNormalizerLower (Fintype.card (Option ι)))
  have hrad (p : Option ι → ℝ) : radius ι p ^ 2 = ∑ i, p i ^ 2 := by
    simp only [radius, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hunit (x : ι → ℝ) : 1 ≤ radius ι (dir ι x) := by
    have h := PiLp.norm_apply_le (WithLp.toLp 2 (dir ι x) : EuclideanSpace ℝ (Option ι)) none
    simpa [radius, dir] using h
  have hdec (r t : ℝ) (hr : 0 < r) (h : r ≤ t) : dens ι t ≤ dens ι r :=
    div_le_div_of_nonneg_left hN.le (pow_pos hr _) (pow_le_pow_left₀ hr.le h _)
  have hpos (r : ℝ) (hr : 0 < r) : 0 < dens ι r :=
    div_pos hN (pow_pos hr _)
  -- Compare the nonnegative integrals first, so finiteness is only
  -- needed when passing from the integral to its real value.
  have upper (s : Set (ι → ℝ)) (hs : MeasurableSet s) (R : ℝ) (hR : 0 < R)
      (hr : ∀ x ∈ s, R ≤ radius ι (dir ι x)) :
      angular ι s ≤ ENNReal.ofReal (dens ι R) * volume s := by
    unfold angular
    rw [withDensity_apply _ hs, ← setLIntegral_const]
    exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hdec _ _ hR (hr x hx))
  refine ⟨hrad, hunit, hdec, hpos, ?_, ?_, Conjectures.Bsd.ClosureErNormalizerUpper ι⟩
  · intro s hs R hR hr
    -- Projection to any ordinary coordinate is contractive.
    have hbounded : Bornology.IsBounded s := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, ?_⟩
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hR.le).mpr
      intro i
      exact (PiLp.norm_apply_le (WithLp.toLp 2 (dir ι x) : EuclideanSpace ℝ (Option ι))
        (some i)).trans (hr x hx)
    have hvol : volume s ≠ ⊤ := hbounded.measure_lt_top.ne
    have hfin : angular ι s ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol)
        (upper s hs 1 one_pos fun x _ => hunit x)
    have hl : ENNReal.ofReal (dens ι R) * volume s ≤ angular ι s := by
      unfold angular
      rw [withDensity_apply _ hs, ← setLIntegral_const]
      exact setLIntegral_mono' hs fun x hx =>
        ENNReal.ofReal_le_ofReal (hdec _ _ (zero_lt_one.trans_le (hunit x)) (hr x hx))
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos R hR).le]
      using ENNReal.toReal_mono hfin hl
  · intro s hs hvol R hR hr
    have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := dens ι R)) hvol
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos R hR).le]
      using ENNReal.toReal_mono hf (upper s hs R hR hr)
