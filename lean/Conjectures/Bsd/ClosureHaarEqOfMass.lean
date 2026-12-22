import Mathlib

open MeasureTheory
open MeasureTheory.Measure (isMulLeftInvariant_eq_smul haarScalarFactor)

theorem Conjectures.Bsd.ClosureHaarEqOfMass : (by classical exact ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ ν : MeasureTheory.Measure G) [μ.IsHaarMeasure] [MeasureTheory.IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant] {s : Set G}, ν s = μ s → μ s ≠ 0 → μ s ≠ ⊤ → ν = μ) := by
  intro G _ _ _ _ _ _ _ μ ν _ _ _ s h h₀ htop
  have e := isMulLeftInvariant_eq_smul ν μ
  rw [e, smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  have hc : (haarScalarFactor ν μ : ENNReal) = 1 :=
    (ENNReal.mul_left_inj h₀ htop).mp (h.trans (one_mul (μ s)).symm)
  rw [e, ENNReal.smul_def, hc, one_smul]
