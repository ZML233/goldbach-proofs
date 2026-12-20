import Conjectures.Erdos.P114.M0553
import Conjectures.Erdos.P114.M0392
import Conjectures.Erdos.P114.M0714
noncomputable section
open Complex Polynomial Metric Set Finset
open scoped Topology InnerProductSpace BigOperators
namespace EHP
open Certificates.ExteriorTrace
def LaurentFirstMoment (n : ℕ) (R : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ (p : ℂ[X]), p.Monic → p.natDegree=n → IsCentered p →
    ∀ (g H : ℂ → ℂ), g 0=1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1) →
    H 0=1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) →
    ∃ ζ : Fin (n-1) → ℂ, (∀ i, IsCriticalPoint p (ζ i)) ∧
      iteratedDeriv n H 0/(n.factorial:ℂ) =
        (1/(2*n):ℝ) • (∑ i, p.eval (ζ i)) + R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
private theorem projection_of_laurent_first_moment (n N : ℕ) (hn : 0<n)
    (R : (ℕ → ℂ) → ℂ) (K : ℝ) (htrace : LaurentFirstMoment n R)
    (hR : ∀ g : ℕ → ℂ, (∑ j∈range N, (j+1:ℝ)*‖g (j+2)‖^2)≤1 → ‖R g‖≤K) :
    NormalizedExteriorProjection n K := by
  intro p hp hd hc u hu hv hproj g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,hζ,hh⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  let r := R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hr : ‖r‖≤K := hR _ (polynomial_exterior_area_bound p hp (by omega) hc hv g hg0 hga hg N)
  have hm : 0≤∑ i, ⟪p.eval (ζ i),u⟫_ℝ := sum_nonneg (fun i _ => hproj (ζ i) (hζ i))
  have hinner := abs_real_inner_le_norm r u
  rw [hu,mul_one] at hinner
  rw [hh,inner_add_left,real_inner_smul_left,sum_inner]
  change -K≤1/(2*n:ℝ)*(∑ i, ⟪p.eval (ζ i),u⟫_ℝ)+⟪r,u⟫_ℝ
  linarith only [hr,(abs_le.mp hinner).1,mul_nonneg (show 0≤1/(2*n:ℝ) by positivity) hm]
theorem quintic_laurent_first_moment : LaurentFirstMoment 5 laurentRemainder5 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations p 5 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment p 5 (by decide) hp hd
  refine ⟨ζ,hζ,?_⟩
  have hc' : p.coeff 4=0 := by simpa [IsCentered,hd] using hc
  have hh := identity5 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder5_of_sqrt _ _ u0 hsqrt] at hh
  rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
  push_cast; ring
theorem quintic_chord_exterior_coefficient : ChordExteriorCoefficientBound 5 (1/(4*Real.sqrt 2)) :=
  chordExteriorCoefficientBound_of_projection 5 (by decide) _ <|
    projection_of_laurent_first_moment 5 2 (by decide) _ _ quintic_laurent_first_moment
      quintic_laurent_remainder_bound
theorem sextic_laurent_first_moment : LaurentFirstMoment 6 laurentRemainder6 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations p 6 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment p 6 (by decide) hp hd
  refine ⟨ζ,hζ,?_⟩
  have hc' : p.coeff 5=0 := by simpa [IsCentered,hd] using hc
  have hh := identity6 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder6_of_sqrt _ _ u0 hsqrt] at hh
  rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
  push_cast; ring
theorem sextic_chord_exterior_coefficient : ChordExteriorCoefficientBound 6 (27/100) :=
  chordExteriorCoefficientBound_of_projection 6 (by decide) _ <|
    projection_of_laurent_first_moment 6 3 (by decide) _ _ sextic_laurent_first_moment
      sextic_laurent_remainder_bound
theorem septic_laurent_first_moment : LaurentFirstMoment 7 laurentRemainder7 := by
  intro p hp hd hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations p 7 hp hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment p 7 (by decide) hp hd
  refine ⟨ζ,hζ,?_⟩
  have hc' : p.coeff 6=0 := by simpa [IsCentered,hd] using hc
  have hh := identity7 p hp hd hc' _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder7_of_sqrt _ _ u0 hsqrt] at hh
  rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
  push_cast; ring
theorem septic_chord_exterior_coefficient : ChordExteriorCoefficientBound 7 (9/25) :=
  chordExteriorCoefficientBound_of_projection 7 (by decide) _ <|
    projection_of_laurent_first_moment 7 4 (by decide) _ _ septic_laurent_first_moment
      septic_laurent_remainder_bound
end EHP
