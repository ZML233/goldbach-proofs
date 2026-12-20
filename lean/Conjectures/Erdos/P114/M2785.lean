import Conjectures.Erdos.P114.M2592
import Conjectures.Erdos.P114.M2762
import Conjectures.Erdos.P114.M0415
import Conjectures.Erdos.P114.M2780
import Conjectures.Erdos.P114.M2770
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators
namespace EHP.SexticSecondCoefficient
open EHP.Certificates.SexticDeformation
theorem deformation_weight_coefficients (F : ℂ → ℂ[X])
    (hF : ∀ t∈ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree=6 ∧ IsCentered (F t))
    (hdF : ∀ j t, t∈ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j)
      ((deformationRemainder (F t)).coeff j) t) (j : ℕ) (hj : j≤12) :
    (sourceSqrtCoefficient 6 (fun t => deformationQuotient (F t)) 2).coeff j =
      weightCoeff (F 0).coeff j := by
  let a (t : ℂ) (i : ℕ) := (F t).coeff i
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiv (t : ℂ) (ht : t∈ball 0 1) :=
    division_coefficients (F t) (hF t ht).1 (hF t ht).2.1 (hF t ht).2.2
  have ha (i : ℕ) (hi : i≤4) :
      HasDerivAt (fun t => a t i) (remainderCoeff (a 0) i) 0 := by
    rw [← (hdiv 0 h0).2 i hi]
    exact hdF i 0 h0
  have hv (k : ℕ) (hk : k≤6+1) : HasDerivAt (fun t => (deformationQuotient (F t)).coeff k)
      (quotientVelocity (a 0) k) 0 := by
    apply (quotientCoeff_hasDerivAt a ha k hk).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hdiv t ht).1 k hk
  have hq : (deformationQuotient (F 0)).coeff = quotientCoeff (a 0) := by
    funext i
    by_cases hi : i≤7
    · exact (hdiv 0 h0).1 i hi
    · have hd := deformationQuotient_natDegree (F 0) (by have := (hF 0 h0).2.1; omega)
      have hi' : (deformationQuotient (F 0)).natDegree < i := by
        rw [hd, (hF 0 h0).2.1]
        omega
      rw [coeff_eq_zero_of_natDegree_lt hi']
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
      rw [Nat.add_comm 8 k]
      rfl
  rw [sourceSqrtCoefficient_two_coeff 6 (fun t => deformationQuotient (F t)) _ hv j]
  rw [hq,secondSourceWeight_eval _ j hj]
theorem weighted_second_deformation_coefficient (F : ℂ → ℂ[X])
    (hF : ∀ t∈ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree=6 ∧ IsCentered (F t))
    (hdF : ∀ j t, t∈ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j)
      ((deformationRemainder (F t)).coeff j) t) (g H : ℂ → ℂ) (hg0 : g 0=1)
    (hga : AnalyticOnNhd ℂ g (ball 0 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial (F 0)) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball 0 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    iteratedDeriv 12 (weightedExteriorFunction
      (sourceSqrtCoefficient 6 (fun t => deformationQuotient (F t)) 2) g H) 0 / ((12:ℕ).factorial : ℂ) =
      second ((F 0).coeff 0) ((F 0).coeff 1) ((F 0).coeff 2) ((F 0).coeff 3) ((F 0).coeff 4) := by
  let p := F 0
  let B := sourceSqrtCoefficient 6 (fun t => deformationQuotient (F t)) 2
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨hp,hd,hc⟩ := hF 0 h0
  have hbase (t : ℂ) (ht : t∈ball 0 1) := And.intro (hF t ht).1 (hF t ht).2.1
  have hdeg : B.natDegree=12 := sourceSqrtCoefficient_natDegree 6 (by decide) _ (ball 0 1) h0
    (fun t ht => (deformationQuotient_family_degree 6 (by decide) F _ hbase t ht).le)
    (deformationQuotient_family_top_coeff 6 (by decide) F _ hbase) 2
  have hB : weightedExteriorFunction B g H=weightedExteriorAtDegree B 12 g H := by
    simpa only [hdeg] using (weightedExteriorAtDegree_eq B g H).symm
  have htop : p.coeff 6=1 := hd ▸ hp.coeff_natDegree
  have hpc : p.coeff 5=0 := by simpa only [p,IsCentered,hd,Nat.reduceSub] using hc
  let G := analyticTaylorSeries g
  let U := analyticTaylorSeries H
  obtain ⟨g₀,g₁,u₀,hroot,he⟩ :=
    exterior_inverse_jet_equations p 6 hp hd (by decide) hc g H hg0 hga hg hH0 hHa hH
  have ge := inverse_coefficients p htop hpc G g₀ g₁ he
  have ue := sqrt_coefficients p.coeff G U u₀ ge hroot
  have we := weighted_coefficients p.coeff G U g₀ g₁ ge ue
  change iteratedDeriv 12 (weightedExteriorFunction B g H) 0 / ((12:ℕ).factorial:ℂ) = _
  rw [hB,weightedExteriorAtDegree_middle B 12 g H (hga 0 h0) (hHa 0 h0)]
  calc
    _ = ∑ j∈range 13, weightCoeff p.coeff j * exteriorWeight p.coeff j := by
      apply sum_congr rfl
      intro j hj
      have hj' : j≤12 := Nat.le_of_lt_succ (mem_range.mp hj)
      exact congrArg₂ (·*·) (deformation_weight_coefficients F hF hdF j hj') (we j hj')
    _ = second (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) := by
      norm_num [Finset.sum_range_succ,weightCoeff,exteriorWeight,second]
      ring
end EHP.SexticSecondCoefficient
