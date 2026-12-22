import Conjectures.Goldbach.DswStepRoughFourthMoment.CoreTransfer
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueEulerFactors
import Conjectures.Goldbach.DswStepRoughFourthMoment.TruncatedEuler
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- TrueWeightedExtraction
open Finset Polynomial UniqueFactorizationMonoid
namespace Score5Weighted
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def supp (D:K[X]) := (normalizedFactors D).toFinset
def cutP (D:K[X]) (B:ℕ) : Polynomial ℂ := ∏ p ∈ supp D, Score5CutEuler.geomP B p.natDegree
def signedP (D:K[X]) : Polynomial ℂ := ∏ p ∈ supp D, (1-Polynomial.X^p.natDegree)
theorem phases (D:K[X]) (hD:D≠0) : Score5Euler.G (supp D) * ((signedP D : Polynomial ℂ) : PowerSeries ℂ)=1 := by
  have hs : ∀ p ∈ supp D, p.Monic ∧ Irreducible p := by
    intro p hp
    have h := (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp hp)
    exact ⟨h.2.1,h.1⟩
  convert Score5Euler.true_euler_inverse (supp D) hs using 2
  change Polynomial.coeToPowerSeries.ringHom (∏ p ∈ supp D, (1-Polynomial.X^p.natDegree)) = _
  simp only [map_prod,map_sub,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

set_option maxHeartbeats 580000 in
theorem count_low (D:K[X]) (hD:D≠0) (B i:ℕ) (hi:i≤B) :
    (cutP D B).coeff i = (Score5DSW.smooth D i : ℂ) := by
  have ht := Score5CutEuler.finite_inverse_mod (supp D) Polynomial.natDegree B (by
    intro p hp
    have h := (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp hp)
    exact Irreducible.natDegree_pos h.1)
  let f : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hd := map_dvd f ht
  change f (_ ^ _) ∣ f (_*_-1) at hd
  rw [map_sub,map_one,map_mul,map_pow] at hd
  have hd' : (PowerSeries.X : PowerSeries ℂ)^(B+1) ∣
      ((cutP D B : Polynomial ℂ):PowerSeries ℂ) * ((signedP D : Polynomial ℂ):PowerSeries ℂ) - 1 := by
    simpa only [f,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,cutP,signedP] using hd
  have hl := Score5CutEuler.true_low_coeff B _ _ _ (phases D hD) hd' i hi
  simpa [f,cutP,signedP,Score5Euler.G,Score5DSW.smooth,Score5Euler.trueSupport D hD,supp]
    using hl

theorem scale_inverse (D:K[X]) (hD:D≠0) (h:ℕ) :
    Score5DSW.undo D h = (signedP D).coeff h / (Fintype.card K : ℂ)^h := by
  let q : ℂ := Fintype.card K
  have hr : PowerSeries.mk (Score5DSW.renorm D) = PowerSeries.rescale q⁻¹ (Score5Euler.G (supp D)) := by
    apply PowerSeries.ext; intro k
    simp [q,Score5Euler.G,PowerSeries.coeff_rescale,Score5DSW.renorm,Score5DSW.smooth,
      Score5Euler.trueSupport D hD,supp,div_eq_mul_inv,mul_comm]
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (Score5DSW.renorm D)) ≠ 0 := by
    simp [PowerSeries.constantCoeff_mk,Score5DSW.renorm,Score5DSW.smooth_zero]
  have hm := congrArg (PowerSeries.rescale q⁻¹) (phases D hD)
  rw [map_mul,map_one,←hr,mul_comm] at hm
  have hv := (PowerSeries.inv_eq_iff_mul_eq_one h0).mpr hm
  rw [Score5DSW.undo,hv, PowerSeries.coeff_rescale,Polynomial.coeff_coe,inv_pow,div_eq_mul_inv,mul_comm]

theorem true_weighted_extraction (D:K[X]) (hD:D≠0) (B i h N:ℕ) (z:ℂ)
    (hz:IsPrimitiveRoot z N) (hi:i≤B) (hP:(cutP D B).natDegree<N)
    (hQ:(signedP D).natDegree<N) (hiN:i<N) (hhN:h<N) :
    (∑ s ∈ range N, ∑ t ∈ range N,
      ((cutP D B).eval (z^s)*((z^i)⁻¹)^s)*((signedP D).eval (z^t)*((z^h)⁻¹)^t)) /
      ((N:ℂ)^2 * (Fintype.card K : ℂ)^(i+h)) = Score5DSW.renorm D i * Score5DSW.undo D h := by
  rw [← div_div,Score5Filter.bi_extract _ _ _ hz hP hQ hiN hhN,count_low D hD B i hi,
    scale_inverse D hD h,Score5DSW.renorm,pow_add,mul_div_mul_comm]
end
end Score5Weighted
end
