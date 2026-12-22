import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- WeakUnits
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]




theorem residue_numerator (ψ : K→ℂ) (c D U Z : Polynomial K)
    (hc : c ≠ 0) (hD : IsCoprime D c) (h : c ∣ D*U-Z) :
    let s := (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)
    (∑ w ∈ s, Mi.E ψ c (w*U)) = ∑ w ∈ s, Mi.E ψ c (w*Z) := by
  classical
  obtain ⟨B,W,hBW⟩ := hD
  have hB : IsCoprime B c := ⟨D,W,by simpa [mul_comm] using hBW⟩
  have hD' : IsCoprime D c := ⟨B,W,hBW⟩
  have e : c ∣ B*D-1 := Seat6ReducedResidue.div_bezout B D W c hBW
  have hr (t : Polynomial K) : IsCoprime (t % c) c ↔ IsCoprime t c := by
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    simp
  have mem (v w : Polynomial K) (hv : IsCoprime v c)
      (hw : w ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)) :
      (v*w) % c ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c) := by
    apply mem_filter.mpr
    exact ⟨Mi.memV.mpr (by rw [←degree_eq_natDegree hc];exact degree_mod_lt _ hc),
      (hr _).mpr (hv.mul_left (mem_filter.mp hw).2)⟩
  have deg (w : Polynomial K) (hw : w ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)) :
      w.degree < c.degree := by
    rw [degree_eq_natDegree hc];exact Mi.memV.mp (mem_filter.mp hw).1
  dsimp only
  symm
  refine sum_bij' (fun w _ => (D*w) % c) (fun w _ => (B*w) % c)
    (fun w hw => mem D w hD' hw) (fun w hw => mem B w hB hw)
    (fun w hw => Seat6ReducedResidue.mul_rem_cancel B D w c hc (deg _ hw) e)
    (fun w hw => Seat6ReducedResidue.mul_rem_cancel D B w c hc (deg _ hw) (mul_comm B D ▸ e)) ?_
  intro w _
  unfold Mi.E
  have h1 : ((D*w) % c*U) % c=((D*w)*U) % c := by
    symm; apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_left (Seat6ReducedResidue.remainder_diff (D*w) c) U using 1 <;> ring
  rw [h1]
  have h2 : ((D*w)*U) % c=(w*Z) % c := by
    apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_right h w using 1 <;> ring
  rw [h2]

end DSWWeak
end
end
