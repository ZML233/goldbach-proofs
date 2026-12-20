import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.Jacobsthal.RealAlgebraicFibers

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Probability/HorizontalBoundaryMarks.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection

theorem horizontalLine_ne_zero (z : ℂ) : affineLine 0 z ≠ 0 := by
  intro hz
  have h := congrArg (MvPolynomial.eval ![(0 : ℂ),z+1]) hz
  simp [affineLine] at h

theorem nonlinear_not_dvd_horizontal (Q : MV ℂ) (hdeg : 1 < Q.totalDegree) (z : ℂ) :
    ¬Q ∣ affineLine 0 z := by
  intro hdiv
  have hd := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv (horizontalLine_ne_zero z)
  exact (not_le_of_gt hdeg) (hd.trans (affineLine_degree_le 0 z))

def boundaryAbscissae (Q : MV ℝ) (y : ℝ) : Set ℝ := {x | peval Q x y = 0}

theorem boundary_abscissae_bound (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (y : ℝ) :
    (boundaryAbscissae Q y).Finite ∧ (boundaryAbscissae Q y).ncard ≤ 2*Q.totalDegree := by
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hfin,hcard⟩ := irreducible_abscissa_bound (complexify Q) (affineLine 0 (y : ℂ)) hQ hd
    (nonlinear_not_dvd_horizontal _ hd y)
  have hpre := finite_real_preimage (intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ))) hfin
  have hsub : boundaryAbscissae Q y ⊆
      Complex.ofReal ⁻¹' intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ)) := by
    intro x hx
    refine ⟨((x : ℂ),(y : ℂ)),⟨?_,?_⟩,rfl⟩
    · rw [complexify_eval,← peval_eq_eval_pair]
      change peval Q x y = 0 at hx
      rw [hx,Complex.ofReal_zero]
    · simp [affineLine]
  refine ⟨hpre.1.subset hsub,?_⟩
  calc
    _ ≤ (Complex.ofReal ⁻¹' intersectionAbscissae (complexify Q) (affineLine 0 (y : ℂ))).ncard :=
      ncard_le_ncard hsub hpre.1
    _ ≤ _ := hpre.2
    _ ≤ _ := hcard
    _ ≤ 2*(complexify Q).totalDegree*1 := Nat.mul_le_mul_left _ (affineLine_degree_le 0 y)
    _ = 2*Q.totalDegree := by rw [mul_one,complexify_totalDegree]

end ErdosAlgebraicCurve

end

end Erdos970

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Probability/RealExceptionalMarks.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection

noncomputable def realExceptionalAbscissae (Q : MV ℝ) : Set ℝ :=
  Complex.ofReal ⁻¹' exceptionalAbscissae (complexify Q)

theorem mem_realExceptionalAbscissae (Q : MV ℝ) (x y : ℝ) (hzero : peval Q x y = 0)
    (hbad : peval (partialX Q) x y = 0 ∨ peval (partialY Q) x y = 0 ∨
      peval (inflectionPolynomial Q) x y = 0) : x ∈ realExceptionalAbscissae Q := by
  have hc : complexPoint (x,y) ∈ exceptionalPoints (complexify Q) := by
    rcases hbad with hx | hy | hi
    · apply Or.inl
      apply (real_critical_iff Q (x,y)).mpr
      change MvPolynomial.eval ![x,y] Q = 0 ∧
        (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
         MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
      simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inl hx)
    · apply Or.inl
      apply (real_critical_iff Q (x,y)).mpr
      change MvPolynomial.eval ![x,y] Q = 0 ∧
        (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
         MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
      simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inr hy)
    · apply Or.inr
      change MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (complexify Q) = 0 ∧
        MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (inflection (complexify Q)) = 0
      constructor
      · rw [complexify_eval,← peval_eq_eval_pair,hzero,Complex.ofReal_zero]
      · rw [← complexify_inflection,complexify_eval,← peval_eq_eval_pair,hi,Complex.ofReal_zero]
  exact ⟨complexPoint (x,y),hc,rfl⟩

theorem divisible_critical_marks (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hdiv : complexify Q ∣ inflection (complexify Q)) :
    ∃ B : Finset ℝ, B.card ≤ 4*Q.totalDegree^2 ∧ ∀ x ∉ B, ∀ y : ℝ, peval Q x y ≠ 0 := by
  classical
  obtain ⟨hf,hc⟩ := real_critical_abscissae_bound Q hQ hdeg
  refine ⟨hf.toFinset,?_,?_⟩
  · rwa [← ncard_eq_toFinset_card _ hf]
  · intro x hx y hzero
    apply hx
    apply hf.mem_toFinset.mpr
    refine ⟨(x,y),?_,rfl⟩
    have hgrad := divisible_inflection_gradient_zero Q hQ hdeg hdiv x y hzero
    change MvPolynomial.eval ![x,y] Q = 0 ∧
      (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 Q) = 0 ∨
       MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 Q) = 0)
    simpa only [← peval_eq_eval_pair,partialX,partialY] using And.intro hzero (Or.inl hgrad.1)

theorem nondivisible_exceptional_marks (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (hnd : ¬complexify Q ∣ inflection (complexify Q)) :
    ∃ B : Finset ℝ, B.card ≤ 10*Q.totalDegree^2 ∧
      ∀ x ∉ B, ∀ y : ℝ, peval Q x y = 0 →
        peval (partialX Q) x y ≠ 0 ∧ peval (partialY Q) x y ≠ 0 ∧
          peval (inflectionPolynomial Q) x y ≠ 0 := by
  classical
  have hd : 1 < (complexify Q).totalDegree := by rwa [complexify_totalDegree]
  obtain ⟨hc,hcard⟩ := exceptional_abscissae_bound (complexify Q) hQ hd hnd
  obtain ⟨hf,hpre⟩ := finite_real_preimage (exceptionalAbscissae (complexify Q)) hc
  change (realExceptionalAbscissae Q).Finite at hf
  refine ⟨hf.toFinset,?_,?_⟩
  · rw [← ncard_eq_toFinset_card _ hf]
    exact hpre.trans (by simpa only [complexify_totalDegree] using hcard)
  · intro x hx y hz
    have hn : x ∉ realExceptionalAbscissae Q := fun h => hx (hf.mem_toFinset.mpr h)
    refine ⟨?_,?_,?_⟩
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inl h))
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inr (Or.inl h)))
    · exact fun h => hn (mem_realExceptionalAbscissae Q x y hz (Or.inr (Or.inr h)))

theorem exists_bad_abscissae (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) :
    ∃ B : Finset ℝ, B.card ≤ 10*Q.totalDegree^2 ∧
      ∀ x ∉ B, ∀ y : ℝ, peval Q x y = 0 →
        peval (partialX Q) x y ≠ 0 ∧ peval (partialY Q) x y ≠ 0 ∧
          peval (inflectionPolynomial Q) x y ≠ 0 := by
  by_cases hdiv : complexify Q ∣ inflection (complexify Q)
  · obtain ⟨B,hB,hzero⟩ := divisible_critical_marks Q hQ hdeg hdiv
    exact ⟨B,hB.trans (Nat.mul_le_mul_right _ (by omega)),
      fun x hx y hy => (hzero x hx y hy).elim⟩
  · exact nondivisible_exceptional_marks Q hQ hdeg hdiv

end ErdosAlgebraicCurve

end

end Erdos970

end OAI

end
