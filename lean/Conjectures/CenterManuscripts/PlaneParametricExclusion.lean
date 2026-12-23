import Mathlib

/-!
Task L-center-manuscripts-plane-parametric-exclusion.
Source of the statement: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
Rationals, Section 2. The route follows the hint of the task: embed the rational function
field in the function field of one smooth elliptic curve through the x coordinate, and
reflect algebraicity along this injective map. Proof written for this task.
-/

namespace PlaneParametricExclusionAux

open Polynomial

/-- The curve y^2 = x^3 - x over the algebraic closure of the rationals. -/
noncomputable def E0 : WeierstrassCurve (AlgebraicClosure ℚ) := ⟨0, 0, 0, -1, 0⟩

theorem E0_elliptic : E0.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have h : E0.Δ = 64 := by
    simp only [E0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [h]
  norm_num

/-- The polynomial ring in x inside the function field of the curve. -/
noncomputable def g0 : Polynomial (AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ]
    E0.toAffine.FunctionField :=
  (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) E0.toAffine.CoordinateRing
    E0.toAffine.FunctionField).comp
    (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (Polynomial (AlgebraicClosure ℚ))
      E0.toAffine.CoordinateRing)

theorem g0_injective : Function.Injective g0 := by
  intro p q hpq
  have h1 : algebraMap E0.toAffine.CoordinateRing E0.toAffine.FunctionField
      (algebraMap (Polynomial (AlgebraicClosure ℚ)) E0.toAffine.CoordinateRing p) =
      algebraMap E0.toAffine.CoordinateRing E0.toAffine.FunctionField
      (algebraMap (Polynomial (AlgebraicClosure ℚ)) E0.toAffine.CoordinateRing q) := hpq
  have h2 := IsFractionRing.injective E0.toAffine.CoordinateRing E0.toAffine.FunctionField h1
  exact FaithfulSMul.algebraMap_injective (Polynomial (AlgebraicClosure ℚ))
    E0.toAffine.CoordinateRing h2

/-- The rational function field inside the function field of the curve. -/
noncomputable def phi : RatFunc (AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ]
    E0.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom g0_injective

theorem main (p : MvPolynomial (Fin 2) ℤ)
    (hpar : ∃ x y : RatFunc (AlgebraicClosure ℚ), MvPolynomial.aeval ![x, y] p = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y))
    (hhigh : ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic],
      ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x, y] p = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y) : False := by
  obtain ⟨x, y, hxy, hna⟩ := hpar
  have hell := E0_elliptic
  have hinj : Function.Injective phi := phi.toRingHom.injective
  have hz : MvPolynomial.aeval ![phi x, phi y] p = 0 := by
    have h1 := MvPolynomial.map_aeval ![x, y]
      (phi : RatFunc (AlgebraicClosure ℚ) →+* E0.toAffine.FunctionField) p
    rw [hxy, map_zero] at h1
    have h2 : (fun i => (phi : RatFunc (AlgebraicClosure ℚ) →+* E0.toAffine.FunctionField)
        (![x, y] i)) = ![phi x, phi y] := by
      funext i
      fin_cases i <;> rfl
    have h3 : ((phi : RatFunc (AlgebraicClosure ℚ) →+* E0.toAffine.FunctionField).comp
        (algebraMap ℤ (RatFunc (AlgebraicClosure ℚ)))) =
        algebraMap ℤ E0.toAffine.FunctionField := Subsingleton.elim _ _
    rw [h3, h2] at h1
    have h4 : MvPolynomial.aeval ![phi x, phi y] p =
        MvPolynomial.eval₂Hom (algebraMap ℤ E0.toAffine.FunctionField) ![phi x, phi y] p := rfl
    rw [h4, ← h1]
  obtain ⟨hx, hy⟩ := hhigh E0 (phi x) (phi y) hz
  exact hna ⟨(isAlgebraic_algHom_iff phi hinj).mp hx, (isAlgebraic_algHom_iff phi hinj).mp hy⟩

end PlaneParametricExclusionAux

theorem Conjectures.CenterManuscripts.PlaneParametricExclusion : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; ∀ l, par l → ¬ high l) := by
  intro poly Z K par high l hpar hhigh
  exact PlaneParametricExclusionAux.main (poly l) hpar hhigh.2
