import Conjectures.Goldbach.Ogp16DarmonImage.ColumnBound
import Conjectures.Goldbach.Ogp16DarmonImage.ImageInput

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {L : Type} [Field L] [NumberField L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {p : ℕ} [Fact p.Prime]
open scoped MatrixGroups
variable {k : Type} [Field k] [CharP k p] {π : RingOfIntegers L →+* k}
variable {Γ : Type} [Group Γ]
open CategoryTheory AlgebraicGeometry AbelianVariety
variable {A : AbelianVariety K}
variable {e : R ≃+* RM.End A.periodMap.complexStructure}
variable {f : R → (A.toOver ⟶ A.toOver)}

omit [NumberField K] in
theorem torsion_acts {n : ℕ} [NeZero n] {F : A.toOver ⟶ A.toOver}
    {z : RM.PeriodRing A} (act : RM.Acts A F z) (a : A.PeriodIndex → ℤ) :
    A.torsionPoint n (z.val *ᵥ a) =
      Additive.ofMul (Additive.toMul (A.torsionPoint n a) ≫ F) := by
  simpa only [map_intCast_mulVec_div] using! act (fun i => (a i : ℝ) / n)

omit [NumberField K] in
theorem commutes_acts {F : A.toOver ⟶ A.toOver} {z : RM.PeriodRing A}
    (act : RM.Acts A F z) (σ : Gal(ℂ/K)) :
    Commute (A.tateRepresentation σ) (z.val.map (Int.cast : ℤ → ProfiniteInt)) := by
  apply mul_eq_mul_iff_forall_mulVecModEq.mpr
  intro n _ a a' lift
  rw [← AbelianVariety.smul_torsionPoint_eq_iff] at lift ⊢
  rw [torsion_acts act, torsion_acts act, ← lift]
  rfl

omit [NumberField K] [NumberField L] in
theorem commutes_red (act : ∀ r, RM.Acts A (f r) (e r)) (σ : Gal(ℂ/K)) (a : R) :
    Commute (rho p A σ) (redMat p e a) := by
  have eq := congrArg (reduce p).mapMatrix (commutes_acts (act a) σ).eq
  rw [map_mul, map_mul] at eq
  have red : (reduce p).mapMatrix ((e a).val.map (Int.cast : ℤ → ProfiniteInt)) =
      redMat p e a := by
    ext i l
    simp [redMat]
  rw [red] at eq
  exact eq

omit [NumberField K] [NumberField L] [CharP k p] [Fact p.Prime] in
theorem killed_by_p
    (act : ∀ r, RM.Acts A (f r) (e r)) (π : RingOfIntegers L →+* k)
    (hp : (p : k) = 0) (x : A.points (algebraMap K ℂ))
    (hx : ∀ r : R, π r.val = 0 →
      Additive.ofMul (Additive.toMul x ≫ f r) = (0 : A.points (algebraMap K ℂ))) :
    p • x = 0 := by
  obtain ⟨y,rfl⟩ := A.expRealCoord_surjective x
  have zero := hx p (by simpa using hp)
  rw [← act p y] at zero
  have mat : (e p).val = (p : Matrix A.PeriodIndex A.PeriodIndex ℤ) := by
    rw [map_natCast]
    rfl
  rw [mat] at zero
  rw [← map_nsmul, nsmul_eq_mul]
  simpa [Matrix.map_natCast, Nat.cast_smul_eq_nsmul] using! zero

end Large
end
