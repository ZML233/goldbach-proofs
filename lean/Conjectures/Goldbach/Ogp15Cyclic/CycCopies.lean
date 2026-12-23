import Conjectures.Goldbach.Ogp15Cyclic.CycLattice

noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

namespace Copies
variable {j : Matrix κ κ ℝ} {J J' : Matrix I I ℝ}

omit [DecidableEq κ] in
theorem isogeny (h : Copies j J) {u : Matrix I I ℤ}
    (hu : IsComplexTorusHom J J' u) (hd : u.det ≠ 0) : Copies j J' := by
  intro z hz
  have eq : u.adjugate * z * u = 0 := by
    apply h
    intro a b ha hb
    simpa only [Matrix.mul_assoc] using hz _ _ (hu.mul ha) (hb.mul (hu.adjugate hd))
  have h₁ := congrArg (fun t => (u * t) * u.adjugate) eq
  simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul] at h₁
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h₁
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h₁).resolve_left hd)).resolve_left hd

def east (κ : Type) [DecidableEq κ] : Matrix (κ ⊕ κ) κ ℤ := fromRows 1 0
def west (κ : Type) [DecidableEq κ] : Matrix κ (κ ⊕ κ) ℤ := fromCols 1 0
def north (κ : Type) [DecidableEq κ] : Matrix (κ ⊕ κ) κ ℤ := fromRows 0 1
def south (κ : Type) [DecidableEq κ] : Matrix κ (κ ⊕ κ) ℤ := fromCols 0 1

theorem east_hom (j j' : Matrix κ κ ℝ) :
    IsComplexTorusHom j (fromBlocks j 0 0 j') (east κ) := by
  simp [IsComplexTorusHom, east, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul]

theorem north_hom (j j' : Matrix κ κ ℝ) :
    IsComplexTorusHom j' (fromBlocks j 0 0 j') (north κ) := by
  simp [IsComplexTorusHom, north, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul]

theorem west_hom (j j' : Matrix κ κ ℝ) :
    IsComplexTorusHom (fromBlocks j 0 0 j') j (west κ) := by
  simp [IsComplexTorusHom, west, fromCols_map, fromCols_mul_fromBlocks, mul_fromCols]

theorem south_hom (j j' : Matrix κ κ ℝ) :
    IsComplexTorusHom (fromBlocks j 0 0 j') j' (south κ) := by
  simp [IsComplexTorusHom, south, fromCols_map, fromCols_mul_fromBlocks, mul_fromCols]

theorem double (j : Matrix κ κ ℝ) : Copies j (fromBlocks j 0 0 j) := by
  intro z hz
  have he := east_hom j j
  have hw := west_hom j j
  have hn := north_hom j j
  have hs := south_hom j j
  have one : east κ * west κ + north κ * south κ = 1 := by
    unfold east west north south
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
    simp [fromBlocks_one]
  have elim (a) (ha : IsComplexTorusHom j (fromBlocks j 0 0 j) a) : z * a = 0 := by
    calc
      _ = (east κ * west κ + north κ * south κ) * z * a := by rw [one, Matrix.one_mul]
      _ = 0 := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (east κ) (west κ) z,
          Matrix.mul_assoc (north κ) (south κ) z,
          Matrix.mul_assoc (east κ), Matrix.mul_assoc (north κ), hz _ _ ha hw, hz _ _ ha hs,
          Matrix.mul_zero, Matrix.mul_zero, add_zero]
  calc
    z = z * (east κ * west κ + north κ * south κ) := by rw [one, Matrix.mul_one]
    _ = 0 := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc z,
                    elim _ he, elim _ hn, Matrix.zero_mul, Matrix.zero_mul, add_zero]

omit [DecidableEq κ] in
theorem eight (h : Copies j J) : Copies j (zarhinBlocks J J) := by
  intro z hz
  let E := Equiv.sumProdDistrib (Fin 4) (Fin 4) I
  have corners (r t : Fin 4 ⊕ Fin 4) :
      (zarhinInclusion I r)ᵀ * z * zarhinInclusion I t = 0 := by
    have left : IsComplexTorusHom J (zarhinBlocks J J) (zarhinInclusion I t) :=
      zarhinBlocks_mul_zarhinInclusion J t
    have right : IsComplexTorusHom (zarhinBlocks J J) J (zarhinInclusion I r)ᵀ := by
      simpa using isComplexTorusHom_transpose_zarhinInclusion J J r
    apply h
    intro a b ha hb
    simpa only [Matrix.mul_assoc] using hz _ _ (left.mul ha) (hb.mul right)
  apply Matrix.ext
  intro i k
  obtain ⟨⟨r, a⟩, rfl⟩ := E.surjective i
  obtain ⟨⟨t, b⟩, rfl⟩ := E.surjective k
  have hrt := corners r t
  unfold zarhinInclusion at hrt
  rw [transpose_submatrix, transpose_one] at hrt
  erw [one_submatrix_mul _ (Equiv.refl _) z,
    mul_submatrix_one (Equiv.refl _)] at hrt
  exact congrArg (fun M => M a b) hrt

omit [DecidableEq κ] in
theorem zarhin (h : Copies j J) {E} (Z : ZarhinModel J E) :
    Copies j Z.periodMatrix.complexStructure :=
  h.eight.isogeny Z.isComplexTorusHom_isogeny Z.det_isogeny_ne_zero

end Copies
end Cyc
