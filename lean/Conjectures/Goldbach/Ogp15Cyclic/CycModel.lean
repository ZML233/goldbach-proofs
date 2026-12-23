import Conjectures.Goldbach.Ogp15Cyclic.CycCopies

noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

open Copies

namespace LatticeTest
variable {j j' : Matrix κ κ ℝ} {J : Matrix I I ℝ} {v : κ → ℤ} {n : ℕ}

theorem we : west κ * east κ = 1 := by
  simp [west, east, fromCols_mul_fromRows]

theorem sn : south κ * north κ = 1 := by
  simp [south, north, fromCols_mul_fromRows]

def pair {δ : Matrix κ κ ℤ} (hδ : IsComplexTorusHom j' j δ)
    (hit : ∃ x, δ *ᵥ x = v) (small : ∀ x, ∃ k : ℤ, ∃ y, δ *ᵥ x = k • v + n • y) :
    LatticeTest j (fromBlocks j 0 0 j') n v where
  a := east κ
  b := west κ
  p := east κ * δ * south κ
  ha := east_hom _ _
  hb := west_hom _ _
  hp := ((east_hom _ _).mul hδ).mul (south_hom _ _)
  split := we
  lands := by
    rw [Matrix.mul_assoc _ (west κ), ← Matrix.mul_assoc (west κ),
      ← Matrix.mul_assoc (west κ), we, Matrix.one_mul, ← Matrix.mul_assoc]
  reach := by
    obtain ⟨x, hx⟩ := hit
    refine ⟨north κ *ᵥ x, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, sn, Matrix.mul_one, ← mulVec_mulVec, hx]
  small := by
    intro x
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, we, Matrix.one_mul,
      ← mulVec_mulVec]
    exact small _

def zarhin (T : LatticeTest j J n v) {E} (Z : ZarhinModel J E) :
    LatticeTest j Z.periodMatrix.complexStructure n v where
  a := Z.incl * T.a
  b := T.b * Z.proj
  p := Z.incl * T.p * Z.proj
  ha := Z.isComplexTorusHom_incl.mul T.ha
  hb := T.hb.mul Z.isComplexTorusHom_proj
  hp := (Z.isComplexTorusHom_incl.mul T.hp).mul Z.isComplexTorusHom_proj
  split := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z.proj, Z.proj_mul_incl, Matrix.one_mul, T.split]
  lands := by
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Z.proj Z.incl,
      Z.proj_mul_incl, Matrix.mul_one]
    rw [Matrix.mul_assoc Z.incl T.a T.b, Matrix.mul_assoc Z.incl _ T.p, T.lands]
  reach := by
    obtain ⟨u, hu⟩ := T.reach
    refine ⟨Z.incl *ᵥ u, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, Z.proj_mul_incl, Matrix.mul_one, ← mulVec_mulVec,
      hu, mulVec_mulVec]
  small := by
    intro x
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc T.b,
      Z.proj_mul_incl, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec]
    exact T.small _

end LatticeTest
end Cyc
