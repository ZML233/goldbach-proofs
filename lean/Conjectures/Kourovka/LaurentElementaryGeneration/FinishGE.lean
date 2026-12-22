import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section

namespace LaurentSteps.Finish

open Matrix

abbrev R := LaurentPolynomial ℤ
abbrev SL := SpecialLinearGroup (Fin 2) R

def transvections : Set SL :=
  {M | ∃ i j : Fin 2, i ≠ j ∧ ∃ c : R, (M : Mat R) = Matrix.transvection i j c}

/-- The underlying matrix of an element of the requested subgroup. -/
def Elementary (A : Mat R) : Prop :=
  ∃ g : SL, g ∈ Subgroup.closure transvections ∧ (g : Mat R) = A

theorem elementary_one : Elementary 1 := ⟨1, Subgroup.one_mem _, rfl⟩

theorem Elementary.mul {A B : Mat R} (hA : Elementary A) (hB : Elementary B) :
    Elementary (A * B) := by
  obtain ⟨g, hg, rfl⟩ := hA
  obtain ⟨k, hk, rfl⟩ := hB
  exact ⟨g * k, Subgroup.mul_mem _ hg hk, rfl⟩

theorem elementary_trans {i j : Fin 2} (hij : i ≠ j) (x : R) :
    Elementary (Matrix.transvection i j x) :=
  ⟨SpecialLinearGroup.transvection hij x,
    Subgroup.subset_closure ⟨i, j, hij, x, rfl⟩, rfl⟩

def dmat {K : Type} [CommRing K] (x : K) : Mat K := !![x, 0; 0, 1]

theorem dmat_one {K : Type} [CommRing K] : dmat (1 : K) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dmat]

theorem dmat_mul {K : Type} [CommRing K] (a b : K) :
    dmat a * dmat b = dmat (a * b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dmat, Matrix.mul_apply, Fin.sum_univ_two]

theorem dmat_det {K : Type} [CommRing K] (x : K) : (dmat x).det = x := by
  simp [dmat, Matrix.det_fin_two_of]

theorem map_dmat {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (x : K) :
    (dmat x).map f = dmat (f x) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dmat]

/-- Allow the determinant correction to be split arbitrarily between the two ends.
This avoids a separate normality argument for the elementary subgroup. -/
def Correctable (A : Mat R) : Prop :=
  ∀ a b : R, a * A.det * b = 1 → Elementary (dmat a * A * dmat b)

theorem Correctable.mul {A B : Mat R} (hA : Correctable A) (hB : Correctable B) :
    Correctable (A * B) := by
  intro a b h
  rw [Matrix.det_mul] at h
  have ha : a * A.det * (B.det * b) = 1 := by simpa only [mul_assoc] using h
  have hb : a * A.det * B.det * b = 1 := by simpa only [mul_assoc] using h
  have hc : B.det * b * (a * A.det) = 1 := by rw [mul_comm, ha]
  have hmid : dmat (B.det * b) * dmat (a * A.det) = 1 := by
    rw [dmat_mul, hc, dmat_one]
  have hprod := (hA a _ ha).mul (hB _ b hb)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (dmat a * A), hmid, mul_one] at hprod
  simpa only [mul_assoc] using hprod

theorem correctable_dmat (x : R) : Correctable (dmat x) := by
  intro a b h
  rw [dmat_det] at h
  rw [dmat_mul, dmat_mul, h, dmat_one]
  exact elementary_one

theorem correctable_one : Correctable (1 : Mat R) := by
  simpa only [dmat_one] using correctable_dmat 1

theorem correctable_upper (x : R) : Correctable !![1, x; 0, 1] := by
  intro a b h
  have hab : a * b = 1 := by simpa [Matrix.det_fin_two_of] using h
  have heq : dmat a * !![1, x; 0, 1] * dmat b =
      Matrix.transvection 0 1 (a * x) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, hab]
  rw [heq]
  exact elementary_trans zero_ne_one _

theorem correctable_lower (x : R) : Correctable !![1, 0; x, 1] := by
  intro a b h
  have hab : a * b = 1 := by simpa [Matrix.det_fin_two_of] using h
  have heq : dmat a * !![1, 0; x, 1] * dmat b =
      Matrix.transvection 1 0 (x * b) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, hab]
  rw [heq]
  exact elementary_trans one_ne_zero _

theorem correctable_S : Correctable !![0, -1; 1, 0] := by
  have heq : (!![0, -1; 1, 0] : Mat R) =
      !![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact ((correctable_upper _).mul (correctable_lower _)).mul (correctable_upper _)

theorem Correctable.of_det_one {A : Mat R} (h : Correctable A) (hd : A.det = 1) :
    Elementary A := by
  simpa only [dmat_one, one_mul, mul_one] using h 1 1 (by simp [hd])

end LaurentSteps.Finish
