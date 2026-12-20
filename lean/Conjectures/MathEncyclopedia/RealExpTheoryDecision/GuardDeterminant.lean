import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- GuardDeterminant.lean
section
noncomputable section
namespace TarskiGuard
open Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def restored (A : Matrix ι ι K) (b : ι → K) (j : ι) (w : K) : Matrix ι ι K :=
  A.updateCol j ((fun i => A i j) + w • b)

def retained (A : Matrix ι ι K) (b : ι → K) (j : ι) (s : Bool) : Matrix ι ι K :=
  if s then A.updateCol j b else A

variable (A : Matrix ι ι K) (b : ι → K) (j : ι) (z y : K) (s : Bool)

theorem det_restored :
    (restored A b j z).det = A.det + z * (A.updateCol j b).det := by
  rw [restored, det_updateCol_add, updateCol_eq_self, det_updateCol_smul]

theorem exists_retained (h : (restored A b j z).det ≠ 0) :
    ∃ s, (retained A b j s).det ≠ 0 := by
  by_cases hA : A.det = 0
  · refine ⟨true, ?_⟩
    change (A.updateCol j b).det ≠ 0
    intro hb
    simp [det_restored, hA, hb] at h
  · exact ⟨false, hA⟩

def withGraph (A : Matrix ι ι K) (b : ι → K) (j : ι) (y : K) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  fromBlocks A (Matrix.of fun i _ => b i)
    (Matrix.of fun _ k => if k = j then -y else 0) 1

theorem det_withGraph :
    (withGraph A b j y).det = (restored A b j y).det := by
  rw [withGraph, det_fromBlocks_one₂₂]
  congr 1
  ext i k
  by_cases hk : k = j
  · simp [hk, Matrix.mul_apply, restored, mul_comm]
  · simp [hk, Matrix.mul_apply, restored]

def augmented (A : Matrix ι ι K) (b : ι → K) (j : ι) (z y : K) (s : Bool)
    (G : Matrix (Fin 2) (ι ⊕ Unit) K) :
    Matrix ((ι ⊕ Unit) ⊕ Fin 2) ((ι ⊕ Unit) ⊕ Fin 2) K :=
  fromBlocks (withGraph A b j y) 0 G
    (diagonal ![(restored A b j z).det, (retained A b j s).det ^ 2])

variable (G : Matrix (Fin 2) (ι ⊕ Unit) K)

theorem det_augmented :
    (augmented A b j z y s G).det =
    (restored A b j y).det * ((restored A b j z).det * (retained A b j s).det ^ 2) := by
  rw [augmented, det_fromBlocks_zero₁₂, det_withGraph, det_diagonal, Fin.prod_univ_two]
  rfl

def keep (j : ι) (s : Bool) (k : ι) : ι ⊕ Unit :=
  if s then if k = j then Sum.inr () else Sum.inl k else Sum.inl k

def omitted (j : ι) (s : Bool) : ι ⊕ Unit := if s then Sum.inl j else Sum.inr ()

omit [Fintype ι] in
theorem keep_injective : Function.Injective (keep j s) := by
  intro i k h
  cases s
  · simpa [keep] using h
  · by_cases hi : i = j <;> by_cases hk : k = j <;> simp_all [keep]

omit [Fintype ι] in
theorem keep_iff (k : ι ⊕ Unit) :
    (∃ i, keep j s i = k) ↔ k ≠ omitted j s := by
  cases s
  · cases k <;> simp [keep, omitted]
  · cases k with
    | inl i =>
      constructor
      · rintro ⟨a, ha⟩
        by_cases h : a = j <;> simp_all [keep, omitted]
      · intro h
        exact ⟨i, by simp_all [keep, omitted]⟩
    | inr u => exact iff_of_true ⟨j, by simp [keep]⟩ (by simp [omitted])

theorem lower_matrix :
    (augmented A b j z y s G).submatrix
        (Sum.map Sum.inl id : ι ⊕ Fin 2 → (ι ⊕ Unit) ⊕ Fin 2) (Sum.map (keep j s) id)
      = fromBlocks (retained A b j s) 0 (G.submatrix id (keep j s))
        (diagonal ![(restored A b j z).det, (retained A b j s).det ^ 2]) := by
  ext i k
  cases i with
  | inr i => cases k <;> rfl
  | inl i =>
    cases k with
    | inr k => rfl
    | inl k =>
      cases s
      · rfl
      · by_cases hk : k = j
        · subst k
          simp [augmented, withGraph, keep, retained]
        · simp [augmented, withGraph, keep, retained, hk]

theorem det_lower :
    ((augmented A b j z y s G).submatrix
        (Sum.map Sum.inl id : ι ⊕ Fin 2 → (ι ⊕ Unit) ⊕ Fin 2) (Sum.map (keep j s) id)).det
      = (restored A b j z).det * (retained A b j s).det ^ 3 := by
  rw [lower_matrix, det_fromBlocks_zero₁₂, det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem guards_iff (D M u v : K) :
    (u * D - 1 = 0 ∧ v * M ^ 2 - 1 = 0) ↔
      D ≠ 0 ∧ M ≠ 0 ∧ u = D⁻¹ ∧ v = (M ^ 2)⁻¹ := by
  simp only [sub_eq_zero]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨right_ne_zero_of_mul_eq_one h, ?_, eq_inv_of_mul_eq_one_left h,
      eq_inv_of_mul_eq_one_left k⟩
    intro hm
    simp [hm] at k
  · rintro ⟨h, k, rfl, rfl⟩
    exact ⟨inv_mul_cancel₀ h, inv_mul_cancel₀ (pow_ne_zero 2 k)⟩

theorem fixed_minor (u v : K)
    (hD : u * (restored A b j z).det - 1 = 0)
    (hM : v * (retained A b j s).det ^ 2 - 1 = 0) :
    ((augmented A b j z y s G).submatrix
        (Sum.map Sum.inl id : ι ⊕ Fin 2 → (ι ⊕ Unit) ⊕ Fin 2) (Sum.map (keep j s) id)).det
      ≠ 0 := by
  obtain ⟨h, k, -⟩ := (guards_iff ..).mp ⟨hD, hM⟩
  rw [det_lower]
  exact mul_ne_zero h (pow_ne_zero 3 k)

theorem positive_on_graph [LinearOrder K] [IsOrderedRing K] (u v : K)
    (hD : u * (restored A b j z).det - 1 = 0)
    (hM : v * (retained A b j s).det ^ 2 - 1 = 0)
    (hg : z - y = 0) :
    0 < (augmented A b j z y s G).det := by
  obtain ⟨h, k, -⟩ := (guards_iff ..).mp ⟨hD, hM⟩
  rw [det_augmented, ← sub_eq_zero.mp hg, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_ne_zero k)

theorem projection (H : K → ι → K) (P : K → Matrix ι ι K) (q : K → ι → K) :
    (∃ z u v : K, H z = 0 ∧ z - y = 0 ∧
      u * (restored (P z) (q z) j z).det - 1 = 0 ∧
      v * (retained (P z) (q z) j s).det ^ 2 - 1 = 0) ↔
    H y = 0 ∧ (restored (P y) (q y) j y).det ≠ 0 ∧
      (retained (P y) (q y) j s).det ≠ 0 := by
  constructor
  · rintro ⟨z, u, v, hz, hy, hg⟩
    obtain rfl := sub_eq_zero.mp hy
    obtain ⟨hd, hm, -⟩ := (guards_iff ..).mp hg
    exact ⟨hz, hd, hm⟩
  · rintro ⟨hy, hd, hm⟩
    exact ⟨y, _, _, hy, sub_self _, (guards_iff ..).mpr ⟨hd, hm, rfl, rfl⟩⟩

theorem projection_any (H : K → ι → K) (P : K → Matrix ι ι K) (q : K → ι → K) :
    (∃ (s : Bool) (z u v : K), H z = 0 ∧ z - y = 0 ∧
      u * (restored (P z) (q z) j z).det - 1 = 0 ∧
      v * (retained (P z) (q z) j s).det ^ 2 - 1 = 0) ↔
    H y = 0 ∧ (restored (P y) (q y) j y).det ≠ 0 := by
  simp_rw [projection]
  constructor
  · rintro ⟨s, hy, hd, -⟩
    exact ⟨hy, hd⟩
  · rintro ⟨hy, hd⟩
    obtain ⟨s, hm⟩ := exists_retained _ _ _ _ hd
    exact ⟨s, hy, hd, hm⟩

theorem positive_last [LinearOrder K] [IsOrderedRing K]
    (u v : K) (hD : u * (restored A b j z).det - 1 = 0)
    (hM : v * (retained A b j s).det ^ 2 - 1 = 0)
    (hg : z - y = 0) (e : ((ι ⊕ Fin 2) ⊕ Unit) ≃ ((ι ⊕ Unit) ⊕ Fin 2)) :
    0 < ((augmented A b j z y s G).submatrix e e).det := by
  rw [det_submatrix_equiv_self]
  exact positive_on_graph A b j z y s G u v hD hM hg

end TarskiGuard
end
end
