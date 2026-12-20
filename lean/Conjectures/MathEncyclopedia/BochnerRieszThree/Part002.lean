import Mathlib

noncomputable section WrapFile0284
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev Q := Quaternion ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gradientMap {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianMap {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def outer {m : Type*} (g : m → Q) : Matrix m m Q :=
  fun a b => g a * star (g b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Q) = ∑ i ∈ t, (f i : Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Quaternion.coe_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourSlots : Fin 4 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def threeSlots : Fin 3 → Q := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourSlots_orthonormal (α β : Fin 4) :
    (fourSlots α * star (fourSlots β)).re = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> norm_num [fourSlots, Quaternion.re_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem threeSlots_orthonormal (α β : Fin 3) :
    (threeSlots α * star (threeSlots β)).re = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> norm_num [threeSlots, Quaternion.re_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_threeSlots {m : Type*} (ξ : m × Fin 3 → ℝ) (a : m) :
    gradientMap threeSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), 0⟩ := by
  ext <;> simp [gradientMap, threeSlots, Fin.sum_univ_three]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_fourSlots {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    gradientMap fourSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  ext <;> simp [gradientMap, fourSlots, Fin.sum_univ_four]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_threeSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) threeSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_threeSlots, gradientMap_threeSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_fourSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) fourSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_fourSlots, gradientMap_fourSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_diagonal_re {m s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (a : m) :
    (hessianMap e H a a).re = ∑ α, H (a, α) (a, α) := by
  simp only [hessianMap, re_sum, Quaternion.re_smul, smul_eq_mul, he]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_eq_zero_iff {m : Type*} (g : m → Q) : outer g = 0 ↔ g = 0 := by
  constructor
  · intro h
    funext a
    have ha : g a * star (g a) = 0 := congrFun (congrFun h a) a
    rcases mul_eq_zero.mp ha with hg | hg
    · exact hg
    · simpa using congrArg star hg
  · rintro rfl
    apply Matrix.ext
    intro a b
    simp [outer]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_isHermitian {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (hessianMap e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, hessianMap, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_trace {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    Matrix.trace (hessianMap e H) = ((Matrix.trace H : ℝ) : Q) := by
  have hd (a : m) : hessianMap e H a a =
      ((∑ α, H (a, α) (a, α) : ℝ) : Q) := by
    have hh := (hessianMap_isHermitian e H hH).apply a a
    rw [Quaternion.star_eq_self] at hh
    rw [hh, hessianMap_diagonal_re e he]
  simp only [Matrix.trace, Matrix.diag, hd, Fintype.sum_prod_type]
  rw [coe_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_rankOne {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) :
    hessianMap e (fun a b => ξ a * ξ b) = outer (gradientMap e ξ) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, outer, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_rankOne_threeSlots_ne_zero {m : Type*}
    (ξ : m × Fin 3 → ℝ) (hξ : ξ ≠ 0) :
    hessianMap threeSlots (fun a b => ξ a * ξ b) ≠ 0 := by
  intro h
  rw [hessianMap_rankOne, outer_eq_zero_iff] at h
  apply hξ
  apply gradientMap_threeSlots_injective
  rw [h]
  funext a
  simp [gradientMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_rankOne_fourSlots_ne_zero {m : Type*}
    (ξ : m × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    hessianMap fourSlots (fun a b => ξ a * ξ b) ≠ 0 := by
  intro h
  rw [hessianMap_rankOne, outer_eq_zero_iff] at h
  apply hξ
  apply gradientMap_fourSlots_injective
  rw [h]
  funext a
  simp [gradientMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_tensor {m s : Type*} [Fintype s] (e : s → Q)
    (ξ η : m × s → ℝ) :
    hessianMap e (Matrix.of (fun a b => ξ a * η b)) =
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, Matrix.of_apply, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_add {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    hessianMap e (A + B) = hessianMap e A + hessianMap e B := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, add_smul, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_smul {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    hessianMap e (c • A) = c • hessianMap e A := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, Finset.smul_sum, mul_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_product_algebra {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) (u v : ℝ) (ξ η : m × s → ℝ) :
    hessianMap e (u • B + v • A + Matrix.of (fun a b => ξ a * η b) +
      Matrix.of (fun a b => η a * ξ b)) =
      u • hessianMap e B + v • hessianMap e A +
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) +
      Matrix.of (fun a b => gradientMap e η a * star (gradientMap e ξ b)) := by
  rw [hessianMap_add, hessianMap_add, hessianMap_add,
    hessianMap_smul, hessianMap_smul, hessianMap_tensor, hessianMap_tensor]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_mulVec {m : Type*} [Fintype m] (g x : m → Q) (a : m) :
    (outer g *ᵥ x) a = g a * ∑ b, star (g b) * x b := by
  simp [Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_quadratic {m : Type*} [Fintype m] (g x : m → Q) :
    ∑ a, star (x a) * (outer g *ᵥ x) a =
      star (∑ a, star (g a) * x a) * (∑ a, star (g a) * x a) := by
  simp only [outer_mulVec, star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_quadratic_nonneg {m : Type*} [Fintype m] (g x : m → Q) :
    0 ≤ (∑ a, star (x a) * (outer g *ᵥ x) a).re := by
  rw [outer_quadratic]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  nlinarith [sq_nonneg (∑ a, star (g a) * x a).re,
    sq_nonneg (∑ a, star (g a) * x a).imI,
    sq_nonneg (∑ a, star (g a) * x a).imJ,
    sq_nonneg (∑ a, star (g a) * x a).imK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_image_tangent {m : Type*} [Fintype m] (ℓ g x : m → Q)
    (h : ∑ a, ℓ a * g a = 0) :
    ∑ a, ℓ a * (outer g *ᵥ x) a = 0 := by
  simp only [outer_mulVec, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realCoefficients {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realCoefficients_isSymm {m s : Type*} (e : s → Q) (A : Matrix m m Q)
    (hA : A.IsHermitian) : (realCoefficients e A).IsSymm := by
  apply Matrix.ext
  intro a b
  change (star (e b.2) * A b.1 a.1 * e a.2).re =
    (star (e a.2) * A a.1 b.1 * e b.2).re
  rw [← Quaternion.re_star (star (e a.2) * A a.1 b.1 * e b.2)]
  simp only [star_mul, star_star, hA.apply b.1 a.1, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def strongDivergence {m s : Type*} [Fintype m] [Fintype s] (e : s → Q)
    (dA : m × s → Matrix m m Q) (b : m) : Q :=
  ∑ a, ∑ α, star (e α) * dA (a, α) a b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl

end
end OAI.Analysis.Calculus.Quaternion
end WrapFile0284

noncomputable section WrapFile0285
namespace OAI.Analysis.Calculus.Current

open scoped Matrix

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev Index (d : ℕ) := Option (Option (Fin d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseRow {d : ℕ} (w : Fin d → ℂ) : Index d → ℂ
  | none => -(∑ i, w i * w i) / 2
  | some none => 1
  | some (some i) => w i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tangentVector {d : ℕ} (v W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -(∑ i, W i * v i) / 2
  | some (some i) => (v i + W i) / 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phase_polarization {d : ℕ} (w W v : Fin d → ℂ) :
    ∑ a, phaseRow w a * tangentVector v W a =
      -(∑ i, (w i - W i) * (w i - v i)) / 2 := by
  simp only [Fintype.sum_option, phaseRow, tangentVector, mul_one, one_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv,
    mul_add, add_mul, Finset.sum_add_distrib]
  simp_rw [show ∀ i, W i * w i = w i * W i from fun i => mul_comm _ _]
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phase_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow v a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem background_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow W a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem superposition_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → ℂ) :
    ∑ a, phaseRow W a * (∑ j, tangentVector (v j) W a * amplitude j) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, background_tangent, zero_mul]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexK : ℂ →+* Quaternion ℝ where
  toFun z := ⟨z.re, 0, 0, z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexK_star (z : ℂ) : star (complexK z) = complexK (star z) := by
  ext <;> simp [complexK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem qi_complexK (z : ℂ) : qi * complexK z = complexK (star z) * qi := by
  ext <;> simp [complexK, qi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingUnit_square (e : ℂ) (he : Complex.normSq e = 1) :
    (complexK e * qi) ^ 2 = -1 := by
  simp only [Complex.normSq_apply] at he
  ext <;> simp [complexK, qi, pow_two] <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingEmbedding_mul (e : ℂ) (he : Complex.normSq e = 1) (z w : ℂ) :
    ((z.re : Quaternion ℝ) + (complexK e * qi) * (z.im : Quaternion ℝ)) *
      ((w.re : Quaternion ℝ) + (complexK e * qi) * (w.im : Quaternion ℝ)) =
    (((z * w).re : Quaternion ℝ) +
      (complexK e * qi) * ((z * w).im : Quaternion ℝ)) := by
  simp only [Complex.normSq_apply] at he
  have hp := congrArg (fun t : ℝ => t * z.im * w.im) he
  ext <;> simp [complexK, qi] <;> nlinarith [hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paired_current_expansion (a b c d e : ℂ) (f g : ℝ) :
    complexK a * ((f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK d) +
    complexK c * ((f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK b) =
    complexK ((a * star d + c * star b) * (f : ℂ)) +
      complexK ((a * d - c * b) * (g : ℂ) * e) * qi := by
  ext <;> simp [complexK, qi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ)
    (amplitude : ι → Quaternion ℝ) : Index d → Quaternion ℝ :=
  fun a => ∑ j, complexK (tangentVector (v j) W a) * star (amplitude j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentColumn_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * currentColumn W v amplitude a = 0 := by
  simp only [currentColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
    background_tangent, map_zero, zero_mul, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def currentMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.outer (currentColumn W v amplitude)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentMatrix_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    (currentMatrix W v amplitude).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.outer_isHermitian _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentMatrix_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (x a) * (currentMatrix W v amplitude *ᵥ x) a).re :=
  OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentMatrix_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * (currentMatrix W v amplitude *ᵥ x) a = 0 :=
  OAI.Analysis.Calculus.Quaternion.outer_image_tangent _ _ _ (currentColumn_tangent W v amplitude)

end
end OAI.Analysis.Calculus.Current
end WrapFile0285

noncomputable section WrapFile0286
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phi {d : ℕ} (z : Index d → ℂ) : ℂ :=
  z (some none) + (∑ i, z (some (some i)) * z (some (some i))) / (2 * z none)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ratio {d : ℕ} (z : Index d → ℂ) : Fin d → ℂ :=
  fun i => z (some (some i)) / z none

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem phi_differential_algebra {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    h (some none) +
      ((∑ i : Fin d, (h (some (some i)) * z (some (some i)) +
        z (some (some i)) * h (some (some i)))) * (2 * z none) -
        (∑ i : Fin d, z (some (some i)) * z (some (some i))) * (2 * h none)) /
        (2 * z none) ^ 2 =
      ∑ a, phaseRow (ratio z) a * h a := by
  have hs : (∑ i : Fin d, (z (some (some i)) / z none) *
      (z (some (some i)) / z none)) =
      (∑ i : Fin d, z (some (some i)) * z (some (some i))) / (z none * z none) := by
    simp_rw [div_mul_div_comm]
    rw [Finset.sum_div]
  have hl : (∑ i : Fin d, (z (some (some i)) / z none) * h (some (some i))) =
      (∑ i : Fin d, z (some (some i)) * h (some (some i))) / z none := by
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  simp only [Fintype.sum_option, phaseRow, ratio, one_mul]
  rw [hs, hl]
  rw [Finset.sum_add_distrib]
  simp_rw [show ∀ i, h (some (some i)) * z (some (some i)) =
    z (some (some i)) * h (some (some i)) from fun _ => mul_comm _ _]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_phi_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun q : ℂ => phi (fun a => z a + q * h a))
      (∑ a, phaseRow (ratio z) a * h a) 0 := by
  have hz (a : Index d) :
      HasDerivAt (fun q : ℂ => z a + q * h a) (h a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hz (some (some i))).mul (hz (some (some i))))
  have hy := (hz none).const_mul (2 : ℂ)
  have hden : 2 * (z none + (0 : ℂ) * h none) ≠ 0 := by
    simpa using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY
  have hh := (hz (some none)).add (hp.div hy hden)
  convert hh using 1
  · funext q
    simp [phi]
  · simpa only [Pi.mul_apply, zero_mul, add_zero] using
      (phi_differential_algebra z h hY).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_phi {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_phi_tangent {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Fin d → ℂ) :
    HasDerivAt
      (fun q : ℂ => phi (fun a => z a + q * tangentVector v (ratio z) a)) 0 0 := by
  simpa only [background_tangent] using
    hasDerivAt_phi_line z (tangentVector v (ratio z)) hY

end
end OAI.Analysis.Calculus.Current
end WrapFile0286

noncomputable section WrapFile0287
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def squaredDistance {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ‖W i - (v i : ℂ)‖ ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ :=
  -(d : ℝ) * Real.log y -
    y / 2 * (κ * squaredDistance W v + κ' * squaredDistance W v')

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ := Real.exp (gaussianLog κ κ' v v' y W)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianPair_formula {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (hy : 0 < y) (W : Fin d → ℂ) :
    gaussianPair κ κ' v v' y W = (y ^ d)⁻¹ *
      Real.exp (-(y / 2 * (κ * squaredDistance W v + κ' * squaredDistance W v'))) := by
  unfold gaussianPair gaussianLog
  rw [sub_eq_add_neg, Real.exp_add]
  congr 1
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianPair_pos {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : 0 < gaussianPair κ κ' v v' y W :=
  Real.exp_pos _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_squaredDistance {d : ℕ} (W : ℝ → Fin d → ℂ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) (t : ℝ)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => squaredDistance (W s) v)
      (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) t := by
  exact HasDerivAt.fun_sum fun i _ => ((hW i).sub_const (v i : ℂ)).norm_sq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianLog κ κ' v v' (y s) (W s))
      (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i))))) t := by
  exact ((hy.log hy0).const_mul (-(d : ℝ))).sub
    ((hy.div_const 2).mul
      (((hasDerivAt_squaredDistance W W' v t hW).const_mul κ).add
        ((hasDerivAt_squaredDistance W W' v' t hW).const_mul κ')))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianPair κ κ' v v' (y s) (W s))
      (gaussianPair κ κ' v v' (y t) (W t) *
       (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i)))))) t := by
  exact (hasDerivAt_gaussianLog κ κ' v v' y y' W W' t hy hy0 hW).exp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginaryLine {d : ℕ} (z h : Index d → ℂ) (t : ℝ) : Index d → ℂ :=
  fun a => z a + (t : ℂ) * h a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem imaginaryLine_zero {d : ℕ} (z h : Index d → ℂ) :
    imaginaryLine z h 0 = z := by
  funext a
  simp [imaginaryLine]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_imaginaryLine {d : ℕ} (z h : Index d → ℂ) (a : Index d) :
    HasDerivAt (fun t : ℝ => imaginaryLine z h t a) (h a) 0 := by
  have hc : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  exact hc.comp_ofReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem hasDerivAt_complex_norm {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  convert hh using 1
  · funext s
    simp
  · simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusSlope {d : ℕ} (z h : Index d → ℂ) : ℝ :=
  inner ℝ (z none) (h none) / ‖z none‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ratioSlope {d : ℕ} (z h : Index d → ℂ) : Fin d → ℂ :=
  fun i => (h (some (some i)) * z none - z (some (some i)) * h none) / z none ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_radius_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h) 0 := by
  simpa [imaginaryLine, radiusSlope] using
    hasDerivAt_complex_norm (hasDerivAt_imaginaryLine z h none)
      (by simpa [imaginaryLine] using hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_ratio_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0)
    (i : Fin d) :
    HasDerivAt (fun t => ratio (imaginaryLine z h t) i) (ratioSlope z h i) 0 := by
  have hc (a : Index d) : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hh := ((hc (some (some i))).div (hc none) (by simpa using hY)).comp_ofReal
  simpa [ratio, imaginaryLine, ratioSlope] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  gaussianPair κ κ' v v' ‖z none‖ (ratio z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianLogSlope {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) : ℝ :=
  -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
    ((radiusSlope z h / 2) *
      (κ * squaredDistance (ratio z) v + κ' * squaredDistance (ratio z) v') +
      ‖z none‖ / 2 *
        (κ * (∑ i, 2 * inner ℝ (ratio z i - (v i : ℂ)) (ratioSlope z h i)) +
         κ' * (∑ i, 2 * inner ℝ (ratio z i - (v' i : ℂ)) (ratioSlope z h i))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_gaussianField_line {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => gaussianField κ κ' v v' (imaginaryLine z h t))
      (gaussianField κ κ' v v' z * gaussianLogSlope κ κ' v v' z h) 0 := by
  have hh := hasDerivAt_gaussianPair κ κ' v v'
    (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h)
    (fun t => ratio (imaginaryLine z h t)) (ratioSlope z h) 0
    (hasDerivAt_radius_line z h hY)
    (by simpa [imaginaryLine] using norm_ne_zero_iff.mpr hY)
    (hasDerivAt_ratio_line z h hY)
  simpa only [gaussianField, gaussianLogSlope, imaginaryLine_zero] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def barDirectional {d : ℕ} (f : (Index d → ℂ) → ℝ) (z V : Index d → ℂ) : ℂ :=
  ((deriv (fun t => f (imaginaryLine z V t)) 0 : ℝ) : ℂ) +
    Complex.I * ((deriv (fun t => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0 : ℝ) : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianField_barDirectional {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) *
        ((gaussianLogSlope κ κ' v v' z V : ℂ) +
          Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ)) := by
  unfold barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_inner_pair (a b : ℂ) :
    (inner ℝ a b : ℂ) + Complex.I * (inner ℝ a (Complex.I * b) : ℂ) = a * star b := by
  apply Complex.ext <;> simp <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def distanceSlope {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, 2 * inner ℝ (W i - (v i : ℂ)) (h i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem distanceSlope_pair {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (distanceSlope W h v : ℂ) +
      Complex.I * (distanceSlope W (fun i => Complex.I * h i) v : ℂ) =
    2 * ∑ i, (W i - (v i : ℂ)) * star (h i) := by
  simp only [distanceSlope, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (2 : ℂ) * complex_inner_pair (W i - (v i : ℂ)) (h i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def energySlope {d : ℕ} (y : ℝ) (W : Fin d → ℂ) (y' : ℝ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  y' * squaredDistance W v + y * distanceSlope W W' v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem energySlope_pair {d : ℕ} (y y₁ y₂ : ℝ) (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (energySlope y W y₁ h v : ℂ) +
      Complex.I * (energySlope y W y₂ (fun i => Complex.I * h i) v : ℂ) =
    ((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) * (squaredDistance W v : ℂ) +
      (y : ℂ) * (2 * ∑ i, (W i - (v i : ℂ)) * star (h i)) := by
  have hd := distanceSlope_pair W h v
  simp only [energySlope, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (y : ℂ) * hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratioSlope_I {d : ℕ} (z h : Index d → ℂ) (i : Fin d) :
    ratioSlope z (fun a => Complex.I * h a) i = Complex.I * ratioSlope z h i := by
  unfold ratioSlope
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusSlope_pair {d : ℕ} (z h : Index d → ℂ) :
    (radiusSlope z h : ℂ) +
      Complex.I * (radiusSlope z (fun a => Complex.I * h a) : ℂ) =
        z none * star (h none) / (‖z none‖ : ℂ) := by
  unfold radiusSlope
  push_cast
  rw [← mul_div_assoc, ← add_div, complex_inner_pair]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratioSlope_tangentVector {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Fin d → ℝ) (i : Fin d) :
    ratioSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) i =
      ((v i : ℂ) - ratio z i) / (2 * z none) := by
  simp only [ratioSlope, tangentVector, ratio]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusSlope_tangentVector_pair {d : ℕ} (z : Index d → ℂ)
    (v : Fin d → ℝ) :
    (radiusSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) : ℂ) +
      Complex.I * (radiusSlope z
        (fun a => Complex.I * tangentVector (fun i => (v i : ℂ)) (ratio z) a) : ℂ) =
      z none / (‖z none‖ : ℂ) := by
  rw [radiusSlope_pair]
  simp [tangentVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_square_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [← Complex.ofReal_pow]
  apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply] ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_div_star (Y : ℂ) (hY : Y ≠ 0) :
    (‖Y‖ : ℂ) / star Y = Y / (‖Y‖ : ℂ) := by
  have hn : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  apply (div_eq_div_iff hs hn).mpr
  simpa only [← pow_two] using norm_square_eq_mul_star Y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem squaredDistance_coe {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) :
    (squaredDistance W v : ℂ) =
      ∑ i, (W i - (v i : ℂ)) * star (W i - (v i : ℂ)) := by
  simp only [squaredDistance, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro i _
  exact norm_square_eq_mul_star _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem gaussian_energy_cancellation {d : ℕ} (Y : ℂ) (hY : Y ≠ 0)
    (W : Fin d → ℂ) (v w : Fin d → ℝ) :
    (Y / (‖Y‖ : ℂ)) * (squaredDistance W w : ℂ) +
      (‖Y‖ : ℂ) * (2 * ∑ i, (W i - (w i : ℂ)) *
        star (((v i : ℂ) - W i) / (2 * Y))) =
    (Y / (‖Y‖ : ℂ)) * ∑ i, (W i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  rw [squaredDistance_coe]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  have hc : (‖Y‖ : ℂ) * (2 * ((W i - (w i : ℂ)) *
      star (((v i : ℂ) - W i) / (2 * Y)))) =
      ((‖Y‖ : ℂ) / star Y) * (W i - (w i : ℂ)) * ((v i : ℂ) - star (W i)) := by
    simp only [star_div₀, star_sub, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_ofReal]
    field_simp
  rw [hc, norm_div_star Y hY]
  simp only [star_sub, Complex.star_def, Complex.conj_ofReal]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_energy_tangent_pair {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  dsimp only
  rw [funext (ratioSlope_I z (tangentVector (fun i => (v i : ℂ)) (ratio z)))]
  rw [energySlope_pair, radiusSlope_tangentVector_pair]
  simp_rw [ratioSlope_tangentVector z hY]
  exact gaussian_energy_cancellation (z none) hY (ratio z) v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianLogSlope_energy {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) :
    gaussianLogSlope κ κ' v v' z h =
      -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
      (κ * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v +
       κ' * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v') / 2 := by
  unfold gaussianLogSlope energySlope distanceSlope
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_energy_tangent_pair_phase {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      -2 * (z none / (‖z none‖ : ℂ)) *
        (∑ a, phaseRow (fun i => (w i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussian_energy_tangent_pair z hY, phase_polarization]
  have hs : (∑ i, ((w i : ℂ) - ratio z i) * ((w i : ℂ) - (v i : ℂ))) =
      ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianLogSlope_tangent_pair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (gaussianLogSlope κ κ' v v' z V : ℂ) +
      Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hr := radiusSlope_tangentVector_pair z v
  have hv := gaussian_energy_tangent_pair_phase z hY v v
  have hv' := gaussian_energy_tangent_pair_phase z hY v v'
  dsimp only at hv hv'
  rw [phase_tangent] at hv
  simp only [mul_zero] at hv
  simp only [gaussianLogSlope_energy, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (-(d : ℂ) / (‖z none‖ : ℂ)) * hr -
    ((κ : ℂ) / 2) * hv - ((κ' : ℂ) / 2) * hv'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianField_tangent_derivative {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussianField_barDirectional κ κ' v v' z _ hY,
    gaussianLogSlope_tangent_pair κ κ' v v' z hY]
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0287

noncomputable section WrapFile0288
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexBarDirectional {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def barD {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_imaginaryLine_vector {d : ℕ} (z V : Index d → ℂ) :
    HasDerivAt (imaginaryLine z V) V 0 := by
  have hh := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add z
  convert hh using 1
  · funext t a
    simp [imaginaryLine, Complex.real_smul]
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_imaginaryLine {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 = (fderiv ℝ f z) V := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)
  simpa only [imaginaryLine_zero, Function.comp_def] using hh.deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem single_complex_split {d : ℕ} (a : Index d) (c : ℂ) :
    Pi.single a c = c.re • (Pi.single a (1 : ℂ) : Index d → ℂ) +
      c.im • (Pi.single a Complex.I : Index d → ℂ) := by
  ext b
  by_cases h : b = a
  · subst b
    simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
    apply Complex.ext <;> simp
  · simp [Pi.single_eq_of_ne h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem realLinear_single_pair {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (a : Index d) (c : ℂ) :
    F (Pi.single a c) + Complex.I * F (Pi.single a (Complex.I * c)) =
      star c * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  rw [single_complex_split a c, single_complex_split a (Complex.I * c)]
  simp only [map_add, map_smul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  have hc : star c = (c.re : ℂ) - Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc]
  push_cast
  ring_nf
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realLinear_barDirectional {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (V : Index d → ℂ) :
    F V + Complex.I * F (fun a => Complex.I * V a) =
      ∑ a, star (V a) * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  conv_lhs =>
    arg 1
    rw [← Finset.univ_sum_single V, map_sum]
  conv_lhs =>
    arg 2
    arg 2
    rw [← Finset.univ_sum_single (fun a => Complex.I * V a), map_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact realLinear_single_pair F a (V a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_eq_sum {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    complexBarDirectional f z V = ∑ a, star (V a) * barD f z a := by
  simp only [complexBarDirectional, barD, deriv_imaginaryLine f z _ hf]
  exact realLinear_barDirectional _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (gaussianField κ κ' v v') z := by
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => ‖w none‖) z :=
    (differentiableAt_apply none z).norm ℂ hY
  have hs (w : Fin d → ℝ) :
      DifferentiableAt ℝ (fun q => squaredDistance (ratio q) w) z := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.norm_sq (𝕜 := ℂ)
    unfold ratio
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      ((differentiableAt_apply (𝕜 := ℝ) (some (some i)) z).mul
        ((differentiableAt_apply (𝕜 := ℝ) none z).inv hY)).sub_const (w i : ℂ)
  have hsv := hs v
  have hsv' := hs v'
  unfold gaussianField gaussianPair gaussianLog
  fun_prop (disch := assumption)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    complexBarDirectional (fun w => (gaussianField κ κ' v v' w : ℂ)) z V =
      barDirectional (gaussianField κ κ' v v') z V := by
  unfold complexBarDirectional barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianField_coordinate_identity {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (∑ a, star (V a) * barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hf : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z := by
    exact Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  rw [← complexBarDirectional_eq_sum _ z _ hf,
    complexBarDirectional_gaussianField κ κ' v v' z _ hY]
  exact gaussianField_tangent_derivative κ κ' v v' z hY

end
end OAI.Analysis.Calculus.Current
end WrapFile0288

noncomputable section WrapFile0289
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tangentField {d : ℕ} (v : Fin d → ℝ) (z : Index d → ℂ) : Index d → ℂ :=
  tangentVector (fun i => (v i : ℂ)) (ratio z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tangentSelfSlope {d : ℕ} (z : Index d → ℂ) (c : ℂ) : Index d → ℂ
  | none => 0
  | some none => 0
  | some (some _) => c / (2 * z none)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_tangentField_coordinate {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) (c : ℂ) :
    HasDerivAt
      (fun q : ℂ => tangentField v (fun b => z b + q * (Pi.single a c : Index d → ℂ) b) a)
      (tangentSelfSlope z c a) 0 := by
  cases a with
  | none =>
    simpa [tangentField, tangentVector, tangentSelfSlope] using
      hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | some a =>
    cases a with
    | none =>
      simpa [tangentField, tangentVector, tangentSelfSlope, ratio, Pi.single_apply] using
        hasDerivAt_const (0 : ℂ)
          (-(∑ i, (z (some (some i)) / z none) * (v i : ℂ)) / 2)
    | some i =>
      have hh := (((((hasDerivAt_id (0 : ℂ)).mul_const c).const_add
        (z (some (some i)))).div_const (z none)).const_add (v i : ℂ)).div_const 2
      convert hh using 1
      · funext q
        simp [tangentField, tangentVector, ratio]
      · simp only [tangentSelfSlope, one_mul]
        ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_conjugate_tangentField_self {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) :
    barD (fun w => star (tangentField v w a)) z a =
      star (tangentSelfSlope z 2 a) := by
  have hr := (hasDerivAt_tangentField_coordinate v z a 1).comp_ofReal.star
  have hi := (hasDerivAt_tangentField_coordinate v z a Complex.I).comp_ofReal.star
  unfold barD
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a 1) t) a)) 0 =
      star (tangentSelfSlope z 1 a) from hr.deriv]
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a Complex.I) t) a)) 0 =
      star (tangentSelfSlope z Complex.I a) from hi.deriv]
  cases a with
  | none => simp [tangentSelfSlope]
  | some a =>
    cases a with
    | none => simp [tangentSelfSlope]
    | some i =>
      simp only [tangentSelfSlope, star_div₀, star_mul, star_ofNat,
        Complex.star_def, map_one, Complex.conj_I]
      ring_nf
      simp
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentField_coefficient_divergence {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) :
    ∑ a, barD (fun w => star (tangentField v w a)) z a = (d : ℂ) / star (z none) := by
  simp only [barD_conjugate_tangentField_self, Fintype.sum_option, tangentSelfSlope]
  simp [div_eq_mul_inv, mul_inv_rev]
  left
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_tangentField_complex {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℂ (fun w => tangentField v w a) z := by
  have hratio (i : Fin d) : DifferentiableAt ℂ (fun w => ratio w i) z := by
    unfold ratio
    fun_prop (disch := assumption)
  cases a with
  | none => exact differentiableAt_const _
  | some a =>
    cases a with
    | none =>
      change DifferentiableAt ℂ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change DifferentiableAt ℂ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℝ (fun w => tangentField v w a) z :=
  (differentiableAt_tangentField_complex v z hY a).restrictScalars ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_function_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℝ f z) V) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w * g w) z a = barD f z a * g z + f z * barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv, imaginaryLine_zero,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_tangentField_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    (∑ a, barD (fun w => star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a := by
  have hg : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  simp_rw [barD_mul _ _ z ((differentiableAt_tangentField v z hY _).star) hg]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tangentField_coefficient_divergence]
  have hgcoord := gaussianField_coordinate_identity κ κ' v v' z hY
  change (∑ a, star (tangentField v z a) *
    barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) = _ at hgcoord
  rw [hgcoord]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  have he : (d : ℂ) / star (z none) =
      (z none / (‖z none‖ : ℂ)) * ((d : ℂ) / (‖z none‖ : ℂ)) := by
    rw [← norm_div_star (z none) hY]
    field_simp
  rw [he]
  dsimp only [tangentField]
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0289

noncomputable section WrapFile0290
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_holomorphic_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℂ f z) V) 0 := by
  have hline : HasDerivAt (fun t : ℂ => z + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add z
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • V) := by
    simpa using hf.hasFDerivAt
  have hh := (hf'.comp_hasDerivAt 0 hline).comp_ofReal
  convert hh using 1
  funext t
  congr 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_holomorphic {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    complexBarDirectional f z V = 0 := by
  unfold complexBarDirectional
  rw [(hasDerivAt_holomorphic_line f z V hf).deriv,
    (hasDerivAt_holomorphic_line f z (fun a => Complex.I * V a) hf).deriv]
  change (fderiv ℂ f z) V + Complex.I * (fderiv ℂ f z) (Complex.I • V) = 0
  rw [map_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Complex.I_mul_I]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_holomorphic {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z : Index d → ℂ) (hf : DifferentiableAt ℂ f z) (a : Index d) :
    barD f z a = 0 := by
  have hh := complexBarDirectional_holomorphic f z (Pi.single a 1) hf
  have hI : (fun b => Complex.I * (Pi.single a 1 : Index d → ℂ) b) =
      Pi.single a Complex.I := by
    ext b
    by_cases h : b = a
    · subst b
      simp
    · simp [Pi.single_eq_of_ne h]
  simpa only [complexBarDirectional, hI, barD] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_tangentField {d : ℕ} (v : Fin d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => tangentField v w b) z a = 0 :=
  barD_holomorphic _ z (differentiableAt_tangentField_complex v z hY b) a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem diagonal_current_barD_divergence {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => (star (tangentField v w a) *
      (gaussianField κ κ v v w : ℂ)) * tangentField v w b) z a) = 0 := by
  have hg : DifferentiableAt ℝ (fun w => (gaussianField κ κ v v w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ v v z hY)
  simp_rw [barD_mul _ _ z
    (((differentiableAt_tangentField v z hY _).star).fun_mul hg)
    (differentiableAt_tangentField v z hY b), barD_tangentField v z hY,
    mul_zero, add_zero]
  rw [← Finset.sum_mul, weighted_tangentField_divergence κ κ v v z hY]
  have ht : ∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v z a = 0 :=
    phase_tangent _ _
  rw [ht]
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0290

noncomputable section WrapFile0291
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tangentSlope {d : ℕ} (v : Fin d → ℝ) (z h : Index d → ℂ) : Index d → ℂ
  | none => 0
  | some none => -(∑ i, ratioSlope z h i * (v i : ℂ)) / 2
  | some (some i) => ratioSlope z h i / 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_tangentField_line {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    HasDerivAt (fun t : ℝ => tangentField v (imaginaryLine z h t) b)
      (tangentSlope v z h b) 0 := by
  cases b with
  | none => exact hasDerivAt_const _ _
  | some b =>
    cases b with
    | none =>
      simpa only [tangentField, tangentVector, tangentSlope, Pi.neg_apply,
        Finset.sum_apply] using ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
        (hasDerivAt_ratio_line z h hY i).mul_const (v i : ℂ))).neg).div_const 2
    | some i =>
      exact ((hasDerivAt_ratio_line z h hY i).const_add (v i : ℂ)).div_const 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentSlope_I {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (b : Index d) :
    tangentSlope v z (fun a => Complex.I * h a) b =
      Complex.I * tangentSlope v z h b := by
  cases b with
  | none => simp [tangentSlope]
  | some b =>
    cases b with
    | none => simp only [tangentSlope, ratioSlope_I, mul_assoc, ← Finset.mul_sum]; ring
    | some i => simp only [tangentSlope, ratioSlope_I]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_conjugate_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v w b)) z h =
      2 * star (tangentSlope v z h b) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_tangentField_line v z h hY b).star.deriv,
    (hasDerivAt_tangentField_line v z (fun a => Complex.I * h a) hY b).star.deriv,
    tangentSlope_I]
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def movingUnit {d : ℕ} (z : Index d → ℂ) : ℂ := z none / (‖z none‖ : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (movingUnit (d := d)) z := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((differentiableAt_apply none z).norm ℂ hY)
  unfold movingUnit
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    (differentiableAt_apply (𝕜 := ℝ) none z).fun_mul (hy.inv hn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_conjugate_movingUnit_line {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    HasDerivAt (fun t : ℝ => star (movingUnit (imaginaryLine z h t)))
      ((star (h none) * (‖z none‖ : ℂ) - star (z none) * (radiusSlope z h : ℂ)) /
        (‖z none‖ : ℂ) ^ 2) 0 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hh := ((hasDerivAt_imaginaryLine z h none).star).div
    (hasDerivAt_radius_line z h hY).ofReal_comp (by simpa using hn)
  convert hh using 1
  · funext t
    simp [movingUnit, star_div₀]
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_conjugate_movingUnit {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    complexBarDirectional (fun w => star (movingUnit w)) z h =
      star (h none) / (‖z none‖ : ℂ) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_conjugate_movingUnit_line z h hY).deriv,
    (hasDerivAt_conjugate_movingUnit_line z (fun a => Complex.I * h a) hY).deriv]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hp := radiusSlope_pair z h
  have hs := norm_square_eq_mul_star (z none)
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  calc
    _ = 2 * star (h none) / (‖z none‖ : ℂ) -
        star (z none) / (‖z none‖ : ℂ) ^ 2 *
          ((radiusSlope z h : ℂ) + Complex.I *
            (radiusSlope z (fun a => Complex.I * h a) : ℂ)) := by
      simp only [Complex.star_def]
      field_simp
      ring_nf
      simp
      ring
    _ = _ := by
      rw [hp]
      simp only [Complex.star_def] at hs ⊢
      field_simp
      linear_combination (starRingEnd ℂ (h none)) * hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingUnit_mul_star {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    movingUnit z * star (movingUnit z) = 1 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs := norm_square_eq_mul_star (z none)
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp
  exact hs.symm

end
end OAI.Analysis.Calculus.Current
end WrapFile0291

noncomputable section WrapFile0292
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentSlope_antisymmetry {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    2 * star (tangentSlope v' z (tangentField v z) b) -
        2 * star (tangentSlope v z (tangentField v' z) b) =
      -(star (tangentField v' z b) - star (tangentField v z b)) / star (z none) := by
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  cases b with
  | none => simp [tangentSlope, tangentField, tangentVector]
  | some b =>
    cases b with
    | none =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_neg, star_sum, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      have hh : (∑ i, (v' i : ℂ) * (((v i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) -
          (∑ i, (v i : ℂ) * (((v' i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) =
          ((∑ i, (v i : ℂ) * star (ratio z i)) -
            (∑ i, (v' i : ℂ) * star (ratio z i))) / (star (z none) * 2) := by
        simp only [← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [Complex.star_def] at hh
      linear_combination -hh
    | some i =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_add, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      field_simp
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_final_cancellation {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (star (tangentField v' z b) - star (tangentField v z b)) / (‖z none‖ : ℂ) +
      star (movingUnit z) *
        (complexBarDirectional (fun w => star (tangentField v' w b)) z (tangentField v z) -
          complexBarDirectional (fun w => star (tangentField v w b)) z (tangentField v' z)) = 0 := by
  rw [complexBarDirectional_conjugate_tangentField v' z _ hY,
    complexBarDirectional_conjugate_tangentField v z _ hY,
    tangentSlope_antisymmetry v v' z hY]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal] at *
  field_simp
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0292

noncomputable section WrapFile0293
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_add {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w + g w) z a = barD f z a + barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_sub {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w - g w) z a = barD f z a - barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_const {d : ℕ} (c : ℂ) (z : Index d → ℂ) (a : Index d) :
    barD (fun _ => c) z a = 0 := by simp [barD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_mul_const {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => f w * c) z a = barD f z a * c := by
  rw [barD_mul _ _ z hf (differentiableAt_const c), barD_const]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexBarDirectional_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complexBarDirectional (fun w => f w * g w) z V =
      complexBarDirectional f z V * g z + f z * complexBarDirectional g z V := by
  rw [complexBarDirectional_eq_sum _ z V (hf.fun_mul hg),
    complexBarDirectional_eq_sum _ z V hf, complexBarDirectional_eq_sum _ z V hg]
  simp_rw [barD_mul _ _ z hf hg]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianField_swap {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) :
    gaussianField κ κ' v v' = gaussianField κ' κ v' v := by
  funext z
  unfold gaussianField gaussianPair gaussianLog
  congr 2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_gaussianField_complex {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    (differentiableAt_gaussianField κ κ' v v' z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_tangentField_product_divergence {d : ℕ} (κ κ' : ℝ)
    (v v' : Fin d → ℝ) (f : (Index d → ℂ) → ℂ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hf : DifferentiableAt ℝ f z) :
    (∑ a, barD (fun w => (star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) * f w) z a) =
      ((gaussianField κ κ' v v' z : ℂ) * movingUnit z * (κ' : ℂ) *
        ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) * f z +
      (gaussianField κ κ' v v' z : ℂ) * complexBarDirectional f z (tangentField v z) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have ha (a : Index d) := barD_mul
    (fun w => star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) f z
      (((differentiableAt_tangentField v z hY a).star).fun_mul hg) hf a
  simp_rw [ha]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    weighted_tangentField_divergence κ κ' v v' z hY,
    complexBarDirectional_eq_sum _ z _ hf]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0293

noncomputable section WrapFile0294
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * star (tangentField v' z b) +
    tangentField v' z a * star (tangentField v z b)) * (gaussianField κ κ' v v' z : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * tangentField v' z b -
    tangentField v' z a * tangentField v z b) *
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def crossPhase {d : ℕ} (κ' : ℝ) (v' : Fin d → ℝ) (V : Index d → ℂ) : ℂ :=
  (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedC κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact (((hv a).fun_mul (hv' b).star).fun_add ((hv' a).fun_mul (hv b).star)).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedE κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact ((((hv a).fun_mul (hv' b)).fun_sub ((hv' a).fun_mul (hv b))).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)).fun_mul
      (differentiableAt_movingUnit z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moving_antisymmetric_derivative {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v' w b) * star (movingUnit w))
        z (tangentField v z) =
      complexBarDirectional (fun w => star (tangentField v w b) * star (movingUnit w))
        z (tangentField v' z) := by
  have he := (differentiableAt_movingUnit z hY).star
  rw [complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v' z hY b).star) he,
    complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v z hY b).star) he,
    complexBarDirectional_conjugate_movingUnit z _ hY,
    complexBarDirectional_conjugate_movingUnit z _ hY]
  have ht : tangentField v z none = 1 := rfl
  have ht' : tangentField v' z none = 1 := rfl
  rw [ht, ht', star_one]
  have hc := current_final_cancellation v v' z hY b
  linear_combination hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairedC_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have hform (a : Index d) : (fun w => star (pairedC κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v' w b +
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v w b) := by
    funext w
    simp only [pairedC, star_mul, star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  simp_rw [hform, barD_add _ _ z (((hv _).star.fun_mul hg).fun_mul (hv' b))
    (((hv' _).star.fun_mul hg).fun_mul (hv b))]
  rw [Finset.sum_add_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => tangentField v' w b) z hY (hv' b)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => tangentField v w b) z hY (hv b)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, complexBarDirectional_holomorphic _ z _
    (differentiableAt_tangentField_complex v' z hY b),
    complexBarDirectional_holomorphic _ z _ (differentiableAt_tangentField_complex v z hY b)]
  unfold crossPhase
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pairedE_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have he := (differentiableAt_movingUnit z hY).star
  have hform (a : Index d) : (fun w => star (pairedE κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v' w b) * star (movingUnit w)) -
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v w b) * star (movingUnit w))) := by
    funext w
    simp only [pairedE, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hform, barD_sub _ _ z
    (((hv _).star.fun_mul hg).fun_mul ((hv' b).star.fun_mul he))
    (((hv' _).star.fun_mul hg).fun_mul ((hv b).star.fun_mul he))]
  rw [Finset.sum_sub_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => star (tangentField v' w b) * star (movingUnit w)) z hY ((hv' b).star.fun_mul he)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => star (tangentField v w b) * star (movingUnit w)) z hY ((hv b).star.fun_mul he)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, moving_antisymmetric_derivative v v' z hY b]
  have hu := movingUnit_mul_star z hY
  unfold crossPhase
  linear_combination (gaussianField κ κ' v v' z : ℂ) *
    ((κ' : ℂ) * (∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) *
      star (tangentField v' z b) - (κ : ℂ) *
        (∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v' z a) *
          star (tangentField v z b)) * hu

end
end OAI.Analysis.Calculus.Current
end WrapFile0294

noncomputable section WrapFile0295
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realPhaseRow {d : ℕ} (v : Fin d → ℝ) : Index d → ℝ
  | none => -(∑ i, v i * v i) / 2
  | some none => 1
  | some (some i) => v i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realPhaseRow_coe {d : ℕ} (v : Fin d → ℝ) (a : Index d) :
    (realPhaseRow v a : ℂ) = phaseRow (fun i => (v i : ℂ)) a := by
  cases a with
  | none => simp [realPhaseRow, phaseRow]
  | some a => cases a <;> simp [realPhaseRow, phaseRow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseDifference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (a : Index d) : ℝ :=
  κ' * realPhaseRow v' a - κ * realPhaseRow v a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseDifference_tangent_left {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) =
      crossPhase κ' v' (tangentField v z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseDifference_tangent_right {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) =
      -crossPhase κ v (tangentField v' z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v' z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseArgument {d : ℕ} (L x : Index d → ℝ) : ℝ := ∑ a, L a * x a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realLine {d : ℕ} (x : Index d → ℝ) (a : Index d) (t : ℝ) : Index d → ℝ :=
  fun b => x b + t * (Pi.single a 1 : Index d → ℝ) b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem realLine_zero {d : ℕ} (x : Index d → ℝ) (a : Index d) :
    realLine x a 0 = x := by ext b; simp [realLine]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_phaseArgument_line {d : ℕ} (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseArgument L (realLine x a t)) (L a) 0 := by
  have h (b : Index d) : HasDerivAt (fun t : ℝ => L b * realLine x a t b)
      (L b * (Pi.single a 1 : Index d → ℝ) b) 0 := by
    simpa only [realLine, one_mul, id_eq] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single a 1 : Index d → ℝ) b)).const_add
        (x b)).const_mul (L b))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => h b)
  simpa [phaseArgument, Pi.single_apply] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseF {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.cos (phaseArgument L x) - cI * Real.sin (phaseArgument L x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseG {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.sin (phaseArgument L x) + cI * Real.cos (phaseArgument L x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_phaseF_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseF cR cI L (realLine x a t))
      (-(L a) * phaseG cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  convert (h.cos.const_mul cR).fun_sub (h.sin.const_mul cI) using 1
  all_goals (try simp only [realLine_zero, phaseF, phaseG])
  all_goals ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_phaseG_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseG cR cI L (realLine x a t))
      (L a * phaseF cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  convert (h.sin.const_mul cR).fun_add (h.cos.const_mul cI) using 1
  all_goals (try simp only [realLine_zero, phaseF, phaseG])
  all_goals ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phase_contraction_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          star (tangentField v' z b) +
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          star (tangentField v z b)) := by
      simp only [pairedC, Finset.mul_sum, Finset.sum_mul, mul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phase_contraction_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          tangentField v' z b -
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          tangentField v z b) := by
      simp only [pairedE, Finset.mul_sum, Finset.sum_mul, mul_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0295

noncomputable section WrapFile0296
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realD {d : ℕ} (f : (Index d → ℝ) → ℂ) (x : Index d → ℝ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (realLine x a t)) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedC κ κ' v v' z a b * (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedE κ κ' v v' z a b * (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a =
      pairedC κ κ' v v' z a b * (-(phaseDifference κ κ' v v' a : ℂ) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedC κ κ' v v' z a b)
  simpa only [realD, wavePairedC, Complex.ofReal_mul, Complex.ofReal_neg] using hh.deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a =
      pairedE κ κ' v v' z a b * ((phaseDifference κ κ' v v' a : ℂ) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedE κ κ' v v' z a b)
  simpa only [realD, wavePairedE, Complex.ofReal_mul] using hh.deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_star_mul_real {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℝ)
    (z : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w * (c : ℂ))) z a =
      barD (fun w => star (f w)) z a * (c : ℂ) := by
  have heq : (fun w => star (f w * (c : ℂ))) = (fun w => star (f w) * (c : ℂ)) := by
    funext w
    simp [star_mul, mul_comm]
  rw [heq, barD_mul_const _ _ z hf.star]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedC κ κ' v v' w a b)) z a *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedC κ κ' v v' z hY a b) a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedE κ κ' v v' w a b)) z a *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedE κ κ' v v' z hY a b) a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePaired_divergence_first {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a +
      barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedC, pairedE_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedC, barD_wavePairedE κ κ' cR cI v v' x z hY]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedC κ κ' v v' z a b *
        (-(phaseDifference κ κ' v v' a : ℂ) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      -(∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    calc
      _ = ∑ a, -((phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hs, hc]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePaired_divergence_second {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a -
      barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedE, pairedC_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedE, barD_wavePairedC κ κ' cR cI v v' x z hY]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedE κ κ' v v' z a b *
        ((phaseDifference κ κ' v v' a : ℂ) *
          (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hs, hc]
  ring

end
end OAI.Analysis.Calculus.Current
end WrapFile0296

noncomputable section WrapFile0297
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionPair (C E : ℂ) : Quaternion ℝ := complexK C + complexK E * qi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_complexK {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => complexK (f s)) (complexK f') t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hh := (hr.smul_const (1 : Quaternion ℝ)).fun_add
    (hi.smul_const (complexK Complex.I))
  convert hh using 1
  · funext s
    ext <;> simp [complexK]
  · ext <;> simp [complexK]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_quaternionPair {C E : ℝ → ℂ} {C' E' : ℂ} {t : ℝ}
    (hC : HasDerivAt C C' t) (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s => quaternionPair (C s) (E s)) (quaternionPair C' E') t :=
  (hasDerivAt_complexK hC).fun_add ((hasDerivAt_complexK hE).mul_const qi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_quaternionPair {C E : ℝ → ℂ} {t : ℝ}
    (hC : DifferentiableAt ℝ C t) (hE : DifferentiableAt ℝ E t) :
    deriv (fun s => quaternionPair (C s) (E s)) t =
      quaternionPair (deriv C t) (deriv E t) :=
  (hasDerivAt_quaternionPair hC.hasDerivAt hE.hasDerivAt).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionPair_divergence_algebra (C0 E0 Cr Er Ci Ei : ℂ) :
    quaternionPair C0 E0 - qi * quaternionPair Cr Er - qj * quaternionPair Ci Ei =
      quaternionPair (C0 + (star Er + Complex.I * star Ei))
        (E0 - (star Cr + Complex.I * star Ci)) := by
  ext <;> simp [quaternionPair, complexK, qi, qj] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem barD_star {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w)) z a =
      star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0) +
        Complex.I * star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0) := by
  have h1 := hasDerivAt_function_line f z (Pi.single a 1) hf
  have hi := hasDerivAt_function_line f z (Pi.single a Complex.I) hf
  simp only [barD, h1.star.deriv, hi.star.deriv, h1.deriv, hi.deriv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionRealD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) : Quaternion ℝ :=
  deriv (fun t : ℝ => F (realLine x a t) z) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionImagD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) (c : ℂ) : Quaternion ℝ :=
  deriv (fun t : ℝ => F x (imaginaryLine z (Pi.single a c) t)) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionDivergence {d : ℕ}
    (F : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  ∑ a, (quaternionRealD (F a) x z a - qi * quaternionImagD (F a) x z a 1 -
    qj * quaternionImagD (F a) x z a Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionDivergence_split {d : ℕ}
    (C E : Index d → (Index d → ℝ) → (Index d → ℂ) → ℂ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hCr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => C a (realLine x a t) z) 0)
    (hEr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => E a (realLine x a t) z) 0)
    (hCi : ∀ a, DifferentiableAt ℝ (C a x) z)
    (hEi : ∀ a, DifferentiableAt ℝ (E a x) z) :
    quaternionDivergence (fun a x z => quaternionPair (C a x z) (E a x z)) x z =
      quaternionPair
        (∑ a, (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a))
        (∑ a, (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a)) := by
  have ha (a : Index d) :
      quaternionRealD (fun x z => quaternionPair (C a x z) (E a x z)) x z a -
        qi * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a 1 -
        qj * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a Complex.I =
      quaternionPair (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a)
        (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a) := by
    unfold quaternionRealD quaternionImagD realD
    rw [deriv_quaternionPair (hCr a) (hEr a),
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      quaternionPair_divergence_algebra, barD_star _ z (hEi a), barD_star _ z (hCi a)]
  unfold quaternionDivergence
  simp_rw [ha]
  simp only [quaternionPair, map_sum, map_add, map_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def wavePairedQuaternion {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  quaternionPair (wavePairedC κ κ' cR cI v v' x z a b)
    (wavePairedE κ κ' cR cI v v' x z a b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePairedQuaternion_divergence {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a => fun q w => wavePairedQuaternion κ κ' cR cI v v' q w a b)
      x z = 0 := by
  have hCr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedC κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b)).differentiableAt
  have hEr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedE κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b)).differentiableAt
  have hCi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have hEi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  rw [show (fun a q w => wavePairedQuaternion κ κ' cR cI v v' q w a b) =
      (fun a q w => quaternionPair (wavePairedC κ κ' cR cI v v' q w a b)
        (wavePairedE κ κ' cR cI v v' q w a b)) from rfl,
    quaternionDivergence_split _ _ x z hCr hEr hCi hEi,
    wavePaired_divergence_first κ κ' cR cI v v' x z hY,
    wavePaired_divergence_second κ κ' cR cI v v' x z hY]
  simp [quaternionPair]

end
end OAI.Analysis.Calculus.Current
end WrapFile0297

noncomputable section WrapFile0298
namespace OAI.Analysis.Calculus.Current

noncomputable section

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionDivergence_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hR : ∀ j ∈ s, ∀ a, DifferentiableAt ℝ (fun t : ℝ => F j a (realLine x a t) z) 0)
    (hI : ∀ j ∈ s, ∀ a c, DifferentiableAt ℝ
      (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0) :
    quaternionDivergence (fun a x z => ∑ j ∈ s, F j a x z) x z =
      ∑ j ∈ s, quaternionDivergence (F j) x z := by
  have hr (a : Index d) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a (realLine x a t) z) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a (realLine x a t) z) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hR j hj a).hasDerivAt)).deriv
  have hi (a : Index d) (c : ℂ) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a x (imaginaryLine z (Pi.single a c) t)) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hI j hj a c).hasDerivAt)).deriv
  unfold quaternionDivergence quaternionRealD quaternionImagD
  simp_rw [hr, hi]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_wavePairedQuaternion_real {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' (realLine x a t) z a b) 0 := by
  apply (hasDerivAt_quaternionPair
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b))
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b))).differentiableAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_wavePairedQuaternion_imag {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (a b : Index d) (c : ℂ) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' x
        (imaginaryLine z (Pi.single a c) t) a b) 0 := by
  have hc : DifferentiableAt ℝ (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have he : DifferentiableAt ℝ (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  exact (hasDerivAt_quaternionPair
    (hasDerivAt_function_line _ z _ hc) (hasDerivAt_function_line _ z _ he)).differentiableAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wavePairedQuaternion_finset_divergence {d : ℕ} {ι : Type*} (s : Finset ι)
    (κ κ' cR cI : ι → ℝ) (v v' : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => ∑ j ∈ s,
      wavePairedQuaternion (κ j) (κ' j) (cR j) (cI j) (v j) (v' j) q w a b) x z = 0 := by
  rw [quaternionDivergence_finset_sum s _ x z
    (fun j _ a => differentiableAt_wavePairedQuaternion_real _ _ _ _ _ _ x z a b)
    (fun j _ a c => differentiableAt_wavePairedQuaternion_imag _ _ _ _ _ _ x z hY a b c)]
  apply Finset.sum_eq_zero
  intro j _
  exact wavePairedQuaternion_divergence _ _ _ _ _ _ x z hY b

end
end OAI.Analysis.Calculus.Current
end WrapFile0298
