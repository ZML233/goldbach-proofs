import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section
namespace LaurentSteps.Farey
open Matrix

abbrev I₂ := Mat ℤ
abbrev R₂ := Mat F

def d₁ (a : ℤ) : I₂ := !![a,0;0,1]
def d₂ (a : ℤ) : I₂ := !![1,0;0,a]
def U (a : ℤ) : I₂ := !![1,a;0,1]
def L (a : ℤ) : I₂ := !![1,0;a,1]
def W : I₂ := !![0,1;1,0]
def proj : I₂ := !![1,0;0,0]

theorem one_d₁ : d₁ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d₁]
theorem d₁_mul (a b : ℤ) : d₁ a * d₁ b = d₁ (a*b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d₁, Matrix.mul_apply, Fin.sum_univ_two]
theorem d₂_mul (a b : ℤ) : d₂ a * d₂ b = d₂ (a*b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d₂, Matrix.mul_apply, Fin.sum_univ_two]
theorem U_unit (a : ℤ) : IsUnit (U a).det := by simp [U, Matrix.det_fin_two]
theorem L_unit (a : ℤ) : IsUnit (L a).det := by simp [L, Matrix.det_fin_two]
theorem W_unit : IsUnit W.det := by simp [W, Matrix.det_fin_two]
theorem W_sq : W * W = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W]
theorem U_mul (a b : ℤ) : U a * U b = U (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, add_comm]
theorem L_mul (a b : ℤ) : L a * L b = L (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [L]

theorem lift_one : liftZ 1 = 1 := by
  ext i j; simp [liftZ, Matrix.one_apply]
theorem lift_mul (A B : I₂) : liftZ (A*B) = liftZ A * liftZ B := by
  ext i j; simp [liftZ, Matrix.mul_apply]
theorem lift_U (a : ℤ) : liftZ (U a) = up a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, liftZ, up]
theorem lift_L (a : ℤ) : liftZ (L a) = lo a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L, liftZ, lo]
theorem lift_W : liftZ W = swap := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W, liftZ, swap]
theorem lift_d₁ (a : ℤ) : liftZ (d₁ a) = diag₁ a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d₁, liftZ, diag₁]
theorem lift_d₂ (a : ℤ) : liftZ (d₂ a) = diag₂ a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d₂, liftZ, diag₂]
theorem lift_right {A : I₂} (ha : IsUnit A.det) : liftZ A * liftZ A⁻¹ = 1 := by
  rw [← lift_mul, Matrix.mul_nonsing_inv A ha, lift_one]
theorem lift_left {A : I₂} (ha : IsUnit A.det) : liftZ A⁻¹ * liftZ A = 1 := by
  rw [← lift_mul, Matrix.nonsing_inv_mul A ha, lift_one]

theorem diag₁_mul (a b : F) : diag₁ a * diag₁ b = diag₁ (a*b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag₁]
theorem diag₂_mul (a b : F) : diag₂ a * diag₂ b = diag₂ (a*b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag₂]
theorem diag₁_one : diag₁ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag₁]
theorem diag₂_one : diag₂ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag₂]
theorem diag₁_right {a : F} (ha : a ≠ 0) : diag₁ a * diag₁ a⁻¹ = 1 := by
  rw [diag₁_mul, mul_inv_cancel₀ ha, diag₁_one]
theorem diag₁_left {a : F} (ha : a ≠ 0) : diag₁ a⁻¹ * diag₁ a = 1 := by
  rw [diag₁_mul, inv_mul_cancel₀ ha, diag₁_one]
theorem diag₂_right {a : F} (ha : a ≠ 0) : diag₂ a * diag₂ a⁻¹ = 1 := by
  rw [diag₂_mul, mul_inv_cancel₀ ha, diag₂_one]
theorem diag₂_left {a : F} (ha : a ≠ 0) : diag₂ a⁻¹ * diag₂ a = 1 := by
  rw [diag₂_mul, inv_mul_cancel₀ ha, diag₂_one]
theorem swap_diag₁ (a : F) : swap * diag₁ a * swap = diag₂ a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swap, diag₁, diag₂]
theorem swap_up (a : F) : swap * up a * swap = lo a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swap, up, lo]
theorem swap_sq : swap * swap = 1 := by
  rw [← lift_W, ← lift_mul, W_sq, lift_one]
theorem up_mul (a b : F) : up a * up b = up (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [up, add_comm]
theorem lo_mul (a b : F) : lo a * lo b = lo (a+b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lo]
theorem diag_up {a : F} (ha : a ≠ 0) (x : F) :
    diag₁ a * up x * diag₁ a⁻¹ = up (a*x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag₁, up, ha]
theorem diag_scalar (a : F) : diag₁ a * diag₂ a = a • (1 : R₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag₁, diag₂]

variable {S S' : Set F} {A B : R₂}

theorem gen_one : Gen S 1 := by
  rw [← lift_one]
  exact Gen.fixed _ (by simp)
theorem gen_W : Gen S swap := lift_W ▸ Gen.fixed W W_unit
theorem gen_up (a : ℤ) : Gen S (up a) := by
  rw [← lift_U]; exact Gen.fixed _ (U_unit _)
theorem gen_lo (a : ℤ) : Gen S (lo a) := by
  rw [← lift_L]; exact Gen.fixed _ (L_unit _)
theorem gen_swap {x : F} (h : Gen S (diag₁ x)) : Gen S (diag₂ x) := by
  rw [← swap_diag₁]
  exact (gen_W.mul h).mul gen_W
theorem gen_scalar {x : F} (h : Gen S (diag₁ x)) : Gen S (x • (1 : R₂)) := by
  rw [← diag_scalar]
  exact h.mul (gen_swap h)

theorem gen_mono (h : S ⊆ S') (g : Gen S A) : Gen S' A := by
  induction g with
  | fixed M hu => exact Gen.fixed M hu
  | pos hx => exact Gen.pos (h hx)
  | neg hx => exact Gen.neg (h hx)
  | mul _ _ ih jh => exact ih.mul jh

theorem gen_induce (h : ∀ x ∈ S, Gen S' (diag₁ x) ∧ Gen S' (diag₁ x⁻¹))
    (g : Gen S A) : Gen S' A := by
  induction g with
  | fixed M hu => exact Gen.fixed M hu
  | pos hx => exact (h _ hx).1
  | neg hx => exact (h _ hx).2
  | mul _ _ ih jh => exact ih.mul jh

theorem gen_inv (hn : ∀ x ∈ S, x ≠ 0) (g : Gen S A) : Gen S A⁻¹ := by
  induction g with
  | fixed M hu =>
    rw [Matrix.inv_eq_right_inv (lift_right hu)]
    exact Gen.fixed _ (Matrix.isUnit_nonsing_inv_det M hu)
  | pos hx =>
    rw [Matrix.inv_eq_right_inv (diag₁_right (hn _ hx))]
    exact Gen.neg hx
  | neg hx =>
    rw [Matrix.inv_eq_right_inv (diag₁_left (hn _ hx))]
    exact Gen.pos hx
  | mul _ _ ih jh =>
    rw [Matrix.mul_inv_rev]
    exact jh.mul ih

def inside (s : F) (A : R₂) : R₂ := diag₂ s * A * diag₂ s⁻¹

theorem inside_one {s : F} (hs : s ≠ 0) : inside s 1 = 1 := by
  rw [inside, mul_one, diag₂_right hs]
theorem inside_mul {s : F} (hs : s ≠ 0) (A B : R₂) :
    inside s (A * B) = inside s A * inside s B := by
  unfold inside
  simp only [mul_assoc]
  rw [← mul_assoc (diag₂ s⁻¹) (diag₂ s), diag₂_left hs, one_mul]

theorem inside_diag {s : F} (hs : s ≠ 0) (x : F) : inside s (diag₁ x) = diag₁ x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [inside, diag₂, diag₁, hs]
theorem inside_scalar {s : F} (hs : s ≠ 0) (x : F) :
    inside s (x • (1 : R₂)) = x • (1 : R₂) := by
  rw [inside, Matrix.mul_smul, Matrix.smul_mul, mul_one, diag₂_right hs]

end LaurentSteps.Farey
