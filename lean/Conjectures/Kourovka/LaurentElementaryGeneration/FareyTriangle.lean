import Conjectures.Kourovka.LaurentElementaryGeneration.FareyBases

noncomputable section
namespace LaurentSteps.Farey
open Matrix

def frame (A : I₂) (M : R₂) : R₂ := liftZ A * M * liftZ A⁻¹

def acts (S : Set F) (s : F) (A : I₂) (M : R₂) : Prop :=
  Gen S (inside s (frame A M))

variable {S : Set F} {A B : I₂} {s x : F} {M N : R₂}

theorem frame_one (hA : IsUnit A.det) : frame A 1 = 1 := by
  rw [frame, mul_one, lift_right hA]
theorem frame_mul (hA : IsUnit A.det) (M N : R₂) :
    frame A (M*N) = frame A M * frame A N := by
  unfold frame
  simp only [mul_assoc]
  rw [← mul_assoc (liftZ A⁻¹) (liftZ A), lift_left hA, one_mul]

theorem frame_comp (hA : IsUnit A.det) (hB : IsUnit B.det) (M : R₂) :
    frame (A*B) M = frame A (frame B M) := by
  simp only [frame, int_inv_mul hA hB, lift_mul, mul_assoc]

theorem acts_mul (hs : s ≠ 0) (hA : IsUnit A.det)
    (h : acts S s A M) (k : acts S s A N) : acts S s A (M*N) := by
  rw [acts, frame_mul hA, inside_mul hs]
  exact Gen.mul h k

theorem acts_flip (hs : s ≠ 0) (hn : ∀ x ∈ S, x ≠ 0) (hA : IsUnit A.det)
    (h : acts S s A M) (e : M*N=1) : acts S s A N := by
  have hi : inside s (frame A M) * inside s (frame A N) = 1 := by
    rw [← inside_mul hs, ← frame_mul hA, e, frame_one hA, inside_one hs]
  have p := gen_inv hn h
  rw [Matrix.inv_eq_right_inv hi] at p
  exact p

theorem acts_scalar (hs : s ≠ 0) (hA : IsUnit A.det)
    (hx : Gen S (diag₁ x)) : acts S s A (x • (1 : R₂)) := by
  rw [acts, frame, Matrix.mul_smul, Matrix.smul_mul, mul_one, lift_right hA,
    inside_scalar hs]
  exact gen_scalar hx

theorem frame_W (M : R₂) : frame W M = swap * M * swap := by
  rw [frame, Matrix.inv_eq_right_inv W_sq, lift_W]
theorem frame_U (i : ℤ) (M : R₂) : frame (U i) M = up i * M * up (-(i : F)) := by
  have eq : U i * U (-i) = 1 := by rw [U_mul, add_neg_cancel, U_zero]
  rw [frame, Matrix.inv_eq_right_inv eq, lift_U, lift_U, Int.cast_neg]
theorem frame_N (M : R₂) :
    frame (d₁ (-1)) M = diag₁ (-1) * M * diag₁ (-1) := by
  have e : d₁ (-1) * d₁ (-1) = 1 := by rw [d₁_mul, neg_mul_neg, one_mul, one_d₁]
  rw [frame, Matrix.inv_eq_right_inv e, lift_d₁, Int.cast_neg, Int.cast_one]

theorem up_zero : up 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [up]
theorem lo_zero : lo 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo]
theorem acts_up_neg (hs : s ≠ 0) (hn : ∀ x ∈ S, x ≠ 0) (hA : IsUnit A.det)
    (h : acts S s A (up x)) : acts S s A (up (-x)) :=
  acts_flip hs hn hA h (by rw [up_mul, add_neg_cancel, up_zero])
theorem acts_lo_neg (hs : s ≠ 0) (hn : ∀ x ∈ S, x ≠ 0) (hA : IsUnit A.det)
    (h : acts S s A (lo x)) : acts S s A (lo (-x)) :=
  acts_flip hs hn hA h (by rw [lo_mul, add_neg_cancel, lo_zero])

theorem acts_up_int (hs : s ≠ 0) (hn : ∀ x ∈ S, x ≠ 0) (hA : IsUnit A.det)
    (h : acts S s A (up s)) (k : ℤ) : acts S s A (up (k * s)) := by
  induction k using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, zero_mul, up_zero, acts, frame_one hA, inside_one hs]
    exact gen_one
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← up_mul]
    exact acts_mul hs hA ih h
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, ← up_mul]
    exact acts_mul hs hA ih (acts_up_neg hs hn hA h)

structure Triangle (S : Set F) (s : F) (A : I₂) : Prop where
  top : acts S s A (up s)
  bot : acts S s A (lo s)
  scale : ∀ x ∈ S, acts S s A (diag₁ x)

structure FirstLevel (S : Set F) (s : F) : Prop where
  nz : s ≠ 0
  units : ∀ x ∈ S, x ≠ 0
  basic : 1 + s ∈ S
  forms : ∀ x ∈ S, ∃ i : ℤ, x = i * s + 1

theorem gen_linear_up (hs : 1+s ∈ S) (hn : 1+s ≠ 0) (a b : ℤ) :
    Gen S (up ((a:F) * s + b)) := by
  rw [show (a:F) * s + b = (1+s) * a + ↑(b-a) by push_cast; ring,
    ← up_mul, ← diag_up hn]
  exact ((Gen.pos hs).mul (gen_up _)).mul (Gen.neg hs) |>.mul (gen_up _)

theorem gen_linear_lo (hs : 1+s ∈ S) (hn : 1+s ≠ 0) (a b : ℤ) :
    Gen S (lo ((a:F) * s + b)) := by
  rw [← swap_up]
  exact (gen_W.mul (gen_linear_up hs hn a b)).mul gen_W

theorem Triangle.start (f : FirstLevel S s) : Triangle S s 1 := by
  have h : ∀ M : R₂, frame 1 M = M := by
    intro M
    simp [frame, lift_one]
  have hs := f.nz
  have hu : inside s (up s) = up 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [inside, up, diag₂, hs]
  have hl : inside s (lo s) = lo (s*s) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [inside, lo, diag₂, hs]
  constructor
  · rw [acts, h, hu]
    simpa using (gen_up (S:=S) 1)
  · rw [acts, h, hl, ← swap_up]
    have ht := f.units _ f.basic
    have gu := gen_linear_up f.basic ht 1 0
    simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero] at gu
    have g₁ := ((Gen.pos f.basic).mul gu).mul (Gen.neg f.basic)
    rw [diag_up ht] at g₁
    have g₂ := gen_linear_up f.basic ht (-1) 0
    have g₃ := g₁.mul g₂
    rw [up_mul, show (1+s)*s + ((↑(-1:ℤ):F)*s + ↑(0:ℤ)) = s*s by push_cast; ring] at g₃
    exact (gen_W.mul g₃).mul gen_W
  · intro x hx
    rw [acts, h, inside_diag hs]
    exact Gen.pos hx

theorem Triangle.transposed (f : FirstLevel S s) (hA : IsUnit A.det)
    (g : Triangle S s A) : Triangle S s (A * W) := by
  constructor
  · rw [acts, frame_comp hA W_unit, frame_W, swap_up]
    exact g.bot
  · rw [acts, frame_comp hA W_unit, frame_W, ← swap_up, ← mul_assoc, ← mul_assoc,
      swap_sq, one_mul, mul_assoc, swap_sq, mul_one]
    exact g.top
  · intro x hx
    have h := f.units x hx
    have gi := acts_flip f.nz f.units hA (g.scale x hx) (diag₁_right h)
    have hs := acts_scalar f.nz hA (Gen.pos hx)
    have e : diag₁ x⁻¹ * (x • (1 : R₂)) = diag₂ x := by
      rw [← diag_scalar, ← mul_assoc, diag₁_left h, one_mul]
    rw [acts, frame_comp hA W_unit, frame_W, swap_diag₁, ← e]
    exact acts_mul f.nz hA gi hs

theorem Triangle.signed (f : FirstLevel S s) (hA : IsUnit A.det)
    (g : Triangle S s A) : Triangle S s (A * d₁ (-1)) := by
  have hN : IsUnit (d₁ (-1)).det := by simp [d₁, det_fin_two]
  constructor
  · have e : frame (d₁ (-1)) (up s) = up (-s) := by
      rw [frame_N]; ext i j; fin_cases i <;> fin_cases j <;> simp [diag₁, up]
    rw [acts, frame_comp hA hN, e]
    exact acts_up_neg f.nz f.units hA g.top
  · have e : frame (d₁ (-1)) (lo s) = lo (-s) := by
      rw [frame_N]; ext i j; fin_cases i <;> fin_cases j <;> simp [diag₁, lo]
    rw [acts, frame_comp hA hN, e]
    exact acts_lo_neg f.nz f.units hA g.bot
  · intro x hx
    have e : frame (d₁ (-1)) (diag₁ x) = diag₁ x := by
      rw [frame_N, diag₁_mul, diag₁_mul]; simp
    rw [acts, frame_comp hA hN, e]
    exact g.scale x hx

end LaurentSteps.Farey
