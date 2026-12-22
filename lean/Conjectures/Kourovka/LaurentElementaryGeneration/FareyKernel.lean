import Conjectures.Kourovka.LaurentElementaryGeneration.FareyTriangle

noncomputable section
namespace LaurentSteps.Farey
open Matrix

variable {S : Set F} {A : I₂} {s : F}

theorem triangle_identity (s : F) (h : 1 + s ≠ 0) :
    frame (U 1) (lo s) =
      ((1 + s)⁻¹ • (1 : R₂)) * ((diag₁ (1+s) * lo s) * (up (-s) * diag₁ (1+s))) := by
  rw [frame_U, Int.cast_one, Matrix.smul_mul, one_mul]
  symm
  apply (inv_smul_eq_iff₀ h).mpr
  ext i j; fin_cases i <;> fin_cases j <;> simp [up, lo, diag₁] <;> ring

theorem Triangle.step (f : FirstLevel S s) (hA : IsUnit A.det)
    (g : Triangle S s A) : Triangle S s (A * U 1) := by
  constructor
  · have e : frame (U 1) (up s) = up s := by
      rw [frame_U, up_mul, up_mul]
      congr 1
      ring
    rw [acts, frame_comp hA (U_unit 1), e]
    exact g.top
  · have h := f.units _ f.basic
    have h₁ := acts_mul f.nz hA (g.scale _ f.basic) g.bot
    have h₂ := acts_mul f.nz hA (acts_up_neg f.nz f.units hA g.top) (g.scale _ f.basic)
    have h₃ := acts_scalar f.nz hA (Gen.neg f.basic)
    rw [acts, frame_comp hA (U_unit 1), triangle_identity _ h]
    exact acts_mul f.nz hA h₃ (acts_mul f.nz hA h₁ h₂)
  · intro x hx
    obtain ⟨i,hi⟩ := f.forms x hx
    have e : frame (U 1) (diag₁ x) = up (-(i : F) * s) * diag₁ x := by
      rw [frame_U, Int.cast_one, hi]
      ext a b; fin_cases a <;> fin_cases b <;> simp [up, diag₁]
    have k := acts_up_int f.nz f.units hA g.top (-i)
    rw [Int.cast_neg] at k
    rw [acts, frame_comp hA (U_unit 1), e]
    exact acts_mul f.nz hA k (g.scale _ hx)

theorem first_all (f : FirstLevel S s) (A : I₂) (hA : IsUnit A.det) :
    Triangle S s A :=
  basis_induction (Triangle S s) (Triangle.start f) (fun _ hu p => Triangle.transposed f hu p)
    (fun _ hu p => Triangle.signed f hu p) (fun _ hu p => Triangle.step f hu p) A hA

theorem lower_inside (hs : s ≠ 0) (hu : 1+s ∈ S) (hn : 1+s ≠ 0)
    (hA : IsUnit A.det) (h : A 0 1 = 0) : Gen S (inside s (liftZ A)) := by
  obtain ⟨h₁, h₂⟩ := int_upper hA h
  have hL : ∀ q : ℤ, Gen S (inside s (liftZ (L q))) := by
    intro q
    have e : inside s (liftZ (L q)) = lo ((q:F) * s + ↑(0:ℤ)) := by
      rw [lift_L]
      ext i j; fin_cases i <;> fin_cases j <;> simp [inside, diag₂, lo, hs, mul_comm]
    rw [e]
    exact gen_linear_lo hu hn q 0
  let B := d₁ (A 0 0) * d₂ (A 1 1)
  have hd : IsUnit B.det := by
    simp [B, d₁, d₂, det_fin_two, h₁.mul h₂]
  have he : inside s (liftZ B) = liftZ B := by
    dsimp [B]
    rw [lift_mul, lift_d₁, lift_d₂]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [inside, diag₁, diag₂, hs, mul_left_comm, mul_comm]
  have eq : A = B * L (A 1 1 * A 1 0) := by
    have ww : W * d₁ (A 1 1) * W = d₂ (A 1 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, d₁, d₂]
    simpa [B, mul_assoc, ← ww] using int_lower_form hA h
  rw [eq, lift_mul, inside_mul hs, he]
  exact (Gen.fixed _ hd).mul (hL _)

end LaurentSteps.Farey
