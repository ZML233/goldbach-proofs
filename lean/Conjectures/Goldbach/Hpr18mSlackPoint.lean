import Mathlib

open Matrix Module
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Hpr18mSlackPoint : (by
  classical
  exact
    ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℚ), C.PosSemidef →
    let B := fun x y : Fin n → ℚ => ∑ i, ∑ j, x i * C i j * y j

    ∀ v : Fin n → ℚ, v ≠ 0 →
    let L := fun x : Fin n → ℚ => ∑ i, v i * x i
    ∃ (q : ℚ) (y : Fin n → ℚ), L y = 1 ∧ B y y = q ∧
      (∀ x, L x = 1 → q ≤ B x x ∧
        ((B x x = q) ↔ (∀ i, (∑ j, C i j * x j) = q * v i))) ∧
      ∀ t : ℚ, ((∀ x, t * (L x)^2 ≤ B x x) ↔ t ≤ q)) := by

  classical
  intro n C hc B v hv L
  have ev (x y) : B x y = x ⬝ᵥ (C *ᵥ y) := by
    simp [B, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have vl (x) : L x = v ⬝ᵥ x := rfl
  have sym (x y : Fin n → ℚ) : (C *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (C *ᵥ y) := by
    have h : C.transpose = C := by simpa [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, h]
  have pos (x) : 0 ≤ B x x := by
    rw [ev]
    simpa using hc.dotProduct_mulVec_nonneg x
  have ker (x) : B x x = 0 ↔ C *ᵥ x = 0 := by
    rw [ev]
    simpa using (hc.dotProduct_mulVec_zero_iff (x:=x))
  let A := C.mulVecLin
  have dj : Disjoint (LinearMap.range A) (LinearMap.ker A) := by
    apply Submodule.disjoint_def.mpr
    rintro x ⟨u,rfl⟩ hx
    have hz : C *ᵥ (C *ᵥ u) = 0 := hx
    apply dotProduct_self_eq_zero.mp
    change (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = 0
    rw [sym,hz,dotProduct_zero]
  have full : LinearMap.range A ⊔ LinearMap.ker A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.ker A)
    rw [dj.eq_bot,LinearMap.finrank_range_add_finrank_ker] at e
    simpa using e
  obtain ⟨p,⟨u,rfl⟩,w,hk,h⟩ := Submodule.mem_sup.mp (show v ∈
    LinearMap.range A ⊔ LinearMap.ker A by rw [full]; trivial)
  change C *ᵥ w = 0 at hk
  change C *ᵥ u + w = v at h
  have dir : ∃ (z : Fin n → ℚ) (a : ℚ), L z ≠ 0 ∧ C *ᵥ z = a • v := by
    by_cases hw : w = 0
    · rw [hw,add_zero] at h
      refine ⟨u,1,?_,by simpa using h⟩
      intro e
      have eu : B u u = 0 := by rw [ev,h,dotProduct_comm]; exact e
      exact hv (h.symm.trans ((ker u).mp eu))
    · refine ⟨w,0,?_,by simpa using hk⟩
      rw [vl,← h,add_dotProduct,sym,hk,dotProduct_zero,zero_add]
      exact fun e => hw (dotProduct_self_eq_zero.mp e)
  obtain ⟨z,a,nz,ez⟩ := dir
  let y := (L z)⁻¹ • z
  let q := (L z)⁻¹ * a
  have ly : L y = 1 := by
    unfold y
    rw [vl,dotProduct_smul,smul_eq_mul,← vl,inv_mul_cancel₀ nz]
  have cy : C *ᵥ y = q • v := by
    unfold y q
    rw [mulVec_smul,ez,mul_smul]
  have byy : B y y = q := by
    rw [ev,cy,dotProduct_smul,smul_eq_mul,dotProduct_comm,← vl,ly,mul_one]
  have square (x : Fin n → ℚ) :
      B (x - L x • y) (x - L x • y) = B x x - q * (L x)^2 := by
    have e₁ : y ⬝ᵥ (C *ᵥ x) = q * L x := by
      rw [← sym,cy,smul_dotProduct,smul_eq_mul,vl]
    have e₂ : x ⬝ᵥ (C *ᵥ y) = q * L x := by
      rw [cy,dotProduct_smul,smul_eq_mul,dotProduct_comm,vl]
    rw [ev, mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,sub_dotProduct,
      sub_dotProduct,smul_dotProduct (L x) y (C *ᵥ x),
      smul_dotProduct (L x) y (C *ᵥ y),e₁,e₂,← ev y y,byy,← ev x x]
    simp only [smul_eq_mul]
    ring
  have lower (x : Fin n → ℚ) : q * L x ^ 2 ≤ B x x :=
    sub_nonneg.mp ((square x) ▸ pos (x - L x • y))
  refine ⟨q,y,ly,byy,?_,?_⟩
  · intro x lx
    have e := square x
    rw [lx,one_smul,one_pow,mul_one] at e
    refine ⟨by simpa [lx] using lower x,?_⟩
    rw [← sub_eq_zero,← e,ker,mulVec_sub,cy,sub_eq_zero]
    exact funext_iff
  · intro t
    constructor
    · intro ht
      simpa [ly,byy] using ht y
    · exact fun ht x => (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (lower x)
