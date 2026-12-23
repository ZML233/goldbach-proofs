import Conjectures.Goldbach.Ogp16Subquotient.Hom
import Conjectures.Goldbach.Ogp16Subquotient.Realize

noncomputable section
namespace Subq
open Matrix ProfiniteInt SiegelSpace AbelianVariety Cyc

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem adjoint_identity (E : Matrix ι ι ℤ) (F : Matrix κ κ ℤ) (z : Matrix κ ι ℤ) :
    E * (E.adjugate * zᵀ * F) = E.det • (zᵀ * F) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul]

theorem adjoint_nonzero {E : Matrix ι ι ℤ} {F : Matrix κ κ ℤ} {z : Matrix κ ι ℤ}
    (hE : E.det ≠ 0) (hF : F.det ≠ 0) (hne : z ≠ 0) :
    E.adjugate * zᵀ * F ≠ 0 := by
  intro zero
  have h := adjoint_identity E F z
  rw [zero, Matrix.mul_zero, eq_comm, smul_eq_zero, or_iff_right hE] at h
  have w := congrArg (· * F.adjugate) h
  rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul,
    smul_eq_zero, or_iff_right hF] at w
  exact hne (by simpa using congrArg Matrix.transpose w)

theorem map_inj {x y : Matrix ι κ ℤ}
    (h : x.map (Int.cast : ℤ → ProfiniteInt) = y.map (↑)) : x = y := by
  ext i j
  exact Int.cast_injective (α := ProfiniteInt) (congrFun (congrFun h i) j)

set_option maxHeartbeats 900000 in
theorem adjoint_conj {E : Matrix ι ι ℤ} {F : Matrix κ κ ℤ} {z : Matrix κ ι ℤ}
    {u : Matrix ι ι ProfiniteInt} {v : Matrix κ κ ProfiniteInt}
    {r y : Matrix ι κ ℤ} {c : ProfiniteInt}
    (he : E.det ≠ 0) (hu : IsUnit u) (hv : IsUnit v)
    (eu : uᵀ * E.map (↑) * u = c • E.map (Int.cast : ℤ → ProfiniteInt))
    (fv : vᵀ * F.map (↑) * v = c • F.map (Int.cast : ℤ → ProfiniteInt))
    (hz : v * z.map (↑) = z.map (↑) * u)
    (hr : E * r = E.det • (zᵀ * F))
    (hy : u * r.map (↑) = y.map (↑) * v) : y = r := by
  let i : ℤ → ProfiniteInt := (↑)
  have hr' : E.map i * r.map i = (E.det : ProfiniteInt) • ((z.map i)ᵀ * F.map i) := by
    dsimp only [i]
    rw [← map_mul_intCast, hr, ← transpose_map, ← map_mul_intCast]
    ext a b
    simp [smul_eq_mul]
  have tr : uᵀ * (z.map i)ᵀ = (z.map i)ᵀ * vᵀ := by
    rw [← transpose_mul, ← transpose_mul]
    exact congrArg Matrix.transpose hz.symm
  change v * z.map i = z.map i * u at hz
  change u * r.map i = y.map i * v at hy
  change uᵀ * E.map i * u = c • E.map i at eu
  change vᵀ * F.map i * v = c • F.map i at fv
  have h : uᵀ * (E.map i * y.map i) * v = uᵀ * (E.map i * r.map i) * v := by
    calc _ = c • (E.map i * r.map i) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hy, ← Matrix.mul_assoc (E.map i),
              ← Matrix.mul_assoc, ← Matrix.mul_assoc, eu, Matrix.smul_mul]
      _ = _ := by
            rw [hr', Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc uᵀ, tr,
              Matrix.mul_assoc (z.map i)ᵀ, Matrix.mul_assoc (z.map i)ᵀ, fv,
              Matrix.mul_smul, smul_comm]
  have := ((isUnit_transpose _).2 hu).invertible
  have := hv.invertible
  have eq := congrArg (fun M ↦ (uᵀ)⁻¹ * (M * v⁻¹)) h
  simp only [mul_inv_cancel_right_of_invertible, inv_mul_cancel_left_of_invertible] at eq
  have int : E * y = E * r := map_inj (by rw [map_mul_intCast, map_mul_intCast]; exact eq)
  have cancel := congrArg (E.adjugate * ·) int
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at cancel
  exact smul_right_injective _ he cancel

variable {K : Type} [Field K] [Algebra K ℂ] {A B : AbelianVariety K}

theorem dual_exists {e : CP A →+ CP B} (he : Realized e) (eq : Equiv e) (ne : e ≠ 0) :
    ∃ f : CP B →+ CP A, Equiv f ∧ f ≠ 0 := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨a⟩ := A.exists_finiteMorphismToProj
  obtain ⟨b⟩ := B.exists_finiteMorphismToProj
  let E := a.riemannForm
  let F := b.riemannForm
  have hE := a.ample.isRiemannForm
  have hF := b.ample.isRiemannForm
  let r := E.adjugate * zᵀ * F
  obtain ⟨f,hf⟩ := realize B A r
  have real : Realized f :=
    ⟨r, ((hE.isComplexTorusHom_dual.adjugate hE.det_ne_zero).mul hz.transpose).mul
      hF.isComplexTorusHom_dual,hf⟩
  refine ⟨f, ?_, ?_⟩
  · intro σ x
    obtain ⟨w,hw,hc⟩ := real.conj σ
    have hy := tate_comm hf hc σ (fun t ↦ by rw [conj_apply, inv_smul_smul])
    have u := a.isTorusMarking σ
    have v := b.isTorusMarking σ
    have same : w = r := adjoint_conj hE.det_ne_zero (u.isUnit hE.det_ne_zero)
      (v.isUnit hF.det_ne_zero) u.map_form v.map_form (tate_comm h h σ (eq σ))
      (adjoint_identity E F z) hy
    subst w
    have val := DFunLike.congr_fun (hc.unique hf) (σ • x)
    rwa [conj_apply, inv_smul_smul] at val
  · intro zero
    have comm := tate_comm hf (zero_acts (A := B) (B := A)) 1 (by simp [zero])
    erw [map_one, map_one, Matrix.one_mul, Matrix.mul_one] at comm
    have hn : z ≠ 0 := by
      intro h0
      subst z
      exact ne (h.unique zero_acts)
    exact adjoint_nonzero hE.det_ne_zero hF.det_ne_zero hn (map_inj comm)

end Subq
end
