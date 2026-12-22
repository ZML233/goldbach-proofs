import Mathlib

theorem Conjectures.Bsd.ClosureCardIntegerMatrixKer : (by classical exact ∀ {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] {d : ℕ}, (∀ n : ℤ, n ≠ 0 → Nat.card {x : G // n • x = 0} = n.natAbs ^ d) → ∀ (A : Matrix ι ι ℤ), A.det ≠ 0 → Nat.card {x : ι → G // ∀ i, ∑ j, A i j • x j = 0} = A.det.natAbs ^ d) := by
  classical
  intro ι G _ _ _ d hG A hA
  let b : Module.Basis ι ℤ (ι → ℤ) := Pi.basisFun ℤ ι
  let f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := Matrix.toLin' A.transpose
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmul : A.transpose.mulVec v = 0 := hv
    have hdet : A.transpose.det • v = 0 := by
      have h1 : (A.transpose.adjugate * A.transpose).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
      rwa [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    funext i
    have hi : A.transpose.det * v i = 0 := congrFun hdet i
    have hdet_ne : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    exact (mul_eq_zero.mp hi).resolve_left hdet_ne
  let N : Submodule ℤ (ι → ℤ) := LinearMap.range f
  let e : (ι → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective f hf_inj
  have hrank : Module.finrank ℤ N = Module.finrank ℤ (ι → ℤ) := e.symm.finrank_eq
  have hcomp : N.subtype ∘ₗ e.toLinearMap = f := by
    ext v; rfl
  have hcardQ : Nat.card ((ι → ℤ) ⧸ N) = A.det.natAbs := by
    have h1 := Submodule.natAbs_det_equiv N e
    have h2 : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (ι → ℤ) →+ N) = f := by
      ext v; rfl
    rw [h2, LinearMap.det_toLin', Matrix.det_transpose] at h1
    exact h1.symm
  let a := N.smithNormalFormCoeffs b hrank
  let t := N.smithNormalFormTopBasis b hrank
  let ab := N.smithNormalFormBotBasis b hrank
  have hab_def := N.smithNormalFormBotBasis_def b hrank
  have ha_ne : ∀ i : ι, a i ≠ 0 := N.smithNormalFormCoeffs_ne_zero b hrank
  have hprod_eq : ∏ i : ι, (a i).natAbs = A.det.natAbs := by
    rw [← hcardQ]
    have hq := Nat.card_congr (N.quotientEquivPiZMod b hrank).toEquiv
    rw [hq, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (Nat.card_zmod (a i).natAbs).symm
  have hrow : ∀ (x : ι → G) (i : ι), (b.constr ℤ x) (f (b i)) = ∑ j : ι, A i j • x j := by
    intro x i
    have hfbi : f (b i) = fun j => A i j := by
      funext j
      simp [f, b, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hfbi, Module.Basis.constr_apply_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [b]
  have hker_iff_x : ∀ x : ι → G,
      (∀ i : ι, ∑ j : ι, A i j • x j = 0) ↔ (b.constr ℤ x).comp N.subtype = 0 := by
    intro x
    constructor
    · intro hx
      apply LinearMap.ext
      rintro ⟨_, ⟨v, rfl⟩⟩
      change (b.constr ℤ x) (f v) = 0
      have hcf : (b.constr ℤ x).comp f = 0 := by
        apply b.ext
        intro i
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hrow x i, hx i]
      exact LinearMap.congr_fun hcf v
    · intro hφ i
      rw [← hrow x i]
      exact LinearMap.congr_fun hφ ⟨f (b i), ⟨b i, rfl⟩⟩
  have hker_iff_t : ∀ φ : (ι → ℤ) →ₗ[ℤ] G,
      φ.comp N.subtype = 0 ↔ ∀ i : ι, a i • φ (t i) = 0 := by
    intro φ
    constructor
    · intro hφ i
      have h1 : φ (ab i : ι → ℤ) = 0 := LinearMap.congr_fun hφ (ab i)
      rw [hab_def i, map_zsmul] at h1
      exact h1
    · intro hφ
      apply ab.ext
      intro i
      change φ (ab i : ι → ℤ) = 0
      rw [hab_def i, map_zsmul]
      exact hφ i
  let e1 : {x : ι → G // ∀ i, ∑ j, A i j • x j = 0} ≃ {φ : (ι → ℤ) →ₗ[ℤ] G // φ.comp N.subtype = 0} :=
    { toFun := fun x => ⟨b.constr ℤ x.val, (hker_iff_x x.val).mp x.property⟩
      invFun := fun φ => ⟨(b.constr ℤ).symm φ.val, (hker_iff_x _).mpr (by simpa using φ.property)⟩
      left_inv := fun x => Subtype.ext ((b.constr ℤ).symm_apply_apply x.val)
      right_inv := fun φ => Subtype.ext ((b.constr ℤ).apply_symm_apply φ.val) }
  let e2 : {φ : (ι → ℤ) →ₗ[ℤ] G // φ.comp N.subtype = 0} ≃ (∀ i : ι, {g : G // a i • g = 0}) :=
    { toFun := fun φ i => ⟨φ.val (t i), (hker_iff_t φ.val).mp φ.property i⟩
      invFun := fun y => ⟨t.constr ℤ (fun i => (y i).val),
        (hker_iff_t _).mpr (fun i => by simp [(y i).property])⟩
      left_inv := fun φ => Subtype.ext (t.ext fun i => by simp)
      right_inv := fun y => funext fun i => Subtype.ext (by simp) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_pi]
  have hterm : ∀ i : ι, Nat.card {g : G // a i • g = 0} = (a i).natAbs ^ d :=
    fun i => hG (a i) (ha_ne i)
  simp_rw [hterm]
  rw [← hprod_eq, Finset.prod_pow]
