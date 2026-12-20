import Mathlib

theorem Conjectures.Goldbach.Hpz28sPairFold : (by
  classical
  exact
    ∀ (p n k : ℕ) (C : Matrix (Fin p) (Fin n) ℚ) (W : Matrix (Fin n) (Fin k) ℚ),
      (∀ j, ∃ i, W i j ≠ 0) →
      (∀ i j l, W i j ≠ 0 → W i l ≠ 0 → j = l) →
      (∀ x, C.mulVec x = 0 → ∃ y, W.mulVec y = x) →
      C.rank + k = (C * W).rank + n) := by
  classical
  intro p n k C W hcols hsep hkernel
  let f := C.mulVecLin
  let g := W.mulVecLin
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext j
    obtain ⟨i, hi⟩ := hcols j
    have hrow (l : Fin k) (hl : l ≠ j) : W i l = 0 := by
      by_contra hn
      exact hl (hsep i j l hi hn).symm
    have hsum : W.mulVec v i = W i j * v j := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      rw [hrow l hl, zero_mul]
    have he : W.mulVec v i = 0 := congrFun hv i
    rw [hsum] at he
    exact (mul_eq_zero.mp he).resolve_left hi
  have hm : ∀ v ∈ LinearMap.ker (f.comp g), g v ∈ LinearMap.ker f := by
    intro v hv
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)
  let t : LinearMap.ker (f.comp g) →ₗ[ℚ] LinearMap.ker f := g.restrict hm
  have tb : Function.Bijective t := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      apply gi
      exact congrArg Subtype.val hvw
    · intro x
      have hx : C.mulVec (x : Fin n → ℚ) = 0 := LinearMap.mem_ker.mp x.property
      obtain ⟨v, hv⟩ := hkernel _ hx
      have hr : v ∈ LinearMap.ker (f.comp g) := by
        apply LinearMap.mem_ker.mpr
        change C.mulVec (W.mulVec v) = 0
        rw [hv, hx]
      refine ⟨⟨v, hr⟩, Subtype.ext ?_⟩
      exact hv
  have he := (LinearEquiv.ofBijective t tb).finrank_eq
  have hf := f.finrank_range_add_finrank_ker
  have hfg := (f.comp g).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf hfg
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul]
  change Module.finrank ℚ (LinearMap.range f) + k =
    Module.finrank ℚ (LinearMap.range (f.comp g)) + n
  omega
