import Mathlib

theorem Conjectures.Goldbach.Hpz48mAnnihilator : (by
  classical
  exact
    ∀ (n : ℕ) (B : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ) (D : Finset (Fin n)),
      (¬ ∃ b ∈ B, ∀ i ∉ D, x i = b i) ↔
        (∃ f : (Fin n → ℚ) →ₗ[ℚ] ℚ, f x = 1 ∧ (∀ b ∈ B, f b = 0) ∧
          ∀ y : Fin n → ℚ, (∀ i ∉ D, y i = 0) → f y = 0)) := by
  classical
  intro n B x D
  let res : (Fin n → ℚ) →ₗ[ℚ] ({i : Fin n // i ∉ D} → ℚ) :=
    { toFun := fun y i => y i.1
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  have hmem_ker : ∀ y : Fin n → ℚ, y ∈ LinearMap.ker res ↔ ∀ i ∉ D, y i = 0 := by
    intro y
    constructor
    · intro hy i hi
      exact congrFun hy ⟨i, hi⟩
    · intro hy
      ext ⟨i, hi⟩
      exact hy i hi
  let W : Submodule ℚ (Fin n → ℚ) := B ⊔ LinearMap.ker res
  have hmem_W : x ∈ W ↔ ∃ b ∈ B, ∀ i ∉ D, x i = b i := by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨b, hbB, y, hyK, rfl⟩
      refine ⟨b, hbB, fun i hi => ?_⟩
      have hy0 : y i = 0 := (hmem_ker y).mp hyK i hi
      simp [hy0]
    · rintro ⟨b, hbB, hxb⟩
      have hyK : x - b ∈ LinearMap.ker res := by
        rw [hmem_ker]
        intro i hi
        simp [hxb i hi]
      have hsum : b + (x - b) = x := by abel
      exact Submodule.mem_sup.mpr ⟨b, hbB, x - b, hyK, hsum⟩
  constructor
  · intro hno
    have hxW : x ∉ W := fun hx => hno (hmem_W.mp hx)
    let Q := (Fin n → ℚ) ⧸ W
    let q : Q := W.mkQ x
    have hq0 : q ≠ 0 := by
      intro h0
      exact hxW ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let bas := Module.Basis.ofVectorSpace ℚ Q
    have hex : ∃ i, bas.repr q i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr0 : bas.repr q = 0 := by
        ext i
        exact hall i
      exact hq0 (bas.repr.injective (by simpa using hrepr0))
    rcases hex with ⟨i, hi⟩
    let g : Q →ₗ[ℚ] ℚ := (bas.repr q i)⁻¹ • bas.coord i
    let f : (Fin n → ℚ) →ₗ[ℚ] ℚ := g.comp W.mkQ
    refine ⟨f, ?_, ?_, ?_⟩
    · simp only [f, g, LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        smul_eq_mul]
      exact inv_mul_cancel₀ hi
    · intro b hbB
      have hbW : b ∈ W := Submodule.mem_sup_left hbB
      have hmk0 : W.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hbW
      simp [f, hmk0]
    · intro y hy
      have hyK : y ∈ LinearMap.ker res := (hmem_ker y).mpr hy
      have hyW : y ∈ W := Submodule.mem_sup_right hyK
      have hmk0 : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hyW
      simp [f, hmk0]
  · rintro ⟨f, hfx, hfB, hfD⟩ ⟨b, hbB, hxb⟩
    have hy0 : ∀ i ∉ D, (x - b) i = 0 := fun i hi => by simp [hxb i hi]
    have h1 : f (x - b) = 0 := hfD (x - b) hy0
    rw [map_sub, hfx, hfB b hbB, sub_zero] at h1
    exact one_ne_zero h1
