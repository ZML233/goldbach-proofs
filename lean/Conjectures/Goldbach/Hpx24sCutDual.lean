import Mathlib

theorem Conjectures.Goldbach.Hpx24sCutDual : (by
  classical
  exact
    ∀ (r : ℕ) (V : Finset ℕ) (R : Fin r → ℕ → ℚ),
      (∀ c : Fin r → ℚ, (∀ y ∈ V, (∑ i, c i * R i y) = 0) → c = 0) →
      ∃ (s : Fin r → ℕ) (W : Fin r → Fin r → ℚ),
        Function.Injective s ∧ (∀ j, s j ∈ V) ∧
        ∀ (c : Fin r → ℚ) (i : Fin r), (∑ j, (∑ k, c k * R k (s j)) * W j i) = c i) := by
  classical
  intro r V R hind
  let v : { y // y ∈ V } → (Fin r → ℚ) := fun y k => R k y.1
  let M : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (Set.range v)
  have hM_top : M = ⊤ := by
    by_contra hne
    obtain ⟨N, hMN⟩ := Submodule.exists_isCompl M
    have hN_ne : N ≠ ⊥ := by
      intro hbot
      have hsup : M ⊔ N = ⊤ := hMN.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwN, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
    have hex_k : ∃ k₀ : Fin r, w k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex_k
    let projN : (Fin r → ℚ) →ₗ[ℚ] N := Submodule.projectionOnto N M hMN.symm
    let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj k₀).comp (N.subtype.comp projN)
    have hφ_zero : ∀ x ∈ M, φ x = 0 := by
      intro x hx
      have hp : projN x = 0 := Submodule.projectionOnto_apply_right hMN.symm ⟨x, hx⟩
      simp [φ, hp]
    have hφ_w : φ w ≠ 0 := by
      have hp : projN w = ⟨w, hwN⟩ := Submodule.projectionOnto_apply_left hMN.symm ⟨w, hwN⟩
      simpa [φ, hp] using hk₀
    let c : Fin r → ℚ := fun k => φ (Pi.single k 1)
    have hc_zero : ∀ y ∈ V, (∑ i, c i * R i y) = 0 := by
      intro y hy
      have hvy : v ⟨y, hy⟩ = ∑ i : Fin r, R i y • Pi.single i (1 : ℚ) := by
        ext k
        simp [v, Finset.sum_apply, Pi.single_apply]
      have hmem : v ⟨y, hy⟩ ∈ M := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      have h0 : φ (v ⟨y, hy⟩) = 0 := hφ_zero _ hmem
      rw [hvy, map_sum] at h0
      simpa [c, map_smul, smul_eq_mul, mul_comm] using h0
    have hc_eq : c = 0 := hind c hc_zero
    have hφ_w_zero : φ w = 0 := by
      have hw_sum : w = ∑ i : Fin r, w i • Pi.single i (1 : ℚ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hw_sum, map_sum]
      simp [map_smul, show ∀ i, φ (Pi.single i 1) = 0 from fun i => congrFun hc_eq i]
    exact hφ_w hφ_w_zero
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℚ (Set.range v)
  change Submodule.span ℚ B = M at hB_span
  rw [hM_top] at hB_span
  have hB_fin : B.Finite := (Set.finite_range v).subset hB_sub
  letI : Fintype B := hB_fin.fintype
  let bas : Module.Basis B ℚ (Fin r → ℚ) :=
    Module.Basis.mk hB_ind (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span])
  have hcardB : Fintype.card B = r := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  have hex_y : ∀ j : Fin r, ∃ y : { y // y ∈ V }, v y = (e j).1 := fun j =>
    hB_sub (e j).2
  let y_fn : Fin r → { y // y ∈ V } := fun j => (hex_y j).choose
  have hy_spec : ∀ j : Fin r, v (y_fn j) = (e j).1 := fun j => (hex_y j).choose_spec
  let s : Fin r → ℕ := fun j => (y_fn j).1
  have hs_mem : ∀ j, s j ∈ V := fun j => (y_fn j).2
  have hs_inj : Function.Injective s := by
    intro j₁ j₂ heq
    have hy_eq : y_fn j₁ = y_fn j₂ := Subtype.ext heq
    have hv_eq : (e j₁).1 = (e j₂).1 := by rw [← hy_spec j₁, ← hy_spec j₂, hy_eq]
    exact e.injective (Subtype.ext hv_eq)
  let A : Matrix (Fin r) (Fin r) ℚ := Matrix.of (fun k j => R k (s j))
  have hA_inj : Function.Injective A.transpose.mulVec := by
    intro c₁ c₂ heq
    have hzero : A.transpose.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    have hcoeff : ∀ j : Fin r, ∑ k, (c₁ - c₂) k * R k (s j) = 0 := by
      intro j
      have hj := congrFun hzero j
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hj
    have hvan : ∀ x ∈ (⊤ : Submodule ℚ (Fin r → ℚ)), ∑ k, (c₁ - c₂) k * x k = 0 := by
      rw [← hB_span]
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro x hxB
        let b : B := ⟨x, hxB⟩
        let j : Fin r := e.symm b
        have hxj : v (y_fn j) = x := by
          rw [hy_spec j]
          simp [j, b]
        have := hcoeff j
        simpa [v, s, ← hxj] using this
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro a x _ hx
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ k, (c₁ - c₂) k * (a * x k)
            = a * ∑ k, (c₁ - c₂) k * x k := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _; ring
          _ = 0 := by rw [hx, mul_zero]
    have hsub0 : c₁ - c₂ = 0 := by
      ext k
      have := hvan (Pi.single k 1) trivial
      simpa [Pi.single_apply] using this
    exact sub_eq_zero.mp hsub0
  have hAT_unit : IsUnit A.transpose.det := by
    have hlin_inj : Function.Injective (Matrix.toLin' A.transpose) := hA_inj
    have hlin_bij := LinearMap.injective_iff_surjective.mp hlin_inj
    have hker : LinearMap.ker (Matrix.toLin' A.transpose) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hlin_inj
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v₀, hv₀_ne, hv₀_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have : v₀ = 0 := hA_inj (by rw [hv₀_mul, Matrix.mulVec_zero])
    exact hv₀_ne this
  have hA_unit : IsUnit A.det := by
    rwa [← Matrix.det_transpose]
  let W : Matrix (Fin r) (Fin r) ℚ := A⁻¹
  have hAW : A * W = 1 := Matrix.mul_nonsing_inv A hA_unit
  refine ⟨s, fun j i => W j i, hs_inj, hs_mem, ?_⟩
  intro c i
  calc ∑ j, (∑ k, c k * R k (s j)) * W j i
      = ∑ j, ∑ k, c k * (A k j * W j i) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          simp only [A, Matrix.of_apply]
          ring
    _ = ∑ k, c k * (∑ j, A k j * W j i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
    _ = ∑ k, c k * (1 : Matrix (Fin r) (Fin r) ℚ) k i := by
          apply Finset.sum_congr rfl
          intro k _
          have hki := congrFun (congrFun hAW k) i
          simpa [Matrix.mul_apply] using congrArg (fun z => c k * z) hki
    _ = c i := by
          simp [Matrix.one_apply]
