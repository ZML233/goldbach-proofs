import Mathlib

theorem Conjectures.Bsd.ClosureTilingBasisFundamentalDomain : (by classical exact ∀ {G : Type} [AddCommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → G →+ ℝ) (b : Module.Basis ι ℤ G) (v : ℝ), |(Matrix.of fun i j => e i (b j)).det| = Real.exp v → ∃ (base : Set (ι → ℝ)) (rad : ℝ), 1 ≤ rad ∧ (∀ y ∈ base, ‖y‖ ≤ rad) ∧ MeasurableSet base ∧ MeasureTheory.volume base = ENNReal.ofReal (Real.exp v) ∧ (∀ x : ι → ℝ, ∃! g : G, x - (fun i : ι => e i g) ∈ base) ∧ rad = 1 + ∑ j : ι, ‖(fun i : ι => e i (b j))‖) := by
  classical
  intro G _ ι _ _ e b v hdet
  let A : Matrix ι ι ℝ := Matrix.of fun i j => e i (b j)
  have hA_det : LinearMap.det A.toLin' = A.det := LinearMap.det_toLin' A
  have hA_ne : LinearMap.det A.toLin' ≠ 0 := by
    rw [hA_det]
    intro h0
    rw [h0, abs_zero] at hdet
    exact (Real.exp_pos v).ne' hdet.symm
  let f : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (A.toLin'.equivOfDetNeZero hA_ne).toContinuousLinearEquiv
  have hf_eq : ∀ y : ι → ℝ, f y = A.mulVec y := fun _ => rfl
  have hf_g : ∀ g : G, f (fun j => (b.equivFun g j : ℝ)) = fun i => e i g := by
    intro g
    funext i
    have hg : g = ∑ j : ι, b.equivFun g j • b j := (b.sum_equivFun g).symm
    conv_rhs => rw [hg]
    rw [map_sum]
    simp only [hf_eq, Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_zsmul, zsmul_eq_mul,
      mul_comm]
  have hf_symm_g : ∀ g : G, f.symm (fun i => e i g) = fun j => (b.equivFun g j : ℝ) := by
    intro g
    rw [← hf_g g, f.symm_apply_apply]
  let U : Set (ι → ℝ) := Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1)
  let base : Set (ι → ℝ) := f '' U
  let rad : ℝ := 1 + ∑ j : ι, ‖(fun i : ι => e i (b j))‖
  have hbase_mem : ∀ y : ι → ℝ, y ∈ base ↔ f.symm y ∈ U := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [f.symm_apply_apply]
    · intro hy; exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  have hrad_ge : 1 ≤ rad := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => norm_nonneg _)
  refine ⟨base, rad, hrad_ge, ?_, ?_, ?_, ?_, rfl⟩
  · rintro y ⟨x, hxU, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have hxi : f x i = ∑ j : ι, e i (b j) * x j := rfl
    rw [hxi]
    calc ‖∑ j : ι, e i (b j) * x j‖
        ≤ ∑ j : ι, ‖e i (b j) * x j‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖(fun k : ι => e k (b j))‖ := by
          apply Finset.sum_le_sum
          intro j _
          have hxj : 0 ≤ x j ∧ x j < 1 := hxU j (Set.mem_univ j)
          rw [norm_mul, Real.norm_of_nonneg hxj.1]
          have hcol : ‖e i (b j)‖ ≤ ‖(fun k : ι => e k (b j))‖ := norm_le_pi_norm _ i
          calc ‖e i (b j)‖ * x j ≤ ‖(fun k : ι => e k (b j))‖ * 1 :=
                mul_le_mul hcol (le_of_lt hxj.2) hxj.1 (norm_nonneg _)
            _ = ‖(fun k : ι => e k (b j))‖ := mul_one _
      _ ≤ 1 + ∑ j : ι, ‖(fun k : ι => e k (b j))‖ := le_add_of_nonneg_left zero_le_one
  · have hpre : base = f.symm ⁻¹' U := Set.ext hbase_mem
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage f.symm.continuous.measurable
  · have himg : base = A.toLin' '' U := rfl
    rw [himg, MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume A.toLin' U]
    have hvolU : MeasureTheory.volume U = 1 := by
      simp [U, MeasureTheory.volume_pi_pi, Real.volume_Ico]
    rw [hvolU, mul_one, hA_det, hdet]
  · intro x
    let g₀ : G := b.equivFun.symm (fun j => ⌊f.symm x j⌋)
    refine ⟨g₀, ?_, ?_⟩
    · dsimp only
      rw [hbase_mem, map_sub, hf_symm_g g₀]
      intro j _
      simp only [g₀, Pi.sub_apply, LinearEquiv.apply_symm_apply, Set.mem_Ico]
      constructor
      · linarith [Int.floor_le (f.symm x j)]
      · linarith [Int.lt_floor_add_one (f.symm x j)]
    · intro g hg
      rw [hbase_mem, map_sub, hf_symm_g g] at hg
      apply b.equivFun.injective
      funext j
      have hj := hg j (Set.mem_univ j)
      simp only [Pi.sub_apply, Set.mem_Ico] at hj
      have hfl : ⌊f.symm x j⌋ = b.equivFun g j := by
        rw [Int.floor_eq_iff]
        exact ⟨by linarith, by linarith⟩
      change b.equivFun g j = b.equivFun g₀ j
      dsimp only [g₀]
      rw [LinearEquiv.apply_symm_apply]
      exact hfl.symm
