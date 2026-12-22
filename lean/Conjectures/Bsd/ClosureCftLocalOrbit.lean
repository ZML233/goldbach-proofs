import Mathlib

open Filter Topology NormedSpace

theorem Conjectures.Bsd.ClosureCftLocalOrbit : (
by classical exact ∀ {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L] [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [CompleteSpace L] (hr : 0 < (NormedSpace.expSeries K L).radius) {T : Set L} (ht : T ∈ nhds 1), ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ Additive Lˣ), Function.Injective r ∧ Set.range (fun x => Additive.toMul (r x)) ∈ nhds 1 ∧ (∀ x, ((Additive.toMul (r x) : Lˣ) : L) ∈ T) ∧ ∀ g x, Additive.toMul (r (fun h => x (g⁻¹ * h))) = g • Additive.toMul (r x)
) := by
  intro K L _ _ _ _ _ _ _ _ _ hr T ht
  classical
  let φ : (Gal(L/K) → K) ≃ₗ[K] L := (IsGalois.normalBasis K L).equivFun.symm
  have hφ : ∀ (g : Gal(L/K)) (y : Gal(L/K) → K), φ (fun h => y (g⁻¹ * h)) = g (φ y) := by
    intro g y
    simp only [φ, Module.Basis.equivFun_symm_apply, map_sum, map_smul]
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    rw [IsGalois.normalBasis_apply (g * h), IsGalois.normalBasis_apply h, AlgEquiv.mul_apply]
  let φc : (Gal(L/K) → K) ≃L[K] L := φ.toContinuousLinearEquiv
  have hφc : ∀ y, φc y = φ y := fun y => rfl
  have hs : HasStrictFDerivAt (NormedSpace.exp : L → L)
      ((ContinuousLinearEquiv.refl K L : L →L[K] L)) 0 := by
    convert hasStrictFDerivAt_exp_zero_of_radius_pos hr using 1
    ext x
    simp
  let Φ := hs.toOpenPartialHomeomorph NormedSpace.exp
  have hΦ : ∀ z, Φ z = NormedSpace.exp z := fun z => rfl
  have hsrc : Φ.source ∈ 𝓝 (0 : L) := Φ.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source
  have hball : Metric.eball (0 : L) (expSeries K L).radius ∈ 𝓝 (0 : L) := Metric.eball_mem_nhds 0 hr
  have hT : NormedSpace.exp ⁻¹' T ∈ 𝓝 (0 : L) :=
    hs.continuousAt.preimage_mem_nhds (by rwa [NormedSpace.exp_zero])
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hsrc hball) hT)
  set ρ : ℝ := δ / (‖(φc : (Gal(L/K) → K) →L[K] L)‖ + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  let A : AddSubgroup K := (IsUltrametricDist.ball_openAddSubgroup K hρ : AddSubgroup K)
  have hA : ∀ c : K, c ∈ A ↔ ‖c‖ < ρ := fun c => mem_ball_zero_iff
  let ι : (Gal(L/K) → A) → (Gal(L/K) → K) := fun x g => (x g : K)
  have hι : ∀ x, ‖ι x‖ < ρ := fun x => (pi_norm_lt_iff hρ).2 fun g => (hA _).1 (x g).2
  have hsmall : ∀ x, φ (ι x) ∈ Metric.ball (0 : L) δ := by
    intro x
    rw [Metric.mem_ball, dist_zero_right, ← hφc]
    calc ‖φc (ι x)‖ ≤ ‖(φc : (Gal(L/K) → K) →L[K] L)‖ * ‖ι x‖ :=
          (φc : (Gal(L/K) → K) →L[K] L).le_opNorm _
      _ ≤ ‖(φc : (Gal(L/K) → K) →L[K] L)‖ * ρ :=
          mul_le_mul_of_nonneg_left (hι x).le (norm_nonneg _)
      _ < δ := by
          rw [hρdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (φc : (Gal(L/K) → K) →L[K] L)]
  have hB : ∀ x, φ (ι x) ∈ Φ.source ∧ φ (ι x) ∈ Metric.eball (0 : L) (expSeries K L).radius ∧
      NormedSpace.exp (φ (ι x)) ∈ T := fun x => by
    have h := hδB (hsmall x)
    exact ⟨h.1.1, h.1.2, h.2⟩
  let U : (Gal(L/K) → A) → Lˣ := fun x =>
    (NormedSpace.isUnit_exp_of_mem_ball (𝕂 := K) (hB x).2.1).unit
  have hU : ∀ x, (U x : L) = NormedSpace.exp (φ (ι x)) := fun x => IsUnit.unit_spec _
  have hιadd : ∀ x y, ι (x + y) = ι x + ι y := fun x y => rfl
  let r : (Gal(L/K) → A) →+ Additive Lˣ := AddMonoidHom.mk' (fun x => Additive.ofMul (U x)) (by
    intro x y
    rw [← ofMul_mul]
    congr 1
    apply Units.ext
    rw [Units.val_mul, hU, hU, hU, hιadd, map_add]
    exact NormedSpace.exp_add_of_mem_ball (𝕂 := K) (hB x).2.1 (hB y).2.1)
  have hr' : ∀ x, Additive.toMul (r x) = U x := fun x => rfl
  refine ⟨A, r, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 : U x = U y := by rw [← hr', ← hr', hxy]
    have h2 : NormedSpace.exp (φ (ι x)) = NormedSpace.exp (φ (ι y)) := by rw [← hU, ← hU, h1]
    have h3 : φ (ι x) = φ (ι y) := Φ.injOn (hB x).1 (hB y).1 (by rw [hΦ, hΦ]; exact h2)
    have h4 : ι x = ι y := φ.injective h3
    funext g
    exact Subtype.ext (congrFun h4 g)
  · have hcn : φc '' Metric.ball (0 : Gal(L/K) → K) ρ ∈ 𝓝 (0 : L) := by
      have ho : IsOpen (φc '' Metric.ball (0 : Gal(L/K) → K) ρ) :=
        φc.toHomeomorph.isOpenMap _ Metric.isOpen_ball
      exact ho.mem_nhds ⟨0, Metric.mem_ball_self hρ, map_zero φc⟩
    have hW : NormedSpace.exp '' (φc '' Metric.ball (0 : Gal(L/K) → K) ρ) ∈ 𝓝 (1 : L) := by
      have hm := hs.map_nhds_eq_of_equiv
      rw [NormedSpace.exp_zero] at hm
      rw [← hm]
      exact image_mem_map hcn
    rw [(Units.isOpenEmbedding_val).isInducing.nhds_eq_comap, Units.val_one]
    refine Filter.mem_comap.mpr ⟨_, hW, ?_⟩
    rintro u ⟨z, ⟨y, hy, rfl⟩, hz⟩
    have hyc : ∀ g, ‖y g‖ < ρ := (pi_norm_lt_iff hρ).1 (mem_ball_zero_iff.mp hy)
    refine ⟨fun g => ⟨y g, (hA _).2 (hyc g)⟩, ?_⟩
    apply Units.ext
    show ((Additive.toMul (r (fun g => ⟨y g, (hA _).2 (hyc g)⟩)) : Lˣ) : L) = u
    rw [hr', hU]
    exact hz
  · intro x
    rw [hr', hU]
    exact (hB x).2.2
  · intro g x
    rw [hr', hr']
    apply Units.ext
    have hsm : ((g • U x : Lˣ) : L) = g (U x : L) := by simp
    rw [hsm, hU, hU]
    have hg : Continuous g := g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := K) g hg _ (hB x).2.1]
    congr 1
    exact hφ g (ι x)
