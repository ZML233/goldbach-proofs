import Mathlib

theorem Conjectures.Bsd.ClosureSpherePositiveFunctional : (
by classical exact ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] (L : C(X, ℝ) →L[ℝ] ℝ), ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f : C(X, ℝ), L f = P f - N f
) := by
  intro X _ _ L
  have hpt : ∀ (h : C(X, ℝ)) (x : X), max (h x) 0 ≤ ‖h ⊔ 0‖ := by
    intro h x
    have h1 := ContinuousMap.norm_coe_le_norm (h ⊔ 0) x
    have e : (h ⊔ 0) x = max (h x) 0 := rfl
    rw [e, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at h1
    exact h1
  have hsub : ∀ f g : C(X, ℝ), ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
    intro f g
    rw [ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    have e : ((f + g) ⊔ 0) x = max (f x + g x) 0 := rfl
    rw [e, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h1 := hpt f x
    have h2 := hpt g x
    have h3 := le_max_left (f x) 0
    have h4 := le_max_left (g x) 0
    have h5 := le_max_right (f x) 0
    have h6 := le_max_right (g x) 0
    exact max_le (by linarith) (by linarith)
  have hsmul : ∀ (c : ℝ), 0 < c → ∀ f : C(X, ℝ), ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
    intro c hc f
    have e : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
      ext x
      show max (c * f x) 0 = c * max (f x) 0
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hparts : ∀ f : C(X, ℝ), ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
    intro f
    rw [ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    have h1 := hpt f x
    have h2 := hpt (-f) x
    have e : (-f) x = - f x := rfl
    rw [e] at h2
    rw [Real.norm_eq_abs]
    have h3 := le_max_left (f x) 0
    have h4 := le_max_left (-f x) 0
    have h5 := le_max_right (f x) 0
    have h6 := le_max_right (-f x) 0
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  set B : C(X, ℝ) × C(X, ℝ) → ℝ := fun p => ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖) with hB
  have hLn := L.opNorm_nonneg
  have B_hom : ∀ c : ℝ, 0 < c → ∀ p, B (c • p) = c * B p := by
    intro c hc p
    simp only [hB, Prod.smul_fst, Prod.smul_snd]
    rw [← smul_neg, hsmul c hc, hsmul c hc]
    ring
  have B_add : ∀ p q, B (p + q) ≤ B p + B q := by
    intro p q
    simp only [hB, Prod.fst_add, Prod.snd_add]
    have h1 := hsub p.1 q.1
    have h2 := hsub (-p.2) (-q.2)
    rw [neg_add]
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hLn
    linarith
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    LinearMap.ker (LinearMap.fst ℝ C(X, ℝ) C(X, ℝ) - LinearMap.snd ℝ C(X, ℝ) C(X, ℝ))
  have hD : ∀ p : D, (p : C(X, ℝ) × C(X, ℝ)).2 = (p : C(X, ℝ) × C(X, ℝ)).1 := by
    intro p
    have h := p.2
    simp only [D, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] at h
    exact (sub_eq_zero.1 h).symm
  let F : C(X, ℝ) × C(X, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap ∘ₗ (LinearMap.fst ℝ C(X, ℝ) C(X, ℝ)) ∘ₗ D.subtype⟩
  have hF : ∀ x : F.domain, F x ≤ B x := by
    intro x
    have h2 := hD x
    show L (x : C(X, ℝ) × C(X, ℝ)).1 ≤
      ‖L‖ * (‖(x : C(X, ℝ) × C(X, ℝ)).1 ⊔ 0‖ + ‖(-(x : C(X, ℝ) × C(X, ℝ)).2) ⊔ 0‖)
    rw [h2]
    have h3 := L.le_opNorm (x : C(X, ℝ) × C(X, ℝ)).1
    have h4 := le_abs_self (L (x : C(X, ℝ) × C(X, ℝ)).1)
    rw [Real.norm_eq_abs] at h3
    have h5 := mul_le_mul_of_nonneg_left (hparts (x : C(X, ℝ) × C(X, ℝ)).1) hLn
    linarith
  obtain ⟨G, hGF, hGB⟩ := exists_extension_of_le_sublinear F B B_hom B_add hF
  have hdiag : ∀ f : C(X, ℝ), G (f, f) = L f := by
    intro f
    have hm : ((f, f) : C(X, ℝ) × C(X, ℝ)) ∈ D := by
      simp [D]
    have := hGF ⟨(f, f), hm⟩
    exact this
  have hP : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ (G ∘ₗ LinearMap.inl ℝ C(X, ℝ) C(X, ℝ)) f := by
    intro f hf
    have h1 := hGB (-f, 0)
    have e1 : (-f) ⊔ 0 = (0 : C(X, ℝ)) := sup_eq_right.2 (neg_nonpos.2 hf)
    have e2 : (-(0 : C(X, ℝ))) ⊔ 0 = (0 : C(X, ℝ)) := by simp
    simp only [hB, e1, e2, norm_zero, add_zero, mul_zero] at h1
    have e3 : G (-f, 0) = - G (f, 0) := by
      rw [show ((-f, 0) : C(X, ℝ) × C(X, ℝ)) = -(f, 0) by simp, map_neg]
    show 0 ≤ G (f, 0)
    linarith
  have hN : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ (-(G ∘ₗ LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))) f := by
    intro f hf
    have h1 := hGB (0, f)
    have e1 : (-f) ⊔ 0 = (0 : C(X, ℝ)) := sup_eq_right.2 (neg_nonpos.2 hf)
    have e2 : (0 : C(X, ℝ)) ⊔ 0 = (0 : C(X, ℝ)) := by simp
    simp only [hB, e1, e2, norm_zero, add_zero, mul_zero] at h1
    show 0 ≤ -(G (0, f))
    linarith
  refine ⟨PositiveLinearMap.mk₀ _ hP, PositiveLinearMap.mk₀ _ hN, fun f => ?_⟩
  show L f = G (f, 0) - (-(G (0, f)))
  rw [← hdiag f, sub_neg_eq_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
