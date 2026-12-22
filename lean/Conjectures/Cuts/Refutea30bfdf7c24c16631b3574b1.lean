import Mathlib

theorem Conjectures.Cuts.Refutea30bfdf7c24c16631b3574b1 : ¬ (by
  classical
  exact
    ∀ {X ι : Type} [Fintype ι]
        (act : (ℂ ≃ₐ[ℚ] ℂ) → X → X)
        (K : IntermediateField ℚ ℂ) [NumberField K]
        (D : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ D]
        (s : Set (X → ℂ)) (hs : Submodule.span ℂ s = D)
        (hsK : ∀ f ∈ s, ∀ g : ℂ ≃ₐ[ℚ] ℂ, (∀ x : K, g (x : ℂ) = x) → ∀ x, f (act g x) = g (f x))
        (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)
        (L : Nat.Primes → Type) [∀ p, NormedField (L p)] [∀ p, IsUltrametricDist (L p)]
        (Rep : ∀ p, (ℂ ≃+* L p) → Prop)
        (Q : ∀ p, (ℂ ≃+* L p) → IntermediateField ℚ ℂ)
        (t : ∀ p, (ℂ ≃+* L p) → X → ℂ)
        (ht : ∀ p ∈ S, ∀ e : ℂ ≃+* L p, Rep p e →
          t p e ∈ D ∧ ∀ g : ℂ ≃ₐ[ℚ] ℂ,
            (∀ x : (K ⊔ Q p e : IntermediateField ℚ ℂ), g (x : ℂ) = x) → ∀ x, t p e (act g x) = g (t p e x))
        (adelicCost : ℝ)
        (happrox : ∀ (a : ∀ p, (ℂ ≃+* L p) → ι → ℂ),
          (∀ p ∈ S, ∀ e : ℂ ≃+* L p, Rep p e → ∀ i, a p e i ∈ (K ⊔ Q p e)) →
          ∃ cK : ι → K,
            (∀ p ∈ S, ∀ e : ℂ ≃+* L p, Rep p e → ∀ i,
              ‖e ((cK i : ℂ) - a p e i)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p)) ∧
            (∀ p ∉ S, ∀ v : K →+* L p, ∀ i, ‖v (cK i)‖ ≤ 1) ∧
            (∀ σ : K →+* ℂ, ∀ i,
              ‖σ (cK i)‖ ≤ Real.exp (adelicCost + ∑ p ∈ S, (n p : ℝ) * Real.log (p.val : ℝ)))),
        ∃ f ∈ D,
          (∀ g : ℂ ≃ₐ[ℚ] ℂ, (∀ x : K, g (x : ℂ) = x) → ∀ x, f (act g x) = g (f x)) ∧
          (∀ p ∈ S, ∀ e : ℂ ≃+* L p, Rep p e → ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
            (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
            ‖e (f x - t p e x)‖ * w ≤ (p.val : ℝ)⁻¹ ^ (n p) * B) ∧
          (∀ p ∉ S, ∀ e : ℂ ≃+* L p, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
            (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) → ‖e (f x)‖ * w ≤ B) ∧
          (∀ e : ℂ ≃ₐ[ℚ] ℂ, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
            (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
            ‖e (f x)‖ * w ≤
              Real.exp (Real.log (Module.finrank ℂ D : ℝ) + (adelicCost + ∑ p ∈ S, (n p : ℝ) * Real.log (p.val : ℝ))) * B)) := by
  classical
  intro h
  -- A separate copy carries the trivial norm at both primes.
  suffices ∀ (E : Type) [NormedField E] (e : ℂ ≃+* E),
      (∀ x : E, x ≠ 0 → ‖x‖ = 1) → False by
    exact @this ℂ (AbsoluteValue.trivial : AbsoluteValue ℂ ℝ).toNormedField
      (RingEquiv.refl ℂ) (fun _ hx => AbsoluteValue.trivial_apply (S := ℝ) hx)
  intro E inst e hunit
  have hult : IsUltrametricDist E := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hxy : x + y = 0
    · simp [hxy, hunit x hx]
    rw [hunit _ hxy, hunit x hx]
    exact le_max_left _ _
  let K : IntermediateField ℚ ℂ := ⊥
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  let oneFun : Unit → ℂ := fun _ => 1
  let D : Submodule ℂ (Unit → ℂ) := Submodule.span ℂ {oneFun}
  have ho : oneFun ∈ D := Submodule.subset_span (Set.mem_singleton oneFun)
  let t (r : Nat.Primes) : Unit → ℂ := if r = p then 0 else oneFun
  have hqp : q ≠ p := by
    intro eq
    have hval : (3 : ℕ) = 2 := congrArg Subtype.val eq
    omega
  -- With no coefficient indices the approximation hypothesis is vacuous.
  have H := h (X := Unit) (ι := Empty) (fun _ x => x) K D {oneFun} rfl
    (by
      intro f hf g _ x
      obtain rfl := Set.mem_singleton_iff.mp hf
      simp [oneFun])
    {p, q} (fun _ => 1) (fun _ => E) (fun _ _ => True)
    (fun _ _ => K) (fun r _ => t r)
    (by
      intro r _ _ _
      by_cases hr : r = p
      · simp [t, hr]
      · simp [t, hr, ho, oneFun])
    0 (by
      intro a _
      refine ⟨Empty.elim, ?_, ?_, ?_⟩
      · intro _ _ _ _ i; exact i.elim
      · intro _ _ _ i; exact i.elim
      · intro _ i; exact i.elim)
  obtain ⟨f, _, _, hf, _, _⟩ := H
  have bound : ∀ b ∈ ({oneFun} : Set (Unit → ℂ)), ‖e (b ())‖ * 1 ≤ 1 := by
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    simp [oneFun]
  have h₀ := hf p (by simp) e trivial () (w := 1) (B := 1) zero_le_one zero_le_one bound
  have h₁ := hf q (by simp) e trivial () (w := 1) (B := 1) zero_le_one zero_le_one bound
  have hz : f () = 0 := by
    by_contra hne
    have hu := hunit (e (f ())) (by simpa using hne)
    have htp : t p = 0 := by simp [t]
    rw [htp, Pi.zero_apply, sub_zero, hu] at h₀
    norm_num [p] at h₀
  have htq : t q = oneFun := by simp [t, hqp]
  norm_num [htq, oneFun, hz, q] at h₁
