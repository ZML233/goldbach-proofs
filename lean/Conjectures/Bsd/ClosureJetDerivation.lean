import Mathlib

theorem Conjectures.Bsd.ClosureJetDerivation : (by classical exact ∀ {K B : Type} [Field K] [CharZero K] [CommRing B] (j : B →+* K), Function.Injective j → ∀ (Jet : B → B → Prop), Jet 0 0 → Jet 1 0 → (∀ {x y a b : B}, Jet x a → Jet y b → Jet (x + y) (a + b)) → (∀ {x a : B}, Jet x a → Jet (-x) (-a)) → (∀ {x y a b : B}, Jet x a → Jet y b → Jet (x * y) (x * b + a * y)) → (∀ {a : B}, Jet 0 a → a = 0) → ∃ δ : Derivation ℤ K K, ∀ {x a : B}, Jet x a → δ (j x) = j a) := by
  classical
  intro K B _ _ _ j hj Jet h0 h1 hadd hneg hmul huniq
  have hjet_uniq : ∀ {x a b : B}, Jet x a → Jet x b → a = b := by
    intro x a b ha hb
    have hsub := hadd ha (hneg hb)
    rw [add_neg_cancel] at hsub
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using huniq hsub)
  let B₀ : Subring B :=
    ⟨⟨⟨⟨{x : B | ∃ a : B, Jet x a}, fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨x * b + a * y, hmul ha hb⟩⟩,
      ⟨0, h1⟩⟩,
      fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, hadd ha hb⟩, ⟨0, h0⟩⟩,
      fun ⟨a, ha⟩ => ⟨-a, hneg ha⟩⟩
  let j₀ : B₀ →+* K := j.comp B₀.subtype
  have hj₀ : Function.Injective j₀ := hj.comp Subtype.val_injective
  have : IsDomain B₀ := hj₀.isDomain
  let φ : B₀ →+* DualNumber K :=
    { toFun := fun x =>
        TrivSqZeroExt.inl (j x.val) + TrivSqZeroExt.inr (j (Classical.choose x.property))
      map_one' := by
        apply TrivSqZeroExt.ext
        · simp
        · have hc : Classical.choose (1 : B₀).property = 0 :=
            hjet_uniq (Classical.choose_spec (1 : B₀).property) h1
          simp [hc]
      map_mul' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp
        · have hx := Classical.choose_spec x.property
          have hy := Classical.choose_spec y.property
          have hxy := Classical.choose_spec (x * y).property
          have hc : Classical.choose (x * y).property =
              x.val * Classical.choose y.property + Classical.choose x.property * y.val :=
            hjet_uniq hxy (hmul hx hy)
          simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, hc, map_add, map_mul]
      map_zero' := by
        apply TrivSqZeroExt.ext
        · simp
        · have hc : Classical.choose (0 : B₀).property = 0 :=
            hjet_uniq (Classical.choose_spec (0 : B₀).property) h0
          simp [hc]
      map_add' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp
        · have hx := Classical.choose_spec x.property
          have hy := Classical.choose_spec y.property
          have hxy := Classical.choose_spec (x + y).property
          have hc : Classical.choose (x + y).property =
              Classical.choose x.property + Classical.choose y.property :=
            hjet_uniq hxy (hadd hx hy)
          simp [hc] }
  let F := FractionRing B₀
  let ι : F →+* K := IsFractionRing.lift hj₀
  have hφ_unit : ∀ y : nonZeroDivisors B₀, IsUnit (φ y.val) := by
    intro y
    have hy0 : y.val ≠ 0 := nonZeroDivisors.ne_zero y.property
    have hu0 : j y.val.val ≠ 0 := fun h => hy0 (hj₀ (by simpa [j₀] using h))
    set u := j y.val.val
    set v := j (Classical.choose y.val.property)
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl u⁻¹ + TrivSqZeroExt.inr (-(u⁻¹ * u⁻¹ * v)), ?_⟩
    apply TrivSqZeroExt.ext
    · simp [φ, u, hu0]
    · change TrivSqZeroExt.snd ((TrivSqZeroExt.inl u + TrivSqZeroExt.inr v) *
        (TrivSqZeroExt.inl u⁻¹ + TrivSqZeroExt.inr (-(u⁻¹ * u⁻¹ * v)))) = 0
      simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]
      field_simp [hu0]
      ring
  let ψ : F →+* DualNumber K := IsLocalization.lift hφ_unit
  letI : Algebra F K := ι.toAlgebra
  letI : Algebra F (DualNumber K) := ψ.toAlgebra
  have hfst_comp : (TrivSqZeroExt.fstHom ℤ K K).toRingHom.comp ψ = ι := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors B₀)
    ext x
    simp [ψ, ι, φ, j₀]
  let fstAlg : DualNumber K →ₐ[F] K :=
    { (TrivSqZeroExt.fstHom ℤ K K).toRingHom with
      commutes' := fun r => by
        change (TrivSqZeroExt.fstHom ℤ K K).toRingHom (ψ r) = ι r
        exact RingHom.congr_fun hfst_comp r }
  have hfst_surj : Function.Surjective fstAlg := fun k => ⟨TrivSqZeroExt.inl k, by simp [fstAlg]⟩
  let I : Ideal (DualNumber K) := RingHom.ker fstAlg.toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro u hu v hv
    rw [Ideal.mem_bot]
    have hu0 : TrivSqZeroExt.fst u = 0 := hu
    have hv0 : TrivSqZeroExt.fst v = 0 := hv
    apply TrivSqZeroExt.ext
    · simp [hu0, hv0]
    · simp [hu0, hv0]
  haveI : Algebra.FormallySmooth F K := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (A := K)
    let E := IntermediateField.adjoin F (Set.range ((↑) : s → K))
    have : CharZero E :=
      ⟨fun a b h => by simpa using congrArg (IntermediateField.val E) h⟩
    have : Algebra.IsAlgebraic E K := by
      have hts : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range ((↑) : s → K))) K := hs.isAlgebraic
      have hle : Algebra.adjoin F (Set.range ((↑) : s → K)) ≤ E.toSubalgebra :=
        Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin F _ hy)
      let incl : Algebra.adjoin F (Set.range ((↑) : s → K)) →+* E :=
        (Subalgebra.inclusion hle).toRingHom
      have hincl : Function.Injective incl := Subalgebra.inclusion_injective hle
      constructor
      intro x
      obtain ⟨p, hp0, hpx⟩ := hts.isAlgebraic x
      refine ⟨p.map incl, (Polynomial.map_ne_zero_iff hincl).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap E K).comp incl =
          algebraMap (Algebra.adjoin F (Set.range ((↑) : s → K))) K := rfl
      rw [hcomp_eq]
      exact hpx
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  let e : (DualNumber K ⧸ I) ≃ₐ[F] K := Ideal.quotientKerAlgEquivOfSurjective hfst_surj
  obtain ⟨sec, hsec⟩ := Algebra.FormallySmooth.comp_surjective F K I hI2 e.symm.toAlgHom
  have hsec_fst : ∀ k : K, TrivSqZeroExt.fst (sec k) = k := by
    intro k
    have hq : Ideal.Quotient.mk I (sec k) = e.symm k := AlgHom.congr_fun hsec k
    have hq' := congrArg e hq
    rw [AlgEquiv.apply_symm_apply] at hq'
    exact hq'
  let δ : Derivation ℤ K K :=
    { toFun := fun k => TrivSqZeroExt.snd (sec k)
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun n x => by
        simp only [zsmul_eq_mul, map_mul, map_intCast, DualNumber.snd_mul,
          TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_intCast, zero_mul, add_zero,
          RingHom.id_apply]
      map_one_eq_zero' := by
        change TrivSqZeroExt.snd (sec 1) = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun x y => by
        change TrivSqZeroExt.snd (sec (x * y)) = x • TrivSqZeroExt.snd (sec y) + y • TrivSqZeroExt.snd (sec x)
        rw [map_mul, DualNumber.snd_mul, hsec_fst x, hsec_fst y]
        simp only [smul_eq_mul]
        ring }
  refine ⟨δ, fun {x a} hxa => ?_⟩
  let x₀ : B₀ := ⟨x, ⟨a, hxa⟩⟩
  have hjx : j x = algebraMap F K (algebraMap B₀ F x₀) := by
    change j x = ι (algebraMap B₀ F x₀)
    simp [ι, j₀, x₀]
  have hsec_x : sec (j x) = φ x₀ := by
    rw [hjx, AlgHom.commutes]
    change ψ (algebraMap B₀ F x₀) = φ x₀
    exact IsLocalization.lift_eq hφ_unit x₀
  change TrivSqZeroExt.snd (sec (j x)) = j a
  rw [hsec_x]
  have hc : Classical.choose x₀.property = a := hjet_uniq (Classical.choose_spec x₀.property) hxa
  simp [φ, hc]
