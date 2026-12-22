import Mathlib

private lemma exists_rep_unitAddCircle (x : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| ≤ (1 : ℝ) / 2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t - (round t : ℝ), ?_, abs_sub_round t⟩
  change (((t - (round t : ℝ) : ℝ) : UnitAddCircle)) = (t : UnitAddCircle)
  rw [QuotientAddGroup.mk_sub]
  have h0 : (((round t : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    have h1 : (((round t : ℤ) : ℝ) : UnitAddCircle) = (round t : ℤ) • ((1 : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_zsmul]; simp
    rw [h1, AddCircle.coe_period, smul_zero]
  rw [h0, sub_zero]

private lemma norm_coe_unitAddCircle_le (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| := by
  rw [AddCircle.norm_eq]
  by_cases hr : |r| < 1 / 2
  · have h0 : round r = 0 := by
      rw [round_eq_zero_iff]
      rw [abs_lt] at hr
      exact ⟨by linarith, by linarith⟩
    simp [h0]
  · push Not at hr
    simpa using (abs_sub_round r).trans hr

private lemma extend_spaced_aux : ∀ (n : ℕ) {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Type} [AddCommGroup A],
    Module.finrank ℝ E ≤ n →
    (f : A →+ E) → (χ : A →+ UnitAddCircle) →
    (∀ a, ‖f a‖ < 16 ^ n → f a = 0 ∧ χ a = 0) →
    ∃ ψ : E →+ UnitAddCircle, (∀ a, ψ (f a) = χ a) ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ A _ hdim f χ hsp
    have hdim0 : Module.finrank ℝ E = 0 := Nat.le_zero.mp hdim
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    refine ⟨0, ?_, fun y => by simp [norm_nonneg]⟩
    intro a
    have hfa : f a = 0 := Subsingleton.elim _ _
    have hnorm : ‖f a‖ < (16 : ℝ) ^ 0 := by rw [hfa, norm_zero]; norm_num
    exact ((hsp a hnorm).2).symm
  | succ n ih =>
    intro E _ _ _ A _ hdim f χ hsp
    by_cases hzero : ∀ a : A, f a = 0
    · refine ⟨0, ?_, fun y => by simp [norm_nonneg]⟩
      intro a
      have hnorm : ‖f a‖ < (16 : ℝ) ^ (n + 1) := by rw [hzero a, norm_zero]; positivity
      exact ((hsp a hnorm).2).symm
    · push Not at hzero
      let S : Set ℝ := {r : ℝ | ∃ a : A, f a ≠ 0 ∧ r = ‖f a‖}
      have hSne : S.Nonempty := by
        obtain ⟨a, ha⟩ := hzero
        exact ⟨‖f a‖, a, ha, rfl⟩
      have hSbd : ∀ r ∈ S, (16 : ℝ) ^ (n + 1) ≤ r := by
        rintro r ⟨a, ha, rfl⟩
        by_contra hlt
        push Not at hlt
        exact ha (hsp a hlt).1
      let d : ℝ := sInf S
      have hd_ge : (16 : ℝ) ^ (n + 1) ≤ d := le_csInf hSne hSbd
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
      have hlt_32 : d < (3 / 2 : ℝ) * d := by linarith
      obtain ⟨r_v, ⟨a₀, ha₀_ne, rfl⟩, hv_lt⟩ := Real.lt_sInf_add_pos hSne (by linarith : 0 < (1 / 2 : ℝ) * d)
      have hv_lt' : ‖f a₀‖ < (3 / 2 : ℝ) * d := by linarith
      let v : E := f a₀
      have hv_ge : (16 : ℝ) ^ (n + 1) ≤ ‖v‖ := hSbd ‖v‖ ⟨a₀, ha₀_ne, rfl⟩
      have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_ge
      have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      obtain ⟨φ, hφ_norm, hφ_v⟩ := exists_dual_vector ℝ v hv_ne
      obtain ⟨r₀, hr₀_eq, hr₀_abs⟩ := exists_rep_unitAddCircle (χ a₀)
      let u : E →+ UnitAddCircle :=
        { toFun := fun y => ((r₀ / ‖v‖ * φ y : ℝ) : UnitAddCircle)
          map_zero' := by simp
          map_add' := fun x y => by
            simp only [map_add, mul_add]
            exact QuotientAddGroup.mk_add (N := AddSubgroup.zmultiples (1 : ℝ)) _ _ }
      have hu_a₀ : u v = χ a₀ := by
        change ((r₀ / ‖v‖ * φ v : ℝ) : UnitAddCircle) = χ a₀
        simp only [hφ_v, RCLike.ofReal_real_eq_id, id_eq]
        rw [div_mul_cancel₀ r₀ hv_ne]
        exact hr₀_eq
      have hu_norm : ∀ y : E, ‖u y‖ ≤ ‖y‖ / 2 := by
        intro y
        calc ‖u y‖ ≤ |r₀ / ‖v‖ * φ y| := norm_coe_unitAddCircle_le _
          _ = |r₀| / ‖v‖ * |φ y| := by
              rw [abs_mul, abs_div, abs_of_pos hv_pos]
          _ ≤ ((1 : ℝ) / 2) / ‖v‖ * (‖φ‖ * ‖y‖) := by
              have h1 : |r₀| / ‖v‖ ≤ ((1 : ℝ) / 2) / ‖v‖ :=
                div_le_div_of_nonneg_right hr₀_abs hv_pos.le
              have h2 : |φ y| ≤ ‖φ‖ * ‖y‖ := by
                simpa [Real.norm_eq_abs] using φ.le_opNorm y
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ ≤ ‖y‖ / 2 := by
              rw [hφ_norm, one_mul]
              have hv1 : (1 : ℝ) ≤ ‖v‖ := by
                have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
                linarith
              have hdiv : ((1 : ℝ) / 2) / ‖v‖ ≤ (1 : ℝ) / 2 :=
                div_le_self (by norm_num) hv1
              have hmul := mul_le_mul_of_nonneg_right hdiv (norm_nonneg y)
              linarith
      let L : Submodule ℝ E := Submodule.span ℝ {v}
      let Q := E ⧸ L
      have hdim_L : Module.finrank ℝ L = 1 := finrank_span_singleton ha₀_ne
      have hdim_Q : Module.finrank ℝ Q ≤ n := by
        have hadd := Submodule.finrank_quotient_add_finrank L
        dsimp only [Q]
        omega
      let q : E →ₗ[ℝ] Q := L.mkQ
      let f' : A →+ Q :=
        { toFun := fun a => ((1 / 2 : ℝ) • q (f a))
          map_zero' := by simp
          map_add' := fun a b => by simp [smul_add] }
      let χ' : A →+ UnitAddCircle :=
        { toFun := fun a => χ a - u (f a)
          map_zero' := by simp
          map_add' := fun a b => by simp; abel }
      have hsp' : ∀ a : A, ‖f' a‖ < (16 : ℝ) ^ n → f' a = 0 ∧ χ' a = 0 := by
        intro a ha
        have hq_lt : ‖q (f a)‖ < 2 * (16 : ℝ) ^ n := by
          have h1 : ‖f' a‖ = (1 / 2 : ℝ) * ‖q (f a)‖ := by
            simp only [f', AddMonoidHom.coe_mk, ZeroHom.coe_mk, norm_smul, Real.norm_eq_abs]
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith
        obtain ⟨w, hw_eq, hw_lt'⟩ :=
          Submodule.Quotient.norm_mk_lt (q (f a)) (sub_pos.mpr hq_lt)
        have hw_lt : ‖w‖ < 2 * (16 : ℝ) ^ n := by linarith
        have hdiff_L : w - f a ∈ L := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change L.mkQ (w - f a) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr hw_eq
        rw [Submodule.mem_span_singleton] at hdiff_L
        obtain ⟨t, ht⟩ := hdiff_L
        have hw_eq' : w = f a + t • v := by
          have : w - f a = t • v := ht.symm
          exact eq_add_of_sub_eq' this
        rw [hw_eq'] at hw_lt
        let k : ℤ := round (-t)
        have htk : |(-t) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (-t)
        let a' : A := a - k • a₀
        have hfa'_eq : f a' = (f a + t • v) + ((-t) - (k : ℝ)) • v := by
          simp only [a', map_sub, map_zsmul, v, ← Int.cast_smul_eq_zsmul ℝ]
          rw [sub_smul, neg_smul]
          abel
        have hfa'_norm : ‖f a'‖ < d := by
          calc ‖f a'‖ ≤ ‖f a + t • v‖ + ‖((-t) - (k : ℝ)) • v‖ := by
                rw [hfa'_eq]; exact norm_add_le _ _
            _ = ‖f a + t • v‖ + |(-t) - (k : ℝ)| * ‖v‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ < 2 * (16 : ℝ) ^ n + (1 / 2 : ℝ) * ((3 / 2 : ℝ) * d) := by
                have h1 : |(-t) - (k : ℝ)| * ‖v‖ ≤ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * d) :=
                  mul_le_mul htk hv_lt'.le (norm_nonneg v) (by norm_num)
                linarith
            _ ≤ (1 / 8 : ℝ) * d + (3 / 4 : ℝ) * d := by
                have h16 : (16 : ℝ) ^ (n + 1) = 16 * (16 : ℝ) ^ n := by rw [pow_succ]; ring
                linarith
            _ < d := by linarith
        have hfa'_zero : f a' = 0 := by
          by_contra hne
          have hmem : ‖f a'‖ ∈ S := ⟨a', hne, rfl⟩
          have hle : d ≤ ‖f a'‖ := csInf_le ⟨(16 : ℝ) ^ (n + 1), fun r hr => hSbd r hr⟩ hmem
          linarith
        have hfa_eq : f a = (k : ℝ) • v := by
          have h1 : f a - k • v = 0 := by
            simpa [a', map_sub, map_zsmul, v] using hfa'_zero
          rw [sub_eq_zero] at h1
          rwa [← Int.cast_smul_eq_zsmul ℝ] at h1
        have hχa'_zero : χ a' = 0 := by
          have hnorm0 : ‖f a'‖ < (16 : ℝ) ^ (n + 1) := by rw [hfa'_zero, norm_zero]; positivity
          exact (hsp a' hnorm0).2
        constructor
        · simp only [f', AddMonoidHom.coe_mk, ZeroHom.coe_mk, hfa_eq]
          have hmemL : (k : ℝ) • v ∈ L := Submodule.smul_mem L (k : ℝ) (Submodule.subset_span (Set.mem_singleton v))
          have hq0 : q ((k : ℝ) • v) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hmemL
          rw [hq0, smul_zero]
        · simp only [χ', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have hχa : χ a = k • χ a₀ := by
            have h1 : χ a - k • χ a₀ = 0 := by
              simpa [a', map_sub, map_zsmul] using hχa'_zero
            exact sub_eq_zero.mp h1
          have hua : u (f a) = k • u v := by
            have h1 : f a = k • v := by
              rw [hfa_eq, Int.cast_smul_eq_zsmul ℝ]
            rw [h1, map_zsmul]
          rw [hχa, hua, hu_a₀, sub_self]
      obtain ⟨ψ', hψ'_ext, hψ'_norm⟩ := ih hdim_Q f' χ' hsp'
      let ψ : E →+ UnitAddCircle :=
        { toFun := fun y => u y + ψ' ((1 / 2 : ℝ) • q y)
          map_zero' := by simp
          map_add' := fun x y => by simp [smul_add]; abel }
      refine ⟨ψ, ?_, ?_⟩
      · intro a
        change u (f a) + ψ' (f' a) = χ a
        rw [hψ'_ext a]
        change u (f a) + (χ a - u (f a)) = χ a
        abel
      · intro y
        calc ‖ψ y‖ ≤ ‖u y‖ + ‖ψ' ((1 / 2 : ℝ) • q y)‖ := norm_add_le _ _
          _ ≤ ‖y‖ / 2 + ‖(1 / 2 : ℝ) • q y‖ := add_le_add (hu_norm y) (hψ'_norm _)
          _ = ‖y‖ / 2 + (1 / 2 : ℝ) * ‖q y‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ ‖y‖ / 2 + (1 / 2 : ℝ) * ‖y‖ := by
              have hq_le : ‖q y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le L y
              linarith
          _ = ‖y‖ := by ring

theorem Conjectures.Bsd.ClosureRcAPfExtendSpaced : (by classical exact ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : Type} [AddCommGroup A] [FiniteDimensional ℝ E] (n : ℕ), Module.finrank ℝ E ≤ n → (f : A →+ E) → (χ : A →+ UnitAddCircle) → (∀ a, ‖f a‖ < 16 ^ n → f a = 0 ∧ χ a = 0) → ∃ ψ : E →+ UnitAddCircle, (∀ a, ψ (f a) = χ a) ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖) := by
  classical
  intro E _ _ A _ _ n hdim f χ hsp
  exact extend_spaced_aux n hdim f χ hsp
