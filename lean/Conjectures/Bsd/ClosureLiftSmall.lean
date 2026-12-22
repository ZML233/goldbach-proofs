import Mathlib

namespace ClosureLiftSmallAux

private lemma val_eq_one_of_isAlgebraic {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (E : Subfield K) (hE : ∀ z ∈ E, z ≠ 0 → v z = 1)
    {z : K} (hz0 : z ≠ 0) (hz : IsAlgebraic E z) : v z = 1 := by
  have hlt_imp : ∀ {w : K}, w ≠ 0 → IsAlgebraic E w → v w < 1 → False := by
    intro w hw0 hw hvw
    obtain ⟨p, hp0, hpw⟩ := hw
    have hex : ∃ q : Polynomial E, q ≠ 0 ∧ q.coeff 0 ≠ 0 ∧ Polynomial.aeval w q = 0 := by
      induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
      | _ d ih =>
        by_cases hc0 : p.coeff 0 = 0
        · have hX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
          obtain ⟨q, hq⟩ := hX
          have hq0 : q ≠ 0 := fun h => hp0 (by simp [hq, h])
          have hqdeg : q.natDegree < d := by
            rw [← hdeg, hq, Polynomial.natDegree_X_mul hq0]
            omega
          have hqw : Polynomial.aeval w q = 0 := by
            rw [hq, map_mul, Polynomial.aeval_X] at hpw
            exact (mul_eq_zero.mp hpw).resolve_left hw0
          exact ih q.natDegree hqdeg q hq0 hqw rfl
        · exact ⟨p, hp0, hc0, hpw⟩
    obtain ⟨q, _, hq0, hqw⟩ := hex
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hqw
    change (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i : K) * w ^ i) = 0 at hqw
    have hsplit : (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i : K) * w ^ i) =
        (q.coeff 0 : K) + ∑ i ∈ Finset.range q.natDegree, (q.coeff (i + 1) : K) * w ^ (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit] at hqw
    have hsum_lt : v (∑ i ∈ Finset.range q.natDegree, (q.coeff (i + 1) : K) * w ^ (i + 1)) < 1 := by
      apply v.map_sum_lt (by simp)
      intro i _
      rw [map_mul, map_pow]
      have hci : v (q.coeff (i + 1) : K) ≤ 1 := by
        by_cases h : q.coeff (i + 1) = 0
        · simp [h]
        · exact le_of_eq (hE _ (q.coeff (i + 1)).property (by exact_mod_cast h))
      have hwi : v w ^ (i + 1) < 1 := by
        calc v w ^ (i + 1) = v w ^ i * v w := pow_succ _ _
          _ ≤ 1 * v w := by
            gcongr
            exact pow_le_one₀ zero_le (le_of_lt hvw)
          _ = v w := one_mul _
          _ < 1 := hvw
      calc v (q.coeff (i + 1) : K) * v w ^ (i + 1) ≤ 1 * v w ^ (i + 1) := by gcongr
        _ = v w ^ (i + 1) := one_mul _
        _ < 1 := hwi
    have hc0_eq : v (q.coeff 0 : K) = 1 :=
      hE _ (q.coeff 0).property (by exact_mod_cast hq0)
    have hneg_eq : (q.coeff 0 : K) = -(∑ i ∈ Finset.range q.natDegree, (q.coeff (i + 1) : K) * w ^ (i + 1)) :=
      eq_neg_of_add_eq_zero_left hqw
    rw [hneg_eq, v.map_neg] at hc0_eq
    rw [hc0_eq] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  rcases lt_trichotomy (v z) 1 with hlt | heq | hgt
  · exact False.elim (hlt_imp hz0 hz hlt)
  · exact heq
  · have hinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hinv_alg : IsAlgebraic E z⁻¹ := hz.inv
    have hv_inv : v z⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one_iff₀.mpr (Or.inr hgt))
    exact False.elim (hlt_imp hinv0 hinv_alg hv_inv)

end ClosureLiftSmallAux

theorem Conjectures.Bsd.ClosureLiftSmall : (by classical exact ∀ {K Γ σ L : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ] [Field L] (v : Valuation K Γ) (c : L →+* K), (∀ x : L, v (c x) ≤ 1) → ∀ (x : σ → K), (∀ i : σ, v (x i) ≤ 1) → ∃ y : σ → K, (∀ i : σ, v (x i - y i) < 1) ∧ ∀ p : MvPolynomial σ L, v (MvPolynomial.eval₂Hom c x p) < 1 → MvPolynomial.eval₂Hom c y p = 0) := by
  classical
  intro K Γ σ L _ _ _ _ v c hc x hx
  let F₀ : Subfield K := c.fieldRange
  have hF₀ : ∀ z ∈ F₀, z ≠ 0 → v z = 1 := by
    rintro _ ⟨a, rfl⟩ ha0
    have ha : a ≠ 0 := fun h => ha0 (by simp [h])
    have hle1 : v (c a) ≤ 1 := hc a
    have hle2 : v (c a⁻¹) ≤ 1 := hc a⁻¹
    have hmul : v (c a) * v (c a⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
    have hge1 : 1 ≤ v (c a) := by
      calc (1 : Γ) = v (c a) * v (c a⁻¹) := hmul.symm
        _ ≤ v (c a) * 1 := by gcongr
        _ = v (c a) := mul_one _
    exact le_antisymm hle1 hge1
  let S : Set (Subfield K) := {E : Subfield K | F₀ ≤ E ∧ ∀ z ∈ E, z ≠ 0 → v z = 1}
  have hF₀_mem : F₀ ∈ S := ⟨le_rfl, hF₀⟩
  have hzorn : ∃ E ∈ S, ∀ E' ∈ S, E ≤ E' → E' = E := by
    obtain ⟨E, _, hES, hmax⟩ := zorn_le_nonempty₀ S (by
      intro C hCS hCchain E₀ hE₀C
      let U : Subfield K :=
        ⟨⟨⟨⟨⟨⋃ E ∈ C, (E : Set K),
          fun {a b} ha hb => by
            rcases Set.mem_iUnion₂.mp ha with ⟨E₁, hE₁, ha₁⟩
            rcases Set.mem_iUnion₂.mp hb with ⟨E₂, hE₂, hb₂⟩
            rcases hCchain.total hE₁ hE₂ with h12 | h21
            · exact Set.mem_iUnion₂.mpr ⟨E₂, hE₂, E₂.mul_mem (h12 ha₁) hb₂⟩
            · exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, E₁.mul_mem ha₁ (h21 hb₂)⟩⟩,
          Set.mem_iUnion₂.mpr ⟨E₀, hE₀C, E₀.one_mem⟩⟩,
          fun {a b} ha hb => by
            rcases Set.mem_iUnion₂.mp ha with ⟨E₁, hE₁, ha₁⟩
            rcases Set.mem_iUnion₂.mp hb with ⟨E₂, hE₂, hb₂⟩
            rcases hCchain.total hE₁ hE₂ with h12 | h21
            · exact Set.mem_iUnion₂.mpr ⟨E₂, hE₂, ((⟨a, h12 ha₁⟩ : E₂) + ⟨b, hb₂⟩).2⟩
            · exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, ((⟨a, ha₁⟩ : E₁) + ⟨b, h21 hb₂⟩).2⟩,
          Set.mem_iUnion₂.mpr ⟨E₀, hE₀C, E₀.zero_mem⟩⟩,
          fun {a} ha => by
            rcases Set.mem_iUnion₂.mp ha with ⟨E₁, hE₁, ha₁⟩
            exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, E₁.neg_mem ha₁⟩⟩,
          fun {a} ha => by
            rcases Set.mem_iUnion₂.mp ha with ⟨E₁, hE₁, ha₁⟩
            exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, E₁.inv_mem ha₁⟩⟩
      refine ⟨U, ⟨?_, ?_⟩, fun E hEC z hz => Set.mem_iUnion₂.mpr ⟨E, hEC, hz⟩⟩
      · exact fun z hz => Set.mem_iUnion₂.mpr ⟨E₀, hE₀C, (hCS hE₀C).1 hz⟩
      · intro z hz hz0
        rcases Set.mem_iUnion₂.mp hz with ⟨E₁, hE₁C, hzE₁⟩
        exact (hCS hE₁C).2 z hzE₁ hz0) F₀ hF₀_mem
    exact ⟨E, hES, fun E' hE'S hle => le_antisymm (hmax hE'S hle) hle⟩
  obtain ⟨E, ⟨hF₀E, hE⟩, hEmax⟩ := hzorn
  have hE_alg : ∀ r : K, IsAlgebraic E r → r ∈ E := by
    intro r hr
    let E' : Subfield K := (IntermediateField.adjoin E ({r} : Set K)).toSubfield
    have hEE' : E ≤ E' := fun z hz =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin E ({r} : Set K)) ⟨z, hz⟩
    have hE'S : E' ∈ S := by
      refine ⟨le_trans hF₀E hEE', fun z hz hz0 => ?_⟩
      have : Module.Finite E (IntermediateField.adjoin E ({r} : Set K)) :=
        IntermediateField.adjoin.finiteDimensional hr.isIntegral
      have : Algebra.IsAlgebraic E (IntermediateField.adjoin E ({r} : Set K)) :=
        Algebra.IsAlgebraic.of_finite E _
      have hz_alg : IsAlgebraic E (⟨z, hz⟩ : IntermediateField.adjoin E ({r} : Set K)) :=
        Algebra.IsAlgebraic.isAlgebraic _
      have hzK : IsAlgebraic E z := by
        obtain ⟨p, hp0, hpz⟩ := hz_alg
        refine ⟨p, hp0, ?_⟩
        have h1 := congrArg (IntermediateField.val (IntermediateField.adjoin E ({r} : Set K))) hpz
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using h1
      exact ClosureLiftSmallAux.val_eq_one_of_isAlgebraic v E hE hz0 hzK
    have heq : E' = E := hEmax E' hE'S hEE'
    rw [← heq]
    exact IntermediateField.subset_adjoin E _ (Set.mem_singleton r)
  have hres : ∀ a : K, v a ≤ 1 → ∃ y ∈ E, v (a - y) < 1 := by
    intro a ha
    by_contra hno
    push_neg at hno
    have hdist : ∀ y ∈ E, v (a - y) = 1 := by
      intro y hy
      have hy1 : v y ≤ 1 := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · exact le_of_eq (hE y hy hy0)
      exact le_antisymm (by rw [sub_eq_add_neg]; exact (v.map_add a (-y)).trans (by simpa using max_le ha hy1)) (hno y hy)
    have hpoly : ∀ p : Polynomial E, p ≠ 0 → v (Polynomial.eval₂ E.subtype a p) = 1 := by
      intro p hp0
      let q : Polynomial K := p.map E.subtype
      have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff E.subtype.injective).mpr hp0
      have hsplit : q.Splits := IsAlgClosed.splits q
      have hprod := hsplit.eq_prod_roots
      have heval : Polynomial.eval₂ E.subtype a p = q.leadingCoeff * (q.roots.map (fun r => a - r)).prod := by
        rw [← Polynomial.eval_map]
        change Polynomial.eval a q = _
        conv_lhs => rw [hprod]
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
      rw [heval, map_mul, map_multiset_prod]
      have hlc : v q.leadingCoeff = 1 := by
        have hlc_eq : q.leadingCoeff = (p.leadingCoeff : K) :=
          Polynomial.leadingCoeff_map_of_injective E.subtype.injective p
        rw [hlc_eq]
        exact hE _ p.leadingCoeff.property (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hp0)
      have hroots : ∀ r ∈ q.roots, v (a - r) = 1 := by
        intro r hr
        have hroot : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
        have hralg : IsAlgebraic E r := ⟨p, hp0, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩
        exact hdist r (hE_alg r hralg)
      have hprod1 : (q.roots.map (fun r => v (a - r))).prod = 1 :=
        Multiset.prod_eq_one fun g hg => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
          exact hroots r hr
      rw [hlc, one_mul, Multiset.map_map]
      exact hprod1
    let E' : Subfield K :=
      ⟨⟨⟨⟨⟨{z : K | ∃ p q : Polynomial E, q ≠ 0 ∧ z = Polynomial.eval₂ E.subtype a p / Polynomial.eval₂ E.subtype a q},
        by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [div_mul_div_comm]⟩⟩,
        ⟨1, 1, one_ne_zero, by simp⟩⟩,
        by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          have h1 : Polynomial.eval₂ E.subtype a q₁ ≠ 0 := fun h => by
            have := hpoly q₁ hq₁; rw [h, map_zero] at this; exact zero_ne_one this
          have h2 : Polynomial.eval₂ E.subtype a q₂ ≠ 0 := fun h => by
            have := hpoly q₂ hq₂; rw [h, map_zero] at this; exact zero_ne_one this
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul]
          field_simp [h1, h2],
        ⟨0, 1, one_ne_zero, by simp⟩⟩,
        by
          rintro _ ⟨p, q, hq, rfl⟩
          exact ⟨-p, q, hq, by simp [neg_div]⟩⟩,
        by
          rintro z ⟨p, q, hq, rfl⟩
          by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hp]⟩
          · exact ⟨q, p, hp, by simp [inv_div]⟩⟩
    have hEE' : E ≤ E' := fun z hz => ⟨Polynomial.C ⟨z, hz⟩, 1, one_ne_zero, by simp⟩
    have haE' : a ∈ E' := ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    have hE'S : E' ∈ S := by
      refine ⟨le_trans hF₀E hEE', ?_⟩
      rintro _ ⟨p, q, hq, rfl⟩ hz0
      have hp0 : p ≠ 0 := fun h => hz0 (by simp [h])
      rw [map_div₀, hpoly p hp0, hpoly q hq, div_one]
    have heq : E' = E := hEmax E' hE'S hEE'
    have haE : a ∈ E := heq ▸ haE'
    have h0 := hdist a haE
    rw [sub_self, map_zero] at h0
    exact zero_ne_one h0
  choose y hyE hxy using fun i => hres (x i) (hx i)
  refine ⟨y, hxy, fun p hp => ?_⟩
  have hkey : ∀ q : MvPolynomial σ L,
      MvPolynomial.eval₂Hom c y q ∈ E ∧ v (MvPolynomial.eval₂Hom c x q - MvPolynomial.eval₂Hom c y q) < 1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C, sub_self, map_zero]
      exact ⟨hF₀E ⟨a, rfl⟩, zero_lt_one⟩
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add]
      refine ⟨((⟨_, ih₁.1⟩ : E) + ⟨_, ih₂.1⟩).2, ?_⟩
      have hsub : (MvPolynomial.eval₂Hom c x p₁ + MvPolynomial.eval₂Hom c x p₂) -
          (MvPolynomial.eval₂Hom c y p₁ + MvPolynomial.eval₂Hom c y p₂) =
          (MvPolynomial.eval₂Hom c x p₁ - MvPolynomial.eval₂Hom c y p₁) +
          (MvPolynomial.eval₂Hom c x p₂ - MvPolynomial.eval₂Hom c y p₂) := by ring
      rw [hsub]
      exact v.map_add_lt ih₁.2 ih₂.2
    | mul_X p₁ i ih =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X']
      refine ⟨E.mul_mem ih.1 (hyE i), ?_⟩
      have hsub : MvPolynomial.eval₂Hom c x p₁ * x i - MvPolynomial.eval₂Hom c y p₁ * y i =
          (MvPolynomial.eval₂Hom c x p₁ - MvPolynomial.eval₂Hom c y p₁) * x i +
          MvPolynomial.eval₂Hom c y p₁ * (x i - y i) := by ring
      rw [hsub]
      apply v.map_add_lt
      · rw [map_mul]
        calc v (MvPolynomial.eval₂Hom c x p₁ - MvPolynomial.eval₂Hom c y p₁) * v (x i)
            ≤ v (MvPolynomial.eval₂Hom c x p₁ - MvPolynomial.eval₂Hom c y p₁) * 1 := by gcongr; exact hx i
          _ = v (MvPolynomial.eval₂Hom c x p₁ - MvPolynomial.eval₂Hom c y p₁) := mul_one _
          _ < 1 := ih.2
      · rw [map_mul]
        have hpy1 : v (MvPolynomial.eval₂Hom c y p₁) ≤ 1 := by
          by_cases h0 : MvPolynomial.eval₂Hom c y p₁ = 0
          · simp [h0]
          · exact le_of_eq (hE _ ih.1 h0)
        calc v (MvPolynomial.eval₂Hom c y p₁) * v (x i - y i)
            ≤ 1 * v (x i - y i) := by gcongr
          _ = v (x i - y i) := one_mul _
          _ < 1 := hxy i
  have hvy : v (MvPolynomial.eval₂Hom c y p) < 1 := by
    have hsub : MvPolynomial.eval₂Hom c y p =
        MvPolynomial.eval₂Hom c x p - (MvPolynomial.eval₂Hom c x p - MvPolynomial.eval₂Hom c y p) := by ring
    rw [hsub]
    exact v.map_sub_lt hp (hkey p).2
  by_contra hne
  have h1 := hE _ (hkey p).1 hne
  rw [h1] at hvy
  exact lt_irrefl 1 hvy
