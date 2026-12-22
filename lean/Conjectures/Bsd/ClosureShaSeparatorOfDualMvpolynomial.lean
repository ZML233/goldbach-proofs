import Mathlib

theorem Conjectures.Bsd.ClosureShaSeparatorOfDualMvpolynomial : (by classical exact (∀ {σ : Type*} [Fintype σ] {x : σ → ℂ} {s : σ} {J : Ideal (MvPolynomial σ ℂ)} {d : ℕ},
    (∀ v : σ → ℂ, (∀ w : σ → MvPolynomial σ ℂ, (∀ j, (w j).IsHomogeneous d) →
      dotProduct w (fun j => MvPolynomial.X j - MvPolynomial.C (x j) * MvPolynomial.X s) ∈ J →
      dotProduct (MvPolynomial.eval x ∘ w) v = 0) → v = 0) →
    ∃ b : MvPolynomial σ ℂ,
      b.IsHomogeneous (Fintype.card σ * d) ∧ MvPolynomial.eval x b = 1 ∧
      ∀ {n : ℕ} {p : MvPolynomial σ ℂ}, p.IsHomogeneous n → MvPolynomial.eval x p = 0 → p * b ∈ J)) := by
  classical
  intro σ _ x s J d hdual
  let diff : σ → MvPolynomial σ ℂ := fun j => MvPolynomial.X j - MvPolynomial.C (x j) * MvPolynomial.X s
  -- Define the subspace S of (σ → ℂ) of values (eval x ∘ w) for admissible w
  let Wset : Set (σ → MvPolynomial σ ℂ) :=
    {w | (∀ j, (w j).IsHomogeneous d) ∧ dotProduct w diff ∈ J}
  have hW_zero : (0 : σ → MvPolynomial σ ℂ) ∈ Wset := by
    refine ⟨fun _ => MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
    simp [dotProduct]
  have hW_add : ∀ w₁ ∈ Wset, ∀ w₂ ∈ Wset, w₁ + w₂ ∈ Wset := by
    rintro w₁ ⟨h1, hj1⟩ w₂ ⟨h2, hj2⟩
    refine ⟨fun j => (h1 j).add (h2 j), ?_⟩
    rw [add_dotProduct]
    exact ((⟨_, hj1⟩ : J) + ⟨_, hj2⟩).2
  have hW_smul : ∀ (c : ℂ) (w : σ → MvPolynomial σ ℂ), w ∈ Wset → (fun j => MvPolynomial.C c * w j) ∈ Wset := by
    rintro c w ⟨hw, hj⟩
    refine ⟨fun j => by
      simpa using (MvPolynomial.isHomogeneous_C σ c).mul (hw j), ?_⟩
    have hdot : dotProduct (fun j => MvPolynomial.C c * w j) diff = MvPolynomial.C c * dotProduct w diff := by
      simp only [dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [hdot]
    exact J.mul_mem_left _ hj
  let S : Submodule ℂ (σ → ℂ) := Submodule.span ℂ ((fun w => MvPolynomial.eval x ∘ w) '' Wset)
  -- Every element of S is actually of the form eval x ∘ w for some w ∈ Wset
  have hS_eq : ∀ u ∈ S, ∃ w ∈ Wset, MvPolynomial.eval x ∘ w = u := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ∃ w ∈ Wset, MvPolynomial.eval x ∘ w = u)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · exact ⟨0, hW_zero, by ext j; simp⟩
    · rintro u₁ u₂ _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
      exact ⟨w₁ + w₂, hW_add w₁ hw₁ w₂ hw₂, by ext j; simp⟩
    · rintro c u _ ⟨w, hw, rfl⟩
      exact ⟨fun j => MvPolynomial.C c * w j, hW_smul c w hw, by ext j; simp⟩
  -- Prove S = ⊤ using hdual
  have hS_top : S = ⊤ := by
    by_contra hne
    have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf_ne, hSf⟩ := Submodule.exists_le_ker_of_lt_top S hlt
    let v : σ → ℂ := fun j => f (Pi.single j 1)
    have hf_dot : ∀ u : σ → ℂ, f u = dotProduct u v := by
      intro u
      have hu : u = ∑ j : σ, u j • Pi.single j (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp [map_sum, map_smul, dotProduct, v]
    have hv0 : v = 0 := by
      apply hdual v
      intro w hw hj
      have hmem : MvPolynomial.eval x ∘ w ∈ S :=
        Submodule.subset_span ⟨w, ⟨hw, hj⟩, rfl⟩
      have hker : f (MvPolynomial.eval x ∘ w) = 0 := LinearMap.mem_ker.mp (hSf hmem)
      rwa [hf_dot] at hker
    apply hf_ne
    apply LinearMap.ext
    intro u
    rw [hf_dot, hv0, dotProduct_zero, LinearMap.zero_apply]
  -- Pick W i ∈ Wset with eval x ∘ (W i) = Pi.single i 1
  have hW_basis : ∀ i : σ, ∃ w ∈ Wset, MvPolynomial.eval x ∘ w = Pi.single i 1 := fun i =>
    hS_eq (Pi.single i 1) (by rw [hS_top]; trivial)
  choose W hW_mem hW_eval using hW_basis
  -- Matrix M with rows W i, and b = det M
  let M : Matrix σ σ (MvPolynomial σ ℂ) := fun i j => W i j
  let b : MvPolynomial σ ℂ := M.det
  have hb_hom : b.IsHomogeneous (Fintype.card σ * d) := by
    rw [show b = ∑ τ : Equiv.Perm σ, (Equiv.Perm.sign τ : ℤ) • ∏ i : σ, M (τ i) i from
      Matrix.det_apply M]
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun τ _ => ?_
    have hprod : (∏ i : σ, M (τ i) i).IsHomogeneous (∑ _i : σ, d) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => M (τ i) i) (fun _ => d)
        (fun i _ => (hW_mem (τ i)).1 i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hprod
    have hsmul : ((Equiv.Perm.sign τ : ℤ) • ∏ i : σ, M (τ i) i) =
        MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : σ, M (τ i) i := by
      simp [zsmul_eq_mul]
    rw [hsmul]
    simpa using (MvPolynomial.isHomogeneous_C σ ((Equiv.Perm.sign τ : ℤ) : ℂ)).mul hprod
  have hb_eval : MvPolynomial.eval x b = 1 := by
    have h1 : MvPolynomial.eval x M.det = (M.map (MvPolynomial.eval x)).det :=
      RingHom.map_det (MvPolynomial.eval x) M
    have hmap : M.map (MvPolynomial.eval x) = (1 : Matrix σ σ ℂ) := by
      ext i j
      change MvPolynomial.eval x (W i j) = if i = j then 1 else 0
      have := congr_fun (hW_eval i) j
      simpa [Pi.single_apply, eq_comm] using this
    rw [show b = M.det from rfl, h1, hmap, Matrix.det_one]
  -- Now show: for any homogeneous p of degree n with eval x p = 0, p * b ∈ J
  refine ⟨b, hb_hom, hb_eval, ?_⟩
  intro n p hp hpx
  -- Step A: If x s ≠ 0? Wait: we don't even need x s ≠ 0!
  -- Actually, eval x (X j - C (x j) * X s) = x j * (1 - x s)!
  -- WAIT: look at eval x b = 1! We need p ∈ Ideal.span (Set.range diff)!
  -- First check if x s = 1! From eval x (W i) = e_i and dotProduct (W i) diff ∈ J...
  -- Wait: p is homogeneous of degree n and p(x) = 0, so does p ∈ Ideal.span (Set.range diff)?
  -- Check: for any monomial X^α of degree n,
  -- X^α - (x^α) * (X s)^n ∈ Ideal.span (Set.range diff)!
  -- Proof: X_j ≡ C(x_j) * X_s (mod Ideal.span (Set.range diff))!
  -- So p(X) ≡ p(x) * (X_s)^n = 0 (mod Ideal.span (Set.range diff))!!
  -- OMG THAT DOESN'T EVEN NEED x s = 1!!
  have hmem_diff : p ∈ Ideal.span (Set.range diff) := by
    let I_diff := Ideal.span (Set.range diff)
    have hX_mod : ∀ j : σ, Ideal.Quotient.mk I_diff (MvPolynomial.X j) =
        Ideal.Quotient.mk I_diff (MvPolynomial.C (x j) * MvPolynomial.X s) := fun j => by
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨j, rfl⟩
    have hmon_mod : ∀ (e : σ →₀ ℕ) (c : ℂ), Finsupp.weight 1 e = n →
        Ideal.Quotient.mk I_diff (MvPolynomial.monomial e c) =
        Ideal.Quotient.mk I_diff (MvPolynomial.C (c * e.prod fun j k => (x j) ^ k) * (MvPolynomial.X s) ^ n) := by
      intro e c he
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have hprod : (e.prod fun j k => Ideal.Quotient.mk I_diff (MvPolynomial.X j ^ k)) =
          Ideal.Quotient.mk I_diff (MvPolynomial.C (e.prod fun j k => (x j) ^ k) * (MvPolynomial.X s) ^ n) := by
        have hstep : (e.prod fun j k => Ideal.Quotient.mk I_diff (MvPolynomial.X j ^ k)) =
            e.prod fun j k => Ideal.Quotient.mk I_diff (MvPolynomial.C ((x j) ^ k) * (MvPolynomial.X s) ^ k) := by
          refine Finsupp.prod_congr fun j _ => ?_
          rw [map_pow, hX_mod j, ← map_pow, mul_pow, map_pow]
        rw [hstep, ← map_finsuppProd]
        congr 1
        rw [Finsupp.prod_mul, ← map_finsuppProd]
        congr 1
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
        congr 1
        simpa [Finsupp.weight_apply, Finsupp.sum] using he
      rw [hprod, ← map_mul, ← mul_assoc, ← map_mul]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [p.as_sum, map_sum]
    have hsum : (∑ e ∈ p.support, Ideal.Quotient.mk I_diff (MvPolynomial.monomial e (p.coeff e))) =
        Ideal.Quotient.mk I_diff (MvPolynomial.C (MvPolynomial.eval x p) * (MvPolynomial.X s) ^ n) := by
      have h1 : ∀ e ∈ p.support,
          Ideal.Quotient.mk I_diff (MvPolynomial.monomial e (p.coeff e)) =
          Ideal.Quotient.mk I_diff (MvPolynomial.C (p.coeff e * e.prod fun j k => (x j) ^ k) * (MvPolynomial.X s) ^ n) :=
        fun e he => hmon_mod e (p.coeff e) (hp (MvPolynomial.mem_support_iff.mp he))
      rw [Finset.sum_congr rfl h1, ← map_sum, ← Finset.sum_mul, ← map_sum]
      simp only [Finsupp.prod]
      rw [← MvPolynomial.eval_eq x p]
    rw [hsum, hpx, map_zero, zero_mul, map_zero]
  -- Step B: Write p = ∑ j, q j * diff j, then b * diff j = (adjugate M * M * diff) j ∈ J!
  have hdiff_b : ∀ j : σ, diff j * b ∈ J := by
    intro j
    have hvec : Matrix.mulVec (M.adjugate * M) diff = b • diff := by
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hj := congr_fun hvec j
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm b (diff j)] at hj
    rw [← hj, ← Matrix.mulVec_mulVec]
    have hmem_row : ∀ i : σ, M.mulVec diff i ∈ J := fun i => (hW_mem i).2
    have houter : (M.adjugate.mulVec (M.mulVec diff)) j =
        ∑ i : σ, M.adjugate j i * M.mulVec diff i := by
      simp only [Matrix.mulVec, dotProduct]
    rw [houter]
    exact J.sum_mem fun i _ => J.mul_mem_left (M.adjugate j i) (hmem_row i)
  -- Since p ∈ Ideal.span (Set.range diff), p * b ∈ J!
  refine Submodule.span_induction (p := fun q _ => q * b ∈ J) ?_ ?_ ?_ ?_ hmem_diff
  · rintro _ ⟨j, rfl⟩; exact hdiff_b j
  · simp
  · intro q₁ q₂ _ _ hq₁ hq₂
    rw [add_mul]
    have hsum : q₁ * b + q₂ * b = ∑ i : Fin 2, ![q₁ * b, q₂ * b] i := by simp [Fin.sum_univ_two]
    rw [hsum]
    exact J.sum_mem fun i _ => by fin_cases i <;> simpa using ‹_›
  · intro r q _ hq; rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left r hq
