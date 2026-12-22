import Mathlib

open Polynomial

private lemma ultra_norm_root_eq_one {L : Type*} [NormedField L] {N : ℕ} (hN : 0 < N)
    {ξ : L} (hξ : ξ ^ N = 1) : ‖ξ‖ = 1 := by
  have h1 : ‖ξ‖ ^ N = 1 := by
    rw [← norm_pow, hξ, norm_one]
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖ξ‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt h0 (Nat.ne_of_gt hN)
    rw [one_pow] at this; linarith
  · have : 1 ^ N < ‖ξ‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hN)
    rw [one_pow] at this; linarith

private lemma ultra_sub_one_le {L : Type*} [NormedField L] [IsUltrametricDist L]
    {N : ℕ} (hN : 0 < N) {ξ η : L} (hξ : IsPrimitiveRoot ξ N) (hη : IsPrimitiveRoot η N) :
    ‖ξ - 1‖ ≤ ‖η - 1‖ := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨k, _, hk⟩ := hη.eq_pow_of_pow_eq_one hξ.pow_eq_one
  rw [← hk]
  have hgeom : (∑ i ∈ Finset.range k, η ^ i) * (η - 1) = η ^ k - 1 := geom_sum_mul η k
  rw [← hgeom, norm_mul]
  have hsum_le : ‖∑ i ∈ Finset.range k, η ^ i‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range k)
      (f := fun i => η ^ i) (C := 1) zero_le_one ?_
    intro i _
    rw [norm_pow, ultra_norm_root_eq_one hN hη.pow_eq_one, one_pow]
  calc ‖∑ i ∈ Finset.range k, η ^ i‖ * ‖η - 1‖
      ≤ 1 * ‖η - 1‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
    _ = ‖η - 1‖ := one_mul _

private lemma ultra_norm_sub_one_pow {L : Type*} [NormedField L] [IsUltrametricDist L]
    (p n : ℕ) [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ Nat.totient (p ^ (n + 1)) = ‖(p : L)‖ := by
  classical
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have heval1 : (cyclotomic (p ^ (n + 1)) L).eval 1 = (p : L) := by
    simp
  have hprod : cyclotomic (p ^ (n + 1)) L = ∏ ξ ∈ primitiveRoots (p ^ (n + 1)) L, (X - C ξ) :=
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  rw [← heval1, hprod, eval_prod, norm_prod]
  have hconst : ∀ ξ ∈ primitiveRoots (p ^ (n + 1)) L, ‖(X - C ξ).eval 1‖ = ‖ζ - 1‖ := by
    intro ξ hξ
    have hξ' : IsPrimitiveRoot ξ (p ^ (n + 1)) :=
      (mem_primitiveRoots hN).mp hξ
    simp only [eval_sub, eval_X, eval_C]
    rw [norm_sub_rev]
    exact le_antisymm (ultra_sub_one_le hN hξ' hζ) (ultra_sub_one_le hN hζ hξ')
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, hζ.card_primitiveRoots]

private lemma ultra_sum_ne_zero_of_distinct_norms {L : Type*} [NormedField L] [IsUltrametricDist L]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (f : ι → L)
    (hpos : ∀ i ∈ s, f i ≠ 0)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖f i‖ ≠ ‖f j‖) :
    ∑ i ∈ s, f i ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => ‖f i‖) hs
  intro hsum
  have hsplit : f m + ∑ i ∈ s.erase m, f i = 0 := by
    rw [Finset.add_sum_erase s f hm, hsum]
  have hnorm_eq : ‖f m‖ = ‖∑ i ∈ s.erase m, f i‖ := by
    have : f m = -(∑ i ∈ s.erase m, f i) := eq_neg_of_add_eq_zero_left hsplit
    rw [this, norm_neg]
  by_cases herase : (s.erase m).Nonempty
  · obtain ⟨k, hk, hkmax⟩ := (s.erase m).exists_max_image (fun i => ‖f i‖) herase
    have hk_mem : k ∈ s := Finset.mem_of_mem_erase hk
    have hk_ne : k ≠ m := Finset.ne_of_mem_erase hk
    have hlt : ‖f k‖ < ‖f m‖ :=
      lt_of_le_of_ne (hmax k hk_mem) (hdist k hk_mem m hm hk_ne)
    have hle : ‖∑ i ∈ s.erase m, f i‖ ≤ ‖f k‖ :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (f k))
        (fun i hi => hkmax i hi)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at herase
    rw [herase, Finset.sum_empty, norm_zero] at hnorm_eq
    exact hpos m hm (norm_eq_zero.mp hnorm_eq)

private lemma ultra_minpoly {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
    [IsUltrametricDist L] (p n : ℕ) [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) :
    minpoly K ζ = Polynomial.cyclotomic (p ^ (n + 1)) K := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  let N : ℕ := p ^ (n + 1)
  let φ : ℕ := Nat.totient N
  have hN_pos : 0 < N := pow_pos hp.pos _
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr hN_pos
  have hroot : aeval ζ (cyclotomic N K) = 0 := by
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hN_pos
  have hint : IsIntegral K ζ := ⟨cyclotomic N K, cyclotomic.monic N K, hroot⟩
  have hmin_monic : (minpoly K ζ).Monic := minpoly.monic hint
  have hdvd : minpoly K ζ ∣ cyclotomic N K := minpoly.dvd K ζ hroot
  have hdeg_le : (cyclotomic N K).natDegree ≤ (minpoly K ζ).natDegree := by
    by_contra hlt
    push Not at hlt
    rw [natDegree_cyclotomic] at hlt
    let f : K[X] := minpoly K ζ
    let g : K[X] := taylor 1 f
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hf0 : f = 0 := by
        have h1 : taylor (-1) g = f := by
          rw [show g = taylor 1 f from rfl, taylor_taylor]
          simp
        rw [hg0, map_zero] at h1
        exact h1.symm
      exact hmin_monic.ne_zero hf0
    have hg_deg : g.natDegree < φ := by
      have h1 : g.natDegree ≤ f.natDegree := by
        rw [show g = taylor 1 f from rfl, taylor_apply]
        calc (f.comp (X + C 1)).natDegree
            ≤ f.natDegree * (X + C (1 : K)).natDegree := natDegree_comp_le
          _ ≤ f.natDegree * 1 := Nat.mul_le_mul_left _ (by compute_degree!)
          _ = f.natDegree := Nat.mul_one _
      exact lt_of_le_of_lt h1 hlt
    have hg_eval : aeval (ζ - 1) g = 0 := by
      have h1 : aeval (ζ - 1) (taylor 1 f) = aeval ((ζ - 1) + 1) f := by
        rw [taylor_apply, aeval_comp]
        simp [aeval_X]
      rw [show g = taylor 1 f from rfl, h1, sub_add_cancel]
      exact minpoly.aeval K ζ
    have hnorm_pL : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
      have h1 : (p : L) = algebraMap K L (p : K) := by simp
      rw [h1, norm_algebraMap, norm_one, mul_one, hpn]
    have hπ_pow : ‖ζ - 1‖ ^ φ = (p : ℝ)⁻¹ := by
      rw [ultra_norm_sub_one_pow p n hζ, hnorm_pL]
    have hπ_ne : ‖ζ - 1‖ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hφ_pos)] at hπ_pow
      exact (inv_ne_zero (ne_of_gt hp_pos)) hπ_pow.symm
    have hsum_zero : ∑ i ∈ g.support, algebraMap K L (g.coeff i) * (ζ - 1) ^ i = 0 := by
      rw [← hg_eval, aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))) ?_
      intro i _ hi
      simp [Polynomial.notMem_support_iff.mp hi]
    have hne : ∑ i ∈ g.support, algebraMap K L (g.coeff i) * (ζ - 1) ^ i ≠ 0 := by
      refine ultra_sum_ne_zero_of_distinct_norms g.support (Polynomial.support_nonempty.mpr hg_ne)
        (fun i => algebraMap K L (g.coeff i) * (ζ - 1) ^ i) ?_ ?_
      · intro i hi
        have hc : g.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
        have ha : algebraMap K L (g.coeff i) ≠ 0 := by
          intro h0
          exact hc ((algebraMap K L).injective (by simpa using h0))
        exact mul_ne_zero ha (pow_ne_zero i (norm_ne_zero_iff.mp hπ_ne))
      · intro i hi j hj hij heq
        have hci : g.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
        have hcj : g.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
        obtain ⟨mi, hmi⟩ := hd (g.coeff i) hci
        obtain ⟨mj, hmj⟩ := hd (g.coeff j) hcj
        have hpow_eq : ‖algebraMap K L (g.coeff i) * (ζ - 1) ^ i‖ ^ φ =
            ‖algebraMap K L (g.coeff j) * (ζ - 1) ^ j‖ ^ φ := by
          rw [heq]
        have hcalc : ∀ (k : ℕ) (mk : ℤ), ‖g.coeff k‖ = (p : ℝ) ^ mk →
            ‖algebraMap K L (g.coeff k) * (ζ - 1) ^ k‖ ^ φ = (p : ℝ) ^ (mk * (φ : ℤ) - (k : ℤ)) := by
          intro k mk hmk
          rw [norm_mul, norm_algebraMap, norm_one, mul_one, hmk, norm_pow, mul_pow, ← pow_mul, mul_comm k φ, pow_mul,
            hπ_pow, ← zpow_natCast ((p : ℝ) ^ mk) φ, ← zpow_mul, inv_pow, ← zpow_natCast (p : ℝ) k,
            ← zpow_neg, ← zpow_add₀ (ne_of_gt hp_pos)]
          ring_nf
        rw [hcalc i mi hmi, hcalc j mj hmj] at hpow_eq
        have hexp : mi * (φ : ℤ) - (i : ℤ) = mj * (φ : ℤ) - (j : ℤ) :=
          (zpow_right_injective₀ hp_pos (ne_of_gt hp_gt1)) hpow_eq
        have hi_lt : i < φ := lt_of_le_of_lt (le_natDegree_of_mem_supp i hi) hg_deg
        have hj_lt : j < φ := lt_of_le_of_lt (le_natDegree_of_mem_supp j hj) hg_deg
        have hdvd_sub : (φ : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := ⟨mi - mj, by linarith⟩
        obtain ⟨d, hd_eq⟩ := hdvd_sub
        have hd_ne : d ≠ 0 := by
          intro hd0
          rw [hd0, mul_zero] at hd_eq
          omega
        rcases lt_or_gt_of_ne hd_ne with hdn | hdp
        · nlinarith
        · nlinarith
    exact hne hsum_zero
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic (cyclotomic.monic N K) hdvd hdeg_le).symm

private lemma cyclotomic_prime_pow_nextCoeff_eq_zero {K : Type*} [Field K]
    (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (cyclotomic (p ^ (k + 1)) K).nextCoeff = 0 := by
  have hp : p.Prime := Fact.out
  have hdeg : (cyclotomic (p ^ (k + 1)) K).natDegree = p ^ k * (p - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (Nat.succ_pos k)]
    simp
  have hpk_ge : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hdeg_pos : 0 < (cyclotomic (p ^ (k + 1)) K).natDegree := by
    rw [hdeg]
    exact Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)
  rw [nextCoeff_of_natDegree_pos hdeg_pos, hdeg]
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  rw [← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [lcoeff_apply, ← pow_mul, coeff_X_pow]
  rw [if_neg]
  intro heq
  by_cases hj' : j = p - 1
  · subst hj'
    have hpos : 0 < p ^ k * (p - 1) := Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)
    omega
  · have hj_le : j + 1 ≤ p - 1 := by omega
    have hmul : p ^ k * (j + 1) ≤ p ^ k * (p - 1) := Nat.mul_le_mul_left (p ^ k) hj_le
    rw [mul_add, mul_one] at hmul
    omega

theorem Conjectures.Bsd.ClosureCycloUltraTracePow : (by classical exact ∀ {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [FiniteDimensional K L] (p n : ℕ) [Fact p.Prime] (ζ : L), IsPrimitiveRoot ζ (p ^ (n + 1)) → ‖(p : K)‖ = (p : ℝ)⁻¹ → (∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) → ∀ i : ℕ, ¬ p ^ n ∣ i → Algebra.trace K L (ζ ^ i) = 0) := by
  classical
  intro K L _ _ _ _ _ p n _ ζ hζ hpn hd i hi
  have hp : p.Prime := Fact.out
  have hpow1 : (ζ ^ i) ^ (p ^ (n + 1)) = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hdvd_ord : orderOf (ζ ^ i) ∣ p ^ (n + 1) := orderOf_dvd_of_pow_eq_one hpow1
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd_ord
  have hk_gt1 : 1 < k := by
    by_contra hle
    push Not at hle
    have hpow_p : (ζ ^ i) ^ p = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hk]
      calc p ^ k ∣ p ^ 1 := pow_dvd_pow p hle
        _ = p := pow_one p
    have hmul : ζ ^ (i * p) = 1 := by
      rw [pow_mul]
      exact hpow_p
    have hdvd_ip : p ^ (n + 1) ∣ i * p := hζ.dvd_of_pow_eq_one (i * p) hmul
    rw [pow_succ] at hdvd_ip
    exact hi (Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd_ip)
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  have hk₀_pos : 0 < k₀ := by omega
  have hprim : IsPrimitiveRoot (ζ ^ i) (p ^ (k₀ + 1)) := by
    rw [← hk]
    exact IsPrimitiveRoot.orderOf (ζ ^ i)
  rw [trace_eq_finrank_mul_minpoly_nextCoeff]
  rw [ultra_minpoly p k₀ hprim hpn hd]
  rw [cyclotomic_prime_pow_nextCoeff_eq_zero p k₀ hk₀_pos]
  simp
