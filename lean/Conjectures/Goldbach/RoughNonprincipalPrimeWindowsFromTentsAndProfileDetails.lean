import Mathlib
import Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails.FaberSchauder
import Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails.ProfileScaling
import Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails.ConductorAndPrimeTransfer

open RoughNonprincipalPrimeWindows

private lemma hat_rescaled_eq_tent {a δ x : ℝ} (hδ0 : 0 < δ) (j i : ℕ) :
    hat j i ((x - a) / δ) =
      tent (a + δ * ((grid j i + grid j (i + 1)) / 2)) (δ / (2 : ℝ) ^ j) x := by
  unfold hat tent
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set m : ℝ := (grid j i + grid j (i + 1)) / 2
  have harg : |(x - a) / δ - m| / (1 / (2 : ℝ) ^ j) = |x - (a + δ * m)| / (δ / (2 : ℝ) ^ j) := by
    have hsub : (x - a) / δ - m = (x - (a + δ * m)) / δ := by
      field_simp [hδ0.ne']
      ring
    rw [hsub, abs_div, abs_of_pos hδ0]
    field_simp [hδ0.ne', h2j.ne']
  rw [harg]

private lemma geom_comb_le {K ρ S1 S2 : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hS1 : S1 ≤ 1 / (1 - ρ) ^ 2) (hS2 : S2 ≤ 4) :
    2 * K * S1 + (2 + 2 * K / (1 - ρ)) * S2 ≤ 10 * (1 + K) / (1 - ρ) ^ 2 := by
  have h1m_pos : 0 < 1 - ρ := by linarith
  have h1m_le1 : 1 - ρ ≤ 1 := by linarith
  have h1m_sq_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1m_pos
  have h1m_sq_le1 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
  have h1m_sq_le : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith
  have h1 : 2 * K * S1 ≤ 2 * K * (1 / (1 - ρ) ^ 2) := mul_le_mul_of_nonneg_left hS1 (by linarith)
  have h2 : (2 + 2 * K / (1 - ρ)) * S2 ≤ (2 + 2 * K / (1 - ρ)) * 4 :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have h8 : (8 : ℝ) ≤ 8 / (1 - ρ) ^ 2 := by
    rw [le_div_iff₀ h1m_sq_pos]; nlinarith
  have h8K : 8 * K / (1 - ρ) ≤ 8 * K / (1 - ρ) ^ 2 := by
    rw [div_le_div_iff₀ h1m_pos h1m_sq_pos]
    exact mul_le_mul_of_nonneg_left h1m_sq_le (by linarith)
  have heq : 2 * K * (1 / (1 - ρ) ^ 2) + 8 / (1 - ρ) ^ 2 + 8 * K / (1 - ρ) ^ 2 =
      (8 + 10 * K) / (1 - ρ) ^ 2 := by ring
  have h810 : (8 + 10 * K) / (1 - ρ) ^ 2 ≤ 10 * (1 + K) / (1 - ρ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) h1m_sq_pos.le
  have h2' : (2 + 2 * K / (1 - ρ)) * 4 = 8 + 8 * K / (1 - ρ) := by ring
  linarith

private lemma log_dyadic_step_le {q v : ℕ} {δ t L : ℝ} (hq : 1 ≤ q) (hv : 1 ≤ v)
    (hδ0 : 0 < δ) (hL_def : L = Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ)))
    (hlog2_le : Real.log 2 ≤ L) (j : ℕ) :
    Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / (δ / (2 : ℝ) ^ j))) ≤ ((j : ℝ) + 1) * L := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have h3t_nn : 0 ≤ 3 + |t| := by linarith [abs_nonneg t]
  have h1δ_pos : 0 < 1 / δ := by positivity
  have h1δ' : 1 / (δ / (2 : ℝ) ^ j) = (2 : ℝ) ^ j * (1 / δ) := by field_simp [hδ0.ne', h2j_pos.ne']
  have harg_le : (q : ℝ) * (v : ℝ) * (3 + |t| + 1 / (δ / (2 : ℝ) ^ j)) ≤
      (2 : ℝ) ^ j * ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ)) := by
    rw [h1δ']
    have hinner : 3 + |t| + (2 : ℝ) ^ j * (1 / δ) ≤ (2 : ℝ) ^ j * (3 + |t| + 1 / δ) := by nlinarith
    calc
      (q : ℝ) * (v : ℝ) * (3 + |t| + (2 : ℝ) ^ j * (1 / δ))
          ≤ (q : ℝ) * (v : ℝ) * ((2 : ℝ) ^ j * (3 + |t| + 1 / δ)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 : ℝ) ^ j * ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ)) := by ring
  have hpos_lhs : (0 : ℝ) < (q : ℝ) * (v : ℝ) * (3 + |t| + 1 / (δ / (2 : ℝ) ^ j)) := by
    have : 0 < 3 + |t| + 1 / (δ / (2 : ℝ) ^ j) := by
      have : 0 < 1 / (δ / (2 : ℝ) ^ j) := by positivity
      linarith [abs_nonneg t]
    positivity
  have hpos_rhs : (0 : ℝ) < (q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ) := by
    have : 0 < 3 + |t| + 1 / δ := by linarith [abs_nonneg t]
    positivity
  calc
    Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / (δ / (2 : ℝ) ^ j)))
        ≤ Real.log ((2 : ℝ) ^ j * ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ))) :=
      Real.log_le_log hpos_lhs harg_le
    _ = (j : ℝ) * Real.log 2 + L := by
      rw [Real.log_mul h2j_pos.ne' hpos_rhs.ne', Real.log_pow, hL_def]
    _ ≤ (j : ℝ) * L + L := by
      have : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * L :=
        mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg j)
      linarith
    _ = ((j : ℝ) + 1) * L := by ring

theorem Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails : (by
  classical
  exact
    let phase := fun (t : ℝ) (n : ℕ) =>
      Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I)
    let tent := fun (a δ x : ℝ) => max 0 (1 - |x-a| / δ)
    (∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive →
    ∀ (a δ t : ℝ) (M : ℕ), 0 ≤ a → 0 < δ → δ ≤ 1/2 → Real.exp (a+δ) ≤ M →
      ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * phase t n *
        (ArithmeticFunction.vonMangoldt n : ℂ) *
        (tent a δ (Real.log n) : ℂ) / (Real.sqrt n : ℂ)‖ ≤
        C * Real.log ((q : ℝ) * (3 + |t| + 1/δ))) →
    let grid := fun (j i : ℕ) => -1 + 2 * (i : ℝ) / (2:ℝ)^j
    let detail := fun (f : ℝ → ℂ) (j i : ℕ) =>
      f ((grid j i + grid j (i+1))/2) - (f (grid j i) + f (grid j (i+1)))/2
    ∃ D : ℝ, 0 < D ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (a δ t ρ K : ℝ) (M v : ℕ) (f : ℝ → ℂ),
      1 ≤ a → 0 < δ → δ ≤ 1/2 → Real.exp (a+δ) ≤ M → 1 ≤ v →
      0 < ρ → ρ < 1 → 0 ≤ K →
      Continuous f → (∀ x : ℝ, 1 ≤ |x| → f x = 0) →
      (∀ x : ℝ, ‖f x‖ ≤ 1) →
      (∀ j : ℕ, (∑ i ∈ Finset.range (2^j), ‖detail f j i‖) ≤ K * ρ^j) →
      ‖∑ p ∈ (Finset.Icc 1 M).filter (fun p : ℕ => Nat.Prime p ∧ p.Coprime v),
        χ (p : ZMod q) * phase t p * f ((Real.log p-a)/δ) / (Real.sqrt p : ℂ)‖ ≤
        D * (1+K) / (1-ρ)^2 *
          Real.log ((q : ℝ) * v * (3 + |t| + 1/δ)) / a) := by
  classical
  dsimp only
  rintro ⟨C, hC, hTent⟩
  obtain ⟨C₀, hC₀, hSingle⟩ := nonprincipal_single_tent_prime_bound hC hTent
  refine ⟨10 * C₀, by positivity, ?_⟩
  intro q _ χ hχ a δ t ρ K M v f ha hδ0 hδhalf hM hv hρ0 hρ1 hK hf_cont hf_bd hf_le1 hdet
  let Pset : Finset ℕ := (Finset.Icc 1 M).filter (fun p : ℕ => Nat.Prime p ∧ p.Coprime v)
  let L : ℝ := Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ))
  have ha_pos : 0 < a := by linarith
  have h1m_pos : 0 < 1 - ρ := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have h3_le : (3 : ℝ) ≤ 3 + |t| + 1 / δ := by
    have : 0 < 1 / δ := by positivity
    linarith [abs_nonneg t]
  have hL_arg : (3 : ℝ) ≤ (q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ) := by
    have hqv : (1 : ℝ) ≤ (q : ℝ) * (v : ℝ) := by nlinarith
    nlinarith
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have hlog3 : 1 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])
    exact hlog3.trans (Real.log_le_log (by norm_num) hL_arg)
  have hlog2_le_L : Real.log 2 ≤ L :=
    (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)).trans
      (Real.log_le_log (by norm_num) hL_arg)
  let g : ℝ → ℂ := scaledProfile a δ f
  have hg_cont : Continuous g := scaledProfile_continuous ha δ hf_cont
  have hg_bd : ∀ x : ℝ, 1 ≤ |x| → g x = 0 := fun x hx => scaledProfile_eq_zero_of_abs_ge_one a δ hf_bd hx
  -- Multiply target sum by `a` to introduce `log p` via `g`
  let S_target : ℂ := ∑ p ∈ Pset,
    χ (p : ZMod q) * phase t p * f ((Real.log p - a) / δ) / (Real.sqrt p : ℂ)
  let S_g : ℂ := ∑ p ∈ Pset,
    χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
      g ((Real.log p - a) / δ) / (Real.sqrt p : ℂ)
  have haS_eq : (a : ℂ) * S_target = S_g := by
    dsimp only [S_target, S_g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsc := scaledProfile_mul_log_eq (y := Real.log (p : ℝ)) ha hδ0 hδhalf hf_bd
    dsimp only [g]
    calc
      (a : ℂ) * (χ (p : ZMod q) * phase t p * f ((Real.log p - a) / δ) / (Real.sqrt p : ℂ))
          = χ (p : ZMod q) * phase t p * (f ((Real.log p - a) / δ) * (a : ℂ)) / (Real.sqrt p : ℂ) := by
        ring
      _ = χ (p : ZMod q) * phase t p *
            (scaledProfile a δ f ((Real.log p - a) / δ) * (Real.log (p : ℝ) : ℂ)) /
            (Real.sqrt p : ℂ) := by rw [← hsc]
      _ = χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
            scaledProfile a δ f ((Real.log p - a) / δ) / (Real.sqrt p : ℂ) := by ring
  -- Bound `‖S_g‖` using uniform Faber-Schauder approximation and `le_of_forall_pos_le_add`
  have hSg_le : ‖S_g‖ ≤ 10 * C₀ * (1 + K) / (1 - ρ) ^ 2 * L := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let W_tot : ℝ := 1 + ∑ p ∈ Pset, Real.log (p : ℝ)
    have hW_pos : 0 < W_tot := by
      dsimp only [W_tot]
      have hnn : 0 ≤ ∑ p ∈ Pset, Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp =>
          Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)
      linarith
    obtain ⟨J, hJ⟩ := exists_interp_uniform_approx g hg_cont hg_bd (div_pos hε hW_pos)
    let S_J : ℂ := ∑ p ∈ Pset,
      χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
        interp g J ((Real.log p - a) / δ) / (Real.sqrt p : ℂ)
    let S_rem : ℂ := ∑ p ∈ Pset,
      χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
        (g ((Real.log p - a) / δ) - interp g J ((Real.log p - a) / δ)) / (Real.sqrt p : ℂ)
    have hsplit : S_g = S_J + S_rem := by
      dsimp only [S_g, S_J, S_rem]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hrem_le : ‖S_rem‖ ≤ ε := by
      dsimp only [S_rem]
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ Pset,
          ‖χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
            (g ((Real.log p - a) / δ) - interp g J ((Real.log p - a) / δ)) / (Real.sqrt p : ℂ)‖ ≤
          Real.log (p : ℝ) * (ε / W_tot) := by
        intro p hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hp_prime.one_le)
        have hph : ‖phase t p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hlog_norm : ‖(Real.log (p : ℝ) : ℂ)‖ = Real.log (p : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hsq_norm : ‖(Real.sqrt (p : ℝ) : ℂ)‖ = Real.sqrt (p : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [norm_div, norm_mul, norm_mul, norm_mul, hph, mul_one, hlog_norm, hsq_norm]
        have hnum : ‖χ (p : ZMod q)‖ * Real.log (p : ℝ) *
            ‖g ((Real.log p - a) / δ) - interp g J ((Real.log p - a) / δ)‖ ≤
            Real.log (p : ℝ) * (ε / W_tot) := by
          have h1 : ‖χ (p : ZMod q)‖ * Real.log (p : ℝ) ≤ 1 * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) hlog_nn
          rw [one_mul] at h1
          exact mul_le_mul h1 (hJ _) (norm_nonneg _) hlog_nn
        calc
          ‖χ (p : ZMod q)‖ * Real.log (p : ℝ) *
              ‖g ((Real.log p - a) / δ) - interp g J ((Real.log p - a) / δ)‖ / Real.sqrt (p : ℝ)
              ≤ (Real.log (p : ℝ) * (ε / W_tot)) / Real.sqrt (p : ℝ) :=
            div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
          _ ≤ Real.log (p : ℝ) * (ε / W_tot) := div_le_self (by positivity) hsq_ge1
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      have hW_le : (∑ p ∈ Pset, Real.log (p : ℝ)) ≤ W_tot := by dsimp only [W_tot]; linarith
      calc
        (∑ p ∈ Pset, Real.log (p : ℝ)) * (ε / W_tot) ≤ W_tot * (ε / W_tot) :=
          mul_le_mul_of_nonneg_right hW_le (by positivity)
        _ = ε := mul_div_cancel₀ ε hW_pos.ne'
    -- Expand `S_J` by swapping sums over `p` and `(j, i)`
    have hSJ_eq : S_J = ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (2 ^ j),
        detail g j i * ∑ p ∈ Pset,
          χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
            (tent (a + δ * ((grid j i + grid j (i + 1)) / 2)) (δ / (2 : ℝ) ^ j) (Real.log p) : ℂ) /
            (Real.sqrt p : ℂ) := by
      dsimp only [S_J]
      simp_rw [interp, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro p _
      rw [hat_rescaled_eq_tent hδ0 j i]
      ring
    have hSJ_le : ‖S_J‖ ≤ 10 * C₀ * (1 + K) / (1 - ρ) ^ 2 * L := by
      rw [hSJ_eq]
      refine (norm_sum_le _ _).trans ?_
      have hlevel : ∀ j ∈ Finset.range J,
          ‖∑ i ∈ Finset.range (2 ^ j), detail g j i * ∑ p ∈ Pset,
            χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
              (tent (a + δ * ((grid j i + grid j (i + 1)) / 2)) (δ / (2 : ℝ) ^ j) (Real.log p) : ℂ) /
              (Real.sqrt p : ℂ)‖ ≤
          (∑ i ∈ Finset.range (2 ^ j), ‖detail g j i‖) * (C₀ * (((j : ℝ) + 1) * L)) := by
        intro j _
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_lt : i < 2 ^ j := Finset.mem_range.mp hi
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        let a' : ℝ := a + δ * ((grid j i + grid j (i + 1)) / 2)
        let δ' : ℝ := δ / (2 : ℝ) ^ j
        have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have hx0 := grid_mem_Icc j i hi_lt.le
        have hx1 := grid_mem_Icc j (i + 1) hi_lt
        have ha'0 : 0 ≤ a' := by
          dsimp only [a']
          have hm : -1 ≤ (grid j i + grid j (i + 1)) / 2 := by linarith [hx0.1, hx1.1]
          nlinarith
        have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
        have hδ'half : δ' ≤ 1 / 2 := by
          dsimp only [δ']
          exact (div_le_self hδ0.le h2j_ge1).trans hδhalf
        have hM' : Real.exp (a' + δ') ≤ (M : ℝ) := by
          have hsum_eq : a' + δ' = a + δ * grid j (i + 1) := by
            dsimp only [a', δ']
            have hmid := grid_right_sub_mid j i
            have : δ / (2 : ℝ) ^ j = δ * (1 / (2 : ℝ) ^ j) := by ring
            nlinarith
          have hle_ad : a' + δ' ≤ a + δ := by
            rw [hsum_eq]
            nlinarith [hx1.2]
          exact (Real.exp_le_exp.mpr hle_ad).trans hM
        have hs := hSingle q χ hχ a' δ' t M v ha'0 hδ'0 hδ'half hM' hv
        refine hs.trans ?_
        have hlog_step : Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) ≤ ((j : ℝ) + 1) * L :=
          log_dyadic_step_le (NeZero.pos q) hv hδ0 rfl hlog2_le_L j
        exact mul_le_mul_of_nonneg_left hlog_step hC₀.le
      refine (Finset.sum_le_sum hlevel).trans ?_
      have hdet_g : ∀ j ∈ Finset.range J,
          (∑ i ∈ Finset.range (2 ^ j), ‖detail g j i‖) * (C₀ * (((j : ℝ) + 1) * L)) ≤
          (C₀ * L) * (2 * K * (((j : ℝ) + 1) * ρ ^ j) +
            (2 + 2 * K / (1 - ρ)) * (((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j)) := by
        intro j _
        have hg_j := scaledProfile_detail_sum_le ha hδ0 hδhalf hρ0 hρ1 hK hf_bd hf_le1 hdet j
        have hfac_nn : 0 ≤ C₀ * (((j : ℝ) + 1) * L) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hg_j hfac_nn
        linarith
      refine (Finset.sum_le_sum hdet_g).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_rho := sum_succ_mul_pow_le hρ0.le hρ1 J
      have hsum_half : (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) ≤ 4 := by
        have h := sum_succ_mul_pow_le (ρ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) J
        norm_num at h
        exact h
      have hinner_le :
          2 * K * (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * ρ ^ j) +
            (2 + 2 * K / (1 - ρ)) * (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) ≤
          10 * (1 + K) / (1 - ρ) ^ 2 :=
        geom_comb_le hK hρ0 hρ1 hsum_rho hsum_half
      calc
        C₀ * L * (2 * K * (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * ρ ^ j) +
            (2 + 2 * K / (1 - ρ)) * (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j))
            ≤ C₀ * L * (10 * (1 + K) / (1 - ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
        _ = 10 * C₀ * (1 + K) / (1 - ρ) ^ 2 * L := by ring
    rw [hsplit]
    calc
      ‖S_J + S_rem‖ ≤ ‖S_J‖ + ‖S_rem‖ := norm_add_le _ _
      _ ≤ 10 * C₀ * (1 + K) / (1 - ρ) ^ 2 * L + ε := add_le_add hSJ_le hrem_le
  -- Divide by `a ≥ 1`
  have ha_norm : ‖(a : ℂ) * S_target‖ = a * ‖S_target‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
  rw [haS_eq] at ha_norm
  change ‖S_target‖ ≤ 10 * C₀ * (1 + K) / (1 - ρ) ^ 2 * L / a
  rw [le_div_iff₀ ha_pos]
  linarith
