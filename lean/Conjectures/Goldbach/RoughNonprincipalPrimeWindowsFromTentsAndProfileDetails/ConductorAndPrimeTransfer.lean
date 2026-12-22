import Mathlib
import Conjectures.Goldbach.RoughNonprincipalPrimeWindowsFromTentsAndProfileDetails.FaberSchauder

namespace RoughNonprincipalPrimeWindows

open scoped BigOperators

/-- Phase factor `n^{-i t}` from the target statement. -/
noncomputable def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I)

/-- A nonprincipal Dirichlet character has conductor `≥ 3`, dividing the level `q`. -/
lemma conductor_ge_three_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    3 ≤ χ.conductor := by
  have hne0 : χ.conductor ≠ 0 :=
    Nat.ne_of_gt (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q))
  by_contra hlt
  have h12 : χ.conductor = 1 ∨ χ.conductor = 2 := by omega
  have hprim_one : χ.primitiveCharacter = 1 := by
    ext x
    have hsub : Subsingleton (ZMod χ.conductor)ˣ := by
      rcases h12 with h1 | h2
      · rw [h1]; infer_instance
      · rw [h2]; infer_instance
    have hx1 : x = 1 := Subsingleton.elim x 1
    rw [hx1, Units.val_one, map_one, map_one]
  have hχ1 : χ = 1 := by
    have hcl := χ.changeLevel_primitiveCharacter
    rw [hprim_one, map_one] at hcl
    exact hcl.symm
  exact hχ hχ1

/-- On integers coprime to `q`, `χ` agrees with its primitive character `χ.primitiveCharacter`. -/
lemma char_eq_primitive_of_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hcop : n.Coprime q) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level hunit.unit
  rw [χ.changeLevel_primitiveCharacter, hunit.unit_spec] at h1
  rw [h1, ZMod.cast_natCast χ.conductor_dvd_level]

/-- Sum of `log p` over primes dividing `m` (with `1 ≤ m`) is bounded by `log m`. -/
lemma sum_log_prime_dvd_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ Real.log (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hprod_dvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
  have hlog_prod : (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) =
      Real.log (∏ p ∈ m.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
  rw [hlog_prod, ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le

lemma tent_nonneg (a δ x : ℝ) : 0 ≤ tent a δ x := le_max_left _ _

lemma tent_le_one {a δ x : ℝ} (hδ : 0 < δ) : tent a δ x ≤ 1 := by
  unfold tent
  have : 0 ≤ |x - a| / δ := div_nonneg (abs_nonneg _) hδ.le
  exact max_le zero_le_one (by linarith)

lemma tent_pos_iff {a δ x : ℝ} (hδ : 0 < δ) :
    0 < tent a δ x ↔ |x - a| < δ := by
  unfold tent
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, div_lt_one hδ]

/-- Non-prime `vonMangoldt` contribution inside a tent window `tent a' δ' (log n)` is bounded by
an absolute constant via `Chebyshev.psi_sub_theta_le_mul_sqrt`. -/
lemma prime_power_tent_error_le :
    ∃ C_pp : ℝ, 0 < C_pp ∧
      ∀ (a' δ' : ℝ) (M : ℕ), 0 ≤ a' → 0 < δ' → δ' ≤ 1 / 2 →
        (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * tent a' δ' (Real.log n) / Real.sqrt n) ≤ C_pp := by
  obtain ⟨C_cheb, hcheb⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C_pos : ℝ := max 1 C_cheb
  refine ⟨C_pos * Real.exp (1 / 2), by positivity, ?_⟩
  intro a' δ' M ha' hδ'0 hδ'half
  let X1 : ℝ := Real.exp (a' - δ')
  let X2 : ℝ := Real.exp (a' + δ')
  have hX1_pos : 0 < X1 := Real.exp_pos _
  have hX2_pos : 0 < X2 := Real.exp_pos _
  have hsqrtX1_pos : 0 < Real.sqrt X1 := Real.sqrt_pos.mpr hX1_pos
  -- Every contributing `n` lies in `Ioc 0 ⌊X2⌋₊` and satisfies `X1 < n`
  have hterm : ∀ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * tent a' δ' (Real.log n) / Real.sqrt n ≤
        if n ≤ ⌊X2⌋₊ then ArithmeticFunction.vonMangoldt n / Real.sqrt X1 else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    by_cases ht : 0 < tent a' δ' (Real.log n)
    · have habs : |Real.log n - a'| < δ' := (tent_pos_iff hδ'0).mp ht
      rw [abs_lt] at habs
      have hX1_lt : X1 < (n : ℝ) := by
        dsimp only [X1]
        rw [← Real.exp_log hn_pos]
        exact Real.exp_lt_exp.mpr (by linarith [habs.1])
      have hn_le_X2 : (n : ℝ) ≤ X2 := by
        dsimp only [X2]
        rw [← Real.exp_log hn_pos]
        exact Real.exp_le_exp.mpr (by linarith [habs.2])
      have hn_fl : n ≤ ⌊X2⌋₊ := Nat.le_floor hn_le_X2
      simp only [hn_fl, ↓reduceIte]
      have htent1 : tent a' δ' (Real.log n) ≤ 1 := tent_le_one hδ'0
      have hL_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hsq_le : Real.sqrt X1 ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hX1_lt.le
      calc
        ArithmeticFunction.vonMangoldt n * tent a' δ' (Real.log n) / Real.sqrt n
            ≤ ArithmeticFunction.vonMangoldt n * 1 / Real.sqrt n := by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left htent1 hL_nn
        _ = ArithmeticFunction.vonMangoldt n / Real.sqrt n := by rw [mul_one]
        _ ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt X1 :=
          div_le_div_of_nonneg_left hL_nn hsqrtX1_pos hsq_le
    · have ht0 : tent a' δ' (Real.log n) = 0 :=
        le_antisymm (le_of_not_gt ht) (tent_nonneg _ _ _)
      rw [ht0, mul_zero, zero_div]
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hsqrtX1_pos.le
      · exact le_rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, ← Finset.sum_div]
  have hsub : ((Finset.Icc 1 M).filter (fun n => ¬ n.Prime)).filter (fun n => n ≤ ⌊X2⌋₊) ⊆
      (Finset.Ioc 0 ⌊X2⌋₊).filter (fun n => ¬ n.Prime) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, hn.2⟩, hn.1.2⟩
  have hsum_le :
      (∑ n ∈ ((Finset.Icc 1 M).filter (fun n => ¬ n.Prime)).filter (fun n => n ≤ ⌊X2⌋₊),
        ArithmeticFunction.vonMangoldt n) ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊X2⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpsi : (∑ n ∈ (Finset.Ioc 0 ⌊X2⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) ≤ C_pos * Real.sqrt X2 := by
    rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime X2]
    exact (hcheb X2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hratio : Real.sqrt X2 / Real.sqrt X1 = Real.exp δ' := by
    rw [← Real.sqrt_div hX2_pos.le]
    dsimp only [X1, X2]
    rw [← Real.exp_sub, show a' + δ' - (a' - δ') = 2 * δ' by ring,
      show Real.exp (2 * δ') = (Real.exp δ') ^ 2 by rw [← Real.exp_nat_mul]; push_cast; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  calc
    (∑ n ∈ ((Finset.Icc 1 M).filter (fun n => ¬ n.Prime)).filter (fun n => n ≤ ⌊X2⌋₊),
        ArithmeticFunction.vonMangoldt n) / Real.sqrt X1
        ≤ (C_pos * Real.sqrt X2) / Real.sqrt X1 :=
      div_le_div_of_nonneg_right (hsum_le.trans hpsi) hsqrtX1_pos.le
    _ = C_pos * (Real.sqrt X2 / Real.sqrt X1) := by ring
    _ = C_pos * Real.exp δ' := by rw [hratio]
    _ ≤ C_pos * Real.exp (1 / 2) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ'half) (by positivity)

/-- Single-tent prime-sum bound for any nonprincipal character `χ` (mod `q`) and coprimality filter
`p.Coprime v`, deduced from the primitive tent bound hypothesis. -/
theorem nonprincipal_single_tent_prime_bound
    {C : ℝ} (hC : 0 < C)
    (hTent : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive →
      ∀ (a δ t : ℝ) (M : ℕ), 0 ≤ a → 0 < δ → δ ≤ 1 / 2 → Real.exp (a + δ) ≤ M →
        ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * phase t n *
          (ArithmeticFunction.vonMangoldt n : ℂ) *
          (tent a δ (Real.log n) : ℂ) / (Real.sqrt n : ℂ)‖ ≤
          C * Real.log ((q : ℝ) * (3 + |t| + 1 / δ))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (a' δ' t : ℝ) (M v : ℕ),
        0 ≤ a' → 0 < δ' → δ' ≤ 1 / 2 → Real.exp (a' + δ') ≤ M → 1 ≤ v →
        ‖∑ p ∈ (Finset.Icc 1 M).filter (fun p : ℕ => Nat.Prime p ∧ p.Coprime v),
          χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
            (tent a' δ' (Real.log p) : ℂ) / (Real.sqrt p : ℂ)‖ ≤
          C₀ * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
  classical
  obtain ⟨C_pp, hCpp, hpp⟩ := prime_power_tent_error_le
  refine ⟨C + 1 + C_pp, by positivity, ?_⟩
  intro q _ χ hχ a' δ' t M v ha' hδ'0 hδ'half hM hv
  let q₀ : ℕ := χ.conductor
  have hq₀_ge3 : 3 ≤ q₀ := conductor_ge_three_of_ne_one hχ
  have : NeZero q₀ := ⟨by omega⟩
  let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hq₀_le_q : q₀ ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hq_pos : 1 ≤ q := NeZero.pos q
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have h3_le : (3 : ℝ) ≤ 3 + |t| + 1 / δ' := by
    have : 0 < 1 / δ' := by positivity
    linarith [abs_nonneg t]
  have hL_arg : (3 : ℝ) ≤ (q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ') := by
    have hqv : (1 : ℝ) ≤ (q : ℝ) * (v : ℝ) := by nlinarith
    nlinarith
  have hlogL_ge1 : 1 ≤ Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
    have hlog3 : 1 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])
    exact hlog3.trans (Real.log_le_log (by norm_num) hL_arg)
  -- Express target sum as a full sum over `Icc 1 M`
  let A : ℕ → ℂ := fun n =>
    if n.Prime ∧ n.Coprime v then
      χ (n : ZMod q) * phase t n * (Real.log (n : ℝ) : ℂ) *
        (tent a' δ' (Real.log n) : ℂ) / (Real.sqrt n : ℂ)
    else 0
  let B : ℕ → ℂ := fun n =>
    χ₀ (n : ZMod q₀) * phase t n * (ArithmeticFunction.vonMangoldt n : ℂ) *
      (tent a' δ' (Real.log n) : ℂ) / (Real.sqrt n : ℂ)
  have hsumA :
      (∑ p ∈ (Finset.Icc 1 M).filter (fun p : ℕ => Nat.Prime p ∧ p.Coprime v),
        χ (p : ZMod q) * phase t p * (Real.log (p : ℝ) : ℂ) *
          (tent a' δ' (Real.log p) : ℂ) / (Real.sqrt p : ℂ)) =
      ∑ n ∈ Finset.Icc 1 M, A n := by
    rw [Finset.sum_filter]
  rw [hsumA]
  have hsplit : (∑ n ∈ Finset.Icc 1 M, A n) =
      (∑ n ∈ Finset.Icc 1 M, B n) + ∑ n ∈ Finset.Icc 1 M, (A n - B n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- Bound 1: primitive tent sum `‖∑ B n‖ ≤ C * L`
  have hB_bound : ‖∑ n ∈ Finset.Icc 1 M, B n‖ ≤
      C * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
    have h1 := hTent q₀ χ₀ hq₀_ge3 hχ₀_prim a' δ' t M ha' hδ'0 hδ'half hM
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
    have hq₀_le : (q₀ : ℝ) ≤ (q : ℝ) * (v : ℝ) := by
      have : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
      nlinarith
    exact Real.log_le_log (mul_pos hq₀R (by linarith))
      (mul_le_mul_of_nonneg_right hq₀_le (by linarith))
  -- Split `∑ (A n - B n)` into primes and non-primes
  have hdiff_split :
      (∑ n ∈ Finset.Icc 1 M, (A n - B n)) =
        (∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, (A n - B n)) +
        (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), (A n - B n)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime _).symm
  -- Bound 2: prime difference (`p ∣ q * v`) is `≤ log (q * v) ≤ L`
  have hprime_diff : ‖∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, (A n - B n)‖ ≤
      Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
        ‖A p - B p‖ ≤ if p ∈ (q * v).primeFactors then Real.log (p : ℝ) else 0 := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hL_p : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
        ArithmeticFunction.vonMangoldt_apply_prime hp_prime
      have hphase_n : ‖phase t p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have htent_n : ‖(tent a' δ' (Real.log p) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _ _)]
        exact tent_le_one hδ'0
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hp_prime.one_le)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      by_cases hcop : p.Coprime (q * v)
      · have hcop_q : p.Coprime q := (Nat.coprime_mul_iff_right.mp hcop).1
        have hcop_v : p.Coprime v := (Nat.coprime_mul_iff_right.mp hcop).2
        have hAB : A p = B p := by
          dsimp only [A, B]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp_prime, hcop_v⟩),
            hL_p, char_eq_primitive_of_coprime χ hcop_q]
        rw [hAB, sub_self, norm_zero]
        split_ifs
        · exact hlog_nn
        · exact le_rfl
      · have hdvd : p ∣ q * v := not_not.mp (hp_prime.coprime_iff_not_dvd.not.mp hcop)
        have hmem_pf : p ∈ (q * v).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.mul_ne_zero (NeZero.ne q) (by omega)⟩
        simp only [hmem_pf, ↓reduceIte]
        -- Either `¬ p.Coprime v` (so `A p = 0`) or `¬ p.Coprime q` (so `χ p = 0` and `A p = 0`)
        have hAp0 : A p = 0 := by
          dsimp only [A]
          by_cases hcv : p.Coprime v
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp_prime, hcv⟩)]
            have hncq : ¬ p.Coprime q := fun hcq => hcop (Nat.coprime_mul_iff_right.mpr ⟨hcq, hcv⟩)
            have hnu : ¬ IsUnit (p : ZMod q) := fun hu => hncq ((ZMod.isUnit_iff_coprime p q).mp hu)
            rw [MulChar.map_nonunit χ hnu, zero_mul, zero_mul, zero_mul, zero_div]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcv h.2))]
        rw [hAp0, zero_sub, norm_neg]
        dsimp only [B]
        have hlog_norm : ‖(Real.log (p : ℝ) : ℂ)‖ = Real.log (p : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hsq_norm : ‖(Real.sqrt (p : ℝ) : ℂ)‖ = Real.sqrt (p : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [hL_p, norm_div, norm_mul, norm_mul, norm_mul, hphase_n, mul_one, hlog_norm, hsq_norm]
        have hnum : ‖χ₀ (p : ZMod q₀)‖ * Real.log (p : ℝ) * ‖(tent a' δ' (Real.log p) : ℂ)‖ ≤
            Real.log (p : ℝ) := by
          calc
            ‖χ₀ (p : ZMod q₀)‖ * Real.log (p : ℝ) * ‖(tent a' δ' (Real.log p) : ℂ)‖
                ≤ 1 * Real.log (p : ℝ) * 1 := by
              have h1 : ‖χ₀ (p : ZMod q₀)‖ * Real.log (p : ℝ) ≤ 1 * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right (χ₀.norm_le_one _) hlog_nn
              exact mul_le_mul h1 htent_n (norm_nonneg _) (by linarith)
            _ = Real.log (p : ℝ) := by ring
        calc
          ‖χ₀ (p : ZMod q₀)‖ * Real.log (p : ℝ) * ‖(tent a' δ' (Real.log p) : ℂ)‖ /
              Real.sqrt (p : ℝ)
              ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
            div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
          _ ≤ Real.log (p : ℝ) := div_le_self hlog_nn hsqrt_ge1
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter]
    have hsub : ((Finset.Icc 1 M).filter Nat.Prime).filter (fun p => p ∈ (q * v).primeFactors) ⊆
        (q * v).primeFactors := fun p hp => (Finset.mem_filter.mp hp).2
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    have h2 := sum_log_prime_dvd_le (q * v) (Nat.mul_pos (NeZero.pos q) (by omega))
    have h3 : Real.log ((q * v : ℕ) : ℝ) ≤ Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
      rw [Nat.cast_mul]
      exact Real.log_le_log (by positivity) (by nlinarith)
    exact (h1.trans h2).trans h3
  -- Bound 3: non-prime difference is `≤ C_pp ≤ C_pp * L`
  have hnonprime_diff : ‖∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), (A n - B n)‖ ≤
      C_pp * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime),
        ‖A n - B n‖ ≤
          ArithmeticFunction.vonMangoldt n * tent a' δ' (Real.log n) / Real.sqrt n := by
      intro n hn
      have hnp : ¬ n.Prime := (Finset.mem_filter.mp hn).2
      have hAn0 : A n = 0 := by dsimp only [A]; simp only [hnp, false_and, ↓reduceIte]
      rw [hAn0, zero_sub, norm_neg]
      dsimp only [B]
      have hph : ‖phase t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      simp only [norm_div, norm_mul, hph, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (tent_nonneg _ _ _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h1 : ‖χ₀ (n : ZMod q₀)‖ * ArithmeticFunction.vonMangoldt n ≤
          1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right (χ₀.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 (tent_nonneg _ _ _)
    have hsum := (Finset.sum_le_sum hpt).trans (hpp a' δ' M ha' hδ'0 hδ'half)
    calc
      (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), ‖A n - B n‖)
          ≤ C_pp := hsum
      _ = C_pp * 1 := (mul_one _).symm
      _ ≤ C_pp * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) :=
        mul_le_mul_of_nonneg_left hlogL_ge1 hCpp.le
  rw [hdiff_split]
  have hdiff_tot : ‖(∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, (A n - B n)) +
      (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), (A n - B n))‖ ≤
      (1 + C_pp) * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
    calc
      ‖(∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, (A n - B n)) +
          (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), (A n - B n))‖
          ≤ ‖∑ n ∈ (Finset.Icc 1 M).filter Nat.Prime, (A n - B n)‖ +
            ‖∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Prime), (A n - B n)‖ := norm_add_le _ _
      _ ≤ Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) +
          C_pp * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by
        linarith [hprime_diff, hnonprime_diff]
      _ = (1 + C_pp) * Real.log ((q : ℝ) * (v : ℝ) * (3 + |t| + 1 / δ')) := by ring
  linarith

end RoughNonprincipalPrimeWindows
