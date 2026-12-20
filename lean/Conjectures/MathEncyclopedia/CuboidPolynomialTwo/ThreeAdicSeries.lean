import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Adic Convergent Power Series, Local Uniqueness, and Algebraic Abel Identity

This module establishes the elementary 3-adic analytic and algebraic toolkit over `ℤ_[3]` and
`ℚ_[3]` needed for the Chabauty-Coleman proof on Sharipov's second cuboid polynomial:
- convergent evaluation `eval3`, shift `shift3`, substitution `subst3`, and formal integration
  `intEval3` on the open unit disk `3 ℤ_[3]`;
- the chain rule `intEval3_chain` via ultrametric finite-sum approximation;
- power series square root `sqrtSeries` / `invSqrtSeries` / `sqrtUnit3` and divided-difference
  power series `divDiffSeries` (with zero diagonal singularities);
- local uniqueness (Lemma 3) and the Weierstrass `T = (0, 0)` disk uniqueness lemma;
- the purely algebraic Abel identity `abel_quad_quad` over `PowerSeries ℚ_[3]` without any
  field extensions of `ℚ_[3]`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries Filter Topology

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Shorthand for the 3-adic integers. -/
abbrev Z3 := ℤ_[3]

/-- Shorthand for the 3-adic rationals. -/
abbrev Q3 := ℚ_[3]

/-! ### Section 1: Basic 3-adic Valuation and Norm Helpers -/

lemma norm_three_Q3 : ‖(3 : Q3)‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

lemma norm_three_Z3 : ‖(3 : Z3)‖ = (3 : ℝ)⁻¹ := by
  simpa using (PadicInt.norm_p (p := 3))

lemma mem_maximalIdeal_Z3_iff {x : Z3} :
    x ∈ IsLocalRing.maximalIdeal Z3 ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  constructor
  · intro hne; exact lt_of_le_of_ne hle hne
  · intro hlt; exact ne_of_lt hlt

lemma norm_lt_one_iff_toZMod_eq_zero {x : Z3} :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, mem_maximalIdeal_Z3_iff]

lemma norm_eq_one_of_toZMod_ne_zero {x : Z3} (hx : PadicInt.toZMod x ≠ 0) :
    ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hnotlt : ¬ ‖x‖ < 1 := fun h => hx (norm_lt_one_iff_toZMod_eq_zero.mp h)
  linarith

lemma isUnit_of_toZMod_ne_zero {x : Z3} (hx : PadicInt.toZMod x ≠ 0) :
    IsUnit x :=
  PadicInt.isUnit_iff.mpr (norm_eq_one_of_toZMod_ne_zero hx)

lemma dvd_three_of_norm_lt_one {x : Z3} (hx : ‖x‖ < 1) :
    (3 : Z3) ∣ x := by
  have hmem : x ∈ IsLocalRing.maximalIdeal Z3 := mem_maximalIdeal_Z3_iff.mpr hx
  rw [PadicInt.maximalIdeal_eq_span_p] at hmem
  simpa [Ideal.mem_span_singleton] using hmem

lemma norm_le_inv_three_of_lt_one {x : Z3} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (3 : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := dvd_three_of_norm_lt_one hx
  rw [norm_mul, norm_three_Z3]
  have hy : ‖y‖ ≤ 1 := PadicInt.norm_le_one y
  nlinarith

lemma norm_lt_one_of_le_inv_three {x : Z3} (hx : ‖x‖ ≤ (3 : ℝ)⁻¹) :
    ‖x‖ < 1 := by
  linarith

lemma norm_pow_le_inv_three_pow {x : Z3} (hx : ‖x‖ < 1) (n : ℕ) :
    ‖x ^ n‖ ≤ ((3 : ℝ)⁻¹) ^ n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg x) (norm_le_inv_three_of_lt_one hx) n

lemma three_pow_multiplicity_le {n : ℕ} (hn : 0 < n) :
    3 ^ multiplicity 3 n ≤ n :=
  Nat.le_of_dvd hn (pow_multiplicity_dvd 3 n)

lemma norm_natCast_Q3_ge_inv {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ ≤ ‖(n : Q3)‖ := by
  have hne : (n : Q3) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hv : ‖(n : Q3)‖ = ((3 : ℝ) ^ (multiplicity 3 n))⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast n, zpow_neg, zpow_natCast]
    norm_num
  rw [hv]
  have hle : ((3 ^ multiplicity 3 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast three_pow_multiplicity_le hn
  have hpos : (0 : ℝ) < (3 : ℝ) ^ multiplicity 3 n := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat] at hle
  exact inv_anti₀ hpos hle

lemma norm_inv_natCast_Q3_le {n : ℕ} (hn : 0 < n) :
    ‖((n : Q3)⁻¹)‖ ≤ (n : ℝ) := by
  rw [norm_inv]
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have h := inv_anti₀ hpos (norm_natCast_Q3_ge_inv hn)
  simpa using h

lemma multiplicity_succ_le_pred {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 3 (n + 1) ≤ n - 1 := by
  have hlt : n + 1 < 3 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · have hk : 1 ≤ k + 1 := by omega
        have h1 := ih hk
        have h2 : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
        omega
  have hle : 3 ^ multiplicity 3 (n + 1) ≤ n + 1 :=
    three_pow_multiplicity_le (Nat.succ_pos n)
  have hpow : 3 ^ multiplicity 3 (n + 1) < 3 ^ n := lt_of_le_of_lt hle hlt
  have hltv : multiplicity 3 (n + 1) < n :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hpow
  omega

lemma multiplicity_succ_le_sub_two {n : ℕ} (hn : 4 ≤ n) :
    multiplicity 3 (n + 1) ≤ n - 2 := by
  have hle3 : n + 1 ≤ 3 ^ (n - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => norm_num
    | succ k ih =>
      have h1 : 4 + (k + 1) - 2 = (4 + k - 2) + 1 := by omega
      rw [h1, pow_succ]
      omega
  have hle : 3 ^ multiplicity 3 (n + 1) ≤ 3 ^ (n - 2) :=
    (three_pow_multiplicity_le (Nat.succ_pos n)).trans hle3
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp hle

lemma norm_inv_natCast_succ_Q3_eq (n : ℕ) :
    ‖(((n + 1 : ℕ) : Q3)⁻¹)‖ = (3 : ℝ) ^ multiplicity 3 (n + 1) := by
  have hne : ((n + 1 : ℕ) : Q3) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast (n + 1),
    zpow_neg, zpow_natCast, inv_inv]
  norm_num

/-- Unit proof for `2` in `ℤ_[3]`. -/
lemma isUnit_two_Z3 : IsUnit (2 : Z3) :=
  isUnit_of_toZMod_ne_zero (by rw [map_ofNat]; decide)

/-- Explicit inverse of `2` in `ℤ_[3]`. -/
noncomputable def inv2Z3 : Z3 := (isUnit_two_Z3.unit⁻¹ : Z3ˣ)

/-- Explicit inverse of `4` in `ℤ_[3]`. -/
noncomputable def inv4Z3 : Z3 := inv2Z3 * inv2Z3

@[simp] lemma two_mul_inv2Z3 : (2 : Z3) * inv2Z3 = 1 := by
  change (isUnit_two_Z3.unit : Z3) * (isUnit_two_Z3.unit⁻¹ : Z3ˣ) = 1
  exact Units.mul_inv isUnit_two_Z3.unit

@[simp] lemma inv2Z3_mul_two : inv2Z3 * (2 : Z3) = 1 := by
  rw [mul_comm, two_mul_inv2Z3]

@[simp] lemma four_mul_inv4Z3 : (4 : Z3) * inv4Z3 = 1 := by
  calc (4 : Z3) * (inv2Z3 * inv2Z3)
      = ((2 : Z3) * inv2Z3) * ((2 : Z3) * inv2Z3) := by ring
    _ = 1 := by simp

@[simp] lemma inv4Z3_mul_four : inv4Z3 * (4 : Z3) = 1 := by
  rw [mul_comm, four_mul_inv4Z3]

@[simp] lemma toZMod_inv2Z3 : PadicInt.toZMod inv2Z3 = 2 := by
  have h := congrArg PadicInt.toZMod two_mul_inv2Z3
  simp only [map_mul, map_ofNat, map_one] at h
  have h2 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
  calc PadicInt.toZMod inv2Z3 = 1 * PadicInt.toZMod inv2Z3 := (one_mul _).symm
    _ = 2 * (2 * PadicInt.toZMod inv2Z3) := by rw [← mul_assoc, h2]
    _ = 2 := by rw [h, mul_one]

lemma coe_inv2Z3 : (inv2Z3 : Q3) = (2 : Q3)⁻¹ := by
  have h := congrArg (PadicInt.Coe.ringHom (p := 3)) two_mul_inv2Z3
  simp only [map_mul, map_ofNat, map_one, PadicInt.Coe.ringHom_apply] at h
  exact eq_inv_of_mul_eq_one_right h

/-! ### Section 2: Ultrametric Summability, `eval3`, `shift3`, `subst3`, and `intEval3` -/

lemma tendsto_zero_of_norm_le_geom {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C * ((3 : ℝ)⁻¹) ^ n) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg (f n)) hf ?_
  have h1 : Tendsto (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.const_mul C

lemma tendsto_mul_geom_zero :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((3 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) * ((3 : ℝ)⁻¹) ^ n ≤ 2 * ((2 : ℝ) / 3) ^ n := by
    intro n
    have hpow : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
    have h1 : ((2 : ℝ) / 3) ^ n = (2 : ℝ) ^ n * ((3 : ℝ)⁻¹) ^ n := by
      rw [div_eq_mul_inv, mul_pow]
    rw [h1]
    have hpos : (0 : ℝ) ≤ ((3 : ℝ)⁻¹) ^ n := by positivity
    nlinarith
  refine squeeze_zero (fun n => by positivity) hle ?_
  have h2 : Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h2.const_mul 2

lemma summable_of_tendsto_zero_nat {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] {f : ℕ → E} (hf : Tendsto f atTop (𝓝 0)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop]

lemma summable_of_norm_le_geom {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] {f : ℕ → E} {C : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C * ((3 : ℝ)⁻¹) ^ n) : Summable f :=
  summable_of_tendsto_zero_nat (tendsto_zero_of_norm_le_geom hf)

lemma tendsto_finset_sum_tsum_of_summable {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hf : Summable f) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
  hf.hasSum.tendsto_sum_nat

/-- Evaluation of a `ℤ_[3]` formal power series at `q ∈ ℤ_[3]` (converges for `‖q‖ < 1`). -/
noncomputable def eval3 (F : PowerSeries Z3) (q : Z3) : Z3 :=
  ∑' n : ℕ, PowerSeries.coeff n F * q ^ n

lemma summable_eval3 (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => PowerSeries.coeff n F * q ^ n) := by
  refine summable_of_norm_le_geom (C := 1) fun n => ?_
  rw [one_mul, norm_mul]
  calc ‖PowerSeries.coeff n F‖ * ‖q ^ n‖
      ≤ 1 * ((3 : ℝ)⁻¹) ^ n := mul_le_mul (PadicInt.norm_le_one _)
        (norm_pow_le_inv_three_pow hq n) (norm_nonneg _) zero_le_one
    _ = ((3 : ℝ)⁻¹) ^ n := one_mul _

lemma eval3_zero (q : Z3) : eval3 0 q = 0 := by
  simp [eval3]

lemma eval3_C (a q : Z3) : eval3 (PowerSeries.C a) q = a := by
  unfold eval3
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C_of_ne_zero hn]

lemma eval3_one (q : Z3) : eval3 1 q = 1 := by
  simpa using eval3_C 1 q

lemma eval3_X (q : Z3) : eval3 PowerSeries.X q = q := by
  unfold eval3
  rw [tsum_eq_single 1]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

lemma eval3_at_zero (F : PowerSeries Z3) : eval3 F 0 = PowerSeries.constantCoeff F := by
  unfold eval3
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma eval3_add (F G : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (F + G) q = eval3 F q + eval3 G q := by
  unfold eval3
  simp only [map_add, add_mul]
  exact (summable_eval3 F hq).tsum_add (summable_eval3 G hq)

lemma eval3_neg (F : PowerSeries Z3) (q : Z3) :
    eval3 (-F) q = -eval3 F q := by
  unfold eval3
  simp only [map_neg, neg_mul]
  exact tsum_neg

lemma eval3_sub (F G : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (F - G) q = eval3 F q - eval3 G q := by
  rw [sub_eq_add_neg, eval3_add _ _ hq, eval3_neg, sub_eq_add_neg]

lemma norm_sub_partialSum_eval3 (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) (N : ℕ) :
    ‖eval3 F q - ∑ n ∈ Finset.range N, PowerSeries.coeff n F * q ^ n‖ ≤ ((3 : ℝ)⁻¹) ^ N := by
  have hs := summable_eval3 F hq
  have htail : eval3 F q - ∑ n ∈ Finset.range N, PowerSeries.coeff n F * q ^ n =
      ∑' k : ℕ, PowerSeries.coeff (k + N) F * q ^ (k + N) := by
    have hsplit := hs.sum_add_tsum_nat_add N
    unfold eval3
    rw [← hsplit]
    abel
  rw [htail]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  rw [norm_mul]
  calc ‖PowerSeries.coeff (k + N) F‖ * ‖q ^ (k + N)‖
      ≤ 1 * ((3 : ℝ)⁻¹) ^ (k + N) := mul_le_mul (PadicInt.norm_le_one _)
        (norm_pow_le_inv_three_pow hq (k + N)) (norm_nonneg _) zero_le_one
    _ = ((3 : ℝ)⁻¹) ^ (k + N) := one_mul _
    _ ≤ ((3 : ℝ)⁻¹) ^ N := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left N k)

lemma eval3_mul (F G : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (F * G) q = eval3 F q * eval3 G q := by
  have hF := tendsto_finset_sum_tsum_of_summable (summable_eval3 F hq)
  have hG := tendsto_finset_sum_tsum_of_summable (summable_eval3 G hq)
  have hFG := tendsto_finset_sum_tsum_of_summable (summable_eval3 (F * G) hq)
  have hprod : Tendsto (fun N =>
      (∑ i ∈ Finset.range N, PowerSeries.coeff i F * q ^ i) *
      (∑ j ∈ Finset.range N, PowerSeries.coeff j G * q ^ j))
      atTop (𝓝 (eval3 F q * eval3 G q)) := hF.mul hG
  have hdiff : Tendsto (fun N =>
      (∑ i ∈ Finset.range N, PowerSeries.coeff i F * q ^ i) *
      (∑ j ∈ Finset.range N, PowerSeries.coeff j G * q ^ j) -
      ∑ n ∈ Finset.range N, PowerSeries.coeff n (F * G) * q ^ n) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_geom (C := 1) fun N => ?_
    rw [one_mul]
    have hsum_eq :
        (∑ i ∈ Finset.range N, PowerSeries.coeff i F * q ^ i) *
        (∑ j ∈ Finset.range N, PowerSeries.coeff j G * q ^ j) -
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (F * G) * q ^ n =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
          (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) * q ^ (p.1 + p.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hterm : ∀ p : ℕ × ℕ,
          PowerSeries.coeff p.1 F * q ^ p.1 * (PowerSeries.coeff p.2 G * q ^ p.2) =
          (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) * q ^ (p.1 + p.2) := by
        intro p; rw [pow_add]; ring
      simp_rw [hterm]
      have hlow : ∑ n ∈ Finset.range N, PowerSeries.coeff n (F * G) * q ^ n =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ N ≤ p.1 + p.2),
            (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) * q ^ (p.1 + p.2) := by
        simp_rw [PowerSeries.coeff_mul, Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
        · intro ⟨n, i, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le]
          omega
        · intro ⟨n₁, p₁⟩ h₁ ⟨n₂, p₂⟩ h₂ heq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h₁ h₂
          have hp : p₁ = p₂ := heq
          subst hp
          have hn : n₁ = n₂ := by omega
          subst hn; rfl
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le] at hp
          refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
          simp [hp.2]
        · intro ⟨n, p⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          rw [hx.2]
      rw [hlow]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.range N ×ˢ Finset.range N) (fun p => N ≤ p.1 + p.2)
        (fun p => (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) * q ^ (p.1 + p.2))
      rw [← hpart, add_sub_cancel_right]
    rw [hsum_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p hp => ?_
    have hge : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    rw [norm_mul]
    calc ‖PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G‖ * ‖q ^ (p.1 + p.2)‖
        ≤ 1 * ((3 : ℝ)⁻¹) ^ (p.1 + p.2) := mul_le_mul (PadicInt.norm_le_one _)
          (norm_pow_le_inv_three_pow hq _) (norm_nonneg _) zero_le_one
      _ = ((3 : ℝ)⁻¹) ^ (p.1 + p.2) := one_mul _
      _ ≤ ((3 : ℝ)⁻¹) ^ N := pow_le_pow_of_le_one (by positivity) (by norm_num) hge
  have hsub := hprod.sub hFG
  exact (sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff)).symm

lemma eval3_pow (F : PowerSeries Z3) (n : ℕ) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (F ^ n) q = (eval3 F q) ^ n := by
  induction n with
  | zero => simp [eval3_one]
  | succ k ih => rw [pow_succ, pow_succ, eval3_mul _ _ hq, ih]

lemma eval3_poly (p : Polynomial Z3) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (p : PowerSeries Z3) q = p.eval q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.coe_add, eval3_add _ _ hq, Polynomial.eval_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.coe_monomial, Polynomial.eval_monomial]
    unfold eval3
    rw [tsum_eq_single n]
    · simp
    · intro k hk
      simp [PowerSeries.coeff_monomial, hk]

/-- Ring homomorphism version of `eval3` at a fixed `q ∈ 3 ℤ_[3]`. -/
noncomputable def eval3Hom {q : Z3} (hq : ‖q‖ < 1) : PowerSeries Z3 →+* Z3 where
  toFun F := eval3 F q
  map_one' := eval3_one q
  map_mul' F G := eval3_mul F G hq
  map_zero' := eval3_zero q
  map_add' F G := eval3_add F G hq

@[simp] lemma eval3Hom_apply {q : Z3} (hq : ‖q‖ < 1) (F : PowerSeries Z3) :
    eval3Hom hq F = eval3 F q := rfl

lemma toZMod_eval3 (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    PadicInt.toZMod (eval3 F q) = PadicInt.toZMod (PowerSeries.constantCoeff F) := by
  have h1 := norm_sub_partialSum_eval3 F hq 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff] at h1
  have hlt : ‖eval3 F q - PowerSeries.constantCoeff F‖ < 1 := by linarith
  have hz := norm_lt_one_iff_toZMod_eq_zero.mp hlt
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Shift `shift3 F c` representing `F(c + X)` in `ℤ_[3][[X]]` for `‖c‖ < 1`. -/
noncomputable def shift3 (F : PowerSeries Z3) (c : Z3) : PowerSeries Z3 :=
  PowerSeries.mk fun k =>
    ∑' m : ℕ, (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m

lemma summable_shift3_coeff (F : PowerSeries Z3) {c : Z3} (hc : ‖c‖ < 1) (k : ℕ) :
    Summable (fun m : ℕ =>
      (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m) := by
  refine summable_of_norm_le_geom (C := 1) fun m => ?_
  rw [one_mul, norm_mul]
  calc ‖(Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F‖ * ‖c ^ m‖
      ≤ 1 * ((3 : ℝ)⁻¹) ^ m := mul_le_mul (PadicInt.norm_le_one _)
        (norm_pow_le_inv_three_pow hc m) (norm_nonneg _) zero_le_one
    _ = ((3 : ℝ)⁻¹) ^ m := one_mul _

lemma constantCoeff_shift3 (F : PowerSeries Z3) (c : Z3) :
    PowerSeries.constantCoeff (shift3 F c) = eval3 F c := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, shift3, PowerSeries.coeff_mk]
  simp [eval3]

lemma shift3_zero_center (F : PowerSeries Z3) : shift3 F 0 = F := by
  ext k
  rw [shift3, PowerSeries.coeff_mk, tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

lemma eval3_shift3 (F : PowerSeries Z3) {c q : Z3} (hc : ‖c‖ < 1) (hq : ‖q‖ < 1) :
    eval3 (shift3 F c) q = eval3 F (c + q) := by
  have hcq : ‖c + q‖ < 1 := PadicInt.norm_lt_one_add hc hq
  have hL := tendsto_finset_sum_tsum_of_summable (summable_eval3 (shift3 F c) hq)
  have hR := tendsto_finset_sum_tsum_of_summable (summable_eval3 F hcq)
  have hdiff : Tendsto (fun N =>
      (∑ k ∈ Finset.range N, PowerSeries.coeff k (shift3 F c) * q ^ k) -
      (∑ n ∈ Finset.range N, PowerSeries.coeff n F * (c + q) ^ n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_geom (C := 1) fun N => ?_
    rw [one_mul]
    have hsplit : ∀ k < N,
        PowerSeries.coeff k (shift3 F c) * q ^ k =
        (∑ m ∈ Finset.range (N - k),
          (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m * q ^ k) +
        (∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
          PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))) * q ^ k := by
      intro k _
      rw [shift3, PowerSeries.coeff_mk]
      have hs := (summable_shift3_coeff F hc k).sum_add_tsum_nat_add (N - k)
      rw [← hs, add_mul, Finset.sum_mul]
    have hmain :
        (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
          (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m * q ^ k) =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n F * (c + q) ^ n := by
      have hbin : ∀ n : ℕ, PowerSeries.coeff n F * (c + q) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : Z3) * PowerSeries.coeff n F * c ^ (n - k) * q ^ k := by
        intro n
        rw [add_comm c q, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hbin]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, m⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
        omega
      · intro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨h1, h2⟩
        subst h2
        have : m₁ = m₂ := by omega
        subst this; rfl
      · intro ⟨n, k⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨⟨k, n - k⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hx.2)]
      · intro ⟨k, m⟩ _
        simp
    have hrew :
        (∑ k ∈ Finset.range N, PowerSeries.coeff k (shift3 F c) * q ^ k) -
        (∑ n ∈ Finset.range N, PowerSeries.coeff n F * (c + q) ^ n) =
        ∑ k ∈ Finset.range N,
          (∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
            PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))) * q ^ k := by
      have h1 : ∑ k ∈ Finset.range N, PowerSeries.coeff k (shift3 F c) * q ^ k =
          (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
            (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m * q ^ k) +
          ∑ k ∈ Finset.range N,
            (∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
              PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))) * q ^ k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk => hsplit k (Finset.mem_range.mp hk)
      rw [h1, hmain, add_sub_cancel_left]
    rw [hrew]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    rw [norm_mul]
    have htail : ‖∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
        PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))‖ ≤
        ((3 : ℝ)⁻¹) ^ (N - k) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
      rw [norm_mul]
      calc ‖(Nat.choose (k + (j + (N - k))) k : Z3) *
            PowerSeries.coeff (k + (j + (N - k))) F‖ * ‖c ^ (j + (N - k))‖
          ≤ 1 * ((3 : ℝ)⁻¹) ^ (j + (N - k)) := mul_le_mul (PadicInt.norm_le_one _)
            (norm_pow_le_inv_three_pow hc _) (norm_nonneg _) zero_le_one
        _ = ((3 : ℝ)⁻¹) ^ (j + (N - k)) := one_mul _
        _ ≤ ((3 : ℝ)⁻¹) ^ (N - k) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left _ _)
    calc _ ≤ ((3 : ℝ)⁻¹) ^ (N - k) * ((3 : ℝ)⁻¹) ^ k :=
          mul_le_mul htail (norm_pow_le_inv_three_pow hq k) (norm_nonneg _) (by positivity)
      _ = ((3 : ℝ)⁻¹) ^ N := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hklt)]
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff)

lemma shift3_C (a c : Z3) : shift3 (PowerSeries.C a) c = PowerSeries.C a := by
  apply PowerSeries.ext; intro k
  rw [shift3, PowerSeries.coeff_mk]
  rcases k with _ | k
  · rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [PowerSeries.coeff_C_of_ne_zero hm]
  · rw [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k)]
    have h0 : ∀ m : ℕ, (Nat.choose (k + 1 + m) (k + 1) : Z3) *
        PowerSeries.coeff (k + 1 + m) (PowerSeries.C a) * c ^ m = 0 := fun m => by
      rw [PowerSeries.coeff_C_of_ne_zero (by omega), mul_zero, zero_mul]
    simp_rw [h0, tsum_zero]

lemma shift3_add (F G : PowerSeries Z3) {c : Z3} (hc : ‖c‖ < 1) :
    shift3 (F + G) c = shift3 F c + shift3 G c := by
  apply PowerSeries.ext; intro k
  rw [map_add, shift3, shift3, shift3, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  have hterm : ∀ m, (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) (F + G) * c ^ m =
      (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m +
      (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) G * c ^ m := by
    intro m; rw [map_add]; ring
  simp_rw [hterm]
  exact (summable_shift3_coeff F hc k).tsum_add (summable_shift3_coeff G hc k)

lemma shift3_neg (F : PowerSeries Z3) (c : Z3) :
    shift3 (-F) c = -shift3 F c := by
  apply PowerSeries.ext; intro k
  rw [map_neg, shift3, shift3, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hterm : ∀ m, (Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) (-F) * c ^ m =
      -((Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m) := by
    intro m; rw [map_neg]; ring
  simp_rw [hterm]
  exact tsum_neg

lemma shift3_sub (F G : PowerSeries Z3) {c : Z3} (hc : ‖c‖ < 1) :
    shift3 (F - G) c = shift3 F c - shift3 G c := by
  rw [sub_eq_add_neg, shift3_add _ _ hc, shift3_neg, sub_eq_add_neg]

lemma shift3_X (c : Z3) : shift3 PowerSeries.X c = PowerSeries.C c + PowerSeries.X := by
  apply PowerSeries.ext; intro k
  rw [shift3, PowerSeries.coeff_mk]
  rcases k with _ | _ | k
  · rw [tsum_eq_single 1]
    · simp
    · intro m hm; simp [PowerSeries.coeff_X, hm]
  · rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have hne : 1 + m ≠ 1 := by omega
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_mul]
  · rw [map_add, PowerSeries.coeff_C_of_ne_zero (by omega),
      PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h => by omega), zero_add]
    have h0 : ∀ m : ℕ, (Nat.choose (k + 2 + m) (k + 2) : Z3) *
        PowerSeries.coeff (k + 2 + m) PowerSeries.X * c ^ m = 0 := fun m => by
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h => by omega), mul_zero, zero_mul]
    simp_rw [h0, tsum_zero]

lemma derivative_shift3 (F : PowerSeries Z3) {c : Z3} (hc : ‖c‖ < 1) :
    PowerSeries.derivative (shift3 F c) = shift3 (PowerSeries.derivative F) c := by
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_derivative, shift3, shift3, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [← (summable_shift3_coeff F hc (k + 1)).tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [PowerSeries.coeff_derivative]
  have hch : (k + 1 + m) * Nat.choose (k + m) k = (k + 1) * Nat.choose (k + 1 + m) (k + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (k + m) k
    have h2 : k + m + 1 = k + 1 + m := by omega
    rw [h2] at h1
    linarith
  have hch' : ((k + 1 + m : ℕ) : Z3) * (Nat.choose (k + m) k : Z3) =
      ((k + 1 : ℕ) : Z3) * (Nat.choose (k + 1 + m) (k + 1) : Z3) := by
    exact_mod_cast hch
  have hidx : k + m + 1 = k + 1 + m := by omega
  rw [hidx]
  push_cast at hch' ⊢
  linear_combination -hch' * PowerSeries.coeff (k + 1 + m) F * c ^ m

lemma eq_of_eval3_eq {F G : PowerSeries Z3}
    (h : ∀ q : Z3, ‖q‖ < 1 → eval3 F q = eval3 G q) : F = G := by
  have hzero : ∀ H : PowerSeries Z3, (∀ q : Z3, ‖q‖ < 1 → eval3 H q = 0) → H = 0 := by
    intro H hH
    apply PowerSeries.ext; intro n
    rw [map_zero]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra hne
      have hlow : ∀ k < n, PowerSeries.coeff k H = 0 := fun k hk => ih k hk
      have hnorm_pos : 0 < ‖PowerSeries.coeff n H‖ := norm_pos_iff.mpr hne
      obtain ⟨M, hM⟩ : ∃ M : ℕ, ((3 : ℝ)⁻¹) ^ M < ‖PowerSeries.coeff n H‖ :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
          (gt_mem_nhds hnorm_pos)).exists
      set q : Z3 := (3 : Z3) ^ (M + 1)
      have hq : ‖q‖ < 1 := by
        rw [norm_pow, norm_three_Z3]
        exact pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero M)
      have hqnorm : ‖q‖ = ((3 : ℝ)⁻¹) ^ (M + 1) := by
        rw [norm_pow, norm_three_Z3]
      have h0 := hH q hq
      have hsplit := (summable_eval3 H hq).sum_add_tsum_nat_add (n + 1)
      have hsum : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k H * q ^ k =
          PowerSeries.coeff n H * q ^ n := by
        rw [Finset.sum_eq_single n]
        · intro k hk hkn
          have hlt : k < n := by
            have := Finset.mem_range.mp hk; omega
          rw [hlow k hlt, zero_mul]
        · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
      have heq : PowerSeries.coeff n H * q ^ n =
          -(∑' j : ℕ, PowerSeries.coeff (j + (n + 1)) H * q ^ (j + (n + 1))) := by
        unfold eval3 at h0
        rw [← hsplit, hsum] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have htail : ‖∑' j : ℕ, PowerSeries.coeff (j + (n + 1)) H * q ^ (j + (n + 1))‖ ≤
          ‖q‖ ^ (n + 1) := by
        refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
        rw [norm_mul, norm_pow]
        calc ‖PowerSeries.coeff (j + (n + 1)) H‖ * ‖q‖ ^ (j + (n + 1))
            ≤ 1 * ‖q‖ ^ (j + (n + 1)) := mul_le_mul_of_nonneg_right
              (PadicInt.norm_le_one _) (by positivity)
          _ = ‖q‖ ^ (j + (n + 1)) := one_mul _
          _ ≤ ‖q‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt hq)
              (Nat.le_add_left _ _)
      have hle : ‖PowerSeries.coeff n H‖ * ‖q‖ ^ n ≤ ‖q‖ ^ (n + 1) := by
        rw [← norm_pow, ← norm_mul, heq, norm_neg]
        exact htail
      have hqpos : 0 < ‖q‖ ^ n := by
        rw [hqnorm]; positivity
      have hle2 : ‖PowerSeries.coeff n H‖ ≤ ‖q‖ := by
        rw [pow_succ'] at hle
        exact le_of_mul_le_mul_right hle hqpos
      have hqlt : ‖q‖ < ‖PowerSeries.coeff n H‖ := by
        rw [hqnorm, pow_succ]
        have h1 : ((3 : ℝ)⁻¹) ^ M * (3 : ℝ)⁻¹ ≤ ((3 : ℝ)⁻¹) ^ M := by
          have : (0 : ℝ) ≤ ((3 : ℝ)⁻¹) ^ M := by positivity
          nlinarith
        linarith
      linarith
  have hsub := hzero (F - G) fun q hq => by
    rw [eval3_sub _ _ hq, h q hq, sub_self]
  exact sub_eq_zero.mp hsub

lemma shift3_mul (F G : PowerSeries Z3) {c : Z3} (hc : ‖c‖ < 1) :
    shift3 (F * G) c = shift3 F c * shift3 G c := by
  refine eq_of_eval3_eq fun q hq => ?_
  have hcq : ‖c + q‖ < 1 := PadicInt.norm_lt_one_add hc hq
  rw [eval3_shift3 _ hc hq, eval3_mul _ _ hcq, eval3_mul _ _ hq,
    eval3_shift3 _ hc hq, eval3_shift3 _ hc hq]

lemma shift3_one (c : Z3) : shift3 1 c = 1 := by
  simpa using shift3_C 1 c

/-- Shift `c` as a ring homomorphism `ℤ_[3][[X]] →+* ℤ_[3][[X]]`. -/
noncomputable def shift3Hom {c : Z3} (hc : ‖c‖ < 1) : PowerSeries Z3 →+* PowerSeries Z3 where
  toFun F := shift3 F c
  map_one' := shift3_one c
  map_mul' F G := shift3_mul F G hc
  map_zero' := by simpa using shift3_C 0 c
  map_add' F G := shift3_add F G hc

lemma eval3_subst_zero (F G : PowerSeries Z3) (hG0 : PowerSeries.constantCoeff G = 0)
    {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (F.subst G) q = eval3 F (eval3 G q) := by
  have hGs : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  have hGq : ‖eval3 G q‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 G hq, hG0, map_zero]
  have hL := tendsto_finset_sum_tsum_of_summable (summable_eval3 (F.subst G) hq)
  have hR := tendsto_finset_sum_tsum_of_summable (summable_eval3 F hGq)
  have hdiff : Tendsto (fun N =>
      (∑ n ∈ Finset.range N, PowerSeries.coeff n (F.subst G) * q ^ n) -
      (∑ k ∈ Finset.range N, PowerSeries.coeff k F * (eval3 G q) ^ k)) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_geom (C := 1) fun N => ?_
    rw [one_mul]
    have hcoeff_pow_zero : ∀ k n : ℕ, n < k → PowerSeries.coeff n (G ^ k) = 0 := by
      intro k
      induction k with
      | zero => intro n hn; omega
      | succ k ih =>
        intro n hn
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.mem_antidiagonal.mp hp
        rcases eq_or_ne p.2 0 with h0 | hne
        · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_zero]
        · have hlt : p.1 < k := by omega
          rw [ih p.1 hlt, zero_mul]
    have hLrew : ∑ n ∈ Finset.range N, PowerSeries.coeff n (F.subst G) * q ^ n =
        ∑ k ∈ Finset.range N, PowerSeries.coeff k F *
          (∑ n ∈ Finset.range N, PowerSeries.coeff n (G ^ k) * q ^ n) := by
      have hcs : ∀ n ∈ Finset.range N, PowerSeries.coeff n (F.subst G) =
          ∑ k ∈ Finset.range N, PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k) := by
        intro n hn
        have hnlt : n < N := Finset.mem_range.mp hn
        rw [PowerSeries.coeff_subst' hGs, finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul, mul_comm]
        · intro k hk
          simp only [Function.mem_support, ne_eq, smul_eq_mul] at hk
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra hge
          have hlt : n < k := by omega
          rw [hcoeff_pow_zero k n hlt, mul_zero] at hk
          exact hk rfl
      calc ∑ n ∈ Finset.range N, PowerSeries.coeff n (F.subst G) * q ^ n
          = ∑ n ∈ Finset.range N,
              (∑ k ∈ Finset.range N, PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k)) * q ^ n :=
            Finset.sum_congr rfl fun n hn => by rw [hcs n hn]
        _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              PowerSeries.coeff k F * (PowerSeries.coeff n (G ^ k) * q ^ n) :=
            Finset.sum_congr rfl fun n _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
              PowerSeries.coeff k F * (PowerSeries.coeff n (G ^ k) * q ^ n) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range N, PowerSeries.coeff k F *
              (∑ n ∈ Finset.range N, PowerSeries.coeff n (G ^ k) * q ^ n) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hLrew, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [← mul_sub, ← eval3_pow G k hq, norm_mul]
    calc ‖PowerSeries.coeff k F‖ *
          ‖(∑ n ∈ Finset.range N, PowerSeries.coeff n (G ^ k) * q ^ n) - eval3 (G ^ k) q‖
        ≤ 1 * ((3 : ℝ)⁻¹) ^ N := mul_le_mul (PadicInt.norm_le_one _)
          (by rw [norm_sub_rev]; exact norm_sub_partialSum_eval3 (G ^ k) hq N)
          (norm_nonneg _) zero_le_one
      _ = ((3 : ℝ)⁻¹) ^ N := one_mul _
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff)

/-- Substitution `subst3 F G` representing `F(G(X))` in `ℤ_[3][[X]]` when `‖G(0)‖ < 1`. -/
noncomputable def subst3 (F G : PowerSeries Z3) : PowerSeries Z3 :=
  (shift3 F (PowerSeries.constantCoeff G)).subst (G - PowerSeries.C (PowerSeries.constantCoeff G))

lemma eval3_subst3 (F G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1)
    {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (subst3 F G) q = eval3 F (eval3 G q) := by
  set c := PowerSeries.constantCoeff G
  set G0 := G - PowerSeries.C c
  have hG00 : PowerSeries.constantCoeff G0 = 0 := by simp [G0, c]
  have hG0q : ‖eval3 G0 q‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 G0 hq, hG00, map_zero]
  unfold subst3
  rw [eval3_subst_zero _ G0 hG00 hq, eval3_shift3 F hG0 hG0q]
  have hadd : c + eval3 G0 q = eval3 G q := by
    rw [eval3_sub _ _ hq, eval3_C]
    abel
  rw [hadd]

lemma subst3_add (F₁ F₂ G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1) :
    subst3 (F₁ + F₂) G = subst3 F₁ G + subst3 F₂ G := by
  have hGs : PowerSeries.HasSubst (G - PowerSeries.C (PowerSeries.constantCoeff G)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  unfold subst3
  rw [shift3_add _ _ hG0, PowerSeries.subst_add hGs]

lemma subst3_mul (F₁ F₂ G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1) :
    subst3 (F₁ * F₂) G = subst3 F₁ G * subst3 F₂ G := by
  have hGs : PowerSeries.HasSubst (G - PowerSeries.C (PowerSeries.constantCoeff G)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  unfold subst3
  rw [shift3_mul _ _ hG0, PowerSeries.subst_mul hGs]

lemma subst3_C (a : Z3) (G : PowerSeries Z3) :
    subst3 (PowerSeries.C a) G = PowerSeries.C a := by
  unfold subst3
  rw [shift3_C, PowerSeries.subst_C]
  rfl

lemma subst3_X (G : PowerSeries Z3) :
    subst3 PowerSeries.X G = G := by
  have hGs : PowerSeries.HasSubst (G - PowerSeries.C (PowerSeries.constantCoeff G)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  unfold subst3
  rw [shift3_X, PowerSeries.subst_add hGs, PowerSeries.subst_C, PowerSeries.subst_X hGs]
  exact add_sub_cancel (PowerSeries.C (PowerSeries.constantCoeff G)) G

lemma subst3_one (G : PowerSeries Z3) : subst3 1 G = 1 := by
  simpa using subst3_C 1 G

lemma subst3_pow (F G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1) (n : ℕ) :
    subst3 (F ^ n) G = (subst3 F G) ^ n := by
  induction n with
  | zero => simp [subst3_one]
  | succ k ih => rw [pow_succ, pow_succ, subst3_mul _ _ _ hG0, ih]

lemma subst3_poly (p : Polynomial Z3) (G : PowerSeries Z3)
    (hG0 : ‖PowerSeries.constantCoeff G‖ < 1) :
    subst3 (p : PowerSeries Z3) G = Polynomial.aeval G p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.coe_add, subst3_add _ _ _ hG0, map_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.coe_monomial, Polynomial.aeval_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow, subst3_mul _ _ _ hG0,
      subst3_C, subst3_pow _ _ hG0, subst3_X]
    simp [PowerSeries.C_eq_algebraMap]

lemma derivative_subst3 (F G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1) :
    PowerSeries.derivative (subst3 F G) =
      subst3 (PowerSeries.derivative F) G * PowerSeries.derivative G := by
  have hGs : PowerSeries.HasSubst (G - PowerSeries.C (PowerSeries.constantCoeff G)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  unfold subst3
  rw [PowerSeries.derivative_subst hGs, derivative_shift3 F hG0]
  have hd : PowerSeries.derivative (G - PowerSeries.C (PowerSeries.constantCoeff G)) =
      PowerSeries.derivative G := by
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  rw [hd]

/-- 3-adic formal antiderivative evaluated at `q ∈ 3 ℤ_[3]`:
    `intEval3 F q = ∑' n, (coeff n F / (n + 1)) * q^(n + 1) ∈ ℚ_[3]`. -/
noncomputable def intEval3 (F : PowerSeries Z3) (q : Z3) : Q3 :=
  ∑' n : ℕ, (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1)

lemma summable_intEval3 (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1)) := by
  refine summable_of_tendsto_zero_nat ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using tendsto_mul_geom_zero.const_mul (3 : ℝ)⁻¹)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, PadicInt.norm_coe, PadicInt.norm_coe]
  have h1 : ‖PowerSeries.coeff n F‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ‖(((n + 1 : ℕ) : Q3)⁻¹)‖ ≤ (n : ℝ) + 1 := by
    simpa using norm_inv_natCast_Q3_le (Nat.succ_pos n)
  have h3 : ‖q‖ ^ (n + 1) ≤ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ n := by
    rw [pow_succ']
    exact mul_le_mul (norm_le_inv_three_of_lt_one hq)
      (by simpa [norm_pow] using norm_pow_le_inv_three_pow hq n)
      (by positivity) (by positivity)
  have h12 : ‖PowerSeries.coeff n F‖ * ‖(((n + 1 : ℕ) : Q3)⁻¹)‖ ≤ (n : ℝ) + 1 := by
    calc _ ≤ 1 * ((n : ℝ) + 1) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = (n : ℝ) + 1 := one_mul _
  calc _ ≤ ((n : ℝ) + 1) * ((3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ n) :=
        mul_le_mul h12 h3 (by positivity) (by positivity)
    _ = (3 : ℝ)⁻¹ * (((n : ℝ) + 1) * ((3 : ℝ) ^ n)⁻¹) := by rw [inv_pow]; ring

lemma intEval3_zero (q : Z3) : intEval3 0 q = 0 := by
  simp [intEval3]

lemma intEval3_at_zero (F : PowerSeries Z3) : intEval3 F 0 = 0 := by
  simp [intEval3]

lemma intEval3_add (F G : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    intEval3 (F + G) q = intEval3 F q + intEval3 G q := by
  unfold intEval3
  have hterm : ∀ n,
      (((PowerSeries.coeff n (F + G) : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1) =
      (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1) +
      (((PowerSeries.coeff n G : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1) := by
    intro n
    rw [map_add, PadicInt.coe_add]
    ring
  simp_rw [hterm]
  exact (summable_intEval3 F hq).tsum_add (summable_intEval3 G hq)

lemma intEval3_neg (F : PowerSeries Z3) (q : Z3) :
    intEval3 (-F) q = -intEval3 F q := by
  unfold intEval3
  have hterm : ∀ n,
      (((PowerSeries.coeff n (-F) : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1) =
      -((((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1)) := by
    intro n
    rw [map_neg, PadicInt.coe_neg]
    ring
  simp_rw [hterm]
  exact tsum_neg

lemma intEval3_sub (F G : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    intEval3 (F - G) q = intEval3 F q - intEval3 G q := by
  rw [sub_eq_add_neg, intEval3_add _ _ hq, intEval3_neg, sub_eq_add_neg]

lemma intEval3_C_mul (a : Z3) (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    intEval3 (PowerSeries.C a * F) q = (a : Q3) * intEval3 F q := by
  unfold intEval3
  rw [← (summable_intEval3 F hq).tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_C_mul, PadicInt.coe_mul]
  ring

lemma intEval3_shift3 (F : PowerSeries Z3) {c q : Z3} (hc : ‖c‖ < 1) (hq : ‖q‖ < 1) :
    intEval3 (shift3 F c) q = intEval3 F (c + q) - intEval3 F c := by
  have hcq : ‖c + q‖ < 1 := PadicInt.norm_lt_one_add hc hq
  have hL := tendsto_finset_sum_tsum_of_summable (summable_intEval3 (shift3 F c) hq)
  have hR := (tendsto_finset_sum_tsum_of_summable (summable_intEval3 F hcq)).sub
    (tendsto_finset_sum_tsum_of_summable (summable_intEval3 F hc))
  have hdiff : Tendsto (fun N =>
      (∑ k ∈ Finset.range N,
        (((PowerSeries.coeff k (shift3 F c) : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) * (q : Q3) ^ (k + 1)) -
      ((∑ n ∈ Finset.range N,
        (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * ((c + q : Z3) : Q3) ^ (n + 1)) -
       (∑ n ∈ Finset.range N,
        (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (c : Q3) ^ (n + 1))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using tendsto_mul_geom_zero.const_mul (3 : ℝ)⁻¹)
    have hbin : ∀ n : ℕ,
        (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * ((c + q : Z3) : Q3) ^ (n + 1) -
        (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (c : Q3) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (((Nat.choose n k : Z3) * PowerSeries.coeff n F * c ^ (n - k) : Z3) : Q3) /
            ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1) := by
      intro n
      rw [← mul_sub, PadicInt.coe_add, add_comm (c : Q3) (q : Q3), add_pow]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      rw [mul_one, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hch : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
        have h1 := Nat.add_one_mul_choose_eq n k
        linarith
      have hchQ : (((k + 1 : ℕ) : Q3)) * (Nat.choose (n + 1) (k + 1) : Q3) =
          (((n + 1 : ℕ) : Q3)) * (Nat.choose n k : Q3) := by
        exact_mod_cast hch
      have hkn : (((k + 1 : ℕ) : Q3)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hnn : (((n + 1 : ℕ) : Q3)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      push_cast at hchQ ⊢
      field_simp [hkn, hnn]
      linear_combination ((PowerSeries.coeff n F : Z3) : Q3) * (q : Q3) ^ (k + 1) *
        (c : Q3) ^ (n - k) * hchQ
    have hRrew :
        (∑ n ∈ Finset.range N,
          (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * ((c + q : Z3) : Q3) ^ (n + 1)) -
        (∑ n ∈ Finset.range N,
          (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (c : Q3) ^ (n + 1)) =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
          (((Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m : Z3) : Q3) /
            ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hbin]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨n, k⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
      · intro ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hk, hsub⟩
        subst hk
        have : n₁ = n₂ := by omega
        subst this; rfl
      · intro ⟨k, m⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨⟨k + m, k⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp
      · intro ⟨n, k⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        have hadd : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hx.2)
        simp [hadd]
    have hLrew : ∀ k < N,
        (((PowerSeries.coeff k (shift3 F c) : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) * (q : Q3) ^ (k + 1) =
        (∑ m ∈ Finset.range (N - k),
          (((Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m : Z3) : Q3) /
            ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1)) +
        (((∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
            PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))) : Z3) : Q3) /
          ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1) := by
      intro k _
      rw [shift3, PowerSeries.coeff_mk]
      have hs := (summable_shift3_coeff F hc k).sum_add_tsum_nat_add (N - k)
      rw [← hs, PadicInt.coe_add, PadicInt.coe_sum, add_div, add_mul]
      congr 1
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hRrew]
    have htotal :
        (∑ k ∈ Finset.range N,
          (((PowerSeries.coeff k (shift3 F c) : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) * (q : Q3) ^ (k + 1)) -
        (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (N - k),
          (((Nat.choose (k + m) k : Z3) * PowerSeries.coeff (k + m) F * c ^ m : Z3) : Q3) /
            ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1)) =
        ∑ k ∈ Finset.range N,
          (((∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
              PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))) : Z3) : Q3) /
            ((k + 1 : ℕ) : Q3) * (q : Q3) ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hLrew k (Finset.mem_range.mp hk), add_sub_cancel_left]
    rw [htotal]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    rw [norm_mul, div_eq_mul_inv, norm_mul, PadicInt.norm_coe, norm_pow, PadicInt.norm_coe]
    have htail : ‖∑' j : ℕ, (Nat.choose (k + (j + (N - k))) k : Z3) *
        PowerSeries.coeff (k + (j + (N - k))) F * c ^ (j + (N - k))‖ ≤
        ((3 : ℝ)⁻¹) ^ (N - k) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun j => ?_
      rw [norm_mul]
      calc ‖(Nat.choose (k + (j + (N - k))) k : Z3) *
            PowerSeries.coeff (k + (j + (N - k))) F‖ * ‖c ^ (j + (N - k))‖
          ≤ 1 * ((3 : ℝ)⁻¹) ^ (j + (N - k)) := mul_le_mul (PadicInt.norm_le_one _)
            (norm_pow_le_inv_three_pow hc _) (norm_nonneg _) zero_le_one
        _ = ((3 : ℝ)⁻¹) ^ (j + (N - k)) := one_mul _
        _ ≤ ((3 : ℝ)⁻¹) ^ (N - k) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left _ _)
    have hinv : ‖(((k + 1 : ℕ) : Q3)⁻¹)‖ ≤ (N : ℝ) + 1 := by
      have h1 : ‖(((k + 1 : ℕ) : Q3)⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) :=
        norm_inv_natCast_Q3_le (Nat.succ_pos k)
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ N + 1)
      linarith
    have hqpow : ‖q‖ ^ (k + 1) ≤ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ k := by
      rw [pow_succ']
      exact mul_le_mul (norm_le_inv_three_of_lt_one hq)
        (by simpa [norm_pow] using norm_pow_le_inv_three_pow hq k)
        (by positivity) (by positivity)
    calc _ ≤ (((3 : ℝ)⁻¹) ^ (N - k) * ((N : ℝ) + 1)) * ((3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ k) :=
          mul_le_mul (mul_le_mul htail hinv (norm_nonneg _) (by positivity))
            hqpow (by positivity) (by positivity)
      _ = (3 : ℝ)⁻¹ * (((N : ℝ) + 1) * (((3 : ℝ)⁻¹) ^ (N - k) * ((3 : ℝ)⁻¹) ^ k)) := by ring
      _ = (3 : ℝ)⁻¹ * (((N : ℝ) + 1) * ((3 : ℝ)⁻¹) ^ N) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hklt)]
      _ = (3 : ℝ)⁻¹ * (((N : ℝ) + 1) * ((3 : ℝ) ^ N)⁻¹) := by rw [inv_pow]
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff)

/-- Map `ℤ_[3][[X]] →+* ℚ_[3][[X]]` induced by `ℤ_[3] →+* ℚ_[3]`. -/
noncomputable def mapQ3 : PowerSeries Z3 →+* PowerSeries Q3 :=
  PowerSeries.map (PadicInt.Coe.ringHom (p := 3))

@[simp] lemma coeff_mapQ3 (F : PowerSeries Z3) (n : ℕ) :
    PowerSeries.coeff n (mapQ3 F) = ((PowerSeries.coeff n F : Z3) : Q3) := by
  simp [mapQ3, PadicInt.Coe.ringHom_apply]

lemma derivative_mapQ3 (F : PowerSeries Z3) :
    PowerSeries.derivative (mapQ3 F) = mapQ3 (PowerSeries.derivative F) := by
  ext n
  simp [PowerSeries.coeff_derivative]

/-- Formal antiderivative `∫ F dX` in `ℚ_[3][[X]]` with zero constant term. -/
noncomputable def formalIntQ3 (F : PowerSeries Q3) : PowerSeries Q3 :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 => PowerSeries.coeff k F / ((k + 1 : ℕ) : Q3)

@[simp] lemma constantCoeff_formalIntQ3 (F : PowerSeries Q3) :
    PowerSeries.constantCoeff (formalIntQ3 F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalIntQ3, PowerSeries.coeff_mk]

@[simp] lemma derivative_formalIntQ3 (F : PowerSeries Q3) :
    PowerSeries.derivative (formalIntQ3 F) = F := by
  ext n
  rw [PowerSeries.coeff_derivative, formalIntQ3, PowerSeries.coeff_mk]
  have hne : ((n + 1 : ℕ) : Q3) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hne]

lemma formalIntQ3_subst_eq (F G : PowerSeries Z3) (hG0 : PowerSeries.constantCoeff G = 0) :
    (formalIntQ3 (mapQ3 F)).subst (mapQ3 G) =
      formalIntQ3 (mapQ3 (F.subst G * PowerSeries.derivative G)) := by
  have hG0q : PowerSeries.constantCoeff (mapQ3 G) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mapQ3,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, PadicInt.coe_zero]
  have hGsq : PowerSeries.HasSubst (mapQ3 G) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hG0q
  apply PowerSeries.derivative.ext
  · rw [PowerSeries.derivative_subst hGsq, derivative_formalIntQ3, derivative_formalIntQ3,
      map_mul, derivative_mapQ3]
    have hsubst : mapQ3 (F.subst G) = (mapQ3 F).subst (mapQ3 G) := by
      have hGs : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
      have hzero : ∀ k n : ℕ, n < k → PowerSeries.coeff n (G ^ k) = 0 := by
        intro k
        induction k with
        | zero => intro n hn; omega
        | succ k ih =>
          intro n hn
          rw [pow_succ, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp' := Finset.mem_antidiagonal.mp hp
          rcases eq_or_ne p.2 0 with h0 | hne
          · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_zero]
          · rw [ih p.1 (by omega), zero_mul]
      ext n
      rw [coeff_mapQ3, PowerSeries.coeff_subst' hGs, PowerSeries.coeff_subst' hGsq]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
        · rw [PadicInt.coe_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [smul_eq_mul, PadicInt.coe_mul, ← map_pow, coeff_mapQ3]
        · intro k hk
          simp only [Function.mem_support, ne_eq, smul_eq_mul] at hk
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra hge
          have hlt : n < k := by omega
          have h0 : PowerSeries.coeff n (mapQ3 G ^ k) = 0 := by
            rw [← map_pow, coeff_mapQ3, hzero k n hlt, PadicInt.coe_zero]
          rw [h0, mul_zero] at hk
          exact hk rfl
      · intro k hk
        simp only [Function.mem_support, ne_eq, smul_eq_mul] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        have hlt : n < k := by omega
        rw [hzero k n hlt, mul_zero] at hk
        exact hk rfl
    rw [hsubst]
  · rw [constantCoeff_formalIntQ3, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst' hGsq]
    have h0 : ∀ d : ℕ, PowerSeries.coeff d (formalIntQ3 (mapQ3 F)) •
        PowerSeries.coeff 0 (mapQ3 G ^ d) = 0 := fun d => by
      rcases d with _ | d
      · simp [formalIntQ3]
      · rw [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hG0q,
          zero_pow (Nat.succ_ne_zero d), mul_zero]
    simp_rw [h0, finsum_zero]

lemma intEval3_subst_zero (F G : PowerSeries Z3) (hG0 : PowerSeries.constantCoeff G = 0)
    {q : Z3} (hq : ‖q‖ < 1) :
    intEval3 F (eval3 G q) = intEval3 (F.subst G * PowerSeries.derivative G) q := by
  have hGq : ‖eval3 G q‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 G hq, hG0, map_zero]
  have hG0q : PowerSeries.constantCoeff (mapQ3 G) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mapQ3,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, PadicInt.coe_zero]
  have hGsq : PowerSeries.HasSubst (mapQ3 G) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hG0q
  have hL := tendsto_finset_sum_tsum_of_summable (summable_intEval3 F hGq)
  have hR := tendsto_finset_sum_tsum_of_summable
    (summable_intEval3 (F.subst G * PowerSeries.derivative G) hq)
  have hzero : ∀ k n : ℕ, n < k → PowerSeries.coeff n (G ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.2 0 with h0 | hne
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  have hdiff : Tendsto (fun N =>
      (∑ k ∈ Finset.range N,
        (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) * (eval3 G q : Q3) ^ (k + 1)) -
      (∑ n ∈ Finset.range N,
        (((PowerSeries.coeff n (F.subst G * PowerSeries.derivative G) : Z3) : Q3) /
          ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using tendsto_mul_geom_zero.const_mul (3 : ℝ)⁻¹)
    have hRrew :
        ∑ n ∈ Finset.range N,
          (((PowerSeries.coeff n (F.subst G * PowerSeries.derivative G) : Z3) : Q3) /
            ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1) =
        ∑ k ∈ Finset.range N,
          (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) *
            (∑ m ∈ Finset.range (N + 1),
              ((PowerSeries.coeff m (G ^ (k + 1)) : Z3) : Q3) * (q : Q3) ^ m) := by
      have hterm : ∀ n ∈ Finset.range N,
          (((PowerSeries.coeff n (F.subst G * PowerSeries.derivative G) : Z3) : Q3) /
            ((n + 1 : ℕ) : Q3)) =
          ∑ k ∈ Finset.range N,
            (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) *
              ((PowerSeries.coeff (n + 1) (G ^ (k + 1)) : Z3) : Q3) := by
        intro n hn
        have hnlt : n < N := Finset.mem_range.mp hn
        have hEq := congrArg (PowerSeries.coeff (n + 1)) (formalIntQ3_subst_eq F G hG0)
        simp only [formalIntQ3, PowerSeries.coeff_mk, coeff_mapQ3] at hEq
        rw [← hEq, PowerSeries.coeff_subst' hGsq]
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
        · rw [Finset.sum_range_succ']
          simp only [PowerSeries.coeff_mk, smul_eq_mul, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← map_pow, coeff_mapQ3]
        · intro d hd
          simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra hge
          have hlt : n + 1 < d := by omega
          have h0 : PowerSeries.coeff (n + 1) (mapQ3 G ^ d) = 0 := by
            rw [← map_pow, coeff_mapQ3, hzero d (n + 1) hlt, PadicInt.coe_zero]
          rw [h0, mul_zero] at hd
          exact hd rfl
      calc ∑ n ∈ Finset.range N,
            (((PowerSeries.coeff n (F.subst G * PowerSeries.derivative G) : Z3) : Q3) /
              ((n + 1 : ℕ) : Q3)) * (q : Q3) ^ (n + 1)
          = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) *
                (((PowerSeries.coeff (n + 1) (G ^ (k + 1)) : Z3) : Q3) * (q : Q3) ^ (n + 1)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hterm n hn, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
              (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) *
                (((PowerSeries.coeff (n + 1) (G ^ (k + 1)) : Z3) : Q3) * (q : Q3) ^ (n + 1)) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range N,
              (((PowerSeries.coeff k F : Z3) : Q3) / ((k + 1 : ℕ) : Q3)) *
                (∑ m ∈ Finset.range (N + 1),
                  ((PowerSeries.coeff m (G ^ (k + 1)) : Z3) : Q3) * (q : Q3) ^ m) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, Finset.sum_range_succ']
            rw [hzero (k + 1) 0 (Nat.succ_pos k), PadicInt.coe_zero, zero_mul, add_zero]
    rw [hRrew, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    rw [← mul_sub, ← PadicInt.coe_pow, ← eval3_pow G (k + 1) hq]
    have hcoe : (∑ m ∈ Finset.range (N + 1),
        ((PowerSeries.coeff m (G ^ (k + 1)) : Z3) : Q3) * (q : Q3) ^ m) =
        ((∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (G ^ (k + 1)) * q ^ m : Z3) : Q3) := by
      rw [PadicInt.coe_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PadicInt.coe_mul, PadicInt.coe_pow]
    rw [hcoe, ← PadicInt.coe_sub, norm_mul, div_eq_mul_inv, norm_mul,
      PadicInt.norm_coe, PadicInt.norm_coe]
    have h1 : ‖PowerSeries.coeff k F‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖(((k + 1 : ℕ) : Q3)⁻¹)‖ ≤ (N : ℝ) + 1 := by
      have ha := norm_inv_natCast_Q3_le (Nat.succ_pos k)
      have hb : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ N + 1)
      linarith
    have h12 : ‖PowerSeries.coeff k F‖ * ‖(((k + 1 : ℕ) : Q3)⁻¹)‖ ≤ (N : ℝ) + 1 := by
      calc ‖PowerSeries.coeff k F‖ * ‖(((k + 1 : ℕ) : Q3)⁻¹)‖
          ≤ 1 * ((N : ℝ) + 1) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = (N : ℝ) + 1 := one_mul _
    have h3 : ‖eval3 (G ^ (k + 1)) q -
        ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (G ^ (k + 1)) * q ^ m‖ ≤
        (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ N := by
      simpa [pow_succ'] using norm_sub_partialSum_eval3 (G ^ (k + 1)) hq (N + 1)
    calc ‖PowerSeries.coeff k F‖ * ‖(((k + 1 : ℕ) : Q3)⁻¹)‖ *
          ‖eval3 (G ^ (k + 1)) q -
            ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (G ^ (k + 1)) * q ^ m‖
        ≤ ((N : ℝ) + 1) * ((3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ N) :=
          mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      _ = (3 : ℝ)⁻¹ * (((N : ℝ) + 1) * ((3 : ℝ) ^ N)⁻¹) := by rw [inv_pow]; ring
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff)

/-- Chain rule for 3-adic power series integration on `3 ℤ_[3]`:
    `∫_{G(0)}^{G(q)} F = ∫_0^q F(G(t)) G'(t) dt`. -/
theorem intEval3_chain (F G : PowerSeries Z3) (hG0 : ‖PowerSeries.constantCoeff G‖ < 1)
    {q : Z3} (hq : ‖q‖ < 1) :
    intEval3 F (eval3 G q) - intEval3 F (PowerSeries.constantCoeff G) =
      intEval3 (subst3 F G * PowerSeries.derivative G) q := by
  set c := PowerSeries.constantCoeff G
  set G0 := G - PowerSeries.C c
  have hG00 : PowerSeries.constantCoeff G0 = 0 := by simp [G0, c]
  have hG0q : ‖eval3 G0 q‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 G0 hq, hG00, map_zero]
  have hsum : c + eval3 G0 q = eval3 G q := by
    rw [eval3_sub _ _ hq, eval3_C]; abel
  have hd : PowerSeries.derivative G0 = PowerSeries.derivative G := by
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  rw [← hsum, ← intEval3_shift3 F hG0 hG0q, intEval3_subst_zero _ G0 hG00 hq, hd]
  rfl

/-! ### Section 3: 3-Adic Square Root Series and Divided-Difference Series -/

/-- Formal power series `(1 + X)^(-1/2)` in `ℤ_[3][[X]]`. -/
noncomputable def invSqrtSeries : PowerSeries Z3 :=
  PowerSeries.mk fun k => (-inv4Z3) ^ k * (Nat.choose (2 * k) k : Z3)

/-- Formal power series `(1 + X)^(1/2)` in `ℤ_[3][[X]]`. -/
noncomputable def sqrtSeries : PowerSeries Z3 :=
  (1 + PowerSeries.X) * invSqrtSeries

@[simp] lemma constantCoeff_invSqrtSeries :
    PowerSeries.constantCoeff invSqrtSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, invSqrtSeries, PowerSeries.coeff_mk]
  simp

@[simp] lemma constantCoeff_sqrtSeries :
    PowerSeries.constantCoeff sqrtSeries = 1 := by
  simp [sqrtSeries]

lemma invSqrtSeries_ode :
    2 * (1 + PowerSeries.X) * PowerSeries.derivative invSqrtSeries + invSqrtSeries = 0 := by
  apply PowerSeries.ext; intro n
  rw [map_add, map_zero]
  have hmul : PowerSeries.coeff n (2 * (1 + PowerSeries.X) * PowerSeries.derivative invSqrtSeries) =
      2 * (((n + 1 : ℕ) : Z3) * PowerSeries.coeff (n + 1) invSqrtSeries +
        (n : Z3) * PowerSeries.coeff n invSqrtSeries) := by
    have hrew : (2 : PowerSeries Z3) * (1 + PowerSeries.X) * PowerSeries.derivative invSqrtSeries =
        PowerSeries.C (2 : Z3) * (PowerSeries.derivative invSqrtSeries +
          PowerSeries.X * PowerSeries.derivative invSqrtSeries) := by
      have h2 : (2 : PowerSeries Z3) = PowerSeries.C (2 : Z3) := (map_ofNat PowerSeries.C 2).symm
      rw [h2]; ring
    rw [hrew, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_derivative]
    rcases n with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  rw [hmul, invSqrtSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have h3 : (n + 1) * Nat.choose (2 * n + 2) (n + 1) =
        (2 * n + 2) * Nat.choose (2 * n + 1) n := by
      have := Nat.add_one_mul_choose_eq (2 * n + 1) n
      linarith
    have h4 : (n + 1) * Nat.choose (2 * n + 1) (n + 1) =
        (2 * n + 1) * Nat.choose (2 * n) n := by
      have := Nat.add_one_mul_choose_eq (2 * n) n
      linarith
    have hsym : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) := by
      have := Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)
      have hsub : 2 * n + 1 - (n + 1) = n := by omega
      rwa [hsub] at this
    rw [hsym] at h3
    have h5 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h5, h3]
    have h6 : 2 * n + 2 = 2 * (n + 1) := by omega
    rw [h6]
    nlinarith
  have hchZ : ((n + 1 : ℕ) : Z3) * (Nat.choose (2 * (n + 1)) (n + 1) : Z3) =
      (2 : Z3) * ((2 * n + 1 : ℕ) : Z3) * (Nat.choose (2 * n) n : Z3) := by
    exact_mod_cast hch
  rw [pow_succ]
  have hkey : (2 : Z3) * (((n + 1 : ℕ) : Z3) * ((-inv4Z3) ^ n * (-inv4Z3) *
      (Nat.choose (2 * (n + 1)) (n + 1) : Z3))) =
      -((2 * n + 1 : ℕ) : Z3) * (-inv4Z3) ^ n * (Nat.choose (2 * n) n : Z3) := by
    calc _ = (-inv4Z3) ^ n * (-(2 * inv4Z3)) *
            (((n + 1 : ℕ) : Z3) * (Nat.choose (2 * (n + 1)) (n + 1) : Z3)) := by ring
      _ = (-inv4Z3) ^ n * (-(2 * inv4Z3)) *
            ((2 : Z3) * ((2 * n + 1 : ℕ) : Z3) * (Nat.choose (2 * n) n : Z3)) := by rw [hchZ]
      _ = -((4 * inv4Z3) * ((2 * n + 1 : ℕ) : Z3) * (-inv4Z3) ^ n *
            (Nat.choose (2 * n) n : Z3)) := by ring
      _ = -((2 * n + 1 : ℕ) : Z3) * (-inv4Z3) ^ n * (Nat.choose (2 * n) n : Z3) := by
            rw [four_mul_inv4Z3]; ring
  calc (2 : Z3) * (((n + 1 : ℕ) : Z3) * ((-inv4Z3) ^ n * (-inv4Z3) *
          (Nat.choose (2 * (n + 1)) (n + 1) : Z3)) +
          (n : Z3) * ((-inv4Z3) ^ n * (Nat.choose (2 * n) n : Z3))) +
        (-inv4Z3) ^ n * (Nat.choose (2 * n) n : Z3)
      = (2 : Z3) * (((n + 1 : ℕ) : Z3) * ((-inv4Z3) ^ n * (-inv4Z3) *
          (Nat.choose (2 * (n + 1)) (n + 1) : Z3))) +
        ((2 * n + 1 : ℕ) : Z3) * (-inv4Z3) ^ n * (Nat.choose (2 * n) n : Z3) := by
          push_cast; ring
    _ = 0 := by rw [hkey]; ring

lemma one_add_X_mul_invSqrtSeries_sq :
    (1 + PowerSeries.X) * invSqrtSeries ^ 2 = 1 := by
  have hD : PowerSeries.derivative ((1 + PowerSeries.X) * invSqrtSeries ^ 2) = 0 := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow]
    have h1 : PowerSeries.derivative (1 + PowerSeries.X : PowerSeries Z3) = 1 := by
      rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
    rw [h1, smul_eq_mul, smul_eq_mul, mul_one, pow_one]
    calc (1 + PowerSeries.X) * (2 * invSqrtSeries * PowerSeries.derivative invSqrtSeries) +
          invSqrtSeries ^ 2
        = invSqrtSeries * (2 * (1 + PowerSeries.X) * PowerSeries.derivative invSqrtSeries +
            invSqrtSeries) := by ring
      _ = 0 := by rw [invSqrtSeries_ode, mul_zero]
  have hQ : mapQ3 ((1 + PowerSeries.X) * invSqrtSeries ^ 2) = mapQ3 1 := by
    apply PowerSeries.derivative.ext
    · rw [derivative_mapQ3, hD, map_zero, map_one, PowerSeries.derivative_one]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mapQ3, coeff_mapQ3,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [map_mul, map_add, map_pow]
  apply PowerSeries.ext; intro n
  apply PadicInt.coe_inj.mp
  have h := congrArg (PowerSeries.coeff n) hQ
  rw [coeff_mapQ3, coeff_mapQ3] at h
  exact h

lemma sqrtSeries_sq : sqrtSeries ^ 2 = 1 + PowerSeries.X := by
  calc sqrtSeries ^ 2 = (1 + PowerSeries.X) * ((1 + PowerSeries.X) * invSqrtSeries ^ 2) := by
        unfold sqrtSeries; ring
    _ = 1 + PowerSeries.X := by rw [one_add_X_mul_invSqrtSeries_sq, mul_one]

lemma sqrtSeries_mul_invSqrtSeries : sqrtSeries * invSqrtSeries = 1 := by
  unfold sqrtSeries
  simpa [sq, mul_assoc] using one_add_X_mul_invSqrtSeries_sq

/-- Unique square root in `1 + 3 ℤ_[3]` of any `a ∈ 1 + 3 ℤ_[3]`. -/
noncomputable def sqrtUnit3 (a : Z3) : Z3 :=
  eval3 sqrtSeries (a - 1)

lemma sqrtUnit3_sq {a : Z3} (ha : PadicInt.toZMod a = 1) :
    (sqrtUnit3 a) ^ 2 = a := by
  have hlt : ‖a - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, ha, map_one, sub_self]
  unfold sqrtUnit3
  rw [← eval3_pow _ 2 hlt, sqrtSeries_sq, eval3_add _ _ hlt, eval3_one, eval3_X]
  abel

lemma toZMod_sqrtUnit3 {a : Z3} (ha : PadicInt.toZMod a = 1) :
    PadicInt.toZMod (sqrtUnit3 a) = 1 := by
  have hlt : ‖a - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, ha, map_one, sub_self]
  unfold sqrtUnit3
  rw [toZMod_eval3 _ hlt, constantCoeff_sqrtSeries, map_one]

lemma eq_sqrtUnit3_of_sq {a y : Z3} (hy2 : y ^ 2 = a) (hy : PadicInt.toZMod y = 1) :
    y = sqrtUnit3 a := by
  have ha : PadicInt.toZMod a = 1 := by
    rw [← hy2, map_pow, hy, one_pow]
  have hsq : (y - sqrtUnit3 a) * (y + sqrtUnit3 a) = 0 := by
    have hs := sqrtUnit3_sq ha
    linear_combination hy2 - hs
  have hsum : y + sqrtUnit3 a ≠ 0 := by
    intro h0
    have hz := congrArg PadicInt.toZMod h0
    rw [map_add, hy, toZMod_sqrtUnit3 ha, map_zero] at hz
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum)

/-- Formal division by `X`: `divX F = ∑ coeff (n + 1) F * X^n`. -/
noncomputable def divX (F : PowerSeries Z3) : PowerSeries Z3 :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F

lemma X_mul_divX_add (F : PowerSeries Z3) :
    PowerSeries.C (PowerSeries.constantCoeff F) + PowerSeries.X * divX F = F := by
  ext n
  rcases n with _ | k
  · simp
  · simp [divX, PowerSeries.coeff_succ_X_mul]

lemma divX_mul (F G : PowerSeries Z3) :
    divX (F * G) = F * divX G + divX F * PowerSeries.C (PowerSeries.constantCoeff G) := by
  apply PowerSeries.ext; intro n
  rw [map_add, divX, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ', PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul_C]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => by simp [divX]
  · simp [divX]

/-- Singularity-free divided-difference power series `(F(u(S)) - F(v)) / (u(S) - v)` in `ℤ_[3][[S]]`. -/
noncomputable def divDiffSeries (F u : PowerSeries Z3) (v : Z3) : PowerSeries Z3 :=
  subst3 (divX (shift3 F v)) (u - PowerSeries.C v)

lemma norm_constantCoeff_sub_C {u : PowerSeries Z3} {v : Z3}
    (hu : ‖PowerSeries.constantCoeff u‖ < 1) (hv : ‖v‖ < 1) :
    ‖PowerSeries.constantCoeff (u - PowerSeries.C v)‖ < 1 := by
  rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_add_neg]
  exact PadicInt.norm_lt_one_add hu (by rwa [norm_neg])

lemma sub_mul_divDiffSeries (F u : PowerSeries Z3) (v : Z3)
    (hu : ‖PowerSeries.constantCoeff u‖ < 1) (hv : ‖v‖ < 1) :
    (u - PowerSeries.C v) * divDiffSeries F u v = subst3 F u - PowerSeries.C (eval3 F v) := by
  have huv := norm_constantCoeff_sub_C hu hv
  have h1 : subst3 (shift3 F v) (u - PowerSeries.C v) =
      PowerSeries.C (eval3 F v) + (u - PowerSeries.C v) * divDiffSeries F u v := by
    conv_lhs => rw [← X_mul_divX_add (shift3 F v)]
    rw [subst3_add _ _ _ huv, subst3_C, constantCoeff_shift3,
      subst3_mul _ _ _ huv, subst3_X]
    rfl
  have h2 : subst3 (shift3 F v) (u - PowerSeries.C v) = subst3 F u := by
    refine eq_of_eval3_eq fun q hq => ?_
    have hq1 : ‖eval3 (u - PowerSeries.C v) q‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 _ hq]
      exact norm_lt_one_iff_toZMod_eq_zero.mp huv
    rw [eval3_subst3 _ _ huv hq, eval3_shift3 F hv hq1, eval3_subst3 F u hu hq]
    have hadd : v + eval3 (u - PowerSeries.C v) q = eval3 u q := by
      rw [eval3_sub _ _ hq, eval3_C]; abel
    rw [hadd]
  rw [h2] at h1
  linear_combination -h1

lemma divDiffSeries_mul (F G u : PowerSeries Z3) (v : Z3)
    (hu : ‖PowerSeries.constantCoeff u‖ < 1) (hv : ‖v‖ < 1) :
    divDiffSeries (F * G) u v =
      subst3 F u * divDiffSeries G u v + divDiffSeries F u v * PowerSeries.C (eval3 G v) := by
  have huv := norm_constantCoeff_sub_C hu hv
  have hshift : subst3 (shift3 F v) (u - PowerSeries.C v) = subst3 F u := by
    refine eq_of_eval3_eq fun q hq => ?_
    have hq1 : ‖eval3 (u - PowerSeries.C v) q‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 _ hq]
      exact norm_lt_one_iff_toZMod_eq_zero.mp huv
    rw [eval3_subst3 _ _ huv hq, eval3_shift3 F hv hq1, eval3_subst3 F u hu hq]
    have hadd : v + eval3 (u - PowerSeries.C v) q = eval3 u q := by
      rw [eval3_sub _ _ hq, eval3_C]; abel
    rw [hadd]
  unfold divDiffSeries
  rw [shift3_mul F G hv, divX_mul, subst3_add _ _ _ huv,
    subst3_mul _ _ _ huv, subst3_mul _ _ _ huv, subst3_C, constantCoeff_shift3, hshift]

/-! ### Section 4: Local Uniqueness (Lemma 3) and `T = (0, 0)` Disk Uniqueness -/

/-- Lemma 3 (3-adic local uniqueness): if `F(0) ∈ ℤ_[3]ˣ` and `∫_0^q F = 0` for `q ∈ 3 ℤ_[3]`,
    then `q = 0`. -/
theorem intEval3_eq_zero_imp {F : PowerSeries Z3} {q : Z3}
    (hq : ‖q‖ < 1) (hunit : IsUnit (PowerSeries.constantCoeff F))
    (hint : intEval3 F q = 0) : q = 0 := by
  by_contra hqne
  have hqQ : (q : Q3) ≠ 0 := PadicInt.coe_ne_zero.mpr hqne
  have hs := summable_intEval3 F hq
  have hsplit := hs.sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, div_one, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff] at hsplit
  have hdiv : ((PowerSeries.constantCoeff F : Z3) : Q3) +
      ∑' n : ℕ, (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) *
        (q : Q3) ^ (n + 1) = 0 := by
    have hmul : (q : Q3) * (((PowerSeries.constantCoeff F : Z3) : Q3) +
        ∑' n : ℕ, (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) *
          (q : Q3) ^ (n + 1)) = 0 := by
      have hs' : Summable (fun n : ℕ =>
          (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) * (q : Q3) ^ (n + 1)) := by
        have := (hs.comp_injective (add_left_injective 1)).mul_left (q : Q3)⁻¹
        refine this.congr fun n => ?_
        have hpow : (q : Q3) ^ (n + 1 + 1) = (q : Q3) * (q : Q3) ^ (n + 1) := by ring
        rw [Function.comp_apply, hpow]
        field_simp [hqQ]
      rw [mul_add, ← hs'.tsum_mul_left]
      have hcongr : ∑' n : ℕ, (q : Q3) *
          ((((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) * (q : Q3) ^ (n + 1)) =
          ∑' n : ℕ, (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 1 + 1 : ℕ) : Q3))) *
            (q : Q3) ^ (n + 1 + 1) := by
        refine tsum_congr fun n => ?_; ring
      rw [hcongr, mul_comm (q : Q3)]
      unfold intEval3 at hint
      exact hsplit.trans hint
    exact (mul_eq_zero.mp hmul).resolve_left hqQ
  have htail : ‖∑' n : ℕ, (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) *
      (q : Q3) ^ (n + 1)‖ ≤ (3 : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
    rw [norm_mul, div_eq_mul_inv, norm_mul, PadicInt.norm_coe, norm_pow, PadicInt.norm_coe]
    have h1 : ‖PowerSeries.coeff (n + 1) F‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖((((n + 2 : ℕ) : Q3)⁻¹))‖ ≤ (3 : ℝ) ^ n := by
      have heq : ‖((((n + 2 : ℕ) : Q3)⁻¹))‖ = (3 : ℝ) ^ multiplicity 3 (n + 2) :=
        norm_inv_natCast_succ_Q3_eq (n + 1)
      have hv : multiplicity 3 (n + 2) ≤ n := by
        have := multiplicity_succ_le_pred (n := n + 1) (by omega)
        simpa [Nat.add_assoc] using this
      rw [heq]
      exact pow_le_pow_right₀ (by norm_num) hv
    have h3 : ‖q‖ ^ (n + 1) ≤ ((3 : ℝ)⁻¹) ^ (n + 1) := by
      simpa [norm_pow] using norm_pow_le_inv_three_pow hq (n + 1)
    calc _ ≤ (1 * (3 : ℝ) ^ n) * ((3 : ℝ)⁻¹) ^ (n + 1) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (by positivity) (by positivity)
      _ = (3 : ℝ)⁻¹ := by
          rw [one_mul, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
            one_mul]
  have hnorm0 : ‖((PowerSeries.constantCoeff F : Z3) : Q3)‖ = 1 := by
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp hunit
  have heq : ((PowerSeries.constantCoeff F : Z3) : Q3) =
      -(∑' n : ℕ, (((PowerSeries.coeff (n + 1) F : Z3) : Q3) / (((n + 2 : ℕ) : Q3))) *
        (q : Q3) ^ (n + 1)) := eq_neg_of_add_eq_zero_left hdiv
  rw [heq, norm_neg] at hnorm0
  linarith

/-- `T = (0, 0)` disk uniqueness (Asiryan Eq. (23)): if `a ≡ 3 (mod 9)` and `F ∈ ℤ_[3][[X]]`
    has `F(X) = a + (1 - 32 a) X^2 + O(X^4)`, then `intEval3 F y = 0` for `y ∈ 3 ℤ_[3]`
    forces `y = 0`. -/
theorem T_disk_eq_zero_imp {a : Z3} (ha9 : PadicInt.toZModPow 2 a = 3)
    {F : PowerSeries Z3}
    (hc0 : PowerSeries.coeff 0 F = a)
    (hc1 : PowerSeries.coeff 1 F = 0)
    (hc2 : PowerSeries.coeff 2 F = 1 - 32 * a)
    (hc3 : PowerSeries.coeff 3 F = 0)
    {y : Z3} (hy : ‖y‖ < 1) (hint : intEval3 F y = 0) : y = 0 := by
  have ha_sub : (3 : Z3) ^ 2 ∣ a - 3 := by
    have hmem : a - 3 ∈ Ideal.span {((3 : ℕ) : Z3) ^ 2} := by
      rw [← PadicInt.ker_toZModPow 2, RingHom.mem_ker, map_sub, ha9, map_ofNat, sub_self]
    simpa using Ideal.mem_span_singleton.mp hmem
  obtain ⟨w, hw⟩ := ha_sub
  set a' : Z3 := 1 + 3 * w
  have ha' : a = 3 * a' := by linear_combination hw
  have ha3 : ‖a‖ < 1 := by
    rw [ha', norm_mul, norm_three_Z3]
    have h1 : ‖a'‖ ≤ 1 := PadicInt.norm_le_one a'
    linarith
  have ha'mod : PadicInt.toZMod a' = 1 := by
    simp only [a', map_add, map_one, map_mul, map_ofNat]
    have h3z : (3 : ZMod 3) = 0 := by decide
    rw [h3z, zero_mul, add_zero]
  have ha'norm : ‖a'‖ = 1 := norm_eq_one_of_toZMod_ne_zero (by rw [ha'mod]; decide)
  have hanorm : ‖a‖ = (3 : ℝ)⁻¹ := by
    rw [ha', norm_mul, norm_three_Z3, ha'norm, mul_one]
  by_contra hyne
  have hyQ : (y : Q3) ≠ 0 := PadicInt.coe_ne_zero.mpr hyne
  have hs := summable_intEval3 F hy
  have hsplit := hs.sum_add_tsum_nat_add 4
  have hhead : ∑ n ∈ Finset.range 4,
      (((PowerSeries.coeff n F : Z3) : Q3) / ((n + 1 : ℕ) : Q3)) * (y : Q3) ^ (n + 1) =
      (y : Q3) * ((a : Q3) + ((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hc0, hc1, hc2, hc3, PadicInt.coe_zero, zero_div, zero_mul, add_zero]
    push_cast
    ring
  have htail_sum : Summable (fun k : ℕ =>
      (((PowerSeries.coeff (k + 4) F : Z3) : Q3) / (((k + 5 : ℕ) : Q3))) * (y : Q3) ^ (k + 4)) := by
    have := (hs.comp_injective (add_left_injective 4)).mul_left (y : Q3)⁻¹
    refine this.congr fun k => ?_
    have hpow : (y : Q3) ^ (k + 4 + 1) = (y : Q3) * (y : Q3) ^ (k + 4) := by ring
    rw [Function.comp_apply, hpow]
    field_simp [hyQ]
  set R : Q3 := ∑' k : ℕ,
      (((PowerSeries.coeff (k + 4) F : Z3) : Q3) / (((k + 5 : ℕ) : Q3))) * (y : Q3) ^ (k + 4)
  have hR_eq : (a : Q3) + ((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2 + R = 0 := by
    have hmul : (y : Q3) * ((a : Q3) + ((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2 + R) = 0 := by
      rw [mul_add, ← hhead, ← htail_sum.tsum_mul_left]
      have hcongr : ∑' k : ℕ, (y : Q3) *
          ((((PowerSeries.coeff (k + 4) F : Z3) : Q3) / (((k + 5 : ℕ) : Q3))) * (y : Q3) ^ (k + 4)) =
          ∑' k : ℕ, (((PowerSeries.coeff (k + 4) F : Z3) : Q3) / (((k + 4 + 1 : ℕ) : Q3))) *
            (y : Q3) ^ (k + 4 + 1) := by
        refine tsum_congr fun k => ?_; ring
      rw [hcongr]
      unfold intEval3 at hint
      exact hsplit.trans hint
    exact (mul_eq_zero.mp hmul).resolve_left hyQ
  have hR_bound : ‖R‖ ≤ ((3 : ℝ)⁻¹) ^ 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
    rw [norm_mul, div_eq_mul_inv, norm_mul, PadicInt.norm_coe, norm_pow, PadicInt.norm_coe]
    have h1 : ‖PowerSeries.coeff (k + 4) F‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖((((k + 5 : ℕ) : Q3)⁻¹))‖ ≤ (3 : ℝ) ^ (k + 2) := by
      have heq : ‖((((k + 5 : ℕ) : Q3)⁻¹))‖ = (3 : ℝ) ^ multiplicity 3 (k + 5) :=
        norm_inv_natCast_succ_Q3_eq (k + 4)
      have hv : multiplicity 3 (k + 5) ≤ k + 2 := by
        have := multiplicity_succ_le_sub_two (n := k + 4) (by omega)
        simpa [Nat.add_assoc] using this
      rw [heq]
      exact pow_le_pow_right₀ (by norm_num) hv
    have h3 : ‖y‖ ^ (k + 4) ≤ ((3 : ℝ)⁻¹) ^ (k + 4) := by
      simpa [norm_pow] using norm_pow_le_inv_three_pow hy (k + 4)
    calc _ ≤ (1 * (3 : ℝ) ^ (k + 2)) * ((3 : ℝ)⁻¹) ^ (k + 4) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (by positivity) (by positivity)
      _ = ((3 : ℝ)⁻¹) ^ 2 := by
          have hexp : k + 4 = (k + 2) + 2 := by omega
          rw [one_mul, hexp, pow_add (3 : ℝ)⁻¹ (k + 2) 2, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  obtain ⟨u, hyu⟩ := dvd_three_of_norm_lt_one hy
  by_cases hu : ‖u‖ < 1
  · have hu_le : ‖u‖ ≤ (3 : ℝ)⁻¹ := norm_le_inv_three_of_lt_one hu
    have hy_le : ‖y‖ ≤ ((3 : ℝ)⁻¹) ^ 2 := by
      rw [hyu, norm_mul, norm_three_Z3]
      nlinarith
    have hterm2 : ‖((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2‖ ≤ ((3 : ℝ)⁻¹) ^ 3 := by
      rw [norm_mul, norm_div, PadicInt.norm_coe, norm_three_Q3, norm_pow, PadicInt.norm_coe]
      have h1 : ‖(1 - 32 * a : Z3)‖ ≤ 1 := PadicInt.norm_le_one _
      have h2 : ‖y‖ ^ 2 ≤ ((3 : ℝ)⁻¹) ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg y) hy_le 2
        simpa [← pow_mul] using this
      calc _ ≤ (1 / (3 : ℝ)⁻¹) * ((3 : ℝ)⁻¹) ^ 4 :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) h2
              (by positivity) (by positivity)
        _ = ((3 : ℝ)⁻¹) ^ 3 := by norm_num
    have hsum_lt : ‖((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2 + R‖ < (3 : ℝ)⁻¹ := by
      calc _ ≤ max ‖((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2‖ ‖R‖ :=
            Padic.nonarchimedean _ _
        _ ≤ max (((3 : ℝ)⁻¹) ^ 3) (((3 : ℝ)⁻¹) ^ 2) := max_le_max hterm2 hR_bound
        _ < (3 : ℝ)⁻¹ := by norm_num
    have ha_eq : (a : Q3) = -(((1 - 32 * a : Z3) : Q3) / 3 * (y : Q3) ^ 2 + R) := by
      linear_combination hR_eq
    have : ‖(a : Q3)‖ < (3 : ℝ)⁻¹ := by rw [ha_eq, norm_neg]; exact hsum_lt
    rw [PadicInt.norm_coe, hanorm] at this
    linarith
  · have humod : PadicInt.toZMod u ≠ 0 := fun h => hu (norm_lt_one_iff_toZMod_eq_zero.mpr h)
    have hRdiv_le : ‖R / (3 : Q3)‖ ≤ (3 : ℝ)⁻¹ := by
      rw [norm_div, norm_three_Q3]
      calc ‖R‖ / (3 : ℝ)⁻¹ ≤ (((3 : ℝ)⁻¹) ^ 2) / (3 : ℝ)⁻¹ :=
            div_le_div_of_nonneg_right hR_bound (by positivity)
        _ = (3 : ℝ)⁻¹ := by norm_num
    set R3 : Z3 := ⟨R / (3 : Q3), show ‖R / (3 : Q3)‖ ≤ 1 by linarith⟩
    have hR3_lt : ‖R3‖ < 1 := by
      change ‖R / (3 : Q3)‖ < 1
      linarith
    have hR3_mod : PadicInt.toZMod R3 = 0 := norm_lt_one_iff_toZMod_eq_zero.mp hR3_lt
    have hdiv3 : (a' : Q3) + ((1 - 32 * a : Z3) : Q3) * (u : Q3) ^ 2 + (R3 : Q3) = 0 := by
      have h3ne : (3 : Q3) ≠ 0 := by norm_num
      have h1 : (a : Q3) = 3 * (a' : Q3) := by
        rw [ha', PadicInt.coe_mul]
        rfl
      have h2 : (y : Q3) = 3 * (u : Q3) := by
        rw [hyu, PadicInt.coe_mul]
        rfl
      have h3 : R = 3 * (R3 : Q3) := by
        change R = 3 * (R / 3)
        field_simp [h3ne]
      rw [h1, h2, h3] at hR_eq
      have hmul : (3 : Q3) * ((a' : Q3) + ((1 - 32 * a : Z3) : Q3) * (u : Q3) ^ 2 + (R3 : Q3)) = 0 := by
        field_simp [h3ne] at hR_eq ⊢
        linear_combination hR_eq
      exact (mul_eq_zero.mp hmul).resolve_left h3ne
    have hZ : a' + (1 - 32 * a) * u ^ 2 + R3 = 0 := by
      apply PadicInt.coe_inj.mp
      simpa using hdiv3
    have hmod := congrArg PadicInt.toZMod hZ
    have hamod : PadicInt.toZMod a = 0 := norm_lt_one_iff_toZMod_eq_zero.mp ha3
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_pow, map_zero,
      ha'mod, hamod, mul_zero, sub_zero, one_mul, hR3_mod, add_zero] at hmod
    have husq : (PadicInt.toZMod u) ^ 2 = 1 := by
      have hne0 : PadicInt.toZMod u ≠ 0 := humod
      generalize PadicInt.toZMod u = z at hne0 ⊢
      fin_cases z
      · exact (hne0 rfl).elim
      · decide
      · decide
    rw [husq] at hmod
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hmod

/-! ### Section 5: Pure Algebraic Abel Identity over `PowerSeries ℚ_[3]` -/

/-- Quadratic resultant `Res(z^2 + w₁ z + w₀, v₁ z + v₀)`. -/
def quadRes {R : Type*} [CommRing R] (w₁ w₀ v₁ v₀ : R) : R :=
  v₁ ^ 2 * w₀ - v₁ * v₀ * w₁ + v₀ ^ 2

/-- Numerator of `2 * Res * Ω₀(z^2 + w₁ z + w₀, v₁ z + v₀)`. -/
def omega0Num {R : Type*} [CommRing R] (w₁' w₀' v₁ v₀ : R) : R :=
  -(w₁' * v₀ - w₀' * v₁)

/-- Numerator of `2 * Res * Ω₁(z^2 + w₁ z + w₀, v₁ z + v₀)`. -/
def omega1Num {R : Type*} [CommRing R] (w₁ w₀ w₁' w₀' v₁ v₀ : R) : R :=
  -(w₁' * v₁ * w₀ - w₁' * v₀ * w₁ + w₀' * v₀)

/-- Pure algebraic Abel identity for a pair of coprime monic quadratics `P₁, P₃` over
    any integral domain `R` (cleared of denominators, with ZERO field extensions!). -/
theorem abel_quad_quad {R : Type*} [CommRing R] [IsDomain R]
    {w₁ w₀ u₁ u₀ v₁ v₀ t₁ t₀ m₁ m₀ c c' w₁' w₀' u₁' u₀' : R}
    {A S₁ S₃ : Polynomial R}
    (hc : c ≠ 0)
    (hr₁ : quadRes w₁ w₀ v₁ v₀ ≠ 0)
    (hr₃ : quadRes u₁ u₀ t₁ t₀ ≠ 0)
    (hcop : S₁ * (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) +
            S₃ * (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) = 1)
    (hA₁ : (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) ∣
           A - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀))
    (hA₃ : (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) ∣
           A - (Polynomial.C t₁ * Polynomial.X + Polynomial.C t₀))
    (hdiff : 2 * A * (Polynomial.C m₁ * Polynomial.X + Polynomial.C m₀) =
      Polynomial.C c' *
        (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
        (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
      Polynomial.C c * (
        (Polynomial.C w₁' * Polynomial.X + Polynomial.C w₀') *
          (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
        (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
          (Polynomial.C u₁' * Polynomial.X + Polynomial.C u₀'))) :
    omega0Num w₁' w₀' v₁ v₀ * quadRes u₁ u₀ t₁ t₀ +
      omega0Num u₁' u₀' t₁ t₀ * quadRes w₁ w₀ v₁ v₀ = 0 ∧
    omega1Num w₁ w₀ w₁' w₀' v₁ v₀ * quadRes u₁ u₀ t₁ t₀ +
      omega1Num u₁ u₀ u₁' u₀' t₁ t₀ * quadRes w₁ w₀ v₁ v₀ = 0 := by
  set P₁ : Polynomial R :=
    Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀
  set P₃ : Polynomial R :=
    Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀
  set V₁ : Polynomial R := Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀
  set V₃ : Polynomial R := Polynomial.C t₁ * Polynomial.X + Polynomial.C t₀
  set P₁' : Polynomial R := Polynomial.C w₁' * Polynomial.X + Polynomial.C w₀'
  set P₃' : Polynomial R := Polynomial.C u₁' * Polynomial.X + Polynomial.C u₀'
  set M : Polynomial R := Polynomial.C m₁ * Polynomial.X + Polynomial.C m₀
  set r₁ := quadRes w₁ w₀ v₁ v₀
  set r₃ := quadRes u₁ u₀ t₁ t₀
  have hdegCmul : ∀ (s : R) (p : Polynomial R),
      (Polynomial.C s * p).degree ≤ p.degree := fun s p => by
    calc (Polynomial.C s * p).degree
        ≤ (Polynomial.C s).degree + p.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + p.degree := add_le_add Polynomial.degree_C_le le_rfl
      _ = p.degree := zero_add _
  have hP₁_deg : P₁.natDegree = 2 := by
    have hlt : (Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le _ _).trans_lt
        (max_lt ((Polynomial.degree_C_mul_X_le w₁).trans_lt (by decide))
          ((Polynomial.degree_C_le).trans_lt (by decide)))
    have : P₁ = Polynomial.X ^ 2 + (Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_degree_lt hlt]
    simp
  have hP₃_deg : P₃.natDegree = 2 := by
    have hlt : (Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le _ _).trans_lt
        (max_lt ((Polynomial.degree_C_mul_X_le u₁).trans_lt (by decide))
          ((Polynomial.degree_C_le).trans_lt (by decide)))
    have : P₃ = Polynomial.X ^ 2 + (Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_degree_lt hlt]
    simp
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 2) h0
    simp [P₁] at this
  have hP₃_ne : P₃ ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 2) h0
    simp [P₃] at this
  have hP13_deg : (P₁ * P₃).natDegree = 4 := by
    rw [Polynomial.natDegree_mul hP₁_ne hP₃_ne, hP₁_deg, hP₃_deg]
  have hvanish : ∀ Δ : Polynomial R,
      Δ.degree < 4 → P₁ ∣ Polynomial.C (r₁ * r₃) * Δ → P₃ ∣ Polynomial.C (r₁ * r₃) * Δ →
      Polynomial.C (r₁ * r₃) * Δ = 0 := by
    intro Δ hdeg hd₁ hd₃
    obtain ⟨q₁, hq₁⟩ := hd₁
    obtain ⟨q₃, hq₃⟩ := hd₃
    have hd13 : P₁ * P₃ ∣ Polynomial.C (r₁ * r₃) * Δ := by
      refine ⟨S₁ * q₃ + S₃ * q₁, ?_⟩
      calc Polynomial.C (r₁ * r₃) * Δ
          = (S₁ * P₁ + S₃ * P₃) * (Polynomial.C (r₁ * r₃) * Δ) := by rw [hcop, one_mul]
        _ = S₁ * P₁ * (P₃ * q₃) + S₃ * P₃ * (P₁ * q₁) := by rw [← hq₃, ← hq₁]; ring
        _ = P₁ * P₃ * (S₁ * q₃ + S₃ * q₁) := by ring
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hd13 hne
    rw [hP13_deg] at hle
    have hlt : (Polynomial.C (r₁ * r₃) * Δ).degree < 4 :=
      (hdegCmul _ _).trans_lt hdeg
    have hnat : (Polynomial.C (r₁ * r₃) * Δ).natDegree < 4 := by
      rw [Polynomial.degree_eq_natDegree hne] at hlt
      exact_mod_cast hlt
    omega
  have hcore : ∀ (Xpow H₁ H₃ : Polynomial R),
      Xpow.degree ≤ 1 → H₁.degree ≤ 1 → H₃.degree ≤ 1 →
      P₁ ∣ V₁ * H₁ - Polynomial.C r₁ * (Xpow * P₁') →
      P₃ ∣ V₃ * H₃ - Polynomial.C r₃ * (Xpow * P₃') →
      H₁.coeff 1 * r₃ + H₃.coeff 1 * r₁ = 0 := by
    intro Xpow H₁ H₃ hXd hH₁d hH₃d hVH₁ hVH₃
    set Δ := Polynomial.C (2 * r₁ * r₃) * (Xpow * M) -
      Polynomial.C c * (Polynomial.C r₃ * H₁ * P₃ + Polynomial.C r₁ * H₃ * P₁)
    have hΔdeg : Δ.degree < 4 := by
      have hMd : M.degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
          (Polynomial.degree_C_le.trans (by decide)))
      have h1 : (Polynomial.C (2 * r₁ * r₃) * (Xpow * M)).degree < 4 := by
        calc _ ≤ (Xpow * M).degree := hdegCmul _ _
          _ ≤ Xpow.degree + M.degree := Polynomial.degree_mul_le _ _
          _ ≤ (1 : WithBot ℕ) + 1 := add_le_add hXd hMd
          _ < 4 := by decide
      have hP₃d' : P₃.degree ≤ 2 := by
        rw [Polynomial.degree_eq_natDegree hP₃_ne, hP₃_deg]
        exact le_rfl
      have hP₁d' : P₁.degree ≤ 2 := by
        rw [Polynomial.degree_eq_natDegree hP₁_ne, hP₁_deg]
        exact le_rfl
      have h2 : (Polynomial.C c * (Polynomial.C r₃ * H₁ * P₃ + Polynomial.C r₁ * H₃ * P₁)).degree < 4 := by
        refine (hdegCmul _ _).trans_lt ?_
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · calc (Polynomial.C r₃ * H₁ * P₃).degree
              ≤ (Polynomial.C r₃ * H₁).degree + P₃.degree := Polynomial.degree_mul_le _ _
            _ ≤ H₁.degree + P₃.degree := add_le_add (hdegCmul _ _) le_rfl
            _ ≤ (1 : WithBot ℕ) + 2 := add_le_add hH₁d hP₃d'
            _ < 4 := by decide
        · calc (Polynomial.C r₁ * H₃ * P₁).degree
              ≤ (Polynomial.C r₁ * H₃).degree + P₁.degree := Polynomial.degree_mul_le _ _
            _ ≤ H₃.degree + P₁.degree := add_le_add (hdegCmul _ _) le_rfl
            _ ≤ (1 : WithBot ℕ) + 2 := add_le_add hH₃d hP₁d'
            _ < 4 := by decide
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt h1 h2)
    have hV₁_adj : P₁ ∣ (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * w₁)) * V₁ -
        Polynomial.C r₁ := by
      refine ⟨Polynomial.C (-v₁ ^ 2), ?_⟩
      simp only [P₁, V₁, r₁, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
      ring
    have hV₃_adj : P₃ ∣ (Polynomial.C (-t₁) * Polynomial.X + Polynomial.C (t₀ - t₁ * u₁)) * V₃ -
        Polynomial.C r₃ := by
      refine ⟨Polynomial.C (-t₁ ^ 2), ?_⟩
      simp only [P₃, V₃, r₃, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
      ring
    have hP₁_dvd : P₁ ∣ Polynomial.C (r₁ * r₃) * Δ := by
      obtain ⟨k₁, hk₁⟩ := hA₁
      obtain ⟨k₂, hk₂⟩ := hVH₁
      obtain ⟨k₃, hk₃⟩ := hV₁_adj
      have hV₁Δ : P₁ ∣ V₁ * Δ := by
        refine ⟨-Polynomial.C (2 * r₁ * r₃) * Xpow * M * k₁ +
          Polynomial.C (r₁ * r₃) * Xpow * (Polynomial.C c' * P₃ + Polynomial.C c * P₃') -
          Polynomial.C (c * r₃) * P₃ * k₂ - Polynomial.C (c * r₁) * V₁ * H₃, ?_⟩
        have hAeq : V₁ = A - P₁ * k₁ := by linear_combination -hk₁
        have hVHeq : V₁ * H₁ = Polynomial.C r₁ * (Xpow * P₁') + P₁ * k₂ := by
          linear_combination hk₂
        have h2AM : 2 * A * M = Polynomial.C c' * P₁ * P₃ +
            Polynomial.C c * (P₁' * P₃ + P₁ * P₃') := hdiff
        simp only [Δ, map_mul, map_ofNat]
        calc V₁ * (2 * Polynomial.C r₁ * Polynomial.C r₃ * (Xpow * M) -
              Polynomial.C c * (Polynomial.C r₃ * H₁ * P₃ + Polynomial.C r₁ * H₃ * P₁))
            = Polynomial.C r₁ * Polynomial.C r₃ * Xpow * (2 * A * M) -
              2 * Polynomial.C r₁ * Polynomial.C r₃ * Xpow * M * (P₁ * k₁) -
              Polynomial.C c * Polynomial.C r₃ * P₃ * (V₁ * H₁) -
              Polynomial.C c * Polynomial.C r₁ * V₁ * H₃ * P₁ := by
                rw [hAeq]; ring
          _ = _ := by rw [h2AM, hVHeq]; ring
      obtain ⟨k₄, hk₄⟩ := hV₁Δ
      refine ⟨Polynomial.C r₃ *
          ((Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * w₁)) * k₄ - k₃ * Δ), ?_⟩
      have hadj : Polynomial.C r₁ =
          (Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * w₁)) * V₁ - P₁ * k₃ := by
        linear_combination -hk₃
      rw [map_mul, hadj]
      calc ((Polynomial.C (-v₁) * Polynomial.X + Polynomial.C (v₀ - v₁ * w₁)) * V₁ - P₁ * k₃) *
            Polynomial.C r₃ * Δ
          = Polynomial.C r₃ * ((Polynomial.C (-v₁) * Polynomial.X +
              Polynomial.C (v₀ - v₁ * w₁)) * (V₁ * Δ) - P₁ * k₃ * Δ) := by ring
        _ = _ := by rw [hk₄]; ring
    have hP₃_dvd : P₃ ∣ Polynomial.C (r₁ * r₃) * Δ := by
      obtain ⟨k₁, hk₁⟩ := hA₃
      obtain ⟨k₂, hk₂⟩ := hVH₃
      obtain ⟨k₃, hk₃⟩ := hV₃_adj
      have hV₃Δ : P₃ ∣ V₃ * Δ := by
        refine ⟨-Polynomial.C (2 * r₁ * r₃) * Xpow * M * k₁ +
          Polynomial.C (r₁ * r₃) * Xpow * (Polynomial.C c' * P₁ + Polynomial.C c * P₁') -
          Polynomial.C (c * r₁) * P₁ * k₂ - Polynomial.C (c * r₃) * V₃ * H₁, ?_⟩
        have hAeq : V₃ = A - P₃ * k₁ := by linear_combination -hk₁
        have hVHeq : V₃ * H₃ = Polynomial.C r₃ * (Xpow * P₃') + P₃ * k₂ := by
          linear_combination hk₂
        have h2AM : 2 * A * M = Polynomial.C c' * P₁ * P₃ +
            Polynomial.C c * (P₁' * P₃ + P₁ * P₃') := hdiff
        simp only [Δ, map_mul, map_ofNat]
        calc V₃ * (2 * Polynomial.C r₁ * Polynomial.C r₃ * (Xpow * M) -
              Polynomial.C c * (Polynomial.C r₃ * H₁ * P₃ + Polynomial.C r₁ * H₃ * P₁))
            = Polynomial.C r₁ * Polynomial.C r₃ * Xpow * (2 * A * M) -
              2 * Polynomial.C r₁ * Polynomial.C r₃ * Xpow * M * (P₃ * k₁) -
              Polynomial.C c * Polynomial.C r₁ * P₁ * (V₃ * H₃) -
              Polynomial.C c * Polynomial.C r₃ * V₃ * H₁ * P₃ := by
                rw [hAeq]; ring
          _ = _ := by rw [h2AM, hVHeq]; ring
      obtain ⟨k₄, hk₄⟩ := hV₃Δ
      refine ⟨Polynomial.C r₁ *
          ((Polynomial.C (-t₁) * Polynomial.X + Polynomial.C (t₀ - t₁ * u₁)) * k₄ - k₃ * Δ), ?_⟩
      have hadj : Polynomial.C r₃ =
          (Polynomial.C (-t₁) * Polynomial.X + Polynomial.C (t₀ - t₁ * u₁)) * V₃ - P₃ * k₃ := by
        linear_combination -hk₃
      rw [map_mul, hadj]
      calc Polynomial.C r₁ * ((Polynomial.C (-t₁) * Polynomial.X +
              Polynomial.C (t₀ - t₁ * u₁)) * V₃ - P₃ * k₃) * Δ
          = Polynomial.C r₁ * ((Polynomial.C (-t₁) * Polynomial.X +
              Polynomial.C (t₀ - t₁ * u₁)) * (V₃ * Δ) - P₃ * k₃ * Δ) := by ring
        _ = _ := by rw [hk₄]; ring
    have hΔ0 := hvanish Δ hΔdeg hP₁_dvd hP₃_dvd
    have hc3 := congrArg (fun p => p.coeff 3) hΔ0
    have hXM3 : (Xpow * M).coeff 3 = 0 := by
      refine Polynomial.coeff_eq_zero_of_degree_lt ?_
      have hMd : M.degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
          (Polynomial.degree_C_le.trans (by decide)))
      calc (Xpow * M).degree ≤ Xpow.degree + M.degree := Polynomial.degree_mul_le _ _
        _ ≤ (1 : WithBot ℕ) + 1 := add_le_add hXd hMd
        _ < 3 := by decide
    have hH1P3_3 : (H₁ * P₃).coeff 3 = H₁.coeff 1 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hH1_2 : H₁.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hH₁d.trans_lt (by decide))
      have hH1_3 : H₁.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hH₁d.trans_lt (by decide))
      have hP3_3 : P₃.coeff 3 = 0 := by simp [P₃]
      have hP3_2 : P₃.coeff 2 = 1 := by simp [P₃]
      simp [hH1_2, hH1_3, hP3_3, hP3_2]
    have hH3P1_3 : (H₃ * P₁).coeff 3 = H₃.coeff 1 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hH3_2 : H₃.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hH₃d.trans_lt (by decide))
      have hH3_3 : H₃.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hH₃d.trans_lt (by decide))
      have hP1_3 : P₁.coeff 3 = 0 := by simp [P₁]
      have hP1_2 : P₁.coeff 2 = 1 := by simp [P₁]
      simp [hH3_2, hH3_3, hP1_3, hP1_2]
    simp only [Δ, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_zero, mul_assoc, hXM3, mul_zero, zero_sub, hH1P3_3, hH3P1_3] at hc3
    have hfac : -(r₁ * r₃ * c) * (H₁.coeff 1 * r₃ + H₃.coeff 1 * r₁) = 0 := by
      linear_combination hc3
    have hne : -(r₁ * r₃ * c) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr₁ hr₃) hc)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  constructor
  · set H₁₀ := Polynomial.C (w₁' * v₀ - w₀' * v₁) * Polynomial.X +
      Polynomial.C (w₁' * v₁ * w₀ + w₀' * v₀ - w₀' * v₁ * w₁)
    set H₃₀ := Polynomial.C (u₁' * t₀ - u₀' * t₁) * Polynomial.X +
      Polynomial.C (u₁' * t₁ * u₀ + u₀' * t₀ - u₀' * t₁ * u₁)
    have hres := hcore 1 H₁₀ H₃₀
      (by simp)
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans (by decide))))
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans (by decide))))
      ⟨Polynomial.C (v₁ * (w₁' * v₀ - w₀' * v₁)), by
        simp only [P₁, V₁, P₁', H₁₀, r₁, quadRes, one_mul, map_sub, map_add, map_mul, map_pow]
        ring⟩
      ⟨Polynomial.C (t₁ * (u₁' * t₀ - u₀' * t₁)), by
        simp only [P₃, V₃, P₃', H₃₀, r₃, quadRes, one_mul, map_sub, map_add, map_mul, map_pow]
        ring⟩
    have hcH1 : H₁₀.coeff 1 = -omega0Num w₁' w₀' v₁ v₀ := by
      simp [H₁₀, omega0Num]
    have hcH3 : H₃₀.coeff 1 = -omega0Num u₁' u₀' t₁ t₀ := by
      simp [H₃₀, omega0Num]
    rw [hcH1, hcH3] at hres
    linear_combination -hres
  · set H₁₁ := Polynomial.C (w₁' * v₁ * w₀ - w₁' * v₀ * w₁ + w₀' * v₀) * Polynomial.X +
      Polynomial.C (-(w₁' * v₀ - w₀' * v₁) * w₀)
    set H₃₁ := Polynomial.C (u₁' * t₁ * u₀ - u₁' * t₀ * u₁ + u₀' * t₀) * Polynomial.X +
      Polynomial.C (-(u₁' * t₀ - u₀' * t₁) * u₀)
    have hres := hcore Polynomial.X H₁₁ H₃₁
      (by simp)
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans (by decide))))
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le _)
        (Polynomial.degree_C_le.trans (by decide))))
      ⟨Polynomial.C (v₁ * (w₁' * v₁ * w₀ - w₁' * v₀ * w₁ + w₀' * v₀) - r₁ * w₁'), by
        simp only [P₁, V₁, P₁', H₁₁, r₁, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
        ring⟩
      ⟨Polynomial.C (t₁ * (u₁' * t₁ * u₀ - u₁' * t₀ * u₁ + u₀' * t₀) - r₃ * u₁'), by
        simp only [P₃, V₃, P₃', H₃₁, r₃, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
        ring⟩
    have hcH1 : H₁₁.coeff 1 = -omega1Num w₁ w₀ w₁' w₀' v₁ v₀ := by
      simp [H₁₁, omega1Num]
    have hcH3 : H₃₁.coeff 1 = -omega1Num u₁ u₀ u₁' u₀' t₁ t₀ := by
      simp [H₃₁, omega1Num]
    rw [hcH1, hcH3] at hres
    linear_combination -hres

/-- Split identity: for `P(z) = (z - z₁)(z - z₂)` and `V(z_i) = y_i`, `omega_k` equals the sum of
    branch differentials `z₁^k z₁' / (2 y₁) + z₂^k z₂' / (2 y₂)`. -/
lemma omega_split_identities {R : Type*} [CommRing R]
    (z₁ z₂ z₁' z₂' y₁ y₂ v₁ v₀ : R)
    (hv₁ : v₁ * z₁ + v₀ = y₁) (hv₂ : v₁ * z₂ + v₀ = y₂) :
    quadRes (-(z₁ + z₂)) (z₁ * z₂) v₁ v₀ = y₁ * y₂ ∧
    omega0Num (-(z₁' + z₂')) (z₁' * z₂ + z₁ * z₂') v₁ v₀ = z₁' * y₂ + z₂' * y₁ ∧
    omega1Num (-(z₁ + z₂)) (z₁ * z₂) (-(z₁' + z₂')) (z₁' * z₂ + z₁ * z₂') v₁ v₀ =
      z₁ * z₁' * y₂ + z₂ * z₂' * y₁ := by
  subst hv₁; subst hv₂
  refine ⟨?_, ?_, ?_⟩ <;> simp only [quadRes, omega0Num, omega1Num] <;> ring

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
