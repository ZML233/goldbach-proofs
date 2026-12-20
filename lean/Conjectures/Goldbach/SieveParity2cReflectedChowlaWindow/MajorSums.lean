import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-
Adapted under Apache-2.0 from xilin3 (Xilin3), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean
Commit 3f6f61a26a5a8a6e840963ca676be046ffff9290.
lean/Conjectures/Goldbach/ChowlaTypicalMoebiusCancellation.lean
Commit 9e8bb859b51ee818cb08bb58eef83a41b1a0e3de.
Scale the character estimate, large-value threshold and Rankin truncation with the box exponent.
-/

open Finset ArithmeticFunction MeasureTheory Complex ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical FourierTransform
noncomputable section
namespace ReflectedWindow.Major

lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 2000000 in
lemma exp_rpow_beats_poly_maj {C α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let N : ℕ := ⌈max α 0 / β⌉₊ + 1
  have hN_ge : max α 0 + β ≤ β * (N : ℝ) := by
    have h1 := Nat.le_ceil (max α 0 / β)
    have h2 : max α 0 ≤ β * (⌈max α 0 / β⌉₊ : ℝ) := (div_le_iff₀' hβ).mp h1
    dsimp only [N]; push_cast; nlinarith
  have hexp_ge : ∀ L : ℝ, 1 ≤ L → (c * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * L ^ β) := fun L hL => by
    have hu : 0 ≤ c * L ^ β := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    exact (Finset.single_le_sum (f := fun m => (c * L ^ β) ^ m / (m.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg hu (N + 1))
  let K : ℝ := max 1 (max C 0 * (N.factorial : ℝ) / c ^ N)
  let L₀ : ℝ := max 4 (K ^ (1 / β))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left 4 _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKL : K ≤ L ^ β := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc K = (K ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hKpos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (by positivity) ((le_max_right 4 _).trans hL) hβ.le
  have hC_le : max C 0 * (N.factorial : ℝ) / c ^ N ≤ K := le_max_right _ _
  have h1 : max C 0 * L ^ α ≤ (c * L ^ β) ^ N / (N.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [le_div_iff₀ hfac_pos, mul_pow, ← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    have hpow_le : L ^ α * L ^ β ≤ L ^ (β * (N : ℝ)) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left α 0])
    have h2 : max C 0 * (N.factorial : ℝ) ≤ c ^ N * L ^ β := by
      have hmul := (div_le_iff₀ (pow_pos hc N)).mp (hC_le.trans hKL)
      linarith
    calc max C 0 * L ^ α * (N.factorial : ℝ)
        = (max C 0 * (N.factorial : ℝ)) * L ^ α := by ring
      _ ≤ (c ^ N * L ^ β) * L ^ α := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le _)
      _ = c ^ N * (L ^ α * L ^ β) := by ring
      _ ≤ c ^ N * L ^ (β * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hLpos.le _)).trans
    (h1.trans (hexp_ge L hL1))

set_option maxHeartbeats 2000000 in
lemma qfp_sup_bound {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {ε A0 A₁ C_M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (_hA1 : 1 ≤ A₁) (hCM : 1 ≤ C_M)
    (hqfp : ∀ (Q H M Z T : ℕ) [NeZero Q] [NeZero H], 1 ≤ M → 8 ≤ Z → 1 ≤ T → T ≤ M →
      ∀ (χ : DirichletCharacter ℂ Q) (t0 : ℝ),
        ‖(M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime H then (1 : ℂ) else 0) *
          ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((t0 : ℂ) * I)‖ ≤
        2 * C_M * ((Q : ℝ) * (H : ℝ) * (2 + |t0|)) ^ (σ / 10000 : ℝ) * (T : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + σ / 10000) / (M : ℝ) +
        192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
    {Q h M Z : ℕ} [NeZero Q] [NeZero h] {L τ : ℝ}
    (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ))
    (hM_ge : (h : ℝ) ^ (σ / 50 : ℝ) ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (hQ_le : (Q : ℝ) ≤ L ^ A0 * (h : ℝ)) (hτ : |τ| ≤ L ^ (A0 + 4))
    (hZ_ge8 : 8 ≤ Z) (hZ_le : (Z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)))
    (hL2 : 64 * C_M * L ^ (2 * A0 + A₁ + 10) ≤ Real.exp (L * σ / 1000))
    (hL3 : 1000 * Real.exp 6 * L ^ (A₁ + 1) ≤ Real.exp ((σ / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)))
    (hL_eps8 : (10 ^ 6 : ℝ) ≤ σ * L ^ (ε / 8))
    (χ : DirichletCharacter ℂ Q) :
    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ L ^ (-A₁) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh_posR : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_lo
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hLσ : 10000 ≤ L * σ := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hL1 (show ε / 8 ≤ 1 by linarith)
    rw [Real.rpow_one] at hpow
    linarith only [hL_eps8, mul_le_mul_of_nonneg_left hpow hσ.le]
  let T : ℕ := ⌊(h : ℝ) ^ (σ / 1600 : ℝ)⌋₊
  have hh1600_ge2 : (2 : ℝ) ≤ (h : ℝ) ^ (σ / 1600 : ℝ) := by
    have h1 : Real.exp (L * σ / 3200) ≤ (h : ℝ) ^ (σ / 1600 : ℝ) := by
      have : Real.exp (L * σ / 3200) = (Real.exp (L / 2)) ^ (σ / 1600 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_lo (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp (L * σ / 3200) := by
      have := Real.add_one_le_exp (L * σ / 3200); linarith
    exact h2.trans h1
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by linarith)
  have hT_le_M : T ≤ M := by
    have h1 : (T : ℝ) ≤ (h : ℝ) ^ (σ / 1600 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (h : ℝ) ^ (σ / 1600 : ℝ) ≤ (h : ℝ) ^ (σ / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by linarith only [hσ, hσ1])
    exact_mod_cast h1.trans (h2.trans hM_ge)
  have hT_le_r : (T : ℝ) ≤ (h : ℝ) ^ (σ / 1600 : ℝ) := Nat.floor_le (by positivity)
  have hT_ge_half : (h : ℝ) ^ (σ / 1600 : ℝ) / 2 ≤ (T : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((h : ℝ) ^ (σ / 1600 : ℝ))
    linarith
  have hbound := hqfp Q h M Z T hM1 hZ_ge8 hT_ge1 hT_le_M χ τ
  have hq2w_eq : GoldbachQuasiRh.q2w M h Z 0 Q χ τ =
      (M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
        ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I) := by
    unfold GoldbachQuasiRh.q2w; simp only [add_zero]
  rw [hq2w_eq]
  -- Term 1 ≤ (1/2) * L^{-A₁}
  have hterm1 :
      2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (σ / 10000 : ℝ) * (T : ℝ) *
        ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + σ / 10000) / (M : ℝ) ≤
      (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hq0a : GoldbachQuasiRh.q0a (1 / 2) + σ / 10000 = 3 / 4 + σ / 10000 := by
      unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a]
    have h2τ : 2 + |τ| ≤ 3 * L ^ (A0 + 4) := by
      have h1 : (1 : ℝ) ≤ L ^ (A0 + 4) := Real.one_le_rpow hL1 (by linarith)
      linarith
    have hQhτ : ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (σ / 10000 : ℝ) ≤
        3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 * σ / 10000 : ℝ) := by
      have hinner : (Q : ℝ) * (h : ℝ) * (2 + |τ|) ≤ (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
        have h1 : (Q : ℝ) * (h : ℝ) ≤ L ^ A0 * (h : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (Q : ℝ) * (h : ℝ) ≤ (L ^ A0 * (h : ℝ)) * (h : ℝ) := mul_le_mul_of_nonneg_right hQ_le hh_posR.le
            _ = L ^ A0 * ((h : ℝ) * (h : ℝ)) := by ring
        calc (Q : ℝ) * (h : ℝ) * (2 + |τ|)
            ≤ (L ^ A0 * (h : ℝ) ^ (2 : ℝ)) * (3 * L ^ (A0 + 4)) :=
              mul_le_mul h1 h2τ (by positivity) (by positivity)
          _ = 3 * (L ^ A0 * L ^ (A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by ring
          _ = (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add hLpos]; congr 2; ring
      have hge1 : 1 ≤ 3 * L ^ (2 * A0 + 4) := by
        have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 2 * A0 + 4 by linarith); linarith
      calc ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (σ / 10000 : ℝ)
          ≤ ((3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ)) ^ (σ / 10000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinner (by positivity)
        _ = (3 * L ^ (2 * A0 + 4)) ^ (σ / 10000 : ℝ) * ((h : ℝ) ^ (2 : ℝ)) ^ (σ / 10000 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 * L ^ (2 * A0 + 4)) ^ (1 : ℝ) * (h : ℝ) ^ (2 * σ / 10000 : ℝ) := by
            rw [← Real.rpow_mul hh_posR.le, show (2 : ℝ) * (σ / 10000 : ℝ) = 2 * σ / 10000 by ring]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hσ, hσ1])) (by positivity)
        _ = 3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 * σ / 10000 : ℝ) := by rw [Real.rpow_one]
    have hM_fac : ((2 * M : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ) ≤
        2 * (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_posR.le]
      have h2p : (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hσ1])
          _ = 2 := Real.rpow_one 2
      have hM_div : (M : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000) := by
        conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_sub hM_posR]; congr 1; ring
      have hM_neg : (M : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000) ≤ (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000) := by
        calc (M : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000)
            ≤ ((h : ℝ) ^ (σ / 50 : ℝ)) ^ (-(1 / 4 : ℝ) + σ / 10000) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by linarith only [hσ, hσ1])
          _ = (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000) := by
              rw [← Real.rpow_mul hh_posR.le]; congr 1; ring
      calc (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) * (M : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ)
          = (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) * ((M : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000) := by
            rw [hM_div]; exact mul_le_mul h2p hM_neg (by positivity) (by norm_num)
    have hh_decay : (h : ℝ) ^ (2 * σ / 10000 : ℝ) * (h : ℝ) ^ (σ / 1600 : ℝ) *
        (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000) ≤ Real.exp (-(L * σ / 500)) := by
      rw [← Real.rpow_add hh_posR, ← Real.rpow_add hh_posR]
      have h1 : (h : ℝ) ^ (2 * σ / 10000 + σ / 1600 + (-(σ / 200 : ℝ) + σ ^ 2 / 500000)) ≤
          (h : ℝ) ^ (-(σ / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hh_ge1 (by nlinarith only [hσ, hσ1])
      have h2 : (h : ℝ) ^ (-(σ / 250 : ℝ)) ≤ (Real.exp (L / 2)) ^ (-(σ / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hh_lo (by linarith only [hσ, hσ1])
      rw [← Real.exp_mul] at h2
      have h3 : (L / 2) * (-(σ / 250 : ℝ)) = -(L * σ / 500) := by ring
      rw [h3] at h2
      exact h1.trans h2
    have hpre : 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L * σ / 500)) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
      have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
      have hpow_le : 24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁ ≤ Real.exp (L * σ / 1000) := by
        have h1 : L ^ (2 * A0 + 4) * L ^ A₁ = L ^ (2 * A0 + A₁ + 4) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        have h2 : L ^ (2 * A0 + A₁ + 4) ≤ L ^ (2 * A0 + A₁ + 10) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [mul_assoc, h1]
        have h3 : 24 * C_M * L ^ (2 * A0 + A₁ + 4) ≤ 64 * C_M * L ^ (2 * A0 + A₁ + 10) := by
          nlinarith only [hCM, h2, Real.rpow_pos_of_pos hLpos (2 * A0 + A₁ + 4)]
        exact h3.trans hL2
      have hexp_half : Real.exp (L * σ / 1000) * Real.exp (-(L * σ / 500)) ≤ 1 := by
        rw [← Real.exp_add, show L * σ / 1000 + -(L * σ / 500) = -(L * σ / 1000) by ring]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hprod : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L * σ / 500)) * L ^ A₁ ≤ 1 := by
        calc 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L * σ / 500)) * L ^ A₁
            = (24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁) * Real.exp (-(L * σ / 500)) := by ring
          _ ≤ Real.exp (L * σ / 1000) * Real.exp (-(L * σ / 500)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
          _ ≤ 1 := hexp_half
      rw [Real.rpow_neg hLpos.le]
      have hdiv : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L * σ / 500)) ≤ (L ^ A₁)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
      linarith
    calc 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (σ / 10000 : ℝ) * (T : ℝ) *
            ((2 * M : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ)
        = 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (σ / 10000 : ℝ) * (T : ℝ) *
            (((2 * M : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 2 * C_M * (3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 * σ / 10000 : ℝ)) * (h : ℝ) ^ (σ / 1600 : ℝ) *
            (2 * (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000)) := by gcongr
      _ = 12 * C_M * L ^ (2 * A0 + 4) *
            ((h : ℝ) ^ (2 * σ / 10000 : ℝ) * (h : ℝ) ^ (σ / 1600 : ℝ) * (h : ℝ) ^ (-(σ / 200 : ℝ) + σ ^ 2 / 500000)) := by ring
      _ ≤ 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L * σ / 500)) :=
            mul_le_mul_of_nonneg_left hh_decay (by positivity)
      _ ≤ (1 / 2 : ℝ) * L ^ (-A₁) := hpre
  -- Term 2 ≤ (1/2) * L^{-A₁}
  have hterm2 :
      192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hlogZ_le : Real.log (Z : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
      calc Real.log (Z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
            Real.log_le_log hZ_pos hZ_le
        _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    have hlogT_ge : L * σ / 5000 ≤ Real.log (T : ℝ) := by
      have h1 : Real.log ((h : ℝ) ^ (σ / 1600 : ℝ) / 2) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) hT_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hh_posR] at h1
      have hlogh : L / 2 ≤ Real.log (h : ℝ) := by
        calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (h : ℝ) := Real.log_le_log (Real.exp_pos _) hh_lo
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [hLσ,hlog2,h1,mul_le_mul_of_nonneg_left hlogh hσ.le]
    have hratio : (σ / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
      have hdiv_le : L * σ / 5000 / L ^ (1 / 2 - ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
        calc L * σ / 5000 / L ^ (1 / 2 - ε / 16)
            ≤ Real.log (T : ℝ) / L ^ (1 / 2 - ε / 16) := div_le_div_of_nonneg_right hlogT_ge (by positivity)
          _ ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := div_le_div_of_nonneg_left (by linarith) hlogZ_pos hlogZ_le
      have hpow_eq : L * σ / 5000 / L ^ (1 / 2 - ε / 16) = (σ / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
        rw [show L * σ / 5000 / L ^ (1 / 2 - ε / 16) = (σ / 5000 : ℝ) * (L ^ (1 : ℝ) / L ^ (1 / 2 - ε / 16)) by
          rw [Real.rpow_one]; ring]
        rw [← Real.rpow_sub hLpos]; congr 2; ring
      rwa [hpow_eq] at hdiv_le
    have h6logZ : 6 * Real.log (Z : ℝ) ≤ (σ / 20000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
      have hmul := mul_le_mul_of_nonneg_left hL_eps8 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16))
      rw [← mul_assoc, mul_right_comm _ σ, ← Real.rpow_add hLpos, show (1 / 2 - ε / 16) + ε / 8 = 1 / 2 + ε / 16 by ring] at hmul
      linarith
    have hZT : (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤
        Real.exp (-((σ / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) := by
      have hZ6 : (Z : ℝ) ^ 6 = Real.exp (6 * Real.log (Z : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hZ_pos]
        rw [← Real.exp_nat_mul]; push_cast; rfl
      have hTp : (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) = Real.exp (-(Real.log (T : ℝ) / Real.log (Z : ℝ))) := by
        rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
      rw [hZ6, hTp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
    have hprod : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁ ≤ 1 := by
      have h1 : 384 * Real.exp 6 * L ^ A₁ ≤ 1000 * Real.exp 6 * L ^ (A₁ + 1) := by
        have hle : L ^ A₁ ≤ L ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have : 0 < Real.exp 6 := Real.exp_pos 6
        nlinarith only [hle, hLA1_pos, this]
      calc 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁
          = (384 * Real.exp 6 * L ^ A₁) * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) := by ring
        _ ≤ Real.exp ((σ / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)) * Real.exp (-((σ / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) :=
            mul_le_mul (h1.trans hL3) hZT (by positivity) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.rpow_neg hLpos.le]
    have hdiv : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) ≤ (L ^ A₁)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
    linarith
  linarith [hbound, hterm1, hterm2]

set_option maxHeartbeats 2000000 in
lemma qmx_qhj_bound {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {ε A0 A₁ C_beta C_HM : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hA1 : 1 ≤ A₁) (_hCb : 0 ≤ C_beta) (hCHM : 1 ≤ C_HM)
    (hqhj : ∀ (Q N : ℕ) [NeZero Q], 1 ≤ N →
      ∀ (Xset : Finset (DirichletCharacter ℂ Q)) (β : ℕ → ℂ) (B : ℝ),
        0 ≤ B → (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ B) → ∀ t : ℝ,
        ∑ χ ∈ Xset, ‖(N : ℂ)⁻¹ * ∑ n ∈ Ioc N (2 * N), β n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 ≤
          B ^ 2 * (1 + 2 * C_HM * (Xset.card : ℝ) * (Q : ℝ) ^ (σ / 10000 : ℝ) *
            ((2 * N : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + σ / 10000) / (N : ℝ)))
    {q h Q N' P0 : ℕ} [NeZero q] [NeZero h] [NeZero Q] [NeZero (q * h)]
    (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h) (hN'1 : 1 ≤ N')
    {S_P : Finset ℕ} (hS : ∀ p ∈ S_P, p.Prime ∧ P0 ≤ p ∧ p < 2 * P0 ∧ p.Coprime (q * h))
    {L : ℝ} (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ Real.exp L)
    (hq_le : (q : ℝ) ≤ L ^ A0) (hq_le_h : (q : ℝ) ≤ (h : ℝ))
    (hN'_ge : (h : ℝ) ^ (σ / 100 : ℝ) ≤ (N' : ℝ))
    (hP0_ge2 : 2 ≤ P0) (hP0_lo : Real.exp (L ^ (ε / 8)) / 2 < (P0 : ℝ))
    (hP0_hi : (P0 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)))
    (hL4 : 16 * C_HM * L ^ (A0 + 2) ≤ Real.exp (L * σ / 4000))
    (hL_eps16 : 10 ^ 6 * (2 * A₁ + 10) * (16 / ε) ≤ σ * L ^ (ε / 16))
    (ψ : DirichletCharacter ℂ q) {β' : ℕ → ℂ} (hβ_bd : ∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ L ^ C_beta)
    (τ ξ' : ℝ) :
    let Xbad := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
      L ^ (-A₁) < ‖GoldbachQuasiRh.q2l S_P (fun _ => 1) (q * h) (χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd) (τ + ξ')‖
    ∑ χ ∈ Xbad, ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤ (L ^ C_beta) ^ 2 * (1 + 1) := by
  intro Xbad
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh_posR : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_lo
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqh_pos : (0 : ℝ) < ((q * h : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (q * h)))
  have hQ_le_qh : (Q : ℝ) ≤ ((q * h : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (q * h))) hQ_dvd
  -- Step 1: Bound Xbad.card via changeLevel_mul_injective + GoldbachQuasiRh.qmx
  let ℓ : ℕ := ⌊Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ)⌋₊
  have h2P0_gt : Real.exp (L ^ (ε / 8)) < ((2 * P0 : ℕ) : ℝ) := by push_cast; linarith
  have h2P0_le : ((2 * P0 : ℕ) : ℝ) ≤ 2 * Real.exp (L ^ (1 / 2 - ε / 8)) := by push_cast; linarith
  have hlog2P0_ge : L ^ (ε / 8) ≤ Real.log ((2 * P0 : ℕ) : ℝ) := by
    calc L ^ (ε / 8) = Real.log (Real.exp (L ^ (ε / 8))) := (Real.log_exp _).symm
      _ ≤ Real.log ((2 * P0 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) h2P0_gt.le
  have hlog2P0_pos : 0 < Real.log ((2 * P0 : ℕ) : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hlog2P0_ge
  have hlog2P0_le : Real.log ((2 * P0 : ℕ) : ℝ) ≤ 2 * L ^ (1 / 2 - ε / 8) := by
    have h1 : Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log 2 + L ^ (1 / 2 - ε / 8) := by
      calc Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log (2 * Real.exp (L ^ (1 / 2 - ε / 8))) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * P0)) h2P0_le
        _ = Real.log 2 + L ^ (1 / 2 - ε / 8) := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    have h2 : (1 : ℝ) ≤ L ^ (1 / 2 - ε / 8) := Real.one_le_rpow hL1 (by linarith)
    have h3 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    linarith
  have hlog_qh_ge : L / 2 ≤ Real.log ((q * h : ℕ) : ℝ) := by
    have hle : Real.exp (L / 2) ≤ ((q * h : ℕ) : ℝ) := by
      have : (h : ℝ) ≤ ((q * h : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left h hq1
      exact hh_lo.trans this
    calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ((q * h : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) hle
  have hlog_qh_le : Real.log ((q * h : ℕ) : ℝ) ≤ 2 * L := by
    have hle : ((q * h : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
      have h1 : ((q * h : ℕ) : ℝ) ≤ (h : ℝ) * (h : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hq_le_h hh_posR.le
      have h2 : (h : ℝ) * (h : ℝ) ≤ Real.exp L * Real.exp L := mul_le_mul hh_hi hh_hi hh_posR.le (Real.exp_nonneg _)
      rw [← Real.exp_add, show L + L = 2 * L by ring] at h2
      exact h1.trans h2
    calc Real.log ((q * h : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * L)) := Real.log_le_log hqh_pos hle
      _ = 2 * L := Real.log_exp _
  have hℓ_ge1 : 1 ≤ ℓ := by
    dsimp only [ℓ]
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hlog2P0_pos]
    have hsqrt : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hsq : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
      have h16 : (4 : ℝ) ^ (2 : ℕ) ≤ L := by linarith
      have h := Real.rpow_le_rpow (by positivity) h16 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
    rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 2 * L ^ (1 - ε / 8) := by
    have h1 : (ℓ : ℝ) ≤ Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) hlog2P0_pos.le)
    have h2 : Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) ≤ (2 * L) / L ^ (ε / 8) :=
      div_le_div₀ (by linarith) hlog_qh_le (Real.rpow_pos_of_pos hLpos _) hlog2P0_ge
    have h3 : (2 * L) / L ^ (ε / 8) = 2 * L ^ (1 - ε / 8) := by
      rw [show (2 * L) / L ^ (ε / 8) = 2 * (L ^ (1 : ℝ) / L ^ (ε / 8)) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_sub hLpos]
    exact h1.trans (h2.trans_eq h3)
  have h2P0_pow_le : (2 * P0) ^ ℓ ≤ q * h := by
    have hlog : (ℓ : ℝ) * Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log ((q * h : ℕ) : ℝ) :=
      (le_div_iff₀ hlog2P0_pos).mp (Nat.floor_le (div_nonneg (by linarith) hlog2P0_pos.le))
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hqh_pos, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at hexp
    exact_mod_cast hexp
  have h2P0_succ_ge : ((q * h : ℕ) : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) ^ (ℓ + 1) := by
    have hfl := Nat.lt_floor_add_one (Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ))
    have hlog : Real.log ((q * h : ℕ) : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * Real.log ((2 * P0 : ℕ) : ℝ) := by
      have hfl' : Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) < (ℓ : ℝ) + 1 := hfl
      rw [Nat.cast_add, Nat.cast_one]
      exact ((div_lt_iff₀ hlog2P0_pos).mp hfl').le
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hqh_pos, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at hexp
    exact hexp
  have hXbad_card : (Xbad.card : ℝ) ≤ (h : ℝ) ^ (σ / 1000 : ℝ) := by
    let Xbig := (univ : Finset (DirichletCharacter ℂ (q * h))).filter fun χ' =>
      L ^ (-A₁) < ‖GoldbachQuasiRh.q2l S_P (fun _ => 1) (q * h) χ' (τ + ξ')‖
    have hcard_le_big : Xbad.card ≤ Xbig.card := by
      refine Finset.card_le_card_of_injOn (fun χ => χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd)
        (fun χ hχ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2⟩)
        (fun χ₁ _ χ₂ _ heq => changeLevel_mul_injective hQ_dvd (ψ.changeLevel hq_dvd) heq)
    have hqmx := GoldbachQuasiRh.qmx (S_P := S_P) (v := fun _ => 1) (P := P0) (Q := q * h) (ℓ := ℓ)
      hP0_ge2 hℓ_ge1 h2P0_pow_le hS (fun _ _ => by norm_num) (τ + ξ') (Real.rpow_pos_of_pos hLpos (-A₁))
    have hXbig_le : (Xbig.card : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ := by
      have htot : ((q * h).totient : ℝ) ≤ ((q * h : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (q * h)
      have hfac_le : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
      have hP0_pow : ((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) ≤ (P0 : ℝ) ^ ℓ := by
        rw [div_le_iff₀ (by positivity)]
        calc ((q * h : ℕ) : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) ^ (ℓ + 1) := h2P0_succ_ge
          _ = ((2 * P0 : ℕ) : ℝ) * ((2 * (P0 : ℝ)) ^ ℓ) := by rw [pow_succ']; push_cast; ring
          _ = (P0 : ℝ) ^ ℓ * (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by rw [mul_pow]; ring
      have hden_pos : 0 < (L ^ (-A₁)) ^ (2 * ℓ) * (P0 : ℝ) ^ ℓ := by positivity
      have hden_pos2 : 0 < (L ^ (-A₁)) ^ (2 * ℓ) * (((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ)) := by
        positivity
      calc (Xbig.card : ℝ)
          ≤ ((q * h).totient : ℝ) * (ℓ.factorial : ℝ) / ((L ^ (-A₁)) ^ (2 * ℓ) * (P0 : ℝ) ^ ℓ) := hqmx
        _ ≤ ((q * h : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ /
              ((L ^ (-A₁)) ^ (2 * ℓ) * (((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ))) :=
            div_le_div₀ (by positivity) (mul_le_mul htot hfac_le (by positivity) (by positivity))
              hden_pos2 (mul_le_mul_of_nonneg_left hP0_pow (by positivity))
        _ = ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ := by
            rw [div_pow, mul_pow, pow_mul]
            field_simp [hqh_pos.ne', (show (L ^ (-A₁)) ^ 2 ≠ 0 by positivity)]
    have hexp_bound : ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ ≤ Real.exp (L * σ / 2000) := by
      have hlogL_le : Real.log L ≤ (16 / ε) * L ^ (ε / 16) := by
        have h1 : Real.log (L ^ (ε / 16)) ≤ L ^ (ε / 16) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (ε / 16))]
        rw [Real.log_rpow hLpos] at h1
        have h2 : 0 < ε / 16 := by linarith
        have := (le_div_iff₀' h2).mpr h1
        rwa [div_eq_mul_inv, show (ε / 16)⁻¹ = 16 / ε by field_simp [hε0.ne'], mul_comm] at this
      have hbase_le : 2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2 ≤ Real.exp ((2 * A₁ + 4) * Real.log L) := by
        have hinv : ((L ^ (-A₁)) ^ 2)⁻¹ = L ^ (2 * A₁) := by
          rw [← Real.rpow_natCast (L ^ (-A₁)), ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]
          congr 1; push_cast; ring
        have h4L : 2 * (ℓ : ℝ) ≤ L ^ (4 : ℝ) := by
          have h1 : (ℓ : ℝ) ≤ 2 * L := hℓ_le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith) |>.trans_eq (Real.rpow_one L)) (by norm_num))
          have hL4_eq : L ^ (4 : ℝ) = L * L * L * L := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          have hL2 : 4 * L ≤ L * L := by nlinarith only [hL10000]
          have hL3 : L * L ≤ L * L * L := le_mul_of_one_le_right (by positivity) hL1
          have hL4 : L * L * L ≤ L * L * L * L := le_mul_of_one_le_right (by positivity) hL1
          rw [hL4_eq]; linarith
        calc 2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2
            = (2 * (ℓ : ℝ)) * L ^ (2 * A₁) := by rw [div_eq_mul_inv, hinv]
          _ ≤ L ^ (4 : ℝ) * L ^ (2 * A₁) := mul_le_mul_of_nonneg_right h4L (by positivity)
          _ = L ^ (2 * A₁ + 4) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          _ = Real.exp ((2 * A₁ + 4) * Real.log L) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
      have hpow_le : (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := by
        calc (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ
            ≤ (Real.exp ((2 * A₁ + 4) * Real.log L)) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase_le ℓ
          _ = Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := (Real.exp_nat_mul _ ℓ).symm
      have h2P0_exp : ((2 * P0 : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
        have := Real.exp_le_exp.mpr hlog2P0_le
        rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at this
      have hexp_sum : 2 * L ^ (1 / 2 - ε / 8) + (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤ L * σ / 2000 := by
        have hpart1 : 2 * L ^ (1 / 2 - ε / 8) ≤ L * σ / 4000 := by
          have h1 : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have h2 : (8000 : ℝ) ≤ σ * L ^ (1 / 2 : ℝ) := by
            have h16 : (8000 : ℝ) ≤ (10 ^ 6 : ℝ) := by norm_num
            have h3 : (10 ^ 6 : ℝ) ≤ σ * L ^ (1 / 2 : ℝ) :=
              hL_eps16.trans' (by nlinarith only [hA1, hε0, hε1, show (16 : ℝ) ≤ 16 / ε by rw [le_div_iff₀ hε0]; linarith])
                |>.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hσ.le)
            linarith
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
          rw [← mul_assoc, mul_right_comm _ σ, ← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
          linarith
        have hpart2 : (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤ L * σ / 4000 := by
          have hprod : (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤
              (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := by
            have ha : (2 * A₁ + 4) * Real.log L ≤ ((2 * A₁ + 4) * (16 / ε)) * L ^ (ε / 16) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogL_le (by linarith)
            calc (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)
                ≤ (2 * L ^ (1 - ε / 8)) * (((2 * A₁ + 4) * (16 / ε)) * L ^ (ε / 16)) :=
                  mul_le_mul hℓ_le ha (mul_nonneg (by linarith) (Real.log_nonneg hL1)) (by positivity)
              _ = (2 * (2 * A₁ + 4) * (16 / ε)) * (L ^ (1 - ε / 8) * L ^ (ε / 16)) := by ring
              _ = (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := by
                  rw [← Real.rpow_add hLpos]; congr 2; ring
          have hcoef : 2 * (2 * A₁ + 4) * (16 / ε) ≤ (σ / 4000 : ℝ) * L ^ (ε / 16) := by
            have hpos16 : 0 < 16 / ε := by positivity
            nlinarith only [hL_eps16, hA1, hpos16]
          calc (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)
              ≤ (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := hprod
            _ ≤ ((σ / 4000 : ℝ) * L ^ (ε / 16)) * L ^ (1 - ε / 16) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (σ / 4000 : ℝ) * (L ^ (ε / 16) * L ^ (1 - ε / 16)) := by ring
            _ = L * σ / 4000 := by
                rw [← Real.rpow_add hLpos, show ε / 16 + (1 - ε / 16) = 1 by ring, Real.rpow_one]; ring
        linarith
      calc ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ
          ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) * Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) :=
            mul_le_mul h2P0_exp hpow_le (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (2 * L ^ (1 / 2 - ε / 8) + (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (L * σ / 2000) := Real.exp_le_exp.mpr hexp_sum
    have hexp_h1000 : Real.exp (L * σ / 2000) ≤ (h : ℝ) ^ (σ / 1000 : ℝ) := by
      have : Real.exp (L * σ / 2000) = (Real.exp (L / 2)) ^ (σ / 1000 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_lo (by positivity)
    exact (Nat.cast_le.mpr hcard_le_big).trans (hXbig_le.trans (hexp_bound.trans hexp_h1000))
  -- Step 2: Apply hqhj and show 2 * C_HM * Xbad.card * Q^{1/10000} * (2*N')^{3/4+1/10000} / N' ≤ 1
  have hhm := hqhj Q N' hN'1 Xbad β' (L ^ C_beta) (by positivity) hβ_bd τ
  refine hhm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _))
  have hq0a : GoldbachQuasiRh.q0a (1 / 2) + σ / 10000 = 3 / 4 + σ / 10000 := by
    unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq0a]
  have hN'_posR : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'1
  have hQ_pow : (Q : ℝ) ^ (σ / 10000 : ℝ) ≤ L ^ A0 * (h : ℝ) ^ (σ / 10000 : ℝ) := by
    have hQ_le2 : (Q : ℝ) ≤ L ^ A0 * (h : ℝ) := by
      refine hQ_le_qh.trans ?_; rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hq_le hh_posR.le
    calc (Q : ℝ) ^ (σ / 10000 : ℝ)
        ≤ (L ^ A0 * (h : ℝ)) ^ (σ / 10000 : ℝ) := Real.rpow_le_rpow (by positivity) hQ_le2 (by positivity)
      _ = (L ^ A0) ^ (σ / 10000 : ℝ) * (h : ℝ) ^ (σ / 10000 : ℝ) := Real.mul_rpow (by positivity) hh_posR.le
      _ ≤ (L ^ A0) ^ (1 : ℝ) * (h : ℝ) ^ (σ / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hL1 (by linarith)) (by linarith only [hσ, hσ1])) (by positivity)
      _ = L ^ A0 * (h : ℝ) ^ (σ / 10000 : ℝ) := by rw [Real.rpow_one]
  have hN'_fac : ((2 * N' : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ) ≤
      2 * (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hN'_posR.le]
    have h2p : (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hσ1])
        _ = 2 := Real.rpow_one 2
    have hdiv : (N' : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ) = (N' : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N' : ℝ)]
      rw [← Real.rpow_sub hN'_posR]; congr 1; ring
    have hneg : (N' : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000) ≤ (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000) := by
      calc (N' : ℝ) ^ (-(1 / 4 : ℝ) + σ / 10000)
          ≤ ((h : ℝ) ^ (σ / 100 : ℝ)) ^ (-(1 / 4 : ℝ) + σ / 10000) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hN'_ge (by linarith only [hσ, hσ1])
        _ = (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000) := by
            rw [← Real.rpow_mul hh_posR.le]; congr 1; ring
    calc (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) * (N' : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ)
        = (2 : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) * ((N' : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ)) := by ring
      _ ≤ 2 * (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000) := by
          rw [hdiv]; exact mul_le_mul h2p hneg (by positivity) (by norm_num)
  have hh_dec : (h : ℝ) ^ (σ / 1000 : ℝ) * (h : ℝ) ^ (σ / 10000 : ℝ) *
      (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000) ≤ Real.exp (-(L * σ / 4000)) := by
    rw [← Real.rpow_add hh_posR, ← Real.rpow_add hh_posR]
    have h1 : (h : ℝ) ^ (σ / 1000 + σ / 10000 + (-(σ / 400 : ℝ) + σ ^ 2 / 1000000)) ≤
        (h : ℝ) ^ (-(σ / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by nlinarith only [hσ, hσ1])
    have h2 : (h : ℝ) ^ (-(σ / 2000 : ℝ)) ≤ (Real.exp (L / 2)) ^ (-(σ / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hh_lo (by linarith only [hσ, hσ1])
    rw [← Real.exp_mul] at h2
    have h3 : (L / 2) * (-(σ / 2000 : ℝ)) = -(L * σ / 4000) := by ring
    rw [h3] at h2
    exact h1.trans h2
  calc 2 * C_HM * (Xbad.card : ℝ) * (Q : ℝ) ^ (σ / 10000 : ℝ) *
        ((2 * N' : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ)
      = 2 * C_HM * (Xbad.card : ℝ) * (Q : ℝ) ^ (σ / 10000 : ℝ) *
        (((2 * N' : ℕ) : ℝ) ^ (3 / 4 + σ / 10000 : ℝ) / (N' : ℝ)) := by ring
    _ ≤ 2 * C_HM * (h : ℝ) ^ (σ / 1000 : ℝ) * (L ^ A0 * (h : ℝ) ^ (σ / 10000 : ℝ)) *
        (2 * (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000)) := by gcongr
    _ = (4 * C_HM * L ^ A0) *
        ((h : ℝ) ^ (σ / 1000 : ℝ) * (h : ℝ) ^ (σ / 10000 : ℝ) * (h : ℝ) ^ (-(σ / 400 : ℝ) + σ ^ 2 / 1000000)) := by ring
    _ ≤ (16 * C_HM * L ^ (A0 + 2)) * Real.exp (-(L * σ / 4000)) := by
        have hle : 4 * C_HM * L ^ A0 ≤ 16 * C_HM * L ^ (A0 + 2) := by
          have ha := Real.rpow_le_rpow_of_exponent_le hL1 (show A0 ≤ A0 + 2 by linarith)
          nlinarith only [hCHM, ha, Real.rpow_pos_of_pos hLpos A0]
        exact mul_le_mul hle hh_dec (by positivity) (by positivity)
    _ ≤ Real.exp (L * σ / 4000) * Real.exp (-(L * σ / 4000)) :=
        mul_le_mul_of_nonneg_right hL4 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

set_option maxHeartbeats 2000000 in
lemma single_dyadic_pointwise_bound {k : ℕ} (hk : 1 ≤ k) (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hV0_lo : (1 / 8 : ℝ) ≤ P.V ⟨0, hk⟩)
    {q h Q M N' Z : ℕ} [NeZero q] [NeZero h] [NeZero Q]
    (hM : 1 ≤ M) (hN' : 1 ≤ N') (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h)
    (hcop : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime (q * h))
    (hcop_m : ∀ m ∈ Ioc M (2 * M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime Q)
    {β' : ℕ → ℂ} {L C_beta A0 A₁ : ℝ} (hL10000 : 10000 ≤ L) (hA0 : 1 ≤ A0) (_hCb : 0 ≤ C_beta) (_hA1 : 1 ≤ A₁)
    (hβ_bd : ∀ n' ∈ Ioc N' (2 * N'), ‖β' n'‖ ≤ L ^ C_beta)
    (hβ_cop : ∀ n' ∈ Ioc N' (2 * N'), β' n' ≠ 0 → n'.Coprime Q)
    (hMN'_le : ((M * N' : ℕ) : ℝ) ≤ 2 * (h : ℝ))
    (hMN'_Q : ((M * N' : ℕ) : ℝ) / (Q : ℝ) ≤ 2)
    (hlog_4MN' : 1 + Real.log ((4 * (M * N') : ℕ) : ℝ) ≤ 2 * L)
    (_hQ_le : (Q : ℝ) ≤ L ^ A0 * (h : ℝ))
    (hlog_Q : Real.log (Q : ℝ) ≤ 2 * L)
    (hQ_ge_h : (h : ℝ) ≤ (Q : ℝ))
    {dyadP' : Finset ℕ} (hdyad_ge1 : ∀ P0 ∈ dyadP', 1 ≤ P0) (hdyad_card : (dyadP'.card : ℝ) ≤ 2 * L)
    (hcover : ∀ p ∈ P.pool ⟨0, hk⟩, ∃ P0 ∈ dyadP', P0 ≤ p ∧ p < 2 * P0)
    (hdyad_disj : ∀ P1 ∈ dyadP', ∀ P2 ∈ dyadP', P1 ≠ P2 →
      Disjoint ((P.pool ⟨0, hk⟩).filter (fun p => P1 ≤ p ∧ p < 2 * P1))
        ((P.pool ⟨0, hk⟩).filter (fun p => P2 ≤ p ∧ p < 2 * P2)))
    (hq_le : (q : ℝ) ≤ L ^ A0) (j : ℤ) (j_arc : ℤ) {ω ξ α₀ : ℝ}
    (hω : |ω| ≤ 2 * L ^ A0) (hα₀ : |α₀| ≤ 2 * |ξ - ω|)
    {k_τ : ℕ} (hkτ : 2 ≤ k_τ) {C_τ2 C_τk : ℝ} (hCτ2 : 0 ≤ C_τ2) (hCτk : 0 ≤ C_τk)
    (hqg3_2 : ∀ α τ : ℝ, ‖GoldbachMod8a.q3g α τ‖ ≤ C_τ2 * (1 + |α|) ^ 2 * (1 + |τ|) ^ (-(2 : ℝ)))
    (hqg3_k : ∀ α τ : ℝ, ‖GoldbachMod8a.q3g α τ‖ ≤ C_τk * (1 + |α|) ^ k_τ * (1 + |τ|) ^ (-(k_τ : ℝ)))
    (hbulk_hyp : |ξ| ≤ L ^ 2 → ∀ τ ∈ Set.Icc (-(L ^ (A0 + 4))) (L ^ (A0 + 4)),
      (∀ χ : DirichletCharacter ℂ Q, ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ L ^ (-A₁)) ∧
      (∀ (ψ : DirichletCharacter ℂ q) (P0 : ℕ), P0 ∈ dyadP' → ∀ ξ' : ℝ,
        let Xbad := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
          L ^ (-A₁) < ‖GoldbachQuasiRh.q2l ((P.pool ⟨0, hk⟩).filter (fun p => P0 ≤ p ∧ p < 2 * P0))
            (fun _ => 1) (q * h) (χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd) (τ + ξ')‖
        ∑ χ ∈ Xbad, ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤ (L ^ C_beta) ^ 2 * (1 + 1))) :
    let V := ∏ i : Fin k, P.V i
    let Y := (2 : ℝ) ^ j
    (∑ r'' ∈ (range Q).filter (fun r'' => r''.Coprime Q),
        ‖G_dyad P h Q M N' Z j q j_arc ω α₀ β' r''‖ ^ 2) ≤
      if |ξ| ≤ L ^ 2 then
        (h : ℝ) * V ^ 2 * Y ^ 2 *
          (10 ^ 20 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁) +
           10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ)))
      else
        (h : ℝ) * V ^ 2 * Y ^ 2 *
          (10 ^ 8 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 2 * C_beta + 3) * (1 + |ξ|) ^ 4) := by
  intro V Y
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLA0 : 1 ≤ L ^ A0 := Real.one_le_rpow hL1 (by linarith)
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
  have hMN'_pos : (0 : ℝ) < ((M * N' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hN')
  have hcop_b_Q : ∀ b ∈ prodSet P, b.Coprime Q := fun b hb =>
    (prodSet_mem_props P hcop hb).2.coprime_dvd_right hQ_dvd
  have hchar_int := single_dyadic_char_integral P hV_eq (q := q) hM hN' j j_arc ω α₀ (by positivity : 0 ≤ L ^ C_beta)
    hβ_bd hcop_b_Q hcop_m hβ_cop
  -- Common Parseval upper bound E_orth ≤ 288 * L^{2 C_beta + 3} / (M * N')
  set E_orth : ℝ := (4 * (L ^ C_beta) ^ 2 / ((M * N' : ℕ) : ℝ)) *
    (4 * ((M * N' : ℕ) : ℝ) / (Q : ℝ) + 1) * (1 + Real.log ((4 * (M * N') : ℕ) : ℝ)) ^ 3
  have hE_orth_le : E_orth ≤ 288 * (L ^ C_beta) ^ 2 * L ^ 3 / ((M * N' : ℕ) : ℝ) := by
    have h9 : 4 * ((M * N' : ℕ) : ℝ) / (Q : ℝ) + 1 ≤ 9 := by rw [mul_div_assoc]; linarith [hMN'_Q]
    have hlog3 : (1 + Real.log ((4 * (M * N') : ℕ) : ℝ)) ^ 3 ≤ (2 * L) ^ 3 :=
      pow_le_pow_left₀ (by have : 0 ≤ Real.log ((4 * (M * N') : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := Nat.mul_pos hM hN'; omega : 1 ≤ 4 * (M * N'))); linarith)
        hlog_4MN' 3
    have hnn1 : 0 ≤ 4 * (L ^ C_beta) ^ 2 / ((M * N' : ℕ) : ℝ) := by positivity
    calc E_orth ≤ (4 * (L ^ C_beta) ^ 2 / ((M * N' : ℕ) : ℝ)) * 9 * (2 * L) ^ 3 := by
          dsimp only [E_orth]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h9 hnn1) hlog3 (by positivity) (by positivity)
      _ = 288 * (L ^ C_beta) ^ 2 * L ^ 3 / ((M * N' : ℕ) : ℝ) := by ring
  have hE_orth_nn : 0 ≤ E_orth := by
    have : 0 ≤ Real.log ((4 * (M * N') : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := Nat.mul_pos hM hN'; omega : 1 ≤ 4 * (M * N')))
    dsimp only [E_orth]; positivity
  -- L^1 bound on q3g α₀ via qg3 2 and q7l
  obtain ⟨h2int, h2val⟩ := GoldbachQuasiRh.q7l (B0 := 1) (j := 2) zero_lt_one le_rfl
  have hpow2 : ∀ τ : ℝ, (1 + |τ|) ^ (-(2 : ℝ)) = ((1 + |τ|) ^ 2)⁻¹ := fun τ => by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2int' : Integrable (fun τ : ℝ => (1 + |τ|) ^ (-(2 : ℝ))) volume := by
    simp_rw [hpow2]; simpa [div_one] using h2int
  have h2val' : ∫ τ : ℝ, (1 + |τ|) ^ (-(2 : ℝ)) = 2 := by
    simp_rw [hpow2]; have h := h2val; norm_num at h; simpa [div_one] using h
  have hq3g_L1 : ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ ≤ 2 * (C_τ2 + 1) * (1 + |α₀|) ^ 2 := by
    calc ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖
        ≤ ∫ τ : ℝ, (C_τ2 * (1 + |α₀|) ^ 2) * (1 + |τ|) ^ (-(2 : ℝ)) :=
          integral_mono (integrable_q3g α₀).norm (h2int'.const_mul _) (fun τ => hqg3_2 α₀ τ)
      _ = (C_τ2 * (1 + |α₀|) ^ 2) * 2 := by rw [MeasureTheory.integral_const_mul, h2val']
      _ ≤ 2 * (C_τ2 + 1) * (1 + |α₀|) ^ 2 := by nlinarith only [sq_nonneg (1 + |α₀|)]
  -- Pointwise Parseval bound on the character mean for ANY τ
  have hpt_par : ∀ τ : ℝ,
      (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
        ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
      16 * E_orth := fun τ => by
    have h1 : ∑ χ : DirichletCharacter ℂ Q,
        ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤
        16 * ∑ χ : DirichletCharacter ℂ Q,
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine sum_le_sum fun χ _ => ?_
      have hA4 : ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 ≤ 16 := by
        have h4 := Anorm_le_four P hV_eq j q j_arc ω Q χ τ
        nlinarith [norm_nonneg (Anorm P V j q j_arc ω Q χ τ)]
      exact mul_le_mul_of_nonneg_right hA4 (sq_nonneg _)
    calc (Q.totient : ℝ)⁻¹ * ∑ χ, _
        ≤ (Q.totient : ℝ)⁻¹ * (16 * ∑ χ, ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * ((Q.totient : ℝ)⁻¹ * ∑ χ, ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) := by ring
      _ ≤ 16 * E_orth := mul_le_mul_of_nonneg_left (parseval_q2w_q30 hM hN' (by positivity) hβ_bd τ) (by norm_num)
  have hMN'_sq_Eorth : (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth ≤
      576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3) := by
    have hLcb2 : (L ^ C_beta) ^ 2 * L ^ 3 = L ^ (2 * C_beta + 3) := by
      rw [← Real.rpow_natCast (L ^ C_beta), ← Real.rpow_mul hLpos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast L 3, ← Real.rpow_add hLpos]
      congr 1; push_cast; ring
    calc (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth
        ≤ (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * (288 * (L ^ C_beta) ^ 2 * L ^ 3 / ((M * N' : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hE_orth_le (sq_nonneg _)
      _ = 288 * ((M * N' : ℕ) : ℝ) * V ^ 2 * Y ^ 2 * ((L ^ C_beta) ^ 2 * L ^ 3) := by
          have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          have hN'_ne : (N' : ℝ) ≠ 0 := by exact_mod_cast (by omega : N' ≠ 0)
          push_cast; field_simp [hM_ne, hN'_ne]
      _ ≤ 288 * (2 * (h : ℝ)) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3) := by
          rw [hLcb2]; gcongr
      _ = 576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3) := by ring
  split_ifs with hξ
  · -- Case |ξ| ≤ L^2: split τ at B_τ = L^{A0 + 4}
    set B_τ : ℝ := L ^ (A0 + 4)
    have hB_τ_pos : 0 < B_τ := Real.rpow_pos_of_pos hLpos _
    have h1α₀ : 1 + |α₀| ≤ 7 * L ^ (A0 + 2) := by
      have habs : |ξ - ω| ≤ L ^ 2 + 2 * L ^ A0 := (abs_sub ξ ω).trans (add_le_add hξ hω)
      have h1 : L ^ 2 ≤ L ^ (A0 + 2) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast L 2]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h2 : L ^ A0 ≤ L ^ (A0 + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h3 : 1 ≤ L ^ (A0 + 2) := Real.one_le_rpow hL1 (by linarith)
      linarith
    have hq3g_L1_le : ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ ≤ 98 * (C_τ2 + 1) * L ^ (2 * A0 + 4) := by
      have hsq : (1 + |α₀|) ^ 2 ≤ 49 * L ^ (2 * A0 + 4) := by
        calc (1 + |α₀|) ^ 2 ≤ (7 * L ^ (A0 + 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1α₀ 2
          _ = 49 * (L ^ (A0 + 2)) ^ 2 := by ring
          _ = 49 * L ^ (2 * A0 + 4) := by
              rw [← Real.rpow_natCast (L ^ (A0 + 2)), ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
      exact hq3g_L1.trans (by nlinarith only [hsq, hCτ2])
    -- Bulk bound on |τ| ≤ B_τ
    set E_bulk : ℝ := (64 * (q : ℝ) ^ 2 * (dyadP'.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2) *
      ((L ^ (-A₁)) ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 * (1 + 1))
    have hbulk_pt : ∀ τ ∈ Set.Icc (-B_τ) B_τ,
        (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
          ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
            ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤ E_bulk := fun τ hτ => by
      obtain ⟨hMsup, hHM⟩ := hbulk_hyp hξ τ hτ
      exact bulk_char_mean_bound hk P hV_eq hV0_lo hM hN' hQ_dvd hq_dvd hcop hdyad_ge1 hcover hdyad_disj
        (by positivity) (Real.rpow_pos_of_pos hLpos (-A₁)) (by positivity) zero_le_one hβ_bd j j_arc ω τ hMsup hHM
    have hMN'_sq_Ebulk : (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_bulk ≤
        10 ^ 15 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (4 * A0 + 2 * C_beta + 5 - 2 * A₁) := by
      have h1ω : 1 + |ω| ≤ 3 * L ^ A0 := by linarith
      have hpref : 64 * (q : ℝ) ^ 2 * (dyadP'.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2 ≤
          (64 * 4 * (36060 : ℝ) ^ 2) * L ^ (4 * A0 + 2) := by
        have hq2 : (q : ℝ) ^ 2 ≤ (L ^ A0) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2
        have hd2 : (dyadP'.card : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdyad_card 2
        have hω2 : (12020 * (1 + |ω|)) ^ 2 ≤ (36060 * L ^ A0) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hpow : (L ^ A0) ^ 2 * L ^ 2 * (L ^ A0) ^ 2 = L ^ (4 * A0 + 2) := by
          rw [← Real.rpow_natCast (L ^ A0), ← Real.rpow_mul hLpos.le, ← Real.rpow_natCast L 2,
            ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        calc 64 * (q : ℝ) ^ 2 * (dyadP'.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2
            ≤ 64 * (L ^ A0) ^ 2 * (2 * L) ^ 2 * (36060 * L ^ A0) ^ 2 := by gcongr
          _ = (64 * 4 * (36060 : ℝ) ^ 2) * ((L ^ A0) ^ 2 * L ^ 2 * (L ^ A0) ^ 2) := by ring
          _ = (64 * 4 * (36060 : ℝ) ^ 2) * L ^ (4 * A0 + 2) := by rw [hpow]
      have hphi_inv : (Q.totient : ℝ)⁻¹ ≤ 6 * L / (h : ℝ) := by
        have hql2 := GoldbachQuasiRh.ql2 hQpos
        have hden_pos : 0 < 2 * Real.log (Q : ℝ) + 2 := by
          have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQpos); linarith
        have hphi_ge : (h : ℝ) / (6 * L) ≤ (Q.totient : ℝ) := by
          calc (h : ℝ) / (6 * L) ≤ (Q : ℝ) / (6 * L) := div_le_div_of_nonneg_right hQ_ge_h (by positivity)
            _ ≤ (Q : ℝ) / (2 * Real.log (Q : ℝ) + 2) := div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
            _ ≤ (Q.totient : ℝ) := hql2
        calc (Q.totient : ℝ)⁻¹ ≤ ((h : ℝ) / (6 * L))⁻¹ := inv_anti₀ (by positivity) hphi_ge
          _ = 6 * L / (h : ℝ) := by rw [inv_div]
      have hterm_in : (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
            ((L ^ (-A₁)) ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 * (1 + 1)) ≤
          630 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) := by
        have hLA1_sq : (L ^ (-A₁)) ^ 2 = L ^ (-2 * A₁) := by
          rw [← Real.rpow_natCast (L ^ (-A₁)), ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        have hp1 : (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * ((L ^ (-A₁)) ^ 2 * E_orth) ≤
            576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) := by
          calc _ = (L ^ (-A₁)) ^ 2 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth) := by ring
            _ ≤ L ^ (-2 * A₁) * (576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3)) := by
                rw [hLA1_sq]; exact mul_le_mul_of_nonneg_left hMN'_sq_Eorth (by positivity)
            _ = 576 * (h : ℝ) * V ^ 2 * Y ^ 2 * (L ^ (-2 * A₁) * L ^ (2 * C_beta + 3)) := by ring
            _ = 576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) := by
                rw [← Real.rpow_add hLpos]; congr 2; ring
        have hp2 : (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
              ((Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 * (1 + 1)) ≤
            48 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) := by
          have hMN2 : ((M : ℝ) * (N' : ℝ)) ^ 2 ≤ 4 * (h : ℝ) ^ 2 := by
            have h1 : (M : ℝ) * (N' : ℝ) ≤ 2 * (h : ℝ) := by simpa [Nat.cast_mul] using hMN'_le
            calc ((M : ℝ) * (N' : ℝ)) ^ 2 ≤ (2 * (h : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
              _ = 4 * (h : ℝ) ^ 2 := by ring
          have hL_pow : L * L ^ (-2 * A₁) * (L ^ C_beta) ^ 2 ≤ L ^ (2 * C_beta + 3 - 2 * A₁) := by
            have h1 : L * L ^ (-2 * A₁) = L ^ (1 + -2 * A₁) := by
              conv_lhs => arg 1; rw [← Real.rpow_one L]
              exact (Real.rpow_add hLpos 1 (-2 * A₁)).symm
            rw [h1, ← Real.rpow_natCast (L ^ C_beta), ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
          calc (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * ((Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 * (1 + 1))
              = 2 * V ^ 2 * Y ^ 2 * ((M : ℝ) * (N' : ℝ)) ^ 2 * (Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 := by ring
            _ ≤ 2 * V ^ 2 * Y ^ 2 * (4 * (h : ℝ) ^ 2) * (6 * L / (h : ℝ)) * L ^ (-2 * A₁) * (L ^ C_beta) ^ 2 := by
                rw [hLA1_sq]; gcongr
            _ = 48 * (h : ℝ) * V ^ 2 * Y ^ 2 * (L * L ^ (-2 * A₁) * (L ^ C_beta) ^ 2) := by
                field_simp [hh_pos.ne']; ring
            _ ≤ 48 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) :=
                mul_le_mul_of_nonneg_left hL_pow (by positivity)
        have hXnn : 0 ≤ (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁) := by positivity
        rw [mul_add]; linarith
      calc (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_bulk
          = (64 * (q : ℝ) ^ 2 * (dyadP'.card : ℝ) ^ 2 * (12020 * (1 + |ω|)) ^ 2) *
            ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
              ((L ^ (-A₁)) ^ 2 * E_orth + (Q.totient : ℝ)⁻¹ * (L ^ (-A₁)) ^ 2 * (L ^ C_beta) ^ 2 * (1 + 1))) := by
            dsimp only [E_bulk]; ring
        _ ≤ ((64 * 4 * (36060 : ℝ) ^ 2) * L ^ (4 * A0 + 2)) *
            (630 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3 - 2 * A₁)) :=
            mul_le_mul hpref hterm_in (by positivity) (by positivity)
        _ = (64 * 4 * (36060 : ℝ) ^ 2 * 630) * (h : ℝ) * V ^ 2 * Y ^ 2 *
            (L ^ (4 * A0 + 2) * L ^ (2 * C_beta + 3 - 2 * A₁)) := by ring
        _ ≤ 10 ^ 15 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (4 * A0 + 2 * C_beta + 5 - 2 * A₁) := by
            rw [← Real.rpow_add hLpos, show 4 * A0 + 2 + (2 * C_beta + 3 - 2 * A₁) = 4 * A0 + 2 * C_beta + 5 - 2 * A₁ by ring]
            have hnum : (64 * 4 * (36060 : ℝ) ^ 2 * 630) ≤ 10 ^ 15 := by norm_num
            gcongr
    -- Split the τ-integral into Icc (-B_τ) B_τ (bulk) and (Icc (-B_τ) B_τ)ᶜ (tail)
    let fτ (τ : ℝ) : ℝ := ‖GoldbachMod8a.q3g α₀ τ‖ *
      ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
        ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2)
    have hfτ_cont : Continuous fτ := by
      dsimp only [fτ]
      refine (continuous_q3g α₀).norm.mul (continuous_const.mul (cont_finset_sum _ fun χ _ => ?_))
      have hcp_nat : ∀ (n : ℕ), 0 < n → Continuous (fun τ : ℝ => (n : ℂ) ^ ((τ : ℂ) * I)) := fun n hn => by
        have : (fun τ : ℝ => (n : ℂ) ^ ((τ : ℂ) * I)) =
            fun τ : ℝ => Complex.exp (Complex.log (n : ℂ) * ((τ : ℂ) * I)) := by
          funext τ; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne') _
        rw [this]
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))
      have hA_cont : Continuous (fun τ : ℝ => Anorm P V j q j_arc ω Q χ τ) := by
        unfold Anorm
        refine continuous_const.mul (cont_finset_sum _ fun b _ => ?_)
        by_cases hjv : GoldbachVaughan.jv j b = 0
        · simp only [hjv, Complex.ofReal_zero, zero_mul]; exact continuous_const
        · exact continuous_const.mul (hcp_nat b (GoldbachVaughan.q0v hjv).1)
      have hM_cont : Continuous (fun τ : ℝ => GoldbachQuasiRh.q2w M h Z 0 Q χ τ) := by
        have hfun : (fun τ : ℝ => GoldbachQuasiRh.q2w M h Z 0 Q χ τ) =
            fun τ : ℝ => (M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M),
              ((χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0)) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
                (m : ℂ) ^ ((τ : ℂ) * I) := by
          funext τ; unfold GoldbachQuasiRh.q2w; simp only [add_zero]
        rw [hfun]
        refine continuous_const.mul (cont_finset_sum _ fun m hm => ?_)
        have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
        exact continuous_const.mul (hcp_nat m hm0)
      have hN_cont : Continuous (fun τ : ℝ => GoldbachQuasiRh.q30 N' β' Q χ τ) := by
        unfold GoldbachQuasiRh.q30
        refine continuous_const.mul (cont_finset_sum _ fun n' hn' => ?_)
        have hn0 : 0 < n' := by have := (mem_Ioc.mp hn').1; omega
        exact continuous_const.mul (hcp_nat n' hn0)
      exact (hA_cont.norm.pow 2).mul ((hM_cont.mul hN_cont).norm.pow 2)
    have hfτ_int : Integrable fτ volume := by
      refine ((integrable_q3g α₀).norm.const_mul (16 * E_orth)).mono' hfτ_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ => ?_)
      rw [Real.norm_of_nonneg (by dsimp only [fτ]; positivity)]
      exact (mul_le_mul_of_nonneg_left (hpt_par τ) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hsplit_τ : ∫ τ : ℝ, fτ τ =
        (∫ τ in Set.Icc (-B_τ) B_τ, fτ τ) + ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, fτ τ := by
      rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl hfτ_int.integrableOn hfτ_int.integrableOn,
        Set.union_compl_self, setIntegral_univ]
    have hbulk_int : ∫ τ in Set.Icc (-B_τ) B_τ, fτ τ ≤ (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * E_bulk := by
      calc ∫ τ in Set.Icc (-B_τ) B_τ, fτ τ
          ≤ ∫ τ in Set.Icc (-B_τ) B_τ, ‖GoldbachMod8a.q3g α₀ τ‖ * E_bulk :=
            setIntegral_mono_on hfτ_int.integrableOn ((integrable_q3g α₀).norm.mul_const E_bulk).integrableOn
              measurableSet_Icc fun τ hτ => mul_le_mul_of_nonneg_left (hbulk_pt τ hτ) (norm_nonneg _)
        _ ≤ ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ * E_bulk :=
            setIntegral_le_integral ((integrable_q3g α₀).norm.mul_const E_bulk)
              (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (by dsimp only [E_bulk]; positivity))
        _ = (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * E_bulk := MeasureTheory.integral_mul_const _ _
    have htail_int : ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, fτ τ ≤
        (16 * E_orth) * ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖ := by
      calc ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, fτ τ
          ≤ ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, (16 * E_orth) * ‖GoldbachMod8a.q3g α₀ τ‖ :=
            setIntegral_mono_on hfτ_int.integrableOn ((integrable_q3g α₀).norm.const_mul (16 * E_orth)).integrableOn
              measurableSet_Icc.compl fun τ _ =>
                (mul_le_mul_of_nonneg_left (hpt_par τ) (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ = (16 * E_orth) * ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖ :=
            MeasureTheory.integral_const_mul _ _
    have htail_q3g : ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖ ≤
        2 * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (2 * A0 + 8 - 2 * (k_τ : ℝ)) := by
      have h1 := integral_q3g_tail_bound hkτ hCτk hqg3_k α₀ hB_τ_pos.le
      have hpow1 : (1 + |α₀|) ^ k_τ ≤ (7 : ℝ) ^ k_τ * L ^ ((k_τ : ℝ) * (A0 + 2)) := by
        calc (1 + |α₀|) ^ k_τ ≤ (7 * L ^ (A0 + 2)) ^ k_τ := pow_le_pow_left₀ (by positivity) h1α₀ k_τ
          _ = (7 : ℝ) ^ k_τ * (L ^ (A0 + 2)) ^ k_τ := mul_pow _ _ _
          _ = (7 : ℝ) ^ k_τ * L ^ ((k_τ : ℝ) * (A0 + 2)) := by
              rw [← Real.rpow_natCast (L ^ (A0 + 2)), ← Real.rpow_mul hLpos.le]; congr 2; ring
      have hpow2 : (1 + B_τ) ^ (2 - (k_τ : ℝ)) ≤ L ^ ((2 - (k_τ : ℝ)) * (A0 + 4)) := by
        have hexp_np : 2 - (k_τ : ℝ) ≤ 0 := by
          have : (2 : ℝ) ≤ (k_τ : ℝ) := by exact_mod_cast (by omega : 2 ≤ k_τ)
          linarith
        calc (1 + B_τ) ^ (2 - (k_τ : ℝ)) ≤ B_τ ^ (2 - (k_τ : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hB_τ_pos (by linarith) hexp_np
          _ = L ^ ((2 - (k_τ : ℝ)) * (A0 + 4)) := by
              dsimp only [B_τ]; rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      refine h1.trans ?_
      calc 2 * C_τk * (1 + |α₀|) ^ k_τ * (1 + B_τ) ^ (2 - (k_τ : ℝ))
          ≤ 2 * (C_τk + 1) * ((7 : ℝ) ^ k_τ * L ^ ((k_τ : ℝ) * (A0 + 2))) * L ^ ((2 - (k_τ : ℝ)) * (A0 + 4)) := by
            gcongr; linarith
        _ = 2 * (C_τk + 1) * (7 : ℝ) ^ k_τ * (L ^ ((k_τ : ℝ) * (A0 + 2)) * L ^ ((2 - (k_τ : ℝ)) * (A0 + 4))) := by ring
        _ = 2 * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (2 * A0 + 8 - 2 * (k_τ : ℝ)) := by
            rw [← Real.rpow_add hLpos]; congr 2; ring
    have hpiece_bulk :
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_bulk) ≤
        (h : ℝ) * V ^ 2 * Y ^ 2 * (10 ^ 20 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)) := by
      have hsq : (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 ≤ 98 ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 8) := by
        calc (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2
            ≤ (98 * (C_τ2 + 1) * L ^ (2 * A0 + 4)) ^ 2 :=
              pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hq3g_L1_le 2
          _ = 98 ^ 2 * (C_τ2 + 1) ^ 2 * (L ^ (2 * A0 + 4)) ^ 2 := by ring
          _ = 98 ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 8) := by
              rw [← Real.rpow_natCast (L ^ (2 * A0 + 4)), ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
      calc (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_bulk)
          ≤ (98 ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 8)) *
              (10 ^ 15 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (4 * A0 + 2 * C_beta + 5 - 2 * A₁)) :=
            mul_le_mul hsq hMN'_sq_Ebulk (by positivity) (by positivity)
        _ = (98 ^ 2 * 10 ^ 15) * (h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 *
              (L ^ (4 * A0 + 8) * L ^ (4 * A0 + 2 * C_beta + 5 - 2 * A₁)) := by ring
        _ ≤ (h : ℝ) * V ^ 2 * Y ^ 2 * (10 ^ 20 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)) := by
            rw [← Real.rpow_add hLpos,
              show 4 * A0 + 8 + (4 * A0 + 2 * C_beta + 5 - 2 * A₁) = 8 * A0 + 2 * C_beta + 13 - 2 * A₁ by ring]
            have hnum : (98 ^ 2 * 10 ^ 15 : ℝ) ≤ 10 ^ 20 := by norm_num
            calc (98 ^ 2 * 10 ^ 15) * (h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)
                = (98 ^ 2 * 10 ^ 15) * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)) := by ring
              _ ≤ 10 ^ 20 * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (8 * A0 + 2 * C_beta + 13 - 2 * A₁)) :=
                  mul_le_mul_of_nonneg_right hnum (by positivity)
              _ = _ := by ring
    have hpiece_tail :
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (16 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth)) *
          (∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖) ≤
        (h : ℝ) * V ^ 2 * Y ^ 2 *
          (10 ^ 8 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ))) := by
      calc (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (16 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth)) *
              (∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖)
          ≤ (98 * (C_τ2 + 1) * L ^ (2 * A0 + 4)) * (16 * (576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3))) *
              (2 * (C_τk + 1) * (7 : ℝ) ^ k_τ * L ^ (2 * A0 + 8 - 2 * (k_τ : ℝ))) := by
            have h1 := mul_le_mul hq3g_L1_le
              (mul_le_mul_of_nonneg_left hMN'_sq_Eorth (by norm_num : (0 : ℝ) ≤ 16))
              (by positivity) (by positivity)
            exact mul_le_mul h1 htail_q3g (integral_nonneg fun _ => norm_nonneg _) (by positivity)
        _ = (98 * 16 * 576 * 2) * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ *
              (L ^ (2 * A0 + 4) * L ^ (2 * C_beta + 3) * L ^ (2 * A0 + 8 - 2 * (k_τ : ℝ)))) := by ring
        _ ≤ 10 ^ 8 * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) * (C_τk + 1) * (7 : ℝ) ^ k_τ *
              L ^ (4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ))) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
              show 2 * A0 + 4 + (2 * C_beta + 3) + (2 * A0 + 8 - 2 * (k_τ : ℝ)) = 4 * A0 + 2 * C_beta + 15 - 2 * (k_τ : ℝ) by ring]
            have hnum : (98 * 16 * 576 * 2 : ℝ) ≤ 10 ^ 8 := by norm_num
            exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = _ := by ring
    refine hchar_int.trans ?_
    change (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * (∫ τ : ℝ, fτ τ) ≤ _
    rw [hsplit_τ]
    have hcomb : (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
          ((∫ τ in Set.Icc (-B_τ) B_τ, fτ τ) + ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, fτ τ) ≤
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_bulk) +
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (16 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth)) *
          (∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖) := by
      set A_int : ℝ := ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖
      set B_fac : ℝ := (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2
      set C_tail : ℝ := ∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, ‖GoldbachMod8a.q3g α₀ τ‖
      have hsum_le : (∫ τ in Set.Icc (-B_τ) B_τ, fτ τ) + (∫ τ in (Set.Icc (-B_τ) B_τ)ᶜ, fτ τ) ≤
          A_int * E_bulk + 16 * E_orth * C_tail := add_le_add hbulk_int htail_int
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ A_int * B_fac by positivity)
      exact hmul.trans_eq (by ring)
    linarith [hcomb, hpiece_bulk, hpiece_tail]
  · -- Case |ξ| > L^2: pure Parseval bound
    have h1α₀ : 1 + |α₀| ≤ 6 * L ^ A0 * (1 + |ξ|) := by
      have habs : |ξ - ω| ≤ |ξ| + 2 * L ^ A0 := (abs_sub ξ ω).trans (add_le_add le_rfl hω)
      nlinarith only [hα₀, habs, hLA0, abs_nonneg ξ]
    have hq3g_sq : (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 ≤
        5184 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0) * (1 + |ξ|) ^ 4 := by
      have h1 : ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ ≤ 72 * (C_τ2 + 1) * (L ^ A0) ^ 2 * (1 + |ξ|) ^ 2 := by
        have hsq : (1 + |α₀|) ^ 2 ≤ 36 * (L ^ A0) ^ 2 * (1 + |ξ|) ^ 2 := by
          calc (1 + |α₀|) ^ 2 ≤ (6 * L ^ A0 * (1 + |ξ|)) ^ 2 := pow_le_pow_left₀ (by positivity) h1α₀ 2
            _ = 36 * (L ^ A0) ^ 2 * (1 + |ξ|) ^ 2 := by ring
        exact hq3g_L1.trans (by nlinarith only [hsq, hCτ2])
      have hpow4 : ((L ^ A0) ^ 2) ^ 2 = L ^ (4 * A0) := by
        rw [← pow_mul, ← Real.rpow_natCast (L ^ A0), ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      calc (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2
          ≤ (72 * (C_τ2 + 1) * (L ^ A0) ^ 2 * (1 + |ξ|) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h1 2
        _ = 5184 * (C_τ2 + 1) ^ 2 * ((L ^ A0) ^ 2) ^ 2 * (1 + |ξ|) ^ 4 := by ring
        _ = 5184 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0) * (1 + |ξ|) ^ 4 := by rw [hpow4]
    have hint_le :
        ∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖ *
          ((Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
            ‖Anorm P V j q j_arc ω Q χ τ‖ ^ 2 *
              ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ * GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2) ≤
        (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (16 * E_orth) := by
      rw [← MeasureTheory.integral_mul_const]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        ((integrable_q3g α₀).norm.mul_const (16 * E_orth))
        (Filter.Eventually.of_forall fun τ => mul_le_mul_of_nonneg_left (hpt_par τ) (norm_nonneg _))
    refine hchar_int.trans ?_
    calc (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * _
        ≤ (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 *
            ((∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) * (16 * E_orth)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (∫ τ : ℝ, ‖GoldbachMod8a.q3g α₀ τ‖) ^ 2 * (16 * ((Y * V * (M : ℝ) * (N' : ℝ)) ^ 2 * E_orth)) := by ring
      _ ≤ (5184 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0) * (1 + |ξ|) ^ 4) *
            (16 * (576 * (h : ℝ) * V ^ 2 * Y ^ 2 * L ^ (2 * C_beta + 3))) :=
          mul_le_mul hq3g_sq (mul_le_mul_of_nonneg_left hMN'_sq_Eorth (by norm_num)) (by positivity) (by positivity)
      _ = (5184 * 16 * 576) * (h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 *
            (L ^ (4 * A0) * L ^ (2 * C_beta + 3)) * (1 + |ξ|) ^ 4 := by ring
      _ ≤ (h : ℝ) * V ^ 2 * Y ^ 2 * (10 ^ 8 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 2 * C_beta + 3) * (1 + |ξ|) ^ 4) := by
          rw [← Real.rpow_add hLpos]
          have hnum : (5184 * 16 * 576 : ℝ) ≤ 10 ^ 8 := by norm_num
          calc (5184 * 16 * 576) * (h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + (2 * C_beta + 3)) * (1 + |ξ|) ^ 4
              = (5184 * 16 * 576) * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 2 * C_beta + 3) * (1 + |ξ|) ^ 4) := by
                rw [show 4 * A0 + (2 * C_beta + 3) = 4 * A0 + 2 * C_beta + 3 by ring]; ring
            _ ≤ 10 ^ 8 * ((h : ℝ) * V ^ 2 * Y ^ 2 * (C_τ2 + 1) ^ 2 * L ^ (4 * A0 + 2 * C_beta + 3) * (1 + |ξ|) ^ 4) :=
                mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = _ := by ring

end ReflectedWindow.Major
