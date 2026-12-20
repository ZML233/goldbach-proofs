import Mathlib
import Conjectures.BenGreen.U4Quadratic
import Conjectures.BenGreen.U4Transfer
import Conjectures.BenGreen.U4Stability
import Conjectures.BenGreen.U4Integration

namespace Conjectures.BenGreen.U4Cubic.OuterRegimes

open scoped BigOperators Classical

noncomputable section

def c0Const : ℝ := 1 / (32 * (512 : ℝ) ^ 2)

lemma c0Const_pos : 0 < c0Const := by
  unfold c0Const
  positivity

lemma one_le_log_prime {p : ℕ} (hp : 5 ≤ p) : (1 : ℝ) ≤ Real.log (p : ℝ) := by
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp : Real.exp 1 ≤ (p : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  calc
    Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by positivity) h2
    _ = 1 := Real.log_exp 1

lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpos : 0 < Real.exp (2 * u) := Real.exp_pos (2 * u)
  rw [show (-2 * u : ℝ) = -(2 * u) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hlin : 2 * u + 1 ≤ Real.exp (2 * u) := Real.add_one_le_exp (2 * u)
  have h1u : 0 ≤ 1 - u := by linarith
  have hmul : (1 - u) * (2 * u + 1) ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left hlin h1u
  have hquad : 1 ≤ (1 - u) * (2 * u + 1) := by
    nlinarith
  linarith

/-- Regime 1: near delta = 1 (x <= c0Const), directly from U4Stability (j = 3). -/
theorem u4_cubic_near_one :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    ∀ f : V → ℂ, (∀ y, ‖f y‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
    let x := Real.log (1 / δ)
    let L := Real.log p
    x ≤ c0Const →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      Real.exp (-(32 * (512 : ℝ) ^ 2 * x * L * min (1 + x) L)) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ y : V, f y * ZMod.stdAddChar (-(MvPolynomial.eval y ψ))‖ := by
  intro p _ hp n V f hf δ hδ0 hδ1 D hU4 x L hx
  obtain ⟨ψ, hdeg, hstab⟩ :=
    Conjectures.BenGreen.U4Stability p hp 3 (by omega) (by omega) n f hf δ hδ0 hδ1 hU4
  refine ⟨ψ, hdeg, le_trans ?_ hstab⟩
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [one_div, Real.log_inv]
    have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
    linarith
  have hδ_eq : δ = Real.exp (-x) := by
    dsimp only [x]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hpow : δ ^ (16 : ℕ) = Real.exp (-16 * x) := by
    rw [hδ_eq, ← Real.exp_nat_mul]
    congr 1
    ring
  have h1_sub : 1 - δ ^ (16 : ℕ) ≤ 16 * x := by
    rw [hpow]
    have h := Real.add_one_le_exp (-16 * x)
    linarith
  have hpow_le1 : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1
  set u : ℝ := (512 : ℝ) ^ (3 - 1) * (1 - δ ^ (2 ^ (3 + 1) : ℕ)) with hu_def
  have h512 : (512 : ℝ) ^ (3 - 1) = (512 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2pow : (2 ^ (3 + 1) : ℕ) = 16 := by norm_num
  have hu0 : 0 ≤ u := by
    rw [hu_def, h2pow]
    have : 0 ≤ 1 - δ ^ (16 : ℕ) := by linarith
    positivity
  have hu_le : u ≤ 16 * (512 : ℝ) ^ 2 * x := by
    rw [hu_def, h512, h2pow]
    nlinarith
  have hu_half : u ≤ 1 / 2 := by
    have hc : 16 * (512 : ℝ) ^ 2 * c0Const = 1 / 2 := by
      unfold c0Const
      ring
    nlinarith
  have hexp_u : Real.exp (-2 * u) ≤ 1 - u := exp_neg_two_mul_le_one_sub hu0 hu_half
  have hL1 : 1 ≤ L := one_le_log_prime hp
  have hmin1 : 1 ≤ min (1 + x) L := le_min (by linarith) hL1
  have hLmin : 1 ≤ L * min (1 + x) L := by nlinarith
  have harg : -(32 * (512 : ℝ) ^ 2 * x * L * min (1 + x) L) ≤ -2 * u := by
    have h2u : 2 * u ≤ 32 * (512 : ℝ) ^ 2 * x := by linarith
    have hmul : 32 * (512 : ℝ) ^ 2 * x ≤ 32 * (512 : ℝ) ^ 2 * x * (L * min (1 + x) L) := by
      have hnn : 0 ≤ 32 * (512 : ℝ) ^ 2 * x := by positivity
      nlinarith
    linarith
  exact le_trans (Real.exp_le_exp.mpr harg) hexp_u

/-- Regime 2: large x (L <= x), directly from U4Quadratic + U4Transfer. -/
theorem u4_cubic_large_x :
    ∃ K_lg : ℝ, 0 < K_lg ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    ∀ f : V → ℂ, (∀ y, ‖f y‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
    let x := Real.log (1 / δ)
    let L := Real.log p
    L ≤ x →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      Real.exp (-(K_lg * x * L * min (1 + x) L)) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ y : V, f y * ZMod.stdAddChar (-(MvPolynomial.eval y ψ))‖ := by
  obtain ⟨Kq, hKq_pos, hQuad⟩ := Conjectures.BenGreen.U4Quadratic
  obtain ⟨Kt, hKt_pos, hTrans⟩ := Conjectures.BenGreen.U4Transfer
  set Kq' : ℝ := max Kq 1 with hKq'_def
  have hKq'_ge1 : 1 ≤ Kq' := le_max_right Kq 1
  have hKq_le : Kq ≤ Kq' := le_max_left Kq 1
  have hKq'_pos : 0 < Kq' := by linarith
  refine ⟨3 * Kt * Kq' ^ 2, by positivity, ?_⟩
  intro p _ hp n V f hf δ hδ0 hδ1 D hU4 x L hLx
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hL1 : 1 ≤ L := one_le_log_prime hp
  have hLpos : 0 < L := by linarith
  set A : ℝ := Kq' * L with hA_def
  have hA1 : 1 ≤ A := by nlinarith
  have hApos : 0 < A := by linarith
  set c : ℝ := Real.exp (-(A * Real.log 2)) with hc_def
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    rw [hc_def, Real.exp_le_one_iff]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hQuadAC : ∀ (m : ℕ),
      let Vm := Fin m → ZMod p
      ∀ (g : Vm → ℂ), (∀ y, ‖g y‖ ≤ 1) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      let D2 := fun h : Fin (2 + 1) → Vm => (List.ofFn h).foldr (fun u g' x => g' x * star (g' (x + u))) g
      η ^ (2 ^ (2 + 1) : ℕ) ≤
        ((((p : ℂ) ^ m) ^ (2 + 2 : ℕ))⁻¹ * ∑ x : Vm, ∑ h : Fin (2 + 1) → Vm, D2 h x).re →
      ∃ ψ : MvPolynomial (Fin m) (ZMod p), ψ.totalDegree ≤ 2 ∧
        c * η ^ A ≤ ‖((p : ℂ) ^ m)⁻¹ * ∑ y : Vm, g y * ZMod.stdAddChar (-(MvPolynomial.eval y ψ))‖ := by
    intro m Vm g hg η hη0 hη1 D2 hU3
    obtain ⟨ψ, hdeg, hcorr⟩ := hQuad p hp m g hg η hη0 hη1 hU3
    refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
    have hη2_pos : 0 < η / 2 := by positivity
    have hη2_le1 : η / 2 ≤ 1 := by linarith
    have hexp_le : Kq * L ≤ A := by
      rw [hA_def]
      exact mul_le_mul_of_nonneg_right hKq_le hLpos.le
    have hstep1 : (η / 2) ^ A ≤ (η / 2) ^ (Kq * L) :=
      Real.rpow_le_rpow_of_exponent_ge hη2_pos hη2_le1 hexp_le
    have hstep2 : c * η ^ A = (η / 2) ^ A := by
      rw [div_eq_mul_inv, Real.mul_rpow hη0.le (by positivity), mul_comm]
      congr 1
      rw [hc_def, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2⁻¹), Real.log_inv]
      congr 1
      ring
    rw [hstep2]
    exact hstep1
  obtain ⟨ψ, hdeg, hcorr⟩ := hTrans p hp A c hA1 hc0 hc1 hQuadAC n f hf δ hδ0 hδ1 hU4
  refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
  have hlogc : Real.log (1 / c) = A * Real.log 2 := by
    rw [one_div, Real.log_inv, hc_def, Real.log_exp, neg_neg]
  have hlogc_div : Real.log (1 / c) / L = Kq' * Real.log 2 := by
    rw [hlogc, hA_def]
    field_simp [hLpos.ne']
  have hδ_rpow : δ ^ (Kt * A ^ 2) = Real.exp (-(Kt * A ^ 2 * x)) := by
    rw [Real.rpow_def_of_pos hδ0]
    congr 1
    have hx_eq : Real.log δ = -x := by
      dsimp only [x]
      rw [one_div, Real.log_inv, neg_neg]
    rw [hx_eq]
    ring
  have hp_rpow : (p : ℝ) ^ (-(Kt * (A ^ 2 + A * (Real.log (1 / c) / L)))) =
      Real.exp (-(Kt * (A ^ 2 + A * (Kq' * Real.log 2)) * L)) := by
    rw [Real.rpow_def_of_pos hp_pos, hlogc_div]
    congr 1
    dsimp only [L]
    ring
  rw [hp_rpow, hδ_rpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmin : min (1 + x) L = L := min_eq_right (by linarith)
  rw [hmin]
  have hlog2_le : Real.log 2 ≤ 1 := log_two_le_one
  have hterm1 : A ^ 2 * L ≤ Kq' ^ 2 * x * L ^ 2 := by
    rw [hA_def]
    have : L ^ 3 ≤ x * L ^ 2 := by nlinarith
    nlinarith [sq_nonneg Kq']
  have hterm2 : A * (Kq' * Real.log 2) * L ≤ Kq' ^ 2 * x * L ^ 2 := by
    rw [hA_def]
    have h1 : Real.log 2 * L ^ 2 ≤ 1 * L ^ 2 := by nlinarith [sq_nonneg L]
    have h2 : L ^ 2 ≤ x * L ^ 2 := by nlinarith [sq_nonneg L]
    nlinarith [sq_nonneg Kq']
  have hterm3 : A ^ 2 * x = Kq' ^ 2 * x * L ^ 2 := by
    rw [hA_def]
    ring
  have hsum :
      Kt * (A ^ 2 + A * (Kq' * Real.log 2)) * L + Kt * A ^ 2 * x ≤
        3 * Kt * Kq' ^ 2 * x * L * L := by
    have h_inner :
        (A ^ 2 + A * (Kq' * Real.log 2)) * L + A ^ 2 * x ≤ 3 * Kq' ^ 2 * x * L ^ 2 := by
      linarith
    have := mul_le_mul_of_nonneg_left h_inner hKt_pos.le
    linarith
  linarith

/-- Glue: converts a middle-range bound p^(-C * l^2) into the full U4Cubic theorem across all regimes. -/
theorem u4_cubic_of_middle_exp
    (C_mid : ℝ) (hC_pos : 0 < C_mid)
    (hMid :
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ n : ℕ,
      let V := Fin n → ZMod p
      ∀ f : V → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
      δ ^ (2 ^ (3 + 1) : ℕ) ≤
        ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
      let x := Real.log (1 / δ)
      let l := x + Real.log 2
      c0Const ≤ x → x < Real.log p →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
        (p : ℝ) ^ (-(C_mid * l ^ 2)) ≤
          ‖((p : ℂ) ^ n)⁻¹ * ∑ y : V, f y * ZMod.stdAddChar (-(MvPolynomial.eval y ψ))‖) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ) ^ n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
    let x := Real.log (1 / δ)
    let L := Real.log p
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      Real.exp (-(K * x * L * min (1 + x) L)) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ := by
  obtain ⟨K_lg, hK_lg_pos, hLarge⟩ := u4_cubic_large_x
  set K_near : ℝ := 32 * (512 : ℝ) ^ 2
  set K_mid_eff : ℝ := 2 * C_mid * (1 + Real.log 2 / c0Const)
  have hK_near_pos : 0 < K_near := by positivity
  have hK_mid_pos : 0 < K_mid_eff := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc0 : 0 < c0Const := c0Const_pos
    positivity
  set K : ℝ := max (max K_near K_lg) K_mid_eff
  have hK_pos : 0 < K := lt_of_lt_of_le hK_mid_pos (le_max_right _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro p _ hp n V N f hf δ hδ0 hδ1 D hU4 x L
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hδ0.le hδ1]
  have hL1 : 1 ≤ L := one_le_log_prime hp
  have hmin_nn : 0 ≤ min (1 + x) L := le_min (by linarith) (by linarith)
  have hprod_nn : 0 ≤ x * L * min (1 + x) L := by positivity
  by_cases h1 : x ≤ c0Const
  · obtain ⟨ψ, hdeg, hcorr⟩ := u4_cubic_near_one p hp n f hf δ hδ0 hδ1 hU4 h1
    refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
    apply Real.exp_le_exp.mpr
    have hKge : K_near ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    nlinarith
  · by_cases h2 : L ≤ x
    · obtain ⟨ψ, hdeg, hcorr⟩ := hLarge p hp n f hf δ hδ0 hδ1 hU4 h2
      refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
      apply Real.exp_le_exp.mpr
      have hKge : K_lg ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      nlinarith
    · push_neg at h1 h2
      obtain ⟨ψ, hdeg, hcorr⟩ := hMid p hp n f hf δ hδ0 hδ1 hU4 h1.le h2
      refine ⟨ψ, hdeg, le_trans ?_ hcorr⟩
      rw [Real.rpow_def_of_pos hp_pos]
      apply Real.exp_le_exp.mpr
      set l : ℝ := x + Real.log 2
      have hc0_pos : 0 < c0Const := c0Const_pos
      have hl_x : l ≤ (1 + Real.log 2 / c0Const) * x := by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hratio : Real.log 2 ≤ (Real.log 2 / c0Const) * x := by
          have : 1 ≤ x / c0Const := (one_le_div hc0_pos).mpr h1.le
          have := mul_le_mul_of_nonneg_left this hlog2_nn
          calc
            Real.log 2 = Real.log 2 * 1 := (mul_one _).symm
            _ ≤ Real.log 2 * (x / c0Const) := this
            _ = (Real.log 2 / c0Const) * x := by ring
        dsimp only [l]
        linarith
      have hl_min : l ≤ 2 * min (1 + x) L := by
        have hlog2_le : Real.log 2 ≤ 1 := log_two_le_one
        have hle1 : l ≤ 2 * (1 + x) := by dsimp only [l]; linarith
        have hle2 : l ≤ 2 * L := by dsimp only [l]; linarith
        have hmin_eq : 2 * min (1 + x) L = min (2 * (1 + x)) (2 * L) := by
          rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hmin_eq]
        exact le_min hle1 hle2
      have hl0 : 0 ≤ l := by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [l]
        linarith
      have hl_sq : l ^ 2 ≤ 2 * (1 + Real.log 2 / c0Const) * (x * min (1 + x) L) := by
        have hmul := mul_le_mul hl_x hl_min hl0 (by positivity)
        nlinarith
      have hKge : K_mid_eff ≤ K := le_max_right _ _
      have hstep : C_mid * l ^ 2 * L ≤ K_mid_eff * x * L * min (1 + x) L := by
        have := mul_le_mul_of_nonneg_left hl_sq hC_pos.le
        have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ L)
        dsimp only [K_mid_eff]
        linarith
      have hstep2 : K_mid_eff * x * L * min (1 + x) L ≤ K * x * L * min (1 + x) L := by
        have := mul_le_mul_of_nonneg_right hKge hprod_nn
        linarith
      dsimp only [L] at hstep hstep2 ⊢
      linarith

end

end Conjectures.BenGreen.U4Cubic.OuterRegimes
