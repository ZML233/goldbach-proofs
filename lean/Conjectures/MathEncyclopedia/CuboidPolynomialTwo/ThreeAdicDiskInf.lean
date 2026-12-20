import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicChabauty

/-!
# Shared 3-Adic Helpers and Infinite-Disk Exclusion for Curve C

This module provides reusable formal power-series inversion (formalInvSeries),
Step-2 rational-to-ChartUQ lifting (step2_ChartW_to_ChartUQ), ideal helpers,
and proves C_inf_disk: under RankLeOneOnFZ, every rational point on C is 3-adically integral.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

/-! ### Section 1: Formal Power-Series Inversion and Shared Helpers -/

lemma pointIdeal_ne_bot (z y : ℚ) :
    (pointIdeal z y : Ideal (CoordRing fCurve)) ≠ ⊥ := by
  rw [pointIdeal_eq_mumfordIdeal]
  exact mumfordIdeal_ne_bot (Polynomial.X_sub_C_ne_zero z)

lemma ideal_mul_ne_bot {I J : Ideal (CoordRing fCurve)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I * J ≠ ⊥ := by
  have hx : ∃ x ∈ I, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI (le_antisymm (fun x hx => Ideal.mem_bot.mpr (hall x hx)) bot_le)
  have hy : ∃ y ∈ J, y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hJ (le_antisymm (fun y hy => Ideal.mem_bot.mpr (hall y hy)) bot_le)
  obtain ⟨x, hxI, hx0⟩ := hx
  obtain ⟨y, hyJ, hy0⟩ := hy
  intro hbot
  have hmem : x * y ∈ (⊥ : Ideal (CoordRing fCurve)) := by
    rw [← hbot]; exact Ideal.mul_mem_mul hxI hyJ
  exact mul_ne_zero hx0 hy0 (Ideal.mem_bot.mp hmem)

lemma pointIdeal_mul_conj {z y : ℚ} (hon : OnCurveC z y) (hy : y ≠ 0) :
    (pointIdeal z y : Ideal (CoordRing fCurve)) * pointIdeal z (-y) =
      Ideal.span {CoordRing.ofPoly (Polynomial.X - Polynomial.C z)} := by
  rw [pointIdeal_eq_mumfordIdeal, pointIdeal_eq_mumfordIdeal, map_neg]
  have hdvd : (Polynomial.X - Polynomial.C z) ∣ fCurve - (Polynomial.C y) ^ 2 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, eval_fCurve,
      Polynomial.eval_pow, Polynomial.eval_C, ← hon, sub_self]
  have hcop : (0 : Polynomial ℚ) * (Polynomial.X - Polynomial.C z) +
      Polynomial.C (1 / (2 * y)) * (2 * Polynomial.C y) = 1 := by
    rw [zero_mul, zero_add, show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl,
      ← map_mul, ← map_mul]
    have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy
    rw [one_div_mul_cancel h2y, map_one]
  exact mumfordIdeal_mul_conj hcop hdvd

private lemma coeff_mul_eq_of_lt {A₁ A₂ B₁ B₂ : PowerSeries Z3} {n : ℕ}
    (hA₁ : PowerSeries.constantCoeff A₁ = 0) (hA₂ : PowerSeries.constantCoeff A₂ = 0)
    (hB₁ : PowerSeries.constantCoeff B₁ = 0) (hB₂ : PowerSeries.constantCoeff B₂ = 0)
    (h1 : ∀ j < n, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂)
    (h2 : ∀ j < n, PowerSeries.coeff j B₁ = PowerSeries.coeff j B₂) :
    PowerSeries.coeff n (A₁ * B₁) = PowerSeries.coeff n (A₂ * B₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : p.1 = 0
  · simp only [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA₁, hA₂, zero_mul]
  · by_cases hp2 : p.2 = 0
    · simp only [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hB₁, hB₂, mul_zero]
    · rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma coeff_pow_eq_of_le_lt {A B : PowerSeries Z3} {n : ℕ}
    (hlt : ∀ j < n, PowerSeries.coeff j A = PowerSeries.coeff j B) :
    ∀ k : ℕ, ∀ m < n, PowerSeries.coeff m (A ^ k) = PowerSeries.coeff m (B ^ k) := by
  intro k
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), hlt p.2 (by omega)]

private lemma coeff_pow_eq_of_lt {A B : PowerSeries Z3} {n : ℕ}
    (hA0 : PowerSeries.constantCoeff A = 0) (hB0 : PowerSeries.constantCoeff B = 0)
    (hlt : ∀ j < n, PowerSeries.coeff j A = PowerSeries.coeff j B)
    {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff n (A ^ k) = PowerSeries.coeff n (B ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : PowerSeries.constantCoeff (A ^ (m + 1)) = 0 := by
    rw [map_pow, hA0, zero_pow (by omega)]
  have h2 : PowerSeries.constantCoeff (B ^ (m + 1)) = 0 := by
    rw [map_pow, hB0, zero_pow (by omega)]
  rw [show 2 + m = (m + 1) + 1 by omega, pow_succ, pow_succ]
  exact coeff_mul_eq_of_lt h1 h2 hA0 hB0 (coeff_pow_eq_of_le_lt hlt (m + 1)) hlt

/-- Recursive coefficients of the unique formal power series `S` with `S(0) = 0` solving
    `c1 S + c2 S^2 + c3 S^3 + c4 S^4 + c5 S^5 = X^2` when `c1 ∈ ℤ_[3]ˣ`. -/
noncomputable def formalInvCoeff (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) : ℕ → Z3 :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    if m = 0 then 0
    else
      let prev : PowerSeries Z3 := PowerSeries.mk fun k => if hk : k < m then ih k hk else 0
      let rhs : PowerSeries Z3 := (PowerSeries.X ^ 2 : PowerSeries Z3) -
        (PowerSeries.C c2 * prev ^ 2 + PowerSeries.C c3 * prev ^ 3 +
         PowerSeries.C c4 * prev ^ 4 + PowerSeries.C c5 * prev ^ 5)
      invUnitZ3 hc1 * PowerSeries.coeff m rhs

/-- Formal inverse power series `S ∈ ℤ_[3][[X]]` with `S(0) = 0` solving
    `c1 S + c2 S^2 + c3 S^3 + c4 S^4 + c5 S^5 = X^2`. -/
noncomputable def formalInvSeries (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) :
    PowerSeries Z3 :=
  PowerSeries.mk (formalInvCoeff c1 c2 c3 c4 c5 hc1)

lemma constantCoeff_formalInvSeries (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) :
    PowerSeries.constantCoeff (formalInvSeries c1 c2 c3 c4 c5 hc1) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalInvSeries, PowerSeries.coeff_mk]
  unfold formalInvCoeff
  rw [WellFounded.fix_eq]
  simp

lemma formalInvSeries_eq (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) :
    PowerSeries.C c1 * formalInvSeries c1 c2 c3 c4 c5 hc1 +
      PowerSeries.C c2 * (formalInvSeries c1 c2 c3 c4 c5 hc1) ^ 2 +
      PowerSeries.C c3 * (formalInvSeries c1 c2 c3 c4 c5 hc1) ^ 3 +
      PowerSeries.C c4 * (formalInvSeries c1 c2 c3 c4 c5 hc1) ^ 4 +
      PowerSeries.C c5 * (formalInvSeries c1 c2 c3 c4 c5 hc1) ^ 5 = PowerSeries.X ^ 2 := by
  set S : PowerSeries Z3 := formalInvSeries c1 c2 c3 c4 c5 hc1
  have hS0 : PowerSeries.constantCoeff S = 0 := constantCoeff_formalInvSeries c1 c2 c3 c4 c5 hc1
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst hn
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_pow,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hS0, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      mul_zero, add_zero]
  · set prev : PowerSeries Z3 :=
      PowerSeries.mk fun k => if k < n then formalInvCoeff c1 c2 c3 c4 c5 hc1 k else 0
    have hprev0 : PowerSeries.constantCoeff prev = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [hpos, ↓reduceIte]
      simpa [S, formalInvSeries] using hS0
    have hlt : ∀ j < n, PowerSeries.coeff j S = PowerSeries.coeff j prev := fun j hj => by
      simp [S, formalInvSeries, prev, hj]
    have hp2 : PowerSeries.coeff n (S ^ 2) = PowerSeries.coeff n (prev ^ 2) :=
      coeff_pow_eq_of_lt hS0 hprev0 hlt (by omega)
    have hp3 : PowerSeries.coeff n (S ^ 3) = PowerSeries.coeff n (prev ^ 3) :=
      coeff_pow_eq_of_lt hS0 hprev0 hlt (by omega)
    have hp4 : PowerSeries.coeff n (S ^ 4) = PowerSeries.coeff n (prev ^ 4) :=
      coeff_pow_eq_of_lt hS0 hprev0 hlt (by omega)
    have hp5 : PowerSeries.coeff n (S ^ 5) = PowerSeries.coeff n (prev ^ 5) :=
      coeff_pow_eq_of_lt hS0 hprev0 hlt (by omega)
    have hcn : PowerSeries.coeff n S =
        invUnitZ3 hc1 * PowerSeries.coeff n ((PowerSeries.X ^ 2 : PowerSeries Z3) -
          (PowerSeries.C c2 * prev ^ 2 + PowerSeries.C c3 * prev ^ 3 +
           PowerSeries.C c4 * prev ^ 4 + PowerSeries.C c5 * prev ^ 5)) := by
      rw [show PowerSeries.coeff n S = formalInvCoeff c1 c2 c3 c4 c5 hc1 n by
        simp [S, formalInvSeries]]
      unfold formalInvCoeff
      rw [WellFounded.fix_eq]
      simp only [hn, ↓reduceIte]
      rfl
    have hc1inv : c1 * invUnitZ3 hc1 = 1 := mul_invUnitZ3 hc1
    set rhs_c : Z3 := PowerSeries.coeff n (PowerSeries.X ^ 2 : PowerSeries Z3) -
      (c2 * PowerSeries.coeff n (prev ^ 2) + c3 * PowerSeries.coeff n (prev ^ 3) +
       c4 * PowerSeries.coeff n (prev ^ 4) + c5 * PowerSeries.coeff n (prev ^ 5))
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul] at hcn ⊢
    rw [hcn, hp2, hp3, hp4, hp5, ← mul_assoc, hc1inv, one_mul]
    ring

lemma coeff_formalInvSeries_low (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) :
    PowerSeries.coeff 1 (formalInvSeries c1 c2 c3 c4 c5 hc1) = 0 ∧
    PowerSeries.coeff 2 (formalInvSeries c1 c2 c3 c4 c5 hc1) = invUnitZ3 hc1 ∧
    PowerSeries.coeff 3 (formalInvSeries c1 c2 c3 c4 c5 hc1) = 0 := by
  set S : PowerSeries Z3 := formalInvSeries c1 c2 c3 c4 c5 hc1
  have heq : PowerSeries.C c1 * S + PowerSeries.C c2 * S ^ 2 + PowerSeries.C c3 * S ^ 3 +
      PowerSeries.C c4 * S ^ 4 + PowerSeries.C c5 * S ^ 5 = PowerSeries.X ^ 2 :=
    formalInvSeries_eq c1 c2 c3 c4 c5 hc1
  have hS0 : PowerSeries.constantCoeff S = 0 := constantCoeff_formalInvSeries c1 c2 c3 c4 c5 hc1
  have hc1inv : c1 * invUnitZ3 hc1 = 1 := mul_invUnitZ3 hc1
  have hpow0 : ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff 1 (S ^ k) = 0 := fun k hk => by
    have h := coeff_pow_eq_of_lt (A := S) (B := 0) (n := 1) hS0 (by simp)
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0]) hk
    rw [h, zero_pow (by omega), map_zero]
  have hc1S : PowerSeries.coeff 1 S = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) heq
    simp only [map_add, PowerSeries.coeff_C_mul, hpow0 2 (by omega), hpow0 3 (by omega),
      hpow0 4 (by omega), hpow0 5 (by omega), mul_zero, add_zero, PowerSeries.coeff_X_pow,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at h1
    have h10 : PowerSeries.coeff 1 S * (c1 * invUnitZ3 hc1) = 0 := by
      linear_combination invUnitZ3 hc1 * h1
    rwa [hc1inv, mul_one] at h10
  have hpow2 : ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff 2 (S ^ k) = 0 := fun k hk => by
    have h := coeff_pow_eq_of_lt (A := S) (B := 0) (n := 2) hS0 (by simp)
      (fun j hj => by
        rcases j with _ | j
        · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0]
        · have hj0 : j = 0 := by omega
          subst hj0; simpa using hc1S) hk
    rw [h, zero_pow (by omega), map_zero]
  have hc2S : PowerSeries.coeff 2 S = invUnitZ3 hc1 := by
    have h2 := congrArg (PowerSeries.coeff 2) heq
    simp only [map_add, PowerSeries.coeff_C_mul, hpow2 2 (by omega), hpow2 3 (by omega),
      hpow2 4 (by omega), hpow2 5 (by omega), mul_zero, add_zero, PowerSeries.coeff_X_pow,
      ↓reduceIte] at h2
    linear_combination invUnitZ3 hc1 * h2 - (PowerSeries.coeff 2 S) * hc1inv
  have hpow3 : ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff 3 (S ^ k) = 0 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + m = (m + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = 3 := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 ≤ 1
    · rcases hp2' : p.2 with _ | j
      · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0]
      · have hj0 : j = 0 := by omega
        subst hj0; simp [hc1S]
    · have hp1 : p.1 ≤ 1 := by omega
      have h0 : PowerSeries.coeff p.1 (S ^ (m + 1)) = 0 := by
        have hlt : ∀ j < 2, PowerSeries.coeff j S = PowerSeries.coeff j (0 : PowerSeries Z3) := by
          intro j hj
          rcases j with _ | j
          · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hS0]
          · have hj0 : j = 0 := by omega
            subst hj0; simpa using hc1S
        rw [coeff_pow_eq_of_le_lt hlt (m + 1) p.1 (by omega), zero_pow (by omega), map_zero]
      rw [h0, zero_mul]
  have hc3S : PowerSeries.coeff 3 S = 0 := by
    have h3 := congrArg (PowerSeries.coeff 3) heq
    simp only [map_add, PowerSeries.coeff_C_mul, hpow3 2 (by omega), hpow3 3 (by omega),
      hpow3 4 (by omega), hpow3 5 (by omega), mul_zero, add_zero, PowerSeries.coeff_X_pow,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h3
    have h30 : PowerSeries.coeff 3 S * (c1 * invUnitZ3 hc1) = 0 := by
      linear_combination invUnitZ3 hc1 * h3
    rwa [hc1inv, mul_one] at h30
  exact ⟨hc1S, hc2S, hc3S⟩

lemma deriv_formalInvSeries (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0) :
    let S := formalInvSeries c1 c2 c3 c4 c5 hc1
    (PowerSeries.C c1 + 2 * PowerSeries.C c2 * S + 3 * PowerSeries.C c3 * S ^ 2 +
      4 * PowerSeries.C c4 * S ^ 3 + 5 * PowerSeries.C c5 * S ^ 4) *
      PowerSeries.derivative S = 2 * PowerSeries.X := by
  intro S
  have heq : PowerSeries.C c1 * S + PowerSeries.C c2 * S ^ 2 + PowerSeries.C c3 * S ^ 3 +
      PowerSeries.C c4 * S ^ 4 + PowerSeries.C c5 * S ^ 5 = PowerSeries.X ^ 2 :=
    formalInvSeries_eq c1 c2 c3 c4 c5 hc1
  have h := congrArg PowerSeries.derivative heq
  have hd2 : PowerSeries.derivative (S ^ 2) = 2 * S * PowerSeries.derivative S := by
    rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have hd3 : PowerSeries.derivative (S ^ 3) = 3 * S ^ 2 * PowerSeries.derivative S := by
    rw [pow_succ, Derivation.leibniz, hd2]; simp only [smul_eq_mul]; ring
  have hd4 : PowerSeries.derivative (S ^ 4) = 4 * S ^ 3 * PowerSeries.derivative S := by
    rw [pow_succ, Derivation.leibniz, hd3]; simp only [smul_eq_mul]; ring
  have hd5 : PowerSeries.derivative (S ^ 5) = 5 * S ^ 4 * PowerSeries.derivative S := by
    rw [pow_succ, Derivation.leibniz, hd4]; simp only [smul_eq_mul]; ring
  have hdX2 : PowerSeries.derivative (PowerSeries.X ^ 2 : PowerSeries Z3) = 2 * PowerSeries.X := by
    rw [sq, Derivation.leibniz, PowerSeries.derivative_X]; simp only [smul_eq_mul]; ring
  simp only [map_add, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul,
    mul_zero, add_zero, hd2, hd3, hd4, hd5, hdX2] at h
  linear_combination h

lemma eval3_formalInvSeries_eq (c1 c2 c3 c4 c5 : Z3) (hc1 : PadicInt.toZMod c1 ≠ 0)
    {q x : Z3} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1)
    (heq : c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 = q ^ 2) :
    eval3 (formalInvSeries c1 c2 c3 c4 c5 hc1) q = x := by
  set a := eval3 (formalInvSeries c1 c2 c3 c4 c5 hc1) q
  have ha_lt : ‖a‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, toZMod_eval3 _ hq,
      constantCoeff_formalInvSeries, map_zero]
  have ha_eq : c1 * a + c2 * a ^ 2 + c3 * a ^ 3 + c4 * a ^ 4 + c5 * a ^ 5 = q ^ 2 := by
    have h := congrArg (eval3Hom hq) (formalInvSeries_eq c1 c2 c3 c4 c5 hc1)
    have hC : ∀ r : Z3, eval3Hom hq (PowerSeries.C r) = r := fun r => eval3_C r q
    have hX : eval3Hom hq PowerSeries.X = q := eval3_X q
    have hS : eval3Hom hq (formalInvSeries c1 c2 c3 c4 c5 hc1) = a :=
      (eval3_eq_hom _ hq).symm
    simp only [map_add, map_mul, map_pow, hC, hX, hS] at h
    exact h
  have hfac : (a - x) * (c1 + c2 * (a + x) + c3 * (a ^ 2 + a * x + x ^ 2) +
      c4 * (a ^ 3 + a ^ 2 * x + a * x ^ 2 + x ^ 3) +
      c5 * (a ^ 4 + a ^ 3 * x + a ^ 2 * x ^ 2 + a * x ^ 3 + x ^ 4)) = 0 := by
    linear_combination ha_eq - heq
  have hunit_ne : (c1 + c2 * (a + x) + c3 * (a ^ 2 + a * x + x ^ 2) +
      c4 * (a ^ 3 + a ^ 2 * x + a * x ^ 2 + x ^ 3) +
      c5 * (a ^ 4 + a ^ 3 * x + a ^ 2 * x ^ 2 + a * x ^ 3 + x ^ 4)) ≠ 0 := by
    intro h0
    have hm := congrArg PadicInt.toZMod h0
    have ham : PadicInt.toZMod a = 0 := norm_lt_one_iff_toZMod_eq_zero.mp ha_lt
    have hxm : PadicInt.toZMod x = 0 := norm_lt_one_iff_toZMod_eq_zero.mp hx
    simp only [map_add, map_mul, map_pow, map_zero, ham, hxm, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero] at hm
    exact hc1 hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hunit_ne)

lemma cancel_unit_pow {R : Type*} [CommRing R] {u v a b : R} (k : ℕ)
    (huv : u * v = 1) (h : u ^ k * a = u ^ k * b) : a = b := by
  have hk : v ^ k * u ^ k = 1 := by rw [← mul_pow, mul_comm, huv, one_pow]
  calc a = (v ^ k * u ^ k) * a := by rw [hk, one_mul]
    _ = v ^ k * (u ^ k * a) := by ring
    _ = v ^ k * (u ^ k * b) := by rw [h]
    _ = (v ^ k * u ^ k) * b := by ring
    _ = b := by rw [hk, one_mul]

/-- Reusable Step-2 rational-to-`ChartUQ` lift from any rational `ChartW` pair. -/
theorem step2_ChartW_to_ChartUQ
    {w1Q w0Q v1Q v0Q : ℚ} (wZ : ChartW)
    (hw1Q_eq : (w1Q : Q3) = (wZ.w₁ : Q3))
    (hw0Q_eq : (w0Q : Q3) = (wZ.w₀ : Q3))
    (hv1Q_eq : (v1Q : Q3) = (wZ.v₁ : Q3))
    (hv0Q_eq : (v0Q : Q3) = (wZ.v₀ : Q3))
    (hW_dvd_Q : (Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q) ∣
      fCurve - (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) ^ 2) :
    ∃ r : ChartUQ,
      r.toChartU = step2_W_U wZ ∧
      IdealEquiv
        (mumfordIdeal (Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q)
          (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) *
          mumfordIdeal E0UQ.U (-E0UQ.V))
        r.toIdeal := by
  set WQ : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C w1Q * Polynomial.X + Polynomial.C w0Q
  set VWQ : Polynomial ℚ := Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q
  have hW1_mod : PadicInt.toZMod (1 + wZ.w₁ + wZ.w₀) = 2 := by
    simp only [map_add, map_one, wZ.hw₁, wZ.hw₀]; decide
  have hW2_mod : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀) = 2 := by
    simp only [map_add, map_mul, map_pow, toZMod_inv2Z3, wZ.hw₁, wZ.hw₀]; decide
  have hW1_ne_Z : PadicInt.toZMod (1 + wZ.w₁ + wZ.w₀) ≠ 0 := by rw [hW1_mod]; decide
  have hW2_ne_Z : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀) ≠ 0 := by
    rw [hW2_mod]; decide
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3
    push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hW1Q_eq : ((1 + w1Q + w0Q : ℚ) : Q3) = ((1 + wZ.w₁ + wZ.w₀ : Z3) : Q3) := by
    simp only [Rat.cast_add, Rat.cast_one, PadicInt.coe_add, PadicInt.coe_one, hw1Q_eq, hw0Q_eq]
  have hW2Q_eq : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) : Q3) =
      ((inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀ : Z3) : Q3) := by
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, PadicInt.coe_add, PadicInt.coe_mul,
      PadicInt.coe_pow, hinv2_Q, hw1Q_eq, hw0Q_eq]
  have hW1Q_ne : 1 + w1Q + w0Q ≠ 0 := fun h0 => by
    have hZ : (1 + wZ.w₁ + wZ.w₀ : Z3) = 0 := PadicInt.coe_inj.mp (by
      rw [← hW1Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hW1_ne_Z (by rw [hZ, map_zero])
  have hW2Q_ne : (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q ≠ 0 := fun h0 => by
    have hZ : (inv2Z3 ^ 2 + inv2Z3 * wZ.w₁ + wZ.w₀ : Z3) = 0 := PadicInt.coe_inj.mp (by
      rw [← hW2Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hW2_ne_Z (by rw [hZ, map_zero])
  set invW1Z := invUnitZ3 hW1_ne_Z
  set invW2Z := invUnitZ3 hW2_ne_Z
  have hinvW1_Q : (((1 + w1Q + w0Q)⁻¹ : ℚ) : Q3) = (invW1Z : Q3) := by
    have hmul : ((1 + w1Q + w0Q : ℚ) : Q3) * (invW1Z : Q3) = 1 := by
      rw [hW1Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hW1_ne_Z, PadicInt.coe_one]
    have hq : ((1 + w1Q + w0Q : ℚ) : Q3) * (((1 + w1Q + w0Q)⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hW1Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  have hinvW2_Q : ((((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ : ℚ) : Q3) = (invW2Z : Q3) := by
    have hmul : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) : Q3) * (invW2Z : Q3) = 1 := by
      rw [hW2Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hW2_ne_Z, PadicInt.coe_one]
    have hq : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q : ℚ) : Q3) *
        ((((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hW2Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set d20Z := mkStep2 wZ.w₁ wZ.w₀ wZ.v₁ wZ.v₀ inv2Z3 invW1Z invW2Z 0
  have hb3_mod : PadicInt.toZMod d20Z.b3 = 1 := by
    have hi1 : PadicInt.toZMod invW1Z = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne_Z
    have hi2 : PadicInt.toZMod invW2Z = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne_Z
    simp only [d20Z, mkStep2, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hv₁, wZ.hv₀, hi1, hi2]
    decide
  have hb3_ne_Z : PadicInt.toZMod d20Z.b3 ≠ 0 := by rw [hb3_mod]; decide
  set invB3Z := invUnitZ3 hb3_ne_Z
  set d20Q := mkStep2 w1Q w0Q v1Q v0Q (1 / 2 : ℚ)
    (1 + w1Q + w0Q)⁻¹ ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ 0
  have hb3Q_eq : (d20Q.b3 : Q3) = (d20Z.b3 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d20Q, d20Z, mkStep2, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_neg,
      Rat.cast_one, Rat.cast_ofNat, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      ← coe_eq_ringHom_Z3, hinv2_Q, hv1Q_eq, hv0Q_eq, hinvW1_Q, hinvW2_Q]
  have hb3Q_ne : d20Q.b3 ≠ 0 := fun h0 => by
    have hZ : d20Z.b3 = 0 := PadicInt.coe_inj.mp (by
      rw [← hb3Q_eq, h0, Rat.cast_zero, PadicInt.coe_zero])
    exact hb3_ne_Z (by rw [hZ, map_zero])
  have hinvB3_Q : ((d20Q.b3⁻¹ : ℚ) : Q3) = (invB3Z : Q3) := by
    have hmul : (d20Q.b3 : Q3) * (invB3Z : Q3) = 1 := by
      rw [hb3Q_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hb3_ne_Z, PadicInt.coe_one]
    have hq : (d20Q.b3 : Q3) * ((d20Q.b3⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hb3Q_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set d2Q := mkStep2 w1Q w0Q v1Q v0Q (1 / 2 : ℚ)
    (1 + w1Q + w0Q)⁻¹ ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ d20Q.b3⁻¹
  set d2Z := mkStep2 wZ.w₁ wZ.w₀ wZ.v₁ wZ.v₀ inv2Z3 invW1Z invW2Z invB3Z
  have hspec2Q := mkStep2_spec w1Q w0Q v1Q v0Q (1 / 2 : ℚ)
    (1 + w1Q + w0Q)⁻¹ ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹ d20Q.b3⁻¹
    (by norm_num) (mul_inv_cancel₀ hW1Q_ne) (mul_inv_cancel₀ hW2Q_ne) (mul_inv_cancel₀ hb3Q_ne)
    (by rw [← fCurve_eq_fCurvePoly]; exact hW_dvd_Q)
  have hu1Q_eq : (d2Q.u1 : Q3) = (d2Z.u1 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg, map_pow,
      map_one, map_ofNat, ← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hv1Q_eq, hv0Q_eq, hinvW1_Q,
      hinvW2_Q, hinvB3_Q]
  have hu0Q_eq : (d2Q.u0 : Q3) = (d2Z.u0 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg, map_pow,
      map_one, map_ofNat, ← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq, hv0Q_eq,
      hinvW1_Q, hinvW2_Q, hinvB3_Q]
  have hvu1Q_eq : (d2Q.vu1 : Q3) = (d2Z.vu1 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [Step2Data.vu1, d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg,
      map_pow, map_one, map_ofNat, ← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq,
      hv0Q_eq, hinvW1_Q, hinvW2_Q, hinvB3_Q]
  have hvu0Q_eq : (d2Q.vu0 : Q3) = (d2Z.vu0 : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [Step2Data.vu0, d2Q, d2Z, mkStep2, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, map_sub, map_add, map_mul, map_neg,
      map_pow, map_one, map_ofNat, ← coe_eq_ringHom_Z3, hinv2_Q, hw1Q_eq, hw0Q_eq, hv1Q_eq,
      hv0Q_eq, hinvW1_Q, hinvW2_Q, hinvB3_Q]
  have hinvW1m : PadicInt.toZMod invW1Z = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne_Z
  have hinvW2m : PadicInt.toZMod invW2Z = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne_Z
  have hinvB3m : PadicInt.toZMod invB3Z = 1 := toZMod_invUnitZ3_of_eq_one hb3_mod hb3_ne_Z
  have hu1Z_mod : PadicInt.toZMod d2Z.u1 = 0 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m, hinvB3m]; decide
  have hu0Z_mod : PadicInt.toZMod d2Z.u0 = 2 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m, hinvB3m]; decide
  have hB2m : PadicInt.toZMod d2Z.B2 = 1 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hB1m : PadicInt.toZMod d2Z.B1 = 2 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₁, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hB0m : PadicInt.toZMod d2Z.B0 = 1 := by
    simp only [d2Z, mkStep2, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, wZ.hw₀, wZ.hv₁, wZ.hv₀, hinvW1m, hinvW2m]; decide
  have hvu1Z_mod : PadicInt.toZMod d2Z.vu1 = 0 := by
    simp only [Step2Data.vu1, map_neg, map_add, map_sub, map_mul, map_pow,
      show PadicInt.toZMod d2Z.b3 = 1 from hb3_mod, hu1Z_mod, hu0Z_mod, hB2m, hB1m]; decide
  have hvu0Z_mod : PadicInt.toZMod d2Z.vu0 = 1 := by
    simp only [Step2Data.vu0, map_neg, map_add, map_sub, map_mul,
      show PadicInt.toZMod d2Z.b3 = 1 from hb3_mod, hu1Z_mod, hu0Z_mod, hB2m, hB0m]; decide
  have hu1_int : ‖(d2Q.u1 : Q3)‖ ≤ 1 := by rw [hu1Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 d2Q.u1 hu1_int = d2Z.u1 := PadicInt.coe_inj.mp hu1Q_eq
  have hu0_int : ‖(d2Q.u0 : Q3)‖ ≤ 1 := by rw [hu0Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_r : ratToZ3 d2Q.u0 hu0_int = d2Z.u0 := PadicInt.coe_inj.mp hu0Q_eq
  have hvu1_int : ‖(d2Q.vu1 : Q3)‖ ≤ 1 := by rw [hvu1Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hvu1_r : ratToZ3 d2Q.vu1 hvu1_int = d2Z.vu1 := PadicInt.coe_inj.mp hvu1Q_eq
  have hvu0_int : ‖(d2Q.vu0 : Q3)‖ ≤ 1 := by rw [hvu0Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hvu0_r : ratToZ3 d2Q.vu0 hvu0_int = d2Z.vu0 := PadicInt.coe_inj.mp hvu0Q_eq
  let r : ChartUQ :=
    { u₁ := d2Q.u1, u₀ := d2Q.u0, v₁ := d2Q.vu1, v₀ := d2Q.vu0
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := hvu1_int, hv₀_int := hvu0_int
      hu₁_mod := by rw [hu1_r]; exact hu1Z_mod
      hu₀_mod := by rw [hu0_r]; exact hu0Z_mod
      hv₁_mod := by rw [hvu1_r]; exact hvu1Z_mod
      hv₀_mod := by rw [hvu0_r]; exact hvu0Z_mod
      hdvd := by rw [fCurve_eq_fCurvePoly]; exact hspec2Q.2.2.2.2.2 }
  refine ⟨r, ?_, ?_⟩
  · apply ChartU.ext
    · change (-ratToZ3 d2Q.u1 hu1_int - sqrtUnit3 (ratToZ3 d2Q.u1 hu1_int ^ 2 -
          4 * ratToZ3 d2Q.u0 hu0_int)) * inv2Z3 = (step2_W_U wZ).z₁
      rw [hu1_r, hu0_r]; rfl
    · change (-ratToZ3 d2Q.u1 hu1_int + sqrtUnit3 (ratToZ3 d2Q.u1 hu1_int ^ 2 -
          4 * ratToZ3 d2Q.u0 hu0_int)) * inv2Z3 = (step2_W_U wZ).z₂
      rw [hu1_r, hu0_r]; rfl
  · set BQ : Polynomial ℚ := Polynomial.C d2Q.b3 * Polynomial.X ^ 3 +
      Polynomial.C d2Q.B2 * Polynomial.X ^ 2 + Polynomial.C d2Q.B1 * Polynomial.X +
      Polynomial.C d2Q.B0
    have hE0P_eq : ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) : Polynomial ℚ) =
        E0UQ.U := by
      rw [E0UQ_U_eq]
      have h32 : Polynomial.C (-3 / 2 : ℚ) = -(1 + Polynomial.C (1 / 2 : ℚ)) := by
        rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl, ← map_add, ← map_neg]; norm_num
      rw [h32]; ring
    have hE0V_eq : (-E0UQ.V : Polynomial ℚ) = Polynomial.C (-1 : ℚ) := by
      rw [E0UQ_V_eq, map_neg]
    have hB_E0 : E0UQ.U ∣ BQ - (-E0UQ.V) := by
      rw [← hE0P_eq, hE0V_eq]
      have hB1 : BQ.eval 1 = -1 := hspec2Q.2.1
      have hB2 : BQ.eval (1 / 2 : ℚ) = -1 := hspec2Q.2.2.1
      have h12 : ((1 : ℚ) - 1 / 2) * 2 = 1 := by norm_num
      have hd := poly_dvd_of_two_roots_unit (BQ - Polynomial.C (-1 : ℚ)) 1 (1 / 2 : ℚ) 2 h12
        (by rw [Polynomial.eval_sub, Polynomial.eval_C, hB1, sub_self])
        (by rw [Polynomial.eval_sub, Polynomial.eval_C, hB2, sub_self])
      simpa [map_one] using hd
    have hcop_WE0 : ∃ S₁ S₂ : Polynomial ℚ, S₁ * WQ + S₂ * E0UQ.U = 1 := by
      have hres : quadRes (-3 / 2 : ℚ) (1 / 2 : ℚ) (w1Q - (-3 / 2 : ℚ)) (w0Q - 1 / 2 : ℚ) *
          ((1 + w1Q + w0Q)⁻¹ * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹) = 1 := by
        have hq : quadRes (-3 / 2 : ℚ) (1 / 2 : ℚ) (w1Q - (-3 / 2 : ℚ)) (w0Q - 1 / 2 : ℚ) =
            (1 + w1Q + w0Q) * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) := by
          simp only [quadRes]; ring
        rw [hq]
        calc (1 + w1Q + w0Q) * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) *
              ((1 + w1Q + w0Q)⁻¹ * ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹)
            = ((1 + w1Q + w0Q) * (1 + w1Q + w0Q)⁻¹) *
              (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q) *
               ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) * w1Q + w0Q)⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hW1Q_ne, mul_inv_cancel₀ hW2Q_ne, mul_one]
      have hcop := quad_coprime_of_res_unit w1Q w0Q (-3 / 2 : ℚ) (1 / 2 : ℚ) _ hres
      rw [← E0UQ_U_eq] at hcop
      exact ⟨_, _, hcop⟩
    obtain ⟨SW, SE, hcopWE⟩ := hcop_WE0
    have hfac2Q : BQ ^ 2 - fCurve = Polynomial.C (d2Q.b3 ^ 2) * (WQ * E0UQ.U) * r.U := by
      have h := hspec2Q.2.2.2.1
      rw [← fCurve_eq_fCurvePoly, hE0P_eq] at h
      exact h
    have hStep2_eq : mumfordIdeal WQ VWQ * mumfordIdeal E0UQ.U (-E0UQ.V) =
        mumfordIdeal (WQ * E0UQ.U) BQ :=
      mumfordIdeal_mul_of_coprime (S₁ := SW) (S₂ := SE) (S₃ := 0) hspec2Q.1 hB_E0
        ⟨-Polynomial.C (d2Q.b3 ^ 2) * r.U, by linear_combination -hfac2Q⟩
        (by rw [zero_mul, add_zero]; exact hcopWE)
    rw [hStep2_eq]
    exact mumfordIdeal_reduce (pow_ne_zero 2 hb3Q_ne) r.U_monic.ne_zero hfac2Q hspec2Q.2.2.2.2.1

/-! ### Section 2: Disk of Infinity on `C` (`‖z‖ > 1` Is Impossible) -/

def fwEvalR {R : Type*} [CommRing R] (x : R) : R :=
  -16 * x + 48 * x ^ 2 - 48 * x ^ 3 + 16 * x ^ 4 + x ^ 5

def fwDerivR {R : Type*} [CommRing R] (x : R) : R :=
  -16 + 96 * x - 144 * x ^ 2 + 64 * x ^ 3 + 5 * x ^ 4

private def cInfU1 {R : Type*} [CommRing R] (x w inv2 invD : R) : R :=
  inv2 ^ 2 * invD ^ 2 * (-2 * w * x - 5 * x ^ 4 + 41 * x ^ 3 - 86 * x ^ 2 + 76 * x - 24)

private def cInfU0 {R : Type*} [CommRing R] (x w inv2 invD : R) : R :=
  inv2 ^ 3 * invD ^ 2 * (6 * w * x - 4 * w - x ^ 4 - 25 * x ^ 3 + 60 * x ^ 2 - 52 * x + 16)

private def cInfV1 {R : Type*} [CommRing R] (x w inv2 invD : R) : R :=
  inv2 * invD ^ 3 * (3 * w * x ^ 3 + 5 * w * x ^ 2 - 8 * w * x + 4 * w -
    x ^ 6 - 7 * x ^ 5 - 24 * x ^ 4 + 92 * x ^ 3 - 96 * x ^ 2 + 32 * x)

private def cInfV0 {R : Type*} [CommRing R] (x w inv2 invD : R) : R :=
  inv2 ^ 2 * invD ^ 3 * (-11 * w * x ^ 3 + 3 * w * x ^ 2 + 8 * w * x - 4 * w +
    x ^ 6 + 43 * x ^ 5 - 48 * x ^ 4 - 96 * x ^ 3 + 216 * x ^ 2 - 144 * x + 32)

private lemma cInf_spec {R : Type*} [CommRing R] (x w inv2 invD : R)
    (h2 : 2 * inv2 = 1) (hD : (x - 1) * (x - 2) * invD = 1) (hw : w ^ 2 = fwEvalR x) :
    let dinf := 2 * (w - x ^ 3) * invD
    let u1 := cInfU1 x w inv2 invD
    let u0 := cInfU0 x w inv2 invD
    let v1 := cInfV1 x w inv2 invD
    let v0 := cInfV0 x w inv2 invD
    let E0 := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2)
    let P := Polynomial.C x + Polynomial.C dinf * E0
    let U := Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0
    let V := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
    P ^ 2 - Polynomial.C (x ^ 2) * fCurvePoly R =
      Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) * E0 * U ∧
    P = Polynomial.C dinf * U - Polynomial.C x * V := by
  intro dinf u1 u0 v1 v0 E0 P U V
  set D : R := (x - 1) * (x - 2)
  have h2D : (2 * D) * (inv2 * invD) = 1 := by
    calc (2 * D) * (inv2 * invD) = (2 * inv2) * (D * invD) := by ring
      _ = 1 := by rw [h2, hD, mul_one]
  have hd_clr : (2 * D) * dinf = 4 * (w - x ^ 3) := by
    simp only [dinf]; linear_combination 4 * (w - x ^ 3) * hD
  have hu1_clr : (2 * D) ^ 2 * u1 =
      -2 * w * x - 5 * x ^ 4 + 41 * x ^ 3 - 86 * x ^ 2 + 76 * x - 24 := by
    simp only [u1, cInfU1]
    have hsq : (2 * D) ^ 2 * (inv2 ^ 2 * invD ^ 2) = 1 := by
      calc _ = ((2 * D) * (inv2 * invD)) ^ 2 := by ring
        _ = 1 := by rw [h2D, one_pow]
    linear_combination (-2 * w * x - 5 * x ^ 4 + 41 * x ^ 3 - 86 * x ^ 2 + 76 * x - 24) * hsq
  have hu0_clr : 2 * (2 * D) ^ 2 * u0 =
      6 * w * x - 4 * w - x ^ 4 - 25 * x ^ 3 + 60 * x ^ 2 - 52 * x + 16 := by
    simp only [u0, cInfU0]
    have hsq : 2 * (2 * D) ^ 2 * (inv2 ^ 3 * invD ^ 2) = 1 := by
      calc _ = (2 * inv2) * ((2 * D) * (inv2 * invD)) ^ 2 := by ring
        _ = 1 := by rw [h2, h2D, one_pow, mul_one]
    linear_combination (6 * w * x - 4 * w - x ^ 4 - 25 * x ^ 3 + 60 * x ^ 2 - 52 * x + 16) * hsq
  have hv1_clr : (2 * D) ^ 3 * v1 = 4 * (3 * w * x ^ 3 + 5 * w * x ^ 2 - 8 * w * x + 4 * w -
      x ^ 6 - 7 * x ^ 5 - 24 * x ^ 4 + 92 * x ^ 3 - 96 * x ^ 2 + 32 * x) := by
    simp only [v1, cInfV1]
    have h3 : (2 * D) ^ 3 * (inv2 * invD ^ 3) = 4 := by
      calc _ = 4 * ((2 * inv2) * (D * invD) ^ 3) := by ring
        _ = 4 := by rw [h2, hD, one_pow, mul_one, mul_one]
    linear_combination (3 * w * x ^ 3 + 5 * w * x ^ 2 - 8 * w * x + 4 * w -
      x ^ 6 - 7 * x ^ 5 - 24 * x ^ 4 + 92 * x ^ 3 - 96 * x ^ 2 + 32 * x) * h3
  have hv0_clr : (2 * D) ^ 3 * v0 = 2 * (-11 * w * x ^ 3 + 3 * w * x ^ 2 + 8 * w * x - 4 * w +
      x ^ 6 + 43 * x ^ 5 - 48 * x ^ 4 - 96 * x ^ 3 + 216 * x ^ 2 - 144 * x + 32) := by
    simp only [v0, cInfV0]
    have h3 : (2 * D) ^ 3 * (inv2 ^ 2 * invD ^ 3) = 2 := by
      calc _ = 2 * ((2 * inv2) ^ 2 * (D * invD) ^ 3) := by ring
        _ = 2 := by rw [h2, hD, one_pow, one_pow, mul_one, mul_one]
    linear_combination (-11 * w * x ^ 3 + 3 * w * x ^ 2 + 8 * w * x - 4 * w +
      x ^ 6 + 43 * x ^ 5 - 48 * x ^ 4 - 96 * x ^ 3 + 216 * x ^ 2 - 144 * x + 32) * h3
  have hU_clr : Polynomial.C (2 * (2 * D) ^ 2) * U =
      Polynomial.C (2 * (2 * D) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (-2 * w * x - 5 * x ^ 4 + 41 * x ^ 3 - 86 * x ^ 2 + 76 * x - 24)) *
        Polynomial.X +
      Polynomial.C (6 * w * x - 4 * w - x ^ 4 - 25 * x ^ 3 + 60 * x ^ 2 - 52 * x + 16) := by
    simp only [U, mul_add, ← mul_assoc, ← map_mul]
    have h1 : 2 * (2 * D) ^ 2 * u1 =
        2 * (-2 * w * x - 5 * x ^ 4 + 41 * x ^ 3 - 86 * x ^ 2 + 76 * x - 24) := by
      linear_combination 2 * hu1_clr
    rw [h1, hu0_clr]
  have hE0_clr : Polynomial.C (2 : R) * E0 =
      Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
    simp only [E0]
    have hC2 : Polynomial.C (2 : R) * Polynomial.C inv2 = 1 := by rw [← map_mul, h2, map_one]
    have h23 : (2 : Polynomial R) + 1 = 3 := by ring
    simp only [map_ofNat] at hC2 ⊢
    linear_combination -(Polynomial.X - 1) * hC2
  have hP_clr : Polynomial.C (2 * (2 * D)) * P =
      Polynomial.C (4 * D * x) +
      Polynomial.C (4 * (w - x ^ 3)) *
        (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) := by
    have h1 : Polynomial.C (2 * (2 * D)) * P =
        Polynomial.C (4 * D * x) +
        Polynomial.C ((2 * D) * dinf) * (Polynomial.C (2 : R) * E0) := by
      simp only [P, mul_add, map_mul, map_ofNat]; ring
    rw [h1, hd_clr, hE0_clr]
  constructor
  · have hmul : Polynomial.C ((2 * (2 * D)) ^ 2) * (P ^ 2 - Polynomial.C (x ^ 2) * fCurvePoly R) =
        Polynomial.C ((2 * (2 * D)) ^ 2) *
          (Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) * E0 * U) := by
      have hL : Polynomial.C ((2 * (2 * D)) ^ 2) * (P ^ 2 - Polynomial.C (x ^ 2) * fCurvePoly R) =
          (Polynomial.C (2 * (2 * D)) * P) ^ 2 -
          Polynomial.C (16 * D ^ 2 * x ^ 2) * fCurvePoly R := by
        simp only [mul_sub, map_pow, map_mul, map_ofNat]; ring
      have hR : Polynomial.C ((2 * (2 * D)) ^ 2) *
            (Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) * E0 * U) =
          Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) *
            (Polynomial.C (2 : R) * E0) * (Polynomial.C (2 * (2 * D) ^ 2) * U) := by
        have h4 : (2 * (2 * D)) ^ 2 = 2 * (2 * (2 * D) ^ 2) := by ring
        rw [h4, map_mul]; ring
      rw [hL, hR, hP_clr, hE0_clr, hU_clr]
      unfold fCurvePoly
      have hwP : (Polynomial.C w : Polynomial R) ^ 2 = Polynomial.C (fwEvalR x) := by
        rw [← map_pow, hw]
      simp only [D, fwEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat] at hwP ⊢
      linear_combination 16 * (2 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1) ^ 2 * hwP
    have hunit : Polynomial.C (2 * (2 * D)) * Polynomial.C (inv2 * (inv2 * invD)) = 1 := by
      rw [← map_mul, show 2 * (2 * D) * (inv2 * (inv2 * invD)) =
        (2 * inv2) * ((2 * D) * (inv2 * invD)) by ring, h2, h2D, mul_one, map_one]
    rw [map_pow] at hmul
    exact cancel_unit_pow 2 hunit hmul
  · have hmul : Polynomial.C (2 * (2 * D) ^ 3) * P =
        Polynomial.C (2 * (2 * D) ^ 3) * (Polynomial.C dinf * U - Polynomial.C x * V) := by
      have hL : Polynomial.C (2 * (2 * D) ^ 3) * P =
          Polynomial.C ((2 * D) ^ 2) * (Polynomial.C (2 * (2 * D)) * P) := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      have hR : Polynomial.C (2 * (2 * D) ^ 3) * (Polynomial.C dinf * U - Polynomial.C x * V) =
          Polynomial.C ((2 * D) * dinf) * (Polynomial.C (2 * (2 * D) ^ 2) * U) -
          Polynomial.C (2 * x) * (Polynomial.C ((2 * D) ^ 3 * v1) * Polynomial.X +
            Polynomial.C ((2 * D) ^ 3 * v0)) := by
        simp only [V, mul_sub, mul_add, map_mul, map_pow, map_ofNat]; ring
      rw [hL, hR, hP_clr, hd_clr, hU_clr, hv1_clr, hv0_clr]
      have hwP : (Polynomial.C w : Polynomial R) ^ 2 = Polynomial.C (fwEvalR x) := by
        rw [← map_pow, hw]
      simp only [D, fwEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat] at hwP ⊢
      linear_combination (16 * Polynomial.C x * Polynomial.X - 24 * Polynomial.C x + 16) * hwP
    have hunit : Polynomial.C (2 * (2 * D) ^ 3) * Polynomial.C (inv2 * (inv2 * invD) ^ 3) = 1 := by
      rw [← map_mul]
      have h1 : 2 * (2 * D) ^ 3 * (inv2 * (inv2 * invD) ^ 3) =
          (2 * inv2) * ((2 * D) * (inv2 * invD)) ^ 3 := by ring
      rw [h1, h2, h2D, one_pow, mul_one, map_one]
    exact cancel_unit_pow 1 hunit (by simpa using hmul)

private lemma cInf_dvd_of_domain {R : Type*} [CommRing R] [IsDomain R] (x w inv2 invD : R)
    (hx : x ≠ 0) (h2 : 2 * inv2 = 1) (hD : (x - 1) * (x - 2) * invD = 1) (hw : w ^ 2 = fwEvalR x) :
    let u1 := cInfU1 x w inv2 invD
    let u0 := cInfU0 x w inv2 invD
    let v1 := cInfV1 x w inv2 invD
    let v0 := cInfV0 x w inv2 invD
    (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0) ∣
      fCurvePoly R - (Polynomial.C v1 * Polynomial.X + Polynomial.C v0) ^ 2 := by
  intro u1 u0 v1 v0
  set dinf := 2 * (w - x ^ 3) * invD
  set E0 := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2)
  set P := Polynomial.C x + Polynomial.C dinf * E0
  set U := Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0
  set V := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
  have hspec := cInf_spec x w inv2 invD h2 hD hw
  dsimp only at hspec
  have hspec1 : P ^ 2 - Polynomial.C (x ^ 2) * fCurvePoly R =
      Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) * E0 * U := hspec.1
  have hspec2 : P = Polynomial.C dinf * U - Polynomial.C x * V := hspec.2
  have hmul : U ∣ Polynomial.C (x ^ 2) * (fCurvePoly R - V ^ 2) := by
    refine ⟨Polynomial.C (dinf ^ 2) * U - Polynomial.C (2 * dinf * x) * V -
      Polynomial.C (16 * x) * (Polynomial.C x * Polynomial.X - 1) * E0, ?_⟩
    have hP2 : P ^ 2 = Polynomial.C (dinf ^ 2) * U ^ 2 -
        Polynomial.C (2 * dinf * x) * U * V + Polynomial.C (x ^ 2) * V ^ 2 := by
      rw [hspec2]; simp only [map_pow, map_mul, map_ofNat]; ring
    linear_combination -hspec1 + hP2
  have hU_monic : U.Monic := by
    have h1 : (Polynomial.C u1 * Polynomial.X + Polynomial.C u0).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
      · exact Polynomial.degree_C_le.trans_lt (by decide)
    have hadd : U = Polynomial.X ^ 2 + (Polynomial.C u1 * Polynomial.X + Polynomial.C u0) := by
      simp only [U, add_assoc]
    rw [hadd]
    exact (Polynomial.monic_X_pow 2).add_of_left h1
  have hrem0 : Polynomial.C (x ^ 2) * ((fCurvePoly R - V ^ 2) %ₘ U) = 0 := by
    have hdiv := Polynomial.modByMonic_add_div (fCurvePoly R - V ^ 2) U
    have hrem_dvd : U ∣ Polynomial.C (x ^ 2) * ((fCurvePoly R - V ^ 2) %ₘ U) := by
      have h1 : Polynomial.C (x ^ 2) * ((fCurvePoly R - V ^ 2) %ₘ U) =
          Polynomial.C (x ^ 2) * (fCurvePoly R - V ^ 2) -
          U * (Polynomial.C (x ^ 2) * ((fCurvePoly R - V ^ 2) /ₘ U)) := by
        linear_combination Polynomial.C (x ^ 2) * hdiv
      rw [h1]
      exact dvd_sub hmul (dvd_mul_right U _)
    have hdeg : (Polynomial.C (x ^ 2) * ((fCurvePoly R - V ^ 2) %ₘ U)).degree < U.degree := by
      rw [Polynomial.degree_C_mul (pow_ne_zero 2 hx)]
      exact Polynomial.degree_modByMonic_lt _ hU_monic
    exact Polynomial.eq_zero_of_dvd_of_degree_lt hrem_dvd hdeg
  have hmod0 : (fCurvePoly R - V ^ 2) %ₘ U = 0 :=
    (mul_eq_zero.mp hrem0).resolve_left (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hx))
  refine ⟨(fCurvePoly R - V ^ 2) /ₘ U, ?_⟩
  have hdiv := Polynomial.modByMonic_add_div (fCurvePoly R - V ^ 2) U
  rw [hmod0, zero_add] at hdiv
  exact hdiv.symm

private lemma quad_abel_inf {R : Type*} [CommRing R]
    {u1 u0 du1 du0 v1 v0 x dt : R}
    (h1 : 8 * x * (x * du0 - (1 + x * u1) * du1) + dt * v1 = 0)
    (h2 : -8 * x * (du0 + x * u0 * du1) + dt * v0 = 0) :
    8 * x * (1 + x * u1 + x ^ 2 * u0) * omega0Num du1 du0 v1 v0 +
      x * dt * quadRes u1 u0 v1 v0 = 0 ∧
    8 * x * (1 + x * u1 + x ^ 2 * u0) * omega1Num u1 u0 du1 du0 v1 v0 +
      dt * quadRes u1 u0 v1 v0 = 0 := by
  constructor
  · simp only [omega0Num, quadRes]
    linear_combination (x * v1 * u0 + v0) * h1 + (x * v0 - v1 * (1 + x * u1)) * h2
  · simp only [omega1Num, quadRes]
    linear_combination (v1 * u0 - v0 * (u1 + x * u0)) * h1 + (v0 + x * u0 * v1) * h2

/-- Under `RankLeOneOnFZ`, every rational point `(z, y)` on `C` is 3-adically integral (`‖z‖ ≤ 1`). -/
theorem C_inf_disk (hrank : RankLeOneOnFZ) {z y : ℚ} (hon : OnCurveC z y) :
    ‖(z : Q3)‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz_ne : z ≠ 0 := fun h0 => by
    rw [h0, Rat.cast_zero, norm_zero] at hgt; linarith
  set xQ : ℚ := z⁻¹
  set wQ : ℚ := y / z ^ 3
  have hxQ_ne : xQ ≠ 0 := inv_ne_zero hz_ne
  have hwxQ : wQ ^ 2 = fwEvalR xQ := by
    simp only [wQ, xQ, fwEvalR]
    have hhon : y ^ 2 = -16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z := hon
    field_simp [hz_ne]
    linear_combination hhon
  have hxQ_lt : ‖(xQ : Q3)‖ < 1 := by
    rw [show (xQ : Q3) = (z : Q3)⁻¹ by simp [xQ], norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  set xZ : Z3 := ⟨(xQ : Q3), le_of_lt hxQ_lt⟩
  have hxQ_coe : (xQ : Q3) = (xZ : Q3) := rfl
  have hxZ_lt : ‖xZ‖ < 1 := by rwa [← PadicInt.norm_coe]
  have hxZ_mod : PadicInt.toZMod xZ = 0 := norm_lt_one_iff_toZMod_eq_zero.mp hxZ_lt
  have hwQ_sq_norm : ‖(wQ : Q3)‖ ^ 2 < 1 := by
    rw [← norm_pow, ← Rat.cast_pow, hwxQ]
    have hfw : ((fwEvalR xQ : ℚ) : Q3) = ((fwEvalR xZ : Z3) : Q3) := by
      rw [coe_eq_ringHom_Z3]
      simp only [fwEvalR, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
        Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        ← coe_eq_ringHom_Z3, hxQ_coe]
    rw [hfw, PadicInt.norm_coe, norm_lt_one_iff_toZMod_eq_zero]
    simp only [fwEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hxZ_mod]
    decide
  have hwQ_lt : ‖(wQ : Q3)‖ < 1 := by
    nlinarith [norm_nonneg (wQ : Q3)]
  set wZ : Z3 := ⟨(wQ : Q3), le_of_lt hwQ_lt⟩
  have hwQ_coe : (wQ : Q3) = (wZ : Q3) := rfl
  have hwZ_lt : ‖wZ‖ < 1 := by rwa [← PadicInt.norm_coe]
  have hwZ_mod : PadicInt.toZMod wZ = 0 := norm_lt_one_iff_toZMod_eq_zero.mp hwZ_lt
  have hwxZ : wZ ^ 2 = fwEvalR xZ := by
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_pow, coe_eq_ringHom_Z3]
    simp only [fwEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3]
    change (wQ : Q3) ^ 2 = -16 * (xQ : Q3) + 48 * (xQ : Q3) ^ 2 - 48 * (xQ : Q3) ^ 3 +
      16 * (xQ : Q3) ^ 4 + (xQ : Q3) ^ 5
    have h := congrArg (fun r : ℚ => (r : Q3)) hwxQ
    simpa [fwEvalR] using h
  -- Build the ChartUQ point `pP` for `pointIdeal z y * E0_z_ideal ~ pP.toIdeal`
  have hDZ_mod : PadicInt.toZMod ((xZ - 1) * (xZ - 2)) = 2 := by
    simp only [map_mul, map_sub, map_one, map_ofNat, hxZ_mod]; decide
  have hDZ_ne : PadicInt.toZMod ((xZ - 1) * (xZ - 2)) ≠ 0 := by rw [hDZ_mod]; decide
  have hDQ_ne : (xQ - 1) * (xQ - 2) ≠ 0 := fun h0 => by
    have hZ : (xZ - 1) * (xZ - 2) = 0 := PadicInt.coe_inj.mp (by
      rw [coe_eq_ringHom_Z3]
      simp only [map_mul, map_sub, map_one, map_ofNat, ← coe_eq_ringHom_Z3]
      have := congrArg (fun r : ℚ => (r : Q3)) h0
      simpa [hxQ_coe] using this)
    exact hDZ_ne (by rw [hZ, map_zero])
  set invDZ : Z3 := invUnitZ3 hDZ_ne
  have hinvDZ_mod : PadicInt.toZMod invDZ = 2 := toZMod_invUnitZ3_of_eq_two hDZ_mod hDZ_ne
  have hinv2_Q : ((1 / 2 : ℚ) : Q3) = (inv2Z3 : Q3) := by
    have h2 := two_mul_inv2Z3_Q3; push_cast; linear_combination -(1 / 2 : Q3) * h2
  have hinvD_Q : ((((xQ - 1) * (xQ - 2))⁻¹ : ℚ) : Q3) = (invDZ : Q3) := by
    have hDQ_eq : (((xQ - 1) * (xQ - 2) : ℚ) : Q3) = (((xZ - 1) * (xZ - 2) : Z3) : Q3) := by
      rw [coe_eq_ringHom_Z3]
      simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat,
        map_mul, map_sub, map_one, map_ofNat, ← coe_eq_ringHom_Z3, hxQ_coe]
    have hmul : (((xQ - 1) * (xQ - 2) : ℚ) : Q3) * (invDZ : Q3) = 1 := by
      rw [hDQ_eq, ← PadicInt.coe_mul, mul_invUnitZ3 hDZ_ne, PadicInt.coe_one]
    have hq : (((xQ - 1) * (xQ - 2) : ℚ) : Q3) * ((((xQ - 1) * (xQ - 2))⁻¹ : ℚ) : Q3) = 1 := by
      rw [← Rat.cast_mul, mul_inv_cancel₀ hDQ_ne, Rat.cast_one]
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hq; exact zero_ne_one hq)
      (hq.trans hmul.symm)
  set u1Q := cInfU1 xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
  set u0Q := cInfU0 xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
  set v1Q := cInfV1 xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
  set v0Q := cInfV0 xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
  set u1Z := cInfU1 xZ wZ inv2Z3 invDZ
  set u0Z := cInfU0 xZ wZ inv2Z3 invDZ
  set v1Z := cInfV1 xZ wZ inv2Z3 invDZ
  set v0Z := cInfV0 xZ wZ inv2Z3 invDZ
  have hu1Q_eq : (u1Q : Q3) = (u1Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [u1Q, u1Z, cInfU1, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, hinv2_Q, hinvD_Q, hxQ_coe, hwQ_coe]
  have hu0Q_eq : (u0Q : Q3) = (u0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [u0Q, u0Z, cInfU0, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, hinv2_Q, hinvD_Q, hxQ_coe, hwQ_coe]
  have hv1Q_eq : (v1Q : Q3) = (v1Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [v1Q, v1Z, cInfV1, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, hinv2_Q, hinvD_Q, hxQ_coe, hwQ_coe]
  have hv0Q_eq : (v0Q : Q3) = (v0Z : Q3) := by
    rw [coe_eq_ringHom_Z3]
    simp only [v0Q, v0Z, cInfV0, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      ← coe_eq_ringHom_Z3, hinv2_Q, hinvD_Q, hxQ_coe, hwQ_coe]
  have hu1_int : ‖(u1Q : Q3)‖ ≤ 1 := by rw [hu1Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu0_int : ‖(u0Q : Q3)‖ ≤ 1 := by rw [hu0Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv1_int : ‖(v1Q : Q3)‖ ≤ 1 := by rw [hv1Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hv0_int : ‖(v0Q : Q3)‖ ≤ 1 := by rw [hv0Q_eq, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  have hu1_r : ratToZ3 u1Q hu1_int = u1Z := PadicInt.coe_inj.mp hu1Q_eq
  have hu0_r : ratToZ3 u0Q hu0_int = u0Z := PadicInt.coe_inj.mp hu0Q_eq
  have hv1_r : ratToZ3 v1Q hv1_int = v1Z := PadicInt.coe_inj.mp hv1Q_eq
  have hv0_r : ratToZ3 v0Q hv0_int = v0Z := PadicInt.coe_inj.mp hv0Q_eq
  have hu1_mod : PadicInt.toZMod u1Z = 0 := by
    simp only [u1Z, cInfU1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hxZ_mod, hwZ_mod, toZMod_inv2Z3, hinvDZ_mod]; decide
  have hu0_mod : PadicInt.toZMod u0Z = 2 := by
    simp only [u0Z, cInfU0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hxZ_mod, hwZ_mod, toZMod_inv2Z3, hinvDZ_mod]; decide
  have hv1_mod : PadicInt.toZMod v1Z = 0 := by
    simp only [v1Z, cInfV1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hxZ_mod, hwZ_mod, toZMod_inv2Z3, hinvDZ_mod]; decide
  have hv0_mod : PadicInt.toZMod v0Z = 1 := by
    simp only [v0Z, cInfV0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hxZ_mod, hwZ_mod, toZMod_inv2Z3, hinvDZ_mod]; decide
  have hdvdQ := cInf_dvd_of_domain xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
    hxQ_ne (by norm_num) (mul_inv_cancel₀ hDQ_ne) hwxQ
  let pP : ChartUQ :=
    { u₁ := u1Q, u₀ := u0Q, v₁ := v1Q, v₀ := v0Q
      hu₁_int := hu1_int, hu₀_int := hu0_int, hv₁_int := hv1_int, hv₀_int := hv0_int
      hu₁_mod := by rw [hu1_r]; exact hu1_mod
      hu₀_mod := by rw [hu0_r]; exact hu0_mod
      hv₁_mod := by rw [hv1_r]; exact hv1_mod
      hv₀_mod := by rw [hv0_r]; exact hv0_mod
      hdvd := by rw [fCurve_eq_fCurvePoly]; exact hdvdQ }
  -- Ideal relation: `pointIdeal z y * E0UQ.toIdeal ~ pP.toIdeal`
  have hspecQ := cInf_spec xQ wQ (1 / 2 : ℚ) ((xQ - 1) * (xQ - 2))⁻¹
    (by norm_num) (mul_inv_cancel₀ hDQ_ne) hwxQ
  dsimp only at hspecQ
  set dinfQ : ℚ := 2 * (wQ - xQ ^ 3) * ((xQ - 1) * (xQ - 2))⁻¹
  set Q_P : Polynomial ℚ := 1 + Polynomial.C (dinfQ * z) * E0UQ.U
  have hE0P_eq : ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) : Polynomial ℚ) =
      E0UQ.U := by
    rw [E0UQ_U_eq]
    have h32 : Polynomial.C (-3 / 2 : ℚ) = -(1 + Polynomial.C (1 / 2 : ℚ)) := by
      rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl, ← map_add, ← map_neg]; norm_num
    rw [h32]; ring
  have hQP_rel : Polynomial.C xQ * Q_P =
      Polynomial.C xQ + Polynomial.C dinfQ * ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) := by
    rw [hE0P_eq]
    simp only [Q_P, mul_add, mul_one, ← mul_assoc, ← map_mul]
    have hxz : xQ * dinfQ * z = dinfQ := by simp only [xQ]; field_simp [hz_ne]
    rw [hxz]
  have hfac_QP : Q_P ^ 2 - fCurve =
      Polynomial.C (16 : ℚ) * ((Polynomial.X - Polynomial.C z) * E0UQ.U) * pP.U := by
    have hmul : Polynomial.C (xQ ^ 2) * (Q_P ^ 2 - fCurve) =
        Polynomial.C (xQ ^ 2) *
          (Polynomial.C (16 : ℚ) * ((Polynomial.X - Polynomial.C z) * E0UQ.U) * pP.U) := by
      have hL : Polynomial.C (xQ ^ 2) * (Q_P ^ 2 - fCurve) =
          (Polynomial.C xQ * Q_P) ^ 2 - Polynomial.C (xQ ^ 2) * fCurvePoly ℚ := by
        rw [mul_sub, map_pow, ← mul_pow, ← fCurve_eq_fCurvePoly]
      have hR : Polynomial.C (xQ ^ 2) *
            (Polynomial.C (16 : ℚ) * ((Polynomial.X - Polynomial.C z) * E0UQ.U) * pP.U) =
          Polynomial.C (16 * xQ) * (Polynomial.C xQ * Polynomial.X - 1) *
            ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) * pP.U := by
        rw [hE0P_eq]
        have hxz : Polynomial.C xQ * (Polynomial.X - Polynomial.C z) =
            Polynomial.C xQ * Polynomial.X - 1 := by
          rw [mul_sub, ← map_mul, show xQ * z = 1 from inv_mul_cancel₀ hz_ne, map_one]
        have h16 : Polynomial.C (xQ ^ 2) * Polynomial.C (16 : ℚ) =
            Polynomial.C (16 * xQ) * Polynomial.C xQ := by
          rw [← map_mul, ← map_mul]; congr 1; ring
        calc Polynomial.C (xQ ^ 2) * (Polynomial.C 16 * ((Polynomial.X - Polynomial.C z) * E0UQ.U) * pP.U)
            = (Polynomial.C (xQ ^ 2) * Polynomial.C 16) * (Polynomial.X - Polynomial.C z) *
                E0UQ.U * pP.U := by ring
          _ = Polynomial.C (16 * xQ) * (Polynomial.C xQ * (Polynomial.X - Polynomial.C z)) *
                E0UQ.U * pP.U := by rw [h16]; ring
          _ = Polynomial.C (16 * xQ) * (Polynomial.C xQ * Polynomial.X - 1) *
                E0UQ.U * pP.U := by rw [hxz]
      rw [hL, hR, hQP_rel]
      exact hspecQ.1
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hxQ_ne)) hmul
  have hQP_V : pP.U ∣ -Q_P - pP.V := by
    refine ⟨-Polynomial.C (dinfQ * z), ?_⟩
    have hmul : Polynomial.C xQ * (-Q_P - pP.V) =
        Polynomial.C xQ * (pP.U * -Polynomial.C (dinfQ * z)) := by
      have h1 : Polynomial.C xQ * (-Q_P - pP.V) = -(Polynomial.C xQ * Q_P) - Polynomial.C xQ * pP.V := by
        ring
      have h2 : Polynomial.C xQ * (pP.U * -Polynomial.C (dinfQ * z)) =
          -(Polynomial.C dinfQ * pP.U) := by
        have hxz : xQ * dinfQ * z = dinfQ := by simp only [xQ]; field_simp [hz_ne]
        calc Polynomial.C xQ * (pP.U * -Polynomial.C (dinfQ * z))
            = -(Polynomial.C (xQ * dinfQ * z) * pP.U) := by simp only [map_mul]; ring
          _ = -(Polynomial.C dinfQ * pP.U) := by rw [hxz]
      rw [h1, h2, hQP_rel]
      change -(Polynomial.C xQ + Polynomial.C dinfQ * ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2)))) -
          Polynomial.C xQ * (Polynomial.C v1Q * Polynomial.X + Polynomial.C v0Q) =
        -(Polynomial.C dinfQ * (Polynomial.X ^ 2 + Polynomial.C u1Q * Polynomial.X + Polynomial.C u0Q))
      linear_combination -hspecQ.2
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hxQ_ne) hmul
  have hQP_z : (Polynomial.X - Polynomial.C z) ∣ Q_P - Polynomial.C y := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
    have hev : Q_P.eval z = y := by
      simp only [Q_P, ← hE0P_eq, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, dinfQ, wQ, xQ]
      have hz1 : z - 1 ≠ 0 := fun h0 => hDQ_ne (by
        have hz1' : z = 1 := sub_eq_zero.mp h0; simp [xQ, hz1'])
      have hz2 : 2 * z - 1 ≠ 0 := fun h0 => hDQ_ne (by
        have hz2' : z = 1 / 2 := by linarith
        simp [xQ, hz2'])
      have hz12 : 1 - 3 * z + 2 * z ^ 2 ≠ 0 := by
        have h : 1 - 3 * z + 2 * z ^ 2 = (z - 1) * (2 * z - 1) := by ring
        rw [h]; exact mul_ne_zero hz1 hz2
      have hfacD : ((z⁻¹ - 1) * (z⁻¹ - 2))⁻¹ = z ^ 2 / (1 - 3 * z + 2 * z ^ 2) := by
        rw [inv_eq_iff_eq_inv, inv_div]
        field_simp [hz_ne]; ring
      have h1 : (y / z ^ 3 - z⁻¹ ^ 3) * z ^ 2 * z = y - 1 := by
        rw [div_eq_mul_inv, ← inv_pow]
        have h3 : (z ^ 3)⁻¹ * (z ^ 2 * z) = 1 := by
          rw [show z ^ 2 * z = z ^ 3 by ring]; exact inv_mul_cancel₀ (pow_ne_zero 3 hz_ne)
        linear_combination (y - 1) * h3
      have h2 : 2 * ((z - 1) * (z - 1 / 2)) = 1 - 3 * z + 2 * z ^ 2 := by ring
      have h3 : (1 - 3 * z + 2 * z ^ 2) * (1 - 3 * z + 2 * z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hz12
      rw [hfacD, div_eq_mul_inv]
      linear_combination (2 * ((z - 1) * (z - 1 / 2)) * (1 - 3 * z + 2 * z ^ 2)⁻¹) * h1 +
        ((y - 1) * (1 - 3 * z + 2 * z ^ 2)⁻¹) * h2 + (y - 1) * h3
    rw [hev, sub_self]
  have hQP_E0 : E0UQ.U ∣ Q_P - E0UQ.V := by
    rw [E0UQ_V_eq, map_one]
    exact ⟨Polynomial.C (dinfQ * z), by simp only [Q_P]; ring⟩
  have hcop_zE0 : ∃ S₁ S₂ : Polynomial ℚ,
      S₁ * (Polynomial.X - Polynomial.C z) + S₂ * E0UQ.U = 1 := by
    have hEz : E0UQ.U.eval z ≠ 0 := by
      rw [← hE0P_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C]
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hDQ_ne (by have : z = 1 := sub_eq_zero.mp h1; simp [xQ, this])
      · exact hDQ_ne (by have : z = 1 / 2 := sub_eq_zero.mp h2; simp [xQ, this])
    have hd : (Polynomial.X - Polynomial.C z) ∣ E0UQ.U - Polynomial.C (E0UQ.U.eval z) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨K, hK⟩ := hd
    refine ⟨-Polynomial.C (E0UQ.U.eval z)⁻¹ * K, Polynomial.C (E0UQ.U.eval z)⁻¹, ?_⟩
    have hinv : Polynomial.C (E0UQ.U.eval z)⁻¹ * Polynomial.C (E0UQ.U.eval z) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hEz, map_one]
    linear_combination Polynomial.C (E0UQ.U.eval z)⁻¹ * hK + hinv
  obtain ⟨Sz, SE, hcopzE⟩ := hcop_zE0
  have hmul_id : pointIdeal z y * E0UQ.toIdeal = mumfordIdeal ((Polynomial.X - Polynomial.C z) * E0UQ.U) Q_P := by
    rw [pointIdeal_eq_mumfordIdeal, ChartUQ.toIdeal]
    exact mumfordIdeal_mul_of_coprime (S₁ := Sz) (S₂ := SE) (S₃ := 0) hQP_z hQP_E0
      ⟨-Polynomial.C (16 : ℚ) * pP.U, by linear_combination -hfac_QP⟩
      (by rw [zero_mul, add_zero]; exact hcopzE)
  have hrel : IdealEquiv (pointIdeal z y * E0UQ.toIdeal) pP.toIdeal := by
    rw [hmul_id]
    exact mumfordIdeal_reduce (c := 16) (by norm_num) pP.U_monic.ne_zero hfac_QP hQP_V
  have hlogP : logOmega pP.toChartU = 0 := by
    have h := logOmega_eq_of_idealEquiv_mul hrank (pointIdeal_ne_bot z y) hrel
    rw [E0UQ_toChartU, logOmega_E0U] at h
    exact h.symm
  -- Power series family parameterized by `w ∈ 3 ℤ_[3]`
  have h16_ne : PadicInt.toZMod (-16 : Z3) ≠ 0 := by
    rw [map_neg, map_ofNat]; decide
  set XS : PowerSeries Z3 := formalInvSeries (-16) 48 (-48) 16 1 h16_ne
  have hXS0 : PowerSeries.constantCoeff XS = 0 :=
    constantCoeff_formalInvSeries (-16) 48 (-48) 16 1 h16_ne
  have hXS_eq : fwEvalR XS = PowerSeries.X ^ 2 := by
    have h := formalInvSeries_eq (-16) 48 (-48) 16 1 h16_ne
    have hC16 : PowerSeries.C (-16 : Z3) = -16 := by rw [map_neg, map_ofNat]
    have hC48 : PowerSeries.C (48 : Z3) = 48 := map_ofNat _ 48
    have hCm48 : PowerSeries.C (-48 : Z3) = -48 := by rw [map_neg, map_ofNat]
    have hC16p : PowerSeries.C (16 : Z3) = 16 := map_ofNat _ 16
    have hC1 : PowerSeries.C (1 : Z3) = 1 := map_one _
    rw [hC16, hC48, hCm48, hC16p, hC1] at h
    unfold fwEvalR
    linear_combination h
  have hXS_deriv : fwDerivR XS * PowerSeries.derivative XS = 2 * PowerSeries.X := by
    have h := deriv_formalInvSeries (-16) 48 (-48) 16 1 h16_ne
    dsimp only at h
    have hC16 : PowerSeries.C (-16 : Z3) = -16 := by rw [map_neg, map_ofNat]
    have hC48 : PowerSeries.C (48 : Z3) = 48 := map_ofNat _ 48
    have hCm48 : PowerSeries.C (-48 : Z3) = -48 := by rw [map_neg, map_ofNat]
    have hC16p : PowerSeries.C (16 : Z3) = 16 := map_ofNat _ 16
    have hC1 : PowerSeries.C (1 : Z3) = 1 := map_one _
    rw [hC16, hC48, hCm48, hC16p, hC1] at h
    unfold fwDerivR
    linear_combination h
  have hXS_eval : eval3 XS wZ = xZ :=
    eval3_formalInvSeries_eq (-16) 48 (-48) 16 1 h16_ne hwZ_lt hxZ_lt (by
      unfold fwEvalR at hwxZ; linear_combination -hwxZ)
  have hXS_ne : XS ≠ 0 := fun h0 => by
    have h := (coeff_formalInvSeries_low (-16) 48 (-48) 16 1 h16_ne).2.1
    rw [show formalInvSeries (-16) 48 (-48) 16 1 h16_ne = XS from rfl, h0, map_zero] at h
    have hm := congrArg PadicInt.toZMod h
    have h2 : PadicInt.toZMod (-16 : Z3) = 2 := by rw [map_neg, map_ofNat]; decide
    rw [map_zero, toZMod_invUnitZ3_of_eq_two h2 h16_ne] at hm
    exact (by decide : (0 : ZMod 3) ≠ 2) hm
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  have hDPS_mod : PadicInt.toZMod (PowerSeries.constantCoeff ((XS - 1) * (XS - 2))) = 2 := by
    simp only [map_mul, map_sub, map_one, map_ofNat, hXS0, map_zero]; decide
  have hDPS_ne : PadicInt.toZMod (PowerSeries.constantCoeff ((XS - 1) * (XS - 2))) ≠ 0 := by
    rw [hDPS_mod]; decide
  set invDPS : PowerSeries Z3 := invUnitPS hDPS_ne
  have hinvDPS_mod : PadicInt.toZMod (PowerSeries.constantCoeff invDPS) = 2 :=
    toZMod_constantCoeff_invUnitPS_of_eq_two hDPS_mod hDPS_ne
  set U1S := cInfU1 XS PowerSeries.X inv2PS invDPS
  set U0S := cInfU0 XS PowerSeries.X inv2PS invDPS
  set V1S := cInfV1 XS PowerSeries.X inv2PS invDPS
  set V0S := cInfV0 XS PowerSeries.X inv2PS invDPS
  have hU1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff U1S) = 0 := by
    simp only [U1S, cInfU1, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hU0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff U0S) = 2 := by
    simp only [U0S, cInfU0, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hV1S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V1S) = 0 := by
    simp only [V1S, cInfV1, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hV0S_mod : PadicInt.toZMod (PowerSeries.constantCoeff V0S) = 1 := by
    simp only [V0S, cInfV0, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, map_zero,
      toZMod_inv2Z3, hinvDPS_mod]; decide
  have hdvdPS := cInf_dvd_of_domain XS PowerSeries.X inv2PS invDPS hXS_ne h2PS
    (mul_invUnitPS hDPS_ne) hXS_eq.symm
  have hchart := chartU_roots_log_eq U1S U0S V1S V0S hU1S_mod hU0S_mod hV1S_mod hV0S_mod
    hdvdPS hwZ_lt
  have hinvDPS_eval : eval3 invDPS wZ = invDZ := by
    have he : eval3 ((XS - 1) * (XS - 2)) wZ = (xZ - 1) * (xZ - 2) := by
      rw [eval3_eq_hom _ hwZ_lt]
      simp only [map_mul, map_sub, map_one, map_ofNat]
      rw [← eval3_eq_hom _ hwZ_lt, hXS_eval]
    exact eval3_invUnitPS_eq hDPS_ne hwZ_lt he hDZ_ne
  have hU1S_eval : eval3 U1S wZ = u1Z := by
    have hC : eval3Hom hwZ_lt inv2PS = inv2Z3 := eval3_C inv2Z3 wZ
    have hX : eval3Hom hwZ_lt PowerSeries.X = wZ := eval3_X wZ
    have hXS_h : eval3Hom hwZ_lt XS = xZ := (eval3_eq_hom _ hwZ_lt).symm.trans hXS_eval
    have hD_h : eval3Hom hwZ_lt invDPS = invDZ := (eval3_eq_hom _ hwZ_lt).symm.trans hinvDPS_eval
    rw [eval3_eq_hom _ hwZ_lt]
    simp only [U1S, u1Z, cInfU1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hC, hX, hXS_h, hD_h]
  have hU0S_eval : eval3 U0S wZ = u0Z := by
    have hC : eval3Hom hwZ_lt inv2PS = inv2Z3 := eval3_C inv2Z3 wZ
    have hX : eval3Hom hwZ_lt PowerSeries.X = wZ := eval3_X wZ
    have hXS_h : eval3Hom hwZ_lt XS = xZ := (eval3_eq_hom _ hwZ_lt).symm.trans hXS_eval
    have hD_h : eval3Hom hwZ_lt invDPS = invDZ := (eval3_eq_hom _ hwZ_lt).symm.trans hinvDPS_eval
    rw [eval3_eq_hom _ hwZ_lt]
    simp only [U0S, u0Z, cInfU0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      hC, hX, hXS_h, hD_h]
  have hpq_eq : rootsToChartU (eval3 U1S wZ) (eval3 U0S wZ)
      (by rw [toZMod_eval3 _ hwZ_lt, hU1S_mod]) (by rw [toZMod_eval3 _ hwZ_lt, hU0S_mod]) =
      pP.toChartU := by
    apply ChartU.ext
    · unfold ChartUQ.toChartU rootsToChartU; dsimp only; rw [hU1S_eval, hU0S_eval, hu1_r, hu0_r]
    · unfold ChartUQ.toChartU rootsToChartU; dsimp only; rw [hU1S_eval, hU0S_eval, hu1_r, hu0_r]
  have hp0_eq : rootsToChartU (PowerSeries.constantCoeff U1S) (PowerSeries.constantCoeff U0S)
      hU1S_mod hU0S_mod = E0U := by
    have hinv0 : PowerSeries.constantCoeff invDPS = inv2Z3 := by
      have h := congrArg PowerSeries.constantCoeff (mul_invUnitPS hDPS_ne)
      simp only [map_mul, map_sub, map_one, map_ofNat, hXS0] at h
      have h2 := two_mul_inv2Z3
      linear_combination inv2Z3 * h - PowerSeries.constantCoeff invDPS * h2
    have h8 : (8 : Z3) * inv2Z3 ^ 3 = 1 := by
      calc (8 : Z3) * inv2Z3 ^ 3 = (2 * inv2Z3) ^ 3 := by ring
        _ = 1 := by rw [two_mul_inv2Z3, one_pow]
    have h16 : (16 : Z3) * inv2Z3 ^ 4 = 1 := by
      calc (16 : Z3) * inv2Z3 ^ 4 = (2 * inv2Z3) ^ 4 := by ring
        _ = 1 := by rw [two_mul_inv2Z3, one_pow]
    have hc1 : PowerSeries.constantCoeff U1S = -(1 + inv2Z3) := by
      simp only [U1S, cInfU1, inv2PS, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, hinv0]
      linear_combination -3 * inv2Z3 * h8 - two_mul_inv2Z3
    have hc0 : PowerSeries.constantCoeff U0S = inv2Z3 := by
      simp only [U0S, cInfU0, inv2PS, map_add, map_sub, map_mul, map_pow, map_ofNat,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hXS0, hinv0]
      linear_combination inv2Z3 * h16
    apply rootsToChartU_eq_of_sum_prod
    · simp only [E0U, hc1]; ring
    · simp only [E0U, hc0, one_mul]
  dsimp only at hchart
  rw [hpq_eq, hp0_eq, log0_E0U, sub_zero, log1_E0U, sub_zero] at hchart
  -- Prove the 2-line cleared Abel identity for `(U1S, U0S, V1S, V0S)`
  have hspecPS := cInf_spec XS PowerSeries.X inv2PS invDPS h2PS (mul_invUnitPS hDPS_ne) hXS_eq.symm
  dsimp only at hspecPS
  set dinfS := 2 * (PowerSeries.X - XS ^ 3) * invDPS
  set E0S : Polynomial (PowerSeries Z3) := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2PS)
  set PS : Polynomial (PowerSeries Z3) := Polynomial.C XS + Polynomial.C dinfS * E0S
  set US : Polynomial (PowerSeries Z3) :=
    Polynomial.X ^ 2 + Polynomial.C U1S * Polynomial.X + Polynomial.C U0S
  set VS : Polynomial (PowerSeries Z3) := Polynomial.C V1S * Polynomial.X + Polynomial.C V0S
  set dtS : PowerSeries Z3 := XS * PowerSeries.derivative dinfS - PowerSeries.derivative XS * dinfS
  have hE0_const : polyDerivPS E0S = 0 := by
    have hmap : E0S = ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2Z3) : Polynomial Z3).map
        PowerSeries.C := by
      simp [E0S, inv2PS, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_C]
    rw [hmap, polyDerivPS_const_poly]
  have hE0_ne : E0S ≠ 0 := fun h0 => by
    have he := congrArg (Polynomial.eval 0) h0
    simp only [E0S, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_zero, zero_sub, neg_mul, neg_neg, one_mul] at he
    rw [he, mul_zero] at h2PS
    exact zero_ne_one h2PS
  have hPS_d : polyDerivPS PS =
      Polynomial.C (PowerSeries.derivative XS) + Polynomial.C (PowerSeries.derivative dinfS) * E0S := by
    simp only [PS, polyDerivPS_add, polyDerivPS_mul, polyDerivPS_C, hE0_const, mul_zero, add_zero]
  have hdiff_fac : 2 * Polynomial.C dtS * PS =
      Polynomial.C (16 * XS) * (Polynomial.C (PowerSeries.derivative XS) * US +
        Polynomial.C XS * (Polynomial.C XS * Polynomial.X - 1) *
          (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
           Polynomial.C (PowerSeries.derivative U0S))) := by
    have hd := congrArg polyDerivPS hspecPS.1
    have hL : Polynomial.C XS * polyDerivPS (PS ^ 2 - Polynomial.C (XS ^ 2) * fCurvePoly (PowerSeries Z3)) -
        2 * Polynomial.C (PowerSeries.derivative XS) *
          (PS ^ 2 - Polynomial.C (XS ^ 2) * fCurvePoly (PowerSeries Z3)) =
        2 * Polynomial.C dtS * PS * E0S := by
      have hdX2 : PowerSeries.derivative (XS ^ 2) = 2 * XS * PowerSeries.derivative XS := by
        rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
      rw [polyDerivPS_sub, polyDerivPS_sq, polyDerivPS_mul, polyDerivPS_C, polyDerivPS_fCurvePoly,
        mul_zero, add_zero, hPS_d, hdX2]
      have h1 : Polynomial.C XS * (Polynomial.C (PowerSeries.derivative XS) +
            Polynomial.C (PowerSeries.derivative dinfS) * E0S) -
          Polynomial.C (PowerSeries.derivative XS) * PS =
          Polynomial.C dtS * E0S := by
        simp only [PS, dtS, map_sub, map_mul]; ring
      simp only [map_pow, map_mul, map_ofNat]
      linear_combination 2 * PS * h1
    have hR : Polynomial.C XS * polyDerivPS (Polynomial.C (16 * XS) * (Polynomial.C XS * Polynomial.X - 1) * E0S * US) -
        2 * Polynomial.C (PowerSeries.derivative XS) *
          (Polynomial.C (16 * XS) * (Polynomial.C XS * Polynomial.X - 1) * E0S * US) =
        Polynomial.C (16 * XS) * (Polynomial.C (PowerSeries.derivative XS) * US +
          Polynomial.C XS * (Polynomial.C XS * Polynomial.X - 1) *
            (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
             Polynomial.C (PowerSeries.derivative U0S))) * E0S := by
      have hd16 : PowerSeries.derivative (16 * XS) = 16 * PowerSeries.derivative XS := by
        rw [show (16 : PowerSeries Z3) = PowerSeries.C 16 from (map_ofNat PowerSeries.C 16).symm,
          Derivation.leibniz, PowerSeries.derivative_C]
        simp only [smul_eq_mul, mul_zero, add_zero, map_ofNat]
      have hdXZ : polyDerivPS (Polynomial.C XS * Polynomial.X - 1) =
          Polynomial.C (PowerSeries.derivative XS) * Polynomial.X := by
        rw [polyDerivPS_sub, polyDerivPS_mul, polyDerivPS_C,
          show (Polynomial.X : Polynomial (PowerSeries Z3)) = (Polynomial.X : Polynomial Z3).map PowerSeries.C by simp,
          show (1 : Polynomial (PowerSeries Z3)) = (1 : Polynomial Z3).map PowerSeries.C by simp,
          polyDerivPS_const_poly, polyDerivPS_const_poly]
        simp
      rw [polyDerivPS_mul, polyDerivPS_mul, polyDerivPS_mul, polyDerivPS_C, hd16, hdXZ,
        hE0_const, polyDerivPS_monic_quad U1S U0S]
      simp only [map_mul, map_ofNat]
      ring
    exact mul_right_cancel₀ hE0_ne (by
      have hcomb : Polynomial.C XS * polyDerivPS (PS ^ 2 - Polynomial.C (XS ^ 2) * fCurvePoly (PowerSeries Z3)) -
          2 * Polynomial.C (PowerSeries.derivative XS) *
            (PS ^ 2 - Polynomial.C (XS ^ 2) * fCurvePoly (PowerSeries Z3)) =
          Polynomial.C XS * polyDerivPS (Polynomial.C (16 * XS) * (Polynomial.C XS * Polynomial.X - 1) * E0S * US) -
          2 * Polynomial.C (PowerSeries.derivative XS) *
            (Polynomial.C (16 * XS) * (Polynomial.C XS * Polynomial.X - 1) * E0S * US) := by
        rw [hd, hspecPS.1]
      rw [hL, hR] at hcomb
      exact hcomb)
  have hRHS_poly : (Polynomial.C XS * Polynomial.X - 1) *
      (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
       Polynomial.C (PowerSeries.derivative U0S)) =
      Polynomial.C (XS * PowerSeries.derivative U1S) * Polynomial.X ^ 2 +
      Polynomial.C (XS * PowerSeries.derivative U0S - PowerSeries.derivative U1S) * Polynomial.X +
      Polynomial.C (-PowerSeries.derivative U0S) := by
    simp only [map_mul, map_sub, map_neg]; ring
  have hdt_fw : dtS * fwDerivR XS = 16 * XS * (1 + XS * U1S + XS ^ 2 * U0S) := by
    have hP_eval : XS ^ 2 * (PS.coeff 0) + XS * (PS.coeff 1) + PS.coeff 2 = PowerSeries.X := by
      have hd_clr : dinfS * ((XS - 1) * (XS - 2)) = 2 * (PowerSeries.X - XS ^ 3) := by
        simp only [dinfS]
        have h := mul_invUnitPS hDPS_ne
        linear_combination 2 * (PowerSeries.X - XS ^ 3) * h
      have hc2P : PS.coeff 2 = dinfS := by
        simp [PS, E0S, mul_sub, sub_mul, Polynomial.coeff_X]
      have hc1P : PS.coeff 1 = -dinfS * (1 + inv2PS) := by
        simp [PS, E0S, mul_sub, sub_mul, mul_add, Polynomial.coeff_X]; ring
      have hc0P : PS.coeff 0 = XS + dinfS * inv2PS := by
        simp [PS, E0S, mul_sub, sub_mul, Polynomial.coeff_X]
      rw [hc2P, hc1P, hc0P]
      linear_combination inv2PS * hd_clr + (XS - 1) * dinfS * h2PS +
        (PowerSeries.X - XS ^ 3) * h2PS
    have hU_eval : XS ^ 2 * (US.coeff 0) + XS * (US.coeff 1) + US.coeff 2 =
        1 + XS * U1S + XS ^ 2 * U0S := by
      simp [US, Polynomial.coeff_X_pow, Polynomial.coeff_X]; ring
    have hRHS_eval : XS ^ 2 * ((Polynomial.C XS * Polynomial.X - 1) *
          (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
           Polynomial.C (PowerSeries.derivative U0S))).coeff 0 +
        XS * ((Polynomial.C XS * Polynomial.X - 1) *
          (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
           Polynomial.C (PowerSeries.derivative U0S))).coeff 1 +
        ((Polynomial.C XS * Polynomial.X - 1) *
          (Polynomial.C (PowerSeries.derivative U1S) * Polynomial.X +
           Polynomial.C (PowerSeries.derivative U0S))).coeff 2 = 0 := by
      rw [hRHS_poly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      ring
    have h2X : 2 * dtS * PowerSeries.X =
        16 * XS * PowerSeries.derivative XS * (1 + XS * U1S + XS ^ 2 * U0S) := by
      have hdiff' := hdiff_fac
      rw [mul_assoc (Polynomial.C XS) (Polynomial.C XS * Polynomial.X - 1)] at hdiff'
      have hc0 := congrArg (fun P => P.coeff 0) hdiff'
      have hc1 := congrArg (fun P => P.coeff 1) hdiff'
      have hc2 := congrArg (fun P => P.coeff 2) hdiff'
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul,
        mul_assoc] at hc0 hc1 hc2
      linear_combination XS ^ 2 * hc0 + XS * hc1 + hc2 - 2 * dtS * hP_eval +
        16 * XS * PowerSeries.derivative XS * hU_eval + 16 * XS ^ 2 * hRHS_eval
    have hmul : (2 * PowerSeries.X) * (dtS * fwDerivR XS) =
        (2 * PowerSeries.X) * (16 * XS * (1 + XS * U1S + XS ^ 2 * U0S)) := by
      calc (2 * PowerSeries.X) * (dtS * fwDerivR XS)
          = (2 * dtS * PowerSeries.X) * fwDerivR XS := by ring
        _ = 16 * XS * (fwDerivR XS * PowerSeries.derivative XS) *
              (1 + XS * U1S + XS ^ 2 * U0S) := by rw [h2X]; ring
        _ = (2 * PowerSeries.X) * (16 * XS * (1 + XS * U1S + XS ^ 2 * U0S)) := by
            rw [hXS_deriv]; ring
    have h2X_ne : (2 * PowerSeries.X : PowerSeries Z3) ≠ 0 := fun h0 => by
      have h1 := congrArg (PowerSeries.coeff 1) h0
      simp only [map_zero] at h1
      have h21 : PowerSeries.coeff 1 (2 * PowerSeries.X : PowerSeries Z3) = 2 := by
        rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        simp
      rw [h21] at h1
      have hm := congrArg PadicInt.toZMod h1
      rw [map_ofNat, map_zero] at hm
      exact (by decide : (2 : ZMod 3) ≠ 0) hm
    exact mul_left_cancel₀ h2X_ne hmul
  have hdiff_UV : 2 * Polynomial.C dtS * (Polynomial.C dinfS * US - Polynomial.C XS * VS) =
      Polynomial.C (16 * XS) * (Polynomial.C (PowerSeries.derivative XS) * US +
        Polynomial.C XS * (Polynomial.C (XS * PowerSeries.derivative U1S) * Polynomial.X ^ 2 +
          Polynomial.C (XS * PowerSeries.derivative U0S - PowerSeries.derivative U1S) * Polynomial.X +
          Polynomial.C (-PowerSeries.derivative U0S))) := by
    rw [← hspecPS.2, ← hRHS_poly, ← mul_assoc (Polynomial.C XS)]
    exact hdiff_fac
  have he12 : 8 * XS * (XS * PowerSeries.derivative U0S - (1 + XS * U1S) * PowerSeries.derivative U1S) +
        dtS * V1S = 0 ∧
      -8 * XS * (PowerSeries.derivative U0S + XS * U0S * PowerSeries.derivative U1S) +
        dtS * V0S = 0 := by
    have hc2 := congrArg (fun P => P.coeff 2) hdiff_UV
    have hc1 := congrArg (fun P => P.coeff 1) hdiff_UV
    have hc0 := congrArg (fun P => P.coeff 0) hdiff_UV
    have h2C : (2 : Polynomial (PowerSeries Z3)) * Polynomial.C dtS = Polynomial.C (2 * dtS) := by
      rw [map_mul, map_ofNat]
    rw [h2C] at hc2 hc1 hc0
    simp only [US, VS, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have h2XS_ne : (2 * XS : PowerSeries Z3) ≠ 0 := mul_ne_zero (by
      intro h0
      have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
      rw [map_ofNat, map_ofNat, map_zero, map_zero] at hm
      exact (by decide : (2 : ZMod 3) ≠ 0) hm) hXS_ne
    constructor
    · apply mul_left_cancel₀ h2XS_ne
      rw [mul_zero]
      linear_combination -(hc1 - U1S * hc2)
    · apply mul_left_cancel₀ h2XS_ne
      rw [mul_zero]
      linear_combination -(hc0 - U0S * hc2)
  have hqabel := quad_abel_inf he12.1 he12.2
  have hR0_ne : 8 * (1 + XS * U1S + XS ^ 2 * U0S) ≠ 0 := by
    intro h0
    have hm := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, map_zero, hXS0,
      zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hm
    exact (by decide : (8 : ZMod 3) * 1 ≠ 0) hm
  have hres_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U1S U0S V1S V0S)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hU1S_mod, hU0S_mod, hV1S_mod, hV0S_mod]
    decide
  have hfw'_ne : PadicInt.toZMod (PowerSeries.constantCoeff (fwDerivR XS)) ≠ 0 := by
    simp only [fwDerivR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hXS0, map_zero]
    decide
  have hom0 : omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      fwDerivR XS = -2 * XS * quadRes U1S U0S V1S V0S := by
    have hmul : (8 * (1 + XS * U1S + XS ^ 2 * U0S)) * XS *
        (omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
          fwDerivR XS + 2 * XS * quadRes U1S U0S V1S V0S) = 0 := by
      linear_combination fwDerivR XS * hqabel.1 - XS * quadRes U1S U0S V1S V0S * hdt_fw
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hR0_ne hXS_ne)
    linear_combination h0
  have hom1 : omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      fwDerivR XS = -2 * quadRes U1S U0S V1S V0S := by
    have hmul : (8 * (1 + XS * U1S + XS ^ 2 * U0S)) * XS *
        (omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
          fwDerivR XS + 2 * quadRes U1S U0S V1S V0S) = 0 := by
      linear_combination fwDerivR XS * hqabel.2 - quadRes U1S U0S V1S V0S * hdt_fw
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hR0_ne hXS_ne)
    linear_combination h0
  have hf0 : PowerSeries.C inv2Z3 *
      omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      invUnitPS hres_ne = -XS * invUnitPS hfw'_ne := by
    have h1 := mul_invUnitPS hres_ne
    have h2 := mul_invUnitPS hfw'_ne
    have hmul := congrArg (fun G => inv2PS * invUnitPS hres_ne * invUnitPS hfw'_ne * G) hom0
    change inv2PS * omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      invUnitPS hres_ne = -XS * invUnitPS hfw'_ne
    linear_combination hmul -
      inv2PS * omega0Num (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
        invUnitPS hres_ne * h2 -
      XS * invUnitPS hfw'_ne * h1 -
      XS * invUnitPS hfw'_ne * quadRes U1S U0S V1S V0S * invUnitPS hres_ne * h2PS
  have hf1 : PowerSeries.C inv2Z3 *
      omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S) V1S V0S *
      invUnitPS hres_ne = -invUnitPS hfw'_ne := by
    have h1 := mul_invUnitPS hres_ne
    have h2 := mul_invUnitPS hfw'_ne
    have hmul := congrArg (fun G => inv2PS * invUnitPS hres_ne * invUnitPS hfw'_ne * G) hom1
    change inv2PS * omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S)
      V1S V0S * invUnitPS hres_ne = -invUnitPS hfw'_ne
    linear_combination hmul -
      inv2PS * omega1Num U1S U0S (PowerSeries.derivative U1S) (PowerSeries.derivative U0S)
        V1S V0S * invUnitPS hres_ne * h2 -
      invUnitPS hfw'_ne * h1 -
      invUnitPS hfw'_ne * quadRes U1S U0S V1S V0S * invUnitPS hres_ne * h2PS
  have hint0 : intEval3 (-(PowerSeries.C aChab * XS + 1) * invUnitPS hfw'_ne) wZ = 0 := by
    have hcomb : -(PowerSeries.C aChab * XS + 1) * invUnitPS hfw'_ne =
        PowerSeries.C aChab * (-XS * invUnitPS hfw'_ne) + (-invUnitPS hfw'_ne) := by ring
    rw [hcomb, intEval3_add _ _ hwZ_lt, intEval3_C_mul _ _ hwZ_lt, ← hf0, ← hf1,
      ← hchart.1, ← hchart.2]
    exact hlogP
  have hunit : IsUnit (PowerSeries.constantCoeff (-(PowerSeries.C aChab * XS + 1) *
      invUnitPS hfw'_ne)) := by
    apply isUnit_of_toZMod_ne_zero
    have hfw'_m : PadicInt.toZMod (PowerSeries.constantCoeff (fwDerivR XS)) = 2 := by
      simp only [fwDerivR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hXS0, map_zero]
      decide
    have hinv_m : PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hfw'_ne)) = 2 :=
      toZMod_constantCoeff_invUnitPS_of_eq_two hfw'_m hfw'_ne
    simp only [map_mul, map_neg, map_add, map_one, PowerSeries.constantCoeff_C, hXS0,
      map_zero, mul_zero, zero_add, hinv_m]
    decide
  have hwZ0 : wZ = 0 := intEval3_eq_zero_imp hwZ_lt hunit hint0
  have hxZ0 : xZ = 0 := by
    rw [← hXS_eval, hwZ0, eval3_at_zero, hXS0]
  have hxQ0 : xQ = 0 := by
    have h : (xQ : Q3) = 0 := by
      change (xZ : Q3) = 0; rw [hxZ0, PadicInt.coe_zero]
    exact Rat.cast_injective (α := Q3) (by simpa using h)
  exact hxQ_ne hxQ0

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
