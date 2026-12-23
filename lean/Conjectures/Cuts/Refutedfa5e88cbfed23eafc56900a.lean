import Mathlib
import Conjectures.Bsd.ClosureSeedEcEnv
import Conjectures.Goldbach.Bsd386Hasse

open Conjectures.Bsd.SeedECEnv

/- The only information required of the angles is their cosine off a finite
set. Use the general finite-field theorem in the verified Bsd386Hasse. -/
private theorem envFor (W : WeierstrassCurve ℤ) (hW : Admissible W) (r : ℕ) :
    ∃ e : Env, e.Matches W r := by
  classical
  let bad : Finset Nat.Primes := (Finset.range (W.Δ.natAbs + 1)).subtype Nat.Prime
  have mem (p : Nat.Primes) : p ∈ bad ↔ p.val ≤ W.Δ.natAbs :=
    Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
  let e : Env :=
    { r := max 1 r
      r_pos := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
      rad := 1
      rad_ne := one_ne_zero
      bad := bad
      ell := ⟨11,by decide⟩
      ell_large := le_rfl
      C := max 100 W.Δ.natAbs
      C_large := le_max_left _ _
      bad_le := fun p hp => ((mem p).mp hp).trans (le_max_right _ _)
      θ := fun p => Real.arccos ((curveTrace W p : ℝ) / (2 * Real.sqrt p.val))
      flip := fun _ => false }
  refine ⟨e, ?_, ?_⟩
  · by_cases z : r = 0
    · exact Or.inl z
    exact Or.inr ⟨(max_eq_right (Nat.one_le_iff_ne_zero.mpr z)).symm, rfl⟩
  intro p hp
  have big : W.Δ.natAbs < p.val := lt_of_not_ge fun h => hp ((mem p).mpr h)
  have nd : ¬ (p.val : ℤ) ∣ W.Δ := fun d => big.not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hW.2.2.2) (Int.natCast_dvd.mp d))
  have : Fact p.val.Prime := ⟨p.property⟩
  let V := W.map (Int.castRingHom (ZMod p.val))
  have : V.IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    change (W.map _).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h => nd ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p.val).mp h)
  have : V.IsCharNeTwoNF := by
    constructor
    · change (Int.castRingHom (ZMod p.val)) W.a₁ = 0
      rw [hW.1,map_zero]
    · change (Int.castRingHom (ZMod p.val)) W.a₃ = 0
      rw [hW.2.2.1,map_zero]
  have bound := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF V
  rw [Nat.card_zmod] at bound
  have sq : (curveTrace W p : ℝ)^2 ≤ 4*(p.val : ℝ) := by
    have b : (curveTrace W p)^2 ≤ 4*(p.val : ℤ) := bound
    exact_mod_cast b
  have pos : 0 < 2 * Real.sqrt (p.val : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos))
  have le : |(curveTrace W p : ℝ)| ≤ 2 * Real.sqrt p.val := by
    nlinarith only [sq, sq_abs (curveTrace W p : ℝ), Real.sq_sqrt (Nat.cast_nonneg p.val),
      pos, abs_nonneg (curveTrace W p : ℝ)]
  have range' := abs_le.mp le
  change 2 * Real.sqrt p.val * Real.cos
    (Real.arccos ((curveTrace W p : ℝ) / (2 * Real.sqrt p.val))) = _
  rw [Real.cos_arccos ((le_div_iff₀ pos).mpr (by simpa using range'.1))
    ((div_le_one pos).mpr range'.2), mul_div_cancel₀ _ pos.ne']

private theorem invIntegerRe (z : ℤ) : ((z : ℂ)⁻¹).re ≤ 1 := by
  apply (Complex.re_le_norm _).trans
  rw [norm_inv, Complex.norm_intCast]
  by_cases hz : z = 0
  · simp [hz]
  have le : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  exact inv_le_one_of_one_le₀ le

private theorem incompatible (p : ℕ) (hp : 4 < p) (θ : ℝ) (F : Polynomial ℤ)
    (h : (F.eval₂ (Int.castRingHom ℂ) ((p : ℂ) ^ (-(0 : ℂ))))⁻¹ =
      1 - ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * ((p : ℂ) ^ (-(0 : ℂ))) +
      (p : ℂ) * ((p : ℂ) ^ (-(0 : ℂ))) ^ 2) : False := by
  simp only [neg_zero, Complex.cpow_zero, one_pow, mul_one, Polynomial.eval₂_at_one] at h
  have t := invIntegerRe (F.eval 1)
  change ((Int.castRingHom ℂ (F.eval 1))⁻¹).re ≤ 1 at t
  rw [h] at t
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.natCast_re] at t
  have hp' : (4:ℝ) < p := by exact_mod_cast hp
  have sq := Real.sq_sqrt (Nat.cast_nonneg p)
  have sp := Real.sqrt_nonneg (p : ℝ)
  have large : 2 < Real.sqrt p := by nlinarith only [sq,hp',sp]
  have ub := mul_le_mul_of_nonneg_left (Real.cos_le_one θ)
    (show 0 ≤ 2 * Real.sqrt p by positivity)
  nlinarith only [ub,t,sq, mul_pos (sub_pos.mpr large) (lt_trans (by norm_num : (0:ℝ) < 2) large)]

theorem Conjectures.Cuts.Refutedfa5e88cbfed23eafc56900a : ¬ (by
  classical
  exact
    ∀ (hec : Conjectures.Bsd.SeedECEnv.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ),
      (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ e : Conjectures.Bsd.SeedECEnv.Env,
        (r = 0 ∨ (r = e.r ∧ e.Untwisted)) ∧
        ∀ᶠ p : Nat.Primes in Filter.cofinite,
          (∀ s : ℂ,
            (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
             let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
             (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
            = 1 - ((2 * Real.sqrt p.val * Real.cos (e.angle p) : ℝ) : ℂ) * ((p.val : ℂ) ^ (-s)) + (p.val : ℂ) * ((p.val : ℂ) ^ (-s)) ^ 2) ∧
          ∃ a : ℤ, 2 * Real.sqrt p.val * Real.cos (e.angle p) = a) := by
  intro alleged
  have hex : Existence := fun W hW r _ _ => envFor W hW r
  let E : WeierstrassCurve ℚ := ⟨0,0,0,0,1⟩
  have : E.IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, _, good⟩ := alleged hex E 0 (by simp)
  have large : ∀ᶠ p : Nat.Primes in Filter.cofinite, 4 < p.val := by
    have h : ∀ᶠ m : ℕ in Filter.cofinite, 4 < m := by
      simp only [Filter.eventually_cofinite, not_lt]
      exact Set.finite_Iic _
    exact Subtype.val_injective.tendsto_cofinite.eventually h
  obtain ⟨p, hp, h⟩ := (large.and good).exists
  have : Fact p.val.Prime := ⟨p.property⟩
  exact incompatible p.val hp (e.angle p)
    ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)) (h.1 0)
