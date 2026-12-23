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

private theorem admissibleShort (a b : ℤ) (h : 4*a^3 + 27*b^2 ≠ 0) :
    Admissible (shortCurve a b) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have d : (shortCurve a b).Δ = -16 * (4*a^3 + 27*b^2) := by
    simp only [shortCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [d]
  exact mul_ne_zero (by norm_num) h

theorem Conjectures.Goldbach.BsdClosureEcExistencePositive : (by classical exact ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (r : ℕ), 0 < r → ∀ (P : Fin r → ((Conjectures.Bsd.SeedECEnv.shortCurve a b).map (Int.castRingHom ℚ)).toAffine.Point), LinearIndependent ℤ P → ∃ E : Conjectures.Bsd.SeedECEnv.Env, E.Matches (Conjectures.Bsd.SeedECEnv.shortCurve a b) r) := by
  intro a b h r _ _ _
  exact envFor _ (admissibleShort a b h) r
