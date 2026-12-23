import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Goldbach.BsdClosureHwQuad

open WeierstrassCurve Conjectures.Bsd.SeedTests.HW

/- At most two affine points lie above each x. Together with the point at
infinity this yields the weak trace bound needed in the closed half-plane. -/
private lemma coarseTrace {K : Type*} [Field K] [Finite K] (W : Affine K) :
    |(Nat.card K : ℝ) + 1 - (Nat.card W.Point : ℝ)| ≤ Nat.card K := by
  classical
  let P : K → W.Point := fun x => Classical.epsilon (fun p : W.Point => p.xRep = ![x,1])
  let f : Option (K × Bool) → W.Point :=
    fun t => t.elim 0 (fun q => if q.2 then P q.1 else -P q.1)
  have sur : Function.Surjective f := by
    intro q
    cases q with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have e : (P x).xRep = ![x,1] :=
        Classical.epsilon_spec (p := fun p : W.Point => p.xRep = ![x,1])
          ⟨.some x y h, rfl⟩
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
          (P := Affine.Point.some x y h) (Q := P x) e.symm with eq | eq
      · exact ⟨some (x,true), eq.symm⟩
      · exact ⟨some (x,false), eq.symm⟩
  let := Fintype.ofFinite K
  let : Finite W.Point := Finite.of_surjective f sur
  have lo : 1 ≤ (Nat.card W.Point : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.card W.Point from Nat.card_pos)
  have hc : Nat.card (Option (K × Bool)) = Nat.card K * 2 + 1 := by
    simp [Nat.card_eq_fintype_card]
  have up : (Nat.card W.Point : ℝ) ≤ Nat.card K * 2 + 1 := by
    exact_mod_cast (Nat.card_le_card_of_surjective f sur).trans_eq hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Conjectures.Bsd.ClosureHwDenNe : (∀ (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ}, 1 ≤ s.re → Conjectures.Bsd.SeedTests.HW.den E p s ≠ 0) := by
  intro E p s hs
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re,
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have small := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den Conjectures.Bsd.SeedTests.HW.lp localPolynomial
  split_ifs <;> simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_sub]
  · let R := PadicInt p.val
    let W := ((E.baseChange (Padic p.val)).minimal R).reduction R
    have q : Nat.card (IsLocalRing.ResidueField R) = p.val := by
      rw [Nat.card_congr (PadicInt.residueField (p := p.val)).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    have := Finite.of_equiv (ZMod p.val) (PadicInt.residueField (p := p.val)).symm.toEquiv
    have ha := coarseTrace W.toAffine
    rw [q] at ha
    have goal := Conjectures.Goldbach.BsdClosureHwQuad hp ha hz
    rw [q]
    simpa only [map_sub, map_one, map_add, map_natCast, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast] using goal
  · intro h
    rw [← sub_eq_zero.mp h, norm_one] at small
    exact lt_irrefl _ small
  · intro h
    have eq : basePow p s = -1 := by linear_combination h
    rw [eq, norm_neg, norm_one] at small
    exact lt_irrefl _ small
  · exact one_ne_zero
