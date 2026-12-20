import Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture.Synthesis

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

/- The four complete sums cost 156 q². The box bound on the form is 224 X².
   The two-frequency analysis uses the verified GridNorms input. The local
   choice uses the argument of p60src and ji-jia for the parameter 11 lift.
   The divisor bound is the one credited to Eric Naslund in Elementary. -/

open Pos39Count Pos39Scale

theorem Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture : (by
  classical
  exact ∃ M₀ : ℕ, ∀ w x y z : ℤ,
    (M₀ : ℤ) ≤ w → (M₀ : ℤ) ≤ x → (M₀ : ℤ) ≤ y → (M₀ : ℤ) ≤ z →
    w ≤ 2 * x → w ≤ 2 * y → w ≤ 2 * z →
    x ≤ 2 * w → x ≤ 2 * y → x ≤ 2 * z →
    y ≤ 2 * w → y ≤ 2 * x → y ≤ 2 * z →
    z ≤ 2 * w → z ≤ 2 * x → z ≤ 2 * y →
    Even (w + x + y + z) →
    ∃ w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℤ,
      0 < w₁ ∧ 0 < x₁ ∧ 0 < y₁ ∧ 0 < z₁ ∧
      0 < w₂ ∧ 0 < x₂ ∧ 0 < y₂ ∧ 0 < z₂ ∧
      3 ≤ w₁ ^ 2 + 3 * x₁ ^ 2 + 13 * y₁ ^ 2 + 39 * z₁ ^ 2 ∧
      (w₁ ^ 2 + 3 * x₁ ^ 2 + 13 * y₁ ^ 2 + 39 * z₁ ^ 2).natAbs.Prime ∧
      3 ≤ w₂ ^ 2 + 3 * x₂ ^ 2 + 13 * y₂ ^ 2 + 39 * z₂ ^ 2 ∧
      (w₂ ^ 2 + 3 * x₂ ^ 2 + 13 * y₂ ^ 2 + 39 * z₂ ^ 2).natAbs.Prime ∧
      w₁ + w₂ = w ∧ x₁ + x₂ = x ∧ y₁ + y₂ = y ∧ z₁ + z₂ = z) := by
  obtain ⟨N,hN,H⟩ := Pos39Scale.uniform
  refine ⟨N,?_⟩
  intro w x y z hw hx hy hz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he
  let X := min (min w.toNat x.toNat) (min y.toNat z.toNat)
  have hX : N ≤ X := by unfold X; omega
  have ht : Target X w.toNat x.toNat y.toNat z.toNat := by
    constructor <;> unfold X <;> omega
  have hp : Pos39Factor.balancedParity (w.toNat,x.toNat,y.toNat,z.toNat) := by
    simp only [Pos39Factor.balancedParity,Int.toNat_of_nonneg (by omega : 0 ≤ w),
      Int.toNat_of_nonneg (by omega : 0 ≤ x),Int.toNat_of_nonneg (by omega : 0 ≤ y),
      Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    exact he
  obtain ⟨⟨a,b,c,d⟩,hv,ha,pa,hb,pb⟩ := H X _ _ _ _ hX ht hp
  simp only [cells,Finset.mem_product,Finset.mem_Icc] at hv
  have lift (r s t u : ℕ) (hl : 3 ≤ Pos39Block.Q r s t u) (pr : (Pos39Block.Q r s t u).Prime) :
      3 ≤ (r:ℤ)^2+3*(s:ℤ)^2+13*(t:ℤ)^2+39*(u:ℤ)^2 ∧
      ((r:ℤ)^2+3*(s:ℤ)^2+13*(t:ℤ)^2+39*(u:ℤ)^2).natAbs.Prime := by
    have e : (r:ℤ)^2+3*(s:ℤ)^2+13*(t:ℤ)^2+39*(u:ℤ)^2 = (Pos39Block.Q r s t u:ℤ) := by
      simp [Pos39Block.Q]
    rw [e,Int.natAbs_natCast]
    exact ⟨by exact_mod_cast hl,pr⟩
  have h := lift a b c d ha pa
  have h' := lift (w.toNat-a) (x.toNat-b) (y.toNat-c) (z.toNat-d) hb pb
  exact ⟨a,b,c,d,↑(w.toNat-a),↑(x.toNat-b),↑(y.toNat-c),↑(z.toNat-d),
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    h.1,h.2,h'.1,h'.2,by omega,by omega,by omega,by omega⟩
