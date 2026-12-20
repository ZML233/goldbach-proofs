import Mathlib
import Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture.Synthesis

/- SPDX-License-Identifier: Apache-2.0
   Positive-box double prime count by a finite two-frequency decomposition.
   The GrhGoldbachExceptionDensity and BwSphereMeanSquare character
   estimates are used with the fixed Main theorem. The local construction
   adapts the Goldbach community's parameter 11 Lift argument (p60src,
   ji-jia). The divisor estimates follow the Eric Naslund argument in
   FixedModulusZeroClassSquare. See also the source notes in Elementary,
   GridNorms and Counting. -/

open Pos15Count Pos15Scale

theorem Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture : (by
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
      3 ≤ w₁ ^ 2 + x₁ ^ 2 + 15 * y₁ ^ 2 + 15 * z₁ ^ 2 ∧
      (w₁ ^ 2 + x₁ ^ 2 + 15 * y₁ ^ 2 + 15 * z₁ ^ 2).natAbs.Prime ∧
      3 ≤ w₂ ^ 2 + x₂ ^ 2 + 15 * y₂ ^ 2 + 15 * z₂ ^ 2 ∧
      (w₂ ^ 2 + x₂ ^ 2 + 15 * y₂ ^ 2 + 15 * z₂ ^ 2).natAbs.Prime ∧
      w₁ + w₂ = w ∧ x₁ + x₂ = x ∧ y₁ + y₂ = y ∧ z₁ + z₂ = z) := by
  obtain ⟨N,hN,H⟩ := Pos15Scale.uniform
  refine ⟨N,?_⟩
  intro w x y z hw hx hy hz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he
  let X := min (min w.toNat x.toNat) (min y.toNat z.toNat)
  have hX : N ≤ X := by unfold X; omega
  have ht : Target X w.toNat x.toNat y.toNat z.toNat := by
    constructor <;> unfold X <;> omega
  have hp : Pos15Factor.balancedParity (w.toNat,x.toNat,y.toNat,z.toNat) := by
    simp only [Pos15Factor.balancedParity,Int.toNat_of_nonneg (by omega : 0 ≤ w),
      Int.toNat_of_nonneg (by omega : 0 ≤ x),Int.toNat_of_nonneg (by omega : 0 ≤ y),
      Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    exact he
  obtain ⟨⟨a,b,c,d⟩,hv,ha,pa,hb,pb⟩ := H X _ _ _ _ hX ht hp
  simp only [cells,Finset.mem_product,Finset.mem_Icc] at hv
  have lift (r s t u : ℕ) (hl : 3 ≤ Pos15Block.Q r s t u) (pr : (Pos15Block.Q r s t u).Prime) :
      3 ≤ (r:ℤ)^2+(s:ℤ)^2+15*(t:ℤ)^2+15*(u:ℤ)^2 ∧
      ((r:ℤ)^2+(s:ℤ)^2+15*(t:ℤ)^2+15*(u:ℤ)^2).natAbs.Prime := by
    have e : (r:ℤ)^2+(s:ℤ)^2+15*(t:ℤ)^2+15*(u:ℤ)^2 = (Pos15Block.Q r s t u:ℤ) := by
      simp [Pos15Block.Q]
    rw [e,Int.natAbs_natCast]
    exact ⟨by exact_mod_cast hl,pr⟩
  have h := lift a b c d ha pa
  have h' := lift (w.toNat-a) (x.toNat-b) (y.toNat-c) (z.toNat-d) hb pb
  exact ⟨a,b,c,d,↑(w.toNat-a),↑(x.toNat-b),↑(y.toNat-c),↑(z.toNat-d),
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    h.1,h.2,h'.1,h'.2,by omega,by omega,by omega,by omega⟩
