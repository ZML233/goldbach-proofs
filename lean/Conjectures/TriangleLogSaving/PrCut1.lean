import Mathlib

theorem Conjectures.TriangleLogSaving.PrCut1 : (open scoped Classical in
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
∀ (q : ℕ) (V : Finset ℕ),
  Nat.Prime q → Odd q →
  (∀ j ∈ V, ¬ q ∣ Nat.nth Nat.Prime j) →
  let D : ℕ := ∏ j ∈ V, Nat.nth Nat.Prime j
  (∑ j ∈ V, bit q j) % 2 = 0 ↔ ∃ x : ℕ, x < q ∧ (x * x) % q = D % q) := by
  classical
  intro bit q V hq _hodd hV D
  let : Fact q.Prime := ⟨hq⟩
  have sq (a : ℕ) :
      (∃ x : ℕ, x < q ∧ (x * x) % q = a % q) ↔ IsSquare (a : ZMod q) := by
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨x, ?_⟩
      rw [← Nat.cast_mul]
      exact ((ZMod.natCast_eq_natCast_iff' _ _ q).mpr hx).symm
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.val_lt, (ZMod.natCast_eq_natCast_iff' _ _ q).mp ?_⟩
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hx]
  have nz (j : ℕ) (hj : j ∈ V) : (Nat.nth Nat.Prime j : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ q).mp (hV j hj)
  have dn : (D : ZMod q) ≠ 0 := by
    unfold D
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr nz
  have mulprod (s : Finset ℕ) :
      legendreSym q (↑(∏ j ∈ s, Nat.nth Nat.Prime j) : ℤ) =
        ∏ j ∈ s, legendreSym q (Nat.nth Nat.Prime j) := by
    induction s using Finset.induction_on with
    | empty => simp [legendreSym.at_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Nat.cast_mul, legendreSym.mul, ih, Finset.prod_insert hi]
  have sign : legendreSym q D = (-1 : ℤ) ^ (∑ j ∈ V, bit q j) := by
    unfold D
    rw [mulprod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl ?_
    intro j hj
    unfold bit
    split_ifs with h
    · rw [pow_zero]
      exact (legendreSym.eq_one_iff' q (nz j hj)).mpr ((sq _).mp h)
    · rw [pow_one]
      exact (legendreSym.eq_neg_one_iff' q).mpr (mt (sq _).mpr h)
  rw [sq, ← legendreSym.eq_one_iff' q dn, sign,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1), Nat.even_iff]
