import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748ValuationMinimum : (∀ {F : Type} [Field F] (v : AddValuation F (WithTop ℤ)) (X Y Z : F)
    (i j k e r : ℤ), (e = 1 ∨ e = 2) →
    v X = ((3 * i : ℤ) : WithTop ℤ) →
    v Y = ((r + 3 * j : ℤ) : WithTop ℤ) →
    v Z = ((e - r + 3 * k : ℤ) : WithTop ℤ) → X + Y + Z = 0 →
    (3 ∣ r) ∧ 3 * i = r + 3 * j ∧ 3 * i < e - r + 3 * k ∨
    (3 ∣ r - e) ∧ 3 * i = e - r + 3 * k ∧ 3 * i < r + 3 * j ∨
    (3 ∣ 2 * r - e) ∧ r + 3 * j = e - r + 3 * k ∧ r + 3 * j < 3 * i) := by
  intro F _ v X Y Z i j k e r he hX hY hZ hsum
  have not_unique (x y z : F) {a : ℤ} (hx : v x = (a : WithTop ℤ))
      (h : x + y + z = 0) : ¬ (v x < v y ∧ v x < v z) := by
    rintro ⟨hy, hz⟩
    have hlt : v x < v (y + z) := (lt_min hy hz).trans_le (v.map_add y z)
    have hval := v.map_add_eq_of_lt_left hlt
    have hzero : x + (y + z) = 0 := by simpa only [add_assoc] using h
    rw [hzero, v.map_zero, hx] at hval
    exact WithTop.coe_ne_top hval.symm
  have ha := not_unique X Y Z hX hsum
  have hb := not_unique Y Z X hY (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
  have hc := not_unique Z X Y hZ (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
  rw [hX, hY, hZ] at ha hb hc
  simp only [WithTop.coe_lt_coe] at ha hb hc
  rcases he with he | he <;> omega
