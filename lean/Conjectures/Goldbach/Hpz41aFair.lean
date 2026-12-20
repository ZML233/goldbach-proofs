import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz41aFair : (by
  classical
  exact
    ∀ (T : Finset ℕ) (a b : ℕ → ℚ),
      (∀ i ∈ T, 0 ≤ a i ∧ 0 ≤ b i) →
      let A := ∑ i ∈ T, a i
      let B := ∑ i ∈ T, b i
      0 < A → 0 < B →
        let G := fun S : Finset ℕ => |(∑ i ∈ S, a i) / A - (∑ i ∈ S, b i) / B|
        ∃ S : Finset ℕ, S ⊆ T ∧ (∀ U : Finset ℕ, U ⊆ T → G U ≤ G S) ∧
          2 * max A B * G S ≤ (∑ i ∈ T, |a i - b i|) + |A - B|) := by
  classical
  intro T a b hab
  dsimp only
  intro ha hb
  let A := ∑ i ∈ T, a i
  let B := ∑ i ∈ T, b i
  let G := fun S : Finset ℕ => |(∑ i ∈ S, a i) / A - (∑ i ∈ S, b i) / B|
  have hbound (x y : ℕ → ℚ) (X Y : ℚ)
      (hx : X = ∑ i ∈ T, x i) (hy : Y = ∑ i ∈ T, y i)
      (hX : 0 < X) (hY : 0 < Y) (hXY : X ≤ Y)
      (hn : ∀ i ∈ T, 0 ≤ x i)
      (S : Finset ℕ) (hS : S ⊆ T) :
      2 * Y * |(∑ i ∈ S, x i) / X - (∑ i ∈ S, y i) / Y| ≤
        (∑ i ∈ T, |x i - y i|) + |X - Y| := by
    let d := fun i => Y * (x i / X) - y i
    have hd (U : Finset ℕ) :
        (∑ i ∈ U, d i) = Y * ((∑ i ∈ U, x i) / X - (∑ i ∈ U, y i) / Y) := by
      simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      field_simp
    have hz : (∑ i ∈ T, d i) = 0 := by
      rw [hd, ← hx, ← hy]
      simp [ne_of_gt hX, ne_of_gt hY]
    have hsplit := Finset.sum_sdiff hS (f := d)
    have habs := Finset.abs_sum_le_sum_abs (s := S) (f := d)
    have habs' := Finset.abs_sum_le_sum_abs (s := T \ S) (f := d)
    have hneg : (∑ i ∈ T \ S, d i) = -(∑ i ∈ S, d i) := by
      linarith
    rw [hneg, abs_neg] at habs'
    have hsplit' := Finset.sum_sdiff hS (f := fun i => |d i|)
    have htwo : 2 * |∑ i ∈ S, d i| ≤ ∑ i ∈ T, |d i| := by
      linarith
    have hterm : ∀ i ∈ T, |d i| ≤ |x i - y i| + (Y-X) * (x i / X) := by
      intro i hi
      have he : d i = (x i - y i) + (Y-X) * (x i / X) := by
        dsimp [d]
        field_simp
        <;> ring
      rw [he]
      calc
        _ ≤ |x i - y i| + |(Y-X) * (x i / X)| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hXY) (div_nonneg (hn i hi) hX.le))]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hx,
        div_self (ne_of_gt hX), mul_one] at hsum
    rw [hd, abs_mul, abs_of_pos hY] at htwo
    rw [abs_of_nonpos (sub_nonpos.mpr hXY)]
    linarith
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image T.powerset G
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hST := Finset.mem_powerset.mp hS
  refine ⟨S, hST, fun U hU => hmax U (Finset.mem_powerset.mpr hU), ?_⟩
  change 2 * max A B * G S ≤ _
  rcases le_total A B with h | h
  · rw [max_eq_right h]
    exact hbound a b A B rfl rfl ha hb h (fun i hi => (hab i hi).1) S hST
  · rw [max_eq_left h]
    have hh := hbound b a B A rfl rfl hb ha h (fun i hi => (hab i hi).2) S hST
    simp_rw [abs_sub_comm (b _) (a _)] at hh
    change 2 * A * G S ≤ (∑ i ∈ T, |a i - b i|) + |A - B|
    simpa only [G, abs_sub_comm B A,
      abs_sub_comm ((∑ i ∈ S, b i) / B) ((∑ i ∈ S, a i) / A)] using hh




