import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

private def price (h : ℤ) : ℤ :=
  if h = 0 then 0 else h^2 / 4 + 1

private lemma price_even_mul (k : ℤ) (hk : k ≠ 0) :
    price (2*k) = k^2 + 1 := by
  unfold price
  have hne : (2*k : ℤ) ≠ 0 := by omega
  rw [if_neg hne]
  have hsq : (2*k)^2 = k^2 * 4 := by ring
  rw [hsq, Int.mul_ediv_cancel (k^2) (by norm_num)]

private lemma price_odd (k : ℤ) :
    price (2*k + 1) = k^2 + k + 1 := by
  unfold price
  have hne : (2*k + 1 : ℤ) ≠ 0 := by omega
  rw [if_neg hne]
  have hsq : (2*k + 1)^2 = 1 + 4*(k^2 + k) := by ring
  rw [hsq, Int.add_mul_ediv_left (a := 1) (b := 4) (k^2 + k) (by norm_num)]
  norm_num

private lemma price_second_bounds (z : ℤ) :
    0 ≤ price (z + 1) + price (z - 1) - 2*price z ∧
      price (z + 1) + price (z - 1) - 2*price z ≤ 2 := by
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hz : z = 2*k := by omega
    rw [hz]
    have hzm : 2*k - 1 = 2*(k - 1) + 1 := by ring
    rw [hzm, price_odd k, price_odd (k - 1)]
    by_cases hk0 : k = 0
    · subst k
      simp [price]
    · rw [price_even_mul k hk0]
      constructor <;> ring_nf <;> omega
  · have hz : z = 2*k + 1 := by omega
    rw [hz]
    have hzp : 2*k + 1 + 1 = 2*(k + 1) := by ring
    have hzm : 2*k + 1 - 1 = 2*k := by ring
    rw [hzp, hzm, price_odd k]
    by_cases hk0 : k = 0
    · subst k
      norm_num [price]
    · by_cases hk1 : k + 1 = 0
      · have hkneg : k = -1 := by omega
        subst k
        norm_num [price]
      · rw [price_even_mul (k + 1) hk1, price_even_mul k hk0]
        constructor <;> ring_nf <;> omega

theorem Conjectures.Goldbach.Hpz27aPriceCut : (by
  classical
  exact
    let p := fun h : ℤ => if h = 0 then (0 : ℤ) else h^2 / 4 + 1
    ∀ (n m : ℕ) (L R : Fin m → Fin n) (b u : Fin n → ℤ),
      let cost := fun w : Fin n → ℤ =>
        (∑ i, p (w (L i) - w (R i))) - ∑ j, b j * w j
      let step := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : ℤ) else 0
      let z := fun i => u (L i) - u (R i)
      let c := fun i => p (z i + 1) + p (z i - 1) - 2*p (z i)
      (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧
      ∀ S, let d := fun i => step S (L i) - step S (R i)
           2 * (cost (u + step S) - cost u) =
             (∑ i, ((p (z i + 1) - p (z i - 1))*d i + c i * |d i|)) -
               2*(∑ j, b j * step S j)) := by
  classical
  change ∀ (n m : ℕ) (L R : Fin m → Fin n) (b u : Fin n → ℤ),
    let cost := fun w : Fin n → ℤ =>
      (∑ i, price (w (L i) - w (R i))) - ∑ j, b j * w j
    let step := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : ℤ) else 0
    let z := fun i => u (L i) - u (R i)
    let c := fun i => price (z i + 1) + price (z i - 1) - 2*price (z i)
    (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧
    ∀ S, let d := fun i => step S (L i) - step S (R i)
      2 * (cost (u + step S) - cost u) =
        (∑ i, ((price (z i + 1) - price (z i - 1))*d i + c i * |d i|)) -
          2*(∑ j, b j * step S j)
  intro n m L R b u
  let cost : (Fin n → ℤ) → ℤ := fun w =>
    (∑ i, price (w (L i) - w (R i))) - ∑ j, b j * w j
  let step : Finset (Fin n) → Fin n → ℤ := fun S j =>
    if j ∈ S then (1 : ℤ) else 0
  let z : Fin m → ℤ := fun i => u (L i) - u (R i)
  let c : Fin m → ℤ := fun i =>
    price (z i + 1) + price (z i - 1) - 2*price (z i)
  change (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧
    ∀ S : Finset (Fin n), let d := fun i => step S (L i) - step S (R i)
      2 * (cost (u + step S) - cost u) =
        (∑ i, ((price (z i + 1) - price (z i - 1))*d i + c i * |d i|)) -
          2*(∑ j, b j * step S j)
  constructor
  · intro i
    simpa only [c] using price_second_bounds (z i)
  · intro S
    let d : Fin m → ℤ := fun i => step S (L i) - step S (R i)
    change 2 * (cost (u + step S) - cost u) =
      (∑ i, ((price (z i + 1) - price (z i - 1))*d i + c i * |d i|)) -
        2*(∑ j, b j * step S j)
    have hsingle : ∀ i,
        2 * (price (z i + d i) - price (z i)) =
          (price (z i + 1) - price (z i - 1))*d i + c i * |d i| := by
      intro i
      by_cases hL : L i ∈ S <;> by_cases hR : R i ∈ S
      · simp [d, step, hL, hR]
      · simp [d, step, c, hL, hR]
        ring
      · simp [d, step, c, hL, hR]
        ring
      · simp [d, step, hL, hR]
    have hcost :
        cost (u + step S) - cost u =
          (∑ i, (price (z i + d i) - price (z i))) -
            ∑ j, b j * step S j := by
      simp only [cost]
      have harg : ∀ i,
          (u + step S) (L i) - (u + step S) (R i) = z i + d i := by
        intro i
        simp only [Pi.add_apply, z, d]
        ring
      simp_rw [harg]
      have hlin :
          (∑ j, b j * (u + step S) j) - ∑ j, b j * u j =
            ∑ j, b j * step S j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Pi.add_apply]
        ring
      rw [Finset.sum_sub_distrib]
      rw [← hlin]
      abel
    calc
      2 * (cost (u + step S) - cost u) =
          2 * ((∑ i, (price (z i + d i) - price (z i))) -
            ∑ j, b j * step S j) := by rw [hcost]
      _ = (∑ i, 2 * (price (z i + d i) - price (z i))) -
            2 * (∑ j, b j * step S j) := by
        rw [mul_sub, Finset.mul_sum]
      _ = (∑ i, ((price (z i + 1) - price (z i - 1))*d i +
              c i * |d i|)) - 2 * (∑ j, b j * step S j) := by
        rw [Finset.sum_congr rfl (fun i _ => hsingle i)]
