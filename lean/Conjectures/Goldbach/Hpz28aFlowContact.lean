import Mathlib.Data.Int.Basic
import Mathlib.Tactic

private def price (h : ℤ) : ℤ :=
  if h = 0 then 0 else h^2 / 4 + 1

private lemma price_zero : price 0 = 0 := by
  simp [price]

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

private lemma int_consec_nonneg (n : ℤ) : 0 ≤ n * (n - 1) := by
  by_cases hn : n ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma int_consec_eq_zero (n : ℤ) :
    n * (n - 1) = 0 ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> norm_num

private lemma int_succ_nonneg (n : ℤ) : 0 ≤ n * (n + 1) := by
  have h := int_consec_nonneg (n + 1)
  nlinarith

private lemma flow_zero (x : ℤ) :
    0 ≤ x^2 - (if x = 0 then 0 else 1) ∧
      (x^2 - (if x = 0 then 0 else 1) = 0 ↔ -1 ≤ x ∧ x ≤ 1) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num
  · rw [if_neg hx0]
    constructor
    · have hx2 : 1 ≤ x^2 := by
        have hpos : 0 < x^2 := sq_pos_of_ne_zero hx0
        omega
      omega
    · constructor
      · intro h
        have hx2 : x^2 = 1 := by linarith
        constructor <;>
          nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
      · intro hb
        have hxval : x = 1 ∨ x = -1 := by omega
        rcases hxval with rfl | rfl <;> norm_num

private lemma flow_one (x : ℤ) :
    0 ≤ 1 + (x^2 - (if x = 0 then 0 else 1)) - x ∧
      (1 + (x^2 - (if x = 0 then 0 else 1)) - x = 0 ↔
        1 ≤ x ∧ x ≤ 1) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num
  · rw [if_neg hx0]
    have hg : 1 + (x^2 - 1) - x = x*(x - 1) := by ring
    simp_rw [hg]
    constructor
    · exact int_consec_nonneg x
    · constructor
      · intro hz
        rcases (int_consec_eq_zero x).mp hz with hx | hx
        · exact False.elim (hx0 hx)
        · omega
      · intro hb
        have hx : x = 1 := by omega
        subst x
        norm_num

private lemma flow_neg_one (x : ℤ) :
    0 ≤ 1 + (x^2 - (if x = 0 then 0 else 1)) - (-1)*x ∧
      (1 + (x^2 - (if x = 0 then 0 else 1)) - (-1)*x = 0 ↔
        -1 ≤ x ∧ x ≤ -1) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num
  · rw [if_neg hx0]
    have hg : 1 + (x^2 - 1) - (-1)*x =
        (x + 1)*((x + 1) - 1) := by ring
    simp_rw [hg]
    constructor
    · exact int_consec_nonneg (x + 1)
    · constructor
      · intro hz
        rcases (int_consec_eq_zero (x + 1)).mp hz with hx | hx
        · omega
        · have : x = 0 := by omega
          exact False.elim (hx0 this)
      · intro hb
        have hx : x = -1 := by omega
        subst x
        norm_num

private lemma flow_even (k x : ℤ) (hk : k ≠ 0) :
    0 ≤ (k^2 + 1) + (x^2 - (if x = 0 then 0 else 1)) -
        (2*k)*x ∧
      ((k^2 + 1) + (x^2 - (if x = 0 then 0 else 1)) -
        (2*k)*x = 0 ↔ k ≤ x ∧ x ≤ k) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num
    constructor
    · nlinarith [sq_nonneg k]
    · constructor
      · intro h
        nlinarith [sq_nonneg k]
      · intro hb
        have hk0 : k = 0 := by omega
        exact False.elim (hk hk0)
  · rw [if_neg hx0]
    have hg : (k^2 + 1) + (x^2 - 1) - (2*k)*x = (x - k)^2 := by ring
    simp_rw [hg]
    constructor
    · exact sq_nonneg (x - k)
    · rw [sq_eq_zero_iff, sub_eq_zero]
      constructor <;> intro h <;> omega

private lemma flow_odd (k x : ℤ) (hk0 : k ≠ 0) (hkm1 : k ≠ -1) :
    0 ≤ (k^2 + k + 1) + (x^2 - (if x = 0 then 0 else 1)) -
        (2*k + 1)*x ∧
      ((k^2 + k + 1) + (x^2 - (if x = 0 then 0 else 1)) -
        (2*k + 1)*x = 0 ↔ k ≤ x ∧ x ≤ k + 1) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num
    have hprod := int_succ_nonneg k
    constructor
    · nlinarith
    · constructor
      · intro hzero
        nlinarith
      · intro hb
        have : k = 0 ∨ k = -1 := by omega
        rcases this with hk | hk
        · exact False.elim (hk0 hk)
        · exact False.elim (hkm1 hk)
  · rw [if_neg hx0]
    have hg : (k^2 + k + 1) + (x^2 - 1) - (2*k + 1)*x =
        (x - k)*((x - k) - 1) := by ring
    simp_rw [hg]
    have hnon := int_consec_nonneg (x - k)
    constructor
    · exact hnon
    · constructor
      · intro hz
        rcases (int_consec_eq_zero (x - k)).mp hz with h | h
        · omega
        · omega
      · intro hb
        rcases (show x - k = 0 ∨ x - k = 1 by omega) with h | h
        · exact (int_consec_eq_zero (x - k)).mpr (Or.inl h)
        · exact (int_consec_eq_zero (x - k)).mpr (Or.inr h)

theorem Conjectures.Goldbach.Hpz28aFlowContact : (by
  classical
  exact
    let p := fun h : ℤ => if h = 0 then (0 : ℤ) else h^2 / 4 + 1
    ∀ h x : ℤ,
      let g := p h + (x^2 - (if x = 0 then 0 else 1)) - h*x
      0 ≤ g ∧ (g = 0 ↔ (p h - p (h-1) ≤ x ∧ x ≤ p (h+1) - p h))) := by
  classical
  change ∀ h x : ℤ,
    0 ≤ price h + (x^2 - (if x = 0 then 0 else 1)) - h*x ∧
      (price h + (x^2 - (if x = 0 then 0 else 1)) - h*x = 0 ↔
        price h - price (h - 1) ≤ x ∧ x ≤ price (h + 1) - price h)
  intro h x
  by_cases h0 : h = 0
  · subst h
    simpa [price] using flow_zero x
  by_cases h1 : h = 1
  · subst h
    simpa [price] using flow_one x
  by_cases hm1 : h = -1
  · subst h
    simpa [price] using flow_neg_one x
  rcases Int.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hz : h = 2*k := by omega
    have hk0 : k ≠ 0 := by
      intro hkzero
      apply h0
      rw [hz, hkzero]
      norm_num
    rw [hz]
    have hlow : price (2*k) - price (2*k - 1) = k := by
      have hm : 2*k - 1 = 2*(k - 1) + 1 := by ring
      rw [hm, price_even_mul k hk0, price_odd (k - 1)]
      ring
    have hhigh : price (2*k + 1) - price (2*k) = k := by
      rw [price_odd k, price_even_mul k hk0]
      ring
    rw [hlow, hhigh, price_even_mul k hk0]
    exact flow_even k x hk0
  · have hz : h = 2*k + 1 := by omega
    have hk0 : k ≠ 0 := by
      intro hkzero
      apply h1
      rw [hz, hkzero]
      norm_num
    have hkm1 : k ≠ -1 := by
      intro hkneg
      apply hm1
      rw [hz, hkneg]
      norm_num
    rw [hz]
    have hm : 2*k + 1 - 1 = 2*k := by ring
    have hp : 2*k + 1 + 1 = 2*(k + 1) := by ring
    have hlow : price (2*k + 1) - price (2*k) = k := by
      rw [price_odd k, price_even_mul k hk0]
      ring
    have hhigh : price (2*(k + 1)) - price (2*k + 1) = k + 1 := by
      rw [price_odd k, price_even_mul (k + 1) (by omega)]
      ring
    rw [hm, hp, hlow, hhigh, price_odd k]
    exact flow_odd k x hk0 hkm1
