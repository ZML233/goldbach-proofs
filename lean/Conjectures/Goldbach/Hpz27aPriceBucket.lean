import Mathlib.Data.Int.Basic
import Mathlib.Tactic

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

private lemma price_nonneg (h : ℤ) : 0 ≤ price h := by
  unfold price
  split_ifs
  · exact le_rfl
  · have hsq : 0 ≤ h^2 := sq_nonneg h
    have hdiv : 0 ≤ h^2 / 4 := Int.ediv_nonneg hsq (by norm_num)
    omega

private lemma price_ge_self_of_pos (t : ℤ) (ht : 0 < t) :
    t ≤ price t := by
  rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hz : t = 2*k := by omega
    have hkpos : 0 < k := by omega
    rw [hz, price_even_mul k (ne_of_gt hkpos)]
    nlinarith [sq_nonneg (k - 1)]
  · have hz : t = 2*k + 1 := by omega
    have hk0 : 0 ≤ k := by omega
    rw [hz, price_odd k]
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk1 : 1 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k - 1 by omega)]

theorem Conjectures.Goldbach.Hpz27aPriceBucket : (by
  classical
  exact
    let p := fun h : ℤ => if h = 0 then (0 : ℤ) else h^2 / 4 + 1
    ∀ n s : ℤ, 0 < n → 0 ≤ s →
      let h := if s ≤ n then 0 else 2*(s/n)+1
      ∀ t : ℤ, n*p h - s*h ≤ n*p t - s*t) := by
  classical
  change ∀ n s : ℤ, 0 < n → 0 ≤ s →
    let h := if s ≤ n then 0 else 2*(s/n)+1
    ∀ t : ℤ, n*price h - s*h ≤ n*price t - s*t
  intro n s hn hs
  let h : ℤ := if s ≤ n then 0 else 2*(s/n)+1
  change ∀ t : ℤ, n*price h - s*h ≤ n*price t - s*t
  intro t
  have hright_nonneg_of_nonpos : ∀ t : ℤ, t ≤ 0 →
      0 ≤ n*price t - s*t := by
    intro t ht
    have hpn : 0 ≤ price t := price_nonneg t
    have hnp : 0 ≤ n*price t := mul_nonneg (le_of_lt hn) hpn
    have hst : s*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs ht
    linarith
  by_cases hsn : s ≤ n
  · have hh : h = 0 := by simp [h, hsn]
    have hp0 : price (0 : ℤ) = 0 := by simp [price]
    rw [hh, hp0]
    simp only [mul_zero, sub_zero]
    by_cases ht0 : t ≤ 0
    · exact hright_nonneg_of_nonpos t ht0
    · have ht : 0 < t := by omega
      have hpt : t ≤ price t := price_ge_self_of_pos t ht
      have hnt : n*t ≤ n*price t :=
        mul_le_mul_of_nonneg_left hpt (le_of_lt hn)
      have hst : s*t ≤ n*t :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht)
      linarith
  · have hns : n < s := by omega
    let a : ℤ := s / n
    let r : ℤ := s % n
    have hdiv : s = n*a + r := by
      dsimp [a, r]
      have hmod := Int.emod_add_mul_ediv s n
      linarith
    have hr0 : 0 ≤ r := by
      dsimp [r]
      exact Int.emod_nonneg s (ne_of_gt hn)
    have hrlt : r < n := by
      dsimp [r]
      exact Int.emod_lt_of_pos s hn
    have ha1 : 1 ≤ a := by
      have hna : 0 < n*a := by nlinarith
      by_contra hcon
      have ha0 : a ≤ 0 := by omega
      have : n*a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn) ha0
      omega
    have hh : h = 2*a + 1 := by
      simp [h, hsn, a]
    have hspos_lt : s < n*(a+1) := by nlinarith
    have hs_ge : n*a ≤ s := by nlinarith
    by_cases ht0 : t ≤ 0
    · have hR : 0 ≤ n*price t - s*t := by
        exact hright_nonneg_of_nonpos t ht0
      have hL : n*price h - s*h ≤ 0 := by
        rw [hh, price_odd a, hdiv]
        have ha2 : 1 ≤ a^2 := by nlinarith [sq_nonneg (a - 1)]
        have hn2 : n ≤ n*a^2 := by
          have : 0 ≤ n*(a^2 - 1) :=
            mul_nonneg (le_of_lt hn) (by linarith)
          linarith
        have hterm : 0 ≤ r*(2*a + 1) :=
          mul_nonneg hr0 (by nlinarith)
        nlinarith
      linarith
    · have ht : 0 < t := by omega
      rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hz : t = 2*k := by omega
        have hkpos : 0 < k := by omega
        rw [hz, price_even_mul k (ne_of_gt hkpos), hh, price_odd a]
        let q : ℤ := k - a
        have hdiff :
            (n*(k^2 + 1) - s*(2*k)) -
              (n*(a^2 + a + 1) - s*(2*a + 1)) =
            n*q^2 + r*(1 - 2*q) := by
          dsimp [q]
          rw [hdiv]
          ring
        suffices hnon : 0 ≤ n*q^2 + r*(1 - 2*q) by
          linarith
        by_cases hqneg : q ≤ -1
        · have hpart1 : 0 ≤ n*q^2 := mul_nonneg (le_of_lt hn) (sq_nonneg q)
          have hpart2 : 0 ≤ r*(1 - 2*q) := mul_nonneg hr0 (by omega)
          linarith
        · have hq0 : 0 ≤ q := by omega
          by_cases hqzero : q = 0
          · rw [hqzero]
            simpa using hr0
          · have hqpos : 1 ≤ q := by omega
            by_cases hqone : q = 1
            · rw [hqone]
              nlinarith
            · have hq2 : 2 ≤ q := by omega
              have hmulq : n*2 ≤ n*q :=
                mul_le_mul_of_nonneg_left hq2 (le_of_lt hn)
              have h2r : 2*r < 2*n := by nlinarith
              have hlin : 0 ≤ n*q - 2*r := by linarith
              have hprod : 0 ≤ q*(n*q - 2*r) :=
                mul_nonneg (by omega) hlin
              have hrew : n*q^2 + r*(1 - 2*q) =
                  q*(n*q - 2*r) + r := by ring
              rw [hrew]
              linarith
      · have hz : t = 2*k + 1 := by omega
        have hk0 : 0 ≤ k := by omega
        rw [hz, price_odd k, hh, price_odd a]
        have hdiff :
            (n*(k^2 + k + 1) - s*(2*k + 1)) -
              (n*(a^2 + a + 1) - s*(2*a + 1)) =
            (k - a)*(n*(k + a + 1) - 2*s) := by ring
        suffices hnon : 0 ≤ (k - a)*(n*(k + a + 1) - 2*s) by
          linarith
        by_cases hka : k = a
        · subst k
          simp
        · by_cases hlt : k < a
          · have hqneg : k - a ≤ 0 := by omega
            have hb_nonpos : n*(k + a + 1) - 2*s ≤ 0 := by
              have hk_le : k + a + 1 ≤ 2*a := by omega
              have hmul : n*(k + a + 1) ≤ 2*(n*a) := by
                have := mul_le_mul_of_nonneg_left hk_le (le_of_lt hn)
                nlinarith
              have hs_ge2 : 2*(n*a) ≤ 2*s := by nlinarith
              linarith
            exact mul_nonneg_of_nonpos_of_nonpos hqneg hb_nonpos
          · have hqpos : 0 ≤ k - a := by omega
            have hb_nonneg : 0 ≤ n*(k + a + 1) - 2*s := by
              have hk_ge : 2*(a + 1) ≤ k + a + 1 := by omega
              have hmul : 2*(n*(a+1)) ≤ n*(k + a + 1) := by
                have := mul_le_mul_of_nonneg_left hk_ge (le_of_lt hn)
                nlinarith
              have hs_lt2 : 2*s < 2*(n*(a+1)) := by nlinarith
              linarith
            exact mul_nonneg hqpos hb_nonneg
