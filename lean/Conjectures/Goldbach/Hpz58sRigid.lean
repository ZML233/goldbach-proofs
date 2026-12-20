import Mathlib

private lemma remainder_identity (n : ℕ) (x t : ℕ → ℝ)
    (hx0 : x 0 = 0) (hxn : x (n + 1) = 0)
    (hxnn : ∀ j ≤ n + 1, 0 ≤ x j) :
    let s := fun j : ℕ => x (j + 1) + x j
    let d := fun j : ℕ => x (j + 1) - x j
    (∑ j ∈ Finset.range (n + 1), (d j) ^ 2 / (2 * s j)) =
      (∑ j ∈ Finset.range n, x (j + 1) * (t j - t (j + 1) - ((t j) ^ 2 + (t (j + 1)) ^ 2) / 2)) +
      ∑ j ∈ Finset.range (n + 1), s j * (t j - d j / s j) ^ 2 / 2 := by
  let s : ℕ → ℝ := fun j => x (j + 1) + x j
  let d : ℕ → ℝ := fun j => x (j + 1) - x j
  let A : ℕ → ℝ := fun j => x (j + 1) * (t j - t (j + 1) - ((t j)^2 + (t (j+1))^2) / 2)
  let B : ℕ → ℝ := fun j => s j * (t j - d j / s j)^2 / 2
  let X : ℕ → ℝ := fun j => s j * (t j)^2 / 2
  let Y : ℕ → ℝ := fun j => t j * d j
  let G : ℕ → ℝ := fun j => x j * (t j + (t j)^2 / 2)
  change (∑ j ∈ Finset.range (n+1), (d j)^2 / (2 * s j)) =
      (∑ j ∈ Finset.range n, A j) + ∑ j ∈ Finset.range (n+1), B j
  have hBterm : ∀ j ∈ Finset.range (n+1), B j = X j - Y j + (d j)^2 / (2 * s j) := by
    intro j hj
    have hjle : j ≤ n := by
      rw [Finset.mem_range] at hj; omega
    have hxj : 0 ≤ x j := hxnn j (by omega)
    have hxj1 : 0 ≤ x (j+1) := hxnn (j+1) (by omega)
    change s j * (t j - d j / s j)^2 / 2 = X j - Y j + (d j)^2 / (2*s j)
    by_cases hs : s j = 0
    · have hs' : x (j+1) + x j = 0 := hs
      have hxjeq : x j = 0 := by nlinarith
      have hxj1eq : x (j+1) = 0 := by nlinarith
      simp [s, d, X, Y, hs', hxjeq, hxj1eq]
    · have hs' : x (j+1) + x j ≠ 0 := hs
      simp only [s, d, X, Y]
      field_simp [hs']
      ring
  have hpoint : ∀ j < n, A j + X j - Y j = G j - G (j+1) := by
    intro j hj
    simp only [A, X, Y, G, s, d]
    ring
  have hlast : X n - Y n = G n - G (n+1) := by
    simp only [X, Y, G, s, d]
    rw [hxn]
    ring
  have hAXY : (∑ j ∈ Finset.range n, A j) + (∑ j ∈ Finset.range (n+1), X j) = (∑ j ∈ Finset.range (n+1), Y j) := by
    have hsum : (∑ j ∈ Finset.range n, (A j + X j - Y j)) + (X n - Y n) = 0 := by
      rw [show (∑ j ∈ Finset.range n, (A j + X j - Y j)) = ∑ j ∈ Finset.range n, (G j - G (j+1)) by
        apply Finset.sum_congr rfl
        intro j hj
        exact hpoint j (Finset.mem_range.mp hj)]
      rw [Finset.sum_range_sub']
      rw [hlast]
      have hG0 : G 0 = 0 := by simp [G, hx0]
      have hGn1 : G (n+1) = 0 := by simp [G, hxn]
      rw [hG0, hGn1]
      ring
    have hsplit : (∑ j ∈ Finset.range n, (A j + X j - Y j)) =
        (∑ j ∈ Finset.range n, A j) + (∑ j ∈ Finset.range n, X j) - (∑ j ∈ Finset.range n, Y j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit] at hsum
    rw [Finset.sum_range_succ (fun j => X j) n, Finset.sum_range_succ (fun j => Y j) n]
    linarith
  have hBsum : ∑ j ∈ Finset.range (n+1), B j =
      ∑ j ∈ Finset.range (n+1), (X j - Y j + (d j)^2 / (2 * s j)) := by
    apply Finset.sum_congr rfl
    exact hBterm
  rw [hBsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

theorem Conjectures.Goldbach.Hpz58sRigid : (by
  classical
  exact
    ∀ (n : ℕ) (x y : ℕ → ℝ) (c : ℝ),
      x 0 = 0 → x (n+1) = 0 → y 0 = 0 → y (n+1) = 0 →
      (∀ j < n, 0 < x (j+1) ∧ 0 ≤ y (j+1)) →
      (∑ j ∈ Finset.range n, x (j+1)) = 1 → (∑ j ∈ Finset.range n, y (j+1)) = 1 →
      let t := fun j : ℕ => (x (j+1) - x j) / (x (j+1) + x j)
      (∀ j < n, t j - t (j+1) - ((t j)^2 + (t (j+1))^2)/2 = c) →
      let v := ∑ j ∈ Finset.range (n+1), (y (j+1) - y j)^2 / (2*(y (j+1) + y j))
      c ≤ v ∧ (v = c ↔ ∀ j < n, y (j+1) = x (j+1))) := by
  classical
  intro n x y c hx0 hxn hy0 hyn hxy hxs hys
  let t : ℕ → ℝ := fun j => (x (j+1) - x j) / (x (j+1) + x j)
  let v : ℝ := ∑ j ∈ Finset.range (n+1), (y (j+1) - y j)^2 / (2*(y (j+1) + y j))
  change (∀ j < n, t j - t (j+1) - ((t j)^2 + (t (j+1))^2)/2 = c) →
      c ≤ v ∧ (v = c ↔ ∀ j < n, y (j+1) = x (j+1))
  intro hc
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hxs
    norm_num at hxs
  have hxpos : ∀ j < n, 0 < x (j+1) := fun j hj => (hxy j hj).1
  have hyp : ∀ j ≤ n+1, 0 ≤ y j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j; rw [hy0]
    · by_cases hjn : j = n+1
      · subst j; rw [hyn]
      · have h1 : 1 ≤ j := by omega
        have h2 : j - 1 < n := by omega
        simpa [Nat.sub_add_cancel h1] using (hxy (j-1) h2).2
  have hrem := remainder_identity n y t hy0 hyn hyp
  have hfirst : (∑ j ∈ Finset.range n, y (j+1) * (t j - t (j+1) - ((t j)^2 + (t (j+1))^2)/2)) = c := by
    calc
      _ = ∑ j ∈ Finset.range n, y (j+1) * c := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hc j (Finset.mem_range.mp hj)]
      _ = (∑ j ∈ Finset.range n, y (j+1)) * c := by rw [Finset.sum_mul]
      _ = c := by rw [hys]; ring
  let S : ℝ := ∑ j ∈ Finset.range (n+1), (y (j+1) + y j) * (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 / 2
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro j hj
    have hjle : j ≤ n := by rw [Finset.mem_range] at hj; omega
    have hyj : 0 ≤ y j := hyp j (by omega)
    have hyj1 : 0 ≤ y (j+1) := hyp (j+1) (by omega)
    have hsnonneg : 0 ≤ y (j+1)+y j := by linarith
    have hsq : 0 ≤ (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 := sq_nonneg _
    nlinarith
  have hv : v = c + S := by
    dsimp [v]
    rw [hrem]
    rw [hfirst]
  have hle : c ≤ v := by rw [hv]; linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro hvc
    have hS0 : S = 0 := by linarith
    have hterm_nonneg : ∀ j ∈ Finset.range (n+1),
        0 ≤ (y (j+1) + y j) * (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 / 2 := by
      intro j hj
      have hjle : j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hyj : 0 ≤ y j := hyp j (by omega)
      have hyj1 : 0 ≤ y (j+1) := hyp (j+1) (by omega)
      have hsnonneg : 0 ≤ y (j+1)+y j := by linarith
      have hsq : 0 ≤ (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 := sq_nonneg _
      nlinarith
    have hterm_zero : ∀ j ∈ Finset.range (n+1),
        (y (j+1) + y j) * (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 / 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hS0
    have hcross : ∀ j, 1 ≤ j → j < n → x j * y (j+1) = x (j+1) * y j := by
      intro j hj1 hjn
      have hmem : j ∈ Finset.range (n+1) := by rw [Finset.mem_range]; omega
      have ht0 := hterm_zero j hmem
      have hyj0 : 0 ≤ y j := hyp j (by omega)
      have hyj10 : 0 ≤ y (j+1) := hyp (j+1) (by omega)
      by_cases hs : y (j+1) + y j = 0
      · have hyj : y j = 0 := by nlinarith
        have hyj1 : y (j+1) = 0 := by nlinarith
        simp [hyj, hyj1]
      · have hsnn : 0 ≤ y (j+1) + y j := by linarith
        have hspos : 0 < y (j+1) + y j := lt_of_le_of_ne hsnn (Ne.symm hs)
        have hsqzero : (t j - (y (j+1) - y j)/(y (j+1) + y j))^2 = 0 := by
          nlinarith [sq_nonneg (t j - (y (j+1) - y j)/(y (j+1) + y j))]
        have hteq : t j = (y (j+1) - y j)/(y (j+1) + y j) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsqzero)
        have hxposj : 0 < x j := by
          have := (hxy (j-1) (by omega)).1
          simpa [Nat.sub_add_cancel hj1] using this
        have hxposj1 : 0 < x (j+1) := hxpos j hjn
        have hxden : x j + x (j+1) ≠ 0 := by nlinarith
        have hyden : y j + y (j+1) ≠ 0 := by linarith
        have hfrac : (x (j+1) - x j)/(x (j+1) + x j) = (y (j+1) - y j)/(y (j+1) + y j) := by
          simpa [t] using hteq
        have hfrac2 : (x (j+1) - x j)/(x j + x (j+1)) = (y (j+1) - y j)/(y j + y (j+1)) := by
          rw [show x j + x (j+1) = x (j+1) + x j by ring,
            show y j + y (j+1) = y (j+1) + y j by ring]
          exact hfrac
        rw [div_eq_div_iff hxden hyden] at hfrac2
        nlinarith
    have hx1ne : x 1 ≠ 0 := by
      have := hxpos 0 (by omega)
      simpa using ne_of_gt this
    have hprop : ∀ k, 1 ≤ k → k ≤ n → y k = (y 1 / x 1) * x k := by
      intro k hk1 hkn
      induction k, hk1 using Nat.le_induction with
      | base =>
          field_simp [hx1ne]
      | succ k hk ih =>
          have hkn' : k ≤ n := by omega
          have hklt : k < n := by omega
          have hxk_ne : x k ≠ 0 := by
            have := (hxy (k-1) (by omega)).1
            have hxeq : x k = x ((k-1)+1) := by congr 1; omega
            rw [hxeq]
            exact ne_of_gt this
          have hxkp_ne : x (k+1) ≠ 0 := ne_of_gt (hxpos k hklt)
          have hcp := hcross k hk hklt
          have hyk : y k = (y 1 / x 1) * x k := ih hkn'
          have hcalc : y (k+1) = (x (k+1) * y k) / x k := by
            rw [eq_div_iff hxk_ne]
            linarith
          rw [hcalc, hyk]
          field_simp [hxk_ne]
    have hsum_y : (∑ k ∈ Finset.range n, y (k+1)) = (y 1 / x 1) * (∑ k ∈ Finset.range n, x (k+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact hprop (k+1) (by omega) (by omega)
    have hlambda : y 1 / x 1 = 1 := by
      have h1 : (1:ℝ) = (y 1 / x 1) * 1 := by
        calc
          (1:ℝ) = ∑ j ∈ Finset.range n, y (j+1) := by rw [hys]
          _ = (y 1 / x 1) * ∑ j ∈ Finset.range n, x (j+1) := hsum_y
          _ = (y 1 / x 1) * 1 := by rw [hxs]
      linarith
    intro j hj
    have hy := hprop (j+1) (by omega) (by omega)
    rw [hlambda, one_mul] at hy
    simpa using hy
  · intro hxy_eq
    have hy_eq : ∀ k ≤ n+1, y k = x k := by
      intro k hk
      by_cases hk0 : k = 0
      · subst k; rw [hy0, hx0]
      · by_cases hkm : k = n+1
        · subst k; rw [hyn, hxn]
        · have h1 : 1 ≤ k := by omega
          have h2 : k - 1 < n := by omega
          have := hxy_eq (k-1) h2
          simpa [Nat.sub_add_cancel h1] using this
    have hx_nonneg : ∀ j ≤ n+1, 0 ≤ x j := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j; rw [hx0]
      · by_cases hjn : j = n+1
        · subst j; rw [hxn]
        · have h1 : 1 ≤ j := by omega
          have h2 : j - 1 < n := by omega
          have hp := hxpos (j-1) h2
          have hxeq : x j = x ((j-1)+1) := by congr 1; omega
          rw [hxeq]
          exact le_of_lt hp
    have hS_zero : S = 0 := by
      dsimp [S]
      apply Finset.sum_eq_zero
      intro j hj
      have hjle : j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hyj := hy_eq j (by omega)
      have hyj1 := hy_eq (j+1) (by omega)
      have hxden : x (j+1) + x j ≠ 0 := by
        by_cases h0 : j = 0
        · subst j; rw [hx0, add_zero]; simpa using ne_of_gt (hxpos 0 hnpos)
        · by_cases hn : j = n
          · subst j
            have hp := hxpos (n-1) (by omega)
            have hxeq : x n = x ((n-1)+1) := by congr 1; omega
            rw [hxn, zero_add]
            rw [hxeq]
            exact ne_of_gt hp
          · have h1 : 1 ≤ j := by omega
            have h2 : j < n := by omega
            have hxj : 0 < x j := by
              have hp := hxpos (j-1) (by omega)
              have hxeq : x j = x ((j-1)+1) := by congr 1; omega
              rw [hxeq]; exact hp
            have hxj1 : 0 < x (j+1) := hxpos j h2
            nlinarith
      rw [hyj, hyj1]
      have ht : t j = (x (j+1) - x j)/(x (j+1) + x j) := rfl
      rw [ht]
      field_simp [hxden]
      ring
    have hv_eq : v = c := by
      rw [hv, hS_zero]
      ring
    exact hv_eq
