import Mathlib

theorem Conjectures.Bsd.ClosureBsd2MarkAllocation : (by
  classical
  exact
    ∀ {J n : ℕ} (hn : 0 < n)
        (weight : Fin J → ℝ) (mass : Fin n → ℝ) (marks : Fin n → Finset (Fin J))
        (htotal : ∑ j, weight j = 1)
        (hsub : ∀ i, ∑ j ∈ marks i, weight j = mass i)
        (K M : ℝ)
        (hsum : ∀ f : Fin J → ℝ, (∀ j, 0 ≤ f j) →
          ∑ i, ∑ j ∈ marks i, f j ≤ (n : ℝ) * K * ∑ j, f j)
        (hmass : ∀ i, mass i ≤ M)
        (e h : Fin J → ℝ) (q u z d H E : ℝ)
        (hd : 0 < d) (hu : 0 ≤ u) (hz : 0 ≤ z)
        (hcq : ∀ j, e j ≤ weight j * q)
        (hcd : ∀ j, e j ≤ weight j * (d * z))
        (hl : ∀ j, 0 ≤ h j - u / d * e j)
        (he : d * z - E ≤ ∑ j, e j)
        (hh : ∑ j, h j ≤ u * (z + H) + 1),
      (∀ i, ∑ j ∈ marks i, e j ≤ mass i * q) ∧
        (∑ i, (mass i * q - ∑ j ∈ marks i, e j)) / (n : ℝ) ≤ K * (q - ∑ j, e j) ∧
        (∑ i, ∑ j ∈ marks i, h j) / (n : ℝ) ≤
          K * (1 + u * (H + E / d)) + M * u * z) := by
  intro J n hn weight mass marks htotal hsub K M hsum hmass e h q u z d H E hd hu hz hcq hcd hl he hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : 0 ≤ K := by
    have hJ : 0 < J := Nat.pos_of_ne_zero (fun h => by subst J; simp at htotal)
    have hp : (0 : ℝ) < J := by exact_mod_cast hJ
    have hs := hsum (fun _ => 1) (fun _ => zero_le_one)
    have h0 := (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (zero_le_one : (0:ℝ) ≤ 1)).trans hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h0 hp) hn'
  have localCap (r : ℝ) (hc : ∀ j, e j ≤ weight j * r) (i : Fin n) :
      ∑ j ∈ marks i, e j ≤ mass i * r := by
    rw [← hsub, Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => hc j)
  refine ⟨localCap q hcq, ?_, ?_⟩
  · have hq := hsum (fun j => weight j * q - e j) (fun j => sub_nonneg.mpr (hcq j))
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, hsub, one_mul] at hq
    rw [div_le_iff₀ hn', Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith only [hq]
  · have h1 := hsum _ hl
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : ∑ j, h j - u / d * ∑ j, e j ≤ 1 + u * (H + E / d) := by
      have h0 := mul_le_mul_of_nonneg_left he (div_nonneg hu hd.le)
      have did : u / d * (d * z - E) = u * z - u * (E / d) := by field_simp
      rw [did] at h0
      linarith only [h0, hh]
    have h3 : u / d * ∑ i, ∑ j ∈ marks i, e j ≤ n * (M * u * z) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i : Fin n, M * u * z := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hc := (localCap _ hcd i).trans (mul_le_mul_of_nonneg_right (hmass i) (mul_nonneg hd.le hz))
          refine (mul_le_mul_of_nonneg_left hc (div_nonneg hu hd.le)).trans_eq ?_
          field_simp
        _ = _ := by simp
    rw [div_le_iff₀ hn']
    linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 (mul_nonneg hn'.le hK)]
