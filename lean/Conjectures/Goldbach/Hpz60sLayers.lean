import Mathlib

theorem Conjectures.Goldbach.Hpz60sLayers : (by
  classical
  exact
    ∀ (n p : ℕ) (x c : ℕ → ℕ), 0 < n →
      let I := Finset.range n
      let s := fun i : ℕ => (i + 1) % n
      let d := fun i => x (s i) - x i
      (∀ i ∈ I, x i ≤ p) →
      (∑ h ∈ Finset.range p, ∑ i ∈ I,
        if x i ≤ h ∧ h < x (s i) then p - c i else 0) =
      p * (∑ i ∈ I, (d i - c i)) +
        ∑ i ∈ I, min ((p - d i) * c i) (d i * (p - c i))) := by
  classical
  intro n p x c hn
  let I : Finset ℕ := Finset.range n
  let s : ℕ → ℕ := fun i => (i + 1) % n
  let d : ℕ → ℕ := fun i => x (s i) - x i
  change (∀ i ∈ I, x i ≤ p) →
    (∑ h ∈ Finset.range p, ∑ i ∈ I,
      if x i ≤ h ∧ h < x (s i) then p - c i else 0) =
    p * (∑ i ∈ I, (d i - c i)) +
      ∑ i ∈ I, min ((p - d i) * c i) (d i * (p - c i))
  intro hp
  have hsi : ∀ i ∈ I, s i ∈ I := by
    intro i hi
    simp only [I, Finset.mem_range] at hi ⊢
    simp only [s]
    exact Nat.mod_lt _ hn
  have hinner : ∀ i ∈ I,
      (∑ h ∈ Finset.range p,
        (if x i ≤ h ∧ h < x (s i) then p - c i else 0)) =
      d i * (p - c i) := by
    intro i hi
    have hbp : x (s i) ≤ p := hp (s i) (hsi i hi)
    have hset : (Finset.range p).filter (fun h => x i ≤ h ∧ h < x (s i))
        = Finset.Ico (x i) (x (s i)) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, ha, hb⟩
        exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩
        exact ⟨lt_of_lt_of_le hb hbp, ha, hb⟩
    have hrew : (∑ h ∈ Finset.range p,
        (if x i ≤ h ∧ h < x (s i) then p - c i else 0)) =
        ∑ h ∈ Finset.Ico (x i) (x (s i)), (p - c i) := by
      rw [← Finset.sum_filter, hset]
    rw [hrew, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    simp [d]
  rw [Finset.sum_comm]
  have hstart : (∑ i ∈ I,
      ∑ h ∈ Finset.range p,
        (if x i ≤ h ∧ h < x (s i) then p - c i else 0)) =
      ∑ i ∈ I, d i * (p - c i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner i hi
  rw [hstart]
  have hkey : ∀ d0 c0 : ℕ, d0 ≤ p →
      d0 * (p - c0) = p * (d0 - c0) + min ((p - d0) * c0) (d0 * (p - c0)) := by
    intro d0 c0 hdp
    by_cases hcp : c0 ≤ p
    · rcases le_total d0 c0 with h | h
      · have hsub1 : d0 - c0 = 0 := Nat.sub_eq_zero_of_le h
        rw [hsub1, mul_zero, zero_add]
        have e1 : p - c0 + c0 = p := Nat.sub_add_cancel hcp
        have e2 : p - d0 + d0 = p := Nat.sub_add_cancel hdp
        have hle : d0 * (p - c0) ≤ (p - d0) * c0 := by nlinarith [h, hcp, hdp, e1, e2]
        rw [min_eq_right hle]
      · have hc : c0 ≤ d0 := h
        have h1 : d0 - c0 + c0 = d0 := Nat.sub_add_cancel hc
        have h2 : p - d0 + d0 = p := Nat.sub_add_cancel hdp
        have h3 : p - c0 + c0 = p := Nat.sub_add_cancel hcp
        have hle : (p - d0) * c0 ≤ d0 * (p - c0) := by nlinarith [h, hcp, hdp, h1, h2, h3]
        rw [min_eq_left hle]
        nlinarith [h1, h2, h3]
    · have hcp' : p ≤ c0 := le_of_not_ge hcp
      have hpc : p - c0 = 0 := Nat.sub_eq_zero_of_le hcp'
      have hdc : d0 - c0 = 0 := Nat.sub_eq_zero_of_le (le_trans hdp hcp')
      have hd0 : d0 * (p - c0) = 0 := by rw [hpc, mul_zero]
      have hle0 : (0 : ℕ) ≤ (p - d0) * c0 := Nat.zero_le _
      rw [hd0, hdc, mul_zero, zero_add, min_eq_right hle0]
  calc (∑ i ∈ I, d i * (p - c i))
      = ∑ i ∈ I, (p * (d i - c i) + min ((p - d i) * c i) (d i * (p - c i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdp : d i ≤ p := by
          have h1 : x (s i) ≤ p := hp (s i) (hsi i hi)
          have h2 : x i ≤ p := hp i hi
          simp only [d]
          omega
        exact hkey (d i) (c i) hdp
    _ = p * (∑ i ∈ I, (d i - c i)) +
          ∑ i ∈ I, min ((p - d i) * c i) (d i * (p - c i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
