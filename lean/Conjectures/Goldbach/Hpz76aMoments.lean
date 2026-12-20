import Mathlib

theorem Conjectures.Goldbach.Hpz76aMoments : (by
  classical
  exact
    ∀ (N m : ℕ) (x : Fin N → ℕ), 2 ≤ m → (∀ i, x i ≤ m) →
      let A := ∑ i, x i
      let B := ∑ i, (x i)^2
      let Z := (Finset.univ.filter fun i => x i = 0).card
      let d := m*(m-1)
      m*N+B ≤ m*Z+(m+1)*A ∧
        ((m+1)*A ≤ m*N+B → ∃ y : Fin (d*N) → ℕ,
          (∀ i, y i = 0 ∨ y i = 1 ∨ y i = m) ∧ (∑ i, y i) = d*A ∧
          (∑ i, (y i)^2) = d*B ∧
          m*(Finset.univ.filter fun i => y i = 0).card + (m+1)*d*A = d*(m*N+B))) := by
  intro N m x hm hx
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  dsimp only
  have hZ : (Finset.univ.filter fun i => x i = 0).card = ∑ i, (if x i = 0 then 1 else 0) := by
    rw [Finset.card_filter]
  have key : ∀ i, (k+2) + x i ^ 2 ≤ (k+2) * (if x i = 0 then 1 else 0) + ((k+2)+1) * x i := by
    intro i
    by_cases h0 : x i = 0
    · simp [h0]
    · simp only [h0, ite_false, mul_zero, zero_add]
      have h1 : 1 ≤ x i := Nat.one_le_iff_ne_zero.mpr h0
      have h2 := hx i
      nlinarith
  have part1 : (k+2) * N + ∑ i, x i ^ 2 ≤ (k+2) * (Finset.univ.filter fun i => x i = 0).card + ((k+2)+1) * ∑ i, x i := by
    rw [hZ, Finset.mul_sum, Finset.mul_sum]
    have hN : (k+2) * N = ∑ _i : Fin N, (k+2) := by simp [mul_comm]
    rw [hN, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => key i)
  refine ⟨part1, ?_⟩
  intro hyp
  set A := ∑ i, x i with hA
  set B := ∑ i, x i ^ 2 with hB
  have hBA : A ≤ B := by
    rw [hA, hB]; exact Finset.sum_le_sum (fun i _ => by nlinarith [Nat.zero_le (x i)])
  have hmA : B ≤ (k+2) * A := by
    rw [hA, hB, Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => by nlinarith [hx i, Nat.zero_le (x i)])
  have hm1 : k + 2 - 1 = k + 1 := by omega
  rw [hm1]
  obtain ⟨s, hs⟩ : ∃ s, s = (k+2) * N + B - ((k+2)+1) * A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B - A := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (k+2)*(k+1)*A - (k+2) * (B - A) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (k+1) * s := ⟨_, rfl⟩
  have hle1 : (k+2) * (B - A) ≤ (k+2)*(k+1)*A := by
    have : B - A ≤ (k+1) * A := by
      have : B ≤ (k+1)*A + A := by nlinarith
      omega
    calc (k+2) * (B - A) ≤ (k+2) * ((k+1)*A) := Nat.mul_le_mul_left _ this
      _ = (k+2)*(k+1)*A := by ring
  have hL : (k+2)*(k+1)*N = a + b + c := by
    rw [ha, hb, hc, hs]
    zify [hle1, hBA, hyp]
    ring
  let f : ℕ → ℕ := fun j => if j < a then 1 else if j < a + b then k+2 else 0
  refine ⟨fun i => f i.val, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [f]
    split_ifs <;> simp
  · have e1 : ∑ i : Fin ((k+2)*(k+1)*N), f i.val = ∑ j ∈ Finset.range ((k+2)*(k+1)*N), f j :=
      Fin.sum_univ_eq_sum_range f _
    rw [e1, hL, Finset.sum_range_add, Finset.sum_range_add]
    have s1 : ∑ j ∈ Finset.range a, f j = a := by
      rw [Finset.sum_congr rfl (g := fun _ => 1)]; · simp
      intro j hj; simp only [f]; rw [if_pos (Finset.mem_range.mp hj)]
    have s2 : ∑ j ∈ Finset.range b, f (a + j) = b * (k+2) := by
      rw [Finset.sum_congr rfl (g := fun _ => k+2)]; · simp
      intro j hj; have := Finset.mem_range.mp hj; simp only [f]; rw [if_neg (by omega), if_pos (by omega)]
    have s3 : ∑ j ∈ Finset.range c, f (a + b + j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj; simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
    rw [s1, s2, s3]
    rw [ha, hb]
    zify [hle1, hBA, hyp]
    ring
  · have e1 : ∑ i : Fin ((k+2)*(k+1)*N), (f i.val)^2 = ∑ j ∈ Finset.range ((k+2)*(k+1)*N), (f j)^2 :=
      Fin.sum_univ_eq_sum_range (fun j => (f j)^2) _
    rw [e1, hL, Finset.sum_range_add, Finset.sum_range_add]
    have s1 : ∑ j ∈ Finset.range a, (f j)^2 = a := by
      rw [Finset.sum_congr rfl (g := fun _ => 1)]; · simp
      intro j hj; simp only [f]; rw [if_pos (Finset.mem_range.mp hj)]; simp
    have s2 : ∑ j ∈ Finset.range b, (f (a + j))^2 = b * (k+2)^2 := by
      rw [Finset.sum_congr rfl (g := fun _ => (k+2)^2)]; · simp
      intro j hj; have := Finset.mem_range.mp hj; simp only [f]; rw [if_neg (by omega), if_pos (by omega)]
    have s3 : ∑ j ∈ Finset.range c, (f (a + b + j))^2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj; simp only [f]; rw [if_neg (by omega), if_neg (by omega)]; simp
    rw [s1, s2, s3]
    rw [ha, hb]
    zify [hle1, hBA, hyp]
    ring
  · have hcnt : (Finset.univ.filter fun i : Fin ((k+2)*(k+1)*N) => f i.val = 0).card = c := by
      rw [Finset.card_filter]
      have e1 : ∑ i : Fin ((k+2)*(k+1)*N), (if f i.val = 0 then 1 else 0) =
          ∑ j ∈ Finset.range ((k+2)*(k+1)*N), (if f j = 0 then 1 else 0) :=
        Fin.sum_univ_eq_sum_range (fun j => if f j = 0 then 1 else 0) _
      rw [e1, hL, Finset.sum_range_add, Finset.sum_range_add]
      have s1 : ∑ j ∈ Finset.range a, (if f j = 0 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hf : f j = 1 := by simp only [f]; rw [if_pos (Finset.mem_range.mp hj)]
        simp [hf]
      have s2 : ∑ j ∈ Finset.range b, (if f (a + j) = 0 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj; have := Finset.mem_range.mp hj
        have hf : f (a + j) = k + 2 := by simp only [f]; rw [if_neg (by omega), if_pos (by omega)]
        simp [hf]
      have s3 : ∑ j ∈ Finset.range c, (if f (a + b + j) = 0 then 1 else 0) = c := by
        rw [Finset.sum_congr rfl (g := fun _ => 1)]; · simp
        intro j hj
        have hf : f (a + b + j) = 0 := by simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
        simp [hf]
      rw [s1, s2, s3]; ring
    rw [hcnt, hc, hs]
    zify [hle1, hBA, hyp]
    ring
