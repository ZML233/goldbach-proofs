import Mathlib

private lemma quad_update_rh {n : ℕ} (H : Fin n → Fin n → ℚ) (hH : ∀ i j, H i j = H j i)
    (x : Fin n → ℚ) (i₀ : Fin n) (t : ℚ) :
    (∑ i, ∑ j, Function.update x i₀ (x i₀ + t) i * H i j * Function.update x i₀ (x i₀ + t) j) =
      (∑ i, ∑ j, x i * H i j * x j) + 2 * t * (∑ j, H i₀ j * x j) + t ^ 2 * H i₀ i₀ := by
  let x' := Function.update x i₀ (x i₀ + t)
  have hx' : ∀ i, x' i = x i + if i = i₀ then t else 0 := by
    intro i
    by_cases h : i = i₀
    · subst h; simp [x']
    · simp [x', h]
  have hterm : ∀ i j, x' i * H i j * x' j =
      x i * H i j * x j +
      (if i = i₀ then t * H i j * x j else 0) +
      (if j = i₀ then x i * H i j * t else 0) +
      (if i = i₀ ∧ j = i₀ then t ^ 2 * H i j else 0) := by
    intro i j
    rw [hx' i, hx' j]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj] <;> ring
  change ∑ i, ∑ j, x' i * H i j * x' j = _
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i = i₀ then t * H i j * x j else 0) =
      t * ∑ j : Fin n, H i₀ j * x j := by
    have : ∀ i : Fin n, ∑ j : Fin n, (if i = i₀ then t * H i j * x j else 0) =
        if i = i₀ then t * ∑ j : Fin n, H i₀ j * x j else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp [Finset.mul_sum, mul_assoc]
      · simp [hi]
    simp [this]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if j = i₀ then x i * H i j * t else 0) =
      t * ∑ i : Fin n, H i₀ i * x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hH i i₀]; ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if i = i₀ ∧ j = i₀ then t ^ 2 * H i j else 0) =
      t ^ 2 * H i₀ i₀ := by
    have : ∀ i : Fin n, ∑ j : Fin n, (if i = i₀ ∧ j = i₀ then t ^ 2 * H i j else 0) =
        if i = i₀ then t ^ 2 * H i₀ i₀ else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    simp [this]
  rw [h1, h2, h3]
  ring

private lemma round_cost_rh {n : ℕ} (H : Fin n → Fin n → ℚ) (hH : ∀ i j, H i j = H j i)
    (x : Fin n → ℚ) (S : Finset (Fin n)) :
    ∃ y : Fin n → ℚ,
      (∀ i ∈ S, ∃ z : ℤ, y i = z ∧ |y i - x i| < 1) ∧
      (∀ i, i ∉ S → y i = x i) ∧
      (∑ i, ∑ j, y i * H i j * y j) ≤
        (∑ i, ∑ j, x i * H i j * x j) +
          ∑ i ∈ S, H i i * (x i - (⌊x i⌋ : ℤ)) * (1 - (x i - (⌊x i⌋ : ℤ))) := by
  let q : (Fin n → ℚ) → ℚ := fun u => ∑ i, ∑ j, u i * H i j * u j
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simp, by simp, by simp⟩
  | @insert i₀ S hi₀ ih =>
    set f₀ : ℚ := x i₀ - (⌊x i₀⌋ : ℤ)
    have hf₀_nonneg : 0 ≤ f₀ := sub_nonneg.mpr (Int.floor_le (x i₀))
    have hf₀_lt : f₀ < 1 := by
      have h := Int.lt_floor_add_one (x i₀)
      linarith
    set x₀ := Function.update x i₀ (x i₀ + (-f₀))
    set x₁ := Function.update x i₀ (x i₀ + (1 - f₀))
    have hq₀ : q x₀ = q x + 2 * (-f₀) * (∑ j, H i₀ j * x j) + (-f₀) ^ 2 * H i₀ i₀ :=
      quad_update_rh H hH x i₀ (-f₀)
    have hq₁ : q x₁ = q x + 2 * (1 - f₀) * (∑ j, H i₀ j * x j) + (1 - f₀) ^ 2 * H i₀ i₀ :=
      quad_update_rh H hH x i₀ (1 - f₀)
    have hcomb : (1 - f₀) * q x₀ + f₀ * q x₁ = q x + H i₀ i₀ * f₀ * (1 - f₀) := by
      rw [hq₀, hq₁]; ring
    obtain ⟨x', z₀, hz₀, hdist₀, hother, hq'⟩ : ∃ (x' : Fin n → ℚ) (z₀ : ℤ),
        x' i₀ = z₀ ∧ |x' i₀ - x i₀| < 1 ∧ (∀ i, i ≠ i₀ → x' i = x i) ∧
        q x' ≤ q x + H i₀ i₀ * f₀ * (1 - f₀) := by
      by_cases h0 : f₀ = 0
      · refine ⟨x, ⌊x i₀⌋, by linarith, by simp, fun _ _ => rfl, ?_⟩
        rw [h0]; ring_nf; exact le_rfl
      · have hf₀_pos : 0 < f₀ := lt_of_le_of_ne hf₀_nonneg (Ne.symm h0)
        by_cases hle : q x₀ ≤ q x₁
        · refine ⟨x₀, ⌊x i₀⌋, ?_, ?_, ?_, ?_⟩
          · simp only [x₀, Function.update_self]; dsimp only [f₀]; ring
          · simp only [x₀, Function.update_self, add_sub_cancel_left, abs_neg]
            rw [abs_of_nonneg hf₀_nonneg]; exact hf₀_lt
          · intro i hi; simp [x₀, hi]
          · nlinarith
        · refine ⟨x₁, ⌊x i₀⌋ + 1, ?_, ?_, ?_, ?_⟩
          · simp only [x₁, Function.update_self]; dsimp only [f₀]; push_cast; ring
          · simp only [x₁, Function.update_self, add_sub_cancel_left]
            rw [abs_of_nonneg (by linarith)]; linarith
          · intro i hi; simp [x₁, hi]
          · nlinarith
    rcases ih x' with ⟨y, hyS, hynotS, hqy⟩
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨z₀, by rw [hynotS i hi₀, hz₀], by rw [hynotS i hi₀]; exact hdist₀⟩
      · rcases hyS i hiS with ⟨z, hzy, hzd⟩
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
        exact ⟨z, hzy, by rw [← hother i hne]; exact hzd⟩
    · intro i hi
      have hne : i ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self i₀ S)
      have hnotS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      rw [hynotS i hnotS, hother i hne]
    · rw [Finset.sum_insert hi₀]
      have hsum_eq : ∑ i ∈ S, H i i * (x' i - ↑⌊x' i⌋) * (1 - (x' i - ↑⌊x' i⌋)) =
          ∑ i ∈ S, H i i * (x i - ↑⌊x i⌋) * (1 - (x i - ↑⌊x i⌋)) := by
        apply Finset.sum_congr rfl
        intro i hiS
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
        rw [hother i hne]
      rw [hsum_eq] at hqy
      linarith

theorem Conjectures.Goldbach.Hpz26mRoundHeight : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let q := fun x : Fin n → ℚ => ∑ i, ∑ j, x i * H i j * x j
      ∀ (x : Fin n → ℚ) (N : ℕ), 0 < N →
      (∀ i, |x i| ≤ 1) → q x < 0 →
      let v := fun i => (N : ℚ) * x i
      (∑ i ∈ Finset.univ.filter (fun i => ¬ ∃ z : ℤ, v i = z), max (H i i) 0) <
        4 * (N : ℚ)^2 * (-q x) →
      ∃ z : Fin n → ℤ, (∀ i, |z i| ≤ (N : ℤ) ∧ |(z i : ℚ) - v i| < 1) ∧
        q (fun i => (z i : ℚ)) < 0) := by
  classical
  intro n H hH
  dsimp only
  intro x N hN hx hqx
  set v : Fin n → ℚ := fun i => (N : ℚ) * x i
  set S : Finset (Fin n) := Finset.univ.filter (fun i => ¬ ∃ z : ℤ, v i = z)
  intro hbound
  rcases round_cost_rh H hH v S with ⟨y, hyS, hynotS, hqy⟩
  have hy_all : ∀ i : Fin n, ∃ z : ℤ, y i = z ∧ |y i - v i| < 1 := by
    intro i
    by_cases hi : i ∈ S
    · exact hyS i hi
    · have hex : ∃ z : ℤ, v i = z := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      rcases hex with ⟨z, hz⟩
      refine ⟨z, by rw [hynotS i hi, hz], ?_⟩
      rw [hynotS i hi, sub_self, abs_zero]
      exact zero_lt_one
  choose z hz_eq hz_dist using hy_all
  refine ⟨z, ?_, ?_⟩
  · intro i
    refine ⟨?_, by rw [← hz_eq i]; exact hz_dist i⟩
    have hv_le : |v i| ≤ (N : ℚ) := by
      simp only [v, abs_mul, Nat.abs_cast]
      calc (N : ℚ) * |x i| ≤ (N : ℚ) * 1 :=
            mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg N)
        _ = (N : ℚ) := mul_one _
    have h1 : |(z i : ℚ) - v i| < 1 := by rw [← hz_eq i]; exact hz_dist i
    rw [abs_lt] at h1
    rw [abs_le] at hv_le
    have hupper : (z i : ℚ) < (N : ℚ) + 1 := by linarith
    have hlower : -((N : ℚ) + 1) < (z i : ℚ) := by linarith
    have hu_int : z i < (N : ℤ) + 1 := by exact_mod_cast hupper
    have hl_int : -((N : ℤ) + 1) < z i := by exact_mod_cast hlower
    rw [abs_le]
    omega
  · have hqv : (∑ i, ∑ j, v i * H i j * v j) = (N : ℚ) ^ 2 * (∑ i, ∑ j, x i * H i j * x j) := by
      simp only [v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum_le : ∑ i ∈ S, H i i * (v i - (⌊v i⌋ : ℤ)) * (1 - (v i - (⌊v i⌋ : ℤ))) ≤
        (1 / 4 : ℚ) * ∑ i ∈ S, max (H i i) 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      set fi : ℚ := v i - (⌊v i⌋ : ℤ)
      have hfi0 : 0 ≤ fi := sub_nonneg.mpr (Int.floor_le (v i))
      have hfi1 : fi ≤ 1 := le_of_lt (by have := Int.lt_floor_add_one (v i); linarith)
      have hprod0 : 0 ≤ fi * (1 - fi) := mul_nonneg hfi0 (sub_nonneg.mpr hfi1)
      have hprod4 : fi * (1 - fi) ≤ 1 / 4 := by nlinarith [sq_nonneg (fi - 1 / 2)]
      have hmax1 : H i i ≤ max (H i i) 0 := le_max_left _ _
      have hmax0 : 0 ≤ max (H i i) 0 := le_max_right _ _
      calc H i i * fi * (1 - fi) = H i i * (fi * (1 - fi)) := by ring
        _ ≤ max (H i i) 0 * (fi * (1 - fi)) := mul_le_mul_of_nonneg_right hmax1 hprod0
        _ ≤ max (H i i) 0 * (1 / 4) := mul_le_mul_of_nonneg_left hprod4 hmax0
        _ = (1 / 4) * max (H i i) 0 := by ring
    have hq_eq : (∑ i, ∑ j, (z i : ℚ) * H i j * (z j : ℚ)) = ∑ i, ∑ j, y i * H i j * y j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hz_eq i, hz_eq j]
    rw [hq_eq]
    linarith
