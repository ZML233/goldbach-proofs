import Mathlib

theorem Conjectures.Goldbach.Hpz54aMirror : (by
  classical
  exact
    ∀ (n : ℕ) (x : Fin n → ℝ) (f : ℝ → ℝ) (c ε : ℝ),
      0 < n → Even n → (∑ i, x i) = 1 →
      let P := (Finset.univ : Finset (Fin n)).powerset
      let t := fun S : Finset (Fin n) => ∑ i ∈ S, x i
      (∀ S ∈ P, |f (t S) + f (1-t S) - c| ≤ ε) →
      2 * |∑ S ∈ P, (-1:ℝ)^(n-S.card) * f (t S)| ≤ 2^n * ε) := by
  classical
  intro n x f c ε hn he hx
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  let t : Finset (Fin n) → ℝ := fun S => ∑ i ∈ S, x i
  change (∀ S ∈ P, |f (t S) + f (1 - t S) - c| ≤ ε) →
    2 * |∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S)| ≤ 2 ^ n * ε
  intro hb
  have hcard_le : ∀ S ∈ P, S.card ≤ n := by
    intro S hS
    have hsub : S ⊆ (Finset.univ : Finset (Fin n)) := (Finset.mem_powerset.mp hS)
    simpa using Finset.card_le_card hsub
  have hsign : ∀ S ∈ P, (-1 : ℝ) ^ (n - S.card) = (-1 : ℝ) ^ S.card := by
    intro S hS
    have hle := hcard_le S hS
    rcases he with ⟨r, hr⟩
    have hmod : (n - S.card) % 2 = S.card % 2 := by
      omega
    calc
      (-1 : ℝ) ^ (n - S.card) = (-1 : ℝ) ^ ((n - S.card) % 2) := by
        rw [neg_one_pow_eq_pow_mod_two]
      _ = (-1 : ℝ) ^ (S.card % 2) := by rw [hmod]
      _ = (-1 : ℝ) ^ S.card := by rw [← neg_one_pow_eq_pow_mod_two]
  let σ : Finset (Fin n) → Finset (Fin n) := fun S => (Finset.univ : Finset (Fin n)) \ S
  have hσ_mem : ∀ S ∈ P, σ S ∈ P := by
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hσ_invol : ∀ S, σ (σ S) = S := by
    intro S
    ext a
    simp [σ]
  have hσ_card : ∀ S ∈ P, (σ S).card = n - S.card := by
    intro S hS
    dsimp [σ]
    rw [Finset.card_sdiff]
    simp
  have ht_comp : ∀ S ∈ P, t (σ S) = 1 - t S := by
    intro S hS
    have hsub : S ⊆ (Finset.univ : Finset (Fin n)) := Finset.mem_powerset.mp hS
    have hs := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset (Fin n))) (f := x) hsub
    have h2 : ∑ i : Fin n, x i = 1 := hx
    dsimp [t, σ]
    linarith
  have hsign_comp : ∀ S ∈ P, (-1 : ℝ) ^ (n - (σ S).card) = (-1 : ℝ) ^ (n - S.card) := by
    intro S hS
    have hc := hσ_card S hS
    have hle := hcard_le S hS
    rw [hc]
    have hsub2 : n - (n - S.card) = S.card := by omega
    rw [hsub2]
    exact (hsign S hS).symm
  have hsum_sign0 : ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) = 0 := by
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    have hint := Finset.sum_powerset_neg_one_pow_card_of_nonempty (x := (Finset.univ : Finset (Fin n))) hne
    have hR : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℝ) ^ S.card = 0 := by
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hint
      simpa [Int.cast_sum, Int.cast_pow] using hcast
    calc
      ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) = ∑ S ∈ P, (-1 : ℝ) ^ S.card := by
        apply Finset.sum_congr rfl
        intro S hS
        exact hsign S hS
      _ = 0 := by simpa [P] using hR
  let B : ℝ := ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S)
  have hB' : ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t (σ S)) = B := by
    dsimp [B]
    refine Finset.sum_bij (fun S _ => σ S) ?_ ?_ ?_ ?_
    · intro S hS
      exact hσ_mem S hS
    · intro S1 hS1 S2 hS2 h
      calc
        S1 = σ (σ S1) := (hσ_invol S1).symm
        _ = σ (σ S2) := by rw [h]
        _ = S2 := hσ_invol S2
    · intro T hT
      exact ⟨σ T, hσ_mem T hT, hσ_invol T⟩
    · intro S hS
      have hsc := hsign_comp S hS
      rw [← hsc]
  have h2B : 2 * B = ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S)) - c) := by
    have h1 : 2 * B = ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S))) := by
      have hBdef : B = ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S) := rfl
      calc
        2 * B = B + B := by ring
        _ = (∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S)) + B := by
          nth_rewrite 1 [hBdef]
          rfl
        _ = ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S) +
            ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t (σ S)) := by
          rw [← hB']
        _ = ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro S hS
          ring
    -- subtract c times sign sum
    have h2 : ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S)) - c) =
        ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S))) -
        c * ∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      ring
    rw [h1, h2, hsum_sign0]
    ring
  have hsign_abs : ∀ S ∈ P, |(-1 : ℝ) ^ (n - S.card)| = 1 := by
    intro S hS
    rw [abs_pow]
    norm_num
  have hterm : ∀ S ∈ P, |(-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S)) - c)| ≤ ε := by
    intro S hS
    rw [abs_mul, hsign_abs S hS, one_mul]
    have hmem := hσ_mem S hS
    have hc := hb (σ S) hmem
    have h1t : 1 - t (σ S) = t S := by linarith [ht_comp S hS]
    rw [h1t] at hc
    simpa [add_comm] using hc
  have hsum_eps : ∑ S ∈ P, ε = 2 ^ n * ε := by
    dsimp [P]
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    2 * |∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * f (t S)| = 2 * |B| := by rfl
    _ = |2 * B| := by rw [abs_mul]; norm_num
    _ = |∑ S ∈ P, (-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S)) - c)| := by rw [h2B]
    _ ≤ ∑ S ∈ P, |(-1 : ℝ) ^ (n - S.card) * (f (t S) + f (t (σ S)) - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ P, ε := Finset.sum_le_sum hterm
    _ = 2 ^ n * ε := hsum_eps
