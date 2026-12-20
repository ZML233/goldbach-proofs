import Mathlib

theorem Conjectures.Goldbach.ZparK4FourthMomentHolder : (by
  classical
  exact (
(∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ),
    let S4 : ℝ := ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
      K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂;
    (∑ j₁ : J, ∑ j₂ : J, (∑ i : I, K i j₁ * K i j₂) ^ 2 = S4) ∧
    (∑ i₁ : I, ∑ i₂ : I, (∑ j : J, K i₁ j * K i₂ j) ^ 2 = S4) ∧
    (0 ≤ S4)) ∧
  (∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ) (a : I → ℝ) (b : J → ℝ),
    let S4 : ℝ := ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
      K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂;
    (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 4 ≤
      (∑ i : I, (a i) ^ 2) ^ 2 * (∑ j : J, (b j) ^ 2) ^ 2 * S4) ∧
  (∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) (A B : ℝ),
    0 ≤ A → 0 ≤ B → (∀ i : I, |a i| ≤ A) → (∀ j : J, |b j| ≤ B) →
    let S4 : ℝ := ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
      K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂;
    (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 4 ≤
      A ^ 2 * (∑ i : I, |a i|) ^ 2 * B ^ 2 * (∑ j : J, |b j|) ^ 2 * S4) ∧
  (let H : Fin 2 → Fin 2 → ℝ := fun i j => if i = 1 ∧ j = 1 then -1 else 1;
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
      H i₁ j₁ * H i₁ j₂ * H i₂ j₁ * H i₂ j₂) = 8)
)) := by
  have hG : ∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ),
      ∑ j₁ : J, ∑ j₂ : J, (∑ i : I, K i j₁ * K i j₂) ^ 2 =
        ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
    intro I J _ _ K
    have e : ∀ j₁ j₂ : J, (∑ i : I, K i j₁ * K i j₂) ^ 2 =
        ∑ i₁ : I, ∑ i₂ : I, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
      intro j₁ j₂
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => by ring))
    simp_rw [e]
    refine (Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl (fun i₁ _ => ?_)
    refine (Finset.sum_congr rfl (fun j₁ _ => Finset.sum_comm)).trans ?_
    exact Finset.sum_comm
  have hH : ∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ),
      ∑ i₁ : I, ∑ i₂ : I, (∑ j : J, K i₁ j * K i₂ j) ^ 2 =
        ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
    intro I J _ _ K
    refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => by ring))
  have hS4 : ∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ),
      0 ≤ ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
    intro I J _ _ K
    rw [← hG I J K]
    positivity
  have hHold : ∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ) (a : I → ℝ) (b : J → ℝ),
      (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 4 ≤
        (∑ i : I, (a i) ^ 2) ^ 2 * (∑ j : J, (b j) ^ 2) ^ 2 *
          ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
    intro I J _ _ K a b
    set c : I → ℝ := fun i => ∑ j : J, b j * K i j with hc
    have hX : ∑ i : I, ∑ j : J, a i * b j * K i j = ∑ i : I, a i * c i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    set Y : ℝ := ∑ i : I, c i ^ 2 with hY
    have hY2 : Y = ∑ j₁ : J, ∑ j₂ : J, (b j₁ * b j₂) * (∑ i : I, K i j₁ * K i j₂) := by
      have e : ∀ i : I, c i ^ 2 = ∑ j₁ : J, ∑ j₂ : J, (b j₁ * b j₂) * (K i j₁ * K i j₂) := by
        intro i
        simp only [hc]
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => by ring))
      rw [hY]
      simp_rw [e, Finset.mul_sum]
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl (fun j₁ _ => ?_)
      exact Finset.sum_comm
    have hY0 : 0 ≤ Y := by positivity
    have cs1 : (∑ i : I, a i * c i) ^ 2 ≤ (∑ i : I, a i ^ 2) * Y :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have cs2 : Y ^ 2 ≤ (∑ j : J, b j ^ 2) ^ 2 *
        ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
      rw [hY2, ← hG I J K]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ : Finset (J × J))
        (fun p => b p.1 * b p.2) (fun p => ∑ i : I, K i p.1 * K i p.2)
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
      have hb : ∑ x : J, ∑ y : J, (b x * b y) ^ 2 = (∑ j : J, b j ^ 2) ^ 2 := by
        rw [sq (∑ j : J, b j ^ 2), Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
      rw [hb] at h
      exact h
    have hA0 : 0 ≤ ∑ i : I, a i ^ 2 := by positivity
    rw [hX]
    calc (∑ i : I, a i * c i) ^ 4 = ((∑ i : I, a i * c i) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i : I, a i ^ 2) * Y) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) cs1 2
      _ = (∑ i : I, a i ^ 2) ^ 2 * Y ^ 2 := by ring
      _ ≤ (∑ i : I, a i ^ 2) ^ 2 * ((∑ j : J, b j ^ 2) ^ 2 *
            ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂) :=
          mul_le_mul_of_nonneg_left cs2 (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I J _ _ K
    exact ⟨hG I J K, hH I J K, hS4 I J K⟩
  · intro I J _ _ K a b
    exact hHold I J K a b
  · intro I J _ _ K a b A B hA hB ha hb
    have h2 := hHold I J K a b
    have hS := hS4 I J K
    have hsa : ∑ i : I, a i ^ 2 ≤ A * ∑ i : I, |a i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := ha i
      have h0 := abs_nonneg (a i)
      nlinarith [sq_abs (a i)]
    have hsb : ∑ j : J, b j ^ 2 ≤ B * ∑ j : J, |b j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := hb j
      have h0 := abs_nonneg (b j)
      nlinarith [sq_abs (b j)]
    have hA2 : (∑ i : I, a i ^ 2) ^ 2 ≤ (A * ∑ i : I, |a i|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsa 2
    have hB2 : (∑ j : J, b j ^ 2) ^ 2 ≤ (B * ∑ j : J, |b j|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsb 2
    calc (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 4
        ≤ (∑ i : I, (a i) ^ 2) ^ 2 * (∑ j : J, (b j) ^ 2) ^ 2 *
          ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := h2
      _ ≤ (A * ∑ i : I, |a i|) ^ 2 * (B * ∑ j : J, |b j|) ^ 2 *
          ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ * K i₁ j₂ * K i₂ j₁ * K i₂ j₂ := by
          gcongr
      _ = _ := by ring
  · simp [Fin.sum_univ_two]
    norm_num
