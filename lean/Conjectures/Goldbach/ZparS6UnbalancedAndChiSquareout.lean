import Mathlib

theorem Conjectures.Goldbach.ZparS6UnbalancedAndChiSquareout : (by
  classical
  exact (
(∀ (I J : Type) [Fintype I] [Fintype J] (K : I → J → ℝ),
    let gram : J → J → ℝ := fun j₁ j₂ => ∑ i : I, K i j₁ * K i j₂;
    let mulGram : I → J → ℝ := fun i j => ∑ k : J, K i k * gram k j;
    let S2 : ℝ := ∑ i : I, ∑ j : J, (K i j) ^ 2;
    let S4 : ℝ := ∑ j₁ : J, ∑ j₂ : J, (gram j₁ j₂) ^ 2;
    let S6 : ℝ := ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J, gram j₁ j₂ * gram j₂ j₃ * gram j₃ j₁;
    (S6 = ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J,
      K i₁ j₁ * K i₁ j₂ * K i₂ j₂ * K i₂ j₃ * K i₃ j₃ * K i₃ j₁) ∧
    (S6 = ∑ i : I, ∑ j : J, (mulGram i j) ^ 2) ∧
    (0 ≤ S6) ∧
    (S4 ^ 2 ≤ S2 * S6) ∧
    (∀ (a : I → ℝ) (b : J → ℝ),
      (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 6 ≤
        (∑ i : I, (a i) ^ 2) ^ 3 * (∑ j : J, (b j) ^ 2) ^ 3 * S6)) ∧
  (∀ (I J : Type) (f : I → ℝ) (g : J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J),
    ((f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₁) * (f i₂ * g j₂) =
      (f i₁) ^ 2 * (f i₂) ^ 2 * (g j₁) ^ 2 * (g j₂) ^ 2) ∧
    (0 ≤ (f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₁) * (f i₂ * g j₂))) ∧
  (∀ (I J : Type) (f : I → ℝ) (g : J → ℝ) (i₁ i₂ i₃ : I) (j₁ j₂ j₃ : J),
    ((f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₂) *
        (f i₂ * g j₃) * (f i₃ * g j₃) * (f i₃ * g j₁) =
      (f i₁) ^ 2 * (f i₂) ^ 2 * (f i₃) ^ 2 *
        (g j₁) ^ 2 * (g j₂) ^ 2 * (g j₃) ^ 2) ∧
    (0 ≤ (f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₂) *
        (f i₂ * g j₃) * (f i₃ * g j₃) * (f i₃ * g j₁)))
)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I J _ _ K
    intro gram mulGram S2 S4 S6
    have hgsym : ∀ j₁ j₂ : J, gram j₁ j₂ = gram j₂ j₁ := by
      intro j₁ j₂
      dsimp only [gram]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hS6_c6 : S6 = ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J,
        K i₁ j₁ * K i₁ j₂ * K i₂ j₂ * K i₂ j₃ * K i₃ j₃ * K i₃ j₁ := by
      dsimp only [S6, gram]
      calc ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J,
              (∑ i₁ : I, K i₁ j₁ * K i₁ j₂) *
              (∑ i₂ : I, K i₂ j₂ * K i₂ j₃) *
              (∑ i₃ : I, K i₃ j₃ * K i₃ j₁)
          = ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J,
              ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I,
              K i₁ j₁ * K i₁ j₂ * K i₂ j₂ * K i₂ j₃ * K i₃ j₃ * K i₃ j₁ := by
              refine Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ =>
                Finset.sum_congr rfl fun j₃ _ => ?_
              rw [mul_assoc, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i₃ _ => by ring
        _ = ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ j₁ : J, ∑ j₂ : J, ∑ j₃ : J,
              K i₁ j₁ * K i₁ j₂ * K i₂ j₂ * K i₂ j₃ * K i₃ j₃ * K i₃ j₁ := by
              conv_lhs =>
                arg 2; ext j₁; arg 2; ext j₂
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j₁
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁; arg 2; ext j₁; arg 2; ext j₂
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁; arg 2; ext j₁
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁; arg 2; ext i₂; arg 2; ext j₁; arg 2; ext j₂
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁; arg 2; ext i₂; arg 2; ext j₁
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i₁; arg 2; ext i₂
                rw [Finset.sum_comm]
    have hS6_sq : S6 = ∑ i : I, ∑ j : J, (mulGram i j) ^ 2 := by
      have hR : ∑ i : I, ∑ j : J, (mulGram i j) ^ 2 = S6 := by
        calc ∑ i : I, ∑ j : J, (mulGram i j) ^ 2
            = ∑ i : I, ∑ j : J, ∑ k₁ : J, ∑ k₂ : J,
                K i k₁ * K i k₂ * (gram k₁ j * gram k₂ j) := by
                refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                dsimp only [mulGram]
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₂ _ => by ring
          _ = ∑ j : J, ∑ k₁ : J, ∑ k₂ : J,
                (∑ i : I, K i k₁ * K i k₂) * (gram k₁ j * gram k₂ j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                rw [← Finset.sum_mul]
          _ = ∑ k₁ : J, ∑ k₂ : J, ∑ j : J,
                gram k₁ k₂ * gram k₂ j * gram j k₁ := by
                conv_lhs =>
                  arg 2; ext j
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext k₁
                  rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k₁ _ =>
                  Finset.sum_congr rfl fun k₂ _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                have h1 : (∑ i : I, K i k₂ * K i k₁) = gram k₁ k₂ := hgsym k₂ k₁
                rw [h1, hgsym k₁ j]
                ring
      exact hR.symm
    have hS6_nn : 0 ≤ S6 := by
      rw [hS6_sq]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hS4_inner : S4 = ∑ i : I, ∑ j : J, K i j * mulGram i j := by
      have hR : ∑ i : I, ∑ j : J, K i j * mulGram i j = S4 := by
        calc ∑ i : I, ∑ j : J, K i j * mulGram i j
            = ∑ i : I, ∑ j : J, ∑ k : J, K i j * K i k * gram k j := by
                refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                dsimp only [mulGram]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ j : J, ∑ k : J, (∑ i : I, K i j * K i k) * gram k j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_mul]
          _ = S4 := by
                dsimp only [S4, gram]
                refine Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => ?_
                have hs : (∑ i : I, K i k * K i j) = ∑ i : I, K i j * K i k :=
                  Finset.sum_congr rfl fun i _ => by ring
                rw [hs, sq]
      exact hR.symm
    have hSchatten : S4 ^ 2 ≤ S2 * S6 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × J))
        (fun p => K p.1 p.2) (fun p => mulGram p.1 p.2)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
      rw [← hS4_inner, ← hS6_sq] at hcs
      exact hcs
    have hbilin : ∀ (a : I → ℝ) (b : J → ℝ),
        (∑ i : I, ∑ j : J, a i * b j * K i j) ^ 6 ≤
          (∑ i : I, (a i) ^ 2) ^ 3 * (∑ j : J, (b j) ^ 2) ^ 3 * S6 := by
      intro a b
      set A : ℝ := ∑ i : I, (a i) ^ 2
      set B : ℝ := ∑ j : J, (b j) ^ 2
      set L : ℝ := ∑ i : I, ∑ j : J, a i * b j * K i j
      set q1 : ℝ := ∑ i : I, (∑ j : J, K i j * b j) ^ 2
      set q2 : ℝ := ∑ j : J, (∑ k : J, gram j k * b k) ^ 2
      set q3 : ℝ := ∑ i : I, (∑ j : J, mulGram i j * b j) ^ 2
      have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hq1nn : 0 ≤ q1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hq2nn : 0 ≤ q2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hstep1 : L ^ 2 ≤ A * q1 := by
        have hLeq : L = ∑ i : I, a i * (∑ j : J, K i j * b j) := by
          dsimp only [L]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hLeq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => ∑ j : J, K i j * b j)
      have hstep2 : q1 ^ 2 ≤ B * q2 := by
        have hq1eq : q1 = ∑ j₁ : J, b j₁ * (∑ j₂ : J, gram j₁ j₂ * b j₂) := by
          dsimp only [q1]
          calc ∑ i : I, (∑ j₁ : J, K i j₁ * b j₁) ^ 2
              = ∑ i : I, ∑ j₁ : J, ∑ j₂ : J, K i j₁ * K i j₂ * (b j₁ * b j₂) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j₂ _ => by ring
            _ = ∑ j₁ : J, ∑ j₂ : J, (∑ i : I, K i j₁ * K i j₂) * (b j₁ * b j₂) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j₁ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j₂ _ => ?_
                  rw [← Finset.sum_mul]
            _ = ∑ j₁ : J, b j₁ * (∑ j₂ : J, gram j₁ j₂ * b j₂) := by
                  refine Finset.sum_congr rfl fun j₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j₂ _ => ?_
                  dsimp only [gram]
                  ring
        rw [hq1eq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => ∑ k : J, gram j k * b k)
      have hstep3 : q2 ^ 2 ≤ q1 * q3 := by
        have hq2eq : q2 = ∑ i : I, (∑ j : J, K i j * b j) * (∑ j' : J, mulGram i j' * b j') := by
          have hR : ∑ i : I, (∑ j : J, K i j * b j) * (∑ j' : J, mulGram i j' * b j') = q2 := by
            calc ∑ i : I, (∑ j : J, K i j * b j) * (∑ j' : J, mulGram i j' * b j')
                = ∑ i : I, ∑ j : J, ∑ j' : J, ∑ k : J,
                    K i j * K i k * (gram k j' * b j * b j') := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j' _ => ?_
                    dsimp only [mulGram]
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ j : J, ∑ j' : J, ∑ k : J,
                    (∑ i : I, K i j * K i k) * (gram k j' * b j * b j') := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j' _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← Finset.sum_mul]
              _ = ∑ k : J, (∑ j : J, gram k j * b j) * (∑ j' : J, gram k j' * b j') := by
                    conv_lhs =>
                      arg 2; ext j
                      rw [Finset.sum_comm]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j' _ => ?_
                    rw [hgsym k j]
                    dsimp only [gram]
                    ring
              _ = q2 := by
                    dsimp only [q2]
                    refine Finset.sum_congr rfl fun k _ => (sq _).symm
          exact hR.symm
        rw [hq2eq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i => ∑ j : J, K i j * b j)
          (fun i => ∑ j' : J, mulGram i j' * b j')
      have hstep4 : q3 ≤ B * S6 := by
        calc q3
            ≤ ∑ i : I, (∑ j : J, (mulGram i j) ^ 2) * B := by
                refine Finset.sum_le_sum fun i _ => ?_
                exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => mulGram i j) b
          _ = (∑ i : I, ∑ j : J, (mulGram i j) ^ 2) * B := (Finset.sum_mul _ _ _).symm
          _ = B * S6 := by rw [← hS6_sq, mul_comm]
      have hq1_4 : q1 ^ 4 ≤ q1 * (B ^ 3 * S6) := by
        calc q1 ^ 4 = (q1 ^ 2) ^ 2 := by ring
          _ ≤ (B * q2) ^ 2 := by gcongr
          _ = B ^ 2 * q2 ^ 2 := by ring
          _ ≤ B ^ 2 * (q1 * q3) := mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _)
          _ = q1 * (B ^ 2 * q3) := by ring
          _ ≤ q1 * (B ^ 2 * (B * S6)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hstep4 (sq_nonneg _)) hq1nn
          _ = q1 * (B ^ 3 * S6) := by ring
      rcases eq_or_lt_of_le hq1nn with hq1z | hq1pos
      · have hLz : L ^ 2 = 0 := by
          have : L ^ 2 ≤ 0 := by rw [← hq1z, mul_zero] at hstep1; exact hstep1
          exact le_antisymm this (sq_nonneg _)
        calc L ^ 6 = (L ^ 2) ^ 3 := by ring
          _ = 0 := by rw [hLz]; norm_num
          _ ≤ A ^ 3 * B ^ 3 * S6 :=
              mul_nonneg (mul_nonneg (pow_nonneg hAnn 3) (pow_nonneg hBnn 3)) hS6_nn
      · have hq1_3 : q1 ^ 3 ≤ B ^ 3 * S6 := by
          have : q1 * q1 ^ 3 ≤ q1 * (B ^ 3 * S6) := by
            calc q1 * q1 ^ 3 = q1 ^ 4 := by ring
              _ ≤ q1 * (B ^ 3 * S6) := hq1_4
          exact le_of_mul_le_mul_left this hq1pos
        calc L ^ 6 = (L ^ 2) ^ 3 := by ring
          _ ≤ (A * q1) ^ 3 := by gcongr
          _ = A ^ 3 * q1 ^ 3 := by ring
          _ ≤ A ^ 3 * (B ^ 3 * S6) :=
              mul_le_mul_of_nonneg_left hq1_3 (pow_nonneg hAnn 3)
          _ = A ^ 3 * B ^ 3 * S6 := by ring
    exact ⟨hS6_c6, hS6_sq, hS6_nn, hSchatten, hbilin⟩
  · intro I J f g i₁ i₂ j₁ j₂
    have heq : (f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₁) * (f i₂ * g j₂) =
        (f i₁) ^ 2 * (f i₂) ^ 2 * (g j₁) ^ 2 * (g j₂) ^ 2 := by ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
  · intro I J f g i₁ i₂ i₃ j₁ j₂ j₃
    have heq : (f i₁ * g j₁) * (f i₁ * g j₂) * (f i₂ * g j₂) *
        (f i₂ * g j₃) * (f i₃ * g j₃) * (f i₃ * g j₁) =
        (f i₁) ^ 2 * (f i₂) ^ 2 * (f i₃) ^ 2 *
          (g j₁) ^ 2 * (g j₂) ^ 2 * (g j₃) ^ 2 := by ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _))
        (sq_nonneg _))
      (sq_nonneg _)
