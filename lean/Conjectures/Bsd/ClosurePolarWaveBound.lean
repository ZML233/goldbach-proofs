import Mathlib

namespace ClosurePolarWaveBoundProof

lemma rect_diff_bound (H : ℝ → ℝ) (K0 : ℝ) (hK0 : 0 ≤ K0)
    (hH : ∀ x z : ℝ, |H x - H z| ≤ K0 * (1 + |x - z|))
    (a b c d : ℝ) (hab : 1 < b - a) (hcd : 1 < d - c) :
    |H (b - c) - H (b - d) - H (a - c) + H (a - d)| ≤
      4 * K0 * Real.sqrt (b - a) * Real.sqrt (d - c) := by
  have hba_pos : 0 < b - a := by linarith
  have hdc_pos : 0 < d - c := by linarith
  have hAlongCD :
      |H (b - c) - H (b - d) - H (a - c) + H (a - d)| ≤ 2 * K0 * (1 + (d - c)) := by
    have hEq : H (b - c) - H (b - d) - H (a - c) + H (a - d) =
        (H (b - c) - H (b - d)) - (H (a - c) - H (a - d)) := by ring
    rw [hEq]
    have h1 := hH (b - c) (b - d)
    have h2 := hH (a - c) (a - d)
    have hd1 : |(b - c) - (b - d)| = d - c := by
      have he1 : (b - c) - (b - d) = d - c := by ring
      rw [he1, abs_of_pos hdc_pos]
    have hd2 : |(a - c) - (a - d)| = d - c := by
      have he2 : (a - c) - (a - d) = d - c := by ring
      rw [he2, abs_of_pos hdc_pos]
    rw [hd1] at h1
    rw [hd2] at h2
    have hTri := abs_sub (H (b - c) - H (b - d)) (H (a - c) - H (a - d))
    linarith
  have hAlongAB :
      |H (b - c) - H (b - d) - H (a - c) + H (a - d)| ≤ 2 * K0 * (1 + (b - a)) := by
    have hEq : H (b - c) - H (b - d) - H (a - c) + H (a - d) =
        (H (b - c) - H (a - c)) - (H (b - d) - H (a - d)) := by ring
    rw [hEq]
    have h1 := hH (b - c) (a - c)
    have h2 := hH (b - d) (a - d)
    have hd1 : |(b - c) - (a - c)| = b - a := by
      have he1 : (b - c) - (a - c) = b - a := by ring
      rw [he1, abs_of_pos hba_pos]
    have hd2 : |(b - d) - (a - d)| = b - a := by
      have he2 : (b - d) - (a - d) = b - a := by ring
      rw [he2, abs_of_pos hba_pos]
    rw [hd1] at h1
    rw [hd2] at h2
    have hTri := abs_sub (H (b - c) - H (a - c)) (H (b - d) - H (a - d))
    linarith
  rcases le_total (b - a) (d - c) with hle | hle
  · have hSqrt : Real.sqrt (b - a) ≤ Real.sqrt (d - c) := Real.sqrt_le_sqrt hle
    have hSq : Real.sqrt (b - a) * Real.sqrt (b - a) = b - a := Real.mul_self_sqrt hba_pos.le
    have hStep : 1 + (b - a) ≤ 2 * Real.sqrt (b - a) * Real.sqrt (d - c) := by
      have hProd : Real.sqrt (b - a) * Real.sqrt (b - a) ≤ Real.sqrt (b - a) * Real.sqrt (d - c) :=
        mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg _)
      linarith
    have hMul : 2 * K0 * (1 + (b - a)) ≤ 2 * K0 * (2 * Real.sqrt (b - a) * Real.sqrt (d - c)) :=
      mul_le_mul_of_nonneg_left hStep (by positivity)
    linarith
  · have hSqrt : Real.sqrt (d - c) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt hle
    have hSq : Real.sqrt (d - c) * Real.sqrt (d - c) = d - c := Real.mul_self_sqrt hdc_pos.le
    have hStep : 1 + (d - c) ≤ 2 * Real.sqrt (b - a) * Real.sqrt (d - c) := by
      have hProd : Real.sqrt (d - c) * Real.sqrt (d - c) ≤ Real.sqrt (b - a) * Real.sqrt (d - c) :=
        mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg _)
      linarith
    have hMul : 2 * K0 * (1 + (d - c)) ≤ 2 * K0 * (2 * Real.sqrt (b - a) * Real.sqrt (d - c)) :=
      mul_le_mul_of_nonneg_left hStep (by positivity)
    linarith

lemma exp_cross_eq (a b c d : ℝ) :
    let E : ℝ → ℝ := fun x => 4 * (Real.exp (x / 2) + Real.exp (-x / 2))
    let M : ℝ → ℝ → ℝ := fun s t => 2 * (Real.exp (-s / 2) - Real.exp (-t / 2))
    let N : ℝ → ℝ → ℝ := fun s t => 2 * (Real.exp (t / 2) - Real.exp (s / 2))
    M a b * N c d + M c d * N a b = E (b - c) - E (b - d) - E (a - c) + E (a - d) := by
  intro E M N
  dsimp only [E, M, N]
  have e1 : Real.exp (-a / 2) * Real.exp (d / 2) = Real.exp (-(a - d) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-a / 2) * Real.exp (c / 2) = Real.exp (-(a - c) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-b / 2) * Real.exp (d / 2) = Real.exp (-(b - d) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-b / 2) * Real.exp (c / 2) = Real.exp (-(b - c) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e5 : Real.exp (-c / 2) * Real.exp (b / 2) = Real.exp ((b - c) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e6 : Real.exp (-c / 2) * Real.exp (a / 2) = Real.exp ((a - c) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e7 : Real.exp (-d / 2) * Real.exp (b / 2) = Real.exp ((b - d) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e8 : Real.exp (-d / 2) * Real.exp (a / 2) = Real.exp ((a - d) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * (Real.exp (-a / 2) - Real.exp (-b / 2)) * (2 * (Real.exp (d / 2) - Real.exp (c / 2))) +
        2 * (Real.exp (-c / 2) - Real.exp (-d / 2)) * (2 * (Real.exp (b / 2) - Real.exp (a / 2)))
      = 4 * (Real.exp (-a / 2) * Real.exp (d / 2) - Real.exp (-a / 2) * Real.exp (c / 2) -
             Real.exp (-b / 2) * Real.exp (d / 2) + Real.exp (-b / 2) * Real.exp (c / 2)) +
        4 * (Real.exp (-c / 2) * Real.exp (b / 2) - Real.exp (-c / 2) * Real.exp (a / 2) -
             Real.exp (-d / 2) * Real.exp (b / 2) + Real.exp (-d / 2) * Real.exp (a / 2)) := by ring
    _ = 4 * (Real.exp ((b - c) / 2) + Real.exp (-(b - c) / 2)) -
        4 * (Real.exp ((b - d) / 2) + Real.exp (-(b - d) / 2)) -
        4 * (Real.exp ((a - c) / 2) + Real.exp (-(a - c) / 2)) +
        4 * (Real.exp ((a - d) / 2) + Real.exp (-(a - d) / 2)) := by
          rw [e1, e2, e3, e4, e5, e6, e7, e8]
          ring

end ClosurePolarWaveBoundProof

theorem Conjectures.Bsd.ClosurePolarWaveBound : (by
  classical
  exact
    ∀ (f g : ℝ → ℝ) (m : ℕ) (C D : ℝ), 0 ≤ C → 0 ≤ D →
      let E : ℝ → ℝ := fun x => 4 * (Real.exp (x/2) + Real.exp (-x/2))
      let Q : ℝ → ℝ := fun x => (m : ℝ) * x^2 / 2
      (∀ x z, |(f x - E x) - (f z - E z)| ≤ C * (1 + |x-z|)) →
      (∀ x z, |(g x + Q x) - (g z + Q z)| ≤ D * (1 + |x-z|)) →
      ∀ a b c d v w : ℝ, 1 < b-a → 1 < d-c → |w| ≤ v →
        let Δ : (ℝ → ℝ) → ℝ := fun F => F (b-c) - F (b-d) - F (a-c) + F (a-d)
        let M : ℝ → ℝ → ℝ := fun s t => 2 * (Real.exp (-s/2) - Real.exp (-t/2))
        let N : ℝ → ℝ → ℝ := fun s t => 2 * (Real.exp (t/2) - Real.exp (s/2))
        |v * (M a b * N c d + M c d * N a b) - w * (m : ℝ) * (b-a) * (d-c) -
          (v * Δ f + w * Δ g)| ≤ 4 * (C+D) * v * Real.sqrt (b-a) * Real.sqrt (d-c)) := by
  intro f g m C D hC hD E Q hf hg a b c d v w hab hcd hwv Δ M N
  have hv_nn : 0 ≤ v := (abs_nonneg w).trans hwv
  have hExp : M a b * N c d + M c d * N a b = Δ E :=
    ClosurePolarWaveBoundProof.exp_cross_eq a b c d
  have hQuad : (m : ℝ) * (b - a) * (d - c) = Δ Q := by
    dsimp only [Δ, Q]
    ring
  have hBf : |Δ (fun x => f x - E x)| ≤ 4 * C * Real.sqrt (b - a) * Real.sqrt (d - c) :=
    ClosurePolarWaveBoundProof.rect_diff_bound (fun x => f x - E x) C hC hf a b c d hab hcd
  have hBg : |Δ (fun x => g x + Q x)| ≤ 4 * D * Real.sqrt (b - a) * Real.sqrt (d - c) :=
    ClosurePolarWaveBoundProof.rect_diff_bound (fun x => g x + Q x) D hD hg a b c d hab hcd
  have hAlg :
      v * (M a b * N c d + M c d * N a b) - w * (m : ℝ) * (b - a) * (d - c) -
        (v * Δ f + w * Δ g) =
      -(v * Δ (fun x => f x - E x) + w * Δ (fun x => g x + Q x)) := by
    rw [hExp, mul_assoc w (m : ℝ) (b - a), mul_assoc w ((m : ℝ) * (b - a)) (d - c), hQuad]
    dsimp only [Δ]
    ring
  rw [hAlg, abs_neg]
  have hTri := abs_add_le (v * Δ (fun x => f x - E x)) (w * Δ (fun x => g x + Q x))
  rw [abs_mul, abs_of_nonneg hv_nn, abs_mul] at hTri
  have h1 : v * |Δ (fun x => f x - E x)| ≤ v * (4 * C * Real.sqrt (b - a) * Real.sqrt (d - c)) :=
    mul_le_mul_of_nonneg_left hBf hv_nn
  have h2 : |w| * |Δ (fun x => g x + Q x)| ≤ v * (4 * D * Real.sqrt (b - a) * Real.sqrt (d - c)) := by
    have hBg_nn : 0 ≤ 4 * D * Real.sqrt (b - a) * Real.sqrt (d - c) := by positivity
    exact mul_le_mul hwv hBg (abs_nonneg _) hv_nn
  linarith
