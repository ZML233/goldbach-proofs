import Conjectures.TriangleLogSaving.Fb03.Shift

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

theorem law_expect {X : ℕ} (g : Z X → ℝ) :
    (𝔼 s, law X s * g s) =
      𝔼 a ∈ dirs X, 𝔼 i ∈ range (Y X), 𝔼 j ∈ range (Y X), g ((a:Z X)*((i:Z X)-j)) := by
  unfold law
  simp_rw [mul_expect, expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  simpa only [ZMod.card, mul_ite, mul_one, mul_zero] using
    expect_boole_mul g ((a:Z X)*((i:Z X)-j))

theorem shifted_eq {X : ℕ} (f : Z X → ℝ) :
    (𝔼 a ∈ dirs X, 𝔼 b ∈ dirs X, shifted f a b) = boxMean f := by
  have h (t : Z X) :
      (𝔼 s, law X s * law X t * box f s t) =
        law X t * (𝔼 a ∈ dirs X, 𝔼 j ∈ range (Y X), 𝔼 v ∈ range (Y X),
          box f ((a:Z X)*((j:Z X)-v)) t) := by
    rw [← law_expect (fun s => box f s t), mul_expect]
    refine expect_congr rfl fun s _ => ?_
    ring
  unfold shifted boxMean
  rw [expect_comm (univ : Finset (Z X)) univ]
  simp_rw [h]
  rw [law_expect, expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]

private theorem poly_sq {s : Finset ℤ} (hs : s.Nonempty) (g : ℤ → ℝ) :
    (𝔼 a ∈ s, g a)^2 ≤ 𝔼 a ∈ s, (g a)^2 := by
  simpa only [one_mul, one_pow, expect_const hs] using
    expect_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) g

private theorem poly_fourth {s : Finset ℤ} (hs : s.Nonempty) (g : ℤ → ℝ) :
    (𝔼 a ∈ s, g a)^4 ≤ 𝔼 a ∈ s, (g a)^4 := by
  calc
    _ = ((𝔼 a ∈ s, g a)^2)^2 := by rw [← pow_mul]
    _ ≤ (𝔼 a ∈ s, (g a)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (poly_sq hs g) _
    _ ≤ 𝔼 a ∈ s, ((g a)^2)^2 := poly_sq hs (fun a => (g a)^2)
    _ = _ := by simp only [← pow_mul, show 2 * 2 = 4 from rfl]

theorem cycle_mean
    (h1 : ∀ (X : ℕ) (f : Z X → ℝ),
      (𝔼 z, cycle f z) = 4 * (𝔼 a ∈ dirs X, 𝔼 b ∈ dirs X, slice f a b))
    (h2 : ∀ (X : ℕ) (f : Z X → ℝ) (a b : ℤ), (slice f a b)^4 ≤ (fourth f)^3 * shifted f a b)
    {X : ℕ} (f : Z X → ℝ) :
    (𝔼 z, cycle f z)^4 ≤ 256 * (fourth f)^3 * boxMean f := by
  have hs : (dirs X).Nonempty := by
    refine ⟨0, mem_Ico.mpr ?_⟩
    unfold Y
    omega
  rw [h1 X f, mul_pow, show (4:ℝ)^4 = 256 by norm_num, mul_assoc, ← shifted_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (poly_fourth hs _).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun a _ => ?_
  refine (poly_fourth hs _).trans ?_
  rw [mul_expect]
  exact expect_le_expect fun b _ => h2 X f a b

end Rect
end
