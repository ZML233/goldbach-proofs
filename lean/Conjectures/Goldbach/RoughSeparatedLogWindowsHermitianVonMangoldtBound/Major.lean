import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Poly
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Ft
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Dyadic

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace LWin

theorem major {q : ℕ} [NeZero q] (t : ℝ) {k M : ℕ} {x : Fin k → ℝ} (c : Fin k → ℂ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : Nodes x δ M)
    {R : ℕ} (hr : M ≤ R) (a : ℕ → ℂ) (ha : a 1 = 0) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ s : ℝ, (poly a R s).re ≤ height q (shift t s) / 2 + 9 +
        A * (height q (shift t s) + 2)) :
    (∑ n ∈ Icc 1 M, a n * Pairs x c δ n).re ≤
      ((level q t δ + 13) / 2 + 9 + A * (level q t δ + 15)) * mass c
    := by
  have ft : FT := fun hb => kernel hb
  obtain ⟨ip,ep⟩ := poly_sum ft c hd hd' hs hr a ha
  obtain ⟨iw,ew⟩ := wt_mass ft c hd hs.sep
  have hm : 0 ≤ mass c := sum_nonneg fun _ _ => sq_nonneg _
  have data (b : ℝ) (hb : 0 < b) (hle : b ≤ δ) :=
    wt_mass ft c hb (show Sep x b from fun i j hij => hle.trans (hs.sep i j hij))
  let H := fun s => wt x c δ s * height q (shift t s)
  have dy : Integrable H ∧ (∫ s, H s) ≤ δ * mass c * (level q t δ + 13) :=
    dyadic hd q t (fun s => ‖amp x c s‖^2) (fun _ => sq_nonneg _) hm data
  let B := 1/2 + A
  let C := 9 + 2*A
  have hb : 0 ≤ B := by unfold B; positivity
  have hbnd (s : ℝ) : wt x c δ s * (poly a R s).re ≤ B * H s + C * wt x c δ s := by
    apply (mul_le_mul_of_nonneg_left (h s) (wt_nn x c δ s)).trans
    dsimp only [H, B, C]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ hd
  rw [← ep]
  calc
    _ ≤ ∫ s, B * H s + C * wt x c δ s :=
      integral_mono ip ((dy.1.const_mul B).add (iw.const_mul C)) hbnd
    _ = B * (∫ s, H s) + C * (δ * mass c) := by
      rw [integral_add (dy.1.const_mul B) (iw.const_mul C),
        integral_const_mul, integral_const_mul, ew]
    _ ≤ B * (δ * mass c * (level q t δ + 13)) + C * (δ * mass c) :=
      (add_le_add (mul_le_mul_of_nonneg_left dy.2 hb) le_rfl)
    _ = _ := by unfold B C; ring

end LWin
