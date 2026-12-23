import Mathlib

/-! The functions in the frozen BI02 statement, and the vertical-line functions
used for extracting coefficients from the logarithmic derivative. -/

noncomputable section
namespace VariationBI
open scoped Classical

def counts : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

def acc (P : ℕ → Bool) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (counts P n : ℝ)
def remInt (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  ((acc P x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)
def reg (P : ℕ → Bool) (s : ℂ) : ℂ :=
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), remInt P s x)
def zreg (s : ℂ) : ℂ := if s = 1 then 1 else (s-1)*riemannZeta s
def weight (P : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
def delta (P : ℕ → Bool) (n : ℕ) : ℝ :=
  weight P n - (ArithmeticFunction.vonMangoldt n : ℝ)
def vert (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
def wave (n : ℕ) (t : ℝ) : ℂ := Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I)

@[simp] theorem vert_re (x t : ℝ) : (vert x t).re = x := by simp [vert]
@[simp] theorem vert_im (x t : ℝ) : (vert x t).im = t := by simp [vert]

end VariationBI
end
