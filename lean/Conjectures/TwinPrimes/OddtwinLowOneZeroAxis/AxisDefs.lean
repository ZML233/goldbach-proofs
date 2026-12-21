import Mathlib
import Conjectures.Goldbach.FfsumOdd.LayerBounds
import Conjectures.Goldbach.DswLeastPrimeSignedBand.SingleRow
import Conjectures.TwinPrimes.OddtwinLowEmptyPair

namespace AxisProof
open Finset Filter
open scoped Classical
noncomputable section

def φ (c t : ℝ) : ℝ :=
  if t ∈ Set.Ioo 0 (6/25 : ℝ) then (t-c)/(c+1) else 0

lemma φ_bound (c : ℝ) (hc : 0 < c) (t : ℝ) : |φ c t| ≤ 1 := by
  unfold φ
  split
  next ht =>
    rw [abs_div, abs_of_pos (by positivity : 0 < c + 1)]
    apply div_le_one_of_le₀ _ (by positivity)
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  next => norm_num

def L (n : ℕ) (c : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(TPLowSq.marks m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico 0 (6/25 : ℝ) then
      (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0

def B (n : ℕ) (c : ℝ) (m : Multiset ℕ) : ℝ :=
  (-1:ℝ)^m.card * TPLowSq.A m (fun i => φ c ((i:ℝ)/n))

def model (n y : ℕ) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ a ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
    ((n:ℝ) * TPLowSq.weight a.parts) * f a.parts

open OddCarrier OddGoldbach OddGoldbach.Pattern OddGoldbach.Pattern.Degree
open OddGoldbach.Pattern.Degree.Assembly DswLeastPrime Polynomial

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def kernel (n : ℕ) (c : ℝ) (h : Poly) : Poly → Poly → ℝ :=
  twist h (scalar (normDeg n) (φ c))

def response (y : ℕ) (a : 𝓚) (h F : Poly) : ℝ :=
  if OddGoldbach.rough y (dswG a h F) then OddGoldbach.μ (dswG a h F) else 0

def row (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) (v : ℕ) : ℝ :=
  ∑ E ∈ rawSet y v, ∑ A ∈ rawSet y (n-v),
    kernel n c h E A * response y a h (E*A)

def rowCap (n y : ℕ) (κ : ℝ) (h : Poly) : ℝ :=
  (2:ℝ)^5 * κ^5 * (𝓺:ℝ)^n * OddGoldbach.avoid y h / (y:ℝ) +
    (𝓺:ℝ)^n * Real.rpow (𝓺:ℝ) (-((1/20:ℝ)*Real.rpow (n:ℝ) (1/10:ℝ)))

def badCap (n y : ℕ) (a : 𝓚) (h : Poly) : ℝ :=
  (2:ℝ)^(n/(y+1)) * (((monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧
      ¬ Squarefree (F * dswG a h F)).card : ℝ)

def rawB (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) : ℝ :=
  ∑ F ∈ monics n, if DswRoughEmpty.dswRough y (F * dswG a h F)
    then B n c (EmptyPair.typ F) * OddGoldbach.μ (dswG a h F) else 0

def empirical (n y : ℕ) (a : 𝓚) (h : Poly) (f g : Multiset ℕ → ℝ) : ℝ :=
  (n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) * ∑ x : Fin n → 𝓚,
    let U := X^n + EmptyPair.vec n x
    let V := C a * U + h
    if V.Monic ∧ V.natDegree = n ∧ Squarefree (U*V) ∧
        (∀ j ∈ EmptyPair.typ U, y < j) ∧ (∀ j ∈ EmptyPair.typ V, y < j)
    then f (EmptyPair.typ U) * g (EmptyPair.typ V) else 0

end
end AxisProof
