import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable

open OddCarrier Polynomial Finset Filter
open scoped Classical

namespace BoxBase
noncomputable section

open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime UniqueFactorizationMonoid
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def Z_real (W : Poly → ℝ) (l r : ℝ) (n : ℕ) (G : Poly) : ℝ :=
  ∑ D ∈ (dswUpto n).filter (fun D => D ∣ G ∧ l * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * (n : ℝ)),
    W D * ((-1 : ℝ) ^ (normalizedFactors (G / D)).card)

def targetRealSum (W : Poly → ℝ) (d u U : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ F ∈ monics n,
    let G := dswG a h F
    if dswRough y (F * G) ∧ (∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ))
    then f (degType F) * BoxBase.Z_real W u U n G else 0

def relaxedCell (W : Poly → ℝ) (d : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) (v u' : ℕ) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
    ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
      if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
      then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0

def mark (n : ℕ) (l e dY : ℝ) (D : Poly) : ℝ :=
  if ((D.natDegree:ℝ) / n ∈ Set.Ico l e) ∧
      ∀ j ∈ degType D, dY < (j:ℝ) / n then (D.natDegree:ℝ) / n - 425/1000 else 0

end
end BoxBase
