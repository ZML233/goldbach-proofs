import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Finset Filter Real

def unitMass (X d a : ℕ) : ℝ :=
  ∑ x ∈ (pool X).filter (fun x => x % d = a), log x

def Prepared (X : ℕ) : Prop :=
  1 ≤ log X ∧ 1 ≤ limitQ X ∧ (limitQ X:ℝ)^2 ≤ (log X)^1000 ∧
  (limitQ X)^2 ≤ X ∧ (Y X:ℝ)^2 ≤ 8*X ∧
  (∀ n ∈ E X, P n ⊆ pool X ∧ M n ⊆ pool X) ∧
  (∀ p ∈ pool X, (limitQ X)^2 < p ∧ log X ≤ 4*log p) ∧
  ((pool X).card:ℝ) * log X ≤ 8*Y X ∧
  ∀ d : ℕ, 1 ≤ d → d ≤ (limitQ X)^2 → ∀ a ∈ reduced d,
   |unitMass X d a - (((Y X - Y X/8:ℕ):ℝ)/d.totient)| ≤ (Y X:ℝ)/(log X)^3000 ∧
   (((pool X).filter (fun p => p % d = a)).card:ℝ) * (d.totient:ℝ) * log X ≤ 8*Y X

def massLine (X q r n a b : ℕ) :=
  ∑ m ∈ pool X, log m * (atom q n a m * atom r n b m)

def budget (U X n : ℕ) :=
  ∑ q ∈ Ioc U (limitQ X), ∑ r ∈ Ioc U (limitQ X),
    ∑ a ∈ pool X, ∑ b ∈ pool X, |massLine X q r n a b|

def LineBound : Prop := ∀ {X : ℕ}, Prepared X →
   ∀ q r : ℕ, 1 ≤ q → q ≤ limitQ X → 1 ≤ r → r ≤ limitQ X →
   ∀ n a b : ℕ, |massLine X q r n a b| ≤
    (Y X:ℝ) * |gram q r n a b| + (Y X:ℝ)/(log X)^2000

def GramBound : Prop := ∀ {X : ℕ}, Prepared X →
   ∀ q r : ℕ, 1 ≤ q → q ≤ limitQ X → 1 ≤ r → r ≤ limitQ X →
    (∑ n ∈ E X, ∑ a ∈ pool X, ∑ b ∈ pool X, |gram q r n a b|) ≤
      1000 * X * ((Y X:ℝ) / log X)^2 * mass q r

def CutBound : Prop := ∀ {X : ℕ}, Prepared X → ∀ U : ℕ, ∀ n ∈ E X,
    (normCut n (tail U X n))^2 * log X ≤ (pool X).card * 4 * budget U X n

end Rect
end
