import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Sharp/LP.lean
   Original module: OAI.NumberTheory.RankCircuits.Sharp.LP -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Filter

structure Pair where
   
  x : ℝ
   
  d : ℝ

 
abbrev Region := ℝ → ℝ → Set Pair

 
structure Exchange (k g : ℝ) (h l h' l' : Pair) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  cost : h'.x + l'.x ≤ h.x + l.x + g * (1 + t)
  copy : h'.d ≤ l.d + k
  shiftH : h'.d ≤ h.d - t + k
  shiftL : l'.d ≤ l.d + t + k

 
structure AtWidth (H L : ℝ → Set Pair) (X K : ℝ) : Prop where
  high : ∃ D : ℝ, ∀ u ∈ Set.Icc 0 1, (∀ h ∈ H u, 0 ≤ h.x ∧ -1 ≤ h.d) ∧ ∃ h ∈ H u, h.x ≤ 0 ∧ h.d ≤ D
  low : ∀ v ∈ Set.Icc 0 2, (∀ l ∈ L v, 0 ≤ l.x ∧ -1 ≤ l.d) ∧
    ∃ l ∈ L v, l.x ≤ X ∧ l.d ≤ K
  exchange : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Ioc u 2, ∀ h ∈ H u, ∀ l ∈ L v,
    ∃ h' ∈ H u, ∃ l' ∈ L v, ∃ t, Exchange (K * log (8 / (v-u))) (v-u) h l h' l' t

 
def Seed (R : Region) (X K : ℝ) : Prop :=
  ∀ᶠ w in atTop, ∃ L, AtWidth (fun u => R u w) L X K

 
def Reach (R : Region) (x d : ℝ) : Prop :=
  ∃ᶠ w in atTop, ∃ u ∈ Set.Icc 0 1, ∃ h ∈ R u w, h.x ≤ x ∧ h.d ≤ d

 
def Hard (R : Region) (M C : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ g : ℝ, C ≤ g → ∀ᶠ w in atTop,
    ∀ u ∈ Set.Icc 0 1, ∀ h ∈ R u w, ∃ w', w ≤ w' ∧ ∃ h' ∈ R u w',
      h'.d ≤ exp (-g) ∧
      h'.x ≤ h.x + (C * g^4) * (max 0 h.d + exp (-g) + M⁻¹) + c g

 
def Soft (R : Region) (p C : ℝ) : Prop :=
  ∀ g : ℝ, C ≤ g → ∀ W : ℝ, ∀ᶠ w in atTop,
    ∀ u ∈ Set.Icc 0 1, ∀ h ∈ R u w,
    ∃ w', W ≤ w' ∧ ∃ h' ∈ R u w',
    ∃ w'', W ≤ w'' ∧ ∃ h'' ∈ R u w'',
    ∃ t : ℝ, 0 ≤ t ∧
      t ≤ h.d + exp (-g) ∧
      h'.d ≤ h.d - t + exp (-g) ∧
      h'.d ≤ C * g ∧
      h'.x ≤ h.x + exp (-g) * (1 + t) ∧
      h''.d ≤ t + exp (-g) ∧
      h''.x ≤ h.x + C * p * g

structure Solution : Prop where
   
  coarse : ∀ C : ℝ, 1 ≤ C →
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, exp (t/10) ≤ M →
      ∀ R X K, 0 ≤ X → X ≤ C*t → 1 ≤ K → K ≤ C*t →
      Seed R X K →
      Hard R M C (fun g => C * (t + g)) →
      Reach R (D*t) (exp (-10*t))
   
  sharp : ∀ C : ℝ, 1 ≤ C →
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (M p : ℝ), 1 ≤ M → 0 < p → p ≤ 1 →
      ∀ R X K, 0 ≤ X → 1 ≤ K →
      Seed R X K → Hard R M C (fun _ => 0) → Soft R p C →
      ∀ g : ℝ, 1 ≤ g →
        Reach R (X + D * (p * log (3/p) + g^6 / M)) (exp (-g))

 

end OAI.NumberTheory.RankCircuits.Sharp.LP
