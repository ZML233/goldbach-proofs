import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Hybrid
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion

noncomputable section
namespace L2cCurve
open Finset Filter WangSieve L2cAlt Dyadic2k.RI
open scoped Classical

def GeomBB (l : Box) (k D : ℕ) (P : Finset ℕ) (u : Bool) (ν : ℝ) : Prop :=
  ∀ {r : ℕ} (j : Fin r → ℕ), (r+2)*200000 ≤ k → j ∈ boxProfiles P (2^k) r D u →
    0.495 ≤ (l.map Prod.snd).sum + ∑ i, Wang2.Sort.tagWeight k (j i) →
    ∀ {α : Type} (v : α → ℝ) (marks xs : List α), marks.map v = l.map Prod.snd →
    xs.map v = (List.finRange r).map (fun i => Wang2.Sort.tagWeight k (j i)) →
    L2cAlt.Paid v ν (marks ++ xs)

def selectBB (big : Bool) (k : ℕ) (l : Box) (b : Weight) : Weight :=
  ⟨fun d => if BB.Mark.large k (l.map Prod.snd).sum 0 d ↔ big = true then b d else 0,
    by simp⟩

theorem selectBB_apply (big : Bool) (k : ℕ) (l : Box) (b : Weight) (d : ℕ) :
    selectBB big k l b d =
      if BB.Mark.large k (l.map Prod.snd).sum 0 d ↔ big = true then b d else 0 := rfl

def ExpandBB : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∀ {N D : ℕ} {l : Box} {L : List (Finset ℕ)} {z : ℝ} {a : Weight} {u : Bool},
    1 < N → Even N → 2^k ≤ 2*N → N ≤ 2^k → 2 ≤ D → D ≤ 2^k → η ≤ z → z ≤ 7/100 →
    Admissible l → Fine l → MarkFit N L l → L.Pairwise Disjoint → Seed η N a →
    ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 → GeomBB l k D (band η z N) u ν →
    BB.Pack.Expansion k J ν
      (↑(a * ((L.map BB.Mark.tags).prod *
        selectBB true k l (rosserArithmeticWeight (band η z N) D u))) : ℕ → ℝ)
      ((1+(k:ℝ))^J)

end L2cCurve
end
