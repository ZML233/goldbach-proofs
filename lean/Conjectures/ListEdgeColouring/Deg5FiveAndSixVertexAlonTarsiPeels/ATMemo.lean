import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.ATWalk
namespace D5PeelAT
open Finset MvPolynomial
variable {m : ℕ}

theorem memoYes (es : List (Edge m)) (p : Edge m) (i : Fin m)
    (w v : Fin m→ℕ) (z : ℤ)
    (b : w i≠0 ∧ lower w i p.1 ≤ occ p.1 es ∧ lower w i p.2 ≤ occ p.2 es)
    (h : ∀ j,lower w i j=v j) (hz : walk es v=z) :
    gated es p i w (walk es)=z := by
  obtain ⟨b,a,c⟩:=b
  simp only [gated,if_pos b,if_pos (And.intro a c)]
  rw [funext h,hz]

theorem memoNo (es : List (Edge m)) (p : Edge m) (i : Fin m) (w : Fin m→ℕ)
    (b : ¬ (w i≠0 ∧ lower w i p.1 ≤ occ p.1 es ∧ lower w i p.2 ≤ occ p.2 es)) :
    gated es p i w (walk es)=0 := by
  by_cases h : w i≠0
  · have fail : ¬(lower w i p.1 ≤ occ p.1 es ∧ lower w i p.2 ≤ occ p.2 es) := fun eh=>b ⟨h,eh⟩
    simp only [gated,if_pos h,if_neg fail]
  · simp only [gated,if_neg h]

theorem memoPair (es : List (Edge m)) (p : Edge m) (w : Fin m→ℕ) (a b : ℤ)
    (hl : gated es p p.1 w (walk es)=a) (hr : gated es p p.2 w (walk es)=b) :
    walk (p::es) w=a-b := congrArg₂ (fun x y : ℤ => x-y) hl hr
end D5PeelAT
