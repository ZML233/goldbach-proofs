import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert7
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Decode

namespace DegFiveSmall

theorem structure7 (H:SimpleGraph (Fin 7)) [DecidableRel H.Adj]
    (lo:∀v,1≤H.degree v) (hi:∀v,H.degree v≤3)
    (nonedge:∀u v,u≠v → ¬ H.Adj u v → H.degree u + H.degree v ≤ 4) :
    ∃ f : Fin 6 ↪ Fin 7, H.Adj (f 0) (f 1) ∧ H.Adj (f 2) (f 3) ∧ H.Adj (f 4) (f 5) := by
  rcases decode_case (by decide +kernel : CatOK 7) no7_0_0 H lo hi nonedge with ⟨f,good⟩|⟨h,_⟩
  · let flip : Fin 6 → Fin 6 := ![0,3,1,4,2,5]
    have inj : Function.Injective flip := by decide +kernel
    refine ⟨(⟨flip,inj⟩ : Fin 6 ↪ Fin 6).trans f,of_decide_eq_true (good 0),
      of_decide_eq_true (good 1),of_decide_eq_true (good 2)⟩
  · contradiction

theorem structure8 (H:SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (lo:∀v,2≤H.degree v) (hi:∀v,H.degree v≤4)
    (nonedge:∀u v,u≠v → ¬ H.Adj u v → H.degree u + H.degree v ≤ 6) :
    (∃ f : Fin 8 ↪ Fin 8, H.Adj (f 0) (f 1) ∧ H.Adj (f 2) (f 3) ∧ H.Adj (f 4) (f 5) ∧ H.Adj (f 6) (f 7)) ∨
      (∃ A : Finset (Fin 8), A.card=3 ∧ ∀a∈A,∀b,b∉A → ¬ H.Adj a b) := by
  rcases decode_case (by decide +kernel : CatOK 8) no8_0_0 H lo hi nonedge with ⟨f,good⟩|⟨_,A,sz,c⟩
  · left
    let flip : Fin 8 → Fin 8 := ![0,4,1,5,2,6,3,7]
    have inj : Function.Injective flip := by decide +kernel
    refine ⟨(⟨flip,inj⟩ : Fin 8 ↪ Fin 8).trans f,of_decide_eq_true (good 0),
      of_decide_eq_true (good 1),of_decide_eq_true (good 2),of_decide_eq_true (good 3)⟩
  · exact Or.inr ⟨A,sz,fun a ha b hb => by simpa using c a ha b hb⟩

end DegFiveSmall
