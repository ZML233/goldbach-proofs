import Conjectures.Goldbach.DswStepRoughFourthMoment.ExactCoprimeSelector
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.Goldbach.DswStepRoughFourthMoment.UniformFrequencyGrid

section
-- PrimePool
open Finset Polynomial
namespace Score5Pool
noncomputable section
open scoped Classical
variable {α:Type} [DecidableEq α]
def dis (S:Fin 4→Finset α) := ∀ i j:Fin 4,i≠j → Disjoint (S i) (S j)
def restricted (U:Finset α) (S:Fin 4→Finset α) (i:Fin 4) : Finset U := (S i).subtype (·∈U)
theorem restrict_iff (U:Finset α) (S:Fin 4→Finset α) (hS:∀i,S i⊆U) :
    Score5Markers.distinctRows (restricted U S) ↔ dis S := by
  constructor
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hu := hS i hp
    let a:U := ⟨p,hu⟩
    exact Finset.disjoint_left.mp (h i j hij) (show a∈restricted U S i by simpa [a,restricted] using hp)
      (show a∈restricted U S j by simpa [a,restricted] using hq)
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (h i j hij) (show p.val∈S i by simpa [restricted] using hp)
      (show p.val∈S j by simpa [restricted] using hq)
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def pool (a:ℕ) := (Mi.M K a).biUnion Score5Weighted.supp
theorem in_pool {a:ℕ} {A:K[X]} (h:A∈Mi.M K a) : Score5Weighted.supp A ⊆ pool (K:=K) a := by
  intro p hp;exact mem_biUnion.mpr ⟨A,h,hp⟩
theorem dis_eq (A:Fin 4→K[X]) (hA:∀i,A i≠0) :
    dis (fun i=>Score5Weighted.supp (A i)) ↔ ∀i j:Fin 4,i≠j→IsCoprime (A i) (A j) := by
  exact forall_congr' (fun i => forall_congr' (fun j=> forall_congr' (fun _ => Score5Markers.poly_disjoint_iff _ _ (hA i) (hA j))))
end
end Score5Pool
end
