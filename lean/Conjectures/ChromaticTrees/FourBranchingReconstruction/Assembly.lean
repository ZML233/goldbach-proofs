import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathEqual
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathUnequal
import Conjectures.ChromaticTrees.FourBranchingReconstruction.LayoutExists
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossStop
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarCompare

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


theorem ordered (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H M O Z N s t r)
    (a : A.card ≤ D.card) (b : M.card ≤ N.card) : Nonempty (G ≃g H) := by
  have w := pace ht hu hs p q a b
  by_cases tie : A.card = D.card
  · exact equal ht hu hs p q tie (w.balanced.mp tie) w.leftEq
  exact unequal ht hu hs p q (lt_of_le_of_ne a tie)
    (lt_of_le_of_ne b (mt w.balanced.mpr tie)) w

theorem iso (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H M O Z N s t r) :
    Nonempty (G ≃g H) := by
  rcases le_total A.card D.card with a|a <;> rcases le_total M.card N.card with b|b
  · exact ordered ht hu hs p q a b
  · exact ordered ht hu hs p (q.flip hu) a b
  · exact ordered ht hu hs (p.flip ht) q a b
  exact ordered ht hu hs (p.flip ht) (q.flip hu) a b

end Line

namespace FourBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n m : ℕ} {G H : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}

theorem same_shapes (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    {d e : Data} (a : Realizes G d) (b : Realizes H e) : Nonempty (G ≃g H) := by
  unfold Realizes at a b
  split at a <;> split at b
  · exact StarCompare.iso ht hu hs a b
  · exact (Cross.stop hu ht (fun μ => (hs μ).symm) b a).elim
  · exact (Cross.stop ht hu hs a b).elim
  exact Line.iso ht hu hs a b

theorem reconstruct_four (ht : G.IsTree) (hu : J.IsTree)
    (hb : (hubs G).card = 4) (hc : UniformPendant.same G J) : Nonempty (G ≃g J) := by
  have hn := same_order hc
  subst m
  have hs := recover ht hu hc
  have hJ : (hubs J).card = 4 := ((stats ht hu hs).degrees (3 ≤ ·)).symm.trans hb
  obtain ⟨d,a⟩ := exists_layout ht hb
  obtain ⟨e,b⟩ := exists_layout hu hJ
  exact same_shapes ht hu hs a b

end FourBoughs
end
