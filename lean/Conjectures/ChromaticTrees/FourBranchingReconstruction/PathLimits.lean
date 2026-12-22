import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedRead
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutTables

/- The least terminal order and the first forward end, including its
   multiplicity, are visible before any middle or reverse cut can enter. -/
noncomputable section
namespace PathLimits
open SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub FourCuts

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

theorem starts (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (x : A.sum ≤ D.sum) (y : M.sum ≤ N.sum) : A.sum = M.sum := by
  have ax : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have by' : Realizes H ⟨false,M,O,Z,N,s,t,r⟩ := b
  have v := (Marked.earliest_eq ht hu hs ax by').1
  simp only [Marked.earliest,Bool.false_eq_true,ite_false] at v
  omega

lemma initial (a : PathForm G A B C D g k h) (z : ℕ) (p : z ≤ min (A.sum+g) (D.sum+h)) :
    first n ⟨false,A,B,C,D,g,k,h⟩ (1+z) =
      atom z A.sum 1 + atom z D.sum 1 - (atom z (A.sum+g) 1 + atom z (D.sum+h) 1) := by
  have ax : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have n0 := data_size ax
  simp only [arms,Multiset.sum_add] at n0
  have lb := sum_large a.good.2.1
  have lc := sum_large a.good.2.2.1
  obtain ⟨pg,pk,ph,_,hb,hc,_⟩ := a
  have off (u : ℕ) (q : 1+z < u) : atom (1+z) u 1 = 0 := ite_eq_right q.ne
  have on (u : ℕ) : atom (1+z) (1+u) 1 = atom z u 1 := by simp [atom]
  simp (disch := omega) only [first,across,pair1,entry1,thirdStart,Bool.false_eq_true,
    ite_false,off,show 1+A.sum+g = 1+(A.sum+g) by omega,
    show 1+D.sum+h = 1+(D.sum+h) by omega,on]
  ring

theorem ends (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (x : A.sum ≤ D.sum) (y : M.sum ≤ N.sum) (i : A.sum=M.sum) (j : D.sum=N.sum) :
    min (A.sum+g) (D.sum+h) = min (M.sum+s) (N.sum+r) ∧
      (A.sum+g=D.sum+h ↔ M.sum+s=N.sum+r) := by
  have ax : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have by' : Realizes H ⟨false,M,O,Z,N,s,t,r⟩ := b
  have ar := (same_of_csf ht hu ax by' hs).lengths.1
  let z := min (min (A.sum+g) (D.sum+h)) (min (M.sum+s) (N.sum+r))
  have q := (tables ht hu hs ax by' ar (1+z)).1
  rw [initial a z (min_le_left _ _),initial b z (min_le_right _ _),i,j] at q
  have e := sub_right_inj.mp q
  unfold z atom at e
  split_ifs at e <;> omega

end PathLimits
