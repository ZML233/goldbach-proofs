import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathAligned
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathMom
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathExchange

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


theorem distinct (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : A.sum < D.sum)
    (w : g<s) (e : max g h = max s r)
    (f : min (A.sum+g) (D.sum+h) = min (M.sum+s) (N.sum+r))
    (fe : fringe g A + fringe h D = fringe s M + fringe r N) : False := by
  have x := matched ht hu hs a b
  have u := shape x.right
  have pr := u.ph
  have o : h=s := by omega
  have d : A.sum+g = D.sum+r := by omega
  have y : A = M := PathMarked.solo ht hu hs a b ad mn am i j l (by omega) (by omega)
  have m : r ∈ ({g,k,h} : Multiset ℕ) := by
    change r ∈ gaps (path A B U D g k h)
    rw [x.lengths.2]; simp [gaps]
  simp at m
  have v := congrArg Multiset.sum x.lengths.2
  simp [gaps] at v
  have kr : k = r := by omega
  have tg : t = g := by omega
  subst r g s
  obtain ⟨δ,hd,hd'⟩ : ∃ δ, 0 < δ ∧ t = k+δ := ⟨t-k,by omega,by omega⟩
  obtain ⟨y',hp,hp'⟩ : ∃ y', 0 < y' ∧ h = y'+t := ⟨h-t,by omega,by omega⟩
  rw [hp',hd'] at a b fe
  exact PathExchange.stop ht hu hs y' k δ hp pr hd a b ad mn am i j (by omega) y fe

theorem equal_ordered (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (l : A.sum ≤ D.sum) (m : M.sum ≤ N.sum) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs a b
  have fe := outer x ad.le mn.le am
  rw [ite_eq_left ad,ite_eq_left mn] at fe
  have i := PathLimits.starts ht hu hs a b l m
  have both := PathMom.sum ht hu hs a b ad mn am
  have j : D.sum=N.sum := by omega
  have f := (PathLimits.ends ht hu hs a b l m i j).1
  have e := high_gap x fe
  by_cases same : g=s
  · subst s
    exact aligned ht hu hs a b ad mn am i j l e fe
  by_cases u : A.sum=D.sum
  · have c : g=r ∧ h=s := by omega
    obtain ⟨gl,hl⟩ := c
    subst r s
    rw [add_comm (fringe h M)] at fe
    exact aligned ht hu hs a (b.flip hu) ad mn.symm (by omega)
      (by omega) (by omega) l rfl fe
  rcases lt_or_gt_of_ne same with v|v
  · exact (distinct ht hu hs a b ad mn am i j (by omega) v e f fe).elim
  exact (distinct hu ht (fun z => (hs z).symm) b a mn ad am.symm i.symm j.symm
    (by omega) v e.symm f.symm fe.symm).elim

theorem equal (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card) :
    Nonempty (G ≃g H) := by
  rcases le_total A.sum D.sum with l|l <;> rcases le_total M.sum N.sum with m|m
  · exact equal_ordered ht hu hs a b ad mn am l m
  · exact equal_ordered ht hu hs a (b.flip hu) ad mn.symm (by omega) l m
  · exact equal_ordered ht hu hs (a.flip ht) b ad.symm mn (by omega) l m
  exact equal_ordered ht hu hs (a.flip ht) (b.flip hu) ad.symm mn.symm (by omega) l m

end Line
