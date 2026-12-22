import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarProjection
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarHighest
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarQuadratic

/- Finish the comparisons when two or three gaps coincide. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

open FourHub.Marked

lemma occ_tally (l g : ℕ) (x : Row) :
    occurrences (dat g g g x) (1+l) = tally l x := by
  simp [occurrences,dat,tally]

lemma tally_three (t : tally l x = 3) : x.a.sum=l ∧ x.b.sum=l ∧ x.c.sum=l := by
  unfold tally at t
  split_ifs at t <;> omega

lemma tally_single (g : ℕ) (t : tally l x = 1) :
    ∃ A ∈ group x, A.sum=l ∧ ∀ {R : Type} [CommRing R] (s : Spin R),
      score s (dat g g g x) (1+l) = blockWeight s A := by
  unfold tally at t
  by_cases a : x.a.sum=l
  · have b : x.b.sum ≠ l := by intro b; split_ifs at t <;> omega
    have c : x.c.sum ≠ l := by intro c; split_ifs at t <;> omega
    exact ⟨x.a,by simp [group],a,by intros; simp [score,Marked.hit,dat,a,b,c]⟩
  by_cases b : x.b.sum=l
  · have c : x.c.sum ≠ l := by intro c; split_ifs at t <;> omega
    exact ⟨x.b,by simp [group],b,by intros; simp [score,Marked.hit,dat,a,b,c]⟩
  have c : x.c.sum=l := by split_ifs at t <;> omega
  exact ⟨x.c,by simp [group],c,by intros; simp [score,Marked.hit,dat,a,b,c]⟩

lemma Triple.iso_one (t : Triple G H g d x y) (hd : 3 ≤ d)
    (a : tally l x = 1) (b : tally l y = 1)
    (z : earliest (dat g g g x) = 1+l) (w : earliest (dat g g g y) = 1+l) :
    Nonempty (G ≃g H) := by
  have p := t.pairEq
  obtain ⟨A,ha,pa,va⟩ := tally_single g a
  obtain ⟨B,hb,pb,vb⟩ := tally_single g b
  have h := earliest_lb p.left.valid
  have e : SameBlock A B := by
    intro S _ _ s
    rw [← va,← vb]
    exact (scores s p.ht p.hu p.hs p.left.real p.right.real (by omega)
      (le_of_eq z.symm) (le_of_eq w.symm)).1
  have q := recover (group_good p.left _ ha) (group_good p.right _ hb)
    (by rw [group_size t.left _ ha]; exact hd) (by rw [group_size t.right _ hb]; exact t.two)
    (pa.trans pb.symm) e
  subst B
  exact t.shared ha hb

theorem Triple.iso (t : Triple G H g d x y) : Nonempty (G ≃g H) := by
  by_cases q : d=2
  · subst d
    exact t.iso_first (quadratic_unique t)
  have h := t.two
  have p := t.pairEq
  obtain ⟨a,b⟩ := earliest_eq p.ht p.hu p.hs p.left.real p.right.real
  have v := occurrences_ne (dat g g g x)
  obtain ⟨l,z⟩ : ∃ l, earliest (dat g g g x) = 1+l :=
    ⟨earliest (dat g g g x) - 1,by have := earliest_lb p.left.valid; omega⟩
  have u := a.symm.trans z
  rw [z,u,occ_tally,occ_tally] at b
  rw [z,occ_tally] at v
  have le : tally l x ≤ 3 := by unfold tally; split_ifs <;> omega
  rcases (show tally l x=1 ∨ tally l x=2 ∨ tally l x=3 by omega) with i|i|i
  · exact t.iso_one (by omega) i (b.symm.trans i) z u
  · exact t.iso_two i (b.symm.trans i)
  exact t.iso_three (tally_three i) (tally_three (b.symm.trans i))

theorem repeated (p : Match G H g g k x y) : Nonempty (G ≃g H) := by
  by_cases e : x=y
  · exact p.iso e
  obtain ⟨_,m⟩ := p.band e
  exact (repeat_triple p m).2.iso

end StarCompare
