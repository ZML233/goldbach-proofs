import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathPlace

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


theorem tail_or_arm (p : 0 < h) (a : good D) (b : good N)
    (v : i ≤ U.card) (w : i ≤ D.card-1) (u : i ≤ Z.card) (t : i ≤ N.card-1)
    (lo : i = U.card ∨ i = D.card-1 ∨ i = Z.card ∨ i = N.card-1)
    (eq : U+D = Z+N)
    (q : (if D.card-1=i then fringe h D else 0) = if N.card-1=i then fringe h N else 0)
    (y : (if U.card=i then U+{k,h} else 0) + (if D.card-1=i then D+{h} else 0) =
      (if Z.card=i then Z+{k,h} else 0) + (if N.card-1=i then N+{h} else 0)) :
    U = Z ∧ D = N := by
  by_cases z : D.card-1=i
  · rw [ite_eq_left z] at q
    split at q
    · obtain ⟨_,rfl⟩ := fringe_eq p p a b q
      exact ⟨add_right_cancel eq,rfl⟩
    exact (fringe_ne p a q).elim
  have m : N.card-1 ≠ i := by
    intro e
    rw [ite_eq_left e,ite_eq_right z] at q
    exact fringe_ne p b q.symm
  rw [ite_eq_right z,ite_eq_right m,add_zero,add_zero] at y
  have e : U=Z := by
    split_ifs at y
    · exact add_right_cancel y
    · have x := congrArg Multiset.card y
      simp at x
    · have x := congrArg Multiset.card y
      simp at x
    omega
  rw [e] at eq
  exact ⟨e,add_left_cancel eq⟩

theorem adjacent (x : Match A B U D g k h A B Z N g k h) : U=Z ∧ D=N := by
  let i := min (min U.card (D.card-1)) (min Z.card (N.card-1))
  let y : Mask := ⟨true,true,false,false⟩
  have q : KeepEq (path A B U D g k h) y (path A B Z N g k h) y :=
    keep_eq _ _ _ rfl rfl rfl rfl x.lengths.1 (fun _ => rfl) (fun _ => rfl)
      (by simp [y]) (by simp [y])
  have r := x.layer_eq (n:=i) (by simp [Above,y]; unfold i; omega)
    (by simp [Above,y]; unfold i; omega) q
  have a := x.tails r
  have b := (x.incidence r).2
  have v := shape x.left
  have j := shape x.right
  apply tail_or_arm (k:=k) (i:=i) v.ph v.vd j.vd
    (by unfold i; omega) (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega)
  · have e := agree_three x
    rw [add_assoc,add_assoc] at e
    exact add_left_cancel e
  · simpa [tailValue,present,y] using a
  simpa [pool,pick,y] using b

theorem adjacent_iso (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H A B Z N g k h) :
    Nonempty (G ≃g H) := by
  obtain ⟨rfl,rfl⟩ := adjacent (matched ht hu hs p q)
  exact PathForm.iso ht hu p q

theorem spaced (x : Match A B U D g k h A O U N g k h)
    (w : B.card=O.card) (p : B.card < D.card-1) (q : B.card < N.card-1) :
    B=O := by
  let y : Mask := ⟨true,false,true,false⟩
  have e : KeepEq (path A B U D g k h) y (path A O U N g k h) y :=
    keep_eq _ _ _ rfl rfl rfl rfl x.lengths.1 (fun _ => rfl) (by simp [y])
      (fun _ => rfl) (by simp [y])
  have r := x.layer_eq (n:=B.card) (by simp [Above,y,p.le])
    (by simp [Above,y,q.le,w.le]) e
  have a : B+{g,k}=O+{g,k} := by
    simpa [pool,pick,y,w.symm,p.ne',q.ne'] using (x.incidence r).2
  exact add_right_cancel a

theorem tied (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H A O Z N g k h)
    (e : D.card=A.card+B.card) (f : N.card=A.card+O.card)
    (j : B.card=O.card) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs p q
  have a := shape x.left
  have b := shape x.right
  have v := a.ha
  have w := a.hb
  have m := a.hc
  have u := agree_three x
  have r := congrArg Multiset.card u
  simp only [Multiset.card_add] at r
  have z : U.card=Z.card := by omega
  let i := min B.card U.card
  have l : 0 < i := by unfold i; omega
  have t := selected (i:=i) x (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega) (.inr (by unfold i; omega))
  rcases t with ⟨y₁,y₂⟩|⟨rfl,y₁,y₂⟩
  · rcases le_total B.card U.card with c|c
    · obtain rfl := shown (by unfold i; omega) l y₁
      exact adjacent_iso ht hu hs p q
    obtain rfl := shown (by unfold i; omega) l y₂
    obtain rfl := spaced x j (by omega) (by omega)
    exact adjacent_iso ht hu hs p q
  have v : B.card=i ∧ U.card=i := by
    by_cases d : B.card=i
    · have o := congrArg Multiset.card (shown d l y₁)
      omega
    have o := congrArg Multiset.card (shown (by unfold i; omega) l y₂)
    unfold i at *; omega
  obtain rfl := shown v.1 l y₁
  obtain rfl := shown v.2 l y₂
  rw [add_comm B U] at u
  obtain rfl := add_left_cancel u
  exact swap_iso ht hu hs p q

end Line
