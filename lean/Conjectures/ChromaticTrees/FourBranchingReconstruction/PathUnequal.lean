import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathRemaining
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathRush

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


lemma extremes (x : Match A B U D g k h A O Z N g k h) :
    B.card ::ₘ U.card ::ₘ ({D.card-1}:Multiset ℕ) =
      O.card ::ₘ Z.card ::ₘ {N.card-1} := by
  have m := x.degrees
  simp only [FourHub.weights, Bool.false_eq_true,ite_false,Multiset.insert_eq_cons,
    Multiset.cons_inj_right] at m
  exact m

theorem incompatible (x : Match A B U D g k h A O Z N g k h)
    (d : N.card=A.card+B.card) (e : N.card < D.card) (b : B.card < O.card)
    (l : (u0^g)⁻¹ * fringe k (A+B) = fringe h N) : False := by
  have u := shape x.left
  have v := shape x.right
  have ha := u.ha
  have hb := u.hb
  have pk := u.pk
  have eq := extremes x
  have t : B.card = O.card ∨ B.card=Z.card ∨ B.card = N.card-1 := by
    have q : B.card ∈ O.card ::ₘ Z.card ::ₘ ({N.card-1}:Multiset ℕ) := by
      rw [← eq]; simp
    simpa using q
  have r : N.card-1 = B.card ∨ N.card-1=U.card ∨ N.card-1=D.card-1 := by
    have q : N.card-1 ∈ B.card ::ₘ U.card ::ₘ ({D.card-1}:Multiset ℕ) := by rw [eq]; simp
    simpa using q
  have f := through_first u.pk u.va u.vb g
  rw [l] at f
  have m := (f.eq_of_ne (fringe_first v.ph v.vd) one_ne_zero one_ne_zero).1
  have a := selected (i:=B.card) x le_rfl (by omega) b.le (by omega) (.inr (by omega))
  rcases a with ⟨y,_⟩ | ⟨w,_⟩
  · have r := congrArg Multiset.card (shown rfl hb y)
    omega
  omega

theorem finish_runs (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H A O Z N g k h)
    (m : i = min (D.card-1) (A.card-1+B.card))
    (u : i = min (N.card-1) (A.card-1+O.card))
    (j : D.card=A.card+B.card ↔ N.card=A.card+O.card)
    (l : rush i A B D g k h = rush i A O N g k h) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs p q
  have y := shape x.left
  have z := shape x.right
  have a := y.ha
  have d := y.hd
  have n := z.hd
  by_cases e : D.card=A.card+B.card
  · exact tied ht hu hs p q e (j.mp e) (by omega)
  have ne : N.card ≠ A.card+O.card := mt j.mpr e
  unfold rush at l
  by_cases f : D.card-1=i
  · rw [ite_eq_left f,ite_eq_right (show A.card-1+B.card≠i by omega),add_zero] at l
    by_cases w : N.card-1=i
    · rw [ite_eq_left w,ite_eq_right (show A.card-1+O.card≠i by omega),add_zero] at l
      obtain ⟨_,rfl⟩ := fringe_eq y.ph z.ph y.vd z.vd l
      exact terminals_iso ht hu hs p q
    rw [ite_eq_right w,ite_eq_left (show A.card-1+O.card=i by omega),zero_add] at l
    exact (incompatible (matched hu ht (fun μ => (hs μ).symm) q p)
      (by omega) (by omega) (by omega) l.symm).elim
  rw [ite_eq_right f,ite_eq_left (show A.card-1+B.card=i by omega),zero_add] at l
  by_cases w : N.card-1=i
  · rw [ite_eq_left w,ite_eq_right (show A.card-1+O.card≠i by omega),add_zero] at l
    exact (incompatible x (by omega) (by omega) (by omega) l).elim
  rw [ite_eq_right w,ite_eq_left (show A.card-1+O.card=i by omega),zero_add] at l
  have b := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero g u0_ne)) l
  obtain ⟨_,v⟩ := fringe_eq y.pk z.pk (y.va.join y.vb) (z.va.join z.vb) b
  obtain rfl := add_left_cancel v
  exact adjacent_iso ht hu hs p q

theorem unequal (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H M O Z N s t r)
    (a : A.card < D.card) (b : M.card < N.card)
    (w : Pace A.card B.card D.card M.card O.card N.card) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs p q
  have e := outer x a.le b.le w.leftEq
  rw [ite_eq_right a.ne,ite_eq_right b.ne,add_zero,add_zero] at e
  have y := shape x.left
  have z := shape x.right
  obtain ⟨rfl,rfl⟩ := fringe_eq y.pg z.pg y.va z.va e
  have l := w.second
  have u := y.ha
  let i := min (D.card-1) (A.card-1+B.card)
  have f : i = min (N.card-1) (A.card-1+O.card) := by unfold i; omega
  obtain ⟨rfl,rfl,t⟩ := locate x (i:=i) rfl f
  exact finish_runs ht hu hs p q rfl f w.double t

end Line
