import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathSeat
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathFlip

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}

open Polynomial
open scoped Polynomial

lemma fixed_part (x : Match A B U D g k h A O Z N g k h) (b : Bool)
    (v : b → D=N) : KeepEq (path A B U D g k h) ⟨true,false,false,b⟩
      (path A O Z N g k h) ⟨true,false,false,b⟩ :=
  keep_eq _ _ _ rfl rfl rfl rfl x.lengths.1 (fun _ => rfl) (by simp) (by simp) v

lemma seat_strip (A B U D : Multiset ℕ) (g k h i : ℕ) (b : Bool)
    (x : b = false → i < D.card-1) :
    layer (path A B U D g k h) ⟨true,false,false,b⟩ i =
    X * port k * seats i B U g h := by
  have y : cardTerm i (D.card-1) b D = 0 := by
    cases b
    · simp [cardTerm,present,(x rfl).ne']
    simp [cardTerm,present]
  simp only [layer,y,seats,Bool.false_eq_true,ite_false]
  simp only [cardTerm,present,ticket,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma seats_eq (x : Match A B U D g k h A O Z N g k h)
    (b : i ≤ B.card) (c : i ≤ U.card) (o : i ≤ O.card) (z : i ≤ Z.card)
    (l : D=N ∨ i < D.card-1 ∧ i < N.card-1) :
    seats i B U g h = seats i O Z g h := by
  obtain ⟨v,j,v₁,v₂⟩ : ∃ v : Bool, (v → D=N) ∧ (v=false → i < D.card-1) ∧
      (v=false → i < N.card-1) := by
    rcases l with e|⟨e,f⟩
    · exact ⟨true,fun _ => e,by simp,by simp⟩
    exact ⟨false,by simp,fun _ => e,fun _ => f⟩
  have a := fixed_part x v j
  have e := x.layer_eq (n:=i) (by simp [Above,b,c]; exact fun k => (v₁ k).le)
    (by simp [Above,o,z]; exact fun k => (v₂ k).le) a
  rw [seat_strip _ _ _ _ _ _ _ _ _ v₁,seat_strip _ _ _ _ _ _ _ _ _ v₂] at e
  exact mul_left_cancel₀ (mul_ne_zero X_ne_zero (pin_ne (shape x.left).pk)) e

theorem selected (x : Match A B U D g k h A O Z N g k h)
    (b : i ≤ B.card) (c : i ≤ U.card) (o : i ≤ O.card) (z : i ≤ Z.card)
    (l : D=N ∨ i < D.card-1 ∧ i < N.card-1) :
    (showing i B=showing i O ∧ showing i U=showing i Z) ∨
    (g=h ∧ showing i B=showing i Z ∧ showing i U=showing i O) := by
  have p := shape x.left
  have q := shape x.right
  exact separate p.vb p.vc q.vb q.vc p.pg p.ph (seats_eq x b c o z l)

lemma agree_three (x : Match A B U D g k h A O Z N g k h) :
    B+U+D = O+Z+N := by
  have w : A+B+U+D = A+O+Z+N := x.lengths.1
  rw [add_assoc A,add_assoc A,add_assoc A,add_assoc A] at w
  exact add_left_cancel w

lemma agree_pair (x : Match A B U D g k h A O Z D g k h) :
    B+U = O+Z := add_right_cancel (agree_three x)

lemma marked_two {P Q R S : Multiset ℕ}
    (u : P+Q=R+S) (e : showing i P=showing i R) (f : showing i Q=showing i S)
    (z : P.card=i ∨ Q.card=i ∨ R.card=i ∨ S.card=i) (p : 0 < i) : P=R ∧ Q=S := by
  have first (h : P = R) : P=R ∧ Q=S := ⟨h,add_left_cancel (by rwa [h] at u : R+Q=R+S)⟩
  have next (h : Q = S) : P=R ∧ Q=S := ⟨add_right_cancel (by rwa [h] at u : P+S=R+S),h⟩
  rcases z with w|w|w|w
  · exact first (shown w p e)
  · exact next (shown w p f)
  · exact first (shown w p e.symm).symm
  exact next (shown w p f.symm).symm

theorem terminals_iso (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H A O Z D g k h) :
    Nonempty (G ≃g H) := by
  have x := matched ht hu hs p q
  have pw := shape x.left
  have qw := shape x.right
  have bp := pw.hb
  have cp := pw.hc
  have op := qw.hb
  have zp := qw.hc
  let i := min (min B.card U.card) (min O.card Z.card)
  have pi : 0 < i := by unfold i; omega
  have y := selected x (i:=i) (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega) (by unfold i; omega) (.inl rfl)
  have e := agree_pair x
  rcases y with ⟨a,b⟩|⟨rfl,a,b⟩
  · obtain ⟨rfl,rfl⟩ := marked_two e a b (by unfold i; omega) pi
    exact PathForm.iso ht hu p q
  rw [add_comm O] at e
  obtain ⟨rfl,rfl⟩ := marked_two e a b (by unfold i; omega) pi
  exact swap_iso ht hu hs p q

end Line
