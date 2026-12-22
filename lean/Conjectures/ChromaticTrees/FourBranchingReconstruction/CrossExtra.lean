import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossRead
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Geometry

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

theorem view_nat (μ : ℕ → R) (i j : ℕ) : view μ (j:R[X]) i = j*μ i := by
  simpa [view,mom_pow] using mom_mul μ (j:R) (X^i)

def samples (u v w : ℤ) (i : ℕ) : ℤ :=
  if i=0 then 1 else if i=2 then u else if i=4 then v else if i=6 then w else 0

def pieceVec (μ : ℕ → ℤ) (r a : ℕ) : ℤ[X] × ℤ[X] :=
  (X^r, X^(r+1) + (a : ℤ[X]) * X^(r-1)*center μ (X^2))

def pathExtra (μ : ℕ → ℤ) (a b c d g k h : ℕ) :=
  mom μ (connect μ k (connect μ g (pieceVec μ 1 b) (pieceVec μ 2 a))
    (connect μ h (pieceVec μ 2 c) (pieceVec μ 2 d))).2

def starExtra (μ : ℕ → ℤ) (e q j s t r : ℕ) :=
  mom μ (connect μ r (connect μ t (connect μ s (pieceVec μ 0 0) (pieceVec μ 2 e))
    (pieceVec μ 3 q)) (pieceVec μ 2 j)).2

set_option maxHeartbeats 900000 in
theorem path_expand (a b c d g k h : ℕ) (u v w : ℤ) :
    pathExtra (samples u v w) a b c d g k h =
      -(1+(a:ℤ)+2*b+c+↑(g-1)+↑(k-1))*u^4 -
      (2+(a:ℤ)+b+↑(g-1)+↑(k-1))*v^2 -
      (6+2*((a:ℤ)+b+c+d+↑(g-1)+↑(k-1)+↑(h-1))+b+c)*u*w +
      (5+3*(a:ℤ)+5*b+3*c+d+3*↑(g-1)+3*↑(k-1)+↑(h-1))*u^2*v := by
  simp only [pathExtra,connect,pieceVec,view_zero,view_step,view_assoc,
    view_pow_tail,view_X_tail,view_add,view_right,view_const,
    view_nat,view_pow,view_X]
  norm_num [samples]
  ring

set_option maxHeartbeats 900000 in
theorem star_expand (e q j s t r : ℕ) (u v w : ℤ) :
    starExtra (samples u v w) e q j s t r =
      -2*(q:ℤ)*u^4 - (1+(q:ℤ)+↑(t-1))*v^2 -
      (6+2*((e:ℤ)+q+j+↑(s-1)+↑(t-1)+↑(r-1))+q)*u*w +
      (3+(e:ℤ)+5*q+j+↑(s-1)+2*↑(t-1)+↑(r-1))*u^2*v := by
  simp only [starExtra,connect,pieceVec,view_zero,view_step,view_assoc,
    view_pow_tail,view_X_tail,view_add,view_right,view_const,
    view_nat,view_pow,view_X]
  norm_num [samples]
  ring


variable {E O F J : Multiset ℕ} {g k h s t r : ℕ}

set_option maxHeartbeats 900000 in
theorem extra_read (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    (a : PathForm G L M N P g k h) (b : StarForm H E O F J s t r)
    (ha : L.card=2) (hb : M.card=1) (hc : N.card=2) (hd : P.card=2)
    (he : E.card=2) (ho : O.card=0) (hf : F.card=3) (hj : J.card=2) :
    F.sum=M.sum+N.sum ∧ N.sum=L.sum+g+k-1 ∧ t=1 := by
  obtain rfl := Multiset.card_eq_zero.mp ho
  let p : Data := ⟨false,L,M,N,P,g,k,h⟩
  let q : Data := ⟨true,E,0,F,J,s,t,r⟩
  have ap : Realizes G p := a
  have bq : Realizes H q := b
  have har := (FourHub.same_of_csf ht hu ap bq hs).lengths.1
  have cmp (u v w : ℤ) :
      pathExtra (samples u v w) (L.sum-2) (M.sum-1) (N.sum-2) (P.sum-2) g k h =
      starExtra (samples u v w) (E.sum-2) (F.sum-3) (J.sum-2) s t r := by
    have x := (coefficients ht hu hs ap bq har (samples u v w) rfl rfl).2
    simp only [p,q,germ,crown,ha,hb,hc,hd,he,hf,hj,Multiset.sum_zero,
      Multiset.card_zero,tsub_zero,Bool.false_eq_true,ite_false,ite_true] at x
    exact x
  have u := cmp 1 0 0
  have v := cmp 1 0 1
  have w := cmp 0 1 0
  rw [path_expand,star_expand] at u v w
  norm_num at u v w
  have m := FourHub.data_size ap
  have m' := FourHub.data_size bq
  simp only [p,q,FourHub.arms,Multiset.sum_add,Multiset.sum_zero] at m m'
  obtain ⟨ga,gb,gc,gd⟩ := a.good
  obtain ⟨ge,_,gf,gj⟩ := b.good
  have sa := FourHub.sum_large ga
  have sb := FourHub.sum_large gb
  have sc := FourHub.sum_large gc
  have sd := FourHub.sum_large gd
  have se := FourHub.sum_large ge
  have sf := FourHub.sum_large gf
  have sj := FourHub.sum_large gj
  obtain ⟨g0,k0,h0,_⟩ := a
  obtain ⟨s0,t0,r0,_⟩ := b
  omega

end Cross
end
