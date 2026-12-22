import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedCap
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Normalize

/- Through the first forward end the marked series is a product of the
   terminal directions and the pruning factors of the central arms. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs Polynomial
variable {d e : Data} {L M : Multiset ℕ}
variable (s : Spin R)

def lifted : Spin R[X] :=
  ⟨Polynomial.C s.vertex, Polynomial.C s.both,
    Polynomial.C s.neither + X, Polynomial.C s.cross⟩

lemma lifted_ne [Nontrivial R] (hk : 2 ≤ k) : pay (lifted s) k ≠ 0 := by
  intro eq
  have b := congrArg (eval (s.cross-s.neither)) eq
  have a := congrArg (eval (s.cross-s.neither+1)) eq
  simp only [pay,lifted,eval_add,eval_sub,eval_X,eval_C,eval_pow,eval_mul,Polynomial.eval_zero] at a b
  rw [show s.neither + (s.cross-s.neither) - s.cross = 0 by ring,
    zero_pow (show k-1 ≠ 0 by omega),add_zero] at b
  rw [show s.neither + (s.cross-s.neither+1) - s.cross = 1 by ring,
    one_pow,b,zero_add] at a
  exact one_ne_zero a

lemma slice_down (G : SimpleGraph (Fin n)) (k : ℕ) :
    (slice (lifted s) G k).eval 0 = slice s G k := by
  simp [slice,lifted,factor,part,Spin.weight,eval_finsetSum,apply_ite (eval (0:R))]

theorem slice_any [IsDomain R] (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) (hk : 2 ≤ k) :
    slice s G k = slice s H k := by
  rw [← slice_down s G,← slice_down s H,slice_eq _ ht hu hs (lifted_ne s hk)]

lemma omitted_dvd (m g : ℕ) (f : Bool → R) :
    (X:R[X])^m ∣ omitted s m f g := by
  induction g generalizing m f with
  | zero => rw [omitted]; exact dvd_zero _
  | succ g ih =>
    rw [omitted,dropWeight]
    exact dvd_add (dvd_mul_right _ _)
      ((pow_dvd_pow X (Nat.le_succ m)).trans (ih (m+1) (advance s f)))

lemma early {m g : ℕ} (f : Bool → R) (P Q : R[X]) (hk : k < m) :
    (P * (Q + omitted s m f g)).coeff k = (P * Q).coeff k := by
  obtain ⟨W,e⟩ := omitted_dvd s m g f
  rw [mul_add,coeff_add,e,← mul_assoc,mul_comm P (X^m),mul_assoc,coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hk),add_zero]

def Visible (d : Data) (k : ℕ) :=
  k ≤ 1+d.a.sum+d.g ∧ k ≤ 1+d.d.sum+d.h ∧ (d.star → k ≤ 1+d.c.sum+d.k)

def series (d : Data) : R[X] :=
  baseline s d.b * direction s d.a d.g *
    (if d.star then direction s d.c d.k else baseline s d.c) * direction s d.d d.h

theorem formula (ht : G.IsTree) (a : Realizes G d) (v : Visible d k) :
    2 ≤ n-k ∧ slice s G (n-k) = (series s d).coeff k := by
  rcases d with ⟨st,ma,mb,mc,md,g,j,h⟩
  cases st
  · change PathForm G ma mb mc md g j h at a
    obtain ⟨g0,j0,h0,ha,hb,hc,hd,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,l,r,u⟩ := a
    simp only [Visible,Bool.false_eq_true,false_implies, and_true] at v
    have b0 := sum_large b.pos
    have c0 := sum_large c.pos
    have l0 := span_size l
    have r0 := span_size r
    have u0 := span_size u
    rw [spider_size b,spider_size a] at l0
    rw [spider_size c,spider_size d] at r0
    rw [card_univ,Fintype.card_fin] at u0
    have bound : cap G univ y (n-k-1) :=
      cap_span ht u (cap_trivial y (by omega)) (by omega)
    refine ⟨by omega,?_⟩
    rw [slice_root s (by omega) bound,span_prune s ht u,early s _ _ _ (by omega),
      terminal_prune s ht a g0 l,terminal_prune s ht d h0 r,spider_prune s ht b,
      spider_prune s ht c]
    simp only [series,Bool.false_eq_true,ite_false,mul_assoc]
  · change StarForm G ma mb mc md g j h at a
    obtain ⟨g0,j0,h0,ha,hc,hd,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,l,r,u⟩ := a
    simp only [Visible,true_implies] at v
    have l0 := span_size l
    have r0 := span_size r
    have u0 := span_size u
    rw [card_univ,Fintype.card_fin] at u0
    have a0 := spider_size a
    have c0 := spider_size c
    have d0 := spider_size d
    have b0 := spider_size b
    have bound : cap G univ y (n-k-1) :=
      cap_span ht u (cap_span ht r (cap_span ht l
        (cap_trivial y (by omega)) (by omega)) (by omega)) (by omega)
    refine ⟨by omega,?_⟩
    rw [slice_root s (by omega) bound,terminal_prune s ht d h0 u,
      terminal_prune s ht c j0 r,terminal_prune s ht a g0 l,spider_prune s ht b]
    rfl

theorem truncated [IsDomain R] (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ)
    (a : Realizes G d) (b : Realizes H e) (v : Visible d k) (w : Visible e k) :
    (series s d).coeff k = (series s e).coeff k := by
  rw [← (formula s ht a v).2,← (formula s hu b w).2]
  exact slice_any s ht hu hs (formula s ht a v).1

end FourHub.Marked
