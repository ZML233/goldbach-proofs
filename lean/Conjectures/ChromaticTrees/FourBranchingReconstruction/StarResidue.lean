import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarMixed

/- Distinct gaps. The orders of the three residues at zero strictly
   increase. An absent packet has order zero in a nonzero difference. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def atGap (g d : ℕ) (A E : Bag) := eval (-(u0^g)) (diff d A E)

def residue (g h k : ℕ) (u v : F) :=
  (u0^h-u0^g) * (u0^k-u0^g) * u + (u0^g)^2 * (1-u0^h) * (1-u0^k) * v = 0

lemma residues (p : Match G H g h k x y) (m : Band g h k x y d) :
    residue g h k (atGap g d x.a y.a) (atGap g (d-2) x.o y.o) ∧
    residue h g k (atGap h d x.b y.b) (atGap h (d-2) x.o y.o) ∧
    residue k g h (atGap k d x.c y.c) (atGap k (d-2) x.o y.o) := by
  obtain ⟨a,b,c⟩ := p.left.pos
  have e (r : ℕ) := congrArg (eval (-(u0^r))) m.eqn
  have eg := e g
  have eh := e h
  have ek := e k
  simp only [eval_add,eval_mul,eval_pow,eval_X,Polynomial.eval_zero,rail_eval,sub_self,
    port,eval_C,zero_mul,mul_zero,zero_add,add_zero] at eg eh ek
  unfold residue atGap
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (delta_ne a)
    rw [mul_zero]
    linear_combination eg
  · apply mul_left_cancel₀ (delta_ne b)
    rw [mul_zero]
    linear_combination eh
  apply mul_left_cancel₀ (delta_ne c)
  rw [mul_zero]
  linear_combination ek

lemma center_seen (p : Match G H g h k x y) (m : Band g h k x y d)
    (a : g<h) (b : h<k) : seen (d-2) x.o y.o := by
  by_contra hn
  have f := diff_off hn
  obtain ⟨g0,h0,k0⟩ := p.left.pos
  obtain ⟨u,v,w⟩ := residues p m
  simp only [residue,atGap,f,Polynomial.eval_zero,mul_zero,add_zero] at u v w
  have c := a.trans b
  have ma := eval_off g0 p.left.good.1 p.right.good.1
    ((mul_eq_zero.mp u).resolve_left (mul_ne_zero (rail_out a.ne) (rail_out c.ne)))
  have mb := eval_off h0 p.left.good.2.1 p.right.good.2.1
    ((mul_eq_zero.mp v).resolve_left (mul_ne_zero (rail_out a.ne') (rail_out b.ne)))
  have mc := eval_off k0 p.left.good.2.2.1 p.right.good.2.2.1
    ((mul_eq_zero.mp w).resolve_left (mul_ne_zero (rail_out c.ne') (rail_out b.ne')))
  exact ((m.active.resolve_left ma).resolve_left mb).elim mc hn

lemma gap_both (a : TwigTree.good A) (b : TwigTree.good E) (n : A ≠ E)
    (va : A.card=d) (vb : E.card=d) (j : ℕ) :
    atGap j d A E = shifted j A - shifted j E := by
  simp only [atGap,diff,token,Ne,n,n.symm,not_false_eq_true,va,vb,true_and,ite_true,
    eval_sub,packet_shift j a,packet_shift j b]

lemma gap_one (a : TwigTree.good A) (va : A.card=d) (vb : E.card≠d) (j : ℕ) :
    First (atGap j d A E) 0 1 := by
  have n : A ≠ E := fun q => vb (q ▸ va)
  simp only [atGap,diff,token,Ne,n,n.symm,not_false_eq_true,va,vb,
    true_and,ite_true,ite_false,eval_sub,Polynomial.eval_zero,sub_zero,packet_shift j a]
  exact First.atZero.mpr (shifted_at j a)

lemma gap_two (b : TwigTree.good E) (va : A.card≠d) (vb : E.card=d) (j : ℕ) :
    First (atGap j d A E) 0 (-1) := by
  have f := (gap_one b vb va j).neg
  simpa only [atGap,diff,eval_sub,neg_sub] using f

lemma gap_rise {z : ℤ} {v : ℚ} (a : TwigTree.good A) (b : TwigTree.good E)
    (hi : 0 < j) (p : First (atGap j d A E) z v) (hn : v ≠ 0) (hp : 0 < z) :
    A.card=d ∧ E.card=d ∧ First (decay u0 A - decay u0 E) z (-v) := by
  have w : seen d A E := by
    by_contra h
    exact p.ne hn (by simp [atGap,diff_off h])
  have s : A.card=d ∧ E.card=d := by
    by_cases r : A.card=d
    · by_cases t : E.card=d
      · exact ⟨r,t⟩
      have h := (p.eq_of_ne (gap_one a r t j) hn one_ne_zero).1
      omega
    have t := w.2.resolve_left r
    have h := (p.eq_of_ne (gap_two b r t j) hn (by norm_num)).1
    omega
  obtain ⟨m,q,_,n,x,y⟩ := first_mismatch a b w.1
  rw [gap_both a b w.1 s.1 s.2] at p
  obtain ⟨h,e⟩ := p.eq_of_ne (y j hi) hn n
  rw [h,e]
  exact ⟨s.1,s.2,x⟩

lemma gap_flat {v : ℚ} (a : TwigTree.good A) (b : TwigTree.good E)
    (hi : 0 < j) (p : First (atGap j d A E) 0 v) (hn : v ≠ 0) :
    (A.card=d ∧ E.card≠d ∧ v=1) ∨ (A.card≠d ∧ E.card=d ∧ v= -1) := by
  have w : seen d A E := by
    by_contra h
    exact p.ne hn (by simp [atGap,diff_off h])
  by_cases r : A.card=d
  · by_cases t : E.card=d
    · obtain ⟨m,q,l,n,_,y⟩ := first_mismatch a b w.1
      rw [gap_both a b w.1 r t] at p
      have h := (p.eq_of_ne (y j hi) hn n).1
      omega
    exact Or.inl ⟨r,t,p.unique (gap_one a r t j)⟩
  have t := w.2.resolve_left r
  exact Or.inr ⟨r,t,p.unique (gap_two b r t j)⟩

lemma leading_sub (a : g < h) : First (u0^g-u0^h) g 1 := by
  rw [show u0^g-u0^h = u0^g * (1-u0^(h-g)) by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le a.le]]
  simpa using (First.monomial g).right (AtZero.delta (by omega : 0 < h-g))

lemma leading_back (a : g < h) : First (u0^h-u0^g) g (-1) := by
  simpa only [neg_sub] using (leading_sub a).neg

lemma residue_order {u v : F} {a b z : ℤ} {r s t : ℚ} (m : residue g h k u v)
    (ph : 0 < h) (pk : 0 < k)
    (lh : First (u0^h-u0^g) a r) (lk : First (u0^k-u0^g) b s) (w : First v z t)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    First u ((g:ℤ)+g+z-(a+b)) (-t/(r*s)) := by
  have m1 := (First.monomial g).mul (First.monomial g)
  have m2 := ((m1.right (AtZero.delta ph)).right (AtZero.delta pk)).mul w
  rw [← pow_two] at m2
  have n := lh.mul lk
  have q := m2.neg.div n (mul_ne_zero hr hs)
  have eq : u = -((u0^g)^2 * (1-u0^h) * (1-u0^k) * v) /
      ((u0^h-u0^g)*(u0^k-u0^g)) := by
    rw [eq_div_iff (n.ne (mul_ne_zero hr hs)),mul_comm]
    exact eq_neg_of_add_eq_zero_left m
  rw [eq]
  simpa only [one_mul] using q

end StarCompare
