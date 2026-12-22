import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarGroup

/- At a repeated gap the center is separated by the higher-order pole,
   then the singleton and pair of terminal packets can be read directly. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

lemma repeat_clear (p : Match G H g g k x y) (m : Band g g k x y d) :
    ¬seen (d-2) x.o y.o ∧ (g=k ∨ ¬seen d x.c y.c) ∧
    diff d x.a y.a + diff d x.b y.b + diff d x.c y.c = 0 := by
  obtain ⟨pg,_,pk⟩ := p.left.pos
  have w := m.eqn
  have u := congrArg (eval (-(u0^g))) w
  simp only [eval_add,eval_mul,eval_pow,eval_X,Polynomial.eval_zero,rail_eval,sub_self,
    port,eval_C,zero_mul,mul_zero,zero_add,add_zero] at u
  have on : ¬seen (d-2) x.o y.o := by
    apply eval_off pg p.left.good.2.2.2 p.right.good.2.2.2
    exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr (pow_ne_zero _ u0_ne)))
        (delta_ne pg)) (delta_ne pg)) (delta_ne pk))
  rw [diff_off on,mul_zero,add_zero] at w
  refine ⟨on,?_⟩
  by_cases z : g=k
  · subst k
    refine ⟨Or.inl rfl,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (port_ne pg) (rail_ne g)) (rail_ne g))
    rw [mul_zero]
    linear_combination w
  have t := congrArg (eval (-(u0^k))) w
  simp only [eval_add,eval_mul,Polynomial.eval_zero,rail_eval,sub_self,port,eval_C,
    zero_mul,mul_zero,zero_add,add_zero] at t
  have cn : ¬seen d x.c y.c := by
    apply eval_off pk p.left.good.2.2.1 p.right.good.2.2.1
    exact (mul_eq_zero.mp t).resolve_left
      (mul_ne_zero (mul_ne_zero (rail_out (Ne.symm z)) (rail_out (Ne.symm z))) (delta_ne pk))
  refine ⟨Or.inr cn,?_⟩
  rw [diff_off cn,mul_zero,add_zero] at w
  rw [diff_off cn,add_zero]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (port_ne pg) (rail_ne g)) (rail_ne k))
  rw [mul_zero]
  linear_combination w

def allBags (x : Row) := x.a+x.b+x.c
def flat (d : ℕ) (x : Row) := x.a.card=d ∧ x.b.card=d ∧ x.c.card=d
def threePackets (x : Row) := packet x.a + packet x.b + packet x.c

lemma all_of_sum (a : Has G g h k x) (b : Has H g h k y)
    (q : threePackets x = threePackets y) : allBags x = allBags y := by
  have r := congrArg (fun p : F[X] => eval (-1:F) (derivative p)) q
  simp only [threePackets,map_add,eval_add,packet_deriv] at r
  obtain ⟨ga,gb,gc,_⟩ := a.good
  obtain ⟨ge,gf,gj,_⟩ := b.good
  exact sum_inj slant_first ((ga.join gb).join gc) ((ge.join gf).join gj)
    (by unfold allBags; rw [sumF_add,sumF_add,sumF_add,sumF_add]; exact r)

structure Triple (G H : SimpleGraph (Fin n)) (g d : ℕ) (x y : Row) : Prop where
  pairEq : Match G H g g g x y
  two : 2 ≤ d
  left : flat d x
  right : flat d y
  packetEq : threePackets x = threePackets y
  unionEq : allBags x = allBags y
  center : x.o = y.o

lemma repeat_triple (p : Match G H g g k x y) (m : Band g g k x y d) :
    g=k ∧ Triple G H g d x y := by
  obtain ⟨a,z,t⟩ := repeat_clear p m
  obtain ⟨r,s⟩ := large_family p m a z t
  obtain ⟨⟨na,aa⟩,⟨nb,ab⟩,⟨nc,ac⟩⟩ := full_family r
  obtain ⟨⟨_,ba⟩,⟨_,bb⟩,⟨_,bc⟩⟩ := full_family s
  have eq := z.resolve_right (fun w => w ⟨nc,Or.inl ac⟩)
  subst k
  have u : threePackets x = threePackets y := by
    simp only [diff,token,Ne,not_false_eq_true,na,nb,nc,na.symm,nb.symm,nc.symm,aa,ab,ac,ba,bb,bc,true_and,
      ite_true] at t
    unfold threePackets
    linear_combination t
  have q := all_of_sum p.left p.right u
  have oq : x.o = y.o := by
    apply add_left_cancel (a:=allBags x)
    calc
      _ = total x := by unfold allBags total; ac_rfl
      _ = total y := p.arms
      _ = _ := by rw [q]; unfold total allBags; ac_rfl
  exact ⟨rfl,p,m.two,⟨aa,ab,ac⟩,⟨ba,bb,bc⟩,u,q,oq⟩

lemma Triple.swap (t : Triple G H g d x y) : Triple H G g d y x :=
  ⟨t.pairEq.flip,t.two,t.right,t.left,t.packetEq.symm,t.unionEq.symm,t.center.symm⟩

end StarCompare
