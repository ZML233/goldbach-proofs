import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarResidue
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarRepeat

/- The surviving distinct-gap case has four equal weights. The three
   terminal differences have pairwise distinct initial orders. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def diff0 (A E : Bag) := decay u0 A - decay u0 E

structure Unequal (x y : Row) (g h k : ℕ) : Prop where
  witness : ∃ (z : ℤ) (u : ℚ), 0 < z ∧ u ≠ 0 ∧
    First (diff0 x.a y.a) z u ∧
    First (diff0 x.b y.b) ((h:ℤ)-g+z) (-u) ∧
    First (diff0 x.c y.c) ((k:ℤ)+k-g-h+z) u

structure Uniform (G H : SimpleGraph (Fin n)) (g h k d : ℕ) (x y : Row) : Prop where
  twins : Match G H g h k x y
  gh : g<h
  hk : h<k
  three : 3 ≤ d
  left : flat d x
  right : flat d y
  cardX : x.o.card+2 = d
  cardY : y.o.card+2 = d
  distinct : x.o ≠ y.o
  jumps : Unequal x y g h k

lemma Unequal.rev (s : Unequal x y g h k) : Unequal y x g h k := by
  obtain ⟨z,u,a,b,f,r,t⟩ := s.witness
  exact ⟨z,-u,a,neg_ne_zero.mpr b,
    by simpa [diff0] using f.neg,
    by simpa [diff0] using r.neg,
    by simpa [diff0] using t.neg⟩

lemma Uniform.swap (s : Uniform G H g h k d x y) : Uniform H G g h k d y x :=
  ⟨s.twins.flip,s.gh,s.hk,s.three,s.right,s.left,s.cardY,s.cardX,s.distinct.symm,
    s.jumps.rev⟩

lemma center_witness (a : TwigTree.good A) (b : TwigTree.good E) (w : seen d A E) :
    ∃ (z : ℤ) (u : ℚ), 0 ≤ z ∧ u ≠ 0 ∧ ∀ j, 0 < j → First (atGap j d A E) z u := by
  by_cases q : A.card=d
  · by_cases r : E.card=d
    · obtain ⟨j,u,p,n,_,s⟩ := first_mismatch a b w.1
      exact ⟨j,u,by omega,n,fun i hi => by rw [gap_both a b w.1 q r]; exact s i hi⟩
    exact ⟨0,1,le_rfl,one_ne_zero,fun i _ => gap_one a q r i⟩
  exact ⟨0,-1,le_rfl,by norm_num,fun i _ => gap_two b q (w.2.resolve_left q) i⟩

lemma uniform (p : Match G H g h k x y) (m : Band g h k x y d)
    (a : g<h) (b : h<k) : Uniform G H g h k d x y := by
  have w := center_seen p m a b
  obtain ⟨ga,gb,gc,go⟩ := p.left.good
  obtain ⟨ge,gf,gi,gp⟩ := p.right.good
  obtain ⟨g0,h0,k0⟩ := p.left.pos
  obtain ⟨z,u,c,n,lo⟩ := center_witness go gp w
  obtain ⟨s,t,r⟩ := residues p m
  have va : First (atGap g d x.a y.a) z (-u) := by
    have q := residue_order s h0 k0 (leading_back a) (leading_back (a.trans b))
      (lo g g0) (by norm_num) (by norm_num)
    convert q using 1 <;> first | omega | ring
  have vb : First (atGap h d x.b y.b) ((h:ℤ)-g+z) u := by
    have q := residue_order t g0 k0 (leading_sub a) (leading_back b)
      (lo h h0) one_ne_zero (by norm_num)
    convert q using 1 <;> first | omega | ring
  have vc : First (atGap k d x.c y.c) ((k:ℤ)+k-g-h+z) (-u) := by
    have q := residue_order r g0 h0 (leading_sub (a.trans b)) (leading_sub b)
      (lo k k0) one_ne_zero one_ne_zero
    convert q using 1 <;> first | omega | ring
  obtain ⟨xb,yb,bs⟩ := gap_rise gb gf h0 vb n (by omega)
  obtain ⟨xc,yc,cs⟩ := gap_rise gc gi k0 vc (neg_ne_zero.mpr n) (by omega)
  have two := m.two
  rcases eq_or_lt_of_le c with zz|zz
  · subst z
    have v1 := gap_flat go gp g0 (lo g g0) n
    have v2 := gap_flat ga ge g0 va (neg_ne_zero.mpr n)
    rcases v1 with ⟨xo,yo,rfl⟩|⟨xo,yo,rfl⟩
    · obtain ⟨xa,ya,_⟩ := v2.resolve_left (by norm_num)
      have dn : x.a ≠ y.a := by intro t; rw [t] at xa; contradiction
      have q := m.lowA dn
      exact (no_transfer p.flip two ya yb yc xo xb xc (by omega)).elim
    obtain ⟨xa,ya,_⟩ := v2.resolve_right (by norm_num)
    have dn : x.a ≠ y.a := by intro t; rw [t] at xa; contradiction
    have q := m.lowA dn
    exact (no_transfer p two xa xb xc yo yb yc (by omega)).elim
  obtain ⟨xa,ya,az⟩ := gap_rise ga ge g0 va (neg_ne_zero.mpr n) zz
  obtain ⟨xo,yo,_⟩ := gap_rise go gp g0 (lo g g0) n zz
  have hd : 3 ≤ d := by
    by_contra! q
    have x0 : x.o = 0 := Multiset.card_eq_zero.mp (by omega)
    have y0 : y.o = 0 := Multiset.card_eq_zero.mp (by omega)
    exact w.1 (x0.trans y0.symm)
  rw [neg_neg] at az cs
  exact ⟨p,a,b,hd,⟨xa,xb,xc⟩,⟨ya,yb,yc⟩,by omega,by omega,w.1,
    ⟨z,u,zz,n,az,bs,cs⟩⟩

end StarCompare
