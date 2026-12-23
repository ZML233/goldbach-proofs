import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part34
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16

/- GleamPick -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Slope
open Jet Coin

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K} {w g r : ℕ}

def pulse (u c : K) (w : ℕ) (s : Site) (I : Block) :=
  if s.w=w+1 then -c⁻¹*intens u c s I else 0

def middleTerm (u c : K) (x : Plan) (w g r : ℕ) :=
  pulse u c w x.D (dList g r) + pulse u c w x.C (cList g r)

lemma awake (v : OpenAt u c) {s : Site} {I : Block} (m : TwigTree.good I) (d : w<s.w) :
    Sway ((w:ℤ)+1) (activity (onset u c) s I) 0 0 (pulse u c w s I) := by
  have f := v.vertex s m
  refine ⟨f.down (by omega),Tip.empty 0,?_⟩
  rw [sub_zero,pulse]
  split_ifs with h
  · simpa only [h,Nat.cast_add,Nat.cast_one] using f
  exact f.down (by omega)

structure High (x : Plan) (w g r : ℕ) : Prop extends Group x w g r where
  c : w<x.C.w
  d : w<x.D.w

lemma High.core (h : High x w g r) (v : OpenAt u c) :
    Sway ((w:ℤ)+1) (middle (onset u c) x g r) 1 1 (middleTerm u c x w g r) := by
  have D := awake v (Probe.pair_good h.rpos h.gpos) h.d
  have C := awake v (Probe.three_good h.gpos h.gpos h.rpos) h.c
  have a := D.raise.plus (C.rooted (D.tie (join v h.rpos)).raise)
  simpa only [middle,center,middleTerm,cList,dList,mul_zero,add_zero,zero_mul] using a

lemma High.start (h : High x w g r) (m : 1<w) (v : OpenAt u c) :
    Tip (score (onset u c) x .fork-1) w (glow u c g * paint u c x) := by
  have a := (h.core v).diff.down (show (w:ℤ)<w+1 by omega)
  have b := (brush_tip v h.gpos w).mul (h.early m v).front
  rw [h.form,add_sub_right_comm]
  simpa only [zero_add] using a.plus b

def stripe (u c : K) (x : Plan) (w g r : ℕ) :=
  middleTerm u c x w g r + glow u c g * (-(1-c)*sum (scaled u c) x)

lemma High.next (h : High x w g r) (m : 1<w) (v : OpenAt u c) :
    let p := onset u c
    Tip (score p x .fork - (1 + brush p g w*dot (paint u c x))) ((w:ℤ)+1)
      (stripe u c x w g r) := by
  dsimp only
  have a := (h.core v).diff
  have b := (brush_tip v h.gpos w).times (h.early m v).diff
  rw [h.form,add_sub_add_comm,← mul_sub]
  have y := h.c
  have z := h.d
  simpa only [stripe,surge,flash,ite_eq_right (show x.C.w≠1 by omega),
    ite_eq_right (show x.D.w≠1 by omega),mul_zero,add_zero] using a.plus b

lemma higher (t : Contest G H .fork .fork x y)
    (a : High x w g r) (b : High y w g r) (m : 1<w) (v : OpenAt u c) :
    paint u c x = paint u c y ∧ stripe u c x w g r = stripe u c y w g r := by
  have e := register t v.law (dot_free v.free)
  have j := a.start m v
  rw [e] at j
  have f := mul_left_cancel₀ (glow_ne v a.gpos) (j.unique (b.start m v))
  have k := a.next m v
  dsimp only at k
  rw [e,f] at k
  exact ⟨f,k.unique (b.next m v)⟩

lemma fixed (t : Contest G H .fork .fork x y)
    (a : Group x w g r) (b : Group y w g r)
    (f : x.C=y.C) (j : x.D=y.D) (m : 1<w) (v : OpenAt u c) :
    paint u c x = paint u c y ∧ surge u c x g r = surge u c y g r := by
  have e := register t v.law (dot_free v.free)
  rw [a.form,b.form,middle,middle,f,j] at e
  have q := mul_left_cancel₀ ((brush_tip v a.gpos w).ne (glow_ne v a.gpos)) (add_left_cancel e)
  have u := a.early m v
  have z := b.early m v
  have s := u.front
  rw [q] at s
  have h := s.unique z.front
  exact ⟨h,u.compare z q (congrArg Jet.dot h)⟩

end Slope

end LeafSplit.Atlas.Gleam
end

/- GleamBend -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Slope
open Jet Coin Probe

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {K : Type} [Field K] {u c : K} {w g r : ℕ}

def swing (u c : K) (x : Plan) (g r : ℕ) :=
  flash u c x.C (cList g r) - flash u c x.D (dList g r)
def solo (u c : K) (x : Plan) (g r : ℕ) :=
  -(1-c)*sum (scaled u c) x + ((1-clash u c g)*dye u c x.E.L)*swing u c x g r

lemma curve (x : Plan) (u c : K) (g r : ℕ) :
    surge u c x g r = solo u c x g r +
      paint u c x * (flash u c x.D (dList g r) + clash u c g*flash u c x.C (cList g r)) := by
  simp only [surge,solo,swing,paint,sum]
  ring

lemma cCount (g r : ℕ) : (cList g r).count g=(dList g r).count g+1 := by
  unfold cList dList
  rw [Multiset.cons_swap r g,Multiset.count_cons_self]

lemma dCount (g r : ℕ) : 1≤(dList g r).count g := by
  unfold dList
  rw [Multiset.cons_swap r g,Multiset.count_cons_self]
  omega

abbrev point (g : ℕ) := near (U^g)
def tint (g : ℕ) := -(U^g)⁻¹

lemma tint_ne (g : ℕ) : tint g ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero g pin_ne))

lemma tint_tip (g : ℕ) : Tip (-(point g)⁻¹) 0 (tint g) := by
  have e := (offset (U^g)).inv (pow_ne_zero _ pin_ne)
  rw [neg_zero] at e
  simpa only [zero_sub,tint,point] using (Tip.empty 0).minus e

lemma vanish (m : 0< g) : Tip (1-clash V (point g) g) 0 1 := by
  have b := (offset (U^g)).inv (pow_ne_zero g pin_ne)
  rw [neg_zero] at b
  have p := (Tip.along U).pow g
  have h := (Tip.one.minus (b.mul p)).div (Tip.one.minus p) (pin_free g m)
  rw [sub_zero,inv_mul_cancel₀ (pow_ne_zero g pin_ne),sub_self,zero_div] at h
  simpa only [clash,arm,mul_zero,sub_zero] using Tip.one.minus ((arm_tip _ m).mul h)

lemma regular (s : Site) (g : ℕ) :
    Tip (scaled V (point g) s.L) 0 (weigh U s.L * mark g s.L) := by
  unfold scaled
  rw [weight]
  exact (Tip.along _).mul (Probe.packet s (U^g))

lemma tilt (x : Plan) (g : ℕ) :
    ∃ z, Tip (-(1-point g)*sum (scaled V (point g)) x) 0 z := by
  have e := (Tip.empty 0).minus (Tip.one.minus (offset (U^g)))
  rw [zero_sub] at e
  exact ⟨_,e.mul (((regular x.A g).plus (regular x.B g)).plus (regular x.E g))⟩

lemma jump (m : 0< g) (s : Site) {I : Block} (z : TwigTree.good I) (e : s.w=1) :
    Tip (flash V (point g) s I) (-(I.count g:ℤ)) (tint g * res g s I) := by
  rw [flash,ite_eq_left e]
  exact (tint_tip g).twist (tipPole s z m)

lemma pivot (x : Plan) (m : 0< g) (l : 0< r) (p : x.C.w=1 ∨ x.D.w=1) :
    ∃ i : ℤ, i<0 ∧ ∃ z, z≠0 ∧ Tip (swing V (point g) x g r) i z := by
  have a : TwigTree.good (cList g r) := three_good m m l
  have b : TwigTree.good (dList g r) := pair_good l m
  have u := cCount g r
  have v := dCount g r
  by_cases e : x.C.w=1
  · have C := jump m x.C a e
    have D : Tip (flash V (point g) x.D (dList g r)) (-((cList g r).count g:ℤ)) 0 := by
      by_cases y : x.D.w=1
      · exact (jump m x.D b y).down (by omega)
      rw [flash,ite_eq_right y]
      exact Tip.empty _
    have k := C.minus D
    rw [sub_zero] at k
    exact ⟨-((cList g r).count g:ℤ),by omega,_,mul_ne_zero (tint_ne g) (res_ne x.C a m),k⟩
  have D := jump m x.D b (p.resolve_left e)
  have k := (Tip.empty (-((dList g r).count g:ℤ))).minus D
  simp only [zero_sub] at k
  refine ⟨-((dList g r).count g:ℤ),by omega,_,
    neg_ne_zero.mpr (mul_ne_zero (tint_ne g) (res_ne x.D b m)),?_⟩
  rw [swing,flash,ite_eq_right e,zero_sub]
  exact k

lemma pull (x : Plan) (m : 0< g) {i : ℤ} (f : i<0) {z : Base}
    (p : Tip (swing V (point g) x g r) i z) :
    Tip (solo V (point g) x g r) i (mark g x.E.L * z) := by
  obtain ⟨_,h⟩ := tilt x g
  have e := (vanish m).mul (Probe.packet x.E (U^g))
  rw [one_mul] at e
  exact h.plus_left (e.twist p) f

theorem fixLong (t : Contest G H .fork .fork x y)
    (a : Group x w g r) (b : Group y w g r)
    (f : x.C=y.C) (j : x.D=y.D) (m : 1<w)
    (p : x.C.w=1 ∨ x.D.w=1) : x.E=y.E := by
  obtain ⟨q,l⟩ := fixed t a b f j m (valid (U^g))
  rw [curve,curve,q,f,j] at l
  have eq := add_right_cancel l
  obtain ⟨i,d,z,n,k⟩ := pivot x a.gpos a.rpos p
  have h : Tip (swing V (point g) y g r) i z := by rw [swing,← f,← j]; exact k
  have e := pull x a.gpos d k
  change solo V (point g) x g r = solo V (point g) y g r at eq
  rw [eq] at e
  exact Site.eq (a.e.trans b.e.symm)
    (mark_eq a.gpos x.E.good y.E.good (mul_right_cancel₀ n (e.unique (pull y a.gpos d h))))

lemma splitPulse (x : Plan) (m : 0< g) (l : 0< r)
    (p : x.C.w=w+1) (q : x.D.w=w+1) :
    Tip (middleTerm V (point g) x w g r) (-((cList g r).count g:ℤ))
      (tint g * res g x.C (cList g r)) := by
  have a := cCount g r
  have d := (tint_tip g).twist (tipPole x.D (pair_good l m) m)
  have c := (tint_tip g).twist (tipPole x.C (three_good m m l) m)
  simp only [middleTerm,pulse,p,q,ite_true]
  exact d.plus_left c (show -((cList g r).count g:ℤ)< -((dList g r).count g:ℤ) by omega)

lemma wave (x : Plan) (m : 0< g) (l : 0< r)
    (p : x.C.w=w+1) (q : x.D.w=w+1) :
    Tip (stripe V (point g) x w g r) (-((cList g r).count g:ℤ))
      (tint g * res g x.C (cList g r)) := by
  have e := edgePole g g
  simp only [ite_true] at e
  have u := (tint_tip g).twist e
  have a := cCount g r
  have b := dCount g r
  obtain ⟨_,f⟩ := tilt x g
  exact (splitPulse x m l p q).plus_right (u.mul f) (by omega)

theorem fixCenter (t : Contest G H .fork .fork x y)
    (a : High x w g r) (b : High y w g r) (m : 1<w)
    (i : x.C.w=w+1) (j : x.D.w=w+1)
    (k : y.C.w=w+1) (l : y.D.w=w+1) : x.C=y.C := by
  have h := (higher t a b m (valid (U^g))).2
  change stripe V (point g) x w g r=stripe V (point g) y w g r at h
  have e := wave x a.gpos a.rpos i j
  rw [h] at e
  have u := mul_left_cancel₀ (tint_ne g) (e.unique (wave y a.gpos a.rpos k l))
  exact Site.eq (i.trans k.symm)
    (res_eq (I:=cList g r) (three_good a.gpos a.gpos a.rpos) a.gpos u)

end Slope

end LeafSplit.Atlas.Gleam
end
