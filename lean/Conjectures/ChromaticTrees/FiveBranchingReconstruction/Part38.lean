import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part37

/- GleamInterval -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def square (j d i : ℕ) : ℤ := (d:ℤ)^2 * dot j i

def edgePair (j a i g : ℕ) : ℤ := (i:ℤ)^2 * dot j a - ((i:ℤ)+g)^2 * dot j (a+1)

/-- A size-square row on the fork. All reverse orientations are out of range. -/
lemma square_row (x : Plan) (d : x.D.w=1)
    (bound : x.E.w+1 < x.A.w+x.B.w+x.C.w) (N : ℕ) :
    Plot.trace (square (x.E.w+1)) N x.total (x.limbs .fork) =
      edgePair (x.E.w+1) x.A.w x.A.size x.p +
      edgePair (x.E.w+1) x.B.w x.B.size x.q +
      2*(x.D.size:ℤ)*((x.E.size:ℤ)+x.s) + (x.D.size:ℤ)^2 := by
  have a := x.A.pos
  have b := x.B.pos
  have c := x.C.pos
  have e := x.E.pos
  simp (disch := omega) only [Plot.trace,Plan.limbs,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Plot.bar,Plot.axis,square,twig,joint,Prong.base,
    Plan.total,d,Multiset.sum_add,Nat.cast_add,edgePair,Site.size,dot_eq,dot_ne,
    mul_zero,mul_one,sub_zero,add_zero]
  ring

lemma edgePair_same {j a m n p q : ℕ}
    (ha : a=j → (m:ℤ)-n=0)
    (hb : a+1=j → (m:ℤ)-n+((p:ℤ)-q)=0) :
    edgePair j a m p = edgePair j a n q := by
  have h : (m:ℤ)^2*dot j a = (n:ℤ)^2*dot j a := by
    by_cases w : a=j
    · rw [show m=n by have := ha w; omega]
    rw [dot_ne w,mul_zero,mul_zero]
  unfold edgePair
  rw [h]
  by_cases w : a+1=j
  · rw [show (m:ℤ)+p=(n:ℤ)+q by have := hb w; omega]
  rw [dot_ne w,mul_zero,mul_zero]

/-- Once the other starts in row e+1 are fixed, the interval of length
the unique elbow arm recovers the start of the long terminal. -/
theorem interval (t : Contest G H .fork .fork x y) (w : Weights x y)
    (d : x.D.w=1) (bound : x.E.w+1 < x.A.w+x.B.w+x.C.w)
    (arm : (change x y).d=0)
    (ha : x.A.w=x.E.w+1 → (change x y).a=0)
    (ga : x.A.w=x.E.w → A (change x y)=0)
    (hb : x.B.w=x.E.w+1 → (change x y).b=0)
    (gb : x.B.w=x.E.w → B (change x y)=0) :
    Z (change x y)=0 := by
  have ra := edgePair_same (j := x.E.w+1) (a := x.A.w)
    (m := x.A.size) (n := y.A.size) (p := x.p) (q := y.p) ha
    (fun j => ga (by omega))
  have rb := edgePair_same (j := x.E.w+1) (a := x.B.w)
    (m := x.B.size) (n := y.B.size) (p := x.q) (q := y.q) hb
    (fun j => gb (by omega))
  have j := Plot.invariant (square (x.E.w+1)) t
  rw [square_row x d bound,ra,rb,w.a,w.b,w.e,t.total,
    square_row y (w.d.symm.trans d) (by rw [← w.e,← w.a,← w.b,← w.c]; exact bound)] at j
  have h : x.D.size = y.D.size := by simp only [change] at arm; omega
  rw [← h] at j
  have g := x.D.bound
  have l := t.row.mid.2.2
  have u : 2*(x.D.size:ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ u
  unfold Z change
  dsimp only
  linear_combination j

end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamShort -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork

/-- An integral specialization supported on the three required masses. -/
def focus (i j m : ℕ) : ℤ := if m=2 ∨ m=i ∨ m=j then 1 else 0
lemma hit (i j m : ℕ) (h : m=2 ∨ m=i ∨ m=j) : focus i j m = 1 := ite_eq_left h
lemma miss (i j m : ℕ) (h : m≠2 ∧ m≠i ∧ m≠j) : focus i j m = 0 :=
  ite_eq_right (by tauto)

namespace Short
variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x x c d y v)

include h

lemma ends (hy : x<y) : v.a+v.b=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := h.shift (dot x)
  dsimp only at g
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,mul_zero,mul_one,sub_zero,add_zero] at g
  exact g

lemma road_step (hy : x<y) :
    v.r+v.s = -v.e*dot (x+1) y := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := h.shift (dot (x+1))
  dsimp only at g
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,mul_zero,mul_one,sub_zero,add_zero,
    zero_add,A,B] at g
  have a := ends h hy
  have b := h.roads
  rw [neg_mul]
  omega

omit h in
set_option maxHeartbeats 1600000 in
lemma one_step {x c d : ℕ} (v : Flux)
    (hx : 0<x) (hc : 0<c) (hd : 0<d) (hn : 2<x+c)
    (q : v.a+v.b=0) (p : v.a+v.b+v.c+v.d+v.e=0)
    (r : v.p+v.q+v.r+v.s=0) :
    rowThree (focus (x+1) (2*x+c+d+1)) (x+1) (x+1) (c-1) d (x+1+1) v = v.e := by
  have a : v.c+v.d+v.e+R0 v=0 := by unfold R0; omega
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,a,
    hit,miss,Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one]
  split_ifs <;> omega

lemma narrow_step (hy : x<y) (gy : y=x+1) : v.r+v.s=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := road_step h hy
  have a := ends h hy
  have b := h.arms
  have p := h.roads
  subst y
  rw [dot_eq,mul_one] at g
  by_cases n : 2<x+c
  · have z := h.level (f := focus (x+1) (2*x+c+d+1)) (miss _ _ _ (by omega))
    rw [one_step v hx hc hd n a b p] at z
    omega
  have ex : x=1 := by omega
  have ec : c=1 := by omega
  have cl := h.empty ec
  subst x c
  by_cases d1 : d=1
  · subst d
    have r := h.level (f := dot 3) (by decide)
    norm_num [rowThree,cuts,pairs,small,splitTerm,tri,dot,A,B,Z,M,O,R0] at r
    omega
  by_cases d2 : d=2
  · subst d
    have r := h.plot (dot 3)
    norm_num [sym,dot,Hc,Kd,elbow,centerSide] at r
    omega
  have r := h.pins (dot d)
  simp (disch := omega) only [dot_eq,dot_ne,mul_zero,mul_one,zero_add,Kd] at r
  omega

lemma road (hy : x<y) : v.r+v.s=0 := by
  by_cases n : y=x+1
  · exact narrow_step h hy n
  rw [road_step h hy,dot_ne n,mul_zero]

lemma core (hy : x<y) (f : ℕ → ℤ) :
    let g := sym (x+x+c+d+y) f
    v.e*g y - (v.e+v.s)*g (y+1) + elbow v*g (d+y) +
      centerSide v*g (x+x+c) = 0 := by
  have q := ends h hy
  have p := road h hy
  have r := h.roads
  have a : A v+B v=0 := by unfold A B; omega
  have g := h.shift f
  dsimp only at g ⊢
  unfold Z at g
  linear_combination g - sym (x+x+c+d+y) f x * q +
    sym (x+x+c+d+y) f (x+1) * a

lemma localize (hy : x<y) (f : ℕ → ℤ) :
    (v.e+v.s)*f y + Hc v*f c + Kd v*f d = 0 := by
  have q := ends h hy
  have p := road h hy
  have r := h.roads
  have a : A v+B v=0 := by unfold A B; omega
  have b := h.pins f
  unfold Z at b
  linear_combination b - f x*a

lemma reduced (hy : x<y) :
    v.b= -v.a ∧ v.e= -v.c-v.d ∧ v.p= -v.q ∧ v.r= -v.s := by
  have := h.arms
  have := h.roads
  have := ends h hy
  have := road h hy
  omega

set_option maxHeartbeats 2000000 in
lemma sameIndex (hy : x<y) (i : x+x+c=y) : v.s=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  obtain ⟨bb,be,bp,br⟩ := reduced h hy
  have p := core h hy (dot y)
  dsimp only at p
  simp (disch := omega) only [i,disjoint,only_fwd,dot_eq,mul_zero,mul_one,sub_zero,add_zero,
    centerSide] at p
  have y0 : v.d=0 := by omega
  have t := localize h hy (dot y)
  simp (disch := omega) only [dot_eq,dot_ne,mul_zero,mul_one,add_zero,Kd,y0,br,
    zero_add,neg_add_cancel,zero_mul] at t
  have z : v.c=v.s := by omega
  by_cases one : c=1
  · have := h.empty one
    omega
  have a := h.cost
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,ite_eq_right (show c-1≠0 by omega),sub_zero,growth,Nat.cast_add,
    Nat.cast_one,Int.natCast_sub,← i,bb,be,bp,br,z,y0,zero_add] at a
  have f : 2*(x:ℤ)*((x:ℤ)+1)*((d:ℤ)+1)*v.s=0 := by
    split_ifs at a <;> linear_combination a
  exact (mul_eq_zero.mp f).resolve_left (ne_of_gt (by positivity))

set_option maxHeartbeats 2200000 in
lemma later (hy : x<y) (i : x+x+c+1=y) : v.s=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  obtain ⟨bb,be,bp,br⟩ := reduced h hy
  have p := core h hy (dot (x+x+c))
  dsimp only at p
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,mul_zero,mul_one,sub_zero,
    zero_add,centerSide] at p
  have y0 : v.c=0 := by omega
  have t := localize h hy (dot c)
  simp (disch := omega) only [dot_eq,dot_ne,mul_zero,mul_one,Hc,Kd,y0,br,zero_add] at t
  by_cases n : d=c
  swap
  · rw [dot_ne n,mul_zero] at t
    omega
  rw [n,dot_eq,mul_one] at t
  have z : v.d=v.s := by omega
  have a := h.cost
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,growth,Nat.cast_add,Nat.cast_one,Int.natCast_sub,← i,n,bb,be,bp,br,
    z,y0,zero_add] at a
  by_cases one : c=1
  · simp only [one,ite_true,Nat.sub_self,Nat.cast_one] at a
    have f : 2*(x:ℤ)*((x:ℤ)+1)*v.s=0 := by linear_combination a
    exact (mul_eq_zero.mp f).resolve_left (ne_of_gt (by positivity))
  simp only [ite_eq_right one,ite_eq_right (show c-1≠0 by omega),sub_zero] at a
  have f : 2*((x:ℤ)+1)*(((x:ℤ)+1)*c+2*x)*v.s=0 := by linear_combination a
  exact (mul_eq_zero.mp f).resolve_left (ne_of_gt (by positivity))

set_option maxHeartbeats 2000000 in
lemma earlier (hy : x<y) (i : x+x+c=y+1) (hcy : d=y)
    (e : v.e=0) (g : v.d= -v.s) : v.s=0 := by
  have hx := h.ha
  have hc := h.hc
  obtain ⟨bb,be,bp,br⟩ := reduced h hy
  have z : v.c=v.s := by omega
  by_cases one : c=1
  · have := h.empty one
    omega
  have j : y=x+x+c-1 := by omega
  have a := h.cost
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,ite_eq_right (show x+x+c-1≠1 by omega),
    ite_eq_right (show c-1≠0 by omega),sub_zero,growth,Nat.cast_add,
    Nat.cast_one,Int.natCast_sub,hcy,j,bb,e,bp,br,z,g] at a
  have f : 2*((x:ℤ)*((x:ℤ)+1)-1)*((x:ℤ)+x+c-1)*v.s=0 := by linear_combination a
  have h1 : 0 < (x:ℤ)*((x:ℤ)+1)-1 := by
    have g : 1 ≤ (x:ℤ) := by omega
    nlinarith
  have h2 : 0 < (x:ℤ)+x+c-1 := by omega
  exact (mul_eq_zero.mp f).resolve_left (ne_of_gt (by positivity))

lemma alternative (hy : x<y) (s : v.s≠0) : c=y ∧ d=1 ∧ v.e=0 ∧ v.d=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  obtain ⟨_,_,_,br⟩ := reduced h hy
  have a : x+x+c≠y := fun i => s (sameIndex h hy i)
  have b : x+x+c+1≠y := fun i => s (later h hy i)
  have q := core h hy (dot y)
  dsimp only at q
  rw [disjoint (by omega : d+y≠y) (by omega),disjoint a (by omega),
    mul_zero,mul_zero,add_zero,add_zero] at q
  have e : v.e=0 := by
    by_cases j : x+x+c+d=y
    · simp only [sym,dot_eq] at q
      rw [dot_ne (by omega : x+x+c+d+y+1-y≠y),dot_ne (by omega : y+1≠y),
        show x+x+c+d+y+1-(y+1)=y by omega,dot_eq] at q
      omega
    rw [disjoint (by omega : y+1≠y) (by omega),mul_zero,sub_zero] at q
    exact (mul_eq_zero.mp q).resolve_right (ne_of_gt (self_pos _ _))
  by_cases cy : c=y
  · have k := core h hy (dot (y+1))
    dsimp only at k
    have g : d=1 := by
      by_contra l
      simp (disch := omega) only [e,disjoint,only_fwd,dot_eq,mul_zero,mul_one,
        zero_add,add_zero] at k
      omega
    have i := localize h hy (dot d)
    simp (disch := omega) only [dot_eq,dot_ne,mul_zero,mul_one,zero_add,Kd] at i
    exact ⟨cy,g,e,by omega⟩
  have k := localize h hy (dot y)
  rw [dot_eq,dot_ne cy,mul_one,mul_zero,add_zero,e,zero_add] at k
  have j : d=y := by
    by_contra n
    rw [dot_ne n,mul_zero,add_zero] at k
    contradiction
  rw [j,dot_eq,mul_one,Kd] at k
  have g : v.d= -v.s := by omega
  by_cases i : x+x+c=y+1
  · exact False.elim (s (earlier h hy i j e g))
  have l := core h hy (dot (x+x+c))
  dsimp only at l
  have u : elbow v=0 := by unfold elbow; omega
  have z : centerSide v=v.s := by unfold centerSide; omega
  rw [e,u,z,disjoint (Ne.symm i) (by omega),mul_zero,zero_mul,zero_mul,sub_zero,add_zero,zero_add] at l
  exact False.elim (s ((mul_eq_zero.mp l).resolve_right (ne_of_gt (self_pos _ _))))

end Short

theorem short_heavy {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) (e : x.A.w<x.E.w) :
    x.r=y.r ∧ x.s=y.s ∧ x.p+x.q=y.p+y.q := by
  have h := constraints t w
  rw [b] at h
  have r := Short.road h e
  have j := h.roads
  have s : (change x y).s=0 := by
    by_contra i
    obtain ⟨c,d,g,u⟩ := Short.alternative h e i
    have a := x.A.pos
    have k := interval t w d (by omega) u
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    unfold Z at k
    omega
  simp only [change] at r j s
  omega

end Fork

end LeafSplit.Atlas.Gleam
end
