import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part40

/- GleamMixed -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Mixed
variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x y c d x v)

include h

lemma pair (hy : x<y ∨ (v.b=0 ∧ v.q=0)) : v.a= -v.e := by
  have a := h.ha
  have b := h.hb
  have e := h.hc
  have f := h.hd
  have p := h.shift (dot x)
  dsimp only at p
  rcases hy with hy|hy
  · simp (disch := omega) only [disjoint,only_fwd,dot_eq,mul_one,
      mul_zero,sub_zero,add_zero] at p
    omega
  simp (disch := omega) only [B,hy.1,hy.2,disjoint,only_fwd,dot_eq,mul_one,
    mul_zero,zero_mul,sub_zero,add_zero] at p
  omega

variable (a : v.a= -v.e)

include a

lemma pins (f : ℕ → ℤ) :
    B v*f y - (v.r+v.q)*f x + Hc v*f c + Kd v*f d = 0 := by
  have t := h.pins f
  unfold A Z at t
  rw [a] at t
  linear_combination t - f x*h.roads

lemma shift (f : ℕ → ℤ) :
    let g := sym (x+y+c+d+x) f
    v.b*g y - B v*g (y+1) + (v.r+v.q)*g (x+1) + elbow v*g (d+x) +
      centerSide v*g (x+y+c) = 0 := by
  have t := h.shift f
  dsimp only at t ⊢
  unfold A Z at t
  rw [a] at t
  linear_combination t + sym (x+y+c+d+x) f (x+1)*h.roads

lemma bank : v.d= -v.b-v.c ∧ v.p= -v.q-v.r-v.s := by
  have := h.arms
  have := h.roads
  omega

namespace Fixed
variable (b : v.b=0) (q : v.q=0)
include b q

lemma localized (f : ℕ → ℤ) :
    Hc v*f c + Kd v*f d = v.r*f x := by
  have t := pins h a f
  simp only [B,b,q,add_zero,zero_mul,zero_sub] at t
  linear_combination t

lemma core (f : ℕ → ℤ) :
    let g := sym (x+y+c+d+x) f
    v.r*g (x+1) + elbow v*g (d+x) + centerSide v*g (x+y+c) = 0 := by
  have t := shift h a f
  dsimp only at t ⊢
  simpa only [B,b,q,add_zero,zero_mul,sub_zero,zero_add] using t

lemma other (hd : d≠y+c) : centerSide v=0 := by
  have hx := h.ha
  have hy := h.hb
  have hc := h.hc
  have hp := h.hd
  have p := core h a b q (dot (x+y+c))
  dsimp only at p
  rw [disjoint (by omega : x+1≠x+y+c) (by omega),
    disjoint (by omega : d+x≠x+y+c) (by omega),mul_zero,mul_zero,zero_add,zero_add] at p
  exact (mul_eq_zero.mp p).resolve_right (ne_of_gt (self_pos _ _))

lemma middle (hd : 2 ≤ d) : v.r=0 := by
  have hx := h.ha
  have hy := h.hb
  have hc := h.hc
  have p := core h a b q (dot (x+1))
  dsimp only at p
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,
    mul_zero,mul_one,add_zero] at p
  exact p

set_option maxHeartbeats 2000000 in
lemma slope (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ((d:ℤ)-c-y)*((2*(x:ℤ)+1)*v.c+((x:ℤ)^2-1)*v.s) +
      ((2-(y:ℤ))*((d:ℤ)-c)-3*y)*elbow v = 0 := by
  have p := h.cost
  have r := middle h a b q hd
  have hx := h.ha
  have hy := h.hb
  obtain ⟨bd,bp⟩ := bank h a
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,ite_eq_right (show d≠1 by omega),ite_eq_right (show c-1≠0 by omega),
    sub_zero,growth,Nat.cast_add,Nat.cast_one,Int.natCast_sub,a,bd,bp,b,q,r] at p
  unfold elbow
  rw [bd,b]
  linear_combination p

set_option maxHeartbeats 2600000 in
lemma incline (hd : d=1) :
    ((x:ℤ)+1)*((x:ℤ)+1-c-y)*v.c - ((x:ℤ)^2-1)*((y:ℤ)+c-1)*(v.r+v.s) = 0 := by
  have p := h.cost
  have hx := h.ha
  have hy := h.hb
  have hc := h.hc
  obtain ⟨bd,bp⟩ := bank h a
  have u := other h a b q (by omega)
  unfold centerSide at u
  have be : v.e = v.c-v.r-v.s := by omega
  subst d
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,growth,ite_true,Nat.cast_add,Nat.cast_one,Int.natCast_sub,a,bd,bp,b,q,be] at p
  by_cases g : c=1
  · have z := h.empty g
    simp only [g,z,Nat.sub_self,ite_true,Nat.cast_one] at p ⊢
    linear_combination p
  rw [ite_eq_right (show c-1≠0 by omega)] at p
  linear_combination p

omit q in
lemma highCenter (hc : 3 ≤ c) (hd : 2 ≤ d) (hn : d≠c-1) : v.c=0 := by
  have z := h.large hc hd (c-1)
  simp only [rowMass,ite_true,ite_eq_right hn,a,b,ite_self] at z
  split_ifs at z <;> omega

lemma separate (hd : 2 ≤ d) (dn : c≠d) : v.s=0 := by
  have hx := h.ha
  have hy := h.hb
  have hc := h.hc
  have rm := middle h a b q hd
  have i := localized h a b q (dot c)
  rw [dot_eq,dot_ne (Ne.symm dn),mul_one,mul_zero,add_zero,rm,zero_mul,Hc] at i
  by_cases one : c=1
  · have := h.empty one
    omega
  have p := slope h a b q (by omega) hd
  by_cases tie : d=y+c
  · have g : (d:ℤ)-c-y=0 := by omega
    rw [g,zero_mul,zero_add] at p
    have g := (mul_eq_zero.mp p).resolve_left (by
      rw [show (d:ℤ)-c=y by omega]
      have i : 0 < (y:ℤ) := by omega
      nlinarith)
    unfold elbow at g
    have t := bank h a
    have z : v.e=0 := by omega
    by_cases two : c=2
    · have j := h.narrow two hd
      rw [twice_clear d _ (by omega)] at j
      unfold twice at j
      split_ifs at j <;> omega
    have := highCenter h a b (by omega) hd (by omega)
    omega
  have e := other h a b q tie
  unfold centerSide at e
  have z : elbow v=0 := by unfold elbow; omega
  rw [z,mul_zero,add_zero] at p
  have g := (mul_eq_zero.mp p).resolve_left (by omega)
  have j : (x:ℤ)*((x:ℤ)+2)*v.s=0 := by
    rw [show v.c=v.s by omega] at g
    linear_combination g
  exact (mul_eq_zero.mp j).resolve_left (ne_of_gt (by positivity))

lemma tied (hd : 2 ≤ d) (dn : c=d) (hx : 2≤x) : v.s=0 := by
  have hy := h.hb
  have p := slope h a b q (by omega) hd
  have r := middle h a b q hd
  have e := other h a b q (by omega)
  have u := bank h a
  unfold centerSide at e
  have t : elbow v=0 := by unfold elbow; omega
  rw [t,dn,mul_zero,add_zero] at p
  have j := (mul_eq_zero.mp p).resolve_left (by omega)
  have x0 : 0 < (x:ℤ)^2-1 := by
    have g : 2 ≤ (x:ℤ) := by omega
    nlinarith
  have g : v.c = 0 := by
    by_cases two : c = 2
    · have i := h.narrow two hd
      rw [show d=2 by omega,twice_clear (x+1) _ (by omega),
        twice_clear (x+1) _ (by omega)] at i
      simp only [twice,ite_true,b,ite_self] at i
      have y : v.s=2*v.c := by omega
      have k : ((2*(x:ℤ)+1)+2*((x:ℤ)^2-1))*v.c=0 := by
        rw [y] at j
        linear_combination j
      exact (mul_eq_zero.mp k).resolve_left (ne_of_gt (by positivity))
    exact highCenter h a b (by omega) hd (by omega)
  rw [g,mul_zero,zero_add] at j
  exact (mul_eq_zero.mp j).resolve_left (ne_of_gt x0)

lemma unit (hd : d=1) : v.d=0 ∧ v.c=0 ∧ A v=0 ∧ (x=1 ∨ v.r+v.s=0) := by
  have hx := h.ha
  have hy := h.hb
  have hc := h.hc
  have u := bank h a
  have t := incline h a b q hd
  have e := other h a b q (by omega)
  unfold centerSide at e
  have z : v.c=0 ∧ (x=1 ∨ v.r+v.s=0) := by
    by_cases one : c=1
    · have z := h.empty one
      by_cases ax : x=1
      · exact ⟨z,Or.inl ax⟩
      rw [z,mul_zero,zero_sub,neg_eq_zero] at t
      have i : 2 ≤ (x:ℤ) := by omega
      have g : 0 < (x:ℤ)^2-1 := by nlinarith
      exact ⟨z,Or.inr ((mul_eq_zero.mp t).resolve_left (mul_ne_zero (ne_of_gt g)
        (by omega)))⟩
    by_cases ax : x=1
    · rw [ax] at t
      norm_num at t
      have j := t.resolve_left (by omega)
      exact ⟨j,Or.inl ax⟩
    have j := localized h a b q (dot d)
    simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,zero_add] at j
    unfold Kd at j
    have r : v.r+v.s=v.c := by omega
    have z : (x:ℤ)*((x:ℤ)+1)*((y:ℤ)+c-2)*v.c=0 := by
      rw [r] at t
      linear_combination -t
    have m : 0 < (y:ℤ)+c-2 := by omega
    have k := (mul_eq_zero.mp z).resolve_left (ne_of_gt (by positivity))
    exact ⟨k,Or.inr (by omega)⟩
  unfold A
  omega


end Fixed

omit h a in
theorem solve {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (i : x.E.w=x.A.w) (j : x.B.w≠x.A.w) (b : (change x y).b=0) (q : (change x y).q=0) :
    Joint x y ∨ (x.A.w=1 ∧ x.C.w=x.D.w ∧ x.q=y.q ∧ x.r=y.r ∧ x.p+x.s=y.p+y.s) := by
  have h := constraints t w
  rw [i] at h
  have a := pair h (Or.inr ⟨b,q⟩)
  have g := h.roads
  have hx := h.ha
  have hy := h.hb
  have hd := h.hd
  have hc := h.hc
  suffices z : (change x y).r=0 ∧
      ((change x y).s=0 ∨ (x.A.w=1 ∧ x.C.w=x.D.w)) by
    simp only [change] at g z q
    rcases z.2 with m|m
    · exact Or.inl ⟨by omega,by omega,by omega,by omega⟩
    exact Or.inr ⟨m.1,m.2,by omega,by omega,by omega⟩
  by_cases u : x.D.w=1
  · obtain ⟨dd,_,gg,rr⟩ := Fixed.unit h a b q u
    have il := interval t w u (by omega) dd (fun _ => by omega) (fun _ => gg)
      (fun _ => b) (fun _ => by omega)
    unfold Z at il
    unfold A at gg
    have rm : (change x y).r=0 := by omega
    refine ⟨rm,?_⟩
    rcases rr with m|m
    swap
    · exact Or.inl (by omega)
    by_cases v : x.C.w=x.D.w
    · exact Or.inr ⟨m,v⟩
    have z := Fixed.localized h a b q (dot x.D.w)
    rw [dot_eq,dot_ne v,mul_one,mul_zero,zero_add,rm,zero_mul,Kd] at z
    omega
  refine ⟨Fixed.middle h a b q (by omega),?_⟩
  by_cases m : x.C.w=x.D.w
  · by_cases n : x.A.w=1
    · exact Or.inr ⟨n,m⟩
    exact Or.inl (Fixed.tied h a b q (by omega) m (by omega))
  exact Or.inl (Fixed.separate h a b q (by omega) m)

omit h a in
theorem light {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (i : x.E.w=x.A.w) (j : x.B.w<x.A.w) : Joint x y := by
  obtain ⟨q,b⟩ := minimumB t w j (by omega)
  have r := solve t w i j.ne (by simp [change,b]) (by simp [change,q])
  have := x.B.pos
  exact r.resolve_right (by omega)

end Fork.Mixed

end LeafSplit.Atlas.Gleam
end
