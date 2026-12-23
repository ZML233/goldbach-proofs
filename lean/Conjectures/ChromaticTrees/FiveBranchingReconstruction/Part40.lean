import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part39

/- GleamRange -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Range

/-- Allow all masses up to the lighter short terminal, together with the
opposite block of the middle cut. Its successor can be varied independently. -/
def strip (a h : ℕ) (s : ℤ) (i : ℕ) : ℤ :=
  if i=h+1 then s else if (2≤ i ∧ i≤a) ∨ i=h then 1 else 0

lemma on_strip (a h : ℕ) (s : ℤ) (i : ℕ)
    (c : i≠h+1 ∧ ((2≤ i ∧ i≤a) ∨ i=h)) : strip a h s i = 1 := by
  rw [strip,ite_eq_right c.1,ite_eq_left c.2]

lemma off_strip (a h : ℕ) (s : ℤ) (i : ℕ)
    (c : i≠h+1 ∧ (i<2 ∨ a< i) ∧ i≠h) : strip a h s i = 0 := by
  rw [strip,ite_eq_right c.1,ite_eq_right (by omega)]

lemma top_strip (a h : ℕ) (s : ℤ) (i : ℕ) (c : i=h+1) :
    strip a h s i = s := by rw [strip,ite_eq_left c]

variable {a b c d y : ℕ} {v : Flux}
variable (h : Constraints a b c d y v) (ab : a<b) (dy : d+y≤a)
  (e : v.e=0) (s : v.s=0)

include h ab dy e s

lemma bottom : v.a*dot (d+y) a + v.d = 0 := by
  have hc := h.hc
  have hd := h.hd
  have hy := h.he
  have p := h.shift (dot (d+y))
  dsimp only at p
  simp (disch := omega) only [e,s,elbow,Z,zero_mul,add_zero,sub_zero,disjoint,
    only_fwd,dot_eq,mul_one,mul_zero] at p
  exact p

set_option maxHeartbeats 2200000 in
lemma test (z : ℤ) :
    (if d=1 then v.r else v.d+v.r) - (if d=1 then 0 else v.d*z) = 0 := by
  have hc := h.hc
  have hd := h.hd
  have hy := h.he
  have p := h.arms
  have r := h.roads
  have p0 : v.a+v.b+v.c+v.d=0 := by omega
  have q0 : O v= -v.d := by unfold O; omega
  have t := bottom h ab dy e s
  let H := a+b+c+1
  have f : strip a H z (b+1+(c-1)+d+(y+1)) = dot (d+y) a := by
    dsimp only [H]
    by_cases j : d+y=a
    · rw [on_strip _ _ _ _ (by omega),j,dot_eq]
    rw [off_strip _ _ _ _ (by omega),dot_ne (Ne.symm j)]
  have j := h.level (f:=strip a H z) (off_strip _ _ _ _ (by unfold H; omega))
  dsimp only [H] at j f
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,e,s,Z,p0,q0,Kd,f,
    on_strip,off_strip,top_strip,Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one] at j
  by_cases i : d=1
  · simp (disch := omega) only [ite_eq_left i,off_strip,mul_zero,sub_zero] at j ⊢
    split_ifs at j <;> omega
  simp (disch := omega) only [ite_eq_right i,on_strip,mul_one] at j ⊢
  split_ifs at j <;> linear_combination j - t

lemma initial : v.a=0 ∧ v.d=0 ∧ v.r=0 := by
  have hd := h.hd
  have hy := h.he
  have m := test h ab dy e s 0
  have n := test h ab dy e s 1
  simp only [mul_zero,mul_one] at m n
  have p := h.shift (dot a)
  have hc := h.hc
  dsimp only at p
  simp (disch := omega) only [e,s,elbow,Z,zero_mul,add_zero,sub_zero,disjoint,
    only_fwd,dot_eq,mul_one,mul_zero,centerSide] at p
  suffices g : v.d=0 ∧ v.r=0 by
    rw [g.1,g.2] at p
    simp only [neg_zero,sub_zero,zero_mul,add_zero] at p
    exact ⟨p,g⟩
  by_cases i : d=1
  · have w := h.pins (dot d)
    simp (disch := omega) only [dot_ne,dot_eq,mul_zero,mul_one,Z,Kd,e,s,zero_mul,add_zero,zero_add] at w
    by_cases u : c=1
    · have z := h.empty u
      rw [Hc,z,s,sub_self,zero_mul] at w
      omega
    rw [dot_ne (show c≠d by omega),mul_zero] at w
    omega
  simp only [ite_eq_right i] at m n
  omega

set_option maxHeartbeats 1600000 in
lemma tilted (i : b=a+1) (u : c=a) : v.p=0 := by
  have hd := h.hd
  have hy := h.he
  obtain ⟨aa,dd,rr⟩ := initial h ab dy e s
  have m : M v=0 := by unfold M; omega
  have p := h.level (f:=dot (a+2)) (dot_ne (by omega))
  subst b c
  by_cases g : d+y=2
  · simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,
      dot_eq,dot_ne,show a-1+d+(y+1)=a+2 by omega,Int.cast_id,A,aa,m,
      mul_zero,zero_mul,add_zero,zero_add,mul_one,ite_eq_right (show a-1≠0 by omega),sub_zero] at p
    exact p
  have k : 2 < d+y := by omega
  let f := fun i => if i=a+2 ∨ i=a+d+y then (1:ℤ) else 0
  have j := h.level (f:=f) (ite_eq_right (by omega))
  have on_ : ∀ i, (i=a+2 ∨ i=a+d+y) → f i=1 := fun _ e => ite_eq_left e
  have off : ∀ i, (i≠a+2 ∧ i≠a+d+y) → f i=0 := fun _ e => ite_eq_right (by tauto)
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,
    on_,off,Int.cast_id,A,aa,m,Z,e,s,mul_zero,zero_mul,add_zero,zero_add,mul_one,
    ite_eq_right (show a-1≠0 by omega),sub_zero] at j
  exact j

lemma left : v.p=0 := by
  have hd := h.hd
  have hy := h.he
  have hc := h.hc
  obtain ⟨aa,dd,rr⟩ := initial h ab dy e s
  by_cases i : b=a+1
  · by_cases u : c=a
    · exact tilted h ab dy e s i u
    have j := h.pins (dot a)
    simp (disch := omega) only [A,aa,dot_ne,dot_eq,mul_zero,mul_one,zero_add,add_zero] at j
    exact j
  have p := h.shift (dot (a+1))
  dsimp only at p
  simp (disch := omega) only [e,s,dd,rr,aa,elbow,centerSide,Z,A,zero_add,neg_zero,zero_mul,add_zero,
    sub_zero,disjoint,only_fwd,dot_eq,mul_one,mul_zero,zero_sub] at p
  omega

theorem all : v.p=0 ∧ v.q=0 ∧ v.r=0 := by
  have g := left h ab dy e s
  have j := initial h ab dy e s
  have k := h.roads
  omega

end Fork.Range

end LeafSplit.Atlas.Gleam
end

/- GleamSeparate -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Beacon Jet Layers Patch
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

namespace Separate
variable (t : Contest G H .fork .fork x y) (w : Weights x y)

include t w

lemma scan {j : ℕ} (ab : j<x.A.w+x.B.w) (ae : j<x.A.w+x.E.w)
    (be : j<x.B.w+x.E.w) (de : j<x.D.w+x.E.w) :
    let F := fun z g => PowerSeries.coeff j (strike (pin ℚ) z g)
    F x.A x.p + F x.B x.q + F x.E x.s = F y.A y.p + F y.B y.q + F y.E y.s := by
  have a := w.a
  have b := w.b
  have d := w.d
  have e := w.e
  have p := congrArg (PowerSeries.coeff j) (series (u:=pin ℚ) t pin_free pin_ne)
  rw [fork_band _ ab ae be,fork_band _ (by omega) (by omega) (by omega),
    follow_at _ (show j≤x.E.w+x.D.w by omega),
    follow_at _ (show j≤y.E.w+y.D.w by omega),
    assign_ne (show x.E.w+x.D.w≠j by omega),assign_ne (show y.E.w+y.D.w≠j by omega),add_zero,add_zero] at p
  dsimp only
  linear_combination p

lemma last_long (ab : x.A.w<x.B.w) (be : x.B.w<x.E.w) : Joint x y := by
  have a := x.A.pos
  have b := x.B.pos
  have d := x.D.pos
  have e := x.E.pos
  have g := w.b
  have j := w.e
  obtain ⟨hp,ha⟩ := minimumA t w ab (by omega)
  have p := scan t w (j:=x.B.w) (by omega) (by omega) (by omega) (by omega)
  dsimp only at p
  rw [ha,hp,strike_at _ (s:=x.B) le_rfl,strike_at _ (s:=y.B) g.le,
    strike_at _ be.le,strike_at _ (s:=y.E) (by omega),assign_ne be.ne.symm,
    assign_ne (show y.E.w≠x.B.w by omega),assign_eq,g,assign_eq,add_zero,add_zero] at p
  obtain ⟨hq,b0⟩ := lead_injective x.hq y.hq (add_left_cancel p)
  have hb := Site.eq g b0
  have z := terminals pin_free (pin_ne (K:=ℚ)) t
  rw [ends,ends,ha,hp,hb,hq] at z
  have hs := (ticket_injective x.hs y.hs (add_left_cancel z)).1
  have u := t.span
  unfold Plan.span at u
  exact ⟨hp,hq,by omega,hs⟩

omit w in
lemma last_short (hp : x.p=y.p) (ha : x.A=y.A)
    (hs : x.s=y.s) (he : x.E=y.E) : Joint x y := by
  have z := terminals pin_free (pin_ne (K:=ℚ)) t
  rw [ends,ends,ha,hp,he,hs] at z
  have hq := (ticket_injective x.hq y.hq (add_left_cancel (add_right_cancel z))).1
  have u := t.span
  unfold Plan.span at u
  exact ⟨hp,hq,by omega,hs⟩

lemma next_long (ae : x.A.w<x.E.w) (eb : x.E.w<x.B.w) : Joint x y := by
  have a := x.A.pos
  have b := x.B.pos
  have d := x.D.pos
  have e := x.E.pos
  have g := w.b
  have j := w.e
  obtain ⟨hp,ha⟩ := minimumA t w (by omega) ae
  have p := scan t w (j:=x.E.w) (by omega) (by omega) (by omega) (by omega)
  dsimp only at p
  rw [ha,hp,strike_at _ (s:=x.E) le_rfl,strike_at _ (s:=y.E) j.le,
    strike_at _ eb.le,strike_at _ (s:=y.B) (by omega),assign_ne eb.ne.symm,
    assign_ne (show y.B.w≠x.E.w by omega),assign_eq,j,assign_eq,add_zero] at p
  obtain ⟨hs,e0⟩ := lead_injective x.hs y.hs (add_left_cancel p)
  exact last_short t hp ha hs (Site.eq j e0)

lemma first_long (ea : x.E.w<x.A.w) (ab : x.A.w<x.B.w) : Joint x y := by
  have a := x.A.pos
  have b := x.B.pos
  have e := x.E.pos
  have g := w.a
  have j := w.b
  obtain ⟨hs,he⟩ := minimumE t w ea (by omega)
  by_cases d : x.D.w+x.E.w≤x.A.w
  · have p := Range.all (constraints t w) ab d (by simp [change,he]) (by simp [change,hs])
    simp only [change] at p
    exact ⟨by omega,by omega,by omega,hs⟩
  have p := scan t w (j:=x.A.w) (by omega) (by omega) (by omega) (by omega)
  dsimp only at p
  rw [he,hs,strike_at _ (s:=x.A) le_rfl,strike_at _ (s:=y.A) g.le,
    strike_at _ ab.le,strike_at _ (s:=y.B) (by omega),assign_ne ab.ne.symm,
    assign_ne (show y.B.w≠x.A.w by omega),assign_eq,g,assign_eq,add_zero,add_zero] at p
  obtain ⟨hp,a0⟩ := lead_injective x.hp y.hp (add_right_cancel p)
  exact last_short t hp (Site.eq g a0) hs he

theorem ordered (ab : x.A.w<x.B.w) (ae : x.A.w≠x.E.w) (be : x.B.w≠x.E.w) :
    Joint x y := by
  rcases lt_or_gt_of_ne ae with a|a
  · rcases lt_or_gt_of_ne be with b|b
    · exact last_long t w ab b
    exact next_long t w a b
  exact first_long t w a ab

end Separate

theorem distinct (t : Contest G H .fork .fork x y) (w : Weights x y)
    (ab : x.A.w≠x.B.w) (ae : x.A.w≠x.E.w) (be : x.B.w≠x.E.w) : Joint x y := by
  rcases lt_or_gt_of_ne ab with g|g
  · exact Separate.ordered t w g ae be
  exact (Separate.ordered t.paired_swap w.swap g be ae).swap

end Fork

end LeafSplit.Atlas.Gleam
end
