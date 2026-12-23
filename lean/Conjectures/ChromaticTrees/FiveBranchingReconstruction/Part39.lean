import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part38
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part11

/- GleamShorter -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
section
open PowerSeries Beacon Jet Layers Patch
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

theorem minimumA (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.A.w<x.B.w) (b : x.A.w<x.E.w) : x.p=y.p ∧ x.A=y.A := by
  have c := w.a
  have d := w.b
  have e := w.e
  have r := congrArg (PowerSeries.coeff x.A.w) (series (u:=pin ℚ) t pin_free pin_ne)
  rw [fork_light _ le_rfl a.le b.le,fork_light _ c.le (by omega) (by omega),
    assign_eq,assign_ne a.ne.symm,assign_ne b.ne.symm,
    assign_ne (show y.B.w≠x.A.w by omega),assign_ne (show y.E.w≠x.A.w by omega),
    c,assign_eq] at r
  simp only [add_zero] at r
  have z := lead_injective x.hp y.hp (add_left_cancel r)
  exact ⟨z.1,Site.eq c z.2⟩

theorem minimumB (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.B.w<x.A.w) (b : x.B.w<x.E.w) : x.q=y.q ∧ x.B=y.B := by
  have c := w.b
  have d := w.a
  have e := w.e
  have r := congrArg (PowerSeries.coeff x.B.w) (series (u:=pin ℚ) t pin_free pin_ne)
  rw [fork_light _ a.le le_rfl b.le,fork_light _ (by omega) c.le (by omega),
    assign_eq,assign_ne a.ne.symm,assign_ne b.ne.symm,
    assign_ne (show y.A.w≠x.B.w by omega),assign_ne (show y.E.w≠x.B.w by omega),
    c,assign_eq] at r
  simp only [add_zero] at r
  have z := lead_injective x.hq y.hq (add_left_cancel r)
  exact ⟨z.1,Site.eq c z.2⟩

theorem minimumE (t : Contest G H .fork .fork x y) (w : Weights x y)
    (a : x.E.w<x.A.w) (b : x.E.w<x.B.w) : x.s=y.s ∧ x.E=y.E := by
  have c := w.e
  have d := w.a
  have e := w.b
  have r := congrArg (PowerSeries.coeff x.E.w) (series (u:=pin ℚ) t pin_free pin_ne)
  rw [fork_light _ a.le b.le le_rfl,fork_light _ (by omega) (by omega) c.le,
    assign_eq,assign_ne a.ne.symm,assign_ne b.ne.symm,
    assign_ne (show y.A.w≠x.E.w by omega),assign_ne (show y.B.w≠x.E.w by omega),
    c,assign_eq] at r
  simp only [add_zero] at r
  have z := lead_injective x.hs y.hs (add_left_cancel r)
  exact ⟨z.1,Site.eq c z.2⟩

end

namespace Light
variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x x c d y v) (hy : y<x) (e : v.e=0) (s : v.s=0)

include h hy e s

lemma step : v.a+v.b = -v.d*dot x (d+y) + (v.d+v.r)*dot x (d+y+1) := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := h.shift (dot x)
  dsimp only at g
  simp (disch := omega) only [e,s,elbow,centerSide,Z,zero_mul,add_zero,sub_zero,
    only_fwd,dot_eq,mul_one,dot_ne,mul_zero] at g
  rw [sym,dot_ne (show x+x+c≠x by omega),zero_add,
    show x+x+c+d+y+1-(x+x+c)=d+y+1 by omega] at g
  linear_combination g

lemma next_step : v.a+v.b-v.r =
    v.d*dot (x+1) (d+y) - (v.d+v.r)*dot (x+1) (d+y+1) := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := h.shift (dot (x+1))
  dsimp only at g
  simp (disch := omega) only [e,s,elbow,centerSide,Z,add_zero,sub_zero,
    only_fwd,dot_eq,mul_one,dot_ne,mul_zero,zero_sub,A,B] at g
  rw [sym,dot_ne (show x+x+c≠x+1 by omega),zero_add,
    show x+x+c+d+y+1-(x+x+c)=d+y+1 by omega] at g
  linear_combination -g - h.roads + s

omit hy in
lemma pins (f : ℕ → ℤ) :
    (v.a+v.b-v.r)*f x + v.c*f c + (v.d+v.r)*f d = 0 := by
  have g := h.pins f
  simp only [A,B,Z,Hc,Kd,e,s,zero_mul,add_zero,sub_zero] at g
  linear_combination g - f x*h.roads + f x*s


set_option maxHeartbeats 1800000 in
lemma later (i : d+y=x+1) : v.r=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have z := h.he
  have a := step h hy e s
  have b := next_step h hy e s
  simp (disch := omega) only [i,dot_eq,dot_ne,mul_zero,mul_one,sub_zero,add_zero] at a b
  have w := h.arms
  have f := h.roads
  have aa : v.b= -v.a := by omega
  have ab : v.q= -v.p-v.r := by omega
  have ac : v.c=v.r := by omega
  have ad : v.d= -v.r := by omega
  have j := pins h e s (dot c)
  by_cases g : c=x
  swap
  · rw [dot_eq,dot_ne (Ne.symm g),mul_zero,mul_one,ad,neg_add_cancel,zero_mul] at j
    omega
  subst c
  have D : d=x+1-y := by omega
  have p := h.cost
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,e,s,aa,ab,ac,ad,ite_eq_right (show x+1-y≠1 by omega),
    ite_eq_right (show x-1≠0 by omega),sub_zero,D,growth,Nat.cast_add,Nat.cast_one,
    Int.natCast_sub] at p
  have u : -(x:ℤ)*((x:ℤ)+2*y+2*y^2-2)*v.r=0 := by linear_combination p
  have l : 0 < (x:ℤ)+2*y+2*y^2-2 := by
    have : 1 ≤ (y:ℤ) := by omega
    nlinarith
  exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero (by omega) (ne_of_gt l))

set_option maxHeartbeats 2600000 in
lemma same (i : d+y=x) : v.r=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have z := h.he
  have a := step h hy e s
  simp (disch := omega) only [i,dot_eq,dot_ne,mul_zero,mul_one,add_zero] at a
  have w := h.arms
  have f := h.roads
  have ac : v.c=0 := by omega
  have j := pins h e s (dot x)
  rw [ac,zero_mul,dot_eq,dot_ne (show d≠x by omega),mul_zero,mul_one] at j
  have aa : v.b=v.r-v.a := by omega
  have ab : v.q= -v.p-v.r := by omega
  have ad : v.d= -v.r := by omega
  have p := h.cost
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,e,s,aa,ab,ac,ad,growth,Nat.cast_add,Nat.cast_one,
    Int.natCast_sub,← i] at p
  by_cases d1 : d=1
  · have u : -(y:ℤ)^2*((c:ℤ)+1+y)*v.r=0 := by
      simp only [d1,ite_true,Nat.cast_one] at p
      split_ifs at p <;> linear_combination p
    exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero (neg_ne_zero.mpr (by positivity))
      (by positivity))
  have u : -(y:ℤ)*((y:ℤ)+1)*((d:ℤ)+y+c+1)*v.r=0 := by
    simp only [ite_eq_right d1] at p
    split_ifs at p <;> linear_combination p
  exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero (mul_ne_zero (by omega)
    (by positivity)) (by positivity))

set_option maxHeartbeats 1800000 in
lemma earlier (i : d+y+1=x) : v.r=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have z := h.he
  have a := step h hy e s
  have b := next_step h hy e s
  simp (disch := omega) only [i,dot_ne,dot_eq,mul_zero,mul_one,sub_zero,zero_add] at a b
  have w := h.arms
  have f := h.roads
  have g : v.a+v.b+v.c=0 := by omega
  have p := h.level (f := focus x (2*x+c)) (miss _ _ _ (by omega))
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,g,e,
    hit,miss,Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one] at p
  split_ifs at p <;> omega

lemma road : v.r=0 := by
  by_cases i : d+y=x+1
  · exact later h hy e s i
  by_cases j : d+y=x
  · exact same h hy e s j
  by_cases k : d+y+1=x
  · exact earlier h hy e s k
  have a := step h hy e s
  have b := next_step h hy e s
  simp (disch := omega) only [dot_ne,mul_zero,sub_zero,add_zero] at a b
  omega

end Light

theorem short_light {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) (e : x.E.w<x.A.w) :
    x.r=y.r ∧ x.s=y.s ∧ x.p+x.q=y.p+y.q := by
  obtain ⟨s,eq⟩ := minimumE t w e (by omega)
  have h := constraints t w
  rw [b] at h
  have r := Light.road h e (by simp [change,eq]) (by simp [change,s])
  have j := h.roads
  simp only [change] at r j
  omega

theorem short {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) (e : x.E.w≠x.A.w) :
    x.r=y.r ∧ x.s=y.s ∧ x.p+x.q=y.p+y.q := by
  rcases lt_or_gt_of_ne e with p|p
  · exact short_light t w b p
  exact short_heavy t w b p
end Fork

end LeafSplit.Atlas.Gleam
end
