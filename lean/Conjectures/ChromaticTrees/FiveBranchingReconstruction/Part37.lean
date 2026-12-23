import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part36

/- GleamUniform -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork

def dot (k i : ℕ) : ℤ := if i=k then 1 else 0
lemma dot_eq (i : ℕ) : dot i i = 1 := ite_eq_left rfl
lemma dot_ne {i j : ℕ} (h : i≠j) : dot j i = 0 := ite_eq_right h
lemma only_fwd {W i j : ℕ} (h : W+1-i≠j) :
    sym W (dot j) i = dot j i := by rw [sym,dot_ne h,add_zero]
lemma disjoint {W i j : ℕ} (h : i≠j) (g : W+1-i≠j) :
    sym W (dot j) i = 0 := by rw [only_fwd g,dot_ne h]
lemma self_pos (W i : ℕ) : 0 < sym W (dot i) i := by
  rw [sym,dot_eq,dot]
  split <;> omega

/-- All indices are vertex weights. There are no gap variables or
packet variables apart from their nine signed differences. -/
structure Constraints (a b c d e : ℕ) (v : Flux) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  arms : v.a+v.b+v.c+v.d+v.e=0
  roads : v.p+v.q+v.r+v.s=0
  empty : c=1 → v.c=0
  pins : ∀ f : ℕ → ℤ, A v*f a + B v*f b + Z v*f e + Hc v*f c + Kd v*f d = 0
  plot : ∀ f : ℕ → ℤ, let g := sym (a+b+c+d+e) f
    v.a*g a + v.b*g b + v.e*g e + Hc v*g (c+1) + Kd v*g (d+1) +
      elbow v*g (d+e) + centerSide v*g (a+b+c) = 0
  level : ∀ {T : Type} [CommRing T] {f : ℕ → T}, f 1 = 0 →
    rowThree f (a+1) (b+1) (c-1) d (e+1) v = 0
  narrow : c=2 → 2 ≤ d → v.s +
    2*(twice (a+1) v.a + twice (b+1) v.b + twice d v.d) + 3*twice (e+1) v.e = 0
  large : 3 ≤ c → 2 ≤ d → ∀ j, rowMass (a+1) (b+1) (c-1) d (e+1) v j = 0

theorem constraints {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y) :
    Constraints x.A.w x.B.w x.C.w x.D.w x.E.w (change x y) := by
  have ec := t.row.mid.2.1
  have u : x.C.m = x.C.w-1 := by omega
  refine ⟨x.A.pos,x.B.pos,x.C.pos,x.D.pos,x.E.pos,(balance t).1,(balance t).2,
    fun h => center_null t w (by omega),?_,?_,?_,?_,?_⟩
  · intro f; exact incidence t w f
  · intro f; exact signed t w f
  · intro T m f h
    rw [← t.row.fst,← t.row.mid.1,← u,← t.row.mid.2.2,← t.row.last]
    exact three t w h
  · intro h k
    rw [← t.row.fst,← t.row.mid.1,← t.row.mid.2.2,← t.row.last]
    exact small_center t w (by omega) (by rwa [t.row.mid.2.2])
  · intro h k j
    rw [← t.row.fst,← t.row.mid.1,← u,← t.row.mid.2.2,← t.row.last]
    exact arm_rows t w (by omega) (by rwa [t.row.mid.2.2]) j

variable {a b c d e x : ℕ} {v : Flux}

theorem Constraints.cost (h : Constraints a b c d e v) :
    rowThree ramp (a+1) (b+1) (c-1) d (e+1) v = 0 :=
  h.level (by simp [ramp])

theorem Constraints.shift (h : Constraints a b c d e v) (f : ℕ → ℤ) :
    let g := sym (a+b+c+d+e) f
    v.a*g a + v.b*g b + v.e*g e - A v*g (a+1) - B v*g (b+1) - Z v*g (e+1) +
      elbow v*g (d+e) + centerSide v*g (a+b+c) = 0 := by
  dsimp only
  have p := h.plot f
  dsimp only at p
  linear_combination p - h.pins (fun i => sym (a+b+c+d+e) f (i+1))

namespace Equal

variable (h : Constraints x x c d x v)
include h

lemma ends : v.a+v.b+v.e=0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have g := h.shift (dot x)
  dsimp only at g
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,
    mul_zero,mul_one,sub_zero,add_zero] at g
  exact g

lemma inner : v.c+v.d=0 := by
  have := ends h
  have := h.arms
  omega

lemma localize (f : ℕ → ℤ) :
    Hc v*f c + Kd v*f d = v.r*f x := by
  have r : A v + B v + Z v = -v.r := by
    unfold A B Z
    have := ends h
    have := h.roads
    omega
  linear_combination h.pins f - f x*r

lemma core (f : ℕ → ℤ) :
    let g := sym (x+x+c+d+x) f
    v.r*g (x+1) + elbow v*g (d+x) + centerSide v*g (x+x+c) = 0 := by
  dsimp only
  have p := h.plot f
  dsimp only at p
  linear_combination p - sym (x+x+c+d+x) f x * ends h -
    localize h (fun i => sym (x+x+c+d+x) f (i+1))

lemma middle (hd : 2 ≤ d) : v.r=0 := by
  have hx := h.ha
  have hc := h.hc
  have p := core h (dot (x+1))
  dsimp only at p
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,
    mul_zero,mul_one,add_zero] at p
  exact p

lemma other (hd : d≠c+x) : centerSide v=0 := by
  have hx := h.ha
  have hc := h.hc
  have hp := h.hd
  have p := core h (dot (x+x+c))
  dsimp only at p
  rw [disjoint (by omega : x+1≠x+x+c) (by omega),
    disjoint (by omega : d+x≠x+x+c) (by omega),mul_zero,mul_zero,zero_add,zero_add] at p
  exact (mul_eq_zero.mp p).resolve_right (ne_of_gt (self_pos _ _))

lemma different (hd : c≠d) (hr : v.r=0) : Hc v=0 := by
  have p := localize h (dot c)
  rw [dot_eq,dot_ne (Ne.symm hd),mul_one,mul_zero,add_zero,hr,zero_mul] at p
  exact p

lemma bank :
    v.b = -v.a-v.e ∧ v.d = -v.c ∧ v.p = -v.q-v.r-v.s := by
  have := ends h
  have := inner h
  have := h.roads
  omega

set_option maxHeartbeats 1800000 in
lemma longSlope (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ((d:ℤ)-c-x)*((2*(x:ℤ)+1)*v.c+((x:ℤ)^2-1)*v.s) +
      ((2-(x:ℤ))*((d:ℤ)-c)-3*x)*elbow v = 0 := by
  have p := h.cost
  have br := middle h hd
  have hx := h.ha
  obtain ⟨bb,bd,bp⟩ := bank h
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,Kd,ite_eq_right (show d≠1 by omega),ite_eq_right (show c-1≠0 by omega),
    sub_zero,growth,Nat.cast_add,Nat.cast_one,Int.natCast_sub,bb,bd,bp,br] at p
  unfold elbow
  rw [bd]
  linear_combination p

set_option maxHeartbeats 2600000 in
lemma shortSlope (hd : d=1) :
    ((x:ℤ)+1)*((c:ℤ)-1)*v.c + ((x:ℤ)^2-1)*((x:ℤ)+c-1)*(v.r+v.s) = 0 := by
  have p := h.cost
  have hx := h.ha
  have hc := h.hc
  obtain ⟨bb,bd,bp⟩ := bank h
  have u := other h (by omega)
  unfold centerSide at u
  have be : v.e = v.c-v.r-v.s := by omega
  subst d
  simp (disch := omega) only [rowThree,cuts,pairs,small,split_ramp,tri_ramp,
    A,B,Z,R0,O,M,growth,ite_true,Nat.cast_add,Nat.cast_one,Int.natCast_sub,bb,bd,bp,be] at p
  by_cases g : c=1
  · have z := h.empty g
    simp only [g,z,Nat.sub_self,ite_true,Nat.cast_one] at p ⊢
    linear_combination -p
  rw [ite_eq_right (show c-1≠0 by omega)] at p
  linear_combination -p

lemma highCenter (hc : 3 ≤ c) (hd : 2 ≤ d) (hn : d≠c-1) : v.c=0 := by
  have z := h.large hc hd (c-1)
  have t := ends h
  by_cases hs : x+1=c-1
  · simp only [rowMass,ite_eq_left hs,ite_true,ite_eq_right hn] at z
    omega
  simp only [rowMass,ite_eq_right hs,ite_true,ite_eq_right hn] at z
  omega

lemma tied (hc : 2 ≤ c) (hd : c=d) :
    v.c=0 ∧ v.d=0 ∧ v.e= -v.s ∧ (x=1 ∨ v.s=0) := by
  have hx := h.ha
  have p := longSlope h hc (by omega)
  have r := middle h (by omega)
  have e := other h (by omega)
  have u := inner h
  unfold centerSide at e
  have a : elbow v=0 := by unfold elbow; omega
  rw [a,hd,mul_zero,add_zero] at p
  have b := (mul_eq_zero.mp p).resolve_left (by omega)
  by_cases one : x=1
  · rw [one] at b
    norm_num at b
    exact ⟨b,by omega,by omega,Or.inl one⟩
  have x0 : 0 < (x:ℤ)^2-1 := by
    have g : 2 ≤ (x:ℤ) := by omega
    nlinarith
  have g : v.c = 0 := by
    by_cases two : c = 2
    · have i := h.narrow two (by omega)
      rw [show d=2 by omega] at i
      simp only [twice,ite_true] at i
      have y : v.s=2*v.c := by omega
      have j : ((2*(x:ℤ)+1)+2*((x:ℤ)^2-1))*v.c=0 := by
        rw [y] at b
        linear_combination b
      exact (mul_eq_zero.mp j).resolve_left (ne_of_gt (by positivity))
    exact highCenter h (by omega) (by omega) (by omega)
  rw [g,mul_zero,zero_add] at b
  exact ⟨g,by omega,by omega,Or.inr ((mul_eq_zero.mp b).resolve_left (ne_of_gt x0))⟩

lemma separate (hd : 2 ≤ d) (dn : c≠d) : v.s=0 := by
  have hx := h.ha
  have hc := h.hc
  have rm := middle h hd
  have hc0 := different h dn rm
  unfold Hc at hc0
  by_cases one : c=1
  · have := h.empty one
    omega
  have p := longSlope h (by omega) hd
  by_cases tie : d=c+x
  · have g : (d:ℤ)-c-x=0 := by omega
    rw [g,zero_mul,zero_add] at p
    have b := (mul_eq_zero.mp p).resolve_left (by
      rw [show (d:ℤ)-c=x by omega]
      have i : 0 < (x:ℤ) := by omega
      nlinarith)
    unfold elbow at b
    have t := inner h
    have z : v.e=0 := by omega
    by_cases two : c=2
    · have i := h.narrow two hd
      rw [twice_clear d _ (by omega)] at i
      have e := ends h
      unfold twice at i
      split at i <;> omega
    have := highCenter h (by omega) hd (by omega)
    omega
  have e := other h tie
  unfold centerSide at e
  have z : elbow v=0 := by unfold elbow; omega
  rw [z,mul_zero,add_zero] at p
  have b := (mul_eq_zero.mp p).resolve_left (by omega)
  have g : (x:ℤ)*((x:ℤ)+2)*v.s=0 := by
    rw [show v.c=v.s by omega] at b
    linear_combination b
  exact (mul_eq_zero.mp g).resolve_left (ne_of_gt (by positivity))

/-- With a unit-weight elbow and nontrivalent terminals, the elbow gap
sum is fixed. Its two entries are fixed unless the center has the same
weight as the three terminals. -/
lemma unit_elbow (hd : d=1) (hx : 2 ≤ x) :
    v.r+v.s=0 ∧ v.c=0 ∧ v.d=0 ∧ v.e=0 ∧ (c=x ∨ v.r=0) := by
  have hc := h.hc
  have u := inner h
  have t := shortSlope h hd
  have e := other h (by omega)
  unfold centerSide at e
  by_cases one : c=1
  · have z := h.empty one
    rw [z,mul_zero,zero_add] at t
    have i : 2 ≤ (x:ℤ) := by omega
    have g : 0 < (x:ℤ)^2-1 := by nlinarith
    have s := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (ne_of_gt g) (by omega))
    have j := localize h (dot x)
    simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,zero_add] at j
    exact ⟨s,z,by omega,by omega,Or.inr (by omega)⟩
  have a := localize h (dot d)
  simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,zero_add] at a
  unfold Kd at a
  have r : v.r+v.s=v.c := by omega
  have z : (x:ℤ)*((x:ℤ)+1)*((x:ℤ)+c-2)*v.c=0 := by
    rw [r] at t
    linear_combination t
  have m : 0 < (x:ℤ)+c-2 := by omega
  have j := (mul_eq_zero.mp z).resolve_left (ne_of_gt (by positivity))
  refine ⟨by omega,j,by omega,by omega,?_⟩
  by_cases same : c=x
  · exact Or.inl same
  have k := localize h (dot x)
  simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,zero_add] at k
  exact Or.inr k.symm

lemma unit_long (hd : d=1) (hx : x=1) (hc : 2 ≤ c) :
    v.s=0 ∧ v.c=0 ∧ v.d=0 ∧ v.e= -v.r := by
  have i := localize h (dot c)
  simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,add_zero] at i
  unfold Hc at i
  have t := shortSlope h hd
  rw [hx] at t
  norm_num at t
  have z : v.c=0 := by omega
  have e := other h (by omega)
  unfold centerSide at e
  have u := inner h
  exact ⟨by omega,z,by omega,by omega⟩

def Residual (x c d : ℕ) (v : Flux) : Prop :=
  (v.r=0 ∧ v.s=0) ∨
  (d=1 ∧ c=x ∧ 2 ≤ x ∧ v.r+v.s=0 ∧ v.c=0 ∧ v.d=0 ∧ v.e=0) ∨
  (x=1 ∧ d=1 ∧ 2 ≤ c ∧ v.s=0 ∧ v.c=0 ∧ v.d=0 ∧ v.e= -v.r) ∨
  (x=1 ∧ c=d ∧ (d=1 ∨ (v.r=0 ∧ v.c=0 ∧ v.d=0 ∧ v.e= -v.s)))

theorem classify : Residual x c d v := by
  have a := h.ha
  have b := h.hd
  have m := h.hc
  by_cases hd : d=1
  · by_cases one : x=1
    · by_cases hc : c=1
      · exact Or.inr (Or.inr (Or.inr ⟨one,by omega,Or.inl hd⟩))
      exact Or.inr (Or.inr (Or.inl ⟨one,hd,by omega,unit_long h hd one (by omega)⟩))
    obtain ⟨s,u,w,e,t⟩ := unit_elbow h hd (by omega)
    rcases t with rfl | hr
    · exact Or.inr (Or.inl ⟨hd,rfl,by omega,s,u,w,e⟩)
    exact Or.inl ⟨hr,by omega⟩
  have hr := middle h (by omega)
  by_cases eq : c=d
  · obtain ⟨u,w,e,p⟩ := tied h (by omega) eq
    rcases p with one | hs
    · exact Or.inr (Or.inr (Or.inr ⟨one,eq,Or.inr ⟨hr,u,w,e⟩⟩))
    exact Or.inl ⟨hr,hs⟩
  exact Or.inl ⟨hr,separate h (by omega) eq⟩

end Equal

theorem all_equal {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
    (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) (e : x.E.w=x.A.w) :
    Equal.Residual x.A.w x.C.w x.D.w (change x y) := by
  have h := constraints t w
  rw [b,e] at h
  exact Equal.classify h

end Fork

end LeafSplit.Atlas.Gleam
end
