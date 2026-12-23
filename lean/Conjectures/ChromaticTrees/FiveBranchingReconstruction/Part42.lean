import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part41

/- GleamLow -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Mixed
variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x y c d x v) (hy : x<y)

include h hy

lemma step :
    v.b*dot (x+1) y + (v.r+v.q) + elbow v*dot 1 d = 0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have r := shift h (pair h (Or.inl hy)) (dot (x+1))
  dsimp only at r
  simp (disch := omega) only [disjoint,only_fwd,dot_eq,mul_one,mul_zero,add_zero,sub_zero] at r
  have f : dot (x+1) (d+x) = dot 1 d := by unfold dot; split_ifs <;> omega
  rwa [f] at r

set_option maxHeartbeats 2100000 in
lemma second_step :
    v.b*dot (x+1) y + (elbow v + v.r)*dot 1 d - elbow v*dot 2 d = 0 := by
  have hx := h.ha
  have hc := h.hc
  have hd := h.hd
  have a := pair h (Or.inl hy)
  have b := h.arms
  have g := h.roads
  have u : v.b+v.c+v.d+R0 v=0 := by unfold R0; omega
  have z := h.level (f:=focus (x+1) (x+y+c+d)) (miss _ _ _ (by omega))
  have f : focus (x+1) (x+y+c+d) (x+1+(c-1)+d+(x+1)) = dot (x+1) y := by
    unfold focus dot
    split_ifs <;> omega
  have j : focus (x+1) (x+y+c+d) (x+1+(y+1)+(c-1)) = dot 1 d := by
    unfold focus dot
    split_ifs <;> omega
  have k : focus (x+1) (x+y+c+d) (x+1+(y+1)+(c-1)+1) = dot 2 d := by
    unfold focus dot
    split_ifs <;> omega
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,f,j,k,u,
    hit,miss,Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one] at z
  unfold elbow
  by_cases d1 : d=1
  · subst d
    norm_num [dot,focus,O] at z ⊢
    split_ifs at z ⊢ <;> omega
  by_cases d2 : d=2
  · subst d
    norm_num [dot,focus,O] at z ⊢
    split_ifs at z ⊢ <;> omega
  simp only [dot_ne d1,dot_ne d2,mul_zero,add_zero,sub_zero] at z ⊢
  norm_num [dot,focus] at z ⊢
  split_ifs at z ⊢ <;> omega

lemma unit_low (hd : d=1) :
    v.q=0 ∧ centerSide v=v.b*dot (x+1) y := by
  have a := step h hy
  have b := second_step h hy
  simp only [hd,dot_eq,dot_ne (by decide : (1:ℕ)≠2),mul_zero,mul_one,sub_zero] at a b
  unfold elbow at a b
  unfold centerSide
  omega

lemma long_low (hd : 2≤d) :
    v.r+v.q= -(v.b*dot (x+1) y) ∧ v.b*dot (x+1) y=elbow v*dot 2 d := by
  have a := step h hy
  have b := second_step h hy
  simp only [dot_ne (show d≠1 by omega),mul_zero,add_zero] at a b
  omega


omit h hy in
def paint (i j k m : ℕ) : ℤ := if m=i ∨ m=j ∨ m=k then 1 else 0
omit h hy in
lemma painted (i j k m : ℕ) (h : m=i ∨ m=j ∨ m=k) : paint i j k m = 1 := ite_eq_left h
omit h hy in
lemma erased (i j k m : ℕ) (h : m≠i ∧ m≠j ∧ m≠k) : paint i j k m = 0 :=
  ite_eq_right (by tauto)

set_option maxHeartbeats 1800000 in
lemma unit_near (hd : d=1) (hc : c=y) (ey : y=x+1) : v.b=0 := by
  have hx := h.ha
  have a := pair h (Or.inl hy)
  have z := h.arms
  have g := h.roads
  obtain ⟨q,e⟩ := unit_low h hy hd
  have p := pins h a (dot y)
  simp (disch := omega) only [hc,dot_eq,dot_ne,mul_one,mul_zero,add_zero,sub_zero,
    B,q,Hc] at p
  rw [ey,dot_eq,mul_one,centerSide] at e
  subst d c y
  have t := h.level (f:=paint (x+1) (x+3) (2*x+2)) (erased _ _ _ _ (by omega))
  by_cases u : x=1
  · subst x
    norm_num [paint,rowThree,cuts,pairs,small,splitTerm,tri,A,B,Z,R0,M,O] at t
    omega
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,
    painted,erased,Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one,
    ite_eq_right (show x+1-1≠0 by omega),sub_zero] at t
  unfold B M at t
  omega

lemma unit_high (hd : d=1) : v.b=0 ∧ v.q=0 := by
  obtain ⟨q,e⟩ := unit_low h hy hd
  refine ⟨?_,q⟩
  have hx := h.ha
  have a := pair h (Or.inl hy)
  by_cases hc : c=y
  swap
  · have p := pins h a (dot y)
    simp (disch := omega) only [dot_eq,dot_ne,mul_one,mul_zero,add_zero,sub_zero,
      B,q] at p
    exact p
  by_cases ey : y=x+1
  · exact unit_near h hy hd hc ey
  rw [dot_ne ey,mul_zero] at e
  have t := shift h a (dot y)
  dsimp only at t
  simp (disch := omega) only [e,zero_mul,disjoint,only_fwd,dot_eq,mul_one,mul_zero,add_zero,
    sub_zero] at t
  exact t

set_option maxHeartbeats 1600000 in
lemma double_near (hd : d=2) (ey : y=x+1) : v.b=0 := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have z := h.arms
  have g := h.roads
  obtain ⟨r,e⟩ := long_low h hy (by omega)
  simp only [hd,ey,dot_eq,mul_one] at r e
  have t := shift h a (dot (y+1))
  dsimp only at t
  simp (disch := omega) only [show d+x=y+1 by omega,disjoint,only_fwd,dot_eq,
    mul_one,mul_zero,add_zero,zero_sub,B] at t
  have q : v.q=0 := by omega
  have i := pins h a (dot x)
  have j := pins h a (dot y)
  simp (disch := omega) only [B,q,dot_eq,dot_ne,mul_one,mul_zero,zero_sub,add_zero,sub_zero] at i j
  by_cases n : x=1
  · by_cases m : c=x
    swap
    · rw [dot_ne m,dot_ne (show d≠x by omega),mul_zero,mul_zero] at i
      omega
    have s := h.empty (by omega)
    have u := h.cost
    subst c x y d
    norm_num [rowThree,cuts,pairs,small,splitTerm,tri,ramp,A,B,Z,R0,M,O,Kd] at u
    unfold elbow at e
    norm_num [Hc,Kd,dot] at i j
    omega
  by_cases m : c=y
  swap
  · rw [dot_ne m,dot_ne (show d≠y by omega),mul_zero,mul_zero] at j
    omega
  by_cases l : x=2
  swap
  · rw [dot_ne (show c≠x by omega),dot_ne (show d≠x by omega),mul_zero,mul_zero] at i
    omega
  subst c x y d
  have u := h.level (f:=focus 4 7) (by decide)
  norm_num [rowThree,cuts,pairs,small,splitTerm,tri,focus,A,B,Z,R0,M,O,Kd] at u
  omega

lemma first (hd : 2≤d) :
    v.r= -v.q ∧ (y=x+1 → v.b=0) ∧ (d=2 → elbow v=0) := by
  obtain ⟨r,e⟩ := long_low h hy hd
  by_cases i : y=x+1
  · rw [i,dot_eq,mul_one] at r e
    by_cases j : d=2
    · rw [j,dot_eq,mul_one] at e
      have := double_near h hy j i
      omega
    rw [dot_ne j,mul_zero] at e
    exact ⟨by omega,fun _ => e,fun n => (j n).elim⟩
  rw [dot_ne i,mul_zero] at r e
  refine ⟨by omega,fun n => (i n).elim,fun j => ?_⟩
  rw [j,dot_eq,mul_one] at e
  omega

end Fork.Mixed

end LeafSplit.Atlas.Gleam
end

/- GleamRestoreSupport -/
noncomputable section
namespace LeafSplit.Atlas.Gleam.Fork.Mixed

variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x y c d x v) (hy : x<y)

include h hy

lemma heavy_pin (hb : B v ≠ 0) : c=y ∨ d=y := by
  have a := pair h (Or.inl hy)
  by_contra! t
  have k := pins h a (dot y)
  simp only [dot_eq,dot_ne t.1,dot_ne t.2,dot_ne hy.ne,mul_zero,add_zero,sub_zero,mul_one] at k
  exact hb k

lemma heavy_out (hd : 2≤d) (hb : B v ≠ 0) : y=d+x ∨ y+1=d+x := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have k := (first h hy hd).1
  have j := heavy_pin h hy hb
  by_contra! t
  have m := shift h a (dot (y+1))
  dsimp only at m
  simp (disch := omega) only [disjoint,mul_zero,add_zero,zero_sub,neg_eq_zero] at m
  exact hb ((mul_eq_zero.mp m).resolve_right (ne_of_gt (self_pos _ _)))

lemma heavy_in (hd : 2≤d) (hb : v.b ≠ 0) : y=d+x ∨ y=d+x+1 := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have k := (first h hy hd).1
  have j : B v=0 ∨ c=y ∨ d=y := or_iff_not_imp_left.mpr (heavy_pin h hy)
  by_contra! t
  have m := shift h a (dot y)
  dsimp only at m
  have f : B v * sym (x+y+c+d+x) (dot y) (y+1)=0 := by
    rcases j with r|r
    · rw [r,zero_mul]
    rw [disjoint (by omega) (by omega),mul_zero]
  simp (disch := omega) only [f,k,neg_add_cancel,disjoint,zero_mul,mul_zero,add_zero,sub_zero] at m
  exact hb ((mul_eq_zero.mp m).resolve_right (ne_of_gt (self_pos _ _)))

/- The three masses at the end beyond all single cuts detect the elbow. -/
set_option maxHeartbeats 2400000 in
lemma heavy_edge (hd : 2≤d) (l : d+x≤y+1) : elbow v=0 := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have arms := h.arms
  have roads := h.roads
  have z := h.level (f:=paint (x+1) d (x+y+c+2)) (erased _ _ _ _ (by omega))
  have fy : v.b * paint (x+1) d (x+y+c+2) 2 * paint (x+1) d (x+y+c+2) y = 0 := by
    by_cases j : y+1=d+x
    · have b : v.b=0 := by by_contra n; have := heavy_in h hy hd n; omega
      rw [b,zero_mul,zero_mul]
    rw [erased _ _ _ y (by omega),mul_zero]
  have hz : v.b+v.c+v.d+R0 v=0 := by unfold R0; omega
  have tr := (first h hy hd).1
  have ua : A v= -Z v := by unfold A Z; omega
  unfold elbow
  simp only [rowThree,cuts,pairs,small,splitTerm,tri,Int.cast_id,Nat.add_sub_cancel,fy,ua,hz,zero_mul,neg_mul] at z
  by_cases m : d=2 <;>
    simp (disch := omega) only [painted,erased,mul_zero,zero_mul,add_zero,zero_add,mul_one,O] at z <;> omega

lemma heavy_middle (hd : 2≤d) (l : y=d+x) : v.b=0 := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have m := shift h a (dot y)
  have e := heavy_edge h hy hd (by omega)
  have k := (first h hy hd).1
  dsimp only at m
  simp (disch := omega) only [e,only_fwd,dot_ne,dot_eq,mul_one,zero_mul,mul_zero,
    sub_zero,add_zero] at m
  exact m

lemma heavy_before (hd : 2≤d) (l : y+1=d+x) : B v=0 := by
  have hx := h.ha
  have hc := h.hc
  have a := pair h (Or.inl hy)
  have m := shift h a (dot (y+1))
  have e := heavy_edge h hy hd (by omega)
  have k := (first h hy hd).1
  dsimp only at m
  simp (disch := omega) only [e,only_fwd,dot_ne,dot_eq,mul_one,zero_mul,mul_zero,
    zero_sub,add_zero,neg_eq_zero] at m
  exact m

end LeafSplit.Atlas.Gleam.Fork.Mixed
end

/- GleamHigh -/
noncomputable section
namespace LeafSplit.Atlas.Gleam.Fork.Mixed

variable {x y c d : ℕ} {v : Flux}
variable (h : Constraints x y c d x v) (hy : x<y)

include h hy

set_option maxHeartbeats 1700000 in
lemma heavy_tie (hd : 2≤d) (l : y=d+x) (hc : c=y) : v.q=0 := by
  have hx := h.ha
  have b := heavy_middle h hy hd l
  have e := heavy_edge h hy hd (by omega)
  have i := (first h hy hd).1
  have m : M v= -v.q := by unfold M; unfold elbow at e; omega
  have k := h.level (f:=paint (x+1) (y+2) (2*y)) (erased _ _ _ _ (by omega))
  simp (disch := omega) only [rowThree,cuts,pairs,small,splitTerm,tri,painted,erased,
    Int.cast_id,mul_zero,zero_mul,add_zero,zero_add,mul_one,ite_self,B,m] at k
  omega

set_option maxHeartbeats 2800000 in
lemma heavy_after (hd : 2≤d) (l : y=d+x+1) : v.b=0 := by
  have hx := h.ha
  have hc := h.hc
  have b : B v=0 := by by_contra n; have := heavy_out h hy hd n; omega
  have e := heavy_edge h hy hd (by omega)
  have i := (first h hy hd).1
  have m : M v=v.b := by unfold M; unfold B at b; unfold elbow at e; omega
  by_cases j : c=d+2
  · have u := h.large (by omega) hd (y+1)
    simp (disch := omega) only [rowMass,ite_true,ite_eq_right,add_zero,zero_add] at u
    exact u
  have a := pair h (Or.inl hy)
  have p := h.arms
  have q := h.roads
  have z := h.level (f:=focus (y+1) (x+y+c-1)) (miss _ _ _ (by omega))
  simp only [rowThree,cuts,pairs,small,splitTerm,tri,Int.cast_id,b,zero_mul,m] at z
  by_cases u : x=1
  · by_cases r : c=1 <;>
      simp (disch := omega) only [hit,miss,mul_zero,zero_mul,mul_one,add_zero,
        zero_add,ite_eq_left,ite_eq_right,R0] at z <;> omega
  simp (disch := omega) only [hit,miss,mul_zero,zero_mul,mul_one,add_zero,
    zero_add,ite_self] at z
  omega

theorem heavy : v.b=0 ∧ v.q=0 := by
  by_cases i : d=1
  · exact unit_high h hy i
  have g := h.hd
  have d2 : 2≤d := by omega
  have b : v.b=0 := by
    by_contra z
    rcases heavy_in h hy d2 z with u|u
    · exact z (heavy_middle h hy d2 u)
    exact z (heavy_after h hy d2 u)
  refine ⟨b,?_⟩
  by_contra n
  have m : B v≠0 := by unfold B; omega
  rcases heavy_out h hy d2 m with l|l
  · have j := heavy_pin h hy m
    have := h.ha
    exact n (heavy_tie h hy d2 l (by omega))
  exact m (heavy_before h hy d2 l)

end LeafSplit.Atlas.Gleam.Fork.Mixed
end
