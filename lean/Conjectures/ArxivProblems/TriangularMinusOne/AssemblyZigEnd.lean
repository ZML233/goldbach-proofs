import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyFanEnd

/-! ### AssemblyMirror -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

def reflect (p : Eis) : Eis := (p.1+p.2,-p.2)

lemma reflect_move (p : Eis) (k : Fin 6) :
    reflect (latNbr p k) = latNbr (reflect p) (-k) := by
  have E : ∀ k : Fin 6, dirVec (-k) = reflect (dirVec k) := by decide +kernel
  unfold latNbr; rw [E]
  ext <;> simp [latAdd,reflect] <;> ring

lemma reflect_ne {p : Eis} (h : p ≠ (0,0)) : reflect p ≠ (0,0) := by
  rintro e
  obtain ⟨x,y⟩ := p
  simp [reflect] at e; apply h; ext <;> dsimp <;> omega

def reflected (i : Fin 5) : Grid hex where
  W p := (hexGrid i).W (reflect p)
  ok p := p ≠ (0,0)
  bound p := (hexGrid i).bound _
  start := by decide +kernel
  ray := by decide +kernel
  ring := by revert i; decide +kernel
  rules := by
    intro p hp k
    have h := (hexGrid i).rules (reflect p) (reflect_ne hp)
    have move (j : Fin 6) (e : latNbr p j ≠ (0,0)) :
        (hexGrid i).ok (latNbr (reflect p) (-j)) := by
      rw [← reflect_move]; exact reflect_ne e
    simp only [reflect_move]
    refine ⟨?_,?_,?_⟩
    · intro a b
      have f := (h (-(k+1))).1
      rw [show -(k+1)+1 = -k by abel] at f
      have g := f (move _ b) (move _ a)
      rw [min_right_comm]; linarith
    · intro a b c
      have f := (h (-k)).2.1
      rw [show -k+5 = -(k+1) by fin_cases k <;> decide,
        show -k+1 = -(k+5) by fin_cases k <;> decide] at f
      linarith only [f (move _ a) (move _ c) (move _ b)]
    intro a b c d
    have f := (h (-(k+3))).2.2
    rw [show -(k+3)+1 = -(k+2) by abel,show -(k+3)+2 = -(k+1) by abel,
      show -(k+3)+3 = -k by abel] at f
    rw [add_comm]; exact f (move _ d) (move _ c) (move _ b) (move _ a)

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyZigPlan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

def zigPlan : Plan hex 6 4 where
  src u := match u.1.val with
    | 0 => match u.2.val with | 0 => 1 | 1 => 3 | _ => 0
    | 1 => match u.2.val with | 0 => 3 | 1 => 1 | _ => 2
    | 2 => match u.2.val with | 0 => 4 | 1 => 0 | _ => 3
    | _ => match u.2.val with | 0 => 0 | 1 => 4 | _ => 5
  rim i := i
  side i := match i.val with | 0 => (3,2) | 1 => (0,2) | 2 => (1,1) | 3 => (1,2) | 4 => (2,2) | _ => (3,1)
  deg i := match i.val with | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 7 | 4 => 6 | _ => 5
  count i := match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 2 | _ => 1
  row i j := match i.val with
    | 0 => match j with | 0 => (0,2) | 1 => (2,1) | _ => (3,0)
    | 1 => match j with | 0 => (1,1) | _ => (0,0)
    | 2 => match j with | _ => (1,2)
    | 3 => match j with | 0 => (2,2) | 1 => (0,1) | _ => (1,0)
    | 4 => match j with | 0 => (3,1) | _ => (2,0)
    | _ => match j with | _ => (3,2)
  tag u := match u.1.val with
    | 0 => match u.2.val with | 0 => none | 1 => none | _ => some (-1)
    | 1 => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0
    | 2 => match u.2.val with | 0 => none | 1 => none | _ => some (-1)
    | _ => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0

set_option maxHeartbeats 1800000 in
lemma zigPlan_valid : zigPlan.Valid := by
  constructor <;> first | decide +kernel | apply plan_limit; decide +kernel

set_option maxHeartbeats 1800000 in
lemma zigPlan_routes : zigPlan.routed := by
  unfold Plan.routed; decide +kernel

def zagPlan : Plan hex 6 4 where
  src u := match u.1.val with
    | 0 => match u.2.val with | 0 => 3 | 1 => 5 | _ => 0
    | 1 => match u.2.val with | 0 => 5 | 1 => 3 | _ => 4
    | 2 => match u.2.val with | 0 => 0 | 1 => 2 | _ => 3
    | _ => match u.2.val with | 0 => 2 | 1 => 0 | _ => 1
  rim i := i
  side i := match i.val with | 0 => (0,1) | 1 => (3,1) | 2 => (3,2) | 3 => (2,1) | 4 => (1,1) | _ => (1,2)
  deg i := match i.val with | 0 => 7 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 5 | _ => 6
  count i := match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | _ => 2
  row i j := match i.val with
    | 0 => match j with | 0 => (3,1) | 1 => (2,0) | _ => (0,2)
    | 1 => match j with | _ => (3,2)
    | 2 => match j with | 0 => (2,1) | _ => (3,0)
    | 3 => match j with | 0 => (1,1) | 1 => (0,0) | _ => (2,2)
    | 4 => match j with | _ => (1,2)
    | _ => match j with | 0 => (0,1) | _ => (1,0)
  tag u := match u.1.val with
    | 0 => match u.2.val with | 0 => none | 1 => some (-1) | _ => none
    | 1 => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0
    | 2 => match u.2.val with | 0 => none | 1 => some (-1) | _ => none
    | _ => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0

set_option maxHeartbeats 1800000 in
lemma zagPlan_valid : zagPlan.Valid := by
  constructor <;> first | decide +kernel | apply plan_limit; decide +kernel

set_option maxHeartbeats 1800000 in
lemma zagPlan_routes : zagPlan.routed := by
  unfold Plan.routed; decide +kernel

def profile (a b : Bool) : Fin 5 := if a then (if b then 3 else 2) else (if b then 1 else 0)
def zigGrid (a b : Bool) := hexGrid (profile a b)
def zagGrid (a b : Bool) := reflected (profile a b)

lemma zig_ok (a b : Bool) : zigPlan.accept (zigGrid a b) := by
  apply plan_accept; revert a b; decide +kernel

lemma zig_w0 (a b : Bool) : (zigGrid a b).W (hex.base 0).1 =
    10 := by revert a b; decide +kernel
lemma zig_w1 (a b : Bool) : (zigGrid a b).W (hex.base 1).1 =
    2 * (if a then 5 else 3) := by revert a b; decide +kernel
lemma zig_w2 (a b : Bool) : (zigGrid a b).W (hex.base 2).1 =
    0 := by revert a b; decide +kernel
lemma zig_w3 (a b : Bool) : (zigGrid a b).W (hex.base 3).1 =
    10 := by revert a b; decide +kernel
lemma zig_w4 (a b : Bool) : (zigGrid a b).W (hex.base 4).1 =
    2 * (if b then 5 else 3) := by revert a b; decide +kernel
lemma zig_w5 (a b : Bool) : (zigGrid a b).W (hex.base 5).1 =
    0 := by revert a b; decide +kernel

lemma zag_ok (a b : Bool) : zagPlan.accept (zagGrid a b) := by
  apply plan_accept; revert a b; decide +kernel

lemma zag_w0 (a b : Bool) : (zagGrid a b).W (hex.base 0).1 =
    10 := by revert a b; decide +kernel
lemma zag_w1 (a b : Bool) : (zagGrid a b).W (hex.base 1).1 =
    0 := by revert a b; decide +kernel
lemma zag_w2 (a b : Bool) : (zagGrid a b).W (hex.base 2).1 =
    2 * (if b then 5 else 3) := by revert a b; decide +kernel
lemma zag_w3 (a b : Bool) : (zagGrid a b).W (hex.base 3).1 =
    10 := by revert a b; decide +kernel
lemma zag_w4 (a b : Bool) : (zagGrid a b).W (hex.base 4).1 =
    0 := by revert a b; decide +kernel
lemma zag_w5 (a b : Bool) : (zagGrid a b).W (hex.base 5).1 =
    2 * (if a then 5 else 3) := by revert a b; decide +kernel

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyZigBound -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


set_option maxHeartbeats 1400000 in
lemma zigBound (H : Fit P zigPlan) (ph : ∀ i, H.v i ∈ gluedPhysV C) : False := by
  obtain ⟨X,a,A⟩ := H.paint (zigGrid (high (H.d 0)) (high (H.d 2)))
  have p2 := ph 2
  have p5 := ph 5
  have w0 : a (H.v 0) = 5/3 := by
    have t := H.weight A 0
    unfold shade at t; rw [zig_w0] at t
    change a (H.v 0) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w1 : a (H.v 1) = 5/3 - price (H.d 0) := by
    have t := H.weight A 1
    unfold shade at t; rw [zig_w1] at t
    exact t.trans (high_value (H.d 0))
  have w2 : a (H.v 2) = 0 := by
    have t := H.weight A 2
    unfold shade at t; rw [zig_w2] at t
    change a (H.v 2) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w3 : a (H.v 3) = 5/3 := by
    have t := H.weight A 3
    unfold shade at t; rw [zig_w3] at t
    change a (H.v 3) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w4 : a (H.v 4) = 5/3 - price (H.d 2) := by
    have t := H.weight A 4
    unfold shade at t; rw [zig_w4] at t
    exact t.trans (high_value (H.d 2))
  have w5 : a (H.v 5) = 0 := by
    have t := H.weight A 5
    unfold shade at t; rw [zig_w5] at t
    change a (H.v 5) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have h0 := H.match_pair (a := a) 0 1 true 0 1 2 3
    (by unfold Plan.matching; decide +kernel) w0 w1 w2 w3 p2
  have h1 := H.match_pair (a := a) 2 3 true 3 4 5 0
    (by unfold Plan.matching; decide +kernel) w3 w4 w5 w0 p5

  have sig : (gluedPlaneTri P).sigma a = 10/3 := by
    rw [H.sum]
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    norm_num [zigPlan,w0,w1,w2,w3,w4,w5,Fin.reduceFinMk]
  apply H.allPhys A (zig_ok _ _) zigPlan_routes ph
  rw [sig]
  change 200 - 60 * (10/3:ℝ) ≤ balance a (fee H.tags) (H.d 0) + (
    balance a (fee H.tags) (H.d 1) + (
    balance a (fee H.tags) (H.d 2) + (
    balance a (fee H.tags) (H.d 3) + (0))))
  linarith only [h0,h1]


set_option maxHeartbeats 1400000 in
lemma zagBound (H : Fit P zagPlan) (ph : ∀ i, H.v i ∈ gluedPhysV C) : False := by
  obtain ⟨X,a,A⟩ := H.paint (zagGrid (high (H.d 0)) (high (H.d 2)))
  have p4 := ph 4
  have p1 := ph 1
  have w0 : a (H.v 0) = 5/3 := by
    have t := H.weight A 0
    unfold shade at t; rw [zag_w0] at t
    change a (H.v 0) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w1 : a (H.v 1) = 0 := by
    have t := H.weight A 1
    unfold shade at t; rw [zag_w1] at t
    change a (H.v 1) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w2 : a (H.v 2) = 5/3 - price (H.d 2) := by
    have t := H.weight A 2
    unfold shade at t; rw [zag_w2] at t
    exact t.trans (high_value (H.d 2))
  have w3 : a (H.v 3) = 5/3 := by
    have t := H.weight A 3
    unfold shade at t; rw [zag_w3] at t
    change a (H.v 3) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w4 : a (H.v 4) = 0 := by
    have t := H.weight A 4
    unfold shade at t; rw [zag_w4] at t
    change a (H.v 4) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w5 : a (H.v 5) = 5/3 - price (H.d 0) := by
    have t := H.weight A 5
    unfold shade at t; rw [zag_w5] at t
    exact t.trans (high_value (H.d 0))
  have h0 := H.match_pair (a := a) 0 1 false 0 5 4 3
    (by unfold Plan.matching; decide +kernel) w0 w5 w4 w3 p4
  have h1 := H.match_pair (a := a) 2 3 false 3 2 1 0
    (by unfold Plan.matching; decide +kernel) w3 w2 w1 w0 p1

  have sig : (gluedPlaneTri P).sigma a = 10/3 := by
    rw [H.sum]
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    norm_num [zagPlan,w0,w1,w2,w3,w4,w5,Fin.reduceFinMk]
  apply H.allPhys A (zag_ok _ _) zagPlan_routes ph
  rw [sig]
  change 200 - 60 * (10/3:ℝ) ≤ balance a (fee H.tags) (H.d 0) + (
    balance a (fee H.tags) (H.d 1) + (
    balance a (fee H.tags) (H.d 2) + (
    balance a (fee H.tags) (H.d 3) + (0))))
  linarith only [h0,h1]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFold -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}


namespace Fold
variable {B : SimplePlaneTri D V} {e : D} {x : V}

lemma forward (h : B.T.vert e = x) (g : B.deg x = 7) :
    B.T.rotVInv^[5] e = B.T.rotV^[2] e := by
  have p := rotVInv_pow_deg B.toPlaneTri e
  change B.T.rotVInv^[B.deg (B.T.vert e)] e = e at p
  rw [h,g] at p
  have t : B.T.rotVInv^[2] (B.T.rotVInv^[5] e) = e := p
  exact (undo B.T _ 2).symm.trans (congrArg (B.T.rotV^[2]) t)

lemma other {j k : ℕ} {f : D} (h : B.T.vert e = x) (g : B.deg x = 7)
    (w : B.T.rotVInv^[k] f = e) (s : j+k = 7) :
    B.T.rotVInv^[j] e = f := by
  have hf : B.T.vert f = x := (vert_rotVInv_iter B.T k f).symm.trans ((congrArg B.T.vert w).trans h)
  have p := rotVInv_pow_deg B.toPlaneTri f
  change B.T.rotVInv^[B.deg (B.T.vert f)] f = f at p
  rw [hf,g] at p
  rw [← w,← Function.iterate_add_apply,s,p]

lemma points (h : B.T.vert e = x) (g : B.deg x = 7)
    {u : V} (gap : nbr7 B.T e 2 = u ∨ nbr7 B.T e 5 = u) :
    let l := B.toPlaneTri.oppLeft e
    let r := B.toPlaneTri.oppRight e
    l ≠ r ∧ l ≠ x ∧ l ≠ u ∧ r ≠ x ∧ r ≠ u := by
  dsimp only
  have a : B.toPlaneTri.oppLeft e = nbr7 B.T e 6 := oppLeft_eq_nbr7 B g h 0
  have b : B.toPlaneTri.oppRight e = nbr7 B.T e 1 := oppRight_eq_nbr7 B g h 0
  rw [a,b]
  have neq (i j : Fin 7) (q : i ≠ j) : nbr7 B.T e i ≠ nbr7 B.T e j :=
    fun e => q (nbr7_inj B g h e)
  rcases gap with rfl|rfl <;>
    exact ⟨neq _ _ (by decide),nbr7_ne_center B h _,neq _ _ (by decide),
      nbr7_ne_center B h _,neq _ _ (by decide)⟩

lemma turned {d : D} (h : B.T.vert d = x) (g : B.deg x = 7) :
    B.toPlaneTri.oppRight (B.T.prevF d) = nbr7 B.T d 5 := by
  change _ = B.T.head (B.T.rotVInv^[5] d)
  rw [forward h g]
  exact (turnHead B.T (B.T.rotV d)).symm

lemma straight (T : DartTri D V) (d : D) :
    T.vert (T.prevF (T.twin (T.nextF d))) = nbr7 T (T.twin d) 2 := by
  rw [toRight]
  change _ = T.head (T.rotVInv (T.nextF (T.twin (T.twin d))))
  rw [T.twin_invol]

lemma side (G : PlaneTri D V) (e : D) :
    G.T.vert (G.T.prevF e) = G.oppLeft e ∧
    G.T.head (G.T.prevF e) = G.T.vert e ∧ G.oppLeft (G.T.prevF e) = G.T.head e := by
  refine ⟨rfl,by rw [← nextSrc,G.T.nextF_prevF],?_⟩
  unfold PlaneTri.oppLeft DartTri.prevF
  rw [G.T.nextF_cube,nextSrc]

lemma after (G : PlaneTri D V) (e : D) :
    G.T.vert (G.T.nextF e) = G.T.head e ∧
    G.T.head (G.T.nextF e) = G.oppLeft e ∧ G.oppLeft (G.T.nextF e) = G.T.vert e := by
  refine ⟨nextSrc _ _,(nextSrc _ _).symm,?_⟩
  unfold PlaneTri.oppLeft; rw [G.T.prevF_nextF]

end Fold

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFoldMid -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}


namespace Fold
variable {B : SimplePlaneTri D V} {e : D} {x y u v : V}

lemma mids (hx : B.T.vert e = x) (hy : B.T.head e = y)
    (dx : B.deg x = 7) (dy : B.deg y = 7)
    (exc : ∀ a, B.deg a ≠ 6 ↔ a = x ∨ a = y ∨ a = u ∨ a = v)
    (p : nbr7 B.T e 2 = u ∨ nbr7 B.T e 5 = u)
    (q : nbr7 B.T (B.T.twin e) 2 = v ∨ nbr7 B.T (B.T.twin e) 5 = v) :
    B.toPlaneTri.oppLeft e ≠ B.toPlaneTri.oppRight e ∧
    B.deg (B.toPlaneTri.oppLeft e) = 6 ∧ B.deg (B.toPlaneTri.oppRight e) = 6 := by
  obtain ⟨ne,lx,lu,rx,ru⟩ := points hx dx p
  have a := points (B := B) (e := B.T.twin e) hy dy q
  dsimp only [PlaneTri.oppRight,PlaneTri.oppLeft] at a lx lu rx ru ⊢
  rw [B.T.twin_invol] at a
  obtain ⟨_,ry,rv,ly,lv⟩ := a
  exact ⟨ne,by by_contra h; rcases (exc _).mp h with e|e|e|e <;> contradiction,
    by by_contra h; rcases (exc _).mp h with e|e|e|e <;> contradiction⟩

set_option maxHeartbeats 700000 in
lemma two_inj (g : V → ℕ) (x y u v l r : V)
    (a : x ≠ y) (b : u ≠ v) (c : l ≠ r)
    (d1 : g x = 7) (d2 : g y = 7) (d3 : g u = 5) (d4 : g v = 5)
    (d5 : g l = 6) (d6 : g r = 6) :
    Function.Injective ![x,r,v,y,l,u] ∧ Function.Injective ![x,u,r,y,v,l] := by
  constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind

lemma flip (G : PlaneTri D V) {d : D} {x y : V} (h : G.T.vert d = x) (t : G.T.head d = y) :
    G.T.vert (G.T.twin d) = y ∧ G.T.head (G.T.twin d) = x ∧
    G.oppLeft (G.T.twin d) = G.oppRight d := ⟨t,(flipHead _ _).trans h,rfl⟩

end Fold

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyZigEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


set_option maxHeartbeats 2200000 in
lemma no_zig (P : PhysicalComplex C) (x y u v : GluedVert C)
    (xy : x ≠ y) (uv : u ≠ v) (dx : (gluedPlaneTri P).deg x = 7)
    (dy : (gluedPlaneTri P).deg y = 7) (du : (gluedPlaneTri P).deg u = 5)
    (dv : (gluedPlaneTri P).deg v = 5)
    (exc : ∀ a, (gluedPlaneTri P).deg a ≠ 6 ↔ a = x ∨ a = y ∨ a = u ∨ a = v)
    (e b c : GD P) (hx : (gluedDartTri P).vert e = x) (hy : (gluedDartTri P).head e = y)
    (hb : (gluedDartTri P).head b = u) (hc : (gluedDartTri P).head c = v)
    (pl : (gluedPlaneTri P).oppLeft e ∈ gluedPhysV C)
    (pr : (gluedPlaneTri P).oppRight e ∈ gluedPhysV C)
    (gaps : ((gluedDartTri P).rotVInv^[5] b = e ∧
        (gluedDartTri P).rotVInv^[2] ((gluedDartTri P).twin e) = c) ∨
      ((gluedDartTri P).rotVInv^[2] b = e ∧
        (gluedDartTri P).rotVInv^[5] ((gluedDartTri P).twin e) = c)) : False := by
  let B := (gluedPhysPlane P).toSimplePlaneTri
  let T := gluedDartTri P
  let G := gluedPlaneTri P
  let l := G.oppLeft e
  let r := G.oppRight e
  have px := phys_exception (P := P) (v := x) (by omega)
  have py := phys_exception (P := P) (v := y) (by omega)
  have pu := phys_exception (P := P) (v := u) (by omega)
  have pv := phys_exception (P := P) (v := v) (by omega)
  have ht : T.vert (T.twin e) = y := hy
  have he := (flipHead T e).trans hx
  rcases gaps.symm with ⟨a,z⟩ | ⟨a,z⟩
  · have hu : nbr7 T e 5 = u := (congrArg T.head
      (Fold.other (B := B) (j := 5) hx dx a rfl)).trans hb
    have hv : nbr7 T (T.twin e) 5 = v := (congrArg T.head z).trans hc
    obtain ⟨lr,dl,dr⟩ := Fold.mids (B := B) hx hy dx dy exc (.inr hu) (.inr hv)
    have inj := (Fold.two_inj B.deg x y u v l r xy uv lr dx dy du dv dl dr).1
    let w : Fin 6 → GluedVert C := ![x,r,v,y,l,u]
    let f := T.prevF (T.twin e)
    let g := T.prevF e
    have ef : T.vert f = r ∧ T.head f = y ∧ G.oppLeft f = x :=
      ⟨rfl,(Fold.side G _).2.1.trans ht,(Fold.side G _).2.2.trans he⟩
    have eg : T.vert g = l ∧ T.head g = x ∧ G.oppLeft g = y :=
      ⟨rfl,(Fold.side G e).2.1.trans hx,(Fold.side G e).2.2.trans hy⟩
    have rf : G.oppRight f = v := (Fold.turned (B := B) ht dy).trans hv
    have rg : G.oppRight g = u := (Fold.turned (B := B) hx dx).trans hu
    let d : Fin 4 → GD P := ![f,T.twin f,g,T.twin g]
    let fit : Fit P zigPlan := by
      refine ⟨w,d,zigPlan_valid,inj,?_,?_,?_⟩
      · intro i; fin_cases i
        · exact dx
        · exact dr
        · exact dv
        · exact dy
        · exact dl
        · exact du
      · intro t h; rcases (exc t).mp h with q|q|q|q
        · exact ⟨0,q.symm⟩
        · exact ⟨3,q.symm⟩
        · exact ⟨5,q.symm⟩
        · exact ⟨2,q.symm⟩
      · intro i; fin_cases i
        · exact ef
        · exact ⟨ef.2.1,(flipHead T f).trans ef.1,rf⟩
        · exact eg
        · exact ⟨eg.2.1,(flipHead T g).trans eg.1,rg⟩
    apply zigBound fit
    intro i; fin_cases i
    · exact px
    · exact pr
    · exact pv
    · exact py
    · exact pl
    · exact pu
  · have hu : nbr7 T e 2 = u := (congrArg T.head
      (Fold.other (B := B) (j := 2) hx dx a rfl)).trans hb
    have hv : nbr7 T (T.twin e) 2 = v := (congrArg T.head z).trans hc
    obtain ⟨lr,dl,dr⟩ := Fold.mids (B := B) hx hy dx dy exc (.inl hu) (.inl hv)
    have inj := (Fold.two_inj B.deg x y u v l r xy uv lr dx dy du dv dl dr).2
    let w : Fin 6 → GluedVert C := ![x,u,r,y,v,l]
    let f := T.nextF e
    let g := T.nextF (T.twin e)
    have ef : T.vert f = y ∧ T.head f = l ∧ G.oppLeft f = x :=
      ⟨(Fold.after G e).1.trans hy,(Fold.after G e).2.1,(Fold.after G e).2.2.trans hx⟩
    have eg : T.vert g = x ∧ T.head g = r ∧ G.oppLeft g = y :=
      ⟨(Fold.after G _).1.trans he,(Fold.after G _).2.1,(Fold.after G _).2.2.trans ht⟩
    have rf : G.oppRight f = v := (Fold.straight T e).trans hv
    have rg : G.oppRight g = u := (Fold.straight T (T.twin e)).trans (by rw [T.twin_invol]; exact hu)
    let d : Fin 4 → GD P := ![f,T.twin f,g,T.twin g]
    let fit : Fit P zagPlan := by
      refine ⟨w,d,zagPlan_valid,inj,?_,?_,?_⟩
      · intro i; fin_cases i
        · exact dx
        · exact du
        · exact dr
        · exact dy
        · exact dv
        · exact dl
      · intro t h; rcases (exc t).mp h with q|q|q|q
        · exact ⟨0,q.symm⟩
        · exact ⟨3,q.symm⟩
        · exact ⟨1,q.symm⟩
        · exact ⟨4,q.symm⟩
      · intro i; fin_cases i
        · exact ef
        · exact ⟨ef.2.1,(flipHead T f).trans ef.1,rf⟩
        · exact eg
        · exact ⟨eg.2.1,(flipHead T g).trans eg.1,rg⟩
    apply zagBound fit
    intro i; fin_cases i
    · exact px
    · exact pu
    · exact pr
    · exact py
    · exact pv
    · exact pl

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
