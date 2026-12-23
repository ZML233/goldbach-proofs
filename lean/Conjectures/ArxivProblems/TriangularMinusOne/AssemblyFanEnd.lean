import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyCoreEnd

/-! ### AssemblyFanPlan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

def fanPlan : Plan fan 9 8 where
  src u := match u.1.val with
    | 0 => match u.2.val with | 0 => 8 | 1 => 1 | _ => 2
    | 1 => match u.2.val with | 0 => 1 | 1 => 8 | _ => 0
    | 2 => match u.2.val with | 0 => 3 | 1 => 8 | _ => 2
    | 3 => match u.2.val with | 0 => 8 | 1 => 3 | _ => 4
    | 4 => match u.2.val with | 0 => 8 | 1 => 5 | _ => 6
    | 5 => match u.2.val with | 0 => 5 | 1 => 8 | _ => 4
    | 6 => match u.2.val with | 0 => 7 | 1 => 8 | _ => 6
    | _ => match u.2.val with | 0 => 8 | 1 => 7 | _ => 0
  rim i := i.castSucc
  side i := match i.val with | 0 => (7,1) | 1 => (1,2) | 2 => (0,1) | 3 => (2,2) | 4 => (3,1) | 5 => (5,2) | 6 => (4,1) | _ => (6,2)
  deg i := match i.val with | 0 => 5 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 5 | 5 => 6 | 6 => 6 | 7 => 6 | _ => 8
  count i := match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 2 | _ => 8
  row i j := match i.val with
    | 0 => match j with | 0 => (1,2) | _ => (7,2)
    | 1 => match j with | 0 => (0,1) | _ => (1,0)
    | 2 => match j with | 0 => (2,2) | _ => (0,2)
    | 3 => match j with | 0 => (3,1) | _ => (2,0)
    | 4 => match j with | 0 => (5,2) | _ => (3,2)
    | 5 => match j with | 0 => (4,1) | _ => (5,0)
    | 6 => match j with | 0 => (6,2) | _ => (4,2)
    | 7 => match j with | 0 => (7,1) | _ => (6,0)
    | _ => match j with | 0 => (1,1) | 1 => (0,0) | 2 => (2,1) | 3 => (3,0) | 4 => (5,1) | 5 => (4,0) | 6 => (6,1) | _ => (7,0)
  tag u := match u.1.val with
    | 0 => match u.2.val with | 0 => none | 1 => some (-1) | _ => none
    | 1 => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0
    | 2 => match u.2.val with | 0 => none | 1 => none | _ => some (-1)
    | 3 => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0
    | 4 => match u.2.val with | 0 => none | 1 => some (-1) | _ => none
    | 5 => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0
    | 6 => match u.2.val with | 0 => none | 1 => none | _ => some (-1)
    | _ => match u.2.val with | 0 => none | 1 => some 0 | _ => some 0

set_option maxHeartbeats 1800000 in
lemma fanPlan_valid : fanPlan.Valid := by
  constructor <;> first | decide +kernel | apply plan_limit; decide +kernel

set_option maxHeartbeats 1800000 in
lemma fanPlan_routes : fanPlan.routed := by
  unfold Plan.routed; decide +kernel

lemma fan_accept (v : Fin 4 → Bool) : fanPlan.accept (fanGrid v) := by
  apply plan_accept
  rw [bits_eq v]; generalize v 0 = a, v 1 = b, v 2 = c, v 3 = d
  revert a b c d; decide +kernel

lemma fan_protection : ∀ u, fanPlan.src u ≠ 8 →
    fanPlan.dst u = 8 ∨ fanPlan.apex u = 8 := by decide +kernel

lemma fan_heads : ∀ i : Fin 8, fanPlan.dst (fanPlan.row 8 i.val) = i.castSucc := by decide +kernel

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyMatch -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}

def Plan.matching (U : Plan s m f) (i j : Fin f) (b : Bool) (A B C D : Fin m) : Prop :=
  let e := if b then (2:Fin 3) else 1
  let l := if b then (1:Fin 3) else 2
  U.src (i,0) = (if b then B else D) ∧ U.dst (i,0) = (if b then D else B) ∧
  U.apex (i,0) = A ∧ U.src (j,0) = U.dst (i,0) ∧ U.dst (j,0) = U.src (i,0) ∧
  U.apex (j,0) = C ∧ U.tag (i,0) = none ∧ U.tag (j,0) = none ∧
  U.tag (i,e) = some (-1) ∧ U.tag (i,l) = none ∧
  U.tag (j,l) = some 0 ∧ U.tag (j,e) = some 0

lemma cost0 : assign (some 0) = some 0 := by
  change some ((0:ℤ):ℝ) = _; norm_num

lemma cost1 : assign (some (-1)) = some (-1) := by
  change some ((-1:ℤ):ℝ) = _; norm_num

lemma Fit.match_pair (H : Fit P U) {a : GluedVert C → ℝ} (i j : Fin f) (b : Bool)
    (o x y z : Fin m) (h : U.matching i j b o x y z)
    (w : a (H.v o) = 5/3) (t : a (H.v x) = 5/3 - price (H.d i))
    (r : a (H.v y) = 0) (s : a (H.v z) = 5/3) (p : H.v y ∈ gluedPhysV C) :
    0 ≤ balance a (fee H.tags) (H.d i) + balance a (fee H.tags) (H.d j) := by
  obtain ⟨u,v,l,f,g,k,h1,h2,h3,h4,h5,h6⟩ := h
  apply Pair.nonneg (b := b) (d := H.arc (i,0)) (e := H.arc (j,0))
  refine ⟨H.across f.symm g.symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases b
    · change a ((gluedDartTri P).head (H.arc _)) = _
      rw [H.dst,v]; exact t
    · change a ((gluedDartTri P).vert (H.arc _)) = _
      rw [H.src,u]; exact t
  · cases b
    · change a ((gluedDartTri P).vert (H.arc _)) = _
      rw [H.src,u]; exact s
    · change a ((gluedDartTri P).head (H.arc _)) = _
      rw [H.dst,v]; exact s
  · rw [H.tip,l,w]
  · rw [H.tip,k,r]
  · rw [H.tip,k]; exact p
  · rw [H.tag,h1]; rfl
  · rw [H.tag,h2]; rfl
  · have e := H.tag (i,if b then 2 else 1)
    rw [h3,cost1] at e; cases b <;> exact e
  · have e := H.tag (i,if b then 1 else 2)
    rw [h4] at e; cases b <;> exact e
  · have e := H.tag (j,if b then 1 else 2)
    rw [h5,cost0] at e; cases b <;> exact e
  · have e := H.tag (j,if b then 2 else 1)
    rw [h6,cost0] at e; cases b <;> exact e

def high (d : GD P) : Bool := decide (price d = 0)

lemma high_value (d : GD P) :
    ((2 * (if high d then 5 else 3) : ℤ):ℝ) / 6 = 5/3 - price d := by
  unfold high
  rcases price_range d with e|e <;> rw [e] <;> norm_num

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFanWall -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma fan_drop (v : Fin 4 → Bool) (i : Fin 8) :
    posDrop 10 (fanExtWeight v (fanRimVert i)) +
    posDrop 10 (fanExtWeight v (fanRimVert (i+3))) ≤ 14 := by
  rw [bits_eq v]; generalize v 0 = a, v 1 = b, v 2 = c, v 3 = d
  revert a b c d i; decide +kernel

lemma fan_wall (H : Fit P fanPlan) {X : Chart H.border} {v : Fin 4 → Bool}
    {a : GluedVert C → ℝ} (A : Color X (fanGrid v) a)
    (d : GD P) (h : (gluedDartTri P).vert d = H.v 8) : safe P a d := by
  let T := gluedDartTri P
  let f := H.first 8
  have dg : (gluedPlaneTri P).deg (T.vert f) = 8 := by rw [H.source,H.deg]; rfl
  have pow := (gluedPlaneTri P).rotV_pow_deg f
  change T.rotV^[(gluedPlaneTri P).deg (T.vert f)] f = f at pow
  rw [dg] at pow
  have E (i : Fin 8) : a (T.head (T.rotV^[i.val] f)) =
      (fanExtWeight v (fanRimVert i):ℝ)/6 := by
    have e : T.rotV^[i.val] f = H.arc (fanPlan.row 8 i.val) := H.order 8 _ i.isLt
    rw [e,H.dst,fan_heads]; exact H.weight A i
  obtain ⟨k,hk,hk'⟩ := (gluedPlaneTri P).rotV_trans f d ((H.source 8).trans h.symm)
  change k < (gluedPlaneTri P).deg (T.vert f) at hk
  rw [dg] at hk
  let i : Fin 8 := ⟨k,hk⟩
  have move : T.rotV^[3] d = T.rotV^[(i+3).val] f := by
    change T.rotV^[k] f = d at hk'
    rw [← hk',← Function.iterate_add_apply]
    by_cases t : k + 3 < 8
    · rw [show (i+3).val = 3 + k by change (k+3) % 8 = _; omega]
    rw [show 3+k = (i+3).val + 8 by change _ = (k+3) % 8 + 8; omega,
      Function.iterate_add_apply,pow]
  have w : a (H.v 8) = ((10:ℤ):ℝ)/6 := by
    rw [H.center A 8 (by decide +kernel)]; norm_num
  unfold safe; dsimp only
  rw [h,w,move]
  have e : a (T.head d) = _ := (congrArg (fun z => a (T.head z)) hk'.symm).trans (E i)
  rw [e,E]; exact drop_scale (fan_drop v i)

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFanBound -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


set_option maxHeartbeats 2000000 in
lemma fanBound (H : Fit P fanPlan) : False := by
  let v := bits (high (H.d 0)) (high (H.d 2)) (high (H.d 4)) (high (H.d 6))
  obtain ⟨X,a,A⟩ := H.paint (fanGrid v)
  have w8 := H.center A 8 (by decide +kernel)
  have p0 : H.v 0 ∈ gluedPhysV C := phys_exception (P := P) (by rw [H.deg]; decide +kernel)
  have p4 : H.v 4 ∈ gluedPhysV C := phys_exception (P := P) (by rw [H.deg]; decide +kernel)
  have p8 : H.v 8 ∈ gluedPhysV C := phys_exception (P := P) (by rw [H.deg]; decide +kernel)
  have w0 : a (H.v 0) = 0 := by
    have t := H.weight A 0
    change a (H.v 0) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w1 : a (H.v 1) = 5/3 - price (H.d 0) := by
    have t := H.weight A 1
    exact t.trans (high_value (H.d 0))
  have w2 : a (H.v 2) = 5/3 := by
    have t := H.weight A 2
    change a (H.v 2) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w3 : a (H.v 3) = 5/3 - price (H.d 2) := by
    have t := H.weight A 3
    exact t.trans (high_value (H.d 2))
  have w4 : a (H.v 4) = 0 := by
    have t := H.weight A 4
    change a (H.v 4) = ((0:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w5 : a (H.v 5) = 5/3 - price (H.d 4) := by
    have t := H.weight A 5
    exact t.trans (high_value (H.d 4))
  have w6 : a (H.v 6) = 5/3 := by
    have t := H.weight A 6
    change a (H.v 6) = ((10:ℤ):ℝ)/6 at t
    norm_num at t; linarith
  have w7 : a (H.v 7) = 5/3 - price (H.d 6) := by
    have t := H.weight A 7
    exact t.trans (high_value (H.d 6))
  have h0 := H.match_pair (a := a) 0 1 false 2 1 0 8
    (by unfold Plan.matching; decide +kernel) w2 w1 w0 w8 p0
  have h1 := H.match_pair (a := a) 2 3 true 2 3 4 8
    (by unfold Plan.matching; decide +kernel) w2 w3 w4 w8 p4
  have h2 := H.match_pair (a := a) 4 5 false 6 5 4 8
    (by unfold Plan.matching; decide +kernel) w6 w5 w4 w8 p4
  have h3 := H.match_pair (a := a) 6 7 true 6 7 0 8
    (by unfold Plan.matching; decide +kernel) w6 w7 w0 w8 p0

  have sig : (gluedPlaneTri P).sigma a = 10/3 := by
    rw [H.sum]
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    norm_num [fanPlan,w0,w4,w8,Fin.reduceFinMk]
  refine H.finish A (fan_accept v) fanPlan_routes (fun x => x = H.v 8) (fan_wall H A) ?_ ?_
  · intro u h
    rcases fan_protection u (fun e => h (congrArg H.v e)) with e|e
    · rw [e]; exact shield_l p8 w8
    · rw [e]; exact shield_r p8 w8
  rw [sig]
  change 200 - 60 * (10/3:ℝ) ≤ balance a (fee H.tags) (H.d 0) + (
    balance a (fee H.tags) (H.d 1) + (
    balance a (fee H.tags) (H.d 2) + (
    balance a (fee H.tags) (H.d 3) + (
    balance a (fee H.tags) (H.d 4) + (
    balance a (fee H.tags) (H.d 5) + (
    balance a (fee H.tags) (H.d 6) + (
    balance a (fee H.tags) (H.d 7) + (0))))))))
  linarith only [h0,h1,h2,h3]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyLink -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}


lemma undo (T : DartTri D V) (d : D) (j : ℕ) : T.rotV^[j] (T.rotVInv^[j] d) = d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',T.rotV_rotVInv,ih]

lemma toRight (T : DartTri D V) (d : D) :
    T.vert (T.prevF (T.twin d)) = T.head (T.rotVInv d) := nextSrc _ _

lemma gap (G : PlaneTri D V) (d : D) {j k : ℕ}
    (l : j < k) (h : k < G.deg (G.T.vert d)) :
    G.T.rotV^[j] d ≠ G.T.rotV^[k] d := by
  intro eq
  apply G.rotV_inj_lt (G.T.rotV^[j] d) (k-j) (by omega) (by rw [turnSrc]; omega)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,← eq]

namespace Oct
variable {B : SimplePlaneTri D V} {O : V} {d : D}

def ray (T : DartTri D V) (d : D) (i : Fin 8) := T.rotV^[i.val] d
def point (T : DartTri D V) (d : D) (i : Fin 8) := T.head (ray T d i)
def verts (T : DartTri D V) (O : V) (d : D) : Fin 9 → V := Fin.lastCases O (point T d)

lemma src (h : B.T.vert d = O) (i : Fin 8) : B.T.vert (ray B.T d i) = O :=
  (turnSrc _ _ _).trans h

lemma next (h : B.T.vert d = O) (m : B.deg O = 8) (i : Fin 8) :
    B.T.rotV (ray B.T d i) = ray B.T d (i+1) := by
  have pow := B.rotV_pow_deg d
  rw [h,m] at pow
  fin_cases i <;> first | rfl | exact pow

lemma prev (h : B.T.vert d = O) (m : B.deg O = 8) (i : Fin 8) :
    B.T.rotVInv (ray B.T d (i+1)) = ray B.T d i := by
  rw [← next h m,B.T.rotVInv_rotV]

lemma ne (h : B.T.vert d = O) (i : Fin 8) : point B.T d i ≠ O :=
  fun e => B.no_loop _ ((src h i).trans e.symm)

lemma inj (h : B.T.vert d = O) (m : B.deg O = 8) : Function.Injective (point B.T d) := by
  intro i j e
  have a := B.no_parallel _ _ ((src h i).trans (src h j).symm) e
  have q : B.deg (B.T.vert d) = 8 := by rw [h,m]
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact (gap B.toPlaneTri d l (by rw [q]; exact j.isLt) a).elim
  · exact Fin.ext l
  exact (gap B.toPlaneTri d l (by rw [q]; exact i.isLt) a.symm).elim

lemma rim (T : DartTri D V) (O : V) (d : D) (i : Fin 8) :
    verts T O d i.castSucc = point T d i := by simp [verts]

lemma endpt (T : DartTri D V) (O : V) (d : D) : verts T O d (Fin.last 8) = O := by
  unfold verts; rw [Fin.lastCases_last]

lemma all_inj (h : B.T.vert d = O) (m : B.deg O = 8) :
    Function.Injective (verts B.T O d) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact fun _ => rfl
  · intro e; rw [rim,endpt] at e; exact (ne h _ e.symm).elim
  · intro e; rw [rim,endpt] at e; exact (ne h _ e).elim
  · intro e; rw [rim,rim] at e; exact congrArg Fin.castSucc (inj h m e)

end Oct

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFanEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}


namespace Oct
variable {B : SimplePlaneTri D V} {O x y : V} {d : D}

def reps (T : DartTri D V) (d : D) : Fin 8 → D :=
  ![ray T d 1, T.twin (ray T d 1), T.twin (ray T d 3), ray T d 3,
    ray T d 5, T.twin (ray T d 5), T.twin (ray T d 7), ray T d 7]

lemma faces (h : B.T.vert d = O) (m : B.deg O = 8) (i : Fin 8) :
    B.T.vert (reps B.T d i) = verts B.T O d (fanPlan.src (i,0)) ∧
    B.T.head (reps B.T d i) = verts B.T O d (fanPlan.src (i,1)) ∧
    B.toPlaneTri.oppLeft (reps B.T d i) = verts B.T O d (fanPlan.src (i,2)) := by
  let T := B.T
  have F (j : Fin 8) :
      T.vert (ray T d j) = verts T O d 8 ∧ T.head (ray T d j) = verts T O d j.castSucc ∧
      B.toPlaneTri.oppLeft (ray T d j) = verts T O d (j+1).castSucc := by
    refine ⟨(src h j).trans (endpt _ _ _).symm,(rim _ _ _ _).symm,?_⟩
    rw [rim,point,← next h m]; exact (turnHead _ _).symm
  have R (j : Fin 8) :
      T.vert (T.twin (ray T d (j+1))) = verts T O d (j+1).castSucc ∧
      T.head (T.twin (ray T d (j+1))) = verts T O d 8 ∧
      B.toPlaneTri.oppLeft (T.twin (ray T d (j+1))) = verts T O d j.castSucc := by
    refine ⟨(F _).2.1,(flipHead _ _).trans (F _).1,?_⟩
    rw [rim,point,← prev h m j]; exact toRight _ _
  fin_cases i
  · exact F 1
  · exact R 0
  · exact R 2
  · exact F 3
  · exact F 5
  · exact R 4
  · exact R 6
  · exact F 7

lemma opposite (h : B.T.vert d = O) (m : B.deg O = 8) :
    B.T.rotVInv^[4] d = ray B.T d 4 := by
  have q : B.T.rotVInv^[4] (ray B.T d (7+1)) = ray B.T d 4 := by
    change B.T.rotVInv (B.T.rotVInv (B.T.rotVInv (B.T.rotVInv (ray B.T d (7+1))))) = _
    rw [prev h m 7]
    exact (congrArg (B.T.rotVInv^[2]) (prev h m 6)).trans
      ((congrArg B.T.rotVInv (prev h m 5)).trans (prev h m 4))
  exact q

lemma degrees (h : B.T.vert d = O) (m : B.deg O = 8) (dx : B.deg x = 5) (dy : B.deg y = 5)
    (exc : ∀ u, B.deg u ≠ 6 ↔ u = O ∨ u = x ∨ u = y)
    (p : point B.T d 0 = x) (q : point B.T d 4 = y)
    (i : Fin 9) : B.deg (verts B.T O d i) = fanPlan.deg i := by
  induction i using Fin.lastCases with
  | last => rw [endpt,m]; rfl
  | cast i =>
    rw [rim]
    by_cases e : i = 0
    · subst i; rw [p,dx]; rfl
    by_cases t : i = 4
    · subst i; rw [q,dy]; rfl
    have E : fanPlan.deg i.castSucc = 6 := by revert e t; fin_cases i <;> decide +kernel
    rw [E]; by_contra u
    rcases (exc _).mp u with l|l|l
    · exact ne h i l
    · exact e (inj h m (l.trans p.symm))
    exact t (inj h m (l.trans q.symm))

end Oct

variable {C : ContainerData} {P : PhysicalComplex C}


lemma no_fan (P : PhysicalComplex C) (O x y : GluedVert C)
    (m : (gluedPlaneTri P).deg O = 8) (dx : (gluedPlaneTri P).deg x = 5)
    (dy : (gluedPlaneTri P).deg y = 5)
    (exc : ∀ u, (gluedPlaneTri P).deg u ≠ 6 ↔ u = O ∨ u = x ∨ u = y)
    (d e : GD P) (h : (gluedDartTri P).vert d = O) (p : (gluedDartTri P).head d = x)
    (q : (gluedDartTri P).head e = y) (g : (gluedDartTri P).rotVInv^[4] d = e) : False := by
  let B := (gluedPhysPlane P).toSimplePlaneTri
  have w : Oct.point B.T d 4 = y := by
    unfold Oct.point; rw [← Oct.opposite (B := B) h m]; exact (congrArg B.T.head g).trans q
  refine fanBound (P := P) ⟨Oct.verts B.T O d,Oct.reps B.T d,fanPlan_valid,
    Oct.all_inj (B := B) h m,Oct.degrees (B := B) h m dx dy exc p w,?_,Oct.faces (B := B) h m⟩
  intro v hv
  rcases (exc v).mp hv with rfl|rfl|rfl
  · exact ⟨8,Oct.endpt _ _ _⟩
  · exact ⟨0,(Oct.rim B.T O d 0).trans p⟩
  · exact ⟨4,(Oct.rim B.T O d 4).trans w⟩

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
