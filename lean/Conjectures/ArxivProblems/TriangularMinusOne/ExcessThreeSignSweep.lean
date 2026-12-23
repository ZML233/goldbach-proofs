import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeBranchOuter

/-! ### ExcessThreeRoute -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

structure Route (B : PhysPlane D V) (x y : V) (p q : D) (k : ℕ) : Prop where
  src : B.T.vert p = x
  dst : B.T.vert q = y
  eq : B.T.head p = B.T.head q
  lo : 2 ≤ k
  hi : k+1 < B.deg (B.T.head p)
  turn : B.T.rotVInv^[k] (B.T.twin p) = B.T.twin q

variable {B : PhysPlane D V} {x y z a : V} {p q : D} {k : ℕ}

lemma Apart7.through (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y)
    (e : B.T.head p = B.T.head q) : ∃ k, Route B x y p q k := by
  have nd := T.nd; simp at nd
  have h : B.T.head (B.T.twin q) = y := by unfold DartTri.head; rw [B.T.twin_invol,hq]
  obtain ⟨i,l,r,ei⟩ := outer_slot B hp (Ne.symm nd.1.1) T.xy ⟨B.T.twin q,e.symm,h⟩
  exact ⟨i,hp,hq,e,l,r,B.no_parallel _ _ (by rw [vert_rotVInv_iter]; exact e) (ei.trans h.symm)⟩

lemma Apart7.reg (T : Apart7 B x y z) (xa : B.toPlaneTri.adj x a) :
    B.deg a = 5 ∨ B.deg a = 6 := by
  have h := T.d5 a
  have n : ¬ 6 < B.deg a := fun ha => T.independent x (by simp [T.pos]) a
    (B.mem_posVerts_iff.mpr ha) xa
  omega

namespace Route

lemma rev (R : Route B x y p q k) : Route B y x q p (B.deg (B.T.head p)-k) := by
  have := R.lo; have := R.hi
  refine ⟨R.dst,R.src,R.eq.symm,by omega,by rw [← R.eq]; omega,?_⟩
  rw [← R.turn,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
  exact rotVInv_pow_deg B.toPlaneTri (B.T.twin p)

lemma across (R : Route B x y p q k) (e : k = 2) :
    B.toPlaneTri.oppLeft p = B.toPlaneTri.oppRight q := by
  have h := R.turn; rw [e] at h
  change B.T.rotVInv (B.T.rotVInv (B.T.twin p)) = B.T.twin q at h
  have u : B.T.rotVInv (B.T.twin p) = B.T.rotV (B.T.twin q) := by
    rw [← h,B.T.rotV_rotVInv]
  have s := congrArg B.T.head u
  unfold DartTri.rotVInv DartTri.rotV DartTri.head at s
  rw [B.T.twin_invol,B.T.twin_invol,← B.T.vert_nextF] at s
  exact s

lemma other (R : Route B x y p q k) (T : Apart7 B x y z)
    (xa : B.toPlaneTri.adj x a) (ya : B.toPlaneTri.adj y a) (ne : B.T.head p ≠ a) :
    (k = 2 ∧ a = B.toPlaneTri.oppLeft p) ∨
    (B.deg (B.T.head p)-k = 2 ∧ a = B.toPlaneTri.oppRight p) := by
  let d := B.T.twin p
  let e := B.T.twin q
  have n : d ≠ e := by
    intro he
    have h := congrArg B.T.twin he
    unfold d e at h; rw [B.T.twin_invol,B.T.twin_invol] at h
    have nd := T.nd; simp at nd
    exact nd.1.1 (R.src.symm.trans ((congrArg B.T.vert h).trans R.dst))
  have link := T.link ⟨p,R.src,rfl⟩ ⟨q,R.dst,R.eq.symm⟩ xa ya ne
  have L := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp R.src rfl xa link
  have M := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp R.dst R.eq.symm ya link
  have left : ∀ t, B.toPlaneTri.oppLeft t = B.T.head (B.T.rotVInv (B.T.twin t)) := by
    intro t; unfold PlaneTri.oppLeft DartTri.rotVInv DartTri.head
    rw [B.T.twin_invol,← B.T.vert_nextF]; rfl
  have right : ∀ t, B.toPlaneTri.oppRight t = B.T.head (B.T.rotV (B.T.twin t)) := by
    intro t; unfold PlaneTri.oppRight DartTri.rotV DartTri.head; rw [B.T.twin_invol]
  rw [left,right] at L M
  have vv : B.T.vert d = B.T.vert e := R.eq
  have diff : ∀ s t, B.T.vert s = B.T.vert t → B.T.head s = a → B.T.head t = a → s = t :=
    fun s t v u w => B.no_parallel s t v (u.trans w.symm)
  have l := R.lo; have r := R.hi
  have fwd : B.T.rotVInv d = B.T.rotV e → k = 2 := by
    intro h
    have eq : B.T.rotVInv^[2] d = e := by
      change B.T.rotVInv (B.T.rotVInv d) = e
      rw [h,B.T.rotVInv_rotV]
    exact Slit.idx_eq B.toPlaneTri d (show k < B.deg (B.T.head p) by omega) (show 2 < B.deg (B.T.head p) by omega) (R.turn.trans eq.symm)
  have back : B.T.rotV d = B.T.rotVInv e → B.deg (B.T.head p)-k = 2 := by
    intro h
    have eq : B.T.rotVInv^[2] e = d := by
      change B.T.rotVInv (B.T.rotVInv e) = d
      rw [← h,B.T.rotVInv_rotV]
    exact Slit.idx_eq B.toPlaneTri e (by change _ < B.deg (B.T.head q); rw [← R.eq]; omega)
      (by change _ < B.deg (B.T.head q); rw [← R.eq]; omega) (R.rev.turn.trans eq.symm)
  rcases L with h|h <;> rcases M with m|m
  · have E := diff _ _ (by rw [vert_rotVInv,vert_rotVInv]; exact vv) h.symm m.symm
    apply False.elim; apply n
    simpa only [B.T.rotV_rotVInv] using congrArg B.T.rotV E
  · exact .inl ⟨fwd (diff _ _ (by rw [vert_rotVInv,B.T.vert_rotV]; exact vv) h.symm m.symm),
      h.trans (left _).symm⟩
  · exact .inr ⟨back (diff _ _ (by rw [B.T.vert_rotV,vert_rotVInv]; exact vv) h.symm m.symm),
      h.trans (right _).symm⟩
  · have E := diff _ _ (by rw [B.T.vert_rotV,B.T.vert_rotV]; exact vv) h.symm m.symm
    apply False.elim; apply n
    simpa only [B.T.rotVInv_rotV] using congrArg B.T.rotVInv E

end Route

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRoutePair -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {k : ℕ} {i j : Seven}


def shot (T : DartTri D V) (p : D) (i : Seven) := T.rotVInv^[i.val] p

lemma shot_vert (T : DartTri D V) (p : D) (i : Seven) : T.vert (shot T p i) = T.vert p :=
  vert_rotVInv_iter _ _ _

lemma shot_index (B : PhysPlane D V) (hp : B.T.vert p = x) (hq : B.T.vert q = x)
    (dx : B.deg x = 7) : ∃ i, shot B.T p i = q := by
  obtain ⟨i,hi,eq⟩ := rotVInv_trans B.toPlaneTri p q (hp.trans hq.symm)
  rw [hp,dx] at hi; exact ⟨⟨i,hi⟩,eq⟩

lemma shot_nbr (B : PhysPlane D V) (hp : B.T.vert p = x) (dx : B.deg x = 7)
    (i j : Seven) : nbr7 B.T (shot B.T p i) j = nbr7 B.T p (i+j) := by
  unfold nbr7 shot; rw [rotVInv_add_fin7' B.toPlaneTri dx hp,add_comm j i]

def Good (B : PhysPlane D V) (p : D) (k : ℕ) : Prop :=
  k = 2 ∨ (k = 3 ∧ B.deg (B.T.head p) = 6)

theorem Apart7.choose (T : Apart7 B x y z) (h : Overlap B x y) :
    ∃ p q k, Route B x y p q k ∧ Good B p k := by
  obtain ⟨a,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := h
  obtain ⟨k,R⟩ := T.through hp hq (ep.trans eq.symm)
  by_cases g : Good B p k
  · exact ⟨p,q,k,R,g⟩
  have r := T.reg (a := B.T.head p) ⟨p,hp,rfl⟩
  have E : B.deg (B.T.head p) - k = 2 := by
    have := R.lo; have := R.hi; unfold Good at g; omega
  have across := R.rev.across E
  let p' := shot B.T p 1
  let q' := shot B.T q 6
  have s : B.T.vert p' = x := (shot_vert B.T p 1).trans hp
  have t : B.T.vert q' = y := (shot_vert B.T q 6).trans hq
  have e : B.T.head p' = B.T.head q' := by
    exact (oppRight_eq_nbr7 B.toSimplePlaneTri T.dx hp 0).symm.trans
      (across.symm.trans (oppLeft_eq_nbr7 B.toSimplePlaneTri T.dy hq 0))
  obtain ⟨j,S⟩ := T.through s t e
  have ne : B.T.head p' ≠ a := by
    rw [← ep]; exact fun h => (by decide : (1 : Seven) ≠ 0)
      (nbr7_inj B.toSimplePlaneTri T.dx hp h)
  rcases S.other T ⟨p,hp,ep⟩ ⟨q,hq,eq⟩ ne with h|⟨_,u⟩
  · exact ⟨p',q',j,S,.inl h.1⟩
  have bad : nbr7 B.T p 0 = nbr7 B.T p (1+1) :=
    ep.trans (u.trans (oppRight_eq_nbr7 B.toSimplePlaneTri T.dx hp 1))
  exact ((by decide : (0 : Seven) ≠ 1+1) (nbr7_inj B.toSimplePlaneTri T.dx hp bad)).elim

def shared (i j : Seven) (k : ℕ) (m n : Seven) : Prop :=
  (m = i ∧ n = j) ∨ (k = 2 ∧ m = i+6 ∧ n = j+1)

lemma Route.pair (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y)
    (R : Route B x y (shot B.T p i) (shot B.T q j) k)
    (g : Good B (shot B.T p i) k) (m n : Seven) :
    nbr7 B.T p m = nbr7 B.T q n ↔ shared i j k m n := by
  have e : nbr7 B.T p i = nbr7 B.T q j := R.eq
  have side : k = 2 → nbr7 B.T p (i+6) = nbr7 B.T q (j+1) := fun h =>
    (oppLeft_eq_nbr7 B.toSimplePlaneTri T.dx hp i).symm.trans
      ((R.across h).trans (oppRight_eq_nbr7 B.toSimplePlaneTri T.dy hq j))
  constructor
  · intro eq
    by_cases ne : nbr7 B.T p i = nbr7 B.T p m
    · exact .inl ⟨nbr7_inj B.toSimplePlaneTri T.dx hp ne.symm,
        nbr7_inj B.toSimplePlaneTri T.dy hq (eq.symm.trans (ne.symm.trans e))⟩
    have xa := nbr7_adj_center' B.toSimplePlaneTri hp m
    have ya := nbr7_adj_center' B.toSimplePlaneTri hq n
    rw [← eq] at ya
    rcases R.other T xa ya ne with ⟨h,a⟩|⟨bad,_⟩
    · have E := a.trans (oppLeft_eq_nbr7 B.toSimplePlaneTri T.dx hp i)
      exact .inr ⟨h,nbr7_inj B.toSimplePlaneTri T.dx hp E,
        nbr7_inj B.toSimplePlaneTri T.dy hq (eq.symm.trans (E.trans (side h)))⟩
    have := T.d5 (B.T.head (shot B.T p i)); unfold Good at g; omega
  · rintro (⟨rfl,rfl⟩|⟨h,rfl,rfl⟩)
    · exact e
    · exact side h

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLabels -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}


abbrev Bits := Seven → Bool
abbrev Label := Fin 21
def qa (i : Seven) : Label := ⟨i.val,by omega⟩
def xb (i : Seven) : Label := ⟨7+i.val,by omega⟩
def yc (i : Seven) : Label := ⟨14+i.val,by omega⟩

structure Signs (B : PhysPlane D V) (p q s : D) (Q X Y : Bits) : Prop where
  first : ∀ i, Q i ↔ B.deg (nbr7 B.T p i) < 6
  second : ∀ i, X i ↔ B.deg (nbr7 B.T q i) < 6 ∧ ¬ B.toPlaneTri.adj (B.T.vert p) (nbr7 B.T q i)
  third : ∀ i, Y i ↔ B.deg (nbr7 B.T s i) < 6 ∧ ¬ B.toPlaneTri.adj (B.T.vert p) (nbr7 B.T s i) ∧
    ¬ B.toPlaneTri.adj (B.T.vert q) (nbr7 B.T s i)

def labels (N : List Label) (W : Seven → Label) (i : Seven) := N.contains (W i)

lemma encode (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y)
    (hs : B.T.vert s = z) (da : B.deg a < 6) :
    ∃ n : Label,
      (∀ i, qa i = n ↔ nbr7 B.T p i = a) ∧
      (∀ i, xb i = n ↔ nbr7 B.T q i = a ∧ ¬ B.toPlaneTri.adj x a) ∧
      (∀ i, yc i = n ↔ nbr7 B.T s i = a ∧ ¬ B.toPlaneTri.adj x a ∧ ¬ B.toPlaneTri.adj y a) := by
  have A := adj_center_iff_nbr7' B.toSimplePlaneTri T.dx hp a
  have C := adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hq a
  have E := adj_center_iff_nbr7' B.toSimplePlaneTri T.dz hs a
  have codes : ∀ i k : Seven, (qa i = qa k ↔ i = k) ∧ (xb i = xb k ↔ i = k) ∧
      (yc i = yc k ↔ i = k) ∧ qa i ≠ xb k ∧ qa i ≠ yc k ∧ xb i ≠ qa k ∧
      xb i ≠ yc k ∧ yc i ≠ qa k ∧ yc i ≠ xb k := by decide
  by_cases xa : B.toPlaneTri.adj x a
  · obtain ⟨j,hj⟩ := A.mp xa
    refine ⟨qa j,?_,?_,?_⟩
    · intro i; rw [← hj,(nbr7_inj B.toSimplePlaneTri T.dx hp).eq_iff,(codes i j).1]
    · intro i; simp [xa,(codes i j).2.2.2.2.2.1]
    · intro i; simp [xa,(codes i j).2.2.2.2.2.2.2.1]
  have np : ∀ i, nbr7 B.T p i ≠ a := fun i e => xa (A.mpr ⟨i,e⟩)
  by_cases ya : B.toPlaneTri.adj y a
  · obtain ⟨j,hj⟩ := C.mp ya
    refine ⟨xb j,?_,?_,?_⟩
    · intro i; simp [np i,(codes i j).2.2.2.1]
    · intro i; simp only [xa,not_false_eq_true,and_true]; rw [← hj,
        (nbr7_inj B.toSimplePlaneTri T.dy hq).eq_iff,(codes i j).2.1]
    · intro i; simp [ya,(codes i j).2.2.2.2.2.2.2.2]
  have nq : ∀ i, nbr7 B.T q i ≠ a := fun i e => ya (C.mpr ⟨i,e⟩)
  obtain ⟨j,hj⟩ := E.mp (((T.cover da).resolve_left xa).resolve_left ya)
  refine ⟨yc j,?_,?_,?_⟩
  · intro i; simp [np i,(codes i j).2.2.2.2.1]
  · intro i; simp [nq i,(codes i j).2.2.2.2.2.2.1]
  · intro i; simp only [xa,ya,not_false_eq_true,and_true]; rw [← hj,
      (nbr7_inj B.toSimplePlaneTri T.dz hs).eq_iff,(codes i j).2.2.1]

lemma ordered3 (a b c : Label) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ ∀ n, n ∈ [i,j,k] ↔ n ∈ [a,b,c] := by
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact ⟨a,b,c,ab,bc,fun _ => Iff.rfl⟩
    rcases le_total a c with ac|ca
    · exact ⟨a,c,b,ac,cb,by simp [or_comm]⟩
    exact ⟨c,a,b,ca,ab,by simp [or_left_comm,or_comm]⟩
  rcases le_total a c with ac|ca
  · exact ⟨b,a,c,ba,ac,by simp [or_left_comm,or_comm]⟩
  rcases le_total b c with bc|cb
  · exact ⟨b,c,a,bc,ca,by simp [or_left_comm,or_comm]⟩
  exact ⟨c,b,a,cb,ba,by simp [or_left_comm,or_comm]⟩

lemma signs (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y)
    (hs : B.T.vert s = z) : ∃ i j k : Label, i ≤ j ∧ j ≤ k ∧
    Signs B p q s (labels [i,j,k] qa) (labels [i,j,k] xb) (labels [i,j,k] yc) := by
  rcases excess_three_neg B T.hp with ⟨a,b,_,ha,_⟩|⟨a,b,c,_,_,_,ha,hb,hc,ng⟩
  · have := T.d5 a; omega
  obtain ⟨u,ua,ub,uc⟩ := encode T hp hq hs (show B.deg a < 6 by omega)
  obtain ⟨v,va,vb,vc⟩ := encode T hp hq hs (show B.deg b < 6 by omega)
  obtain ⟨w,wa,wb,wc⟩ := encode T hp hq hs (show B.deg c < 6 by omega)
  obtain ⟨i,j,k,ij,jk,h⟩ := ordered3 u v w
  have eq : ∀ W t, labels [i,j,k] W t ↔ W t = u ∨ W t = v ∨ W t = w := by
    intro W t; rw [labels,List.contains_iff_mem,h]; simp
  have neg : ∀ t, B.deg t < 6 ↔ t = a ∨ t = b ∨ t = c := by
    intro t; rw [← B.mem_negVerts_iff,ng]; simp
  refine ⟨i,j,k,ij,jk,?_,?_,?_⟩
  · intro t; rw [eq,ua,va,wa,neg]
  · intro t; rw [eq,ub,vb,wb,neg,hp]; grind only
  · intro t; rw [eq,uc,vc,wc,neg,hp,hq]; grind only

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSignCount -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}


def hits (Q : Bits) := (List.finRange 7).filter Q

lemma hit {i : Seven} : i ∈ hits Q ↔ Q i := by simp [hits]

def points (T : DartTri D V) (p : D) (Q : Bits) := (hits Q).map (nbr7 T p)

lemma pt {T : DartTri D V} : a ∈ points T p Q ↔ ∃ i, Q i ∧ nbr7 T p i = a := by
  simp only [points,List.mem_map,hit]

lemma Signs.covers (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (hp : B.T.vert p = x) (hq : B.T.vert q = y) (hs : B.T.vert s = z) (da : B.deg a < 6) :
    a ∈ points B.T p Q ++ points B.T q X ++ points B.T s Y := by
  simp only [List.mem_append,pt]
  by_cases xa : B.toPlaneTri.adj x a
  · obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dx hp a).mp xa
    exact .inl (.inl ⟨i,(R.first _).mpr da,rfl⟩)
  by_cases ya : B.toPlaneTri.adj y a
  · obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hq a).mp ya
    exact .inl (.inr ⟨i,(R.second _).mpr ⟨da,by rwa [hp]⟩,rfl⟩)
  obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dz hs a).mp
    (((T.cover da).resolve_left xa).resolve_left ya)
  exact .inr ⟨i,(R.third _).mpr ⟨da,by rwa [hp],by rwa [hq]⟩,rfl⟩

lemma Signs.rest (R : Signs B p q s Q X Y) (ha : a ∈ points B.T q X ++ points B.T s Y) :
    B.deg a < 6 ∧ ¬ B.toPlaneTri.adj (B.T.vert p) a := by
  simp only [List.mem_append,pt] at ha
  rcases ha with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
  · exact (R.second _).mp h
  · have u := (R.third _).mp h; exact ⟨u.1,u.2.1⟩

lemma points_nodup (Q : Bits) (hp : B.T.vert p = x) (dx : B.deg x = 7) :
    (points B.T p Q).Nodup :=
  ((List.nodup_finRange 7).filter Q).map (nbr7_inj B.toSimplePlaneTri dx hp)

lemma Signs.nd (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (hq : B.T.vert q = y) (hs : B.T.vert s = z) :
    (points B.T q X ++ points B.T s Y).Nodup := by
  refine List.nodup_append.mpr ⟨points_nodup _ hq T.dy,points_nodup _ hs T.dz,?_⟩
  intro a ha b hb eq
  obtain ⟨i,hi,rfl⟩ := pt.mp ha
  obtain ⟨j,hj,rfl⟩ := pt.mp hb
  exact ((R.third _).mp hj).2.2 (by rw [hq,← eq]; exact nbr7_adj_center' B.toSimplePlaneTri hq i)

lemma Signs.count (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (hp : B.T.vert p = x) (hq : B.T.vert q = y) (hs : B.T.vert s = z) :
    (hits Q).length + (hits X).length + (hits Y).length = 3 := by
  let L := points B.T p Q ++ (points B.T q X ++ points B.T s Y)
  have nd : L.Nodup := by
    refine List.nodup_append.mpr ⟨points_nodup _ hp T.dx,R.nd T hq hs,?_⟩
    intro a ha b hb e
    obtain ⟨i,hi,rfl⟩ := pt.mp ha
    exact (R.rest hb).2 (by rw [hp,← e]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
  have eq : L.toFinset = B.negVerts := by
    ext a; rw [List.mem_toFinset,B.mem_negVerts_iff]
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := pt.mp h
        exact (R.first _).mp hi
      · exact (R.rest h).1
    · intro h; simpa only [L,List.append_assoc] using R.covers T hp hq hs h
  rcases excess_three_neg B T.hp with ⟨a,b,_,ha,_⟩|⟨a,b,c,ab,ac,bc,_,_,_,ng⟩
  · have := T.d5 a; omega
  have n : L.toFinset.card = 3 := by rw [eq,ng]; simp [ab,ac,bc]
  rw [List.toFinset_card_of_nodup nd] at n
  simpa only [L,points,List.length_append,List.length_map,add_assoc] using n

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSignSweep -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}


def bg (Q : Bits) (i : Seven) : ℕ := if Q i then 5 else 6

def test (j : Seven) (l r : ℕ) (Q X Y : Bits) : Bool :=
  let U := hits X
  let W := hits Y
  !(ordered U && ordered W) ||
    decide (sweep (run7 fun i => joint j l r U W (bg Q) i ++ [1]) 0 = ((0,0),-2))

lemma Signs.degree (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (hp : B.T.vert p = x) (i : Seven) : B.deg (nbr7 B.T p i) = bg Q i := by
  have := T.reg (nbr7_adj_center' B.toSimplePlaneTri hp i)
  have h := R.first i
  unfold bg; split_ifs <;> grind only

lemma Signs.whole (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (hp : B.T.vert p = x) (hq : B.T.vert q = y) (hs : B.T.vert s = z) :
    (x :: ((points B.T q X ++ points B.T s Y) ++
      y :: z :: (List.finRange 7).map (nbr7 B.T p))).Nodup := by
  let L := points B.T q X ++ points B.T s Y
  let K := (List.finRange 7).map (nbr7 B.T p)
  have nd := T.nd; simp at nd
  have off : ∀ a ∈ L, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ∉ K := by
    intro a ha
    obtain ⟨d,n⟩ := R.rest ha
    have dx := T.dx; have dy := T.dy; have dz := T.dz
    refine ⟨fun e => by rw [e] at d; omega,fun e => by rw [e] at d; omega,
      fun e => by rw [e] at d; omega,?_⟩
    intro h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact n (by rw [hp]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
  have nk : ∀ a ∈ K, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
    intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have e := nbr7_adj_center' B.toSimplePlaneTri hp i
    exact ⟨(p3_ne (G := B) e).symm,fun h => T.xy (h ▸ e),fun h => T.zx (B.toPlaneTri.adj_symm (h ▸ e))⟩
  have nK : K.Nodup := (List.nodup_finRange 7).map (nbr7_inj B.toSimplePlaneTri T.dx hp)
  change (x :: (L ++ y :: z :: K)).Nodup
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons]
  have nL : L.Nodup := R.nd T hq hs
  grind only

set_option maxHeartbeats 1500000 in
lemma Signs.sweep_test (R : Signs B p q s Q X Y) (T : Apart7 B x y z)
    (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri)
    (A : Route B x y p q l) (E : Route B x z (shot B.T p j) s r)
    (ord : j = 0 → l < r) : test j l r Q X Y := by
  unfold test
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  by_cases o : ordered (hits X) && ordered (hits Y)
  · right
    obtain ⟨ox,oy⟩ := Bool.and_eq_true _ _ |>.mp o
    let f := shot B.T p
    let u := B.T.twin q
    let v := B.T.twin s
    have d : ∀ i, B.deg (B.T.head (f i)) = bg Q i := R.degree T A.src
    have x0 : B.T.head u = y := by unfold u DartTri.head; rw [B.T.twin_invol,A.dst]
    have y0 : B.T.head v = z := by unfold v DartTri.head; rw [B.T.twin_invol,E.dst]
    have sx : (List.map (ray B.T u) (hits X)).map B.T.head = points B.T q X := by
      simp only [points,List.map_map,Function.comp_def,ray,u,B.T.twin_invol]; rfl
    have sy : (List.map (ray B.T v) (hits Y)).map B.T.head = points B.T s Y := by
      simp only [points,List.map_map,Function.comp_def,ray,v,B.T.twin_invol]; rfl
    have sk : ((List.finRange 7).map f).map B.T.head = (List.finRange 7).map (nbr7 B.T p) :=
      List.map_map
    have H := @outer D V G f j l r x u v
    have ht : G.T = B.T := congrArg PlaneTri.T hG
    have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
    rw [ht,hd] at H
    have dl := A.lo; have dr := E.lo
    have al : l < B.deg (B.T.head (f 0)) := Nat.lt_of_succ_lt A.hi
    have ar : r < B.deg (B.T.head (f j)) := Nat.lt_of_succ_lt E.hi
    have sr : ∀ i, B.T.vert (f i) = x := fun i => (shot_vert B.T p i).trans A.src
    have rot : ∀ i, B.T.rotVInv (f i) = f (i+1) := by
      intro i; rw [add_comm i 1]; exact rotVInv_add_fin7' B.toPlaneTri T.dx A.src 1 i
    specialize H sr rot (nbr7_inj B.toSimplePlaneTri T.dx A.src) A.turn E.turn
      (by omega) (by omega) al ar ord (by rw [x0,T.dy]) (by rw [y0,T.dz]) (hits X) (hits Y) ox oy
    simp only [List.map_append,sx,sy,List.map_cons,List.map_nil,x0,y0,sk,d] at H
    apply H
    · intro t ht'
      have m := List.mem_map_of_mem (f := B.T.head) ht'
      rw [List.map_append,sx,sy] at m
      have := (R.rest m).1; have := T.d5 (B.T.head t); omega
    · exact R.whole T A.src A.dst E.dst
    · intro a ha
      rcases T.toTriple7.only ha with h|h|h|h
      · simp [h]
      · simp [h]
      · simp [h]
      have w := R.covers T A.src A.dst E.dst (B.mem_negVerts_iff.mp h)
      simp only [List.mem_append,List.mem_cons] at w ⊢
      rcases w with (h|h)|h
      · obtain ⟨i,_,rfl⟩ := pt.mp h
        exact .inr (.inr (.inr (List.mem_map.mpr ⟨i,by simp,rfl⟩)))
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr h))
  · left; simpa using o

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux
