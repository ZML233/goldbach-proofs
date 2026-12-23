import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeVerified

/-! ### ExcessThreeCone -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}


structure Cone (B : PhysPlane D V) (x y z : V) (p q s : D) (c : Layout) : Prop where
  T : Apart7 B x y z
  A : Route B x y p q c.l
  E : Route B x z (shot B.T p c.j) s c.r
  F : View B p q s c
  choice : shape c.j c.l c.r
  gl : Good B p c.l
  gr : c.j ≠ 0 → Good B (shot B.T p c.j) c.r
  common : c.j = 0 → c.d = 0 ∧ c.e = 0 ∧ c.t = 2 ∧ B.deg (B.T.head p) = 6

namespace Cone
variable {c : Layout} (P : Cone B x y z p q s c)
include P

set_option maxHeartbeats 1500000 in
lemma feasible (R : Signs B p q s Q X Y) : plausible c.j c.l c.r Q X Y := by
  have hp := P.A.src
  have hq := P.A.dst
  have hs := P.E.dst
  have xout : ∀ i k, c.qx i k → ¬ X k := by
    intro i k a h
    exact ((R.second k).mp h).2 (by rw [hp,← (P.F.qx _ _).mp a]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
  have yout : ∀ i k, c.qy i k → ¬ Y k := by
    intro i k a h
    exact ((R.third k).mp h).2.1 (by rw [hp,← (P.F.qy _ _).mp a]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
  have x0 := xout 0 0 ((P.F.qx _ _).mpr P.A.eq)
  have y0 := yout c.j 0 ((P.F.qy _ _).mpr P.E.eq)
  have x1 : c.l = 2 → ¬ X 1 := fun e => xout 6 1 (by simp [Layout.qx,rel,e])
  have y1 : c.r = 2 → ¬ Y 1 := fun e => yout (c.j+6) 1 (by simp [Layout.qy,rel,e])
  have n0 : c.l = 3 → ¬ Q 0 := by
    intro e h; have u : B.deg (B.T.head p) < 6 := (R.first _).mp h
    have g := P.gl; unfold Good at g; omega
  have nj : c.r = 3 → ¬ Q c.j := by
    intro e h
    have u : B.deg (B.T.head (shot B.T p c.j)) < 6 := (R.first _).mp h
    have ne : c.j ≠ 0 := by have := P.choice; unfold shape at this; grind only
    have g := P.gr ne; unfold Good at g; omega
  have count := R.count P.T hp hq hs
  have sh := P.choice; unfold shape at sh
  unfold plausible
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  split_ifs with j0
  · obtain ⟨d,e,t,deg⟩ := P.common j0
    have y6 := yout 1 6 (by
      have r4 : c.r = 4 := by grind only
      simp [Layout.qy,rel,r4,j0])
    have yy : ¬ Y 1 := by
      intro hy
      have a : c.xy 6 1 := by simp [Layout.xy,rel,d,e,t]
      exact ((R.third 1).mp hy).2.2 (by rw [hq,← (P.F.xy _ _).mp a]; exact nbr7_adj_center' B.toSimplePlaneTri hq 6)
    have nq : ¬ Q 0 := by
      intro h; have u : B.deg (B.T.head p) < 6 := (R.first _).mp h
      omega
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
    grind
  · simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
    grind

lemma pass (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri) :
    ∃ Q X Y : Bits, Signs B p q s Q X Y ∧
    (if c.j = 0 then clear ⟨c.j,c.l,c.r,0,0,2⟩ Q X Y
    else clear ⟨c.j,c.l,c.r,0,0,0⟩ Q X Y &&
      (List.finRange 7).all fun d => (List.finRange 7).all fun e =>
        [2,3].all fun t =>
          let f := Layout.mk c.j c.l c.r d e t
          !ok f X Y || !testLeft f Q X Y || !testRight f Q X Y || clear f Q X Y) := by
  obtain ⟨a,b,k,ab,bk,S⟩ := signs P.T P.A.src P.A.dst P.E.dst
  have order : c.j = 0 → c.l < c.r := by
    have := P.choice; unfold shape at this; grind
  exact ⟨_,_,_,S,proven _ _ _ P.choice a b k ab bk (P.feasible S)
    (S.sweep_test P.T G hG P.A P.E order)⟩

end Cone

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeReroot -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas.Cone

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}

variable {c : Layout}
variable (P : Cone B x y z p q s c)
include P


lemma left (R : Signs B p q s Q X Y)
    (L : Route B y z (shot B.T q c.d) (shot B.T s c.e) c.t)
    (d : c.d ≠ 0) (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri) :
    testLeft c Q X Y := by
  have hp := P.A.src
  have hq := P.A.dst
  have hs := P.E.dst
  have T := P.T
  have S : Signs B q p (shot B.T s c.e) (leftSigns c Q X)
      (fun i => Q i && !domain c.qx i) (fun i => Y (c.e+i)) := by
    refine ⟨R.left P.F hp T.dx,?_,?_⟩
    · intro i; simp only [Bool.and_eq_true,Bool.not_eq_true',R.first,hq]
      rw [← dom P.F.qx hq T.dy]; simp
    · intro i; rw [R.third,shot_nbr B hs T.dz]; tauto
  have H := S.sweep_test T.swap.rot G hG P.A.rev L (fun e => (d e).elim)
  have w : B.deg (B.T.head p) = bg Q 0 := R.degree T hp 0
  rw [w] at H; exact H

lemma right (R : Signs B p q s Q X Y)
    (L : Route B y z (shot B.T q c.d) (shot B.T s c.e) c.t)
    (e : c.e ≠ 0) (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri) :
    testRight c Q X Y := by
  have hp := P.A.src
  have hq := P.A.dst
  have hs := P.E.dst
  have T := P.T
  have S : Signs B s (shot B.T p c.j) (shot B.T q c.d) (rightSigns c Q X Y)
      (fun i => Q (c.j+i) && !domain c.qy (c.j+i))
      (fun i => X (c.d+i) && !domain c.xy (c.d+i)) := by
    refine ⟨R.right P.F hp T.dx hq T.dy,?_,?_⟩
    · intro i; simp only [Bool.and_eq_true,Bool.not_eq_true',R.first,hs,shot_nbr B hp T.dx]
      rw [← dom P.F.qy hs T.dz]; simp
    · intro i; simp only [Bool.and_eq_true,Bool.not_eq_true',R.second,hs,shot_nbr B hq T.dy,shot_vert]
      rw [← dom P.F.xy hs T.dz]; simp; tauto
  have H := S.sweep_test T.rot.rot G hG P.E.rev L.rev (fun h => (e h).elim)
  have u : B.deg (B.T.head (shot B.T p c.j)) = bg Q c.j := R.degree T hp c.j
  have v : B.deg (B.T.head (shot B.T q c.d)) = bg (leftSigns c Q X) c.d := by
    change B.deg (nbr7 B.T q c.d) = _
    have := T.rot.reg (nbr7_adj_center' B.toSimplePlaneTri hq c.d)
    have h := R.left P.F hp T.dx c.d
    unfold bg; split_ifs <;> grind only
  rw [u,v] at H; exact H

end Atlas.Cone

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeConeEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas.Cone

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}

variable {c : Layout}
variable (P : Cone B x y z p q s c)
include P


lemma simple (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri)
    (small : c.j ≠ 0 → c.d = 0 ∧ c.e = 0 ∧ c.t = 0) : False := by
  obtain ⟨Q,X,Y,R,H⟩ := P.pass G hG
  have Bk := R.block P.F P.T P.A.src P.A.dst P.E.dst
  split_ifs at H with j
  · obtain ⟨d,e,t,_⟩ := P.common j
    have eq : Layout.mk c.j c.l c.r 0 0 2 = c := by
      conv => rhs; change Layout.mk c.j c.l c.r c.d c.e c.t; rw [d,e,t]
    rw [eq] at H; exact Bk H
  · obtain ⟨d,e,t⟩ := small j
    have eq : Layout.mk c.j c.l c.r 0 0 0 = c := by
      conv => rhs; change Layout.mk c.j c.l c.r c.d c.e c.t; rw [d,e,t]
    rw [Bool.and_eq_true,eq] at H; exact Bk H.1

lemma triangle (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri)
    (L : Route B y z (shot B.T q c.d) (shot B.T s c.e) c.t)
    (g : Good B (shot B.T q c.d) c.t)
    (no : ∀ a, B.toPlaneTri.adj x a → B.toPlaneTri.adj y a → B.toPlaneTri.adj z a → False)
    (j : c.j ≠ 0) : False := by
  obtain ⟨Q,X,Y,R,H⟩ := P.pass G hG
  have hp := P.A.src
  have hq := P.A.dst
  have hs := P.E.dst
  have T := P.T
  have dx := T.dx; have dy := T.dy; have dz := T.dz
  have ny : ∀ i, domain c.xy i → ¬ domain (flipR c.qx) i := by
    intro i a b
    exact no _ ((dom (flipped P.F.qx) hp dx _).mp b) (nbr7_adj_center' B.toSimplePlaneTri hq i)
      ((dom P.F.xy hs dz i).mp a)
  have nz : ∀ i, domain (flipR c.xy) i → ¬ domain (flipR c.qy) i ∧ ¬ Y i := by
    intro i a
    have h := (dom (flipped P.F.xy) hq dy _).mp a
    exact ⟨fun b => no _ ((dom (flipped P.F.qy) hp dx _).mp b) h
      (nbr7_adj_center' B.toSimplePlaneTri hs i),fun w => ((R.third _).mp w).2.2 (by rwa [hq])⟩
  have d : c.d ≠ 0 := by
    intro d
    have ed : nbr7 B.T q c.d = B.T.head p := by rw [d]; exact P.A.eq.symm
    exact no _ ⟨p,hp,rfl⟩ ⟨q,hq,P.A.eq.symm⟩ ⟨_,L.dst,L.eq.symm.trans ed⟩
  have e : c.e ≠ 0 := by
    intro e
    have ee : nbr7 B.T s c.e = B.T.head (shot B.T p c.j) := by rw [e]; exact P.E.eq.symm
    exact no _ ⟨_,P.E.src,rfl⟩ ⟨_,L.src,L.eq.trans ee⟩ ⟨s,hs,P.E.eq.symm⟩
  have h3 : c.t = 3 → ¬ X c.d := by
    intro t h
    have bad : B.deg (B.T.head (shot B.T q c.d)) < 6 := ((R.second _).mp h).1
    unfold Good at g; omega
  have nice : ok c X Y := by
    simp only [ok,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,Bool.not_eq_true',
      List.all_eq_true,List.mem_finRange,forall_const]
    refine ⟨⟨⟨d,e⟩,by grind⟩,fun i => ?_⟩
    have := ny i; have := nz i; grind
  rw [ite_eq_right j,Bool.and_eq_true] at H
  have Hd := List.all_eq_true.mp H.2 c.d (by simp)
  have He := List.all_eq_true.mp Hd c.e (by simp)
  have ht : c.t ∈ [2,3] := by simp; unfold Good at g; tauto
  have Ht := List.all_eq_true.mp He c.t ht
  have le := P.left R L d G hG
  have ri := P.right R L e G hG
  apply R.block P.F T hp hq hs
  simpa only [nice,le,ri,Bool.not_true,Bool.false_or] using Ht

end Atlas.Cone

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeNoCommon -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}


lemma relate {i : Seven} (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y)
    (R : Route B x y (shot B.T p i) (shot B.T q j) l)
    (g : Good B (shot B.T p i) l) :
    ∀ m n, rel i j l m n ↔ nbr7 B.T p m = nbr7 B.T q n := by
  intro m n
  rw [Route.pair T hp hq R g]
  rcases g with rfl|⟨rfl,_⟩ <;> simp [shared,rel]

lemma no_common (T : Apart7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri)
    (no : ∀ a, B.toPlaneTri.adj x a → B.toPlaneTri.adj y a → B.toPlaneTri.adj z a → False)
    (xy : Overlap B x y) (xz : Overlap B x z) : False := by
  have U := T.rot.swap
  obtain ⟨p,q,l,A,g⟩ := T.choose xy
  obtain ⟨v,s,r,E,h⟩ := U.choose xz
  obtain ⟨j,rfl⟩ := shot_index B A.src E.src T.dx
  have qx := relate (i := 0) (j := 0) T A.src A.dst A g
  have qy := relate (i := j) (j := 0) U A.src E.dst E h
  have conflict : ∀ i u v, rel 0 0 l i u → rel j 0 r i v → False := by
    intro i u v a b
    exact no _ (nbr7_adj_center' B.toSimplePlaneTri A.src i)
      (by rw [(qx _ _).mp a]; exact nbr7_adj_center' B.toSimplePlaneTri A.dst u)
      (by rw [(qy _ _).mp b]; exact nbr7_adj_center' B.toSimplePlaneTri E.dst v)
  have al : ∀ i k, i = 0 → k = 0 → rel 0 0 l i k := by
    rintro _ _ rfl rfl; exact (qx _ _).mpr A.eq
  have ar := (qy j 0).mpr E.eq
  have j0 : j ≠ 0 := fun e => conflict j 0 0 (al j 0 e rfl) ar
  have sh : shape j l r := by
    refine .inr ⟨j0,g.imp_right And.left,h.imp_right And.left,?_,?_⟩
    · intro hl ej; exact conflict j 1 0 (by simp [rel,hl,ej]) ar
    · intro hr ej; exact conflict 0 0 1 (al _ _ rfl rfl) (by simp [rel,hr,ej])
  by_cases yz : Overlap B y z
  · obtain ⟨u,w,t,L,k⟩ := T.rot.choose yz
    obtain ⟨d,rfl⟩ := shot_index B A.dst L.src T.dy
    obtain ⟨e,rfl⟩ := shot_index B E.dst L.dst T.dz
    have P : Cone B x y z p q s ⟨j,l,r,d,e,t⟩ :=
      ⟨T,A,E,⟨qx,qy,relate T.rot A.dst E.dst L k⟩,sh,g,fun _ => h,fun a => (j0 a).elim⟩
    exact P.triangle G hG L k no j0
  have misses : ∀ i k, rel 0 0 0 i k ↔ nbr7 B.T q i = nbr7 B.T s k := by
    intro i k
    refine ⟨by simp [rel],fun e => ?_⟩
    exact (yz ⟨_,nbr7_adj_center' B.toSimplePlaneTri A.dst i,by rw [e]; exact nbr7_adj_center' B.toSimplePlaneTri E.dst k⟩).elim
  have P : Cone B x y z p q s ⟨j,l,r,0,0,0⟩ :=
    ⟨T,A,E,⟨qx,qy,misses⟩,sh,g,fun _ => h,fun a => (j0 a).elim⟩
  exact P.simple G hG fun _ => ⟨rfl,rfl,rfl⟩

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeApartEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}


namespace Atlas

lemma aligned (T : Apart7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (A : Route B x y p q l)
    (E : Route B x z p s r) (lr : l < r) : False := by
  obtain ⟨k,K⟩ := T.rot.through A.dst E.dst (A.eq.symm.trans E.eq)
  have d := T.reg (a := B.T.head p) ⟨_,A.src,rfl⟩
  have u := A.lo; have v := E.hi; have w := K.lo; have b := K.hi
  rw [← A.eq] at b
  have hk : r-l = k := by
    apply Slit.idx_eq B.toPlaneTri (B.T.twin q)
    · change _ < B.deg (B.T.head q); rw [← A.eq]; omega
    · change _ < B.deg (B.T.head q); rw [← A.eq]; omega
    rw [K.turn,← A.turn,← Function.iterate_add_apply,Nat.sub_add_cancel lr.le,E.turn]
  have deg : B.deg (B.T.head p) = 6 := by omega
  obtain rfl : l = 2 := by omega
  obtain rfl : r = 4 := by omega
  obtain rfl : k = 2 := by omega
  have F : Route B z x s p 2 := by
    have h := E.rev; rw [deg] at h; exact h
  have view : View B p q s ⟨0,2,4,0,0,2⟩ := by
    refine ⟨relate (i := 0) (j := 0) T A.src A.dst A (.inl rfl),?_,
      relate (i := 0) (j := 0) T.rot A.dst E.dst K (.inl rfl)⟩
    intro i j
    have h := relate (i := 0) (j := 0) T.rot.rot E.dst A.src F (.inl rfl) j i
    exact ((by decide : ∀ i j, rel 0 0 4 i j ↔ rel 0 0 2 j i) i j).trans (h.trans eq_comm)
  have P : Cone B x y z p q s ⟨0,2,4,0,0,2⟩ := ⟨T,A,E,view,.inl ⟨rfl,rfl,rfl⟩,.inl rfl,
    fun n => (n rfl).elim,fun _ => ⟨rfl,rfl,rfl,deg⟩⟩
  exact P.simple G hG fun n => (n rfl).elim

lemma middle (T : Apart7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (xy : Overlap B x y) (xz : Overlap B x z) : False := by
  by_cases h : ∃ a, B.toPlaneTri.adj x a ∧ B.toPlaneTri.adj y a ∧ B.toPlaneTri.adj z a
  · obtain ⟨a,⟨p,hp,ep⟩,⟨q,hq,eq⟩,⟨s,hs,es⟩⟩ := h
    obtain ⟨l,A⟩ := T.through hp hq (ep.trans eq.symm)
    obtain ⟨r,E⟩ := T.rot.swap.through hp hs (ep.trans es.symm)
    rcases lt_trichotomy l r with g|g|g
    · exact aligned T G hG A E g
    · subst r
      have e := congrArg B.T.twin (A.turn.symm.trans E.turn)
      rw [B.T.twin_invol,B.T.twin_invol] at e
      have nd := T.nd; simp at nd
      exact nd.2 (hq.symm.trans ((congrArg B.T.vert e).trans hs))
    · exact aligned T.rot.swap G hG E A g
  exact no_common T G hG (fun a u v w => h ⟨a,u,v,w⟩) xy xz

end Atlas

theorem Apart7.impossible (T : Apart7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  by_cases xy : Overlap B x y
  · by_cases xz : Overlap B x z
    · exact Atlas.middle T G hG xy xz
    by_cases yz : Overlap B y z
    · exact Atlas.middle T.rot G hG yz xy.symm
    exact T.connected (fun h => xz h.symm) (fun h => yz h.symm)
  by_cases xz : Overlap B x z
  · by_cases yz : Overlap B y z
    · exact Atlas.middle T.rot.rot G hG xz.symm yz.symm
    exact T.rot.rot.connected yz (fun h => xy h.symm)
  exact T.rot.connected xy xz

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeB -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z : V}

lemma Triple7.adjacency (T : Triple7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : B.toPlaneTri.adj x y := by
  by_contra xy
  have sym := @B.toPlaneTri.adj_symm
  by_cases yz : B.toPlaneTri.adj y z
  · by_cases zx : B.toPlaneTri.adj z x
    · exact T.rot.no_path G hG (sym yz) zx (fun h => xy (sym h))
    exact T.rot.no_lone G hG yz (fun h => xy (sym h)) zx
  by_cases zx : B.toPlaneTri.adj z x
  · exact T.rot.rot.no_lone G hG zx (fun h => yz (sym h)) xy
  exact Apart7.impossible ⟨T,xy,yz,zx⟩ G hG

lemma Triple7.core (T : Triple7 B x y z) (h : B.toPlaneTri.isFace x y z) :
    ∃ p q r, Core7 B x y z p q r := by
  obtain ⟨p,hp,ep,op⟩ := h
  exact ⟨p,B.T.nextF p,B.T.prevF p,T,hp,by rw [B.T.vert_nextF]; exact ep,
    op,rfl,rfl,B.T.nextF_prevF _⟩

lemma triple_of_three (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.toPlaneTri.totalP = 3) :
    ∃ x y z, Triple7 B x y z := by
  have range : ∀ v ∈ B.posVerts, B.deg v = 7 ∨ B.deg v = 8 := by
    intro v hv
    have lo := B.mem_posVerts_iff.mp hv
    have hi := B.cor_bounds.2.1 v
    have ne : B.deg v ≠ 9 := fun h => no_P3_deg9 G B hG hp h
    unfold PlaneTri.defc at hi; omega
  have sum : ∀ t : ℕ, (∀ v ∈ B.posVerts, B.deg v = t) →
      (B.posVerts.card : ℤ) * (t - (6 : ℤ)) = 3 := by
    intro t h
    calc
      _ = ∑ _v ∈ B.posVerts, ((t : ℤ) - 6) := by simp [mul_sub]
      _ = ∑ v ∈ B.posVerts, B.toPlaneTri.defc v :=
        Finset.sum_congr rfl fun v hv => by rw [PlaneTri.defc,h _ hv]
      _ = 3 := by rw [B.sum_defc_posVerts_eq_totalP,hp]; rfl
  have seven : ∀ v ∈ B.posVerts, B.deg v = 7 := by
    intro v hv
    rcases range v hv with h|h
    · exact h
    have s := sum 8 (fun u hu => (range u hu).resolve_left (fun e => no_P3_87 G B hG hp h e))
    omega
  have card : B.posVerts.card = 3 := by have := sum 7 seven; omega
  obtain ⟨x,y,z,xy,xz,yz,pos⟩ := Finset.card_eq_three.mp card
  exact ⟨x,y,z,hp,seven x (by simp [pos]),seven y (by simp [pos]),seven z (by simp [pos]),
    by simp [xy,xz,yz],pos⟩

theorem prop_p3 (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.toPlaneTri.totalP = 3) :
    ∃ x y z p q r, Core7 B x y z p q r ∧
      B.deg (B.toPlaneTri.oppRight p) = 5 ∧ B.deg (B.toPlaneTri.oppRight q) = 5 ∧
      B.deg (B.toPlaneTri.oppRight r) = 5 := by
  obtain ⟨x,y,z,T⟩ := triple_of_three G B hG hp
  rcases B.three_cycle_facial x y z (T.adjacency G hG) (T.rot.adjacency G hG)
      (T.rot.rot.adjacency G hG) with h|h
  · obtain ⟨p,q,r,K⟩ := T.core h
    exact ⟨x,y,z,p,q,r,K,K.ears G hG⟩
  · obtain ⟨p,q,r,K⟩ := T.swap.rot.core h
    exact ⟨y,x,z,p,q,r,K,K.ears G hG⟩

end Conjectures.ArxivProblems.TriangularMinusOneAux
