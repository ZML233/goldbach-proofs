import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeMiddleEnd

/-! ### ExcessThreeFive -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 1200000 in
lemma tree_xxxya (G : HomotopyDiskPlane D V) {x y a w b c : V} {p q r s t : D}
    (hnod : [x,y,a,w,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,w,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = w)
    (hs : G.T.vert s = y) (hs' : G.T.head s = b)
    (ht : G.T.vert t = a) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x) (hoy0 : 0 < is) (hoy1 : is < G.deg y) (hoa0 : 0 < it) (hoa1 : it < G.deg a)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s)
    (het : G.T.rotVInv^[it] (G.T.twin q) = t) :
    sweep [is,G.deg b,G.deg y-is,iq,it,G.deg c,G.deg a-it,ir-iq,G.deg w,G.deg x-ir] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,w,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    have h5 := h4.leaf ht ht' (by simp) (by simp; grind)
    exact h5
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = w := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = a := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2⟩ := at_three G.toPlaneTri hp hox0 hox1 hox2 heq her outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 hes outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tua0,tua1⟩ := turn1 G.toPlaneTri tvq hoa0 hoa1 het outa
  rw [G.T.twin_invol] at tua0
  have tuw0 := turn0 G.toPlaneTri tvr outw
  rw [G.T.twin_invol] at tuw0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,s,(G.T.twin s),(G.T.twin p),q,t,(G.T.twin t),(G.T.twin q),r,(G.T.twin r)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,ht,ht',tvt,tht,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tub0 (.cons tuy1 (.cons tux0 (.cons tua0 (.cons tuc0 (.cons tua1 (.cons tux1 (.cons tuw0 (.cons tux2 (.nil _))))))))))) hn hc

end Slit

namespace Five

variable {B : PhysPlane D V} {v : V} {p : D}

def at5 (B : PhysPlane D V) (p : D) (i : Fin 5) := B.T.head (B.T.rotVInv^[i.val] p)

lemma adj (hv : B.T.vert p = v) (i : Fin 5) : B.toPlaneTri.adj v (at5 B p i) :=
  ⟨_,by rw [vert_rotVInv_iter,hv],rfl⟩

lemma inj (hv : B.T.vert p = v) (dv : B.deg v = 5) : Function.Injective (at5 B p) := by
  intro i j h
  exact Fin.ext (Slit.idx_eq B.toPlaneTri p (by rw [hv,dv]; exact i.isLt)
    (by rw [hv,dv]; exact j.isLt)
    (B.no_parallel _ _ (by rw [vert_rotVInv_iter,vert_rotVInv_iter]) h))

lemma turn (hv : B.T.vert p = v) (dv : B.deg v = 5) (i : Fin 5) :
    B.T.rotVInv (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i+1).val] p := by
  have h := rotVInv_pow_deg B.toPlaneTri p
  rw [hv,dv] at h
  fin_cases i <;> first | rfl | exact h

lemma sides (hv : B.T.vert p = v) (dv : B.deg v = 5) (i : Fin 5) :
    B.toPlaneTri.oppLeft (B.T.rotVInv^[i.val] p) = at5 B p (i-1) ∧
    B.toPlaneTri.oppRight (B.T.rotVInv^[i.val] p) = at5 B p (i+1) := by
  constructor
  · have h := turn hv dv (i-1)
    rw [sub_add_cancel] at h
    have hk : B.T.rotV (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i-1).val] p := by
      rw [← h,B.T.rotV_rotVInv]
    unfold at5; rw [← hk]
    unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [B.T.twin_invol]
  · unfold at5; rw [← turn hv dv i]
    unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head; rw [← B.T.vert_nextF]; rfl

lemma consecutive (hv : B.T.vert p = v) (dv : B.deg v = 5) (i j : Fin 5) :
    B.toPlaneTri.adj (at5 B p i) (at5 B p j) ↔ j = i-1 ∨ j = i+1 := by
  obtain ⟨hl,hr⟩ := sides hv dv i
  constructor
  · intro h
    rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp
      (by rw [vert_rotVInv_iter,hv] : B.T.vert (B.T.rotVInv^[i.val] p) = v)
      rfl (adj hv j) h with e|e
    · exact .inl (inj hv dv (e.trans hl))
    · exact .inr (inj hv dv (e.trans hr))
  · rintro (rfl|rfl)
    · rw [← hl]; exact B.toPlaneTri.adj_head_oppLeft _
    · rw [← hr]; exact B.toPlaneTri.adj_head_oppRight _


lemma meet {z : V} (hp : B.T.vert p = v) (dv : B.deg v = 5)
    (ep : B.T.head p = z) (dz : B.deg z = 7) :
    nbr7 B.T (B.T.twin p) 1 = at5 B p 4 ∧ nbr7 B.T (B.T.twin p) 6 = at5 B p 1 := by
  have h := sides hp dv 0
  have hl := oppLeft_eq_nbr7 B.toSimplePlaneTri dz (e₀ := B.T.twin p) ep 0
  have hr := oppRight_eq_nbr7 B.toSimplePlaneTri dz (e₀ := B.T.twin p) ep 0
  change B.toPlaneTri.oppLeft (B.T.twin p) = nbr7 B.T (B.T.twin p) 6 at hl
  change B.toPlaneTri.oppRight (B.T.twin p) = nbr7 B.T (B.T.twin p) 1 at hr
  rw [oppLeft_twin] at hl; rw [oppRight_twin] at hr
  exact ⟨hr.symm.trans h.1,hl.symm.trans h.2⟩

end Five


end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeNeck -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Five

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V} {p : D} {j : Fin 7}

structure Neck (B : PhysPlane D V) (H : HomotopyDiskPlane D V)
    (x y z u v k m : V) (p : D) (j : Fin 7) : Prop extends Split B H x y z u v k m where
  apart : ¬ B.toPlaneTri.adj v z
  hpv : B.T.vert p = u
  hph : B.T.head p = z
  mu : nbr7 B.T (B.T.twin p) j = m
  ord : (j = 2 ∧ at5 B p 2 = x ∧ at5 B p 3 = y) ∨ (j = 5 ∧ at5 B p 2 = y ∧ at5 B p 3 = x)

lemma Split.reverse (R : Split B H x y z u v k m) : Split B H y x z u v k m :=
  ⟨⟨R.toRaised.toLone.reverse,R.du,R.dv,R.km,R.hv,R.hz,R.hk,R.hm,R.onlyH,R.neg,R.four,
    R.vzrow,R.zrow,R.back,fun a b l r => R.keep a b r l⟩,R.vk,R.zm⟩

lemma Split.orient (R : Split B H x y z u v k m)
    (apart : ¬ B.toPlaneTri.adj v z) (zu : B.toPlaneTri.adj z u) :
    ∃ p j, Neck B H x y z u v k m p j ∨ Neck B H y x z u v k m p j := by
  obtain ⟨p,hp,ep⟩ := B.toPlaneTri.adj_symm zu
  have du : B.deg u = 5 := by have := R.not4 zu; have := R.du; have := B.deg_ge_four u; omega
  have list : ∀ a, B.toPlaneTri.adj a u → ¬ B.toPlaneTri.adj a z → a ≠ z →
      at5 B p 2 = a ∨ at5 B p 3 = a := by
    intro a au az ne
    obtain ⟨i,lo,hi,e⟩ := outer_slot B (d := B.T.twin p) (y := z) ep ne
      (fun h => az (B.toPlaneTri.adj_symm h))
      (by unfold DartTri.head; rw [B.T.twin_invol,hp]; exact B.toPlaneTri.adj_symm au)
    rw [B.T.twin_invol] at e
    unfold DartTri.head at hi; rw [B.T.twin_invol,hp,du] at hi
    rcases (by omega : i = 2 ∨ i = 3) with rfl|rfl
    · exact .inl e
    · exact .inr e
  have nd := R.nd; simp at nd
  have xx := list x R.xu R.xz nd.1.2
  have yy := list y R.yu R.yz nd.2
  have order : (at5 B p 2 = x ∧ at5 B p 3 = y) ∨ (at5 B p 2 = y ∧ at5 B p 3 = x) := by grind only
  have hq : B.T.vert (B.T.twin p) = z := ep
  have e0 : nbr7 B.T (B.T.twin p) 0 = u := by
    change B.T.head (B.T.twin p) = u; unfold DartTri.head; rw [B.T.twin_invol,hp]
  obtain ⟨j,ej⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri R.dz hq _).mp ((R.zrow _).mp R.zm)
  obtain ⟨mn,_,b,zb,mb,bu⟩ := R.common_row apart ((R.vzrow _).mpr (.inl rfl)) zu
  obtain ⟨i,ei⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri R.dz hq _).mp zb
  have uj : u ≠ m := fun e => R.off.1 ((R.vzrow _).mpr (.inl e.symm))
  have nj : j ≠ 0 := fun e => uj (e0.symm.trans (e ▸ ej))
  rw [← ej,← ei,nbr7_adj_iff B.toSimplePlaneTri R.dz hq] at mb
  rw [← ei,← e0,nbr7_adj_iff B.toSimplePlaneTri R.dz hq] at bu
  have test : ∀ i j : Fin 7, j ≠ 0 → (i = j+1 ∨ i = j+6) → (0 = i+1 ∨ 0 = i+6) →
      j = 2 ∨ j = 5 := by decide
  refine ⟨p,j,?_⟩
  rcases test i j nj mb bu with e|e <;> rcases order with o|o
  · exact .inl ⟨R,apart,hp,ep,ej,.inl ⟨e,o⟩⟩
  · exact .inr ⟨R.reverse,apart,hp,ep,ej,.inl ⟨e,o⟩⟩
  · exact .inr ⟨R.reverse,apart,hp,ep,ej,.inr ⟨e,o⟩⟩
  · exact .inl ⟨R,apart,hp,ep,ej,.inr ⟨e,o⟩⟩

namespace Neck

lemma zu (N : Neck B H x y z u v k m p j) : B.toPlaneTri.adj z u :=
  B.toPlaneTri.adj_symm ⟨p,N.hpv,N.hph⟩

lemma u5 (N : Neck B H x y z u v k m p j) : B.deg u = 5 := by
  have := N.toSplit.not4 N.zu; have := N.du; have := B.deg_ge_four u; omega

lemma uk (N : Neck B H x y z u v k m p j) : u ≠ k := by
  intro e; apply N.toSplit.off.2; rw [N.zrow,← e]; exact N.zu

lemma um (N : Neck B H x y z u v k m p j) : u ≠ m :=
  fun e => N.toSplit.off.1 ((N.vzrow _).mpr (.inl e.symm))

lemma d5 (N : Neck B H x y z u v k m p j) (a : V) : 5 ≤ B.deg a := by
  by_contra! bad
  have eq : B.deg a = 4 := by have := B.deg_ge_four a; omega
  have := (N.four _).mp eq
  have := N.uk; have := N.um; grind only

lemma k5 (N : Neck B H x y z u v k m p j) : B.deg k = 5 := by
  have := N.d5 k; have := (N.neg k).mpr (.inr (.inl rfl)); omega

lemma vk0 (N : Neck B H x y z u v k m p j) : B.toPlaneTri.adj v k :=
  ((N.vzrow _).mp N.vk).resolve_left N.uk.symm

set_option maxHeartbeats 1100000 in
lemma yk (N : Neck B H x y z u v k m p j) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : ¬ B.toPlaneTri.adj y k := by
  intro yk
  have du := N.u5; have dx := N.dx; have dy := N.dy; have dz := N.dz
  have dk := N.k5; have dm := N.toSplit.m5
  have xy := N.nd; simp at xy
  have uk := N.uk; have um := N.um; have km := N.km
  let q := B.T.rotVInv^[2] p
  let r := B.T.rotVInv^[3] p
  let s := B.T.rotVInv^[j.val] (B.T.twin p)
  have hp := N.hpv
  have hq : B.T.vert q = u := by unfold q; rw [vert_rotVInv_iter,hp]
  have hr : B.T.vert r = u := by unfold r; rw [vert_rotVInv_iter,hp]
  have hs : B.T.vert s = z := by unfold s; rw [vert_rotVInv_iter]; exact N.hph
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have ht : G.T = B.T := congrArg PlaneTri.T hG
  have all : ∀ w, B.deg w ≠ 6 → w = u ∨ w = z ∨ w = x ∨ w = y ∨ w = m ∨ w = k := by
    intro w hw
    have := N.toSplit.toRaised.toLone.toTriple7.only hw
    rw [B.mem_negVerts_iff,N.neg] at this; grind only
  rcases N.ord with ⟨rfl,qx,ry⟩|⟨rfl,qy,rx⟩
  · obtain ⟨t,vt,et⟩ := yk
    have vx : B.T.vert (B.T.twin r) = y := ry
    obtain ⟨i,lo,hi,e⟩ := sector_index B.toPlaneTri vx vt (by
      rw [et]; unfold DartTri.head; rw [B.T.twin_invol,hr]; exact uk)
    rw [dy] at hi
    have A := @Slit.tree_xxxyw D V G u z x y m k p q r s t
    rw [hd,ht] at A
    have E := A (by simp; grind only) (by intro w hw; have := all w hw; simp; grind only)
      hp N.hph hq qx hr ry hs N.mu vt et
      (iq := 2) (ir := 3) (is := 2) (it := i)
      (by decide) (by decide) (by omega) (by decide) (by omega) lo (by omega)
      rfl rfl rfl e
    rw [du,dx,dy,dz,dk,dm] at E
    have test : ∀ i : Fin 7, 0 < i.val → Slit.sweep [2,5,7-2,2,7,3-2,i.val,5,7-i.val,5-3] 0 ≠ ((0,0),-2) := by decide +kernel
    exact test ⟨i,hi⟩ lo E
  · obtain ⟨t,vt,et⟩ := yk
    have vx : B.T.vert (B.T.twin q) = y := qy
    obtain ⟨i,lo,hi,e⟩ := sector_index B.toPlaneTri vx vt (by
      rw [et]; unfold DartTri.head; rw [B.T.twin_invol,hq]; exact uk)
    rw [dy] at hi
    have A := @Slit.tree_xxxya D V G u z y x m k p q r s t
    rw [hd,ht] at A
    have E := A (by simp; grind only) (by intro w hw; have := all w hw; simp; grind only)
      hp N.hph hq qy hr rx hs N.mu vt et
      (iq := 2) (ir := 3) (is := 5) (it := i)
      (by decide) (by decide) (by omega) (by decide) (by omega) lo (by omega)
      rfl rfl rfl e
    rw [du,dx,dy,dz,dk,dm] at E
    have test : ∀ i : Fin 7, 0 < i.val → Slit.sweep [5,5,7-5,2,i.val,5,7-i.val,3-2,7,5-3] 0 ≠ ((0,0),-2) := by decide +kernel
    exact test ⟨i,hi⟩ lo E

end Neck

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRing7 -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

structure Ring7 (B : PhysPlane D V) (x : V) (f : Fin 7 → V) : Prop where
  deg : B.deg x = 7
  inj : Function.Injective f
  adj : ∀ i, B.toPlaneTri.adj x (f i)
  link : ∀ i j, B.toPlaneTri.adj (f i) (f j) ↔ j = i+1 ∨ j = i+6
  onto : ∀ a, B.toPlaneTri.adj x a → ∃ i, f i = a
  test : ∀ (W : V → ℤ) (w : Fin 7 → ℤ), (∀ i, W (f i) = w i) → P3StarValid (W x) w →
      ∃ p, B.T.vert p = x ∧ B.deg x = 7 ∧ P3StarValid (W x) (fun i => W (nbr7 B.T p i))

namespace Ring7
variable {B : PhysPlane D V} {x a b c : V} {f : Fin 7 → V}

lemma reflect (t : ℤ) (w : Fin 7 → ℤ) (h : P3StarValid t w) :
    P3StarValid t (fun i => w (-i)) := by
  have l : ∀ i : Fin 7, -(i+6) = -i+1 := by decide
  have r : ∀ i : Fin 7, -(i+1) = -i+6 := by decide
  have q : ∀ i : Fin 7, -i+1+6 = -i := by decide
  have p : ∀ i : Fin 7, -(i+3)+3 = -i := by decide
  refine ⟨?_,?_,?_⟩
  · intro i; dsimp only; rw [l]
    have := h.1 (-i+1); rw [q] at this; omega
  · intro i; dsimp only; rw [l,r]; have := h.2.1 (-i); omega
  · intro i; have := h.2.2 (-(i+3)); rw [p] at this; rw [add_comm]; exact this

lemma build (dx : B.deg x = 7) (xa : B.toPlaneTri.adj x a) (xb : B.toPlaneTri.adj x b)
    (ab : B.toPlaneTri.adj a b) : ∃ f, Ring7 B x f ∧ f 0 = a ∧ f 1 = b := by
  obtain ⟨p,hp,ep⟩ := xa
  let g := nbr7 B.T p
  have e0 : g 0 = a := ep
  have inj : Function.Injective g := nbr7_inj B.toSimplePlaneTri dx hp
  have adj : ∀ i, B.toPlaneTri.adj x (g i) := nbr7_adj_center' B.toSimplePlaneTri hp
  have link : ∀ i j, B.toPlaneTri.adj (g i) (g j) ↔ j = i+1 ∨ j = i+6 :=
    nbr7_adj_iff B.toSimplePlaneTri dx hp
  have onto : ∀ a, B.toPlaneTri.adj x a → ∃ i, g i = a :=
    fun a => (adj_center_iff_nbr7' B.toSimplePlaneTri dx hp a).mp
  obtain ⟨i,hi⟩ := onto _ xb
  have step : i = 1 ∨ i = 6 := (link 0 i).mp (by rw [e0,hi]; exact ab)
  rcases step with rfl|rfl
  · refine ⟨g,⟨dx,inj,adj,link,onto,?_⟩,e0,hi⟩
    intro W w e h
    exact ⟨p,hp,dx,by rw [show (fun i => W (nbr7 B.T p i)) = w from funext e]; exact h⟩
  refine ⟨fun i => g (-i),⟨dx,inj.comp neg_injective,(fun i => adj _),?_,?_,?_⟩,e0,hi⟩
  · intro i j; rw [link]
    exact (by decide : ∀ i j : Fin 7, -j = -i+1 ∨ -j = -i+6 ↔ j = i+1 ∨ j = i+6) i j
  · intro v hv; obtain ⟨i,ei⟩ := onto v hv
    exact ⟨-i,by rw [neg_neg]; exact ei⟩
  · intro W w e h
    have he : (fun i => W (nbr7 B.T p i)) = fun i => w (-i) := by
      funext i; have := e (-i); rw [neg_neg] at this; exact this
    exact ⟨p,hp,dx,by rw [he]; exact reflect _ _ h⟩

lemma second (F : Ring7 B x f) (h0 : f 0 = a) (h1 : f 1 = b)
    (xc : B.toPlaneTri.adj x c) (bc : B.toPlaneTri.adj b c) (ne : c ≠ a) : f 2 = c := by
  obtain ⟨i,rfl⟩ := F.onto c xc
  rw [← h1,F.link] at bc
  rcases bc with rfl|rfl
  · rfl
  · exact (ne h0).elim

lemma last (F : Ring7 B x f) (h0 : f 0 = a) (h1 : f 1 = b)
    (xc : B.toPlaneTri.adj x c) (ac : B.toPlaneTri.adj a c) (ne : c ≠ b) : f 6 = c := by
  obtain ⟨i,rfl⟩ := F.onto c xc
  rw [← h0,F.link] at ac
  rcases ac with rfl|rfl
  · exact (ne h1).elim
  · rfl

end Ring7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeWeb -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Five
variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V} {p : D} {j : Fin 7}

structure Web7 (B : PhysPlane D V) (x y z u v k m : V) (f g h : Fin 7 → V) : Prop where
  F : Ring7 B x f
  G : Ring7 B y g
  J : Ring7 B z h
  f0 : f 0 = u
  g0 : g 0 = u
  h0 : h 0 = u
  f1 : f 1 = y
  g1 : g 1 = x
  f2 : f 2 = v
  g2 : g 2 = v
  h2 : h 2 = m
  f6 : f 6 = h 6
  g6 : g 6 = h 1
  xz : ¬ B.toPlaneTri.adj x z
  yz : ¬ B.toPlaneTri.adj y z
  xn : x ≠ z
  yn : y ≠ z
  vk : B.toPlaneTri.adj v k
  yk : ¬ B.toPlaneTri.adj y k
  zk : ¬ B.toPlaneTri.adj z k
  vm : ¬ B.toPlaneTri.adj v m
  d5 : ∀ a, 5 ≤ B.deg a
  noC : ∀ a, B.toPlaneTri.adj v a → ¬ B.toPlaneTri.adj z a

set_option maxHeartbeats 1000000 in
lemma Neck.web (N : Neck B H x y z u v k m p j) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    ∃ f g h, Web7 B x y z u v k m f g h := by
  have sym : ∀ {a b}, B.toPlaneTri.adj a b → B.toPlaneTri.adj b a := fun h => B.toPlaneTri.adj_symm h
  have vu := N.uv.symm
  obtain ⟨f,F,f0,f1⟩ := Ring7.build (B := B) N.dx N.xu N.xy (sym N.yu)
  obtain ⟨g,J,g0,g1⟩ := Ring7.build (B := B) N.dy N.yu (sym N.xy) (sym N.xu)
  have f2 := F.second f0 f1 N.xv N.yv vu
  have g2 := J.second g0 g1 N.yv N.xv vu
  have hp : B.T.vert (B.T.twin p) = z := N.hph
  have e0 : nbr7 B.T (B.T.twin p) 0 = u := by
    change B.T.head (B.T.twin p) = u; unfold DartTri.head; rw [B.T.twin_invol,N.hpv]
  obtain ⟨e1,e6⟩ := Five.meet N.hpv N.u5 N.hph N.dz
  have link := Five.consecutive N.hpv N.u5
  have info : ∃ a b, B.toPlaneTri.adj y a ∧ B.toPlaneTri.adj x b ∧ B.toPlaneTri.adj a m ∧
      B.toPlaneTri.adj z a ∧ B.toPlaneTri.adj z b ∧ B.toPlaneTri.adj u a ∧
      B.toPlaneTri.adj u b ∧ a ≠ b := by
    have ha := N.mu
    have zn := nbr7_adj_center' B.toSimplePlaneTri hp
    have lz := nbr7_adj_iff B.toSimplePlaneTri N.dz hp
    have un := Five.adj N.hpv
    have inj := Five.inj N.hpv N.u5
    rcases N.ord with ⟨rfl,ex,ey⟩|⟨rfl,ey,ex⟩
    · refine ⟨at5 B p 4,at5 B p 1,?_,?_,?_,?_,?_,un _,un _,?_⟩
      · rw [← ey,link]; decide
      · rw [← ex,link]; decide
      · rw [← e1,← ha,lz]; decide
      · rw [← e1]; exact zn _
      · rw [← e6]; exact zn _
      · exact fun e => absurd (inj e) (by decide)
    · refine ⟨at5 B p 1,at5 B p 4,?_,?_,?_,?_,?_,un _,un _,?_⟩
      · rw [← ey,link]; decide
      · rw [← ex,link]; decide
      · rw [← e6,← ha,lz]; decide
      · rw [← e6]; exact zn _
      · rw [← e1]; exact zn _
      · exact fun e => absurd (inj e) (by decide)
  obtain ⟨a,b,ya,xb,am,za,zb,ua,ub,ab⟩ := info
  obtain ⟨h,L,h0,h1⟩ := Ring7.build (B := B) N.dz N.zu za ua
  have h2 := L.second h0 h1 ((N.zrow _).mp N.zm) am N.um.symm
  have h6 := L.last h0 h1 zb ub ab.symm
  have f6 := F.last f0 f1 xb ub (fun e => N.yz (sym (e ▸ zb)))
  have g6 := J.last g0 g1 ya ua (fun e => N.xz (sym (e ▸ za)))
  have nd := N.nd; simp at nd
  refine ⟨f,g,h,F,J,L,f0,g0,h0,f1,g1,f2,g2,h2,f6.trans h6.symm,g6.trans h1.symm,
    N.xz,N.yz,nd.1.2,nd.2,N.vk0,N.yk G hG,fun e => N.toSplit.off.2 ((N.zrow _).mpr e),
    fun e => N.toSplit.off.1 ((N.vzrow _).mpr (.inr e)),N.d5,?_⟩
  intro c vc zc
  exact Middle.impossible (c := c) ⟨N.toSplit,N.apart,vc,zc⟩


end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeWebWeight -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Web7

variable {B : PhysPlane D V} {x y z u v k m : V} {f g h : Fin 7 → V}

lemma share2 {x z a b : V} (xn : x ≠ z) (xz : ¬ B.toPlaneTri.adj x z)
    (F : Ring7 B x f) (J : Ring7 B z h) (f0 : f 0 = a) (h0 : h 0 = a)
    (f6 : f 6 = b) (h6 : h 1 = b ∨ h 6 = b) (d5 : ∀ t, 5 ≤ B.deg t)
    {r : V} (xr : B.toPlaneTri.adj x r) (zr : B.toPlaneTri.adj z r) :
    r = a ∨ r = b := by
  have xa : B.toPlaneTri.adj x a := f0 ▸ F.adj 0
  have za : B.toPlaneTri.adj z a := h0 ▸ J.adj 0
  have xb : B.toPlaneTri.adj x b := f6 ▸ F.adj 6
  have zb : B.toPlaneTri.adj z b := by rcases h6 with e|e <;> rw [← e] <;> exact J.adj _
  have no : ∀ t, B.deg t = 4 → ¬ (B.toPlaneTri.adj x t ∧ B.toPlaneTri.adj z t) := by
    intro t dt; have := d5 t; omega
  by_contra! n
  have ar := p3_common_link (G := B) xn xz xa za xr zr n.1.symm no
  have br := p3_common_link (G := B) xn xz xb zb xr zr n.2.symm no
  obtain ⟨i,rfl⟩ := F.onto _ xr
  rw [← f0,F.link] at ar
  rw [← f6,F.link] at br
  rcases ar with rfl|rfl <;> revert br <;> decide

def fw (i : Fin 7) : ℤ := if i = 1 ∨ i = 2 then 6 else if i = 5 ∨ i = 6 then 2 else 0
def gw (i : Fin 7) : ℤ := if i = 1 ∨ i = 2 then 6 else if i = 3 ∨ i = 4 then 2 else if i = 6 then -2 else 0
def hw (i : Fin 7) : ℤ := if i = 1 ∨ i = 2 then -2 else if i.val ≥ 4 then 2 else 0

lemma tests : P3StarValid 6 fw ∧ P3StarValid 6 gw ∧ P3StarValid 6 hw := by
  unfold P3StarValid; decide +kernel

lemma fg (A : Web7 B x y z u v k m f g h) {i j : Fin 7} (e : f i = g j) :
    fw i = gw j := by
  have xy : B.toPlaneTri.adj x y := A.f1 ▸ A.F.adj 1
  have vu : v ≠ u := fun e => absurd (A.F.inj (A.f2.trans (e.trans A.f0.symm))) (by decide)
  have alt := only_two (B := B) xy (A.f2 ▸ A.F.adj 2) (A.g2 ▸ A.G.adj 2)
    (A.f0 ▸ A.F.adj 0) (A.g0 ▸ A.G.adj 0) vu (A.F.adj i) (by rw [e]; exact A.G.adj j)
  rcases alt with l|l
  · rw [A.F.inj (l.trans A.f2.symm),A.G.inj (e.symm.trans (l.trans A.g2.symm))]; rfl
  · rw [A.F.inj (l.trans A.f0.symm),A.G.inj (e.symm.trans (l.trans A.g0.symm))]; rfl

lemma fh (A : Web7 B x y z u v k m f g h) {i j : Fin 7} (e : f i = h j) :
    fw i = hw j := by
  have alt := share2 A.xn A.xz A.F A.J A.f0 A.h0 A.f6 (.inr rfl) A.d5
    (A.F.adj i) (by rw [e]; exact A.J.adj j)
  rcases alt with l|l
  · rw [A.F.inj (l.trans A.f0.symm),A.J.inj (e.symm.trans (l.trans A.h0.symm))]; rfl
  · rw [A.F.inj (l.trans A.f6.symm),A.J.inj (e.symm.trans l)]; rfl

lemma gh (A : Web7 B x y z u v k m f g h) {i j : Fin 7} (e : g i = h j) :
    gw i = hw j := by
  have alt := share2 A.yn A.yz A.G A.J A.g0 A.h0 A.g6 (.inl rfl) A.d5
    (A.G.adj i) (by rw [e]; exact A.J.adj j)
  rcases alt with l|l
  · rw [A.G.inj (l.trans A.g0.symm),A.J.inj (e.symm.trans (l.trans A.h0.symm))]; rfl
  · rw [A.G.inj (l.trans A.g6.symm),A.J.inj (e.symm.trans l)]; rfl

noncomputable def weight (f g h : Fin 7 → V) (z : V) (a : V) : ℤ :=
  if r : ∃ i, f i = a then fw r.choose else
  if s : ∃ i, g i = a then gw s.choose else
  if t : ∃ i, h i = a then hw t.choose else if a = z then 6 else 0

lemma vals (A : Web7 B x y z u v k m f g h) :
    (∀ i, weight f g h z (f i) = fw i) ∧ (∀ i, weight f g h z (g i) = gw i) ∧
    (∀ i, weight f g h z (h i) = hw i) ∧ weight f g h z z = 6 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; have p : ∃ j, f j = f i := ⟨i,rfl⟩
    unfold weight; rw [dite_eq_left p,A.F.inj p.choose_spec]
  · intro i; have p : ∃ j, g j = g i := ⟨i,rfl⟩
    unfold weight; rw [dite_eq_left p]; split_ifs with r
    · exact A.fg r.choose_spec
    · rw [A.G.inj p.choose_spec]
  · intro i; have p : ∃ j, h j = h i := ⟨i,rfl⟩
    unfold weight; rw [dite_eq_left p]
    split_ifs with r s
    · exact A.fh r.choose_spec
    · exact A.gh s.choose_spec
    · rw [A.J.inj p.choose_spec]
  · have nf : ¬ ∃ i, f i = z := fun ⟨i,e⟩ => A.xz (e ▸ A.F.adj i)
    have ng : ¬ ∃ i, g i = z := fun ⟨i,e⟩ => A.yz (e ▸ A.G.adj i)
    have nh : ¬ ∃ i, h i = z := fun ⟨i,e⟩ => p3_ne (G := B) (A.J.adj i) e.symm
    simp [weight,nf,ng,nh]

end Web7

end Conjectures.ArxivProblems.TriangularMinusOneAux
