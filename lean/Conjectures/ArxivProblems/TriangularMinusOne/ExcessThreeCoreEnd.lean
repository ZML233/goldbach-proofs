import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThree87End

/-! ### ExcessThreeCore -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


structure Triple7 (B : PhysPlane D V) (x y z : V) : Prop where
  hp : B.toPlaneTri.totalP = 3
  dx : B.deg x = 7
  dy : B.deg y = 7
  dz : B.deg z = 7
  nd : [x,y,z].Nodup
  pos : B.posVerts = {x,y,z}

variable {B : PhysPlane D V} {x y z : V} {p q r : D}

lemma Triple7.rot (T : Triple7 B x y z) : Triple7 B y z x :=
  ⟨T.hp,T.dy,T.dz,T.dx,by have := T.nd; simp at this ⊢; grind only,
    by rw [T.pos]; ext; simp; tauto⟩

lemma Triple7.only (T : Triple7 B x y z) {u : V} (h : B.deg u ≠ 6) :
    u = x ∨ u = y ∨ u = z ∨ u ∈ B.negVerts := by
  rcases lt_or_gt_of_ne h with h|h
  · exact .inr (.inr (.inr (B.mem_negVerts_iff.mpr h)))
  have := B.mem_posVerts_iff.mpr h
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at this
  tauto

structure Core7 (B : PhysPlane D V) (x y z : V) (p q r : D)  : Prop extends Triple7 B x y z where
  vp : B.T.vert p = x
  vq : B.T.vert q = y
  vr : B.T.vert r = z
  pq : B.T.nextF p = q
  qr : B.T.nextF q = r
  rp : B.T.nextF r = p

def Block7 (B : PhysPlane D V) (p : D) (a : V) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] p) = a

namespace Core7

lemma rot (T : Core7 B x y z p q r) : Core7 B y z x q r p :=
  ⟨T.toTriple7.rot,T.vq,T.vr,T.vp,T.qr,T.rp,T.pq⟩

lemma head (T : Core7 B x y z p q r) : B.T.head p = y := by
  rw [← T.vq,← T.pq,B.T.vert_nextF]; rfl

lemma left (T : Core7 B x y z p q r) : B.toPlaneTri.oppLeft p = z := by
  unfold PlaneTri.oppLeft DartTri.prevF
  rw [T.pq,T.qr,T.vr]

lemma six (T : Core7 B x y z p q r) : B.T.rotVInv^[6] p = B.T.twin r := by
  have h := rotVInv_pow_deg B.toPlaneTri p
  rw [T.vp,T.dx] at h
  have e : B.T.rotVInv (B.T.twin r) = p := by unfold DartTri.rotVInv; rw [B.T.twin_invol,T.rp]
  have h' : B.T.rotVInv (B.T.rotVInv^[6] p) = B.T.rotVInv (B.T.twin r) := by rw [e]; exact h
  have := congrArg B.T.rotV h'
  rwa [B.T.rotV_rotVInv,B.T.rotV_rotVInv] at this

lemma last (T : Core7 B x y z p q r) : nbr7 B.T p 6 = z := by
  change B.T.head (B.T.rotVInv^[6] p) = z
  rw [T.six]; unfold DartTri.head; rw [B.T.twin_invol,T.vr]

lemma first (T : Core7 B x y z p q r) : nbr7 B.T p 1 = B.toPlaneTri.oppRight p :=
  (oppRight_eq_nbr7 B.toSimplePlaneTri T.dx T.vp 0).symm

lemma five (T : Core7 B x y z p q r) : nbr7 B.T p 5 = nbr7 B.T r 1 := by
  have h := oppLeft_eq_nbr7 B.toSimplePlaneTri T.dx T.vp 6
  change B.toPlaneTri.oppLeft (B.T.rotVInv^[6] p) = nbr7 B.T p 5 at h
  rw [T.six,oppLeft_twin] at h
  exact h.symm.trans T.rot.rot.first.symm

lemma dom (T : Core7 B x y z p q r) {u : V} (hu : B.deg u < 6) :
    B.toPlaneTri.adj x u ∨ B.toPlaneTri.adj y u ∨ B.toPlaneTri.adj z u := by
  have xy : B.toPlaneTri.adj x y := ⟨p,T.vp,T.head⟩
  have yz : B.toPlaneTri.adj y z := ⟨q,T.vq,T.rot.head⟩
  have zx : B.toPlaneTri.adj z x := ⟨r,T.vr,T.rot.rot.head⟩
  have pairs : ∀ a b, a ∈ B.posVerts → b ∈ B.posVerts → a ≠ b →
      ∃ c ∈ B.posVerts, B.toPlaneTri.adj a c ∧ B.toPlaneTri.adj b c := by
    intro a b ha hb hn
    simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact (hn rfl).elim
    · exact ⟨z,by simp [T.pos],B.toPlaneTri.adj_symm zx,yz⟩
    · exact ⟨y,by simp [T.pos],xy,B.toPlaneTri.adj_symm yz⟩
    · exact ⟨z,by simp [T.pos],yz,B.toPlaneTri.adj_symm zx⟩
    · exact (hn rfl).elim
    · exact ⟨x,by simp [T.pos],B.toPlaneTri.adj_symm xy,zx⟩
    · exact ⟨y,by simp [T.pos],B.toPlaneTri.adj_symm yz,xy⟩
    · exact ⟨x,by simp [T.pos],zx,B.toPlaneTri.adj_symm xy⟩
    · exact (hn rfl).elim
  obtain ⟨v,hv,hvu⟩ := p3_dominates B T.hp (fun _ => False) (by simp) (by simp) (by
    intro d ha hb
    obtain ⟨c,hc,h1,h2⟩ := pairs _ _ ha hb (B.no_loop d)
    rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl h1 h2 with h|h <;>
      rw [h] at hc <;> tauto) (by simp) hu
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at hv
  grind only

lemma row (T : Core7 B x y z p q r) {u : V} (hu : B.deg u < 6) (ha : B.toPlaneTri.adj x u) :
    Block7 B p u ∨ Block7 B r u := by
  obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dx T.vp _).mp ha
  by_cases h : i = 0
  · rw [h,show nbr7 B.T p 0 = y from T.head,T.dy] at hu; omega
  by_cases k : i = 6
  · rw [k,T.last,T.dz] at hu; omega
  by_cases l : i = 5
  · rw [l,T.five]; exact .inr ⟨1,by decide,by decide,rfl⟩
  exact .inl ⟨i.val,by omega,by omega,rfl⟩

lemma cover (T : Core7 B x y z p q r) {u : V} (hu : B.deg u < 6) :
    Block7 B p u ∨ Block7 B q u ∨ Block7 B r u := by
  rcases T.dom hu with h|h|h
  · exact (T.row hu h).imp_right Or.inr
  · have := T.rot.row hu h; tauto
  · have := T.rot.rot.row hu h; tauto

end Core7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeCoreTrees -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 1200000 in
lemma tree_xxyw (G : HomotopyDiskPlane D V) {x y w a b : V} {p q r s : D}
    (hnod : [x,y,w,a,b].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = y) (hr' : G.T.head r = a)
    (hs : G.T.vert s = w) (hs' : G.T.head s = b)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < G.deg y) (how0 : 0 < is) (how1 : is < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin q) = s) :
    sweep [ir,G.deg a,G.deg y-ir,iq,is,G.deg b,G.deg w-is,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {b,a,w,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = w := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 her outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tuw0,tuw1⟩ := turn1 G.toPlaneTri tvq how0 how1 hes outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  let L := [p,r,(G.T.twin r),(G.T.twin p),q,s,(G.T.twin s),(G.T.twin q)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tux0 (.cons tuw0 (.cons tub0 (.cons tuw1 (.cons tux1 (.nil _))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxww (G : HomotopyDiskPlane D V) {x y w a b : V} {p q r s : D}
    (hnod : [x,y,w,a,b].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = w) (hr' : G.T.head r = a)
    (hs : G.T.vert s = w) (hs' : G.T.head s = b)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (how0 : 0 < ir) (how1 : ir < is) (how2 : is < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin q) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin q) = s) :
    sweep [G.deg y,iq,ir,G.deg a,is-ir,G.deg b,G.deg w-is,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {b,a,w,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = w := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = w := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tuw0,tuw1,tuw2⟩ := at_three G.toPlaneTri tvq how0 how1 how2 her hes outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  let L := [p,(G.T.twin p),q,r,(G.T.twin r),s,(G.T.twin s),(G.T.twin q)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tux0 (.cons tuw0 (.cons tua0 (.cons tuw1 (.cons tub0 (.cons tuw2 (.cons tux1 (.nil _))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxyyy (G : HomotopyDiskPlane D V) {x y w a b c : V} {p q r s t : D}
    (hnod : [x,y,w,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = y) (hr' : G.T.head r = a)
    (hs : G.T.vert s = y) (hs' : G.T.head s = b)
    (ht : G.T.vert t = y) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < is) (hoy2 : is < it) (hoy3 : it < G.deg y)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s)
    (het : G.T.rotVInv^[it] (G.T.twin p) = t) :
    sweep [ir,G.deg a,is-ir,G.deg b,it-is,G.deg c,G.deg y-it,iq,G.deg w,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,w,y,x}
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
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = y := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r ∨ d = s ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1,tuy2,tuy3⟩ := at_four G.toPlaneTri tvp hoy0 hoy1 hoy2 hoy3 her hes het outy
  rw [G.T.twin_invol] at tuy0
  have tuw0 := turn0 G.toPlaneTri tvq outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,r,(G.T.twin r),s,(G.T.twin s),t,(G.T.twin t),(G.T.twin p),q,(G.T.twin q)]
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
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tub0 (.cons tuy2 (.cons tuc0 (.cons tuy3 (.cons tux0 (.cons tuw0 (.cons tux1 (.nil _))))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxyyw (G : HomotopyDiskPlane D V) {x y w a b c : V} {p q r s t : D}
    (hnod : [x,y,w,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = y) (hr' : G.T.head r = a)
    (hs : G.T.vert s = y) (hs' : G.T.head s = b)
    (ht : G.T.vert t = w) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < is) (hoy2 : is < G.deg y) (how0 : 0 < it) (how1 : it < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s)
    (het : G.T.rotVInv^[it] (G.T.twin q) = t) :
    sweep [ir,G.deg a,is-ir,G.deg b,G.deg y-is,iq,it,G.deg c,G.deg w-it,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,w,y,x}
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
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = w := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1,tuy2⟩ := at_three G.toPlaneTri tvp hoy0 hoy1 hoy2 her hes outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tuw0,tuw1⟩ := turn1 G.toPlaneTri tvq how0 how1 het outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,r,(G.T.twin r),s,(G.T.twin s),(G.T.twin p),q,t,(G.T.twin t),(G.T.twin q)]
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
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tub0 (.cons tuy2 (.cons tux0 (.cons tuw0 (.cons tuc0 (.cons tuw1 (.cons tux1 (.nil _))))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxyww (G : HomotopyDiskPlane D V) {x y w a b c : V} {p q r s t : D}
    (hnod : [x,y,w,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = y) (hr' : G.T.head r = a)
    (hs : G.T.vert s = w) (hs' : G.T.head s = b)
    (ht : G.T.vert t = w) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < G.deg y) (how0 : 0 < is) (how1 : is < it) (how2 : it < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin q) = s)
    (het : G.T.rotVInv^[it] (G.T.twin q) = t) :
    sweep [ir,G.deg a,G.deg y-ir,iq,is,G.deg b,it-is,G.deg c,G.deg w-it,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,w,y,x}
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
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = w := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = w := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) ∨ d = s ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 her outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tuw0,tuw1,tuw2⟩ := at_three G.toPlaneTri tvq how0 how1 how2 hes het outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,r,(G.T.twin r),(G.T.twin p),q,s,(G.T.twin s),t,(G.T.twin t),(G.T.twin q)]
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
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tux0 (.cons tuw0 (.cons tub0 (.cons tuw1 (.cons tuc0 (.cons tuw2 (.cons tux1 (.nil _))))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxwww (G : HomotopyDiskPlane D V) {x y w a b c : V} {p q r s t : D}
    (hnod : [x,y,w,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,w,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = w)
    (hr : G.T.vert r = w) (hr' : G.T.head r = a)
    (hs : G.T.vert s = w) (hs' : G.T.head s = b)
    (ht : G.T.vert t = w) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (how0 : 0 < ir) (how1 : ir < is) (how2 : is < it) (how3 : it < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin q) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin q) = s)
    (het : G.T.rotVInv^[it] (G.T.twin q) = t) :
    sweep [G.deg y,iq,ir,G.deg a,is-ir,G.deg b,it-is,G.deg c,G.deg w-it,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,w,y,x}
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
  have tvq : G.T.vert (G.T.twin q) = w := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = a := hr'
  have thr : G.T.head (G.T.twin r) = w := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = b := hs'
  have ths : G.T.head (G.T.twin s) = w := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = w := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin q) ∨ d = r ∨ d = s ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tuw0,tuw1,tuw2,tuw3⟩ := at_four G.toPlaneTri tvq how0 how1 how2 how3 her hes het outw
  rw [G.T.twin_invol] at tuw0
  have tua0 := turn0 G.toPlaneTri tvr outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,(G.T.twin p),q,r,(G.T.twin r),s,(G.T.twin s),t,(G.T.twin t),(G.T.twin q)]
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
    (.cons tuy0 (.cons tux0 (.cons tuw0 (.cons tua0 (.cons tuw1 (.cons tub0 (.cons tuw2 (.cons tuc0 (.cons tuw3 (.cons tux1 (.nil _))))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxxyw (G : HomotopyDiskPlane D V) {x y a w b c : V} {p q r s t : D}
    (hnod : [x,y,a,w,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,w,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = w)
    (hs : G.T.vert s = y) (hs' : G.T.head s = b)
    (ht : G.T.vert t = w) (ht' : G.T.head t = c)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x) (hoy0 : 0 < is) (hoy1 : is < G.deg y) (how0 : 0 < it) (how1 : it < G.deg w)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s)
    (het : G.T.rotVInv^[it] (G.T.twin r) = t) :
    sweep [is,G.deg b,G.deg y-is,iq,G.deg a,ir-iq,it,G.deg c,G.deg w-it,G.deg x-ir] 0 = ((0,0),-2) := by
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
  have tht : G.T.head (G.T.twin t) = w := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin r) ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2⟩ := at_three G.toPlaneTri hp hox0 hox1 hox2 heq her outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 hes outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  obtain ⟨tuw0,tuw1⟩ := turn1 G.toPlaneTri tvr how0 how1 het outw
  rw [G.T.twin_invol] at tuw0
  have tub0 := turn0 G.toPlaneTri tvs outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvt outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,s,(G.T.twin s),(G.T.twin p),q,(G.T.twin q),r,t,(G.T.twin t),(G.T.twin r)]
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
    (.cons tuy0 (.cons tub0 (.cons tuy1 (.cons tux0 (.cons tua0 (.cons tux1 (.cons tuw0 (.cons tuc0 (.cons tuw1 (.cons tux2 (.nil _))))))))))) hn hc

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeCoreWeight -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Core7
variable {B : PhysPlane D V} {x y z : V} {p q r : D}

def valley (i : Fin 7) : ℤ :=
  match i.val with | 0 | 6 => 6 | 1 | 5 => 2 | 3 => -2 | _ => 0

lemma valley_valid : P3StarValid 6 valley := by unfold P3StarValid; decide

set_option maxHeartbeats 1300000 in
lemma middle (T : Core7 B x y z p q r)
    (d4 : B.deg (nbr7 B.T q 1) = 4) (d5 : B.deg (nbr7 B.T p 3) = 5) : False := by
  let a := nbr7 B.T q 1
  let b := nbr7 B.T p 3
  have na : ¬ B.toPlaneTri.adj x a := by
    unfold a; rw [T.rot.first,← T.rot.left]
    exact B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four q
  have adj := nbr7_adj_center' B.toSimplePlaneTri T.vp
  let W : V → ℤ := fun v => if v = x then 6 else
    if h : ∃ i, nbr7 B.T p i = v then valley h.choose else 0
  have wx : W x = 6 := by simp [W]
  have wr : ∀ i, W (nbr7 B.T p i) = valley i := by
    intro i
    have h : ∃ j, nbr7 B.T p j = nbr7 B.T p i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (nbr7_ne_center B.toSimplePlaneTri T.vp i),dite_eq_left h,
      nbr7_inj B.toSimplePlaneTri T.dx T.vp h.choose_spec]
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have wy : W y = 6 := by rw [← T.head]; exact wr 0
  have wz : W z = 6 := by rw [← T.last]; exact wr 6
  have da : B.deg a = 4 := d4
  have db : B.deg b = 5 := d5
  have wa : W a = 0 := by
    have hn : ¬ ∃ i, nbr7 B.T p i = a := fun h =>
      na ((adj_center_iff_nbr7' B.toSimplePlaneTri T.dx T.vp a).mpr h)
    have ne : a ≠ x := by intro e; rw [e] at da; omega
    simp [W,ne,hn]
  have wb : W b = -2 := wr 3
  have lim : ∀ v, -2 ≤ W v ∧ W v ≤ 6 ∧ (W v < 0 → v = b) ∧
      (v ≠ x → 0 < W v → B.toPlaneTri.adj x v) := by
    intro v
    by_cases he : v = x
    · simp [he,wx]
    by_cases h : ∃ i, nbr7 B.T p i = v
    · obtain ⟨i,rfl⟩ := h
      rw [wr]
      have hi := (by decide : ∀ j : Fin 7, -2 ≤ valley j ∧ valley j ≤ 6 ∧ (valley j < 0 → j = 3)) i
      exact ⟨hi.1,hi.2.1,fun h => congrArg _ (hi.2.2 h),fun _ _ => adj i⟩
    simp [W,he,h]
  have bound : ∀ v, v ≠ x → B.toPlaneTri.adj v b → W v ≤ 2 := by
    intro v hn h
    by_contra! h'
    obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri dx T.vp v).mp
      ((lim v).2.2.2 hn (by omega))
    rw [wr] at h'
    have hh := (nbr7_adj_iff B.toSimplePlaneTri dx T.vp i 3).mp h
    exact (by decide : ∀ j : Fin 7, 2 < valley j → ¬ ((3 : Fin 7) = j+1 ∨ 3 = j+6)) i h' hh
  apply p3_star_contra B W (fun v => v = x)
  · rintro v rfl; exact ⟨p,T.vp,dx,by rw [wx,funext wr]; exact valley_valid⟩
  · intro d h k
    have := lim (B.T.vert d); have := lim (B.T.head d)
    have hl := lim (B.toPlaneTri.oppLeft d)
    by_cases e : W (B.toPlaneTri.oppLeft d) < 0
    · have he := hl.2.2.1 e
      have := bound _ h (by rw [← he]; exact B.toPlaneTri.adj_vert_oppLeft d)
      have := bound _ k (by rw [← he]; exact B.toPlaneTri.adj_head_oppLeft d)
      omega
    omega
  · intro d h k
    have hv := lim (B.T.vert d); have hh := lim (B.T.head d)
    have hl := lim (B.toPlaneTri.oppLeft d); have hr := lim (B.toPlaneTri.oppRight d)
    have hn := B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d
    by_cases e : W (B.toPlaneTri.oppLeft d) < 0
    · have he := hl.2.2.1 e
      have := bound _ h (by rw [← he]; exact B.toPlaneTri.adj_vert_oppLeft d)
      have := bound _ k (by rw [← he]; exact B.toPlaneTri.adj_head_oppLeft d)
      have : 0 ≤ W (B.toPlaneTri.oppRight d) := le_of_not_gt fun h' => hn (he.trans (hr.2.2.1 h').symm)
      omega
    by_cases f : W (B.toPlaneTri.oppRight d) < 0
    · have he := hr.2.2.1 f
      have := bound _ h (by rw [← he]; exact B.toPlaneTri.adj_vert_oppRight d)
      have := bound _ k (by rw [← he]; exact B.toPlaneTri.adj_head_oppRight d)
      omega
    by_contra! hbad
    rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl
      (B.toPlaneTri.adj_symm (hv.2.2.2 h (by omega)))
      (B.toPlaneTri.adj_symm (hh.2.2.2 k (by omega))) with e|e <;> rw [e] at wx <;> omega
  · intro v hv hn
    obtain ⟨e,he,he',he'',_⟩ := B.wall_three_sectors v hv
    have h1 : B.toPlaneTri.adj v (B.wPrev v) := ⟨e,he,he'⟩
    have h2 : B.toPlaneTri.adj v (B.wNext v) :=
      ⟨B.T.rotV^[3] e,by simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,B.T.vert_rotV,he],he''⟩
    have := lim v; have hl := lim (B.wPrev v); have hr := lim (B.wNext v)
    by_cases l : W (B.wPrev v) < 0
    · rw [hl.2.2.1 l] at h1; have := bound v hn h1; omega
    by_cases m : W (B.wNext v) < 0
    · rw [hr.2.2.1 m] at h2; have := bound v hn h2; omega
    omega
  · have nd := T.nd
    simp at nd
    have sub : ({x,y,z,a,b} : Finset V) ⊆ B.suppV := by
      intro v hv; apply mem_suppV_of_ne6 B.toPlaneTri
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with e|e|e|e|e <;> rw [e] <;> omega
    have cov : ∀ v, B.deg v < 6 → v = a ∨ v = b := by
      rcases excess_three_neg B T.hp with ⟨u,w,_,du,dw,H⟩|⟨u,v,w,_,_,_,du,dv,dw,H⟩
      · have h : ∀ t, B.deg t < 6 → t = u ∨ t = w := fun t ht => by simpa [H] using B.mem_negVerts_iff.mpr ht
        intro t ht
        have := h a (by omega); have := h b (by omega); have := h t ht; grind only
      · have : a = u ∨ a = v ∨ a = w := by
          simpa [H] using B.mem_negVerts_iff.mpr (show B.deg a < 6 by omega)
        grind only
    unfold PlaneTri.sigma
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [Finset.sum_insert (by simp; grind only),Finset.sum_insert (by simp; grind only),
        Finset.sum_insert (by simp; grind only),Finset.sum_pair (by grind only)]
      norm_num [wx,wy,wz,wa,wb,PlaneTri.defc,dx,dy,dz,da,db]
    · intro v _ hn
      have he : B.deg v = 6 := by
        by_contra h
        have := T.only h
        have hv : v ∈ B.negVerts → v = a ∨ v = b := fun k => cov v (B.mem_negVerts_iff.mp k)
        simp at hn; grind only
      simp [PlaneTri.defc,he]

end Core7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeCoreCheck -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Core7
variable {B : PhysPlane D V} {x y z : V} {p q r : D}

def Ears (B : PhysPlane D V) (p q r : D) : Prop :=
  B.deg (nbr7 B.T p 1) = 5 ∧ B.deg (nbr7 B.T q 1) = 5 ∧ B.deg (nbr7 B.T r 1) = 5

set_option maxHeartbeats 1000000 in
lemma check_xxyy (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    {i j : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] q) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] q) = b)
    (o0 : i < j) : Ears B p q r := by
  let l := B.T.rotVInv^[i] q
  let m := B.T.rotVInv^[j] q
  have H := @Slit.tree_xxyy D V G x y z a b p (B.T.twin r) l m
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vq) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vq) hb.2.2
    (iq := 6) (ir := i+1) (is := j+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq])
  rw [dx,dy,dz] at E
  have aux : ∀ (t : Fin 2) (i j : Fin 4),
      i.val+1 < j.val+1 → Slit.sweep [(i.val+1+1),(4+t.val),(j.val+1+1)-(i.val+1+1),(5-t.val),7-(j.val+1+1),6,7,7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨B.deg a-4,by omega⟩ ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,
    show 4+(B.deg a-4) = B.deg a by omega, show 5-(B.deg a-4) = B.deg b by omega] at test
  exact (test o0 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    {i j : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] q) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] r) = b)
    : Ears B p q r := by
  let l := B.T.rotVInv^[i] q
  let m := B.T.rotVInv^[j] r
  have H := @Slit.tree_xxyw D V G x y z a b p (B.T.twin r) l m
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vq) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vr) hb.2.2
    (iq := 6) (ir := i+1) (is := j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz] at E
  have aux : ∀ (t : Fin 2) (i j : Fin 4),
      Slit.sweep [(i.val+1+1),(4+t.val),7-(i.val+1+1),6,(j.val+1),(5-t.val),7-(j.val+1),7-6] 0 = ((0,0),-2) →
        i.val+1 = 3 ∧ j.val+1 = 1 ∧ 4+t.val = 5 := by decide +kernel
  have test := aux ⟨B.deg a-4,by omega⟩ ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,
    show 4+(B.deg a-4) = B.deg a by omega, show 5-(B.deg a-4) = B.deg b by omega] at test
  obtain ⟨rfl,rfl,h5⟩ := test E
  exact (T.rot.middle ((congrArg B.deg hb.2.2).trans (by omega)) ((congrArg B.deg ha.2.2).trans h5)).elim


set_option maxHeartbeats 1000000 in
lemma check_xxww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    {i j : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] r) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] r) = b)
    (o0 : i < j) : Ears B p q r := by
  let l := B.T.rotVInv^[i] r
  let m := B.T.rotVInv^[j] r
  have H := @Slit.tree_xxww D V G x y z a b p (B.T.twin r) l m
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vr) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vr) hb.2.2
    (iq := 6) (ir := i) (is := j)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [B.T.twin_invol]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz] at E
  have aux : ∀ (t : Fin 2) (i j : Fin 4),
      i.val+1 < j.val+1 → Slit.sweep [7,6,(i.val+1),(4+t.val),(j.val+1)-(i.val+1),(5-t.val),7-(j.val+1),7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨B.deg a-4,by omega⟩ ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,
    show 4+(B.deg a-4) = B.deg a by omega, show 5-(B.deg a-4) = B.deg b by omega] at test
  exact (test o0 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxyyy (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    {i j k : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] q) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] q) = b)
    (hc : 1 ≤ k ∧ k ≤ 4 ∧ B.T.head (B.T.rotVInv^[k] q) = c)
    (o0 : i < j) (o1 : j < k) : Ears B p q r := by
  let l := B.T.rotVInv^[i] q
  let m := B.T.rotVInv^[j] q
  let n := B.T.rotVInv^[k] q
  have H := @Slit.tree_xxyyy D V G x y z a b c p (B.T.twin r) l m n
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vq) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vq) hb.2.2
    (by simp only [n,vert_rotVInv_iter]; exact T.vq) hc.2.2
    (iq := 6) (ir := i+1) (is := j+1) (it := k+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq])
  rw [dx,dy,dz,dd.1,dd.2.1,dd.2.2] at E
  have aux : ∀ (i j k : Fin 4),
      i.val+1 < j.val+1 → j.val+1 < k.val+1 → Slit.sweep [(i.val+1+1),5,(j.val+1+1)-(i.val+1+1),5,(k.val+1+1)-(j.val+1+1),5,7-(k.val+1+1),6,7,7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at test
  exact (test o0 o1 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxyyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    {i j k : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] q) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] q) = b)
    (hc : 1 ≤ k ∧ k ≤ 4 ∧ B.T.head (B.T.rotVInv^[k] r) = c)
    (o0 : i < j) : Ears B p q r := by
  let l := B.T.rotVInv^[i] q
  let m := B.T.rotVInv^[j] q
  let n := B.T.rotVInv^[k] r
  have H := @Slit.tree_xxyyw D V G x y z a b c p (B.T.twin r) l m n
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vq) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vq) hb.2.2
    (by simp only [n,vert_rotVInv_iter]; exact T.vr) hc.2.2
    (iq := 6) (ir := i+1) (is := j+1) (it := k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz,dd.1,dd.2.1,dd.2.2] at E
  have aux : ∀ (i j k : Fin 4),
      i.val+1 < j.val+1 → Slit.sweep [(i.val+1+1),5,(j.val+1+1)-(i.val+1+1),5,7-(j.val+1+1),6,(k.val+1),5,7-(k.val+1),7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at test
  exact (test o0 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxyww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    {i j k : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] q) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] r) = b)
    (hc : 1 ≤ k ∧ k ≤ 4 ∧ B.T.head (B.T.rotVInv^[k] r) = c)
    (o0 : j < k) : Ears B p q r := by
  let l := B.T.rotVInv^[i] q
  let m := B.T.rotVInv^[j] r
  let n := B.T.rotVInv^[k] r
  have H := @Slit.tree_xxyww D V G x y z a b c p (B.T.twin r) l m n
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vq) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vr) hb.2.2
    (by simp only [n,vert_rotVInv_iter]; exact T.vr) hc.2.2
    (iq := 6) (ir := i+1) (is := j) (it := k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [B.T.twin_invol]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz,dd.1,dd.2.1,dd.2.2] at E
  have aux : ∀ (i j k : Fin 4),
      j.val+1 < k.val+1 → Slit.sweep [(i.val+1+1),5,7-(i.val+1+1),6,(j.val+1),5,(k.val+1)-(j.val+1),5,7-(k.val+1),7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at test
  exact (test o0 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxwww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    {i j k : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] r) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] r) = b)
    (hc : 1 ≤ k ∧ k ≤ 4 ∧ B.T.head (B.T.rotVInv^[k] r) = c)
    (o0 : i < j) (o1 : j < k) : Ears B p q r := by
  let l := B.T.rotVInv^[i] r
  let m := B.T.rotVInv^[j] r
  let n := B.T.rotVInv^[k] r
  have H := @Slit.tree_xxwww D V G x y z a b c p (B.T.twin r) l m n
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [l,vert_rotVInv_iter]; exact T.vr) ha.2.2
    (by simp only [m,vert_rotVInv_iter]; exact T.vr) hb.2.2
    (by simp only [n,vert_rotVInv_iter]; exact T.vr) hc.2.2
    (iq := 6) (ir := i) (is := j) (it := k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T.six (by rw [B.T.twin_invol]) (by rw [B.T.twin_invol]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz,dd.1,dd.2.1,dd.2.2] at E
  have aux : ∀ (i j k : Fin 4),
      i.val+1 < j.val+1 → j.val+1 < k.val+1 → Slit.sweep [7,6,(i.val+1),5,(j.val+1)-(i.val+1),5,(k.val+1)-(j.val+1),5,7-(k.val+1),7-6] 0 = ((0,0),-2) →
        False := by decide +kernel
  have test := aux ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at test
  exact (test o0 o1 E).elim


set_option maxHeartbeats 1000000 in
lemma check_xxxyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,a,z,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,a,z,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    {i j k : ℕ}
    (ha : 1 ≤ i ∧ i ≤ 4 ∧ B.T.head (B.T.rotVInv^[i] p) = a)
    (hb : 1 ≤ j ∧ j ≤ 4 ∧ B.T.head (B.T.rotVInv^[j] q) = b)
    (hc : 1 ≤ k ∧ k ≤ 4 ∧ B.T.head (B.T.rotVInv^[k] r) = c)
    : Ears B p q r := by
  let l := B.T.rotVInv^[i] p
  let m := B.T.rotVInv^[j] q
  let n := B.T.rotVInv^[k] r
  have H := @Slit.tree_xxxyw D V G x y a z b c p l (B.T.twin r) m n
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hT : G.T = B.T := congrArg PlaneTri.T hG
  rw [hd,hT] at H
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have E := H hn all T.vp T.head
    (by simp only [l,vert_rotVInv_iter]; exact T.vp) ha.2.2
    T.rot.rot.head (by unfold DartTri.head; rw [B.T.twin_invol,T.vr])
    (by simp only [m,vert_rotVInv_iter]; exact T.vq) hb.2.2
    (by simp only [n,vert_rotVInv_iter]; exact T.vr) hc.2.2
    (iq := i) (ir := 6) (is := j+1) (it := k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl T.six (by rw [Function.iterate_succ_apply,DartTri.rotVInv,B.T.twin_invol,T.pq]) (by rw [B.T.twin_invol])
  rw [dx,dy,dz,dd.1,dd.2.1,dd.2.2] at E
  have aux : ∀ (i j k : Fin 4),
      Slit.sweep [(j.val+1+1),5,7-(j.val+1+1),(i.val+1),5,6-(i.val+1),(k.val+1),5,7-(k.val+1),7-6] 0 = ((0,0),-2) →
        i.val+1 = 1 ∧ j.val+1 = 1 ∧ k.val+1 = 1 := by decide +kernel
  have test := aux ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at test
  obtain ⟨rfl,rfl,rfl⟩ := test E
  exact ⟨(congrArg B.deg ha.2.2).trans dd.1,(congrArg B.deg hb.2.2).trans dd.2.1,
    (congrArg B.deg hc.2.2).trans dd.2.2⟩

end Core7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeCoreSort -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Core7
variable {B : PhysPlane D V} {x y z : V} {p q r : D}

set_option maxHeartbeats 900000 in
lemma sort_xxyy (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    (Ha : Block7 B q a) (Hb : Block7 B q b) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  have nab : ia ≠ ib := by intro h; rw [h] at ha; grind only
  have order : (ia < ib) ∨ (ib < ia) := by omega
  rcases order with h0|h1
  · exact T.check_xxyy G hG (a := a) (b := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb (by omega)
  · exact T.check_xxyy G hG (a := b) (b := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb ha (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    (Ha : Block7 B q a) (Hb : Block7 B r b) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  exact T.check_xxyw G hG (a := a) (b := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb 


set_option maxHeartbeats 900000 in
lemma sort_xxww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hn : [x,y,z,a,b].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V))
    (dd : 4 ≤ B.deg a ∧ B.deg a ≤ 5 ∧ B.deg a + B.deg b = 9)
    (Ha : Block7 B r a) (Hb : Block7 B r b) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  have nab : ia ≠ ib := by intro h; rw [h] at ha; grind only
  have order : (ia < ib) ∨ (ib < ia) := by omega
  rcases order with h0|h1
  · exact T.check_xxww G hG (a := a) (b := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb (by omega)
  · exact T.check_xxww G hG (a := b) (b := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb ha (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxyyy (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    (Ha : Block7 B q a) (Hb : Block7 B q b) (Hc : Block7 B q c) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  obtain ⟨ic,hc⟩ := Hc
  have nab : ia ≠ ib := by intro h; rw [h] at ha; grind only
  have nac : ia ≠ ic := by intro h; rw [h] at ha; grind only
  have nbc : ib ≠ ic := by intro h; rw [h] at hb; grind only
  have order : (ia < ib ∧ ib < ic) ∨ (ia < ic ∧ ic < ib) ∨ (ib < ia ∧ ia < ic) ∨ (ib < ic ∧ ic < ia) ∨ (ic < ia ∧ ia < ib) ∨ (ic < ib ∧ ib < ia) := by omega
  rcases order with h0|h1|h2|h3|h4|h5
  · exact T.check_xxyyy G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb hc (by omega) (by omega)
  · exact T.check_xxyyy G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hc hb (by omega) (by omega)
  · exact T.check_xxyyy G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb ha hc (by omega) (by omega)
  · exact T.check_xxyyy G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb hc ha (by omega) (by omega)
  · exact T.check_xxyyy G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hc ha hb (by omega) (by omega)
  · exact T.check_xxyyy G hG (a := c) (b := b) (c := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hc hb ha (by omega) (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxyyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    (Ha : Block7 B q a) (Hb : Block7 B q b) (Hc : Block7 B r c) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  obtain ⟨ic,hc⟩ := Hc
  have nab : ia ≠ ib := by intro h; rw [h] at ha; grind only
  have order : (ia < ib) ∨ (ib < ia) := by omega
  rcases order with h0|h1
  · exact T.check_xxyyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb hc (by omega)
  · exact T.check_xxyyw G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb ha hc (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxyww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    (Ha : Block7 B q a) (Hb : Block7 B r b) (Hc : Block7 B r c) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  obtain ⟨ic,hc⟩ := Hc
  have nbc : ib ≠ ic := by intro h; rw [h] at hb; grind only
  have order : (ib < ic) ∨ (ic < ib) := by omega
  rcases order with h0|h1
  · exact T.check_xxyww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb hc (by omega)
  · exact T.check_xxyww G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hc hb (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxwww (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    (Ha : Block7 B r a) (Hb : Block7 B r b) (Hc : Block7 B r c) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  obtain ⟨ic,hc⟩ := Hc
  have nab : ia ≠ ib := by intro h; rw [h] at ha; grind only
  have nac : ia ≠ ic := by intro h; rw [h] at ha; grind only
  have nbc : ib ≠ ic := by intro h; rw [h] at hb; grind only
  have order : (ia < ib ∧ ib < ic) ∨ (ia < ic ∧ ic < ib) ∨ (ib < ia ∧ ia < ic) ∨ (ib < ic ∧ ic < ia) ∨ (ic < ia ∧ ia < ib) ∨ (ic < ib ∧ ib < ia) := by omega
  rcases order with h0|h1|h2|h3|h4|h5
  · exact T.check_xxwww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb hc (by omega) (by omega)
  · exact T.check_xxwww G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hc hb (by omega) (by omega)
  · exact T.check_xxwww G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb ha hc (by omega) (by omega)
  · exact T.check_xxwww G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hb hc ha (by omega) (by omega)
  · exact T.check_xxwww G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hc ha hb (by omega) (by omega)
  · exact T.check_xxwww G hG (a := c) (b := b) (c := a)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) hc hb ha (by omega) (by omega)


set_option maxHeartbeats 900000 in
lemma sort_xxxyw (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hn : [x,y,z,a,b,c].Nodup)
    (all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V))
    (dd : B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5)
    (Ha : Block7 B p a) (Hb : Block7 B q b) (Hc : Block7 B r c) : Ears B p q r := by
  simp at hn
  obtain ⟨ia,ha⟩ := Ha
  obtain ⟨ib,hb⟩ := Hb
  obtain ⟨ic,hc⟩ := Hc
  exact T.check_xxxyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by intro u hu; have := all u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
      (by omega) ha hb hc 

end Core7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeCoreEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Core7
variable {B : PhysPlane D V} {x y z : V} {p q r : D}

lemma Ears.back (h : Ears B q r p) : Ears B p q r := ⟨h.2.2,h.1,h.2.1⟩

set_option maxHeartbeats 5000000 in
lemma close2 (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : V}
    (hN : B.negVerts = {a,b})
    (da : B.deg a = 4) (db : B.deg b = 5) : Ears B p q r := by
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have nd := T.nd
  simp at nd
  have hn : [x,y,z,a,b].Nodup := by simp; grind (splits := 24) only
  simp at hn
  have all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b} : Finset V) :=
    fun u hu => by simpa [hN] using T.only hu
  obtain Ha|Ha|Ha := T.cover (u := a) (by omega)
  all_goals obtain Hb|Hb|Hb := T.cover (u := b) (by omega)
  · exact Ears.back (T.rot.sort_xxww G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb)
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyw G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb))
  · exact Ears.back (T.rot.sort_xxyw G hG (a := b) (b := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha)
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyw G hG (a := b) (b := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha))
  · exact T.sort_xxyy G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb
  · exact T.sort_xxyw G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb
  · exact Ears.back (T.rot.sort_xxyw G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb)
  · exact T.sort_xxyw G hG (a := b) (b := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha
  · exact T.sort_xxww G hG (a := a) (b := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb


set_option maxHeartbeats 5000000 in
lemma close3 (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b c : V}
    (hN : B.negVerts = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : B.deg a = 5) (db : B.deg b = 5) (dc : B.deg c = 5) : Ears B p q r := by
  have dx := T.dx
  have dy := T.dy
  have dz := T.dz
  have nd := T.nd
  simp at nd
  have hn : [x,y,z,a,b,c].Nodup := by simp; grind (splits := 24) only
  simp at hn
  have all : ∀ u, B.deg u ≠ 6 → u ∈ ({x,y,z,a,b,c} : Finset V) :=
    fun u hu => by simpa [hN] using T.only hu
  obtain Ha|Ha|Ha := T.cover (u := a) (by omega)
  all_goals obtain Hb|Hb|Hb := T.cover (u := b) (by omega)
  all_goals obtain Hc|Hc|Hc := T.cover (u := c) (by omega)
  · exact Ears.back (T.rot.sort_xxwww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc)
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc))
  · exact Ears.back (T.rot.sort_xxyww G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hc Ha Hb)
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyyw G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hc Hb))
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc))
  · exact T.sort_xxxyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc
  · exact Ears.back (T.rot.sort_xxyww G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha Hc)
  · exact T.sort_xxxyw G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hc Hb
  · exact Ears.back (T.rot.sort_xxyyw G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Hc Ha)
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyyw G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Hc Ha))
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyww G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha Hc))
  · exact T.sort_xxxyw G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha Hc
  · exact Ears.back (Ears.back (T.rot.rot.sort_xxyww G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hc Ha Hb))
  · exact T.sort_xxyyy G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc
  · exact T.sort_xxyyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc
  · exact T.sort_xxxyw G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hc Ha Hb
  · exact T.sort_xxyyw G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hc Hb
  · exact T.sort_xxyww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc
  · exact Ears.back (T.rot.sort_xxyww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc)
  · exact T.sort_xxxyw G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Hc Ha
  · exact Ears.back (T.rot.sort_xxyyw G hG (a := a) (b := c) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hc Hb)
  · exact T.sort_xxxyw G hG (a := c) (b := b) (c := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hc Hb Ha
  · exact T.sort_xxyyw G hG (a := b) (b := c) (c := a)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Hc Ha
  · exact T.sort_xxyww G hG (a := b) (b := a) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hb Ha Hc
  · exact Ears.back (T.rot.sort_xxyyw G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc)
  · exact T.sort_xxyww G hG (a := c) (b := a) (c := b)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Hc Ha Hb
  · exact T.sort_xxwww G hG (a := a) (b := b) (c := c)
      (by simp; grind only) (by simpa [or_assoc,or_comm,or_left_comm] using all)
      (by omega) Ha Hb Hc

theorem ears (T : Core7 B x y z p q r) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    B.deg (B.toPlaneTri.oppRight p) = 5 ∧ B.deg (B.toPlaneTri.oppRight q) = 5 ∧
      B.deg (B.toPlaneTri.oppRight r) = 5 := by
  rw [← T.first,← T.rot.first,← T.rot.rot.first]
  rcases excess_three_neg B T.hp with ⟨a,b,_,ha,hb,hN⟩ | ⟨a,b,c,ab,ac,bc,ha,hb,hc,hN⟩
  · exact T.close2 G hG hN ha hb
  · exact T.close3 G hG hN ab ac bc ha hb hc

end Core7

end Conjectures.ArxivProblems.TriangularMinusOneAux
