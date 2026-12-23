import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeDoubleSort

/-! ### ExcessThreeDominates -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


set_option maxHeartbeats 900000 in
lemma p3_dominates (B : PhysPlane D V) (hp : B.toPlaneTri.totalP = 3)
    (R : V → Prop) (reg : ∀ z, R z → B.deg z = 6)
    (ind : ∀ u v, R u → R v → ¬ B.toPlaneTri.adj u v)
    (pp : ∀ d, B.T.vert d ∈ B.posVerts → B.T.head d ∈ B.posVerts →
      B.toPlaneTri.oppLeft d ∈ B.posVerts ∨ B.toPlaneTri.oppRight d ∈ B.posVerts ∨
      (R (B.toPlaneTri.oppLeft d) ∧ R (B.toPlaneTri.oppRight d)))
    (pr : ∀ u v, u ∈ B.posVerts → R v → B.toPlaneTri.adj u v →
      ∃ w ∈ B.posVerts, B.toPlaneTri.adj u w ∧ B.toPlaneTri.adj v w)
    {z : V} (hz : B.deg z < 6) : ∃ u ∈ B.posVerts, B.toPlaneTri.adj u z := by
  by_contra! hn
  let W : V → ℤ := fun t => if t ∈ B.posVerts then 6 else if R t then 3 else if t = z then -2 else 0
  have nn : ∀ u, u ≠ z → 0 ≤ W u := by intro u h; unfold W; split_ifs <;> omega
  have pos : ∀ u, u ∈ B.posVerts → W u = 6 := fun u hu => by simp [W,hu]
  have mid : ∀ u, R u → W u = 3 := by
    intro u hu; simp [W,B.mem_posVerts_iff,reg u hu,hu]
  have lim : ∀ u, -2 ≤ W u ∧ W u ≤ 6 ∧ (u ∉ B.posVerts → W u ≤ 3) ∧
      (u ∉ B.posVerts → ¬ R u → W u ≤ 0) := by
    intro u; unfold W; split_ifs <;> grind only
  have near : ∀ u v, u ∈ B.posVerts → B.toPlaneTri.adj u v → 0 ≤ W v :=
    fun u v hu h => nn _ (fun e => hn _ hu (e ▸ h))
  have both : ∀ d, B.T.vert d ∈ B.posVerts → B.T.head d ∈ B.posVerts →
      6 ≤ W (B.toPlaneTri.oppLeft d) + W (B.toPlaneTri.oppRight d) := by
    intro d hv hh
    have := near _ _ hv (B.toPlaneTri.adj_vert_oppLeft d)
    have := near _ _ hv (B.toPlaneTri.adj_vert_oppRight d)
    rcases pp d hv hh with h|h|⟨h,k⟩
    · rw [pos _ h]; omega
    · rw [pos _ h]; omega
    · rw [mid _ h,mid _ k]; decide
  have radial : ∀ d, B.T.vert d ∈ B.posVerts →
      W (B.T.vert d) + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6 := by
    intro d hv
    have := near _ _ hv (B.toPlaneTri.adj_vert_oppLeft d)
    have := near _ _ hv (B.toPlaneTri.adj_vert_oppRight d)
    rw [pos _ hv]
    by_cases hh : B.T.head d ∈ B.posVerts
    · have := both d hv hh; rw [pos _ hh]; omega
    have := lim (B.T.head d)
    by_cases hr : R (B.T.head d)
    · obtain ⟨w,hw,h1,h2⟩ := pr _ _ hv hr ⟨d,rfl,rfl⟩
      have h := pos _ hw
      rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl h1 h2 with e|e <;>
        rw [e] at h <;> omega
    have := (lim _).2.2.2 hh hr; omega
  apply p3_star_contra B W (fun _ => False) (fun _ h => h.elim)
  · intro d _ _
    have := (lim (B.T.vert d)).2.1
    have := (lim (B.T.head d)).2.1
    have := (lim (B.toPlaneTri.oppLeft d)).1
    by_cases hv : B.T.vert d ∈ B.posVerts
    · have := near _ _ hv (B.toPlaneTri.adj_vert_oppLeft d); omega
    by_cases hh : B.T.head d ∈ B.posVerts
    · have := near _ _ hh (B.toPlaneTri.adj_head_oppLeft d); omega
    have := (lim _).2.2.1 hv; have := (lim _).2.2.1 hh; omega
  · intro d _ _
    by_cases hv : B.T.vert d ∈ B.posVerts
    · exact radial d hv
    by_cases hh : B.T.head d ∈ B.posVerts
    · have h := radial (B.T.twin d) hh
      have ht : B.T.head (B.T.twin d) = B.T.vert d := by unfold DartTri.head; rw [B.T.twin_invol]
      rw [ht,oppLeft_twin,oppRight_twin] at h
      change W (B.T.head d) + _ - _ - _ ≤ 6 at h
      omega
    have := (lim _).2.2.1 hv
    have := (lim _).2.2.1 hh
    have := (lim (B.toPlaneTri.oppLeft d)).1
    have := (lim (B.toPlaneTri.oppRight d)).1
    have opp : 0 ≤ W (B.toPlaneTri.oppLeft d) ∨ 0 ≤ W (B.toPlaneTri.oppRight d) := by
      by_cases he : B.toPlaneTri.oppLeft d = z
      · exact .inr (nn _ (fun h => B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d (he.trans h.symm)))
      exact .inl (nn _ he)
    by_cases h1 : R (B.T.vert d)
    · have := (lim _).2.2.2 hh (fun h2 => ind _ _ h1 h2 ⟨d,rfl,rfl⟩); omega
    have := (lim _).2.2.2 hv h1; omega
  · intro u hu _
    have := (lim (B.wPrev u)).1; have := (lim (B.wNext u)).1
    by_cases h : u ∈ B.posVerts
    · obtain ⟨e,he,hp',hn',_⟩ := B.wall_three_sectors u hu
      have := near u (B.wPrev u) h ⟨e,he,hp'⟩
      rw [pos _ h]; omega
    have := (lim _).2.2.1 h; omega
  · have nz : z ∉ B.posVerts := by rw [B.mem_posVerts_iff]; omega
    have nr : ¬ R z := by intro h; have := reg _ h; omega
    have sub : insert z B.posVerts ⊆ B.suppV :=
      Finset.insert_subset (mem_suppV_of_ne6 B.toPlaneTri (by omega)) (Finset.filter_subset _ _)
    unfold PlaneTri.sigma
    rw [← Finset.sum_subset sub (by
      intro u _ hn'
      simp only [Finset.mem_insert,not_or] at hn'
      by_cases h : R u
      · simp [PlaneTri.defc,reg u h]
      simp [W,hn'.1,hn'.2,h] : ∀ u ∈ B.suppV, u ∉ insert z B.posVerts →
        (W u : ℝ) * B.toPlaneTri.defc u = 0), Finset.sum_insert nz]
    have s : ∑ u ∈ B.posVerts, (W u : ℝ) * B.toPlaneTri.defc u = 18 := by
      calc
        _ = 6 * ((∑ u ∈ B.posVerts, B.toPlaneTri.defc u : ℤ) : ℝ) := by
          rw [Int.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u hu => by rw [pos _ hu]; norm_num)
        _ = _ := by rw [B.sum_defc_posVerts_eq_totalP,hp]; norm_num
    rw [s,show W z = -2 by simp [W,nz,nr]]
    have h : (B.toPlaneTri.defc z : ℝ) ≤ -1 := by
      exact_mod_cast (show B.toPlaneTri.defc z ≤ -1 by unfold PlaneTri.defc; omega)
    push_cast; linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeJoined -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


structure Joined87 (B : PhysPlane D V) (x y : V) : Prop where
  dx : B.deg x = 8
  dy : B.deg y = 7
  hp : B.toPlaneTri.totalP = 3
  edge : B.toPlaneTri.adj x y

namespace Joined87

variable {B : PhysPlane D V} {x y : V}

lemma pos (P : Joined87 B x y) : B.posVerts = {x,y} := by
  have hx := P.dx
  have hy := P.dy
  have hp := P.hp
  ext z
  rw [B.mem_posVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_contra! h
    have sub : ({z,x,y} : Finset V) ⊆ B.suppV := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      apply mem_suppV_of_ne6 B.toPlaneTri
      rcases hw with he | he | he <;> rw [he] <;> omega
    have hs := Finset.sum_le_sum_of_subset (f := B.toPlaneTri.posExc) sub
    rw [Finset.sum_insert (by simp [h]),Finset.sum_pair (p3_ne (G := B) P.edge)] at hs
    change _ ≤ B.toPlaneTri.totalP at hs
    unfold PlaneTri.posExc at hs; omega
  · rintro (rfl | rfl) <;> omega

lemma only (P : Joined87 B x y) (z : V) (hz : B.deg z ≠ 6) :
    z = x ∨ z = y ∨ z ∈ B.negVerts := by
  rcases lt_or_gt_of_ne hz with h|h
  · exact .inr (.inr (B.mem_negVerts_iff.mpr h))
  have := B.mem_posVerts_iff.mpr h
  simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at this
  exact this.imp_right Or.inl

lemma far (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    ∃ a, B.deg a < 6 ∧ ¬ B.toPlaneTri.adj x a ∧ ¬ B.toPlaneTri.adj y a := by
  by_contra! h
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have hx := P.dx
  have hy := P.dy
  obtain ⟨p,hp,hp'⟩ := (show G.toPlaneTri.adj x y by rw [hG]; exact P.edge)
  have cov : ∀ z, G.deg z < 6 → G.toPlaneTri.adj x z ∨ G.toPlaneTri.adj y z := by
    rw [hd,hG]
    exact fun z hz => or_iff_not_imp_left.mpr (h z hz)
  rcases excess_three_neg B P.hp with ⟨a,b,_,ha,hb,hN⟩ | ⟨a,b,c,ab,ac,bc,ha,hb,hc,hN⟩
  · exact Slit.double2 G (a := a) (b := b) hp hp' (by rwa [hd]) (by rwa [hd])
      (by simp; grind) (fun z hz => by simpa [hN] using P.only z (by rwa [← hd]))
      (by rw [hd]; exact ⟨ha,hb⟩) cov
  · exact Slit.double3 G (a := a) (b := b) (c := c) hp hp' (by rwa [hd]) (by rwa [hd])
      (by simp; grind (splits := 20)) (fun z hz => by simpa [hN] using P.only z (by rwa [← hd]))
      (by rw [hd]; exact ⟨ha,hb,hc⟩) cov

lemma mixed (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {d : D} (hd : B.T.vert d = x) (hd' : B.T.head d = y) :
    (B.deg (B.toPlaneTri.oppLeft d) < 6 ∧ B.deg (B.toPlaneTri.oppRight d) = 6) ∨
    (B.deg (B.toPlaneTri.oppRight d) < 6 ∧ B.deg (B.toPlaneTri.oppLeft d) = 6) := by
  let R := fun z => B.toPlaneTri.adj x z ∧ B.toPlaneTri.adj y z
  have hl : R (B.toPlaneTri.oppLeft d) :=
    ⟨hd ▸ B.toPlaneTri.adj_vert_oppLeft d,hd' ▸ B.toPlaneTri.adj_head_oppLeft d⟩
  have hr : R (B.toPlaneTri.oppRight d) :=
    ⟨hd ▸ B.toPlaneTri.adj_vert_oppRight d,hd' ▸ B.toPlaneTri.adj_head_oppRight d⟩
  have hle : ∀ z, R z → B.deg z ≤ 6 := by
    intro z hz; by_contra! h
    have := B.mem_posVerts_iff.mpr h
    simp [P.pos,(p3_ne (G := B) hz.1).symm,(p3_ne (G := B) hz.2).symm] at this
  have hcase : ∀ z, R z → z = B.toPlaneTri.oppLeft d ∨ z = B.toPlaneTri.oppRight d :=
    fun z hz => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hd hd' hz.1 hz.2
  have hx := P.dx
  have hy := P.dy
  have nc : ¬ (B.deg (B.toPlaneTri.oppLeft d) < 6 ∧ B.deg (B.toPlaneTri.oppRight d) < 6) :=
    fun h => no_P3_critical G B hG P.hp (x := x) (y := y) ⟨d,hd,hd',by omega,by omega,h⟩
  have := hle _ hl
  have := hle _ hr
  by_contra h
  have reg : ∀ z, R z → B.deg z = 6 := by
    intro z hz; rcases hcase z hz with e|e <;> rw [e] <;> omega
  obtain ⟨z,hz,hx',hy'⟩ := P.far G hG
  have ind : ∀ u v, R u → R v → ¬ B.toPlaneTri.adj u v := by
    intro u v hu hv ha
    have hn := p3_ne (G := B) ha
    have no := B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d
    have hs := B.toPlaneTri.adj_symm ha
    have := hcase u hu; have := hcase v hv; grind only
  have pp : ∀ e, B.T.vert e ∈ B.posVerts → B.T.head e ∈ B.posVerts →
      R (B.toPlaneTri.oppLeft e) ∧ R (B.toPlaneTri.oppRight e) := by
    intro e he he'
    simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at he he'
    have := B.no_loop e
    have := B.toPlaneTri.adj_vert_oppLeft e; have := B.toPlaneTri.adj_head_oppLeft e
    have := B.toPlaneTri.adj_vert_oppRight e; have := B.toPlaneTri.adj_head_oppRight e
    unfold R; grind only
  obtain ⟨w,hw,ha⟩ := p3_dominates B P.hp R reg ind
    (fun e hv hh => .inr (.inr (pp e hv hh))) (by
      intro u v hu hv _
      simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact ⟨y,by simp [P.pos],P.edge,B.toPlaneTri.adj_symm hv.2⟩
      · exact ⟨x,by simp [P.pos],B.toPlaneTri.adj_symm P.edge,B.toPlaneTri.adj_symm hv.1⟩) hz
  simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at hw
  grind only

end Joined87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBent -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 1200000 in
lemma tree_xxxxa (G : HomotopyDiskPlane D V) {x y a b c w : V} {p q r s t : D}
    (hnod : [x,y,a,b,c,w].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c,w} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = b)
    (hs : G.T.vert s = x) (hs' : G.T.head s = c)
    (ht : G.T.vert t = a) (ht' : G.T.head t = w)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < is) (hox3 : is < G.deg x) (hoa0 : 0 < it) (hoa1 : it < G.deg a)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] p = s)
    (het : G.T.rotVInv^[it] (G.T.twin q) = t) :
    sweep [G.deg y,iq,it,G.deg w,G.deg a-it,ir-iq,G.deg b,is-ir,G.deg c,G.deg x-is] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {w,c,b,a,y,x}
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
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = x := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = w := ht'
  have tht : G.T.head (G.T.twin t) = a := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2,tux3⟩ := at_four G.toPlaneTri hp hox0 hox1 hox2 hox3 heq her hes outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  obtain ⟨tua0,tua1⟩ := turn1 G.toPlaneTri tvq hoa0 hoa1 het outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvs outc
  rw [G.T.twin_invol] at tuc0
  have tuw0 := turn0 G.toPlaneTri tvt outw
  rw [G.T.twin_invol] at tuw0
  let L := [p,(G.T.twin p),q,t,(G.T.twin t),(G.T.twin q),r,(G.T.twin r),s,(G.T.twin s)]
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
    (.cons tuy0 (.cons tux0 (.cons tua0 (.cons tuw0 (.cons tua1 (.cons tux1 (.cons tub0 (.cons tux2 (.cons tuc0 (.cons tux3 (.nil _))))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxxxc (G : HomotopyDiskPlane D V) {x y a b c w : V} {p q r s t : D}
    (hnod : [x,y,a,b,c,w].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c,w} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = b)
    (hs : G.T.vert s = x) (hs' : G.T.head s = c)
    (ht : G.T.vert t = c) (ht' : G.T.head t = w)
    {iq ir is it : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < is) (hox3 : is < G.deg x) (hoc0 : 0 < it) (hoc1 : it < G.deg c)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] p = s)
    (het : G.T.rotVInv^[it] (G.T.twin s) = t) :
    sweep [G.deg y,iq,G.deg a,ir-iq,G.deg b,is-ir,it,G.deg w,G.deg c-it,G.deg x-is] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,(G.T.twin t),s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {w,c,b,a,y,x}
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
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = x := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = w := ht'
  have tht : G.T.head (G.T.twin t) = c := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outw : ∀ d ∈ C, G.T.vert d = w → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2,tux3⟩ := at_four G.toPlaneTri hp hox0 hox1 hox2 hox3 heq her hes outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  obtain ⟨tuc0,tuc1⟩ := turn1 G.toPlaneTri tvs hoc0 hoc1 het outc
  rw [G.T.twin_invol] at tuc0
  have tuw0 := turn0 G.toPlaneTri tvt outw
  rw [G.T.twin_invol] at tuw0
  let L := [p,(G.T.twin p),q,(G.T.twin q),r,(G.T.twin r),s,t,(G.T.twin t),(G.T.twin s)]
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
    (.cons tuy0 (.cons tux0 (.cons tua0 (.cons tux1 (.cons tub0 (.cons tux2 (.cons tuc0 (.cons tuw0 (.cons tuc1 (.cons tux3 (.nil _))))))))))) hn hc

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeExtra -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Joined87
variable {B : PhysPlane D V} {x y : V}

set_option maxHeartbeats 900000 in
lemma extra (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {d : D} (hd : B.T.vert d = x) (hd' : B.T.head d = y)
    {u v b : V} (opp : (B.toPlaneTri.oppLeft d = u ∧ B.toPlaneTri.oppRight d = v) ∨
      (B.toPlaneTri.oppLeft d = v ∧ B.toPlaneTri.oppRight d = u))
    (du : B.deg u < 6) (dv : B.deg v = 6)
    (xb : B.toPlaneTri.adj x b) (bu : b ≠ u) (db : B.deg b < 6) :
    B.deg u = 5 ∧ B.deg b = 5 ∧ ∃ w, [x,y,u,b,v,w].Nodup ∧ B.deg w = 5 ∧
      B.toPlaneTri.adj v w ∧
      (∀ z, B.deg z ≠ 6 → z ∈ ({x,y,u,b,v,w} : Finset V)) ∧
      (∀ z, B.deg z < 6 → B.toPlaneTri.adj x z → z = u ∨ z = b) := by
  have dx := P.dx
  have dy := P.dy
  have xu : B.toPlaneTri.adj x u := by
    have := B.toPlaneTri.adj_vert_oppLeft d
    have := B.toPlaneTri.adj_vert_oppRight d; grind only
  obtain ⟨w,dw,nx,_⟩ := P.far G hG
  have wu : w ≠ u := by rintro rfl; contradiction
  have wb : w ≠ b := by rintro rfl; contradiction
  have neg : B.deg u = 5 ∧ B.deg b = 5 ∧ B.deg w = 5 ∧
      ∀ z, B.deg z < 6 → z = u ∨ z = b ∨ z = w := by
    have a := B.mem_negVerts_iff.mpr du
    have a' := B.mem_negVerts_iff.mpr db
    have a'' := B.mem_negVerts_iff.mpr dw
    rcases excess_three_neg B P.hp with ⟨i,j,_,di,dj,e⟩|⟨i,j,k,_,_,_,di,dj,dk,e⟩
    · simp only [e,Finset.mem_insert,Finset.mem_singleton] at a a' a''
      grind only
    · have all : ∀ z, B.deg z < 6 → z = i ∨ z = j ∨ z = k :=
        fun z h => by simpa [e] using B.mem_negVerts_iff.mpr h
      have h5 : ∀ z, B.deg z < 6 → B.deg z = 5 := by
        intro z hz; rcases all z hz with h|h|h <;> rwa [h]
      refine ⟨h5 _ du,h5 _ db,h5 _ dw,?_⟩
      intro z hz
      have := all z hz; have := all u du; have := all b db; have := all w dw
      grind (splits := 30) only
  obtain ⟨du5,db5,dw5,neg⟩ := neg
  have hn : [x,y,u,b,v,w].Nodup := by simp; grind (splits := 25) only
  refine ⟨du5,db5,w,hn,dw5,?_,?_,?_⟩
  · simp at hn
    obtain ⟨H,_,deg,_,keep,avoid,_⟩ := flip_ge_five G B hG (d := d)
      ⟨by rw [hd,dx]; decide,by rw [hd',dy]; decide⟩
    have eqd : ∀ z, (H.deg z : ℤ) = (B.deg z : ℤ) -
        (if z = x ∨ z = y then 1 else 0) + (if z = u ∨ z = v then 1 else 0) := by
      intro z; rw [deg,hd,hd']
      rcases opp with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> simp [or_comm]
    have hx : H.deg x = 7 := by have := eqd x; grind only
    have hv : H.deg v = 7 := by have := eqd v; grind only
    have hb : H.deg b = 5 := by have := eqd b; grind only
    have hw : H.deg w = 5 := by have := eqd w; grind only
    have only' : ∀ z, H.deg z ≠ 6 → z = x ∨ z = v ∨ z = b ∨ z = w := by
      intro z hz
      have := eqd z
      have orig : B.deg z = 6 ∨ z = x ∨ z = y ∨ z = u ∨ z = b ∨ z = w := by
        by_cases h : B.deg z = 6
        · exact .inl h
        rcases P.only z h with e|e|e
        · exact .inr (.inl e)
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr (neg z (B.mem_negVerts_iff.mp e))))
      grind (splits := 30) only
    have hxb := keep x b (by rw [hd']; grind only) (by rw [hd']; grind only) xb
    have hvw := lemma_pairs H x v b w (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) (by grind only) hx hv hb hw only' hxb
    by_contra h
    exact avoid v w (by grind only) (by grind only) h hvw
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases P.only z hz with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    have := neg z (B.mem_negVerts_iff.mp e)
    grind only
  · intro z hz hxz
    rcases neg z hz with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (nx (h ▸ hxz)).elim

end Joined87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeJoinedWeight -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Joined87

variable {B : PhysPlane D V} {x y : V}

def Admissible (w : Fin 8 → ℤ) : Prop :=
  ∀ i, 0 ≤ w i ∧ w i ≤ 6 ∧ 9 + w i - 2 * w (i-1) ≤ 12 ∧
    9 + w i - 2 * w (i+1) ≤ 12 ∧ 9 + w i - w (i-1) - w (i+1) ≤ 6 ∧
    4 ≤ w i + w (i-3)

def w1 (i : Fin 8) : ℤ :=
  match i.val with | 0 | 3 => 3 | 1 | 2 => 0 | _ => 6

def w2 (i : Fin 8) : ℤ :=
  match i.val with | 1 | 4 | 6 => 3 | 5 => 0 | _ => 6

lemma valid1 : Admissible w1 := by unfold Admissible; decide
lemma valid2 : Admissible w2 := by unfold Admissible; decide
lemma valid3 : Admissible (fun i => w1 (-i)) := by unfold Admissible; decide
lemma valid4 : Admissible (fun i => w2 (-i)) := by unfold Admissible; decide

def rim (B : PhysPlane D V) (p : D) (i : Fin 8) := B.T.head (B.T.rotVInv^[i.val] p)

lemma rim_rot (P : Joined87 B x y) {p : D} (hp : B.T.vert p = x) (i : Fin 8) :
    B.T.rotVInv (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i+1).val] p := by
  have h := rotVInv_pow_deg B.toPlaneTri p
  rw [hp,P.dx] at h
  fin_cases i <;> first | rfl | exact h

lemma rim_side (P : Joined87 B x y) {p : D} (hp : B.T.vert p = x) (i : Fin 8) :
    B.toPlaneTri.oppLeft (B.T.rotVInv^[i.val] p) = rim B p (i-1) ∧
    B.toPlaneTri.oppRight (B.T.rotVInv^[i.val] p) = rim B p (i+1) := by
  constructor
  · have h := P.rim_rot hp (i-1)
    rw [sub_add_cancel] at h
    have hk : B.T.rotV (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i-1).val] p := by
      rw [← h,B.T.rotV_rotVInv]
    unfold rim; rw [← hk]
    unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [B.T.twin_invol]
  · unfold rim; rw [← P.rim_rot hp i]
    unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head; rw [← B.T.vert_nextF]; rfl

lemma rim_inj (P : Joined87 B x y) {p : D} (hp : B.T.vert p = x) : Function.Injective (rim B p) := by
  intro i j h
  exact Fin.ext (Slit.idx_eq B.toPlaneTri p (by rw [hp,P.dx]; exact i.isLt)
    (by rw [hp,P.dx]; exact j.isLt)
    (B.no_parallel _ _ (by rw [vert_rotVInv_iter,vert_rotVInv_iter]) h))

lemma rim_idx (P : Joined87 B x y) {p : D} (hp : B.T.vert p = x) {d : D} (hd : B.T.vert d = x) :
    ∃ i : Fin 8, B.T.rotVInv^[i.val] p = d := by
  obtain ⟨k,hk,e⟩ := rotVInv_trans B.toPlaneTri p d (hp.trans hd.symm)
  rw [hp,P.dx] at hk; exact ⟨⟨k,hk⟩,e⟩

set_option maxHeartbeats 900000 in
lemma weight (P : Joined87 B x y) {p : D} (hp : B.T.vert p = x) (hp' : B.T.head p = y)
    (u : Fin 8) (du : B.deg (rim B p u) < 6)
    (w : Fin 8 → ℤ) (hw : Admissible w)
    (zero : ∀ i, B.deg (rim B p i) < 6 → i ≠ u → w i = 0)
    (score : 2 ≤ w 0 + w u * (B.toPlaneTri.defc (rim B p u))) : False := by
  let W : V → ℤ := fun z => if z = x then 9 else if h : ∃ i, rim B p i = z then w h.choose else 0
  have wx : W x = 9 := by simp [W]
  have adj : ∀ i, B.toPlaneTri.adj x (rim B p i) :=
    fun i => ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩
  have wr : ∀ i, W (rim B p i) = w i := by
    intro i
    have h : ∃ j, rim B p j = rim B p i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (p3_ne (G := B) (adj i)).symm,dite_eq_left h,P.rim_inj hp h.choose_spec]
  have wy : W y = w 0 := by rw [← hp']; exact wr 0
  have lo : ∀ z, 0 ≤ W z := by
    intro z; unfold W; split_ifs
    · decide
    · exact (hw _).1
    · decide
  have up : ∀ z, z ≠ x → W z ≤ 6 ∧ (0 < W z → B.toPlaneTri.adj x z) := by
    intro z hn; unfold W; rw [ite_eq_right hn]; split_ifs with h
    · exact ⟨(hw _).2.1,fun _ => by rw [← h.choose_spec]; exact adj _⟩
    · simp
  have rad : ∀ d, B.T.vert d = x →
      9 + W (B.T.head d) - 2 * W (B.toPlaneTri.oppLeft d) ≤ 12 ∧
      9 + W (B.T.head d) - 2 * W (B.toPlaneTri.oppRight d) ≤ 12 ∧
      9 + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6 := by
    intro d hd
    obtain ⟨i,rfl⟩ := P.rim_idx hp hd
    rw [(P.rim_side hp i).1,(P.rim_side hp i).2,wr,wr,show W (B.T.head _) = w i from wr i]
    obtain ⟨_,_,a,b,c,_⟩ := hw i
    exact ⟨a,b,c⟩
  have both : ∀ d, B.T.head d = x →
      W (B.T.vert d) + 9 - 2 * W (B.toPlaneTri.oppLeft d) ≤ 12 ∧
      W (B.T.vert d) + 9 - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6 := by
    intro d hd
    have h := rad (B.T.twin d) hd
    have ht : B.T.head (B.T.twin d) = B.T.vert d := by unfold DartTri.head; rw [B.T.twin_invol]
    rw [ht,oppLeft_twin,oppRight_twin] at h
    omega
  apply p3_star_contra B W (fun _ => False) (fun _ h => h.elim)
  · intro d _ _
    by_cases h : B.T.vert d = x
    · rw [h,wx]; exact (rad d h).1
    by_cases k : B.T.head d = x
    · rw [k,wx]; exact (both d k).1
    have := (up _ h).1; have := (up _ k).1; have := lo (B.toPlaneTri.oppLeft d); omega
  · intro d _ _
    by_cases h : B.T.vert d = x
    · rw [h,wx]; exact (rad d h).2.2
    by_cases k : B.T.head d = x
    · rw [k,wx]; exact (both d k).2
    have := lo (B.toPlaneTri.oppLeft d); have := lo (B.toPlaneTri.oppRight d)
    obtain ⟨ha,ha'⟩ := up _ h
    obtain ⟨hb,hb'⟩ := up _ k
    by_contra! hbad
    rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl
      (B.toPlaneTri.adj_symm (ha' (by omega))) (B.toPlaneTri.adj_symm (hb' (by omega))) with e|e <;>
      rw [e] at wx <;> omega
  · intro z hz _
    by_cases h : z = x
    · subst z
      obtain ⟨e,he,he',hn,_⟩ := B.wall_three_sectors x hz
      obtain ⟨i,rfl⟩ := P.rim_idx hp he
      have rot : ∀ j : Fin 8, B.T.rotV (B.T.rotVInv^[j.val] p) = B.T.rotVInv^[(j-1 : Fin 8).val] p := by
        intro j; have h := P.rim_rot hp (j-1); rw [sub_add_cancel] at h
        rw [← h,B.T.rotV_rotVInv]
      change B.T.head (B.T.rotV (B.T.rotV (B.T.rotV (B.T.rotVInv^[i.val] p)))) = _ at hn
      rw [rot,rot,rot,show i-1-1-1 = i-3 from (by decide : ∀ a : Fin 8, a-1-1-1 = a-3) i] at hn
      rw [wx,← hn,← he',show W (B.T.head _) = w (i-3) from wr (i-3),show W (B.T.head _) = w i from wr i]
      have := hw i; have := hw (i-3); omega
    have := (up _ h).1; have := lo (B.wPrev z); have := lo (B.wNext z); omega
  · have dx := P.dx
    have dy := P.dy
    have nx : x ≠ rim B p u := p3_ne (G := B) (adj u)
    have ny : y ≠ rim B p u := by intro e; rw [e] at dy; omega
    have sub : ({x,y,rim B p u} : Finset V) ⊆ B.suppV := by
      intro z hz; apply mem_suppV_of_ne6 B.toPlaneTri
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with e|e|e <;> rw [e] <;> omega
    unfold PlaneTri.sigma
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [Finset.sum_insert (by simp [nx,p3_ne (G := B) P.edge]),Finset.sum_pair ny]
      dsimp only
      rw [wx,wy,wr,
        show B.toPlaneTri.defc x = 2 by simp [PlaneTri.defc,dx],
        show B.toPlaneTri.defc y = 1 by simp [PlaneTri.defc,dy]]
      have h : (2 : ℝ) ≤ (w 0 : ℝ) + w u * (B.toPlaneTri.defc (rim B p u) : ℝ) := by exact_mod_cast score
      push_cast; linarith
    · intro z _ hz
      by_cases hn : B.deg z < 6
      · have ha : z ≠ x := fun h => by rw [h] at hn; omega
        have wz : W z = 0 := by
          unfold W; rw [ite_eq_right ha]; split_ifs with h
          · exact zero _ (by rw [h.choose_spec]; exact hn) (fun e => hz (by rw [← h.choose_spec,e]; simp))
          · rfl
        simp [wz]
      dsimp only
      exact mul_nonneg (by exact_mod_cast lo z) (by
        exact_mod_cast (show 0 ≤ B.toPlaneTri.defc z by unfold PlaneTri.defc; omega))

end Joined87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87End -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Joined87

variable {B : PhysPlane D V} {x y : V}

set_option maxHeartbeats 1100000 in
lemma end1 (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {p : D} (hp : B.T.vert p = x) (hp' : B.T.head p = y)
    (du : B.deg (rim B p 1) < 6) (dv : B.deg (rim B p 7) = 6) : False := by
  by_cases h : ∃ i, B.deg (rim B p i) < 6 ∧ i ≠ 1
  · obtain ⟨i,di,ne⟩ := h
    have hx := P.dx
    have hy := P.dy
    have ni : i ≠ 7 := by intro e; rw [e,dv] at di; omega
    have n0 : i ≠ 0 := by intro e; rw [e,show rim B p 0 = y from hp',hy] at di; omega
    have hi : 1 < i.val ∧ i.val < 7 := by omega
    have opp : B.toPlaneTri.oppLeft p = rim B p 7 ∧ B.toPlaneTri.oppRight p = rim B p 1 := P.rim_side hp 0
    have xb : B.toPlaneTri.adj x (rim B p i) := ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩
    obtain ⟨du5,di5,w,nd,dw,⟨t,ht,ht'⟩,all,neg⟩ := P.extra G hG hp hp'
      (Or.inr opp) du dv xb (fun h => ne (P.rim_inj hp h)) di
    let q := B.T.rotVInv^[1] p
    let r := B.T.rotVInv^[i.val] p
    let s := B.T.rotVInv^[7] p
    have hq : B.T.vert q = x := by unfold q; rw [vert_rotVInv_iter,hp]
    have hr : B.T.vert r = x := by unfold r; rw [vert_rotVInv_iter,hp]
    have hs : B.T.vert s = x := by unfold s; rw [vert_rotVInv_iter,hp]
    have htw : B.T.vert (B.T.twin s) = rim B p 7 := rfl
    obtain ⟨j,hj,hj',hj''⟩ := sector_index B.toPlaneTri htw ht (by
      rw [ht']; unfold DartTri.head; rw [B.T.twin_invol,hs]; grind only)
    have H := @Slit.tree_xxxxc D V G x y (rim B p 1) (rim B p i) (rim B p 7) w p q r s t
    have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
    have hT : G.T = B.T := congrArg PlaneTri.T hG
    rw [hd,hT] at H
    have E := H nd all
      hp hp' hq rfl hr rfl hs rfl ht ht' (by decide : 0 < 1) hi.1 hi.2 (by omega)
      hj hj' rfl rfl rfl hj''
    rw [hx,hy,du5,dv,di5,dw] at E
    have aux : ∀ I J : Fin 5, Slit.sweep [7,1,5,(I.val+2)-1,5,7-(I.val+2),(J.val+1),5,6-(J.val+1),1] 0 = ((0,0),-2) →
        I.val+2 = 2 ∨ I.val+2 = 5 := by decide +kernel
    have hclass := aux ⟨i.val-2,by omega⟩ ⟨j-1,by omega⟩
    dsimp only at hclass
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i.val),Nat.sub_add_cancel hj] at hclass
    have hz : ∀ k, B.deg (rim B p k) < 6 → k ≠ 1 → k = i := by
      intro k dk nk
      rcases neg _ dk ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩ with eq|eq
      · exact (nk (P.rim_inj hp eq)).elim
      · exact P.rim_inj hp eq
    rcases hclass E with hi'|hi'
    · have e : i = 2 := Fin.ext hi'
      apply P.weight hp hp' 1 du w1 valid1
      · intro k dk nk; rw [hz _ dk nk,e]; rfl
      · rw [show B.toPlaneTri.defc (rim B p 1) = -1 by simp [PlaneTri.defc,du5]]; decide
    · have e : i = 5 := Fin.ext hi'
      apply P.weight hp hp' 1 du w2 valid2
      · intro k dk nk; rw [hz _ dk nk,e]; rfl
      · rw [show B.toPlaneTri.defc (rim B p 1) = -1 by simp [PlaneTri.defc,du5]]; decide
  · push Not at h
    apply P.weight hp hp' 1 du w1 valid1
    · intro i di hi; exact (hi (h i di)).elim
    · change 2 ≤ 3 + 0 * _
      simp

set_option maxHeartbeats 1100000 in
lemma end7 (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {p : D} (hp : B.T.vert p = x) (hp' : B.T.head p = y)
    (du : B.deg (rim B p 7) < 6) (dv : B.deg (rim B p 1) = 6) : False := by
  by_cases h : ∃ i, B.deg (rim B p i) < 6 ∧ i ≠ 7
  · obtain ⟨i,di,ne⟩ := h
    have hx := P.dx
    have hy := P.dy
    have ni : i ≠ 1 := by intro e; rw [e,dv] at di; omega
    have n0 : i ≠ 0 := by intro e; rw [e,show rim B p 0 = y from hp',hy] at di; omega
    have hi : 1 < i.val ∧ i.val < 7 := by omega
    have opp : B.toPlaneTri.oppLeft p = rim B p 7 ∧ B.toPlaneTri.oppRight p = rim B p 1 := P.rim_side hp 0
    have xb : B.toPlaneTri.adj x (rim B p i) := ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩
    obtain ⟨du5,di5,w,nd,dw,⟨t,ht,ht'⟩,all,neg⟩ := P.extra G hG hp hp'
      (Or.inl opp) du dv xb (fun h => ne (P.rim_inj hp h)) di
    let q := B.T.rotVInv^[1] p
    let r := B.T.rotVInv^[i.val] p
    let s := B.T.rotVInv^[7] p
    have hq : B.T.vert q = x := by unfold q; rw [vert_rotVInv_iter,hp]
    have hr : B.T.vert r = x := by unfold r; rw [vert_rotVInv_iter,hp]
    have hs : B.T.vert s = x := by unfold s; rw [vert_rotVInv_iter,hp]
    have htw : B.T.vert (B.T.twin q) = rim B p 1 := rfl
    obtain ⟨j,hj,hj',hj''⟩ := sector_index B.toPlaneTri htw ht (by
      rw [ht']; unfold DartTri.head; rw [B.T.twin_invol,hq]; grind only)
    have H := @Slit.tree_xxxxa D V G x y (rim B p 1) (rim B p i) (rim B p 7) w p q r s t
    have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
    have hT : G.T = B.T := congrArg PlaneTri.T hG
    rw [hd,hT] at H
    have E := H (by simp at nd ⊢; grind only) (by simpa [or_comm,or_left_comm,or_assoc] using all)
      hp hp' hq rfl hr rfl hs rfl ht ht' (by decide : 0 < 1) hi.1 hi.2 (by omega)
      hj hj' rfl rfl rfl hj''
    rw [hx,hy,du5,dv,di5,dw] at E
    have aux : ∀ I J : Fin 5, Slit.sweep [7,1,(J.val+1),5,6-(J.val+1),(I.val+2)-1,5,7-(I.val+2),5,1] 0 = ((0,0),-2) →
        I.val+2 = 6 ∨ I.val+2 = 3 := by decide +kernel
    have hclass := aux ⟨i.val-2,by omega⟩ ⟨j-1,by omega⟩
    dsimp only at hclass
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i.val),Nat.sub_add_cancel hj] at hclass
    have hz : ∀ k, B.deg (rim B p k) < 6 → k ≠ 7 → k = i := by
      intro k dk nk
      rcases neg _ dk ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩ with eq|eq
      · exact (nk (P.rim_inj hp eq)).elim
      · exact P.rim_inj hp eq
    rcases hclass E with hi'|hi'
    · have e : i = 6 := Fin.ext hi'
      apply P.weight hp hp' 7 du (fun i => w1 (-i)) valid3
      · intro k dk nk; rw [hz _ dk nk,e]; rfl
      · rw [show B.toPlaneTri.defc (rim B p 7) = -1 by simp [PlaneTri.defc,du5]]; decide
    · have e : i = 3 := Fin.ext hi'
      apply P.weight hp hp' 7 du (fun i => w2 (-i)) valid4
      · intro k dk nk; rw [hz _ dk nk,e]; rfl
      · rw [show B.toPlaneTri.defc (rim B p 7) = -1 by simp [PlaneTri.defc,du5]]; decide
  · push Not at h
    apply P.weight hp hp' 7 du (fun i => w1 (-i)) valid3
    · intro i di hi; exact (hi (h i di)).elim
    · change 2 ≤ 3 + 0 * _
      simp

theorem impossible (P : Joined87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  obtain ⟨p,hp,hp'⟩ := P.edge
  have opp := P.rim_side hp 0
  have h := P.mixed G hG hp hp'
  change B.toPlaneTri.oppLeft p = rim B p 7 ∧ B.toPlaneTri.oppRight p = rim B p 1 at opp
  rw [opp.1,opp.2] at h
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact P.end7 G hG hp hp' h k
  · exact P.end1 G hG hp hp' h k

end Joined87

theorem no_P3_87 (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.toPlaneTri.totalP = 3)
    {x y : V} (dx : B.deg x = 8) (dy : B.deg y = 7) : False := by
  by_cases h : B.toPlaneTri.adj x y
  · exact Joined87.impossible ⟨dx,dy,hp,h⟩ G hG
  · exact Pair87.impossible ⟨dx,dy,hp,h⟩ G hG

end Conjectures.ArxivProblems.TriangularMinusOneAux
