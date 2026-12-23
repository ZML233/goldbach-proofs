import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeFanSteps

/-! ### ExcessThreeMarks -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit

structure Mark where
  i : Seven
  j : ℕ
  n : ℕ
  deriving DecidableEq

def Mark.point (s : Mark) (B : PhysPlane D V) (p : D) : V :=
  if s.j = 0 then nbr7 B.T p s.i
  else B.T.head (twig B.T (B.T.rotVInv^[s.i.val] p) (s.j,s.n))

def Mark.Fits (s : Mark) (B : PhysPlane D V) (p : D) (y : V) : Prop :=
  B.deg (s.point B p) = s.n ∧ s.n < 6 ∧
  (s.j ≠ 0 → s.point B p ≠ y ∧ ¬ B.toPlaneTri.adj y (s.point B p))

def tips (N : List Mark) (i : Seven) : List Tip :=
  ((N.filter fun s => decide (s.i = i ∧ s.j ≠ 0))).map (fun s => (s.j,s.n))

lemma mem_tips {N : List Mark} {i : Seven} {a : Tip} :
    a ∈ tips N i ↔ (⟨i,a.1,a.2⟩ : Mark) ∈ N ∧ a.1 ≠ 0 := by
  rcases a with ⟨j,n⟩
  simp only [tips,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,v,w⟩,⟨h,rfl,hv⟩,rfl,rfl⟩; exact ⟨h,hv⟩
  · rintro ⟨h,k⟩; exact ⟨⟨i,j,n⟩,⟨h,rfl,k⟩,rfl,rfl⟩

def ringDegree (bg : Seven → ℕ) (N : List Mark) (i : Seven) : ℕ :=
  match N with
  | [] => bg i
  | s::ss => if s.i = i ∧ s.j = 0 then s.n else ringDegree bg ss i

lemma degree_eq {bg : Seven → ℕ} {N : List Mark} {i : Seven} {n : ℕ}
    (h : ∀ s ∈ N, s.i = i → s.j = 0 → s.n = n)
    (h' : n ≠ bg i → ∃ s ∈ N, s.i = i ∧ s.j = 0) :
    n = ringDegree bg N i := by
  induction N with
  | nil => simp [ringDegree]; by_contra he; simpa using h' he
  | cons s N ih =>
    rw [ringDegree]; split_ifs with hs
    · exact (h s (by simp) hs.1 hs.2).symm
    apply ih (fun t ht => h _ (by simp [ht]))
    intro ne; obtain ⟨t,ht,h1,h2⟩ := h' ne
    rcases List.mem_cons.mp ht with rfl|e
    · exact (hs ⟨h1,h2⟩).elim
    exact ⟨t,e,h1,h2⟩

lemma marks_nodup (B : PhysPlane D V) (p : D) (N : List Mark)
    (hn : (N.map fun s => s.point B p).Nodup) :
    (run7 fun i => (tips N i).map (fun a => B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a))).Nodup := by
  let g := fun (i : Seven) (a : Tip) => B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a)
  have inj : ∀ i j a b, a ∈ tips N i → b ∈ tips N j → g i a = g j b → i = j ∧ a = b := by
    intro i j a b ha hb e
    obtain ⟨h1,h2⟩ := mem_tips.mp ha
    obtain ⟨h3,h4⟩ := mem_tips.mp hb
    have he := List.inj_on_of_nodup_map hn h1 h3 (by simpa [Mark.point,h2,h4] using e)
    simp only [Mark.mk.injEq] at he
    exact ⟨he.1,Prod.ext he.2.1 he.2.2⟩
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map_on (fun a ha b hb he => (inj i i a b ha hb he).2)
    unfold tips
    apply List.Nodup.map_on _ ((List.Nodup.of_map _ hn).filter _)
    intro a ha b hb he
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    cases a; cases b; simp_all only [Prod.mk.injEq]
  · apply (List.nodup_finRange 7).imp
    intro i j h x hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hy
    exact h (inj i j a b ha hb he.symm).1

set_option maxHeartbeats 900000 in
lemma marked_fan (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {y : V} {p : D} (dy : B.deg y = 7) (hp : B.T.vert p = y)
    (bg : Seven → ℕ) (N : List Mark)
    (fit : ∀ s ∈ N, s.Fits B p y)
    (nod : (N.map fun s => s.point B p).Nodup)
    (exc : ∀ v, B.deg v < 6 → ∃ s ∈ N, s.point B p = v)
    (pos : ∀ v, 6 < B.deg v → v = y ∨ B.toPlaneTri.adj y v)
    (reg : ∀ i, 6 ≤ B.deg (nbr7 B.T p i) → B.deg (nbr7 B.T p i) = bg i)
    (hl : ∀ i, proper (ringDegree bg N i) (tips N i)) :
    sweep (fanSteps (ringDegree bg N) (tips N)) 0 = ((0,0),-2) := by
  refine fan G B hG dy hp _ _ ?_ hl ?_ ?_ (marks_nodup B p N nod) ?_
  · intro i; apply degree_eq
    · intro s hs hi hj
      have := (fit _ hs).1
      simpa [Mark.point,hj,hi] using this.symm
    intro ne
    have h : B.deg (nbr7 B.T p i) < 6 := lt_of_not_ge fun h => ne (reg i h)
    obtain ⟨s,hs,e⟩ := exc _ h
    have hj : s.j = 0 := by
      by_contra hj
      exact ((fit _ hs).2.2 hj).2 (by rw [e]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
    refine ⟨s,hs,nbr7_inj B.toSimplePlaneTri dy hp ?_,hj⟩
    simpa [Mark.point,hj] using e
  · intro i a ha
    obtain ⟨h1,h2⟩ := mem_tips.mp ha
    simpa [Mark.point,h2,twig] using (fit _ h1).1
  · intro i a ha
    obtain ⟨h1,h2⟩ := mem_tips.mp ha
    simpa [Mark.point,h2,twig] using (fit _ h1).2.2 h2
  · intro v hv
    rcases lt_or_gt_of_ne hv with h|h
    · obtain ⟨s,hs,rfl⟩ := exc _ h
      by_cases hj : s.j = 0
      · right; left; simp only [Mark.point,hj,if_true]; exact nbr7_adj_center' B.toSimplePlaneTri hp _
      exact .inr (.inr ⟨s.i,(s.j,s.n),mem_tips.mpr ⟨hs,hj⟩,by simp [Mark.point,hj]⟩)
    exact (pos _ h).imp_right Or.inl

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePathCheck -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit

def pathBg (k i : Seven) := if i = 0 ∨ i = k then 7 else 6

def hit (N : List Mark) (i : Seven) : Bool :=
  N.any (fun a => a.i == i && a.j == 0)

def allow (k u : Seven) (N : List Mark) (s : Mark) : Bool :=
  if s.j = 0 then decide (s.i ≠ 0 ∧ s.i ≠ k ∧ s.i ≠ u ∧ s.i ≠ -u)
  else decide (2 ≤ s.j ∧ s.j + 1 < pathBg k s.i) && !(hit N s.i) &&
    (s.i == 0 || s.i == k || s.i == -u ||
      (s.i == k+1 && hit N (k+6)) || (s.i == k+6 && hit N (k+1)))

def earlier (a b : Mark) : Bool := decide (a.j < b.j ∨ (a.j = b.j ∧ a.i < b.i))

def cases2 (k u : Seven) (N : List Mark) : Bool :=
  (k == 2 && u == 6 && N == [⟨6,0,4⟩,⟨2,3,5⟩]) ||
  (k == 5 && u == 1 && N == [⟨1,0,4⟩,⟨5,4,5⟩])

def cases3 (k u : Seven) (N : List Mark) : Bool :=
  (k == 2 && u == 6 && N == [⟨6,0,5⟩,⟨3,0,5⟩,⟨1,3,5⟩]) ||
  (k == 5 && u == 1 && N == [⟨1,0,5⟩,⟨4,0,5⟩,⟨6,3,5⟩]) ||
  (k == 3 && u == 1 && N == [⟨1,0,5⟩,⟨3,2,5⟩,⟨6,2,5⟩]) ||
  (k == 4 && u == 6 && N == [⟨6,0,5⟩,⟨1,4,5⟩,⟨4,5,5⟩])

def passes (k : Seven) (N : List Mark) (result : Bool) : Bool :=
  (List.finRange 7).all (fun i => proper (ringDegree (pathBg k) N i) (tips N i)) &&
    (result || decide (sweep (fanSteps (ringDegree (pathBg k) N) (tips N)) 0 ≠ ((0,0),-2)))

def trial2 (k u : Seven) (a : Mark) :=
  let N := [⟨u,0,9-a.n⟩,a]
  !allow k u N a || passes k N (cases2 k u N)

def trial3 (k u : Seven) (a b : Mark) :=
  let N := [⟨u,0,5⟩,a,b]
  !earlier a b || !allow k u N a || !allow k u N b || passes k N (cases3 k u N)

def second (j : Fin 5) := if j.val = 0 then 0 else j.val+1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma trial2_check : ∀ (k u : Seven), 2 ≤ k.val → k.val ≤ 5 → (u = 1 ∨ u = 6) →
    ∀ (i : Seven) (j : Fin 5) (t : Fin 2), trial2 k u ⟨i,second j,4+t.val⟩ := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 6000 in
lemma trial3_check : ∀ (k u : Seven), 2 ≤ k.val → k.val ≤ 5 → (u = 1 ∨ u = 6) →
    ∀ (i : Seven) (j : Fin 5) (v : Seven) (w : Fin 5),
      trial3 k u ⟨i,second j,5⟩ ⟨v,second w,5⟩ := by
  decide +kernel

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBend -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma not_touch_both (B : PhysPlane D V) {x y a : V} {d : D}
    (hx : B.T.vert d = x) (hy : B.T.head d = y)
    (dx : 6 < B.deg x) (dy : 6 < B.deg y) (da : B.deg a < 6) :
    ¬ (B.toPlaneTri.adj (B.toPlaneTri.oppLeft d) a ∧ B.toPlaneTri.adj (B.toPlaneTri.oppRight d) a) := by
  rintro ⟨ha,hb⟩
  let l := B.toPlaneTri.oppLeft d
  let r := B.toPlaneTri.oppRight d
  obtain ⟨N,hN⟩ := exists_nbr_finset' B l
  let S := N.filter (B.toPlaneTri.adj r)
  have hs : ∀ w ∈ S, B.toPlaneTri.adj l w ∧ B.toPlaneTri.adj r w :=
    fun w hw => by simpa [S,hN] using hw
  have hxy : B.toPlaneTri.adj x y := ⟨d,hx,hy⟩
  have xy := p3_ne (G := B) hxy
  have xa : x ≠ a := by intro h; rw [h] at dx; omega
  have ya : y ≠ a := by intro h; rw [h] at dy; omega
  have hsub : ({x,y,a} : Finset V) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    simp only [S,Finset.mem_filter,hN]
    rcases hu with rfl|rfl|rfl
    · exact ⟨B.toPlaneTri.adj_symm (hx ▸ B.toPlaneTri.adj_vert_oppLeft d),
        B.toPlaneTri.adj_symm (hx ▸ B.toPlaneTri.adj_vert_oppRight d)⟩
    · exact ⟨B.toPlaneTri.adj_symm (hy ▸ B.toPlaneTri.adj_head_oppLeft d),
        B.toPlaneTri.adj_symm (hy ▸ B.toPlaneTri.adj_head_oppRight d)⟩
    · exact ⟨ha,hb⟩
  obtain ⟨hmax,_,h3⟩ := B.lemma_common_neighbors
    (B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d)
    (B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d) S (by simp [S,hN,l,r])
  have hc : ({x,y,a} : Finset V).card = 3 := by simp [xy,xa,ya]
  have := Finset.card_le_card hsub
  obtain ⟨u,m,v,he,_,_,_,hm,_,_,hn⟩ := h3 (by omega)
  have xS := hsub (show x ∈ ({x,y,a} : Finset V) by simp)
  have yS := hsub (show y ∈ ({x,y,a} : Finset V) by simp)
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at xS yS
  have := B.toPlaneTri.adj_symm hxy
  grind only

lemma outer_slot (B : PhysPlane D V) {d : D} {y a : V} (hd : B.T.vert d = y)
    (na : a ≠ y) (far : ¬ B.toPlaneTri.adj y a) (h : B.toPlaneTri.adj (B.T.head d) a) :
    ∃ j, 2 ≤ j ∧ j+1 < B.deg (B.T.head d) ∧ B.T.head (B.T.rotVInv^[j] (B.T.twin d)) = a := by
  obtain ⟨e,he,he'⟩ := h
  obtain ⟨j,hj,hj',eq⟩ := sector_index B.toPlaneTri (p := B.T.twin d)
    (show B.T.vert (B.T.twin d) = B.T.head d from rfl) he
    (by rw [he']; unfold DartTri.head; rw [B.T.twin_invol,hd]; exact na.symm)
  have eqa : B.T.head (B.T.rotVInv^[j] (B.T.twin d)) = a := by rw [eq,he']
  have n1 : j ≠ 1 := by
    rintro rfl
    have e : B.T.head (B.T.rotVInv (B.T.twin d)) = B.toPlaneTri.oppLeft d := by
      unfold DartTri.rotVInv DartTri.head PlaneTri.oppLeft
      rw [B.T.twin_invol,← B.T.vert_nextF]; rfl
    apply far; rw [← hd,← eqa]
    exact e.symm ▸ B.toPlaneTri.adj_vert_oppLeft d
  have n2 : j+1 ≠ B.deg (B.T.head d) := by
    intro h
    have hpow : B.T.rotVInv^[j+1] (B.T.twin d) = B.T.twin d := h.symm ▸ rotVInv_pow_deg B.toPlaneTri (B.T.twin d)
    rw [Function.iterate_succ_apply'] at hpow
    have hh := congrArg B.T.rotV hpow
    rw [B.T.rotV_rotVInv] at hh
    rw [hh] at eqa
    have e : B.T.head (B.T.rotV (B.T.twin d)) = B.toPlaneTri.oppRight d := by
      unfold DartTri.rotV DartTri.head PlaneTri.oppRight; rw [B.T.twin_invol]
    apply far; rw [← hd,← eqa,e]; exact B.toPlaneTri.adj_vert_oppRight d
  exact ⟨j,by omega,by omega,eqa⟩

open Slit

structure Bend (B : PhysPlane D V) (x y z : V) (p : D) (k u : Seven) : Prop extends Triple7 B x y z where
  hpv : B.T.vert p = y
  hph : B.T.head p = x
  hk : nbr7 B.T p k = z
  ku : 2 ≤ k.val ∧ k.val ≤ 5
  hu : u = 1 ∨ u = 6
  du : B.deg (nbr7 B.T p u) < 6
  dv : B.deg (nbr7 B.T p (-u)) = 6
  sides : 6 ≤ B.deg (nbr7 B.T p (k+1)) ∨ 6 ≤ B.deg (nbr7 B.T p (k+6))

namespace Bend

variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

lemma normal (T : Bend B x y z p k u) (i : Seven) (h : 6 ≤ B.deg (nbr7 B.T p i)) :
    B.deg (nbr7 B.T p i) = pathBg k i := by
  have h0 : nbr7 B.T p 0 = x := T.hph
  unfold pathBg; split_ifs with e
  · rcases e with rfl|rfl
    · rw [h0,T.dx]
    · rw [T.hk,T.dz]
  have hi := nbr7_inj B.toSimplePlaneTri T.dy T.hpv
  have hn := nbr7_ne_center B.toSimplePlaneTri T.hpv i
  have hx := T.hk
  by_contra ne
  have := B.mem_posVerts_iff.mpr (show 6 < B.deg (nbr7 B.T p i) by omega)
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with he|he|he
  · exact e (.inl (hi (he.trans h0.symm)))
  · exact hn he
  · exact e (.inr (hi (he.trans hx.symm)))

lemma outer (T : Bend B x y z p k u) {a : V} (da : B.deg a < 6)
    (far : ¬ B.toPlaneTri.adj y a) :
    ∃ i, B.toPlaneTri.adj (nbr7 B.T p i) a ∧ 6 ≤ B.deg (nbr7 B.T p i) ∧
      (i = 0 ∨ i = k ∨ i = -u ∨ (i = k+1 ∧ B.deg (nbr7 B.T p (k+6)) < 6) ∨
        (i = k+6 ∧ B.deg (nbr7 B.T p (k+1)) < 6)) := by
  have h0 : nbr7 B.T p 0 = x := T.hph
  have hx : B.toPlaneTri.adj y x := ⟨p,T.hpv,T.hph⟩
  have adj := nbr7_adj_center' B.toSimplePlaneTri T.hpv
  have hz : B.toPlaneTri.adj y z := T.hk ▸ adj k
  have h1 : B.toPlaneTri.adj x (nbr7 B.T p (-u)) := by
    rw [← h0,nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]
    rcases T.hu with e|e <;> rw [e] <;> decide
  by_cases ax : B.toPlaneTri.adj x a
  · exact ⟨0,by rwa [h0],by rw [h0,T.dx]; decide,.inl rfl⟩
  by_cases az : B.toPlaneTri.adj z a
  · exact ⟨k,by rwa [T.hk],by rw [T.hk,T.dz]; decide,.inr (.inl rfl)⟩
  by_cases av : B.toPlaneTri.adj (nbr7 B.T p (-u)) a
  · exact ⟨-u,av,T.dv.ge,.inr (.inr (.inl rfl))⟩
  have forced : ∀ i, i = k+1 ∨ i = k+6 → 6 ≤ B.deg (nbr7 B.T p i) →
      B.toPlaneTri.adj (nbr7 B.T p i) a := by
    intro i hi di
    have ha : B.toPlaneTri.adj z (nbr7 B.T p i) := by
      rw [← T.hk,nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]; exact hi
    have := T.toTriple7.path_cover h1 (adj _) (adj i) ha hx hz T.dv.ge di da
    tauto
  have no : ¬ (B.toPlaneTri.adj (nbr7 B.T p (k+6)) a ∧ B.toPlaneTri.adj (nbr7 B.T p (k+1)) a) := by
    rw [← oppLeft_eq_nbr7 B.toSimplePlaneTri T.dy T.hpv,← oppRight_eq_nbr7 B.toSimplePlaneTri T.dy T.hpv]
    exact not_touch_both B (by rw [vert_rotVInv_iter,T.hpv]) T.hk
      (by rw [T.dy]; decide) (by rw [T.dz]; decide) da
  rcases T.sides with l|r
  · have h := forced _ (.inl rfl) l
    have d : B.deg (nbr7 B.T p (k+6)) < 6 := lt_of_not_ge fun g => no ⟨forced _ (.inr rfl) g,h⟩
    exact ⟨_,h,l,.inr (.inr (.inr (.inl ⟨rfl,d⟩)))⟩
  · have h := forced _ (.inr rfl) r
    have d : B.deg (nbr7 B.T p (k+1)) < 6 := lt_of_not_ge fun g => no ⟨h,forced _ (.inl rfl) g⟩
    exact ⟨_,h,r,.inr (.inr (.inr (.inr ⟨rfl,d⟩)))⟩

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBendChart -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open Slit

namespace Bend
variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

def Accurate (B : PhysPlane D V) (p : D) (N : List Mark) : Prop :=
  ∀ i, hit N i = true ↔ B.deg (nbr7 B.T p i) < 6

def Usable (B : PhysPlane D V) (p : D) (k u : Seven) (s : Mark) : Prop :=
  (s.j = 0 ∨ (2 ≤ s.j ∧ s.j ≤ 5)) ∧ ∀ N, Accurate B p N → allow k u N s

lemma place (T : Bend B x y z p k u) {a : V} {n : ℕ} (da : B.deg a = n)
    (dn : n < 6) (ne : a ≠ nbr7 B.T p u) :
    ∃ s : Mark, s.n = n ∧ s.point B p = a ∧ s.Fits B p y ∧ Usable B p k u s := by
  have hx := T.dx; have hy := T.dy; have hz := T.dz
  have h0 : nbr7 B.T p 0 = x := T.hph
  by_cases h : B.toPlaneTri.adj y a
  · obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy T.hpv _).mp h
    refine ⟨⟨i,0,n⟩,rfl,rfl,⟨da,dn,by simp⟩,.inl rfl,?_⟩
    intro N _
    simp only [allow,ite_true,decide_eq_true_eq]
    have := T.hk
    have := T.dv
    grind only
  obtain ⟨i,hi,dhi,hor⟩ := T.outer (show B.deg a < 6 by omega) h
  have na : a ≠ y := by intro e; rw [e] at da; omega
  obtain ⟨j,hj,hj',he⟩ := outer_slot B (d := B.T.rotVInv^[i.val] p)
    (by rw [vert_rotVInv_iter,T.hpv]) na h hi
  change j+1 < B.deg (nbr7 B.T p i) at hj'
  rw [T.normal i dhi] at hj'
  have h0 : j ≠ 0 := by omega
  let s : Mark := ⟨i,j,n⟩
  have ep : s.point B p = a := by simp only [s,Mark.point,h0,ite_false]; exact he
  refine ⟨s,rfl,ep,⟨by rw [ep]; exact da,dn,fun _ => by rw [ep]; exact ⟨na,h⟩⟩,
    .inr ⟨hj,show j ≤ 5 by unfold pathBg at hj'; split_ifs at hj' <;> omega⟩,?_⟩
  intro N hn
  have nh : hit N i = false := Bool.eq_false_iff.mpr fun h => (not_lt_of_ge dhi) ((hn _).mp h)
  simp only [s,allow,h0,ite_false,hj,hj',and_self,decide_true,nh,Bool.not_false,
    Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,hn (k+1),hn (k+6)]
  tauto

structure Chart (B : PhysPlane D V) (p : D) (y : V) (N : List Mark) : Prop where
  fit : ∀ s ∈ N, s.Fits B p y
  nod : (N.map fun s => s.point B p).Nodup
  exc : ∀ v, B.deg v < 6 → ∃ s ∈ N, s.point B p = v

lemma accurate (T : Bend B x y z p k u) {N : List Mark} (C : Chart B p y N) : Accurate B p N := by
  intro i
  simp only [hit,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,hs,hi,hj⟩
    have h := C.fit s hs
    rw [← hi,← show s.point B p = nbr7 B.T p s.i by simp [Mark.point,hj],h.1]
    exact h.2.1
  intro h
  obtain ⟨s,hs,e⟩ := C.exc _ h
  have hj : s.j = 0 := by
    by_contra ne
    exact ((C.fit _ hs).2.2 ne).2 (by rw [e]; exact nbr7_adj_center' B.toSimplePlaneTri T.hpv i)
  exact ⟨s,hs,nbr7_inj B.toSimplePlaneTri T.dy T.hpv (by simpa [Mark.point,hj] using e),hj⟩

lemma result (T : Bend B x y z p k u) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {N : List Mark} (C : Chart B p y N)
    {res : Bool} (pass : passes k N res) : res := by
  simp only [passes,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with ⟨h,e|e⟩
  · exact e
  apply False.elim
  apply e
  refine marked_fan G B hG T.dy T.hpv _ N C.fit C.nod C.exc ?_ T.normal (fun i => h i (by simp))
  intro a ha
  have := B.mem_posVerts_iff.mpr ha
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with e|e|e
  · exact .inr ⟨p,T.hpv,T.hph.trans e.symm⟩
  · exact .inl e
  · exact .inr ((adj_center_iff_nbr7' B.toSimplePlaneTri T.dy T.hpv a).mpr ⟨k,T.hk.trans e.symm⟩)

lemma second_surj {j : ℕ} (h : j = 0 ∨ (2 ≤ j ∧ j ≤ 5)) : ∃ r, second r = j := by
  rcases h with rfl|h
  · exact ⟨0,rfl⟩
  · exact ⟨⟨j-1,by omega⟩,by unfold second; dsimp; split_ifs <;> omega⟩

lemma two (T : Bend B x y z p k u) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a : Mark} (ha : Usable B p k u a)
    (dn : 4 ≤ a.n ∧ a.n ≤ 5) (C : Chart B p y [⟨u,0,9-a.n⟩,a]) :
    cases2 k u [⟨u,0,9-a.n⟩,a] := by
  obtain ⟨j,hj⟩ := second_surj ha.1
  have h := trial2_check k u T.ku.1 T.ku.2 T.hu a.i j ⟨a.n-4,by omega⟩
  dsimp only at h
  rw [hj,show 4+(a.n-4) = a.n by omega] at h
  apply T.result G hG C
  change trial2 k u a = true at h
  unfold trial2 at h
  simpa [ha.2 _ (T.accurate C)] using h

lemma three (T : Bend B x y z p k u) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {a b : Mark} (ha : Usable B p k u a) (hb : Usable B p k u b)
    (da : a.n = 5) (db : b.n = 5) (ord : earlier a b)
    (C : Chart B p y [⟨u,0,5⟩,a,b]) : cases3 k u [⟨u,0,5⟩,a,b] := by
  obtain ⟨j,hj⟩ := second_surj ha.1
  obtain ⟨l,hl⟩ := second_surj hb.1
  have h := trial3_check k u T.ku.1 T.ku.2 T.hu a.i j b.i l
  rw [hj,hl,← da,show (⟨b.i,b.j,a.n⟩ : Mark) = b by rw [da,← db]] at h
  apply T.result G hG C
  change trial3 k u a b = true at h
  unfold trial3 at h
  simpa [ord,ha.2 _ (T.accurate C),hb.2 _ (T.accurate C)] using h

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBendCases -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open Slit
namespace Bend
variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

lemma classify (T : Bend B x y z p k u) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    ∃ N, Chart B p y N ∧ (cases2 k u N = true ∨ cases3 k u N = true) := by
  let U := nbr7 B.T p u
  have du : B.deg U < 6 := T.du
  have hu : U ∈ B.negVerts := B.mem_negVerts_iff.mpr du
  have short : ∀ a, B.deg a < 6 → a ≠ U → B.deg a + B.deg U = 9 →
      (∀ t, B.deg t < 6 → t = U ∨ t = a) →
      ∃ N, Chart B p y N ∧ (cases2 k u N = true ∨ cases3 k u N = true) := by
    intro a da au sum only
    obtain ⟨s,ds,es,fs,hs⟩ := T.place (a := a) rfl da au
    let m : Mark := ⟨u,0,9-s.n⟩
    have em : m.point B p = U := rfl
    have fm : m.Fits B p y := ⟨by rw [em]; change B.deg U = 9-s.n; omega,by dsimp [m]; omega,by simp [m]⟩
    have C : Chart B p y [m,s] := by
      constructor
      · simp [fm,fs]
      · simp only [List.map_cons,List.map_nil,em,es]; simp [au.symm]
      · intro t dt
        rcases only t dt with e|e
        · exact ⟨m,by simp,em.trans e.symm⟩
        · exact ⟨s,by simp,es.trans e.symm⟩
    exact ⟨_,C,.inl (T.two G hG hs (by omega) C)⟩
  rcases excess_three_neg B T.hp with ⟨a,b,ab,da,db,hN⟩|⟨a,b,c,ab,ac,bc,da,db,dc,hN⟩
  · have all : ∀ t, B.deg t < 6 → t = a ∨ t = b :=
      fun t dt => by simpa [hN] using B.mem_negVerts_iff.mpr dt
    rcases all U du with h|h
    · exact short b (by omega) (by grind only) (by grind only) (by rw [h]; exact all)
    · exact short a (by omega) (by grind only) (by grind only) (fun t dt => by rw [h]; exact (all t dt).symm)
  have du5 : B.deg U = 5 := by
    simp only [hN,Finset.mem_insert,Finset.mem_singleton] at hu; grind only
  obtain ⟨a,b,au,bu,ab',da',db',all⟩ : ∃ a b, a ≠ U ∧ b ≠ U ∧ a ≠ b ∧ B.deg a = 5 ∧ B.deg b = 5 ∧
      ∀ t, B.deg t < 6 → t = U ∨ t = a ∨ t = b := by
    rcases neg_after_five B T.hp du5 with ⟨d,dd,_⟩|h
    · have h : d ∈ B.negVerts := B.mem_negVerts_iff.mpr (by omega)
      simp only [hN,Finset.mem_insert,Finset.mem_singleton] at h; grind only
    exact h
  obtain ⟨s,ds,es,fs,hs⟩ := T.place da' (by decide) au
  obtain ⟨t,dt,et,ft,ht⟩ := T.place db' (by decide) bu
  let m : Mark := ⟨u,0,5⟩
  have em : m.point B p = U := rfl
  have fm : m.Fits B p y := ⟨du5,by simp [m],by simp [m]⟩
  have C : Chart B p y [m,s,t] := by
    constructor
    · simp [fm,fs,ft]
    · simp only [List.map_cons,List.map_nil,em,es,et]; simp [au.symm,bu.symm,ab']
    · intro w dw
      rcases all w dw with e|e|e
      · exact ⟨m,by simp,em.trans e.symm⟩
      · exact ⟨s,by simp,es.trans e.symm⟩
      · exact ⟨t,by simp,et.trans e.symm⟩
  by_cases h : earlier s t
  · exact ⟨_,C,.inr (T.three G hG hs ht ds dt h C)⟩
  have h' : earlier t s := by
    have st : s ≠ t := fun h => ab' (es.symm.trans ((congrArg (fun v : Mark => v.point B p) h).trans et))
    simp only [earlier,decide_eq_true_eq] at h ⊢
    have k : s.i ≠ t.i ∨ s.j ≠ t.j := by
      by_contra! h
      exact st (by cases s; cases t; simp only [Mark.mk.injEq]; grind only)
    rcases lt_trichotomy t.j s.j with e|e|e
    · exact .inl e
    · exact .inr ⟨e,lt_of_le_of_ne (le_of_not_gt fun f => h (.inr ⟨e.symm,f⟩)) (Or.resolve_right k (fun f => f e.symm)).symm⟩
    · exact (h (.inl e)).elim
  have C' : Chart B p y [m,t,s] := by
    rcases C with ⟨fit,nod,exc⟩
    constructor
    · simp [fm,fs,ft]
    · simp only [List.map_cons,List.map_nil,em,es,et]; simp [au.symm,bu.symm,ab'.symm]
    · simpa [or_assoc,or_left_comm,or_comm] using exc
  exact ⟨_,C',.inr (T.three G hG ht hs dt ds h' C')⟩

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeThin -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux



variable {D V : Type*}


namespace SevenRing
variable {B : PhysPlane D V} {y z : V} {p : D}

def A (i : Fin 7) : ℤ :=
  match i.val with | 0 => 6 | 1 | 2 | 6 => 3 | 4 => -3 | _ => 0

def A' (i : Fin 7) : ℤ := A (-i)

def Narrow (w : Fin 7 → ℤ) : Prop :=
  P3StarValid 6 w ∧ w 0 = 6 ∧ w 1 = 3 ∧ w 6 = 3 ∧
    (∀ i, -3 ≤ w i ∧ (i ≠ 0 → w i ≤ 3)) ∧
    (∀ i j, w i < 0 → w j < 0 → i = j) ∧
    (∀ i j, w i < 0 → (j = i+1 ∨ j = i+6) → w j = 0) ∧
    (∀ i j, 0 < w i → 0 < w j → i ≠ 0 → i ≠ 1 → i ≠ 6 →
      j ≠ 0 → j ≠ 1 → j ≠ 6 → i = j)

lemma narrowA : Narrow A := by
  unfold Narrow
  refine ⟨by unfold P3StarValid; decide,rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩
lemma narrowA' : Narrow A' := by
  unfold Narrow
  refine ⟨by unfold P3StarValid; decide,rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩

structure Thin (B : PhysPlane D V) (W : V → ℤ) (y z : V) : Prop where
  center : W y = 6
  star : ∃ p, B.T.vert p = y ∧ B.deg y = 7 ∧ P3StarValid (W y) (fun i => W (nbr7 B.T p i))
  lower : ∀ v, B.toPlaneTri.adj y v → -3 ≤ W v
  upper : ∀ v, B.toPlaneTri.adj y v → v ≠ z → W v ≤ 3
  low : ∀ u v, B.toPlaneTri.adj y u → B.toPlaneTri.adj y v → W u < 0 → W v < 0 → u = v
  empty : ∀ u v, B.toPlaneTri.adj y u → B.toPlaneTri.adj y v → W u < 0 → B.toPlaneTri.adj u v → W v = 0
  unique : ∀ u v, B.toPlaneTri.adj y u → B.toPlaneTri.adj y v → u ≠ z → v ≠ z →
    ¬ B.toPlaneTri.adj z u → ¬ B.toPlaneTri.adj z v → 0 < W u → 0 < W v → u = v

lemma thin (B : PhysPlane D V) {p : D} (hp : B.T.vert p = y) (hh : B.T.head p = z)
    (dy : B.deg y = 7) (W : V → ℤ) (wy : W y = 6) {w : Fin 7 → ℤ} (hw : Narrow w)
    (wr : ∀ i, W (nbr7 B.T p i) = w i) : Thin B W y z := by
  have link := adj_center_iff_nbr7' B.toSimplePlaneTri dy hp
  have h0 : nbr7 B.T p 0 = z := hh
  have idx : ∀ u, B.toPlaneTri.adj y u → u ≠ z → ¬ B.toPlaneTri.adj z u →
      ∃ i, nbr7 B.T p i = u ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 := by
    intro u hu ne na
    obtain ⟨i,rfl⟩ := (link _).mp hu
    rw [← h0,nbr7_adj_iff B.toSimplePlaneTri dy hp] at na
    simp at na
    exact ⟨i,rfl,fun h => ne (by rw [h,h0]),na⟩
  obtain ⟨hv,_,_,_,bounds,low,empty,uniq⟩ := hw
  refine ⟨wy,⟨p,hp,dy,by rw [wy,funext wr]; exact hv⟩,?_,?_,?_,?_,?_⟩
  · intro v h; obtain ⟨i,rfl⟩ := (link _).mp h; rw [wr]; exact (bounds _).1
  · intro v h ne; obtain ⟨i,rfl⟩ := (link _).mp h; rw [wr]
    exact (bounds _).2 (fun e => ne (by rw [e,h0]))
  · intro u v hu hv hu' hv'
    obtain ⟨i,rfl⟩ := (link _).mp hu; obtain ⟨j,rfl⟩ := (link _).mp hv
    rw [wr] at hu' hv'; rw [low i j hu' hv']
  · intro u v hu hv hu' ha
    obtain ⟨i,rfl⟩ := (link _).mp hu; obtain ⟨j,rfl⟩ := (link _).mp hv
    rw [wr] at hu'; rw [wr]; exact empty _ _ hu' ((nbr7_adj_iff B.toSimplePlaneTri dy hp i j).mp ha)
  · intro u v hu hv nu nv au av hu' hv'
    obtain ⟨i,rfl,h1,h2,h3⟩ := idx _ hu nu au
    obtain ⟨j,rfl,k1,k2,k3⟩ := idx _ hv nv av
    rw [wr] at hu' hv'; rw [uniq i j hu' hv' h1 h2 h3 k1 k2 k3]

lemma Thin.exclusive {W : V → ℤ} (T : Thin B W y z)
    (cov : ∀ v, v ≠ y → v ≠ z → W v ≠ 0 → B.toPlaneTri.adj y v ∨ B.toPlaneTri.adj z v)
    {a b : V} (ha : B.toPlaneTri.adj y a) (na : W a < 0) (hb : B.toPlaneTri.adj a b)
    (by' : b ≠ y) (bz : b ≠ z) (pb : 0 < W b) :
    ¬ B.toPlaneTri.adj y b ∧ B.toPlaneTri.adj z b := by
  have no : ¬ B.toPlaneTri.adj y b := fun h => (ne_of_gt pb) (T.empty _ _ ha h na hb)
  exact ⟨no,(cov _ by' bz pb.ne').resolve_left no⟩

set_option maxHeartbeats 900000 in
lemma Thin.edge {W : V → ℤ} (T : Thin B W y z) (U : Thin B W z y)
    (cov : ∀ v, v ≠ y → v ≠ z → W v ≠ 0 → B.toPlaneTri.adj y v ∨ B.toPlaneTri.adj z v)
    (bound : ∀ v, v ≠ y → v ≠ z → -3 ≤ W v ∧ W v ≤ 3)
    (lo : ∀ v, -3 ≤ W v)
    {a b l r : V} (ay : a ≠ y) (az : a ≠ z) (by' : b ≠ y) (bz : b ≠ z)
    (ab : a ≠ b) (lr : l ≠ r)
    (la : B.toPlaneTri.adj l a) (lb : B.toPlaneTri.adj l b)
    (ra : B.toPlaneTri.adj r a) (rb : B.toPlaneTri.adj r b)
    (nl : W l < 0) (yl : B.toPlaneTri.adj y l) :
    W a + W b - W l - W r ≤ 6 := by
  have := bound a ay az; have := bound b by' bz
  have := lo l; have := lo r
  have hz := T.center; have hy := U.center
  have no : ¬ (0 < W a ∧ 0 < W b) := by
    rintro ⟨pa,pb⟩
    obtain ⟨na,ha⟩ := T.exclusive cov yl nl la ay az pa
    obtain ⟨nb,hb⟩ := T.exclusive cov yl nl lb by' bz pb
    exact ab (U.unique a b ha hb ay by' na nb pa pb)
  by_cases nr : W r < 0
  · have nz := cov r (by intro h; rw [h] at nr; omega) (by intro h; rw [h] at nr; omega) nr.ne
    have zr := nz.resolve_left (fun yr => lr (T.low _ _ yl yr nl nr))
    have a0 : ¬ 0 < W a := fun p => p.ne' (U.empty _ _ zr (T.exclusive cov yl nl la ay az p).2 nr ra)
    have b0 : ¬ 0 < W b := fun p => p.ne' (U.empty _ _ zr (T.exclusive cov yl nl lb by' bz p).2 nr rb)
    omega
  omega

end SevenRing

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeThinPair -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma Triple7.score {B : PhysPlane D V} {x y z : V} (T : Triple7 B x y z)
    (W : V → ℤ) :
    B.toPlaneTri.sigma (fun u => (W u : ℝ)) = (W x : ℝ) + ((W y : ℝ) + W z) +
      ∑ v ∈ B.negVerts, (W v : ℝ) * (B.toPlaneTri.defc v : ℝ) := by
  have nd := T.nd
  simp at nd
  have dis : Disjoint B.posVerts B.negVerts := by
    rw [Finset.disjoint_left]; intro v hv hn
    have := B.mem_posVerts_iff.mp hv; have := B.mem_negVerts_iff.mp hn; omega
  have sub : B.posVerts ∪ B.negVerts ⊆ B.suppV :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold PlaneTri.sigma
  rw [← Finset.sum_subset sub (by
    intro v _ hv
    simp only [Finset.mem_union,B.mem_posVerts_iff,B.mem_negVerts_iff] at hv
    simp [PlaneTri.defc,show B.deg v = 6 by omega] : ∀ v ∈ B.suppV, v ∉ B.posVerts ∪ B.negVerts →
      (W v : ℝ) * B.toPlaneTri.defc v = 0),Finset.sum_union dis,T.pos,
      Finset.sum_insert (by simp [nd]),Finset.sum_pair nd.2]
  norm_num [PlaneTri.defc,T.dx,T.dy,T.dz]

namespace SevenRing
variable {B : PhysPlane D V} {x y z : V} {p q : D}

set_option maxHeartbeats 900000 in
lemma two_thin (B : PhysPlane D V) (W : V → ℤ) (T : Thin B W y z) (U : Thin B W z y)
    (cov : ∀ v, v ≠ y → v ≠ z → W v ≠ 0 → B.toPlaneTri.adj y v ∨ B.toPlaneTri.adj z v)
    (score : 20 ≤ B.toPlaneTri.sigma (fun v => (W v : ℝ))) : False := by
  have bnd : ∀ v, v ≠ y → v ≠ z → -3 ≤ W v ∧ W v ≤ 3 := by
    intro v h k
    by_cases e : W v = 0
    · rw [e]; decide
    rcases cov _ h k e with hv|hv
    · exact ⟨T.lower _ hv,T.upper _ hv k⟩
    · exact ⟨U.lower _ hv,U.upper _ hv h⟩
  have wy := T.center
  have wz := U.center
  have lo : ∀ v, -3 ≤ W v := by
    intro v; by_cases e : v = y
    · rw [e,wy]; decide
    by_cases e' : v = z
    · rw [e',wz]; decide
    exact (bnd _ e e').1
  have small : ∀ a b l r, a ≠ y → a ≠ z → b ≠ y → b ≠ z → a ≠ b → l ≠ r →
      B.toPlaneTri.adj l a → B.toPlaneTri.adj l b → B.toPlaneTri.adj r a → B.toPlaneTri.adj r b →
      W l < 0 → W a + W b - W l - W r ≤ 6 := by
    intro a b l r ay az by' bz ab lr la lb ra rb nl
    rcases cov l (by intro e; rw [e] at nl; omega) (by intro e; rw [e] at nl; omega) nl.ne with h|h
    · exact T.edge U cov bnd lo ay az by' bz ab lr la lb ra rb nl h
    · exact U.edge T (fun v hz hy h => (cov v hy hz h).symm)
        (fun v hz hy => bnd v hy hz) lo az ay bz by' ab lr la lb ra rb nl h
  refine p3_star_contra B W (fun v => v = y ∨ v = z) ?_ ?_ ?_ ?_ score
  · rintro v (rfl|rfl)
    · exact T.star
    · exact U.star
  · intro d h k
    have := bnd _ (not_or.mp h).1 (not_or.mp h).2
    have := bnd _ (not_or.mp k).1 (not_or.mp k).2
    have := lo (B.toPlaneTri.oppLeft d); omega
  · intro d h k
    obtain ⟨ay,az⟩ := not_or.mp h
    obtain ⟨by',bz⟩ := not_or.mp k
    have lr := B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d
    have la := B.toPlaneTri.adj_symm (B.toPlaneTri.adj_vert_oppLeft d)
    have lb := B.toPlaneTri.adj_symm (B.toPlaneTri.adj_head_oppLeft d)
    have ra := B.toPlaneTri.adj_symm (B.toPlaneTri.adj_vert_oppRight d)
    have rb := B.toPlaneTri.adj_symm (B.toPlaneTri.adj_head_oppRight d)
    have := small _ _ _ _ ay az by' bz (B.no_loop d) lr la lb ra rb
    have := small _ _ _ _ ay az by' bz (B.no_loop d) lr.symm ra rb la lb
    have := bnd _ ay az; have := bnd _ by' bz
    omega
  · intro v _ h
    have := bnd v (not_or.mp h).1 (not_or.mp h).2
    have := lo (B.wNext v); have := lo (B.wPrev v); omega

lemma assignment (B : PhysPlane D V) (hp : B.T.vert p = y) (hp' : B.T.head p = z)
    (dy : B.deg y = 7) (dz : B.deg z = 7)
    {w t : Fin 7 → ℤ} (hw : Narrow w) (ht : Narrow t) :
    ∃ W : V → ℤ, (∀ i, W (nbr7 B.T p i) = w i) ∧
      (∀ i, W (nbr7 B.T (B.T.twin p) i) = t i) ∧
      (20 ≤ B.toPlaneTri.sigma (fun v => (W v : ℝ)) → False) := by
  let q := B.T.twin p
  have hq : B.T.vert q = z := hp'
  have hq' : B.T.head q = y := by unfold q DartTri.head; rw [B.T.twin_invol,hp]
  let W : V → ℤ := fun v => if v = y ∨ v = z then 6 else
    if h : ∃ i, nbr7 B.T p i = v then w h.choose else
    if k : ∃ j, nbr7 B.T q j = v then t k.choose else 0
  have wy : W y = 6 := by simp [W]
  have wz : W z = 6 := by simp [W]
  have inj := nbr7_inj B.toSimplePlaneTri dy hp
  have inj' := nbr7_inj B.toSimplePlaneTri dz hq
  have hp0 : nbr7 B.T p 0 = z := hp'
  have hq0 : nbr7 B.T q 0 = y := hq'
  have wr : ∀ i, W (nbr7 B.T p i) = w i := by
    intro i
    by_cases h : nbr7 B.T p i = z
    · have e := inj (h.trans hp0.symm); rw [h,wz,e,hw.2.1]
    have ex : ∃ j, nbr7 B.T p j = nbr7 B.T p i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (not_or.mpr ⟨nbr7_ne_center B.toSimplePlaneTri hp i,h⟩),
      dite_eq_left ex,inj ex.choose_spec]
  have wt : ∀ i, W (nbr7 B.T q i) = t i := by
    intro i
    by_cases h : nbr7 B.T q i = y
    · have e := inj' (h.trans hq0.symm); rw [h,wy,e,ht.2.1]
    by_cases a : ∃ j, nbr7 B.T p j = nbr7 B.T q i
    · obtain ⟨j,hj⟩ := a
      have h1 := nbr7_adj_center' B.toSimplePlaneTri hq i
      have h2 := nbr7_adj_center' B.toSimplePlaneTri hp j
      rw [← hj,← hp0,nbr7_adj_iff B.toSimplePlaneTri dy hp] at h1
      rw [hj,← hq0,nbr7_adj_iff B.toSimplePlaneTri dz hq] at h2
      rw [← hj,wr]
      have h1' : j = 1 ∨ j = 6 := h1
      have h2' : i = 1 ∨ i = 6 := h2
      rcases h1' with rfl|rfl <;> rcases h2' with rfl|rfl <;>
        simp only [hw.2.2.1,hw.2.2.2.1,ht.2.2.1,ht.2.2.2.1]
    have ex : ∃ j, nbr7 B.T q j = nbr7 B.T q i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (not_or.mpr ⟨h,nbr7_ne_center B.toSimplePlaneTri hq i⟩),
      dite_eq_right a,dite_eq_left ex,inj' ex.choose_spec]
  refine ⟨W,wr,wt,two_thin B W (thin B hp hp' dy W wy hw wr) (thin B hq hq' dz W wz ht wt) ?_⟩
  intro v hy hz ne
  rw [adj_center_iff_nbr7' B.toSimplePlaneTri dy hp,adj_center_iff_nbr7' B.toSimplePlaneTri dz hq]
  by_contra! no
  have a : ¬ ∃ i, nbr7 B.T p i = v := by simpa using no.1
  have b : ¬ ∃ i, nbr7 B.T q i = v := by simpa using no.2
  simp [W,hy,hz,a,b] at ne

end SevenRing

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePathTwo -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open Slit SevenRing

namespace Bend
variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

lemma no2 (T : Bend B x y z p k u) {N : List Mark} (C : Chart B p y N)
    (hc : cases2 k u N) : False := by
  have alt : ∃ (w t : Fin 7 → ℤ) (j : Fin 7), Narrow w ∧ Narrow t ∧
      w (-k) = 0 ∧ w (u-k) = -3 ∧ t j = -3 ∧
      j.val ≠ 0 ∧ N = [⟨u,0,4⟩,⟨k,j.val,5⟩] := by
    simp only [cases2,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
    rcases hc with ⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩
    · exact ⟨A,A',3,narrowA,narrowA',rfl,rfl,rfl,by decide,rfl⟩
    · exact ⟨A',A,4,narrowA',narrowA,rfl,rfl,rfl,by decide,rfl⟩
  obtain ⟨w,t,j,hw,ht,wx,wu,wt,nj,rfl⟩ := alt
  let d := B.T.rotVInv^[k.val] p
  let a := nbr7 B.T p u
  let b := nbr7 B.T (B.T.twin d) j
  have hd : B.T.vert d = y := by unfold d; rw [vert_rotVInv_iter,T.hpv]
  have hd' : B.T.head d = z := T.hk
  have e : (⟨k,j.val,5⟩ : Mark).point B p = b := by simp only [Mark.point,nj,ite_false]; rfl
  have da : B.deg a = 4 := (C.fit ⟨u,0,4⟩ (by simp)).1
  have db : B.deg b = 5 := by rw [← e]; exact (C.fit ⟨k,j.val,5⟩ (by simp)).1
  have ab : a ≠ b := by intro h; rw [h] at da; omega
  have neg : B.negVerts = {a,b} := by
    ext v
    rw [B.mem_negVerts_iff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hv
      obtain ⟨s,hs,rfl⟩ := C.exc v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · exact .inl rfl
      · exact .inr e
    · rintro (rfl|rfl) <;> omega
  obtain ⟨W,r,s,h⟩ := assignment B hd hd' T.dy T.dz hw ht
  have eq : ∀ i, W (nbr7 B.T p i) = w (i-k) := by
    intro i
    have h := r (i-k)
    unfold nbr7 d at h
    rw [rotVInv_add_fin7' B.toPlaneTri T.dy T.hpv,sub_add_cancel] at h
    exact h
  have wy : W y = 6 := by
    have h0 : nbr7 B.T (B.T.twin d) 0 = y := by
      change B.T.head (B.T.twin d) = _
      unfold DartTri.head; rw [B.T.twin_invol,hd]
    rw [← h0,s,ht.2.1]
  have wz : W z = 6 := by rw [← hd']; exact (r 0).trans hw.2.1
  have wX : W x = 0 := by
    rw [← show nbr7 B.T p 0 = x from T.hph,eq,zero_sub,wx]
  have wa : W a = -3 := (eq u).trans wu
  have wb : W b = -3 := (s j).trans wt
  apply h
  rw [T.toTriple7.score,neg,Finset.sum_pair ab]
  norm_num [wX,wy,wz,wa,wb,PlaneTri.defc,da,db]

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSix -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Six

variable {B : PhysPlane D V} {v : V} {p : D}

def at6 (B : PhysPlane D V) (p : D) (i : Fin 6) := B.T.head (B.T.rotVInv^[i.val] p)

lemma adj (hv : B.T.vert p = v) (i : Fin 6) : B.toPlaneTri.adj v (at6 B p i) :=
  ⟨_,by rw [vert_rotVInv_iter,hv],rfl⟩

lemma inj (hv : B.T.vert p = v) (dv : B.deg v = 6) : Function.Injective (at6 B p) := by
  intro i j h
  exact Fin.ext (Slit.idx_eq B.toPlaneTri p (by rw [hv,dv]; exact i.isLt)
    (by rw [hv,dv]; exact j.isLt)
    (B.no_parallel _ _ (by rw [vert_rotVInv_iter,vert_rotVInv_iter]) h))

lemma turn (hv : B.T.vert p = v) (dv : B.deg v = 6) (i : Fin 6) :
    B.T.rotVInv (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i+1).val] p := by
  have h := rotVInv_pow_deg B.toPlaneTri p
  rw [hv,dv] at h
  fin_cases i <;> first | rfl | exact h

lemma sides (hv : B.T.vert p = v) (dv : B.deg v = 6) (i : Fin 6) :
    B.toPlaneTri.oppLeft (B.T.rotVInv^[i.val] p) = at6 B p (i-1) ∧
    B.toPlaneTri.oppRight (B.T.rotVInv^[i.val] p) = at6 B p (i+1) := by
  constructor
  · have h := turn hv dv (i-1)
    rw [sub_add_cancel] at h
    have hk : B.T.rotV (B.T.rotVInv^[i.val] p) = B.T.rotVInv^[(i-1).val] p := by
      rw [← h,B.T.rotV_rotVInv]
    unfold at6; rw [← hk]
    unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [B.T.twin_invol]
  · unfold at6; rw [← turn hv dv i]
    unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head; rw [← B.T.vert_nextF]; rfl

lemma consecutive (hv : B.T.vert p = v) (dv : B.deg v = 6) (i j : Fin 6) :
    B.toPlaneTri.adj (at6 B p i) (at6 B p j) ↔ j = i-1 ∨ j = i+1 := by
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

lemma meet {y : V} (hy : B.T.vert p = y) (dy : B.deg y = 7) (i : Fin 7)
    (dv : B.deg (nbr7 B.T p i) = 6) :
    let e := B.T.twin (B.T.rotVInv^[i.val] p)
    at6 B e 0 = y ∧ at6 B e 1 = nbr7 B.T p (i+6) ∧ at6 B e 5 = nbr7 B.T p (i+1) := by
  let e := B.T.twin (B.T.rotVInv^[i.val] p)
  have h := sides (p := e) (show B.T.vert e = nbr7 B.T p i from rfl) dv 0
  change B.toPlaneTri.oppLeft e = at6 B e 5 ∧ B.toPlaneTri.oppRight e = at6 B e 1 at h
  rw [show B.toPlaneTri.oppLeft e = _ from oppLeft_twin B.toPlaneTri _,
    show B.toPlaneTri.oppRight e = _ from oppRight_twin B.toPlaneTri _,
    oppLeft_eq_nbr7 B.toSimplePlaneTri dy hy,oppRight_eq_nbr7 B.toSimplePlaneTri dy hy] at h
  refine ⟨?_,h.2.symm,h.1.symm⟩
  change B.T.head e = y
  unfold e DartTri.head; rw [B.T.twin_invol,vert_rotVInv_iter,hy]

def Valid (w : Fin 6 → ℤ) : Prop := ∀ i,
  6 + w i - w (i-1) - w (i+1) ≤ 6 ∧
  6 + w i - 2*w (i-1) ≤ 12 ∧ 6 + w i - 2*w (i+1) ≤ 12 ∧
  max 0 (6 - w i) + max 0 (6 - w (i+3)) ≤ 14

structure Tested (B : PhysPlane D V) (W : V → ℤ) (v : V) : Prop where
  face : ∀ d, B.T.vert d = v ∨ B.T.head d = v →
    W (B.T.vert d) + W (B.T.head d) - 2 * W (B.toPlaneTri.oppLeft d) ≤ 12
  edge : ∀ d, B.T.vert d = v ∨ B.T.head d = v →
    W (B.T.vert d) + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6
  wall : v ∈ B.wallV → max 0 (W v - W (B.wNext v)) + max 0 (W v - W (B.wPrev v)) ≤ 14

lemma tested (hv : B.T.vert p = v) (dv : B.deg v = 6)
    (W : V → ℤ) (wv : W v = 6) (w : Fin 6 → ℤ)
    (hw : Valid w) (wr : ∀ i, W (at6 B p i) = w i) : Tested B W v := by
  have idx : ∀ d, B.T.vert d = v → ∃ i : Fin 6, B.T.rotVInv^[i.val] p = d := by
    intro d hd
    obtain ⟨j,hj,he⟩ := rotVInv_trans B.toPlaneTri p d (hv.trans hd.symm)
    rw [hv,dv] at hj; exact ⟨⟨j,hj⟩,he⟩
  have test : ∀ d, B.T.vert d = v →
      W (B.T.vert d) + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6 ∧
      W (B.T.vert d) + W (B.T.head d) - 2*W (B.toPlaneTri.oppLeft d) ≤ 12 ∧
      W (B.T.vert d) + W (B.T.head d) - 2*W (B.toPlaneTri.oppRight d) ≤ 12 := by
    intro d hd; rw [hd,wv]
    obtain ⟨i,rfl⟩ := idx d hd
    rw [(sides hv dv i).1,(sides hv dv i).2,wr,wr,show W (B.T.head _) = w i from wr i]
    exact ⟨(hw i).1,(hw i).2.1,(hw i).2.2.1⟩
  have tw : ∀ d, B.T.head (B.T.twin d) = B.T.vert d := fun d => by
    unfold DartTri.head; rw [B.T.twin_invol]
  constructor
  · rintro d (hd|hd)
    · exact (test d hd).2.1
    · have h := (test (B.T.twin d) hd).2.2
      rw [tw,oppRight_twin,add_comm] at h; exact h
  · rintro d (hd|hd)
    · exact (test d hd).1
    · have h := (test (B.T.twin d) hd).1
      rw [tw,oppLeft_twin,oppRight_twin,add_comm,sub_right_comm] at h; exact h
  · intro h
    obtain ⟨e,he,hep,hen,_⟩ := B.wall_three_sectors v h
    obtain ⟨i,rfl⟩ := idx e he
    have rot : ∀ j : Fin 6, B.T.rotV (B.T.rotVInv^[j.val] p) = B.T.rotVInv^[(j-1).val] p := by
      intro j; have ht := turn hv dv (j-1); rw [sub_add_cancel] at ht
      rw [← ht,B.T.rotV_rotVInv]
    change B.T.head (B.T.rotV (B.T.rotV (B.T.rotV (B.T.rotVInv^[i.val] p)))) = _ at hen
    rw [rot,rot,rot,show i-1-1-1 = i+3 from (by decide : ∀ a : Fin 6, a-1-1-1 = a+3) i] at hen
    rw [wv,← hen,← hep,show W (B.T.head _) = w (i+3) from wr (i+3),show W (B.T.head _) = w i from wr i, add_comm]
    exact (hw i).2.2.2

end Six

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeHub -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


set_option maxHeartbeats 900000 in
lemma hub_contra (B : PhysPlane D V) (W : V → ℤ) (v : V) (h6 : Six.Tested B W v)
    (S H : V → Prop)
    (star : ∀ u, S u → ∃ p, B.T.vert p = u ∧ B.deg u = 7 ∧
      P3StarValid (W u) (fun i => W (nbr7 B.T p i)))
    (lim : ∀ a, -2 ≤ W a ∧ W a ≤ 6)
    (near : ∀ a b, H a → B.toPlaneTri.adj a b → 0 ≤ W b)
    (light : ∀ a b, a ≠ v → ¬ S a → ¬ H a → b ≠ v → ¬ S b → ¬ H b →
      B.toPlaneTri.adj a b → W a + W b ≤ 2)
    (supp : ∀ a b, H a → b ≠ v → ¬ S b → B.toPlaneTri.adj a b → 6 < W a + W b →
      ∃ t, B.toPlaneTri.adj a t ∧ B.toPlaneTri.adj b t ∧ W a + W b ≤ 6 + W t)
    (wall : ∀ a, a ≠ v → ¬ S a → ¬ H a → W a ≤ 2)
    (score : 20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ))) : False := by
  have big : ∀ a b l r, H a → b ≠ v → ¬ S b → B.toPlaneTri.adj a b →
      B.toPlaneTri.adj a l → B.toPlaneTri.adj a r →
      (∀ t, B.toPlaneTri.adj a t → B.toPlaneTri.adj b t → t = l ∨ t = r) →
      W a + W b - W l - W r ≤ 6 := by
    intro a b l r h k n e hl hr opp
    have := near _ _ h hl; have := near _ _ h hr
    by_contra! hbad
    obtain ⟨t,ht,ht',hw⟩ := supp a b h k n e (by omega)
    rcases opp _ ht ht' with eq|eq <;> rw [eq] at hw <;> omega
  refine p3_star_contra B W S star ?_ ?_ ?_ score
  · intro d h k
    by_cases e : B.T.vert d = v ∨ B.T.head d = v
    · exact h6.face _ e
    obtain ⟨a,b⟩ := not_or.mp e
    have := lim (B.T.vert d); have := lim (B.T.head d); have := lim (B.toPlaneTri.oppLeft d)
    by_cases s : H (B.T.vert d)
    · have := near _ _ s (B.toPlaneTri.adj_vert_oppLeft d); omega
    have := wall _ a h s; omega
  · intro d h k
    by_cases e : B.T.vert d = v ∨ B.T.head d = v
    · exact h6.edge _ e
    obtain ⟨a,b⟩ := not_or.mp e
    have had : B.toPlaneTri.adj (B.T.vert d) (B.T.head d) := ⟨d,rfl,rfl⟩
    by_cases s : H (B.T.vert d)
    · exact big _ _ _ _ s b k had (B.toPlaneTri.adj_vert_oppLeft d) (B.toPlaneTri.adj_vert_oppRight d)
        (fun _ => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl)
    by_cases t : H (B.T.head d)
    · rw [add_comm]
      exact big _ _ _ _ t a h (B.toPlaneTri.adj_symm had)
        (B.toPlaneTri.adj_head_oppLeft d) (B.toPlaneTri.adj_head_oppRight d)
        (fun _ h1 h2 => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl h2 h1)
    have := light _ _ a h s b k t had
    have := lim (B.toPlaneTri.oppLeft d); have := lim (B.toPlaneTri.oppRight d); omega
  · intro a ha na
    by_cases e : a = v
    · subst a; exact h6.wall ha
    have := lim a; have := lim (B.wPrev a); have := lim (B.wNext a)
    by_cases h : H a
    · obtain ⟨d,hd,hd',_⟩ := B.wall_three_sectors a ha
      have := near a (B.wPrev a) h ⟨d,hd,hd'⟩; omega
    have := wall _ e na h; omega

lemma Triple7.neg3_score {B : PhysPlane D V} {x y z a b c : V} (T : Triple7 B x y z)
    (W : V → ℤ) (da : B.deg a = 5) (db : B.deg b = 5) (dc : B.deg c = 5)
    (ne : [a,b,c].Nodup) (cov : ∀ v, B.deg v < 6 → v = a ∨ v = b ∨ v = c)
    (h : 20 ≤ W x + (W y + W z) - (W a + (W b + W c))) :
    20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ)) := by
  have hn : B.negVerts = {a,b,c} := by
    ext u; rw [B.mem_negVerts_iff,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨cov u,?_⟩; rintro (e|e|e) <;> rw [e] <;> omega
  simp at ne
  rw [T.score,hn,Finset.sum_insert (by simp [ne]),Finset.sum_pair ne.2]
  norm_num [PlaneTri.defc,da,db,dc]
  have hh : (20 : ℝ) ≤ W x + ((W y : ℝ) + W z) - (W a + ((W b : ℝ) + W c)) := by exact_mod_cast h
  linarith

namespace Bend
open Slit

lemma Chart.three {B : PhysPlane D V} {p : D} {y : V} {s t u : Mark}
    (C : Chart B p y [s,t,u]) (ds : s.n = 5) (dt : t.n = 5) (du : u.n = 5) :
    B.deg (s.point B p) = 5 ∧ B.deg (t.point B p) = 5 ∧ B.deg (u.point B p) = 5 ∧
      [s.point B p,t.point B p,u.point B p].Nodup ∧
      (∀ v, B.deg v < 6 → v = s.point B p ∨ v = t.point B p ∨ v = u.point B p) := by
  refine ⟨(C.fit s (by simp)).1.trans ds,(C.fit t (by simp)).1.trans dt,
    (C.fit u (by simp)).1.trans du,C.nod,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := C.exc _ hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> simp

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePathShort -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Six
variable {B : PhysPlane D V} {x y z v : V} {p : D}

def shortW (i : Fin 6) : ℤ :=
  match i.val with | 0 | 1 | 5 => 6 | 3 => -2 | _ => 0

set_option maxHeartbeats 900000 in
lemma short (T : Triple7 B x y z) (hv : B.T.vert p = v) (dv : B.deg v = 6)
    (h0 : at6 B p 0 = y)
    (endpoints : (at6 B p 1 = x ∧ at6 B p 5 = z) ∨ (at6 B p 1 = z ∧ at6 B p 5 = x))
    (dt : B.deg (at6 B p 3) = 5) : False := by
  let H := fun a => a = x ∨ a = y ∨ a = z
  let t := at6 B p 3
  let W : V → ℤ := fun a => if H a ∨ a = v then 6 else if a = t then -2 else 0
  have high : ∀ a, H a → B.deg a = 7 := by
    rintro a (rfl|rfl|rfl)
    · exact T.dx
    · exact T.dy
    · exact T.dz
  have wv : W v = 6 := by simp [W]
  have wh : ∀ a, H a → W a = 6 := fun a h => by simp [W,h]
  have all : ∀ a, H a ↔ a = at6 B p 0 ∨ a = at6 B p 1 ∨ a = at6 B p 5 := by
    unfold H; grind only
  have wr : ∀ i, W (at6 B p i) = shortW i := by
    intro i
    have n := (p3_ne (G := B) (adj hv i)).symm
    unfold W t
    simp only [all,n,or_false,(inj hv dv).eq_iff]
    fin_cases i <;> decide
  have h6 := tested hv dv W wv shortW (by unfold Valid; decide) wr
  have not_adj : ∀ a, H a → ¬ B.toPlaneTri.adj a t := by
    intro a ha; rw [all] at ha
    unfold t
    rcases ha with rfl|rfl|rfl <;> rw [consecutive hv dv] <;> decide
  have small : ∀ a, a ≠ v → ¬ H a → W a ≤ 0 := by
    intro a n h; unfold W; rw [ite_eq_right (not_or.mpr ⟨h,n⟩)]; split_ifs <;> omega
  have next : ∀ a, H a → B.toPlaneTri.adj a v := by
    intro a ha; rw [all] at ha
    rcases ha with rfl|rfl|rfl <;> exact B.toPlaneTri.adj_symm (adj hv _)
  apply hub_contra B W v h6 (fun _ => False) H (by simp)
  · intro a; unfold W; split_ifs <;> omega
  · intro a b h he
    have hne : b ≠ t := fun e => not_adj a h (e ▸ he)
    unfold W; rw [ite_eq_right hne]; split_ifs <;> omega
  · intro a b av _ ha bv _ hb _
    have := small _ av ha; have := small _ bv hb; omega
  · intro a b ha bv _ _ big
    have hb : H b := by
      by_contra no; have := small b bv no; rw [wh _ ha] at big; omega
    exact ⟨v,next a ha,next b hb,by rw [wv,wh _ ha,wh _ hb]⟩
  · intro a n _ h; have := small a n h; omega
  · have hx := T.dx; have hy := T.dy; have hz := T.dz
    have nd := T.nd; simp at nd
    have ht : B.deg t = 5 := dt
    have xn : x ≠ t := by intro h; rw [h] at hx; omega
    have yn : y ≠ t := by intro h; rw [h] at hy; omega
    have zn : z ≠ t := by intro h; rw [h] at hz; omega
    have sub : ({x,y,z,t} : Finset V) ⊆ B.suppV := by
      intro a ha; apply mem_suppV_of_ne6 B.toPlaneTri
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with h|h|h|h <;> rw [h] <;> omega
    have wt : W t = -2 := wr 3
    have wx : W x = 6 := wh _ (.inl rfl)
    have wy : W y = 6 := wh _ (.inr (.inl rfl))
    have wz : W z = 6 := wh _ (.inr (.inr rfl))
    unfold PlaneTri.sigma
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [Finset.sum_insert (by simp [nd,xn]),Finset.sum_insert (by simp [nd,yn]),Finset.sum_pair zn]
      norm_num [wx,wy,wz,wt,PlaneTri.defc,hx,hy,hz,ht]
    · intro a _ n
      by_cases e : a = v
      · simp [e,PlaneTri.defc,dv]
      simp at n
      simp [W,H,e,n]

end Six

namespace Bend
open Slit Six

lemma short {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}
    (T : Bend B x y z p k u) (hk : k = 2 ∧ u = 6 ∨ k = 5 ∧ u = 1)
    (ht : B.deg (at6 B (B.T.twin (B.T.rotVInv^[(-u).val] p)) 3) = 5) : False := by
  obtain ⟨h0,h1,h5⟩ := meet T.hpv T.dy (-u) T.dv
  apply Six.short T.toTriple7 (show B.T.vert (B.T.twin (B.T.rotVInv^[(-u).val] p)) = nbr7 B.T p (-u) from rfl)
    T.dv h0 _ ht
  rw [h1,h5]
  have eh := T.hk
  have e : nbr7 B.T p 0 = x := T.hph
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨e,eh⟩
  · exact .inr ⟨eh,e⟩

end Bend

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLongBase -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace LongPath

def w7 (j i : Fin 7) : ℤ :=
  if i = 0 then 6 else if i = 1 ∨ i = 6 then 2 else if i = j then -2 else 0

def w6 (l i : Fin 6) : ℤ :=
  if i = 0 ∨ i = (if l = 2 then 5 else 1) then 6 else if i = -l then 2 else if i = l then -2 else 0

structure Config (B : PhysPlane D V) (x y z v a b e f t : V) : Prop where
  xy : B.toPlaneTri.adj x y
  xv : B.toPlaneTri.adj v x
  yv : B.toPlaneTri.adj v y
  yz : B.toPlaneTri.adj y z
  za : B.toPlaneTri.adj z a
  zb : B.toPlaneTri.adj z b
  ve : B.toPlaneTri.adj v e
  xa : ¬ B.toPlaneTri.adj x a
  xb : ¬ B.toPlaneTri.adj x b
  ye : ¬ B.toPlaneTri.adj y e
  xf : ¬ B.toPlaneTri.adj x f
  xt : ¬ B.toPlaneTri.adj x t
  yf : ¬ B.toPlaneTri.adj y f
  yt : ¬ B.toPlaneTri.adj y t
  ab : ¬ B.toPlaneTri.adj a b
  ea : ¬ B.toPlaneTri.adj e a
  eb : ¬ B.toPlaneTri.adj e b

variable {B : PhysPlane D V} {x y z v a b e f t : V}

noncomputable def weight (x y z v a b e f t : V) (s : V) : ℤ :=
  if s = x ∨ s = y ∨ s = v then 6 else if s = z then 4 else
  if s = a ∨ s = b ∨ s = e then 2 else if s = f ∨ s = t then -2 else 0

set_option maxHeartbeats 1000000 in
lemma kill (L : Config B x y z v a b e f t)
    (W : V → ℤ) (hw : W = weight x y z v a b e f t)
    (h6 : Six.Tested B W v)
    (h7 : ∃ p, B.T.vert p = z ∧ B.deg z = 7 ∧ P3StarValid (W z) (fun i => W (nbr7 B.T p i)))
    (wv : W v = 6) (wz : W z = 4)
    (score : 20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ))) : False := by
  let H := fun s => s = x ∨ s = y
  let M := fun s => s = a ∨ s = b ∨ s = e
  have sym : ∀ {u w}, B.toPlaneTri.adj u w → B.toPlaneTri.adj w u := fun h => B.toPlaneTri.adj_symm h
  have lim : ∀ s, -2 ≤ W s ∧ W s ≤ 6 := by
    intro s; rw [hw]; unfold weight; split_ifs <;> omega
  have light : ∀ s, s ≠ v → s ≠ z → ¬ H s → W s ≤ 2 ∧ (0 < W s → M s) := by
    intro s sv sz h
    rw [hw]; unfold weight
    rw [ite_eq_right (show ¬ (s = x ∨ s = y ∨ s = v) by unfold H at h; tauto),ite_eq_right sz]
    unfold M; split_ifs <;> grind only
  have indep : ∀ s r, M s → M r → ¬ B.toPlaneTri.adj s r := by
    have nab := L.ab; have nea := L.ea; have neb := L.eb
    intro s r ms mr h
    have := sym h; have := p3_ne (G := B) h
    unfold M at ms mr; grind only
  have vn : ∀ s, H s → B.toPlaneTri.adj s v := by
    rintro s (rfl|rfl)
    · exact sym L.xv
    · exact sym L.yv
  refine hub_contra B W v h6 (fun s => s = z) H (by rintro s rfl; exact h7)
    lim ?_ ?_ ?_ (fun s sv sz h => (light s sv sz h).1) score
  · intro s r hs hr
    have h1 : r ≠ f ∧ r ≠ t := by
      have := L.xf; have := L.yf; have := L.xt; have := L.yt; unfold H at hs; grind only
    rw [hw]; unfold weight; rw [ite_eq_right (not_or.mpr h1)]; split_ifs <;> omega
  · intro s r sv sz hs rv rz hr h
    have l := light s sv sz hs; have m := light r rv rz hr
    by_contra! hbad
    exact indep s r (l.2 (by omega)) (m.2 (by omega)) h
  · intro s r hs rv rz h hbig
    have := lim s; have := lim r
    by_cases hr : H r
    · exact ⟨v,vn _ hs,vn _ hr,by omega⟩
    have h' := light r rv rz hr
    have m := h'.2 (by omega)
    rcases hs with rfl|rfl
    · have re : r = e := by
        have := L.xa; have := L.xb; unfold M at m; grind only
      exact ⟨v,sym L.xv,by rw [re]; exact sym L.ve,by omega⟩
    · have rv' : B.toPlaneTri.adj r z := by
        have := L.ye; have := sym L.za; have := sym L.zb; unfold M at m; grind only
      exact ⟨z,L.yz,rv',by omega⟩

end LongPath

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLongGeom -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open Slit Six
namespace LongPath

def tip (l : Fin 6) : Fin 6 := if l = 2 then 5 else 1

def sixW (l i : Fin 6) : ℤ :=
  if i = 0 ∨ i = tip l then 6 else if i = -l then 2 else if i = l then -2 else 0

variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

lemma far (T : Bend B x y z p k u) (d5 : ∀ v, 5 ≤ B.deg v)
    (i j : Fin 7) (gap : j = i+3 ∨ j = i+4) {s : V}
    (hi : B.toPlaneTri.adj (nbr7 B.T p i) s) (hj : B.toPlaneTri.adj (nbr7 B.T p j) s) : s = y := by
  have no : ¬ B.toPlaneTri.adj (nbr7 B.T p i) (nbr7 B.T p j) := by
    rw [nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]
    exact (by decide : ∀ i j : Fin 7, j = i+3 ∨ j = i+4 → ¬ (j = i+1 ∨ j = i+6)) i j gap
  have ne : nbr7 B.T p i ≠ nbr7 B.T p j := by
    rw [ne_eq,(nbr7_inj B.toSimplePlaneTri T.dy T.hpv).eq_iff]
    exact (by decide : ∀ i j : Fin 7, j = i+3 ∨ j = i+4 → i ≠ j) i j gap
  by_contra hn
  have e := p3_common_link (G := B) ne no
    (B.toPlaneTri.adj_symm (nbr7_adj_center' B.toSimplePlaneTri T.hpv i))
    (B.toPlaneTri.adj_symm (nbr7_adj_center' B.toSimplePlaneTri T.hpv j)) hi hj (Ne.symm hn)
    (fun a ha => by have := d5 a; omega)
  obtain ⟨m,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy T.hpv _).mp e
  rw [nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv] at hi hj
  exact (by decide : ∀ i j m : Fin 7, j = i+3 ∨ j = i+4 → (m = i+1 ∨ m = i+6) →
    ¬ (m = j+1 ∨ m = j+6)) i j m gap hi hj

lemma cross (T : Bend B x y z p k u) (d5 : ∀ v, 5 ≤ B.deg v)
    (i j : Fin 7) (gap : i ≠ j ∧ j ≠ i+1 ∧ j ≠ i+6) {s : V}
    (hi : B.toPlaneTri.adj (nbr7 B.T p i) s) (ns : s ≠ y) (no : ¬ B.toPlaneTri.adj y s) :
    ¬ B.toPlaneTri.adj (nbr7 B.T p j) s := by
  intro hj
  have ne : nbr7 B.T p i ≠ nbr7 B.T p j := fun h => gap.1 (nbr7_inj B.toSimplePlaneTri T.dy T.hpv h)
  have na : ¬ B.toPlaneTri.adj (nbr7 B.T p i) (nbr7 B.T p j) := by
    rw [nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]; exact not_or.mpr gap.2
  exact no (p3_common_link (G := B) ne na
    (B.toPlaneTri.adj_symm (nbr7_adj_center' B.toSimplePlaneTri T.hpv i))
    (B.toPlaneTri.adj_symm (nbr7_adj_center' B.toSimplePlaneTri T.hpv j)) hi hj ns.symm
    (fun a ha => by have := d5 a; omega))

lemma meet7 (T : Bend B x y z p k u) :
    let e := B.T.twin (B.T.rotVInv^[k.val] p)
    nbr7 B.T e 0 = y ∧ nbr7 B.T e 1 = nbr7 B.T p (k+6) ∧ nbr7 B.T e 6 = nbr7 B.T p (k+1) := by
  let e := B.T.twin (B.T.rotVInv^[k.val] p)
  have he : B.T.vert e = z := T.hk
  have a : B.toPlaneTri.oppRight e = nbr7 B.T e 1 := oppRight_eq_nbr7 B.toSimplePlaneTri T.dz he 0
  have b : B.toPlaneTri.oppLeft e = nbr7 B.T e 6 := oppLeft_eq_nbr7 B.toSimplePlaneTri T.dz he 0
  unfold e at a b
  rw [oppRight_twin,oppLeft_eq_nbr7 B.toSimplePlaneTri T.dy T.hpv] at a
  rw [oppLeft_twin,oppRight_eq_nbr7 B.toSimplePlaneTri T.dy T.hpv] at b
  refine ⟨?_,a.symm,b.symm⟩
  change B.T.head e = _
  unfold e DartTri.head; rw [B.T.twin_invol,vert_rotVInv_iter,T.hpv]

def fork (k u j : Fin 7) (l : Fin 6) : Prop :=
  (k = 3 ∧ u = 1 ∧ j = 2 ∧ l = 2) ∨ (k = 4 ∧ u = 6 ∧ j = 5 ∧ l = 4)

lemma fork_vals {j : Fin 7} {l : Fin 6} (h : fork k u j l) :
    (k = (-u)+3 ∨ k = (-u)+4) ∧ (k = 0+3 ∨ k = 0+4) ∧
    (j = 2 ∨ j = 5) ∧ (l = 2 ∨ l = 4) ∧
    P3StarValid 4 (w7 j) ∧ Valid (sixW l) := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> unfold P3StarValid Valid <;> decide

end LongPath

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLong -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open Slit Six
namespace LongPath

set_option maxHeartbeats 2500000 in
lemma long {B : PhysPlane D V} {x y z : V} {p : D} {k u j : Seven} {l : Fin 6}
    (T : Bend B x y z p k u) (pattern : fork k u j l)
    (df : B.deg (nbr7 B.T (B.T.twin (B.T.rotVInv^[k.val] p)) j) = 5)
    (dt : B.deg (at6 B (B.T.twin (B.T.rotVInv^[(-u).val] p)) l) = 5)
    (du : B.deg (nbr7 B.T p u) = 5)
    (nd : [nbr7 B.T p u,nbr7 B.T (B.T.twin (B.T.rotVInv^[k.val] p)) j,
      at6 B (B.T.twin (B.T.rotVInv^[(-u).val] p)) l].Nodup)
    (cov : ∀ s, B.deg s < 6 → s = nbr7 B.T p u ∨
      s = nbr7 B.T (B.T.twin (B.T.rotVInv^[k.val] p)) j ∨
      s = at6 B (B.T.twin (B.T.rotVInv^[(-u).val] p)) l) : False := by
  let v := nbr7 B.T p (-u)
  let r := B.T.twin (B.T.rotVInv^[(-u).val] p)
  let q := B.T.twin (B.T.rotVInv^[k.val] p)
  let g := at6 B r
  let h := nbr7 B.T q
  let a := h 1
  let b := h 6
  let e := g (-l)
  let f := h j
  let t := g l
  let d := nbr7 B.T p u
  have hx : nbr7 B.T p 0 = x := T.hph
  have hz := T.hk
  have hv : B.T.vert r = v := rfl
  have dv : B.deg v = 6 := T.dv
  have hq : B.T.vert q = z := T.hk
  have h5 : ∀ s, 5 ≤ B.deg s := by
    intro s; by_contra! hs
    rcases cov s (by omega) with eq|eq|eq <;> rw [eq] at hs <;> omega
  obtain ⟨gap,gap',hj,hl,star7,star6⟩ := fork_vals pattern
  have hi := nbr7_inj B.toSimplePlaneTri T.dz hq
  have gi := inj hv dv
  have yadj := nbr7_adj_center' B.toSimplePlaneTri T.hpv
  have zadj : ∀ i, B.toPlaneTri.adj z (h i) := nbr7_adj_center' B.toSimplePlaneTri hq
  have vadj : ∀ i, B.toPlaneTri.adj v (g i) := adj hv
  obtain ⟨h0,ha,hb⟩ := meet7 T
  change h 0 = y at h0
  change a = nbr7 B.T p (k+6) at ha
  change b = nbr7 B.T p (k+1) at hb
  obtain ⟨g0,g1,g5⟩ := meet T.hpv T.dy (-u) T.dv
  change g 0 = y at g0
  have gx : g (tip l) = x := by
    rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact g5.trans hx
    · exact g1.trans hx
  have sym : ∀ {i j}, B.toPlaneTri.adj i j → B.toPlaneTri.adj j i := fun h => B.toPlaneTri.adj_symm h
  have sep : ∀ s, B.toPlaneTri.adj v s → B.toPlaneTri.adj z s → s = y := by
    intro s vs zs; rw [← hz] at zs
    exact far T h5 _ _ gap vs zs
  have xsep : ∀ s, B.toPlaneTri.adj x s → B.toPlaneTri.adj z s → s = y := by
    intro s xs zs; rw [← hx] at xs; rw [← hz] at zs
    exact far T h5 _ _ gap' xs zs
  have hg : ∀ i m, h i = g m ↔ i = 0 ∧ m = 0 := by
    intro i m
    constructor
    · intro eq
      have hy := sep _ (vadj m) (by rw [← eq]; exact zadj i)
      exact ⟨hi (eq.trans (hy.trans h0.symm)),gi (hy.trans g0.symm)⟩
    · rintro ⟨rfl,rfl⟩; exact h0.trans g0.symm
  have nvz : ¬ B.toPlaneTri.adj v z := by
    rw [← hz]; unfold v; rw [nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]
    exact (by decide : ∀ i k : Fin 7, k=i+3 ∨ k=i+4 → ¬ (k=i+1 ∨ k=i+6)) _ _ gap
  have gh : ∀ i m, g m = h i ↔ i = 0 ∧ m = 0 := fun i m => (eq_comm.trans (hg i m))
  have hn : ∀ i, h i ≠ v := fun i e => nvz (sym (by rw [← e]; exact zadj _))
  have gn : ∀ i, g i ≠ z := fun i e => nvz (by rw [← e]; exact vadj _)
  have gv : ∀ i, g i ≠ v := fun i => (p3_ne (G := B) (vadj i)).symm
  have hz' : ∀ i, h i ≠ z := fun i => (p3_ne (G := B) (zadj i)).symm
  have gy : ∀ i, g i = y ↔ i = 0 := fun i => by rw [← g0]; exact gi.eq_iff
  have hy' : ∀ i, h i = y ↔ i = 0 := fun i => by rw [← h0]; exact hi.eq_iff
  have yn : ∀ i, i = 2 ∨ i = 4 → ¬ B.toPlaneTri.adj y (g i) := by
    intro i he; rw [← g0,consecutive hv dv]; rcases he with rfl|rfl <;> decide
  have yE : ¬ B.toPlaneTri.adj y e := yn _ (by rcases hl with rfl|rfl <;> decide)
  have yT : ¬ B.toPlaneTri.adj y t := yn _ hl
  have yF : ¬ B.toPlaneTri.adj y f := by
    rw [← h0]; unfold f h; rw [nbr7_adj_iff B.toSimplePlaneTri T.dz hq]
    rcases hj with rfl|rfl <;> decide
  have neE : e ≠ y := by unfold e; rw [ne_eq,gy]; rcases hl with rfl|rfl <;> decide
  have nE : ∀ i, i = k+6 ∨ i = k+1 → ¬ B.toPlaneTri.adj e (nbr7 B.T p i) := by
    intro i he hi'
    apply cross T h5 (-u) i _ (vadj (-l)) neE yE (sym hi')
    rcases he with rfl|rfl <;> rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
  have L : Config B x y z v a b e f t := by
    constructor
    · exact sym (hx ▸ yadj 0)
    · rw [← gx]; exact vadj _
    · rw [← g0]; exact vadj _
    · exact hz ▸ yadj k
    · exact zadj _
    · exact zadj _
    · exact vadj _
    · rw [← hx,ha,nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]
      rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
    · rw [← hx,hb,nbr7_adj_iff B.toSimplePlaneTri T.dy T.hpv]
      rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
    · exact yE
    · intro hf; have := (hy' j).mp (xsep _ hf (zadj j)); omega
    · rw [← gx]; unfold t; rw [consecutive hv dv]
      rcases hl with rfl|rfl <;> decide
    · exact yF
    · exact yT
    · unfold a b h; rw [nbr7_adj_iff B.toSimplePlaneTri T.dz hq]; decide
    · rw [ha]; exact nE _ (.inl rfl)
    · rw [hb]; exact nE _ (.inr rfl)
  let W := weight x y z v a b e f t
  have wv : W v = 6 := by simp [W,weight]
  have wy : W y = 6 := by simp [W,weight]
  have wx : W x = 6 := by simp [W,weight]
  have wz : W z = 4 := by
    have H := T.nd; simp at H
    have zn : z ≠ v := by have := T.dz; intro eq; rw [eq] at this; omega
    simp [W,weight,Ne.symm H.1.2,Ne.symm H.2,zn]
  have wh : ∀ i, W (h i) = w7 j i := by
    intro i
    have nx : h i ≠ x := fun e => by
      have := (hg i (tip l)).mp (e.trans gx.symm)
      rcases hl with rfl|rfl <;> simp [tip] at this
    unfold W weight a b e f t
    have n : h i ≠ g l := by rw [ne_eq,hg]; rcases hl with rfl|rfl <;> simp
    have n' : h i ≠ g (-l) := by rw [ne_eq,hg]; rcases hl with rfl|rfl <;> simp
    simp only [w7,nx,hy',hn,hz',n,n',show ∀ i m, h i = h m ↔ i = m from fun _ _ => hi.eq_iff,
      or_false,false_or,ite_false]
  have wg : ∀ i, W (g i) = sixW l i := by
    intro i
    have n : g i ≠ h j := by rw [ne_eq,gh]; rcases hj with rfl|rfl <;> simp
    have n1 : g i ≠ h 1 := by rw [ne_eq,gh]; simp
    have n6 : g i ≠ h 6 := by rw [ne_eq,gh]; simp
    have eq : g i = x ↔ i = tip l := by rw [← gx]; exact gi.eq_iff
    unfold W weight a b e f t
    simp only [sixW,eq,gy,gv,gn,n,n1,n6,show ∀ i m, g i = g m ↔ i = m from fun _ _ => gi.eq_iff,
      or_false,false_or,ite_false,or_comm]
  have wd : W d = 0 := by
    have dx := T.dx; have dy := T.dy; have dz := T.dz
    change [d,f,t].Nodup at nd; simp at nd
    have hd : B.deg d = 5 := du
    have ad : d ≠ a := by
      rw [ha]; unfold d; rw [ne_eq,(nbr7_inj B.toSimplePlaneTri T.dy T.hpv).eq_iff]
      rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
    have bd : d ≠ b := by
      rw [hb]; unfold d; rw [ne_eq,(nbr7_inj B.toSimplePlaneTri T.dy T.hpv).eq_iff]
      rcases pattern with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
    have ed : d ≠ e := fun he => yE (by rw [← he]; exact yadj _)
    unfold W weight; split_ifs <;> grind only
  have wf : W f = -2 := by unfold f; rw [wh]; rcases hj with rfl|rfl <;> rfl
  have wt : W t = -2 := by unfold t; rw [wg]; rcases hl with rfl|rfl <;> rfl
  refine kill L W rfl (tested hv dv W wv _ star6 wg)
    ⟨q,hq,T.dz,by rw [wz,show (fun i => W (nbr7 B.T q i)) = w7 j from funext wh]; exact star7⟩
    wv wz ?_
  exact T.toTriple7.neg3_score (a := d) (b := f) (c := t) W du df dt nd cov (by omega)

end LongPath

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePathEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Slit

variable {B : PhysPlane D V} {x y z : V} {p : D} {k u : Seven}

set_option maxHeartbeats 1400000 in
lemma Bend.impossible (T : Bend B x y z p k u) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  obtain ⟨N,C,hc|hc⟩ := T.classify G hG
  · exact T.no2 C hc
  simp only [cases3,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with ((⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩
  · exact T.short (.inl ⟨rfl,rfl⟩) (C.three rfl rfl rfl).2.2.1
  · exact T.short (.inr ⟨rfl,rfl⟩) (C.three rfl rfl rfl).2.2.1
  · obtain ⟨du,df,dt,nd,cov⟩ := C.three rfl rfl rfl
    exact LongPath.long (j := 2) (l := 2) T (Or.inl ⟨rfl,rfl,rfl,rfl⟩) df dt du nd cov
  · obtain ⟨du,dt,df,nd,cov⟩ := C.three rfl rfl rfl
    have swap {a b c : V} (h : [a,b,c].Nodup) : [a,c,b].Nodup := by
      simp at h ⊢; grind only
    exact LongPath.long (j := 5) (l := 4) T (Or.inr ⟨rfl,rfl,rfl,rfl⟩) df dt du
      (swap nd) (fun a da => (cov a da).imp_right Or.symm)

namespace Triple7

lemma swap (T : Triple7 B x y z) : Triple7 B z y x := by
  refine ⟨T.hp,T.dz,T.dy,T.dx,?_,?_⟩
  · have := T.nd; simp at this ⊢; grind only
  · rw [T.pos]; ext; simp; tauto

lemma sides (T : Triple7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.T.vert p = y)
    {i : Seven} (di : B.deg (nbr7 B.T p i) = 7) :
    6 ≤ B.deg (nbr7 B.T p (i+1)) ∨ 6 ≤ B.deg (nbr7 B.T p (i+6)) := by
  by_contra! bad
  exact no_P3_critical G B hG T.hp (x := y) (y := nbr7 B.T p i)
    ⟨B.T.rotVInv^[i.val] p,by rw [vert_rotVInv_iter,hp],rfl,by rw [T.dy]; decide,
      by rw [di]; decide,by rw [oppLeft_eq_nbr7 B.toSimplePlaneTri T.dy hp]; exact bad.2,
      by rw [oppRight_eq_nbr7 B.toSimplePlaneTri T.dy hp]; exact bad.1⟩

lemma orient_path (T : Triple7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (yx : B.toPlaneTri.adj y x) (yz : B.toPlaneTri.adj y z)
    (xz : ¬ B.toPlaneTri.adj x z) {a : V} (ya : B.toPlaneTri.adj y a)
    (xa : B.toPlaneTri.adj x a) (da : B.deg a < 6) : False := by
  obtain ⟨p,hp,hp'⟩ := yx
  obtain ⟨k,hk⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hp _).mp yz
  obtain ⟨u,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hp _).mp ya
  have h0 : nbr7 B.T p 0 = x := hp'
  have nd := T.nd
  simp at nd
  have nk : k ≠ 0 := fun h => nd.1.2 (h0.symm.trans (h ▸ hk))
  have bad : ¬ (k = 1 ∨ k = 6) := by
    intro h
    apply xz; rw [← hk,← h0,nbr7_adj_iff B.toSimplePlaneTri T.dy hp]; exact h
  have ku : 2 ≤ k.val ∧ k.val ≤ 5 := by
    have test : ∀ j : Seven, j ≠ 0 → ¬ (j = 1 ∨ j = 6) → 2 ≤ j.val ∧ j.val ≤ 5 := by decide
    exact test k nk bad
  have hu : u = 1 ∨ u = 6 := by
    rw [← h0,nbr7_adj_iff B.toSimplePlaneTri T.dy hp] at xa; exact xa
  have dv : 6 ≤ B.deg (nbr7 B.T p (-u)) := by
    have s : 6 ≤ B.deg (nbr7 B.T p 1) ∨ 6 ≤ B.deg (nbr7 B.T p 6) :=
      T.sides G hG hp (i := 0) (by rw [h0,T.dx])
    rcases hu with rfl|rfl
    · exact s.resolve_left (not_le.mpr da)
    · exact s.resolve_right (not_le.mpr da)
  have ev : B.deg (nbr7 B.T p (-u)) = 6 := by
    by_contra ne
    have := B.mem_posVerts_iff.mpr (show 6 < B.deg (nbr7 B.T p (-u)) by omega)
    simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at this
    have hi := nbr7_inj B.toSimplePlaneTri T.dy hp
    rcases this with h|h|h
    · have := hi (h.trans h0.symm); rcases hu with rfl|rfl <;> revert this <;> decide
    · exact nbr7_ne_center B.toSimplePlaneTri hp _ h
    · rw [← hi (h.trans hk.symm)] at bad
      rcases hu with rfl|rfl <;> exact bad (by decide)
  exact Bend.impossible (B := B) (x := x) (y := y) (z := z) (p := p) (k := k) (u := u)
    ⟨T,hp,hp',hk,ku,hu,da,ev,T.sides G hG hp (by rw [hk,T.dz])⟩ G hG

lemma no_path (T : Triple7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (yx : B.toPlaneTri.adj y x) (yz : B.toPlaneTri.adj y z)
    (xz : ¬ B.toPlaneTri.adj x z) : False := by
  apply T.regular_path yx yz xz
  intro a ya h
  by_contra! da
  rcases h with xa|za
  · exact T.orient_path G hG yx yz xz ya xa da
  · exact T.swap.orient_path G hG yz yx (fun h => xz (B.toPlaneTri.adj_symm h)) ya za da

end Triple7

end Conjectures.ArxivProblems.TriangularMinusOneAux
