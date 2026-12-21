import Conjectures.BrownianBuriedPoints.Suslinian.Tests

-- SPDX-License-Identifier: Apache-2.0
-- The compact fibers are those in the community MarkedClosure framework.
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets SupportAux MarkedClosureAux MarkedClosureAux.Panel
noncomputable section

variable {C Y U V W A B N : Set ℂ} {x y p : ℂ}

lemma component_closed_in (ho : IsOpen U) (_hp : p ∈ U)
    (hx : x ∈ closure (connectedComponentIn U p)) (hx' : x ∈ U) :
    x ∈ connectedComponentIn U p := by
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx _ ho.connectedComponentIn (mem_connectedComponentIn hx')
  have he := connectedComponentIn_eq hz
  rw [connectedComponentIn_eq hz', ← he]
  exact mem_connectedComponentIn hx'

lemma fiber_tracks (hx : x ∈ Y) (hp : p ∈ fiber Y x) : Tracks Y x p := by
  intro D hk hd hpd hxd
  let A := connectedComponentIn Dᶜ x
  have ho : IsOpen Dᶜ := hk.isClosed.isOpen_compl
  have ha : x ∈ A := mem_connectedComponentIn hxd
  let Q : Piece Y := ⟨Y ∩ A,⟨x,hx,ha⟩,inter_subset_left,⟨A,ho.connectedComponentIn,rfl⟩,
    fun z hz => ⟨hz.2,component_closed_in ho hxd (closure_mono inter_subset_right hz.1)
      (fun e => disjoint_left.mp hd e hz.2)⟩⟩
  have hpx : p ∈ closure A := closure_mono inter_subset_right (hp Q ⟨hx,ha⟩)
  have h' := component_closed_in ho hxd hpx hpd
  rw [← connectedComponentIn_eq h']
  exact ha

lemma Tracks.approach (h : Tracks Y x p) (hx : x ∈ Y) (hn : IsOpen N)
    (hy : Y ⊆ N) (hb : Bornology.IsBounded N) :
    p ∈ closure (connectedComponentIn N x) := by
  let A := connectedComponentIn N x
  have ho : IsOpen A := hn.connectedComponentIn
  have ha : x ∈ A := mem_connectedComponentIn (hy hx)
  have hs : A ⊆ N := connectedComponentIn_subset _ _
  have hk : IsCompact (closure A) := (hb.subset hs).isCompact_closure
  let D := closure A \ A
  have hd : Disjoint D Y := disjoint_left.mpr fun _ hz hz' =>
    hz.2 (component_closed_in hn (hy hx) hz.1 (hy hz'))
  by_contra hp
  have hpd : p ∉ D := fun e => hp e.1
  have hxd : x ∉ D := fun e => e.2 ha
  have ht := h D (hk.diff ho) hd hpd hxd
  have hi : connectedComponentIn Dᶜ p ⊆ A ∪ (closure A)ᶜ := by
    intro z hz
    have hz' : z ∉ D := connectedComponentIn_subset _ _ hz
    exact or_iff_not_imp_left.mpr fun he h' => hz' ⟨h',he⟩
  have hl := IsPreconnected.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hi
    ⟨x,ht,ha⟩ isPreconnected_connectedComponentIn
  exact hp (subset_closure (hl (mem_connectedComponentIn hpd)))

def Arm (x : ℂ) (N P K : Set ℂ) :=
  IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ K ⊆ N ∧ (K ∩ P).Nonempty

lemma Tracks.arm (h : Tracks (C ∩ U) x p) (hx : x ∈ C ∩ U) (hu : IsCompact U)
    (hn : IsOpen N) (hs : C ∩ U ⊆ N) {r : ℝ} (hr : 0 < r) :
    ∃ L, Arm x N (closedBall p r) L := by
  obtain ⟨D,hD,hD',_⟩ := exists_compact_between hu isOpen_univ (subset_univ U)
  have ho := hn.inter (isOpen_interior (s := D))
  have he := h.approach hx ho (subset_inter hs (inter_subset_right.trans hD'))
    (hD.isBounded.subset (inter_subset_right.trans interior_subset))
  obtain ⟨z,hz,ht⟩ := mem_closure_iff.mp he _ isOpen_ball (mem_ball_self hr)
  obtain ⟨L,hk,hp,hx',hs',hz'⟩ := component_links ho _ ht
  exact ⟨L,hk,hp,hx',hs'.trans inter_subset_left,z,hz',ball_subset_closedBall hz⟩

lemma fiber_exits (hc : IsPreconnected C) (hu : IsOpen U) (hk : IsCompact (closure U))
    (hx : x ∈ C ∩ U) (hm : ¬ C ⊆ closure U) :
    ¬ fiber (C ∩ closure U) x ⊆ U := by
  let Z := C ∩ closure U
  have hx' : x ∈ Z := ⟨hx.1,subset_closure hx.2⟩
  have hz : IsCompact (closure Z) := hk.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_right isClosed_closure)
  intro hs
  obtain ⟨Q,hxQ,hQ⟩ := Fiber.around hz hx' hu hs
  obtain ⟨O,ho,he⟩ := Q.relOpen
  have hsub : C ∩ closure Q.carrier ⊆ O ∩ U := by
    intro z h
    have hu' := hQ h.2
    have hzQ := Q.relClosed ⟨h.2,h.1,subset_closure hu'⟩
    exact ⟨(show z ∈ Z ∩ O from he.symm ▸ hzQ).2,hu'⟩
  have hcov : C ⊆ (O ∩ U) ∪ (closure Q.carrier)ᶜ :=
    fun _ h => or_iff_not_imp_right.mpr fun e => hsub ⟨h,not_not.mp e⟩
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hm
  have hyq : y ∉ closure Q.carrier := fun h => hy' (subset_closure (hQ h))
  obtain ⟨z,hz,⟨hzo,hzu⟩,hz'⟩ := hc _ _ (ho.inter hu) isClosed_closure.isOpen_compl hcov
    ⟨x,hx.1,hsub ⟨hx.1,subset_closure hxQ⟩⟩ ⟨y,hy,hyq⟩
  exact hz' (subset_closure (he ▸ (show z ∈ Z ∩ O from ⟨⟨hz,subset_closure hzu⟩,hzo⟩)))

lemma marked_fiber {S : Set ℂ} {d : ℕ → ℂ}
    (hs : IsClosed S) (hc : C ⊆ S) (hp : IsPreconnected C)
    (hu : IsOpen U) (hk : IsCompact (closure U))
    (hx : x ∈ C ∩ U) (hm : ¬ C ⊆ closure U)
    (hw : closure U ⊆ W) (hd : Pierces (S ∩ W) (range d)) :
    ∃ i, d i ∈ closure C ∩ closure U ∧ d i ≠ x ∧ Tracks (C ∩ closure U) x (d i) := by
  let Y := C ∩ closure U
  have hx' : x ∈ Y := ⟨hx.1,subset_closure hx.2⟩
  have hY : IsCompact (closure Y) :=
    hk.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right isClosed_closure)
  let F := fiber Y x
  have hF : F ⊆ closure C ∩ closure U := (Fiber.sub hx').trans
    (subset_inter (closure_mono inter_subset_left)
      (closure_minimal inter_subset_right isClosed_closure))
  have ht : F ⊆ S ∩ W := hF.trans (inter_subset_inter (closure_minimal hc hs) hw)
  obtain ⟨z,hz,hzu⟩ := not_subset.mp (fiber_exits hp hu hk hx hm)
  have hz' : z ≠ x := fun e => hzu (e.symm ▸ hx.2)
  let r := dist x z / 2
  have h : 0 < dist x z := dist_pos.mpr (Ne.symm hz')
  have hr : 0 < r := half_pos h
  have hr' : r < dist x z := half_lt_self h
  have hzb := mem_ball_self (x := z) hr
  obtain ⟨w,⟨L,hL,hpL,hzl,hsub,hw'⟩,hw''⟩ := Links.first
    (isClosed_closedBall (x := z) (ε := r)) isOpen_ball.isClosed_compl (Fiber.compact hx' hY)
    (fun _ _ => or_iff_not_imp_right.mpr fun e => ball_subset_closedBall (not_not.mp e))
    (Fiber.connected hY hx').isPreconnected ⟨hz,not_not.mpr hzb⟩
    ⟨x,Fiber.self Y x,fun he => hr'.not_ge (mem_ball.mp he).le⟩
  have hn : ¬ Disjoint L (range d) := by
    intro hd'
    have he := hd L ((hsub.trans inter_subset_left).trans ht) hL hpL hd' hzl hw'
    exact hw'' (he ▸ hzb)
  obtain ⟨_,hy,i,rfl⟩ := not_disjoint_iff.mp hn
  exact ⟨i,hF (hsub hy).1,fun he => hr'.not_ge (mem_closedBall.mp (he ▸ (hsub hy).2)),
    fiber_tracks hx' (hsub hy).1⟩

def Reaches (A B : Set ℂ) (q p : ℂ) (D L : Set ℂ) : Prop :=
  (L ∩ D).Nonempty ∧ ∃ x ∈ L ∩ A, Tracks (L ∩ A) x q ∧ Tracks (L ∩ B) x p

/-- The two marks come from different scales. All the tests for a fixed pair
can be used with an arbitrary further open constraint on the far end. -/
lemma find_marks {S : Set ℂ} {P : Set (Set ℂ)}
    (hs : IsClosed S) (hc : C ⊆ S) (hp : IsPreconnected C)
    (hn : ¬ C.Subsingleton) (hi : Imitated pairRule S C P) :
    ∃ (A B D : Set ℂ) (p q y : ℂ),
      IsCompact A ∧ IsCompact B ∧ IsCompact D ∧ IsPreconnected D ∧ A ⊆ B ∧ Disjoint B D ∧
      q ∈ closure C ∩ A ∧ p ∈ closure C ∩ B ∧ p ∉ A ∧ y ∈ C ∧
      ∀ F : Set ℂ, IsClosed F → y ∉ F → ∃ L ∈ P, Reaches A B q p D L ∧ ¬ L ⊆ F := by
  obtain ⟨x,hx,y,hy,hxy⟩ := not_subsingleton_iff.mp hn
  obtain ⟨j,hxj,hj,hjy⟩ := compact_cell (isOpen_compl_singleton (x := y))
    (show x ∈ ({y} : Set ℂ)ᶜ from hxy)
  let B := closure (cell j)
  have hy' : y ∉ B := fun e => hjy e (mem_singleton _)
  have hmiss : ¬ C ⊆ B := fun e => hy' (e hy)
  obtain ⟨d,hd,h⟩ := hi B isClosed_closure hmiss
  obtain ⟨n,hpB,hpx,htp⟩ :=
    marked_fiber hs hc hp (cell_open j) hj ⟨hx,hxj⟩ hmiss Subset.rfl hd
  obtain ⟨i,hxi,hi',hij⟩ := compact_cell ((cell_open j).inter (isOpen_compl_singleton (x := d n)))
    (show x ∈ cell j ∩ ({d n} : Set ℂ)ᶜ from ⟨hxj,Ne.symm hpx⟩)
  let A := closure (cell i)
  have hab : A ⊆ B := (hij.trans inter_subset_left).trans subset_closure
  obtain ⟨m,hqA,_,htq⟩ := marked_fiber hs hc hp (cell_open i) hi' ⟨hx,hxi⟩
    (fun e => hmiss (e.trans hab)) hab hd
  obtain ⟨r,hr,hr'⟩ := Triple.far hy' hj.isClosed
  refine ⟨A,B,closedBall y r,d n,d m,y,hi',hj,isCompact_closedBall _ _,
    (convex_closedBall _ _).isPreconnected,hab,hr'.symm,hqA,hpB,
    fun e => (hij e).2 (mem_singleton _),hy,?_⟩
  intro F hF hyF
  obtain ⟨u,hu,hu'⟩ := refine_cell (isOpen_ball.sdiff hF)
    (show y ∈ ball y r \ F from ⟨mem_ball_self hr,hyF⟩)
  obtain ⟨L,hL,⟨z,hz,hzu⟩,hh⟩ := h (⟨i,hi'⟩,⟨j,hj⟩,m,n,u)
    ⟨⟨y,subset_closure hy,hu⟩,x,⟨hx,subset_closure hxi⟩,htq,htp⟩
  obtain ⟨w,hwu,hwL⟩ := mem_closure_iff.mp hz _ (cell_open u) hzu
  exact ⟨L,hL,⟨⟨w,hwL,ball_subset_closedBall (hu' hwu).1⟩,hh⟩,
    fun e => (hu' hwu).2 (e hwL)⟩

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
