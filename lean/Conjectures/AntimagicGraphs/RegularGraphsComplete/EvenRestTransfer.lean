import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenNearCover
import Conjectures.AntimagicGraphs.RegularGraphsComplete.SliceDegrees

namespace AntimagicResearch.RegularEven.Context

open Finset SimpleGraph AntimagicResearch.Regular

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem layer_disjoint (i : ℕ) :
    Disjoint ((layer G root i : Finset V) : Set V) ((layer G root (i+1) : Finset V) : Set V) := by
  apply Set.disjoint_left.mpr
  intro v hn hf
  have h₁ := (mem_layer G root).mp hn
  have h₂ := (mem_layer G root).mp hf
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem cross_of_near_far {i : ℕ} (u : Near G root i) (v : Far G root i)
    (h : layerRelation G root i u v) : s(u.val,v.val)∈(cross G root i).edgeSet :=
  (cross_adj G root i).mpr
    ⟨h,Or.inl ⟨(mem_layer G root).mp u.prop,(mem_layer G root).mp v.prop⟩⟩

theorem marked_near_far {i : ℕ} (u : Near G root i) (v : Far G root i)
    (h : layerRelation G root i u v) :
    D.scheme.Marked s(u.val,v.val) ↔ (D.slices i).sigma v=u := by
  have hu := (mem_layer G root).mp u.prop
  have hv := (mem_layer G root).mp v.prop
  constructor
  · rintro ⟨w,hw,he⟩
    have htop := topLayer_cross G root i (cross_of_near_far u v h)
    rw [he] at htop
    change topLayer G root (D.scheme.selected w hw).val = i+1 at htop
    rw [D.scheme.selected_top w hw] at htop
    change s(u.val,v.val)=s(w,D.scheme.up w) at he
    rcases Sym2.eq_iff.mp he with ⟨hw',hu'⟩|⟨hu',hw'⟩
    · rw [←hw',hu] at htop
      omega
    · refine Subtype.ext ?_
      exact (D.parent_agrees i v).symm.trans ((congrArg D.scheme.up hw').trans hu'.symm)
  · intro he
    have hv' : v.val≠root := by
      intro h
      rw [h,level_root] at hv
      omega
    refine ⟨v.val,hv',?_⟩
    have h' := D.parent_agrees i v
    rw [he] at h'
    change s(u.val,v.val)=s(v.val,D.scheme.up v.val)
    rw [h',Sym2.eq_swap]

theorem link_near_far {i : ℕ} (u : Near G root i) (v : Far G root i)
    (h : layerRelation G root i u v) :
    s(u.val,v.val)∈D.scheme.links ↔ (D.slices i).links.LinkAt u v := by
  have hu := (mem_layer G root).mp u.prop
  have hv := (mem_layer G root).mp v.prop
  constructor
  · intro hh
    obtain ⟨a,he⟩ := (D.mem_link_iff i).mp
      (D.scheme.mem_linkEdges.mpr ⟨cross_of_near_far u v h,hh⟩)
    change s(u.val,v.val)=s(((D.slices i).center a.1).val,((D.slices i).endVertex a).val) at he
    rcases Sym2.eq_iff.mp he with ⟨hu',hv'⟩|⟨hu',hv'⟩
    · exact ⟨a,Subtype.ext hu'.symm,Subtype.ext hv'.symm⟩
    · have ht := (mem_layer G root).mp ((D.slices i).endVertex a).prop
      rw [←hu',hu] at ht
      omega
  · rintro ⟨a,hu',hv'⟩
    have he : s(u.val,v.val)=(D.slices i).rawLink a := by
      change s(u.val,v.val)=s(((D.slices i).center a.1).val,((D.slices i).endVertex a).val)
      change (D.slices i).center a.1=u at hu'
      change (D.slices i).endVertex a=v at hv'
      rw [hu',hv']
    exact (D.scheme.mem_linkEdges.mp ((D.mem_link_iff i).mpr ⟨a,he⟩)).2

noncomputable def restGraph (i : ℕ) : SimpleGraph V :=
  fromEdgeSet (D.scheme.evenRestEdges i : Set (Sym2 V))

theorem restAdj_iff (i : ℕ) (u v : V) :
    (D.restGraph i).Adj u v ↔ s(u,v)∈D.scheme.evenRestEdges i := by
  rw [restGraph,fromEdgeSet_adj]
  constructor
  · exact And.left
  · intro h
    have hc := (D.scheme.mem_evenRestEdges.mp h).1
    exact ⟨h,(show (cross G root i).Adj u v from hc).ne⟩

theorem restGraph_eq_cross (i : ℕ) :
    D.restGraph i =
      crossGraph (layer_disjoint (G:=G) (root:=root) i)
        ((D.slices i).links.residual (D.slices i).sigma) := by
  let P : Set V := layer G root i
  let Q : Set V := layer G root (i+1)
  have hPQ : Disjoint P Q := layer_disjoint (G:=G) (root:=root) i
  have hh : ∀ {u v}, (D.restGraph i).Adj u v → (u∈P ∧ v∈Q) ∨ (v∈P ∧ u∈Q) := by
    intro u v h
    have hC := (D.scheme.mem_evenRestEdges.mp ((D.restAdj_iff i u v).mp h)).1
    rcases ((cross_adj G root i).mp hC).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨(mem_layer G root).mpr h₁,(mem_layer G root).mpr h₂⟩
    · exact Or.inr ⟨(mem_layer G root).mpr h₁,(mem_layer G root).mpr h₂⟩
  rw [eq_crossGraph hPQ (D.restGraph i) hh]
  congr 1
  funext u v
  apply propext
  rw [D.restAdj_iff,D.scheme.mem_evenRestEdges]
  constructor
  · rintro ⟨hC,hM,hL⟩
    have h : layerRelation G root i u v := ((cross_adj G root i).mp hC).1
    exact ⟨h,fun he=>hM ((D.marked_near_far u v h).mpr he),
      fun he=>hL ((D.link_near_far u v h).mpr he)⟩
  · rintro ⟨h,hM,hL⟩
    exact ⟨cross_of_near_far u v h,fun he=>hM ((D.marked_near_far u v h).mp he),
      fun he=>hL ((D.link_near_far u v h).mp he)⟩

theorem rest_reachable (i : ℕ) (u v : Near G root i ⊕ Far G root i) :
    (((D.slices i).links.graph (D.slices i).sigma).Reachable u v) ↔
      (D.restGraph i).Reachable (sideChart (layer_disjoint (G:=G) (root:=root) i) u)
        (sideChart (layer_disjoint (G:=G) (root:=root) i) v) := by
  rw [D.restGraph_eq_cross]
  exact cross_reachable ..

theorem rest_ncard (i : ℕ) (u : Near G root i ⊕ Far G root i) :
    ((D.restGraph i).neighborSet (sideChart (layer_disjoint (G:=G) (root:=root) i) u)).ncard =
      (D.slices i).links.degreeAt (D.slices i).sigma u := by
  classical
  rw [D.restGraph_eq_cross]
  refine (cross_ncard _ _ u).symm.trans ?_
  rw [SimpleGraph.ncard_neighborSet]
  rfl

theorem rest_edgeSet (i : ℕ) : (D.restGraph i).edgeSet = D.scheme.evenRestEdges i := by
  ext e
  induction e using Sym2.ind with
  | _ u v => exact D.restAdj_iff i u v

noncomputable def restDegree (i : ℕ) (u : V) : ℕ :=
  ((D.restGraph i).neighborSet u).ncard

theorem rest_degree_eq_trailInc (i : ℕ) (u : V) :
    D.restDegree i u = (D.scheme.trailInc i u).card := by
  classical
  unfold restDegree
  rw [SimpleGraph.ncard_neighborSet,←SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp only [mem_incidenceFinset,Scheme.trailInc, mem_inter]
  constructor
  · rintro ⟨he,hu⟩
    have hm : e∈D.scheme.evenRestEdges i := by
      rw [D.rest_edgeSet] at he
      exact he
    have hcross := (D.scheme.mem_evenRestEdges.mp hm).1
    exact ⟨⟨Scheme.cross_to_edgeSet i hcross,hu⟩,hm⟩
  · rintro ⟨⟨_,hu⟩,he⟩
    exact ⟨(D.rest_edgeSet i).symm ▸ he,hu⟩

theorem rest_zero (hG : G.Connected) : D.restGraph 0 = ⊥ := by
  ext u v
  rw [D.restAdj_iff]
  constructor
  · intro he
    have h := D.scheme.mem_evenRestEdges.mp he
    obtain ⟨ha,hc⟩ := (cross_adj G root 0).mp h.1
    have H (x y : V) (hx : level G root x=0) (hy : level G root y=0+1) (hxy : G.Adj x y) :
        D.scheme.Marked s(x,y) := by
      let a : Near G root 0 := ⟨x,(mem_layer G root).mpr hx⟩
      let b : Far G root 0 := ⟨y,(mem_layer G root).mpr hy⟩
      refine (D.marked_near_far a b hxy).mpr (Subtype.ext ?_)
      have h₁ : x=root := (level_zero_iff G root hG x).mp hx
      have h₂ : ((D.slices 0).sigma b).val=root := (level_zero_iff G root hG _).mp
        ((mem_layer G root).mp ((D.slices 0).sigma b).prop)
      exact h₂.trans h₁.symm
    rcases hc with ⟨hu,hv⟩|⟨hv,hu⟩
    · exact False.elim (h.2.1 (H u v hu hv ha))
    · have h' := H v u hv hu ha.symm
      rw [Sym2.eq_swap] at h'
      exact False.elim (h.2.1 h')
  · exact False.elim

theorem rest_near_cap (hg : G.IsRegularOfDegree (2*k+2))
    {i : ℕ} (hi : 0 < i) (u : Near G root i) : D.restDegree i u.val≤2*k := by
  let F := (D.slices i).links
  have ht := D.rest_ncard i (Sum.inl u)
  change D.restDegree i u.val = F.degreeAt (D.slices i).sigma (.inl u) at ht
  rw [ht]
  apply F.left_cap (D.slices i).sigma k ?_ (D.slices i).sigma_adj (D.slices i).avoids_center
    (D.slices i).covers
  intro v
  have hV := (mem_layer G root).mp v.prop
  have hneq : v.val≠root := by
    intro hh
    rw [hh,level_root] at hV
    omega
  let s := (D.scheme.selected v.val hneq).val
  have ss : s∈G.incidenceFinset v.val :=
    mem_incidenceFinset.mpr ⟨(D.scheme.selected v.val hneq).prop,Sym2.mem_mk_left _ _⟩
  have hsub : (cross G root i).incidenceFinset v.val ⊆ (G.incidenceFinset v.val).erase s := by
    intro e he
    have hh := mem_incidenceFinset.mp he
    have ht := topLayer_cross G root i hh.1
    refine mem_erase.mpr ⟨?_,mem_incidenceFinset.mpr ⟨Scheme.cross_to_edgeSet i hh.1,hh.2⟩⟩
    intro he
    rw [he] at ht
    change topLayer G root (D.scheme.selected v.val hneq).val = i+1 at ht
    rw [D.scheme.selected_top,hV] at ht
    omega
  have hc := card_le_card hsub
  rw [card_erase_of_mem ss,SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.card_incidenceFinset_eq_degree,hg v.val,←layerRelation_left_card] at hc
  omega

theorem rest_far_cap (hg : G.IsRegularOfDegree (2*k+2))
    (i : ℕ) (u : Far G root i) :
    D.restDegree i u.val≤2*k+1 ∧
      ((D.slices i).links.Used u → D.restDegree i u.val≤2*k) := by
  classical
  let F := (D.slices i).links
  have ht := D.rest_ncard i (Sum.inr u)
  change D.restDegree i u.val = F.degreeAt (D.slices i).sigma (.inr u) at ht
  rw [ht,F.right_profile (D.slices i).sigma (D.slices i).sigma_adj (D.slices i).avoids_center]
  have hc := layerRelation_right_bound G root i hg u
  by_cases h : F.Used u <;> simp only [h,ite_true,ite_false]
  · omega
  · exact ⟨by omega,fun he=> (h he).elim⟩

theorem rest_far_even_cap (hg : G.IsRegularOfDegree (2*k+2))
    (i : ℕ) (u : Far G root i) (he : Even (D.restDegree i u.val)) :
    D.restDegree i u.val≤2*k := by
  have h := (D.rest_far_cap hg i u).1
  obtain ⟨a,ha⟩ := he
  omega

private theorem rest_side_reachable (i : ℕ) (u : Near G root i ⊕ Far G root i) {v : V}
    (h : (D.restGraph i).Reachable (sideChart (layer_disjoint (G:=G) (root:=root) i) u) v) :
    ∃ z : Near G root i ⊕ Far G root i,
      sideChart (layer_disjoint (G:=G) (root:=root) i) z=v := by
  rw [D.restGraph_eq_cross] at h
  obtain h' := (reachable_iff_reflTransGen ..).mp h
  induction h' with
  | refl => exact ⟨u,rfl⟩
  | tail hprev he ih =>
    obtain ⟨w,hw⟩ := ih ((reachable_iff_reflTransGen ..).mpr hprev)
    exact sideChart_closed _ _ w _ (hw.symm ▸ he)

theorem bad_on_restGraph (i : ℕ) (u : Far G root i) :
    (D.slices i).links.Bad (D.slices i).sigma k u ↔
      (∀ z, (D.restGraph i).Reachable u.val z → D.restDegree i z=2*k) ∧
      (∀ z : Far G root i, (D.restGraph i).Reachable u.val z.val → (D.slices i).links.Used z) := by
  constructor
  · intro h
    constructor
    · intro z hz
      obtain ⟨w,hw⟩ := D.rest_side_reachable i (.inr u) hz
      have hx := (D.rest_reachable i (.inr u) w).mpr (hw.symm ▸ hz)
      exact (hw ▸ D.rest_ncard i w).trans (h.1 w hx)
    · intro z hz
      exact h.2 z ((D.rest_reachable i (.inr u) (.inr z)).mpr hz)
  · intro h
    constructor
    · intro z hz
      refine (D.rest_ncard i z).symm.trans ?_
      exact h.1 _ ((D.rest_reachable i (.inr u) z).mp hz)
    · intro z hz
      exact h.2 z ((D.rest_reachable i (.inr u) (.inr z)).mp hz)

/-- A nonbad closed residual component has a valid exceptional start
for the alternating low/high trail labels. -/
theorem rest_closed_start (hg : G.IsRegularOfDegree (2*k+2))
    (hG : G.Connected) (i : ℕ) (u : Far G root i)
    (hnot : ¬ (D.slices i).links.Bad (D.slices i).sigma k u)
    (he : ∀ z, (D.restGraph i).Reachable u.val z → Even (D.restDegree i z)) :
    ∃ z, (D.restGraph i).Reachable u.val z ∧
      (D.restDegree i z < 2*k ∨ ∃ w : Far G root i, z=w.val ∧ ¬(D.slices i).links.Used w) := by
  classical
  by_contra! h
  apply hnot
  refine (D.bad_on_restGraph i u).mpr ⟨?_,?_⟩
  · intro v hv
    have hlo := (h v hv).1
    refine le_antisymm ?_ hlo
    obtain ⟨w,rfl⟩ := D.rest_side_reachable i (.inr u) hv
    rcases w with w|w
    · change D.restDegree i w.val≤2*k
      by_cases hi : i=0
      · subst i
        simp [restDegree,D.rest_zero hG]
      · exact D.rest_near_cap hg (by omega) w
    · exact D.rest_far_even_cap hg i w (he _ hv)
  · intro v hv
    exact (h v.val hv).2 v rfl

end AntimagicResearch.RegularEven.Context
