import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenAdjacentGeometry
import Conjectures.AntimagicGraphs.RegularGraphsComplete.FreeLinks

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (root : V)

abbrev Near (i : ℕ) := layer G root i
abbrev Far (i : ℕ) := layer G root (i+1)

def layerRelation (i : ℕ) (u : Near G root i) (v : Far G root i) : Prop := G.Adj u.val v.val

instance (i : ℕ) : DecidableRel (layerRelation G root i) :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.val v.val))

theorem layerRelation_right_bound (i : ℕ) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (v : Far G root i) : load (layerRelation G root i) univ v ≤ d := by
  let e : Near G root i ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let A : Finset (Near G root i) := univ.filter (fun u => layerRelation G root i u v)
  have H : A.map e ⊆ G.neighborFinset v.val := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    have hh : G.Adj u.val v.val := (mem_filter.mp hu).2
    rw [mem_neighborFinset]
    exact hh.symm
  have h := card_le_card H
  rw [card_map,G.card_neighborFinset_eq_degree,hg v.val] at h
  exact h

theorem layerRelation_left_card (i : ℕ) (u : Near G root i) :
    (leftNeighbors (layerRelation G root i) u).card = (cross G root i).degree u.val := by
  let e : Far G root i ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have E : (leftNeighbors (layerRelation G root i) u).map e =
      (cross G root i).neighborFinset u.val := by
    ext v
    rw [mem_map,mem_neighborFinset]
    have ul := (mem_layer G root).mp u.prop
    constructor
    · rintro ⟨w,hw,rfl⟩
      have h : G.Adj u.val w.val := (mem_filter.mp hw).2
      exact (cross_adj G root i).mpr ⟨h,Or.inl ⟨ul,(mem_layer G root).mp w.prop⟩⟩
    · intro h
      obtain ⟨hAdj,hlevels⟩ := (cross_adj G root i).mp h
      have hLev : level G root v=i+1 := by
        rcases hlevels with ⟨_,h'⟩|⟨_,h'⟩
        · exact h'
        · omega
      exact ⟨⟨v,(mem_layer G root).mpr hLev⟩,mem_filter.mpr ⟨mem_univ _,hAdj⟩,rfl⟩
  rw [← (cross G root i).card_neighborFinset_eq_degree u.val,← E,card_map]

structure Slice (i k : ℕ) where
  centers : Finset (Full (layerRelation G root i) (2*k+1))
  sigma : Far G root i → Near G root i
  links : SliceLinks (layerRelation G root i) (fullCenterIncl (layerRelation G root i) centers)
  sigma_adj : ∀ y, layerRelation G root i (sigma y) y
  avoids_center : ∀ c : centers, ∀ y, layerRelation G root i c.val.val y → sigma y ≠ c.val.val
  covers : ∀ x, (leftNeighbors (layerRelation G root i) x).card=2*k+1 →
      (∃ c : centers,c.val.val=x) ∨ ∃ y,sigma y=x
  free_bound : ∀ u, links.Bad sigma k u → k ≤ (links.freeBad sigma k).card

theorem exists_slice (i k : ℕ) (hk : 0 < k) (hC : G.Connected) (hg : G.IsRegularOfDegree (2*k+2)) :
    Nonempty (Slice G root i k) := by
  have hp (v : Far G root i) : ∃ u : Near G root i, layerRelation G root i u v := by
    obtain ⟨u,hu,h⟩ := cross_parent G root hC i v.val v.prop
    exact ⟨⟨u,hu⟩,((cross_adj G root i).mp h).1.symm⟩
  obtain ⟨A,σ,F,hσ,hcenter,hfull,hfree⟩ :=
    exists_even_slice (layerRelation G root i) k hk (layerRelation_right_bound G root i hg) hp
  exact ⟨⟨A,σ,F,hσ,hcenter,hfull,hfree⟩⟩

namespace Slice
variable {G root} {i k : ℕ} (Q : Slice G root i k)

abbrev center (a : Q.centers) : Near G root i := a.val.val
abbrev endVertex (a : Q.centers × Bool) : Far G root i := Q.links.endpoint a

def rawLink (a : Q.centers × Bool) : Sym2 V :=
  s((Q.center a.1).val,(Q.endVertex a).val)

theorem rawLink_cross (a : Q.centers × Bool) : Q.rawLink a ∈ (cross G root i).edgeSet :=
  (cross_adj G root i).mpr ⟨Q.links.valid a,Or.inl
    ⟨(mem_layer G root).mp (Q.center a.1).prop,(mem_layer G root).mp (Q.endVertex a).prop⟩⟩

theorem rawLink_injective : Function.Injective Q.rawLink := by
  intro a b h
  change s((Q.center a.1).val,(Q.endVertex a).val) =
    s((Q.center b.1).val,(Q.endVertex b).val) at h
  rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,_⟩
  · exact Q.links.endpoint.injective (Subtype.ext h)
  · have H := (mem_layer G root).mp (Q.center a.1).prop
    have H' := (mem_layer G root).mp (Q.endVertex b).prop
    rw [h] at H
    omega

end Slice

structure Context (k : ℕ) where
  slices : ∀ i, Slice G root i k
  scheme : Scheme G root
  parent_agrees : ∀ (i : ℕ) (v : Far G root i), scheme.up v.val=((slices i).sigma v).val
  links_eq : scheme.links = {e | ∃ (i : ℕ) (a : (slices i).centers × Bool), e=(slices i).rawLink a}

theorem exists_context (k : ℕ) (hk : 0 < k) (hC : G.Connected) (hg : G.IsRegularOfDegree (2*k+2)) :
    Nonempty (Context G root k) := by
  classical
  let L (i : ℕ) := Classical.choice (exists_slice G root i k hk hC hg)
  let A (i : ℕ) (v : Far G root i) : {u : V // level G root u=i ∧ G.Adj v.val u} :=
    ⟨((L i).sigma v).val,(mem_layer G root).mp ((L i).sigma v).prop,((L i).sigma_adj v).symm⟩
  obtain ⟨P,hP⟩ := LayerParents.exists_with_parents hC A
  exact ⟨⟨L,⟨P,{e | ∃ (i : ℕ) (a : (L i).centers × Bool), e=(L i).rawLink a}⟩,hP,rfl⟩⟩

namespace Context
variable {G root} {k : ℕ} (D : Context G root k)

theorem proper : D.scheme.Proper := by
  refine ⟨?_,?_⟩
  · intro e he hm
    rw [D.links_eq] at he
    obtain ⟨i,a,hr⟩ := he
    obtain ⟨v,hv,hraw⟩ := hm
    have hd := topLayer_cross G root i ((D.slices i).rawLink_cross a)
    have ht : topLayer G root e=level G root v := by
      rw [hraw]
      exact D.scheme.selected_top v hv
    rw [hr] at ht
    have hLv : level G root v=i+1 := ht.symm.trans hd
    have hp := D.scheme.parents.steps v hv
    rw [hr,Slice.rawLink] at hraw
    rcases Sym2.eq_iff.mp hraw with ⟨h1,h2⟩|⟨h1,h2⟩
    · have H := (mem_layer G root).mp ((D.slices i).center a.1).prop
      rw [h1] at H
      omega
    · let u : Far G root i := (D.slices i).endVertex a
      have H := D.parent_agrees i u
      change ((D.slices i).center a.1).val = D.scheme.up v at h1
      change u.val=v at h2
      have E : (D.slices i).sigma u = (D.slices i).center a.1 :=
        Subtype.ext (H.symm.trans ((congrArg D.scheme.up h2).trans h1.symm))
      exact (D.slices i).avoids_center a.1 u ((D.slices i).links.valid a) E
  · intro e he
    rw [D.links_eq] at he
    obtain ⟨i,a,rfl⟩ := he
    exact ⟨i,(D.slices i).rawLink_cross a⟩

theorem mem_link_iff (i : ℕ) {e : Sym2 V} :
    e∈D.scheme.linkEdges i ↔ ∃ a : (D.slices i).centers × Bool, e=(D.slices i).rawLink a := by
  rw [D.scheme.mem_linkEdges,D.links_eq]
  constructor
  · rintro ⟨he,j,a,rfl⟩
    have ht := topLayer_cross G root i he
    have h := topLayer_cross G root j ((D.slices j).rawLink_cross a)
    have H : j=i := by omega
    subst j
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(D.slices i).rawLink_cross a,i,a,rfl⟩

noncomputable def rawLinkEquiv (i : ℕ) : ((D.slices i).centers × Bool) ≃ (D.scheme.linkEdges i : Type) :=
  Equiv.ofBijective (fun a => ⟨(D.slices i).rawLink a,(D.mem_link_iff i).mpr ⟨a,rfl⟩⟩)
    ⟨fun _ _ h => (D.slices i).rawLink_injective (congrArg Subtype.val h),fun a => by
      obtain ⟨u,hu⟩ := (D.mem_link_iff i).mp a.prop
      exact ⟨u,Subtype.ext hu.symm⟩⟩

end Context
end
end AntimagicResearch.RegularEven
