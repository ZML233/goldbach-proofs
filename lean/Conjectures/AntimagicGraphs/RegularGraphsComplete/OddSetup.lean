import Conjectures.AntimagicGraphs.RegularGraphsComplete.RestRanks
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddHelpful
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddCoverBridge

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset AntimagicResearch.Regular AntimagicResearch.Regular.LayerParents

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (root : V)

abbrev DepthCover (i : ℕ) :=
  Cover (cross G root i) (layer G root (i+1)) (↑(layer G root i) : Set V)

theorem depth_disjoint (i : ℕ) :
    Disjoint (↑(layer G root (i+1)) : Set V) (↑(layer G root i) : Set V) :=
  layer_disjoint G root (by omega)

theorem depth_bipart (i : ℕ) {u v : V} (h : (cross G root i).Adj u v) :
    (u ∈ layer G root (i+1) ∧ v ∈ layer G root i) ∨
      (v ∈ layer G root (i+1) ∧ u ∈ layer G root i) := by
  rcases cross_bipart G root i h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩

theorem depth_covers (hC : G.Connected) :
    ∃ C : ∀ i, DepthCover G root i,
      (∀ i,(C i).trails.Nodup) ∧
      (∀ i t, t ∈ (C i).trails → t.first ≠ t.last) ∧
      (∀ i t, t ∈ (C i).trails → ∀ u ∈ (C i).trails, ∀ v, t.End (cross G root i) v →
        u.End (cross G root i) v → t=u) := by
  choose C hND hO hU using fun i => every_edge_partition (cross G root i)
    (layer G root (i+1)) (↑(layer G root i)) (depth_disjoint G root i)
    (cross_parent G root hC i) (depth_bipart G root i)
  refine ⟨C,hND,hO,?_⟩
  exact fun i t ht u hu v => hU i t ht u hu v

theorem choose_parents_for_cover (hC : G.Connected) (C : ∀ i, DepthCover G root i) :
    ∃ P : LayerParents G root, ∀ i (u : layer G root (i+1)), P.up u.val=((C i).reserved u).val := by
  let p (i : ℕ) (u : layer G root (i+1)) :=
    let v := (C i).reserved u
    (⟨v.val,(mem_layer G root).mp v.prop.1,((cross_adj G root i).mp v.prop.2).1⟩ :
      {v : V // level G root v=i ∧ G.Adj u.val v})
  exact LayerParents.exists_with_parents hC p

theorem cover_rest_eq {P : LayerParents G root} (C : ∀ i, DepthCover G root i)
    (up : ∀ i (u : layer G root (i+1)), P.up u.val=((C i).reserved u).val) (i : ℕ) :
    trailSet (C i).trails = (↑(P.restEdges i) : Set (Sym2 V)) := by
  have parent_iff {e : Sym2 V} (he : e∈(cross G root i).edgeSet) :
      e∈resList (cross G root i) (layer G root (i+1)) (↑(layer G root i)) (C i).reserved ↔
        P.Marked e := by
    rw [(C i).mem_reserved]
    constructor
    · rintro ⟨v,he'⟩
      have h : level G root v.val=i+1 := (mem_layer G root).mp v.prop
      have hv : v.val ≠ root := by intro q; rw [q,level_root] at h; omega
      exact ⟨v.val,hv,by rwa [up i v]⟩
    · rintro ⟨v,hv,he'⟩
      have top := topLayer_cross G root i he
      have heq : e=(P.selected v hv).val := he'
      rw [heq,P.selected_top] at top
      let w : layer G root (i+1) := ⟨v,(mem_layer G root).mpr top⟩
      exact ⟨w,he'.trans (congrArg (fun y => s(v,y)) (up i w))⟩
  ext e
  change e∈bag (cross G root i) (C i).trails ↔ e∈P.restEdges i
  rw [(C i).mem_bag,P.mem_restEdges]
  constructor
  · intro h
    exact ⟨mem_edgeFinset.mp h.1,fun hmark => h.2 ((parent_iff (mem_edgeFinset.mp h.1)).mpr hmark)⟩
  · intro h
    exact ⟨mem_edgeFinset.mpr h.1,fun hmark => h.2 ((parent_iff h.1).mp hmark)⟩

theorem prepare_layer_rank (hC : G.Connected) (P : LayerParents G root)
    (i : ℕ) (hi : i+1 ≤ Fintype.card V) (C : DepthCover G root i)
    (hRest : trailSet C.trails = (↑(P.restEdges i) : Set (Sym2 V))) :
    ∃ (f : Sym2 V → ℕ)
      (r : Fiber (stage G root hC P.tag) (restKey (V:=V) i) ≃
       Fin (blockSize (stage G root hC P.tag) (restKey (V:=V) i))),
      (∀ e, blockFirst (stage G root hC P.tag) (restKey (V:=V) i)+(r e).val=f e.val.val) ∧
      ∀ t ∈ C.trails, WalkGood (↑(layer G root (i+1)) : Set V) t.p f
        (blockFirst (stage G root hC P.tag) (restKey (V:=V) i) +
          blockLast (stage G root hC P.tag) (restKey (V:=V) i)) := by
  let owner := stage G root hC P.tag
  let k := restKey (V:=V) i
  let s := blockFirst owner k
  let l := edgePrefix (blockSize owner) k+blockSize owner k
  have hFin : (bag (cross G root i) C.trails).toFinset = P.restEdges i := by
    ext a
    rw [List.mem_toFinset]
    exact Set.ext_iff.mp hRest a
  have hLen : (bag (cross G root i) C.trails).length = blockSize owner k := by
    rw [← C.subtype_bag_card,hFin,P.size_rest hC i hi]
  have hs : 1 ≤ s := by dsimp [s,blockFirst]; omega
  obtain ⟨f,hf,hg⟩ := C.batch (depth_disjoint G root i) (depth_bipart G root i) s l hs (by
    rw [hLen]
    dsimp [s,l,blockFirst]
    omega)
  have hMap : Set.BijOn f (↑(P.restEdges i) : Set (Sym2 V)) (Set.Icc s l) := hRest ▸ hf
  obtain ⟨r,hr⟩ := P.rank_on_rest hC i hi f hMap
  refine ⟨f,r,hr,?_⟩
  intro t ht
  have hPos : 0 < (bag (cross G root i) C.trails).length := by
    have htLen : 0 < (t.edges (cross G root i)).length := by
      change 0 < t.p.edges.length
      rw [Walk.length_edges]
      exact Walk.not_nil_iff_lt_length.mp t.notNil
    obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp htLen
    exact List.length_pos_iff_exists_mem.mpr ⟨e,List.mem_flatMap.mpr ⟨t,ht,he⟩⟩
  have hMax : blockLast owner k = l := by
    have H : 0 < blockSize owner k := hLen ▸ hPos
    simp only [blockLast,l,max_eq_right (by omega : 1 ≤ blockSize owner k)]
  change WalkGood _ t.p f (s+blockLast owner k)
  exact hMax.symm ▸ hg t ht

end AntimagicResearch.RegularOdd
