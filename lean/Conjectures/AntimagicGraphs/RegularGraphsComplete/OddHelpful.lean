import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddOpenCover

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (U : Finset V) (W : Set V)

def Trail.End (t : Trail G) (v : V) : Prop := v=t.first ∨ v=t.last

theorem oriented_end (t : Trail G) (v : V) (h : t.End G v) :
    ∃ x, ∃ p : G.Walk x v, p.IsTrail ∧ ¬p.Nil ∧ p.edges.Perm (t.edges G) := by
  rcases h with rfl | rfl
  · exact ⟨t.last,t.p.reverse,t.isTrail.reverse _,by
      simpa [Walk.not_nil_iff_lt_length] using t.notNil,
      by simpa only [Trail.edges,Walk.edges_reverse] using List.reverse_perm _⟩
  · exact ⟨t.first,t.p,t.isTrail,t.notNil,List.Perm.refl _⟩

theorem oriented_start (t : Trail G) (v : V) (h : t.End G v) :
    ∃ x, ∃ p : G.Walk v x, p.IsTrail ∧ ¬p.Nil ∧ p.edges.Perm (t.edges G) := by
  rcases h with rfl | rfl
  · exact ⟨t.last,t.p,t.isTrail,t.notNil,List.Perm.refl _⟩
  · exact ⟨t.first,t.p.reverse,t.isTrail.reverse _,by
      simpa [Walk.not_nil_iff_lt_length] using t.notNil,
      by simpa only [Trail.edges,Walk.edges_reverse] using List.reverse_perm _⟩

theorem Cover.merge (C : Cover G U W) {s t : Trail G} (hs : s∈C.trails) (ht : t∈C.trails)
    (hne : s≠t) {v : V} (hvs : s.End G v) (hvt : t.End G v) :
    ∃ B : Cover G U W, B.trails.length < C.trails.length := by
  classical
  have hm : t ∈ C.trails.erase s := (List.mem_erase_of_ne hne.symm).mpr ht
  let L := (C.trails.erase s).erase t
  have hT : C.trails.Perm (s::t::L) :=
    (List.perm_cons_erase hs).trans ((List.perm_cons_erase hm).cons s)
  have hE : (bag G C.trails).Perm (s.edges G ++ (t.edges G ++ bag G L)) :=
    hT.flatMap_right (Trail.edges G)
  have hd : (s.edges G).Disjoint (t.edges G) := by
    have hn := hE.nodup_iff.mp (Cover.trails_nodup G U W C)
    have hh := (List.nodup_append'.mp hn).2.2
    exact fun a ha hb => hh ha (List.mem_append.mpr (Or.inl hb))
  obtain ⟨u,p,hp,hnp,hep⟩ := oriented_end G s v hvs
  obtain ⟨w,q,hq,hnq,heq⟩ := oriented_start G t v hvt
  have hpq : p.edges.Disjoint q.edges :=
    fun _ ha hb => hd (hep.mem_iff.mp ha) (heq.mem_iff.mp hb)
  let j : Trail G := ⟨u,w,p.append q,(Walk.isTrail_append ..).mpr ⟨hp,hq,hpq⟩,by
    simp only [Walk.not_nil_iff_lt_length,Walk.length_append] at hnp ⊢
    omega⟩
  have ej : (j.edges G).Perm (s.edges G++t.edges G) := by
    simp only [j,Trail.edges,Walk.edges_append]
    exact hep.append heq
  refine ⟨⟨C.reserved,j::L,?_⟩,?_⟩
  · have hh : (bag G (j::L)).Perm (bag G C.trails) := by
      change (j.edges G ++ bag G L).Perm (bag G C.trails)
      simpa only [List.append_assoc] using (ej.append_right (bag G L)).trans
        (by simpa only [List.append_assoc] using hE.symm)
    exact (hh.append_left _).trans C.perm
  · have hL := hT.length_eq
    change (j::L).length < C.trails.length
    simp only [List.length_cons] at hL ⊢
    omega

theorem Cover.collection_nodup (C : Cover G U W) : C.trails.Nodup := by
  have hn := Cover.trails_nodup G U W C
  generalize he : C.trails = T at hn ⊢
  clear he C
  induction T with
  | nil => simp
  | cons t T ih =>
    change (t.edges G ++ bag G T).Nodup at hn
    obtain ⟨_,hT,hD⟩ := List.nodup_append'.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hT⟩
    intro ht
    have he : (t.edges G).length ≠ 0 := by
      rw [Trail.edges,Walk.length_edges]
      exact Nat.ne_of_gt (Walk.not_nil_iff_lt_length.mp t.notNil)
    obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero he)
    exact hD he (List.mem_flatMap.mpr ⟨t,ht,he⟩)

theorem every_edge_partition (hd : Disjoint (U : Set V) W)
    (h : ∀ u ∈ U, ∃ v ∈ W, G.Adj u v)
    (hB : ∀ {u v}, G.Adj u v → (u∈U ∧ v∈W) ∨ (v∈U ∧ u∈W)) :
    ∃ C : Cover G U W, C.trails.Nodup ∧
      (∀ t ∈ C.trails, t.first ≠ t.last) ∧
      (∀ s ∈ C.trails, ∀ t ∈ C.trails, ∀ v, s.End G v → t.End G v → s=t) := by
  obtain ⟨C,hC⟩ := minimal_cover G U W hd h
  refine ⟨C,Cover.collection_nodup G U W C, ?_,?_⟩
  · intro t ht hc
    obtain ⟨D,hD,hlt⟩ := Cover.open_closed G U W C hd hB ht hc
    exact hlt.not_ge ((hC D).2 hD.symm)
  · intro s hs t ht v hvs hvt
    by_contra hne
    obtain ⟨D,hD⟩ := Cover.merge G U W C hs ht hne hvs hvt
    exact hD.not_ge (hC D).1

end AntimagicResearch.RegularOdd
