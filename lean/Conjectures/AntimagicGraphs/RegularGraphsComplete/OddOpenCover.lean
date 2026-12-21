import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailCover

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (U : Finset V) (W : Set V)

private theorem res_split (r : Reserved G U W) (u : U) :
    (resList G U W r).Perm (resEdge G U W r u ::
      (((univ : Finset U).toList.erase u).map (resEdge G U W r))) := by
  unfold resList
  exact (List.perm_cons_erase (by simp : u ∈ (univ : Finset U).toList)).map _

private theorem map_other (r : Reserved G U W) (u : U)
    (v : {v : V // v∈W ∧ G.Adj u v}) :
    (((univ : Finset U).toList.erase u).map (resEdge G U W (Function.update r u v))) =
    (((univ : Finset U).toList.erase u).map (resEdge G U W r)) := by
  apply List.map_congr_left
  intro w hw
  have hn := ((Finset.nodup_toList (univ : Finset U)).mem_erase_iff.mp hw).1
  simp [resEdge,Function.update_of_ne hn]

private theorem regroup {α : Type*} (a : α) (A B C : List α) :
    ((a::A) ++ (B++C)).Perm ((a::B) ++ (A++C)) := by
  simp only [List.cons_append]
  exact (List.perm_append_comm_assoc A B C).cons a

private theorem Cover.close_swap (C : Cover G U W) {t t' : Trail G}
    (T : List (Trail G)) (ht : C.trails.Perm (t::T))
    (u : U) (v : {v : V // v∈W∧G.Adj u v})
    (he : (s(u.val,v.val)::t'.edges G).Perm
      (s(u.val,(C.reserved u).val)::t.edges G)) :
    ∃ D : Cover G U W, D.trails = t' :: T := by
  classical
  let r := Function.update C.reserved u v
  let L := (((univ : Finset U).toList.erase u).map (resEdge G U W C.reserved))
  have hnew := res_split G U W r u
  rw [map_other G U W] at hnew
  have hnew' : (resList G U W r).Perm (s(u.val,v.val)::L) := by
    simpa only [resEdge,r,Function.update_self,L] using hnew
  have hold : (resList G U W C.reserved).Perm (s(u.val,(C.reserved u).val)::L) :=
    res_split G U W C.reserved u
  have hs : (bag G C.trails).Perm (t.edges G ++ bag G T) :=
    ht.flatMap_right (Trail.edges G)
  refine ⟨⟨r,t'::T,?_⟩,rfl⟩
  have h1 := hnew'.append_right (t'.edges G ++ bag G T)
  have h2 := regroup s(u.val,v.val) L (t'.edges G) (bag G T)
  have h3 := he.append_right (L++bag G T)
  have h4 := (regroup s(u.val,(C.reserved u).val) L (t.edges G) (bag G T)).symm
  have h5 := hold.symm.append hs.symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans C.perm))))

theorem Trail.hit_far (t : Trail G)
    (hB : ∀ {u v}, G.Adj u v → (u∈U ∧ v∈W) ∨ (v∈U ∧ u∈W)) :
    ∃ u ∈ U, u ∈ t.p.support := by
  obtain ⟨v,hv,q,hq⟩ := Walk.not_nil_iff.mp t.notNil
  rcases hB hv with h | h
  · exact ⟨t.first,h.1,t.p.start_mem_support⟩
  · exact ⟨v,h.1,by rw [hq]; simp⟩

theorem Cover.open_closed (C : Cover G U W) (hd : Disjoint (U : Set V) W)
    (hB : ∀ {u v}, G.Adj u v → (u∈U ∧ v∈W) ∨ (v∈U ∧ u∈W))
    {t : Trail G} (ht : t∈C.trails) (hc : t.first=t.last) :
    ∃ D : Cover G U W, D.trails.length = C.trails.length ∧
      closedCount G D.trails < closedCount G C.trails := by
  classical
  obtain ⟨u,hu,hup⟩ := Trail.hit_far G U W t hB
  let uu : U := ⟨u,hu⟩
  let v := C.reserved uu
  let c := t.p.copy rfl hc.symm
  have hcs : c.IsTrail := by
    change (t.p.copy rfl hc.symm).IsTrail
    simpa only [Walk.isTrail_def,Walk.edges_copy] using t.isTrail
  have hcn : ¬c.Nil := by
    simpa only [c,Walk.not_nil_iff_lt_length,Walk.length_copy] using t.notNil
  have hcu : u ∈ c.support := by simpa only [c,Walk.support_copy] using hup
  have hh : s(u,v.val) ∈ resList G U W C.reserved :=
    List.mem_map.mpr ⟨uu,by simp,rfl⟩
  have hcf : s(u,v.val) ∉ c.edges := by
    intro h
    apply Cover.res_disjoint G U W C hh
    exact List.mem_flatMap.mpr ⟨t,ht,by simpa only [Trail.edges,c,Walk.edges_copy] using h⟩
  obtain ⟨w,huw,hwv,p,hp,he⟩ := rotate_drop_replace c hcs hcn hcu v.prop.2 hcf
  have hwW : w∈W := by
    rcases hB huw with h | h
    · exact h.2
    · exact False.elim (Set.disjoint_left.mp hd hu h.2)
  let t' : Trail G := ⟨w,v.val,p,hp,fun h => hwv h.eq⟩
  have hEq : (s(u,w)::t'.edges G).Perm (s(u,v.val)::t.edges G) := by
    simpa only [t',Trail.edges,c,Walk.edges_copy] using he
  have hT := List.perm_cons_erase ht
  obtain ⟨D,hD⟩ := Cover.close_swap G U W C _ hT uu ⟨w,hwW,huw⟩ hEq
  refine ⟨D,?_ ,?_⟩
  · rw [hD,hT.length_eq]; rfl
  · have hn := hT.countP_eq (Trail.closed G)
    simp only [closedCount,hD,List.countP_cons,Trail.closed,hc,decide_true,t',hwv,decide_false]
      at hn ⊢
    simp at hn ⊢
    omega

end AntimagicResearch.RegularOdd
