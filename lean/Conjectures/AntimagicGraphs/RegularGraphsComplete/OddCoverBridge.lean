import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddAdjacent

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {F : Finset V} {N : Set V}

theorem Cover.mem_bag (C : Cover H F N) {e : Sym2 V} :
    e  ∈  bag H C.trails ↔ e  ∈  H.edgeFinset ∧ e ∉ resList H F N C.reserved := by
  constructor
  · intro he
    have he' := C.perm.mem_iff.mp (List.mem_append.mpr (Or.inr he))
    exact ⟨mem_toList.mp he',fun hf => Cover.res_disjoint H F N C hf he⟩
  · intro h
    exact (List.mem_append.mp (C.perm.mem_iff.mpr (mem_toList.mpr h.1))).resolve_left h.2

theorem Cover.mem_reserved (C : Cover H F N) {e : Sym2 V} :
    e  ∈  resList H F N C.reserved ↔ ∃ u : F, e = s(u.val,(C.reserved u).val) := by
  unfold resList
  simp [List.mem_map,resEdge,eq_comm]

theorem Cover.vis_eq (C : Cover H F N) (z : V) :
    vis H z C.trails = (H.incidenceFinset z).filter (fun e => e ∉ resList H F N C.reserved) := by
  ext e
  rw [H.incidenceFinset_eq_filter]
  simp only [vis,vertexTrailEdges,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    Finset.mem_filter,C.mem_bag]
  tauto

theorem Cover.bag_length (C : Cover H F N) (hD : Disjoint (F : Set V) N) :
    (bag H C.trails).length + F.card = H.edgeFinset.card := by
  have hh := C.perm.length_eq
  have hr : (resList H F N C.reserved).length = F.card := by
    simp [resList,Fintype.card_coe]
  simp [List.length_append,hr] at hh
  omega

theorem Cover.subtype_bag_card (C : Cover H F N) :
    (bag H C.trails).toFinset.card = (bag H C.trails).length :=
  List.toFinset_card_of_nodup (Cover.trails_nodup H F N C)

theorem Cover.bag_toFinset (C : Cover H F N) :
    (bag H C.trails).toFinset = H.edgeFinset \ (resList H F N C.reserved).toFinset := by
  ext e
  simp only [List.mem_toFinset,C.mem_bag,Finset.mem_sdiff]

theorem Cover.batch (C : Cover H F N) (hd : Disjoint (F : Set V) N)
    (hb : ∀ {u v : V}, H.Adj u v → (u ∈ F ∧ v ∈ N) ∨ (v ∈ F ∧ u ∈ N))
    (s l : ℕ) (hs : 1 ≤ s) (h : s+(bag H C.trails).length=l+1) :
    Packed (F : Set V) C.trails (Set.Icc s l) (s+l) :=
  label_trail_batch _ _ hd hb C.trails s l hs h (Cover.trails_nodup H F N C)

end AntimagicResearch.RegularOdd
