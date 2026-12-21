import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailExchange

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (U : Finset V) (W : Set V)

structure Trail where
  first : V
  last : V
  p : G.Walk first last
  isTrail : p.IsTrail
  notNil : ¬ p.Nil

def Trail.edges (T : Trail G) : List (Sym2 V) := T.p.edges

def Trail.closed (T : Trail G) : Bool := decide (T.first = T.last)

abbrev Reserved := (u : U) → {v : V // v ∈ W ∧ G.Adj u v}

def resEdge (r : Reserved G U W) (u : U) : Sym2 V := s(u.val,(r u).val)

noncomputable def resList (r : Reserved G U W) : List (Sym2 V) :=
  (univ : Finset U).toList.map (resEdge G U W r)

def bag (T : List (Trail G)) : List (Sym2 V) := T.flatMap (Trail.edges G)

structure Cover where
  reserved : Reserved G U W
  trails : List (Trail G)
  perm : (resList G U W reserved ++ bag G trails).Perm G.edgeFinset.toList

theorem res_inj (hd : Disjoint (U : Set V) W) (r : Reserved G U W) :
    Function.Injective (resEdge G U W r) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext h.1
  · exact False.elim (Set.disjoint_left.mp hd a.prop (h.1.symm ▸ (r b).prop.1))

theorem resList_nodup (hd : Disjoint (U : Set V) W) (r : Reserved G U W) :
    (resList G U W r).Nodup :=
  (nodup_toList _).map (res_inj G U W hd r)

theorem resList_sub (r : Reserved G U W) :
    ∀ e ∈ resList G U W r, e ∈ G.edgeFinset := by
  intro e h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  exact mem_edgeFinset.mpr (r u).prop.2

theorem Cover.nodup (C : Cover G U W) :
    (resList G U W C.reserved ++ bag G C.trails).Nodup :=
  C.perm.nodup_iff.mpr (nodup_toList _)

theorem Cover.res_disjoint (C : Cover G U W) :
    (resList G U W C.reserved).Disjoint (bag G C.trails) :=
  (List.nodup_append'.mp C.nodup).2.2

theorem Cover.trails_nodup (C : Cover G U W) : (bag G C.trails).Nodup :=
  (List.nodup_append'.mp C.nodup).2.1

theorem singleton_trail (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    ∃ T : Trail G, T.edges G = [e] := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    exact ⟨⟨x,y,.cons hxy .nil,by simp,by simp⟩,rfl⟩

theorem list_trails (L : List (Sym2 V)) (hL : ∀ e ∈ L, e ∈ G.edgeFinset) :
    ∃ T : List (Trail G), bag G T = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons e L ih =>
    obtain ⟨p,hp⟩ := singleton_trail G e (hL e (by simp))
    obtain ⟨q,hq⟩ := ih (fun f hf => hL f (by simp [hf]))
    exact ⟨p :: q,by simp [bag,hp,show q.flatMap (Trail.edges G)=L from hq]⟩

theorem exists_cover (hd : Disjoint (U : Set V) W)
    (h : ∀ u ∈ U, ∃ v ∈ W, G.Adj u v) : Nonempty (Cover G U W) := by
  classical
  let r : Reserved G U W := fun u =>
    ⟨(h u u.prop).choose, (h u u.prop).choose_spec⟩
  let R : Finset (Sym2 V) := (resList G U W r).toFinset
  have hR : R ⊆ G.edgeFinset := fun e he => resList_sub G U W r e (List.mem_toFinset.mp he)
  let L := (G.edgeFinset \ R).toList
  obtain ⟨T,hT⟩ := list_trails G L (fun e he => (mem_sdiff.mp (mem_toList.mp he)).1)
  refine ⟨⟨r,T,?_⟩⟩
  rw [hT]
  have hND : (resList G U W r ++ L).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨resList_nodup G U W hd r,nodup_toList _,?_⟩
    intro e he hf
    exact (mem_sdiff.mp (mem_toList.mp hf)).2 (List.mem_toFinset.mpr he)
  apply (List.perm_ext_iff_of_nodup hND (nodup_toList _)).mpr
  intro e
  rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_sdiff]
  change e ∈ resList G U W r ∨ e ∈ G.edgeFinset ∧ e ∉ (resList G U W r).toFinset ↔ _
  simp only [List.mem_toFinset]
  exact ⟨fun ht => ht.elim (resList_sub G U W r e) And.left,
    fun ht => if h' : e ∈ resList G U W r then Or.inl h' else Or.inr ⟨ht,h'⟩⟩

def closedCount (ts : List (Trail G)) : ℕ := ts.countP (Trail.closed G)

theorem minimal_cover (hd : Disjoint (U : Set V) W)
    (h : ∀ u ∈ U, ∃ v ∈ W, G.Adj u v) :
    ∃ C : Cover G U W, ∀ D : Cover G U W,
      C.trails.length ≤ D.trails.length ∧
      (C.trails.length = D.trails.length → closedCount G C.trails ≤ closedCount G D.trails) := by
  classical
  obtain ⟨C⟩ := exists_cover G U W hd h
  let P (m : ℕ) := ∃ A : Cover G U W, A.trails.length = m
  have hP : ∃ m, P m := ⟨C.trails.length,C,rfl⟩
  let m := Nat.find hP
  obtain ⟨C₀,hC₀⟩ := Nat.find_spec hP
  let Q (n : ℕ) := ∃ A : Cover G U W, A.trails.length = m ∧ closedCount G A.trails = n
  have hQ : ∃ n, Q n := ⟨closedCount G C₀.trails, C₀,hC₀,rfl⟩
  obtain ⟨A,hA,ha⟩ := Nat.find_spec hQ
  refine ⟨A,fun D => ⟨?_,?_⟩⟩
  · rw [hA]
    exact Nat.find_min' hP ⟨D,rfl⟩
  · intro he
    rw [ha]
    exact Nat.find_min' hQ ⟨D,he.symm.trans hA,rfl⟩

end AntimagicResearch.RegularOdd
