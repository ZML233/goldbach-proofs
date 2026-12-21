import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open scoped BigOperators
open Finset

/-! Canonical ordered-edge transfer for complete finite graphs.
Uses the edge/factor preimage construction from the earlier local
`CanonicalTransfer.lean`, but no dependency on its squarefree algebra. -/
namespace StarterComplete
noncomputable section
open Classical

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def incident {n : ℕ} (e : Edge n) (i : Fin n) : Prop :=
  i=e.val.1 ∨ i=e.val.2

def perfect {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ i : Fin n, ∃! e, e∈M ∧ incident e i

def crosses {n : ℕ} (e f : Edge n) : Prop :=
  e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2

def crossPair {n : ℕ} (P : Finset (Edge n)) : Prop :=
  ∃ e∈P, ∃ f∈P, crosses e f

def matchingSign {n : ℕ} (M : Finset (Edge n)) : ℤ :=
  (-1:ℤ)^((M.powersetCard 2).filter crossPair).card

variable {V E : Type} [Fintype E] {n : ℕ}
variable {ends : E → Sym2 V} {S : Finset E} {ord : Fin n ↪ V}

omit [Fintype E] in
theorem canonical_edge_exists (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) (q : Edge n) :
    ∃ e∈S, ends e=s(ord q.val.1,ord q.val.2) :=
  LecCross.complete hl ho hr _ (LecCross.active ho _) _ (LecCross.active ho _) (ord.injective.ne q.prop.ne)

def canonicalEdge (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) : Edge n ↪ E where
  toFun q := (canonical_edge_exists hl ho hr q).choose
  inj' := by
    intro q r h
    have eq := ((canonical_edge_exists hl ho hr q).choose_spec.2).symm.trans
      ((congrArg ends h).trans (canonical_edge_exists hl ho hr r).choose_spec.2)
    obtain ⟨l,m⟩ := LecCross.ord_inj q.prop r.prop eq
    exact Subtype.ext (Prod.ext l m)

theorem canonicalEdge_mem (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) (q : Edge n) :
    canonicalEdge hl ho hr q∈S := (canonical_edge_exists hl ho hr q).choose_spec.1

theorem canonicalEdge_rep (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) (q : Edge n) :
    ends (canonicalEdge hl ho hr q)=s(ord q.val.1,ord q.val.2) :=
  (canonical_edge_exists hl ho hr q).choose_spec.2

theorem canonicalEdge_map (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) : univ.map (canonicalEdge hl ho hr)=S := by
  ext e
  constructor
  · rintro h
    obtain ⟨q,_,rfl⟩ := mem_map.mp h
    exact canonicalEdge_mem hl ho hr q
  · intro he
    obtain ⟨i,j,hij,heq⟩ := LecCross.bd hl ho he
    let q : Edge n := ⟨(i,j),hij⟩
    exact mem_map.mpr ⟨q,mem_univ _,LecCross.simple hr (canonicalEdge_mem hl ho hr q) he
      ((canonicalEdge_rep hl ho hr q).trans heq.symm)⟩

section MapBridge

variable (φ : Edge n ↪ E)
variable (rep : ∀ e, ends (φ e)=s(ord e.val.1,ord e.val.2))
include rep

omit [Fintype E] in
theorem canonical_incident (e : Edge n) (i : Fin n) :
    (ord i ∈ ends (φ e)) ↔ incident e i := by
  simp [rep e,Sym2.mem_iff,incident,ord.injective.eq_iff]

omit [Fintype E] in
theorem canonical_cross (P : Finset (Edge n)) :
    LecCross.Cross ends ord (P.map φ) ↔ StarterComplete.crossPair P := by
  constructor
  · rintro ⟨a,b,c,d,h₁,h₂,h₃,e,he,f,hf,e',f'⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hf
    obtain ⟨ea,ec⟩ := LecCross.ord_inj x.prop (h₁.trans h₂) ((rep x).symm.trans e')
    obtain ⟨fb,fd⟩ := LecCross.ord_inj y.prop (h₂.trans h₃) ((rep y).symm.trans f')
    exact ⟨x,hx,y,hy,by simp only [StarterComplete.crosses,ea,ec,fb,fd]; exact ⟨h₁,h₂,h₃⟩⟩
  · rintro ⟨e,he,f,hf,ea,eb,ec⟩
    exact ⟨e.val.1,f.val.1,e.val.2,f.val.2,ea,eb,ec,φ e,mem_map.mpr ⟨e,he,rfl⟩,
      φ f,mem_map.mpr ⟨f,hf,rfl⟩,rep e,rep f⟩

theorem canonical_ms (M : Finset (Edge n)) :
    LecCross.MS ends ord (M.map φ) = matchingSign M := by
  unfold LecCross.MS matchingSign
  congr 1
  have h : ((M.map φ).powersetCard 2).filter (LecCross.Cross ends ord) =
      ((M.powersetCard 2).filter StarterComplete.crossPair).map (mapEmbedding φ).toEmbedding := by
    rw [Finset.powersetCard_map,Finset.filter_map]
    congr 1
    apply Finset.filter_congr
    intro P _
    exact canonical_cross φ rep P
  rw [h,card_map]

theorem canonical_pm (hmφ : univ.map φ = S) (ho : univ.map ord = LecCross.Act ends S)
    (M : Finset (Edge n)) : LecCross.PM ends S (M.map φ) ↔ perfect M := by
  constructor
  · intro h i
    obtain ⟨x,hx,hn⟩ := h.2.2 (ord i) (LecCross.active ho i)
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    refine ⟨e,⟨he,(canonical_incident φ rep e i).mp hn⟩,?_⟩
    intro f hf
    apply φ.injective
    exact LecCross.pm_one h (mem_map.mpr ⟨f,hf.1,rfl⟩) (mem_map.mpr ⟨e,he,rfl⟩)
      ((canonical_incident φ rep f i).mpr hf.2) hn
  · intro h
    have sub : M.map φ⊆S := hmφ ▸ map_subset_map.mpr (subset_univ M)
    refine ⟨sub,?_,?_⟩
    · intro x hx y hy ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp hx
      obtain ⟨f,hf,rfl⟩ := mem_map.mp hy
      obtain ⟨ne,v,hv,hv'⟩ := ha
      obtain ⟨i,rfl⟩ := LecCross.valid ho (LecCross.vertex.mpr ⟨φ e,sub (mem_map.mpr ⟨e,he,rfl⟩),hv⟩)
      obtain ⟨g,hg,huniq⟩ := h i
      have ee := huniq e ⟨he,(canonical_incident φ rep e i).mp hv⟩
      have ff := huniq f ⟨hf,(canonical_incident φ rep f i).mp hv'⟩
      exact ne (congrArg φ (ee.trans ff.symm))
    · intro v hv
      obtain ⟨i,rfl⟩ := LecCross.valid ho hv
      obtain ⟨e,⟨he,hi⟩,_⟩ := h i
      exact ⟨φ e,mem_map.mpr ⟨e,he,rfl⟩,(canonical_incident φ rep e i).mpr hi⟩

end MapBridge

variable {α β : Type*}

theorem map_family_union [DecidableEq α] [DecidableEq β] (φ : α ↪ β) (T : Finset (Finset α)) :
    (T.map (mapEmbedding φ).toEmbedding).biUnion id = (T.biUnion id).map φ := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_map,id_eq]
  constructor
  · rintro ⟨M,⟨N,hN,rfl⟩,hM⟩
    obtain ⟨e,he,ee⟩ := mem_map.mp hM
    exact ⟨e,⟨N,hN,he⟩,ee⟩
  · rintro ⟨e,⟨N,hN,he⟩,rfl⟩
    exact ⟨N.map φ,⟨N,hN,rfl⟩,mem_map.mpr ⟨e,he,rfl⟩⟩

theorem exists_preimage_finset (φ : α ↪ β) (U : Finset α) (M : Finset β) (h : M⊆U.map φ) :
    ∃ N⊆U,N.map φ=M := by
  classical
  let N := U.filter (fun x => φ x∈M)
  refine ⟨N,filter_subset _ _,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp he).2
  · intro hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp (h hx)
    exact mem_map.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,rfl⟩

def completeFactors (n k : ℕ) : Finset (Finset (Finset (Edge n))) :=
  Finset.univ.filter (fun F =>
    (∀ M∈F, M∈Finset.univ.filter perfect) ∧
    F.card=k ∧ F.biUnion id=(univ : Finset (Edge n)) ∧
    ∀ M∈F, ∀ N∈F, M≠N → Disjoint M N)

theorem mem_completeFactors {n k : ℕ} {F : Finset (Finset (Edge n))} :
    F∈completeFactors n k ↔
    (∀ M∈F, M∈Finset.univ.filter perfect) ∧
    F.card=k ∧ F.biUnion id=(univ : Finset (Edge n)) ∧
    ∀ M∈F, ∀ N∈F, M≠N → Disjoint M N := by
  simp only [completeFactors,mem_filter,mem_univ,true_and]

theorem canonical_family_iff {k : ℕ} (φ : Edge n ↪ E)
    (rep : ∀ e, ends (φ e)=s(ord e.val.1,ord e.val.2))
    (hφ : univ.map φ=S) (ho : univ.map ord=LecCross.Act ends S) (T : Finset (Finset (Edge n))) :
    T.map (mapEmbedding φ).toEmbedding∈LecCross.Facts ends S k ↔ T∈completeFactors n k := by
  rw [LecCross.facts_iff,mem_completeFactors,card_map,map_family_union]
  have c : (T.biUnion id).map φ=S ↔ T.biUnion id=univ := by rw [←hφ,map_inj]
  constructor
  · rintro ⟨hc,hu,hp,hd⟩
    refine ⟨?_,hc,c.mp hu,?_⟩
    · intro U hU
      exact mem_filter.mpr ⟨mem_univ _,(canonical_pm φ rep hφ ho U).mp
        (hp _ (mem_map.mpr ⟨U,hU,rfl⟩))⟩
    · intro U hU W hW hn
      exact (disjoint_map φ).mp (hd _ (mem_map.mpr ⟨U,hU,rfl⟩) _ (mem_map.mpr ⟨W,hW,rfl⟩)
        (fun heq => hn (map_inj.mp heq)))
  · rintro ⟨hp,hc,hu,hd⟩
    refine ⟨hc,c.mpr hu,?_,?_⟩
    · intro U hU
      obtain ⟨M,hM,rfl⟩ := mem_map.mp hU
      exact (canonical_pm φ rep hφ ho M).mpr (mem_filter.mp (hp M hM)).2
    · intro U hU W hW hn
      obtain ⟨M,hM,rfl⟩ := mem_map.mp hU
      obtain ⟨N,hN,rfl⟩ := mem_map.mp hW
      exact (disjoint_map φ).mpr (hd M hM N hN (fun h => hn (h ▸ rfl)))

theorem canonical_family_map {k : ℕ} (φ : Edge n ↪ E)
    (rep : ∀ e, ends (φ e)=s(ord e.val.1,ord e.val.2))
    (hφ : univ.map φ=S) (ho : univ.map ord=LecCross.Act ends S) :
    (completeFactors n k).map (mapEmbedding (mapEmbedding φ).toEmbedding).toEmbedding =
      LecCross.Facts ends S k := by
  ext T
  constructor
  · intro hT
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hT
    exact (canonical_family_iff φ rep hφ ho U).mpr hU
  · intro hT
    obtain ⟨U,_,rfl⟩ := exists_preimage_finset (mapEmbedding φ).toEmbedding univ T (by
      intro M hM
      obtain ⟨N,_,hN⟩ := exists_preimage_finset φ univ M (by
        rw [hφ]; exact ((LecCross.facts_iff.mp hT).2.2.1 M hM).1)
      exact mem_map.mpr ⟨N,mem_univ _,hN⟩)
    exact mem_map.mpr ⟨U,(canonical_family_iff φ rep hφ ho U).mp hT,rfl⟩

/-- The canonical factorization sum, with crossing sign measured in its
natural vertex order, agrees with the frozen graph sum for any prescribed
ordering of the vertices of a complete graph. -/
theorem canonical_pfaff_eq (ends : E → Sym2 V) (S : Finset E) (ord : Fin n ↪ V)
    (hl : LecCross.Loop ends) (ho : univ.map ord = LecCross.Act ends S)
    (hr : LecCross.Reg ends S (n-1)) (k : ℕ) :
    (∑ T∈completeFactors n k,
      ∏ M∈T, matchingSign M) = LecCross.PF ends ord S k := by
  let φ := canonicalEdge hl ho hr
  have rep := canonicalEdge_rep hl ho hr
  have hφ := canonicalEdge_map hl ho hr
  unfold LecCross.PF LecCross.factorizationSign
  rw [← canonical_family_map φ rep hφ ho,sum_map]
  apply sum_congr rfl
  intro T _
  change (∏ M∈T, matchingSign M) = ∏ M∈T.map (mapEmbedding φ).toEmbedding, LecCross.MS ends ord M
  rw [prod_map]
  exact prod_congr rfl fun M _ => (canonical_ms φ rep M).symm

theorem complete_pfaff_transfer {W D : Type} [Fintype D]
    (g : E→Sym2 V) (h : D→Sym2 W) (S : Finset E) (T : Finset D)
    (o : Fin n ↪ V) (u : Fin n ↪ W) (k : ℕ)
    (loopG : LecCross.Loop g) (loopH : LecCross.Loop h)
    (actG : univ.map o=LecCross.Act g S) (actH : univ.map u=LecCross.Act h T)
    (regG : LecCross.Reg g S (n-1)) (regH : LecCross.Reg h T (n-1)) :
    LecCross.PF g o S k=LecCross.PF h u T k :=
  (canonical_pfaff_eq g S o loopG actG regG k).symm.trans
    (canonical_pfaff_eq h T u loopH actH regH k)

end
end StarterComplete
