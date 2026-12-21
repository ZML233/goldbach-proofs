import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddVertexGroups
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenTrailLabels

namespace AntimagicResearch.RegularEven
open SimpleGraph Set RegularOdd

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}


def endEdges (z : V) (t : Trail G) : List (Sym2 V) :=
  firstAt z t.p ++ lastAt z t.p

theorem no_end {z : V} {t : Trail G} (h : ¬ t.End G z) :
    endEdges z t=[] := by
  have h₁ : t.first ≠ z := fun he => h (Or.inl he.symm)
  have h₂ : t.last ≠ z := fun he => h (Or.inr he.symm)
  simp [endEdges,firstAt_nil_of_ne z t.p h₁,lastAt_nil_of_ne z t.p h₂]

theorem first_at_head {u v : V} (p : G.Walk u v) :
    firstAt u p=p.edges.head?.toList := by
  cases p <;> simp [firstAt,Walk.edges_cons]

theorem last_at_last {u v : V} (p : G.Walk u v) :
    lastAt v p=p.edges.getLast?.toList := by
  induction p with
  | nil => simp [lastAt]
  | @cons a b c h p ih =>
    cases p with
    | nil => simp [lastAt,Walk.edges_cons]
    | cons he p =>
      simp only [lastAt,Walk.edges_cons,List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem closing_edges {z : V} {t : Trail G} (h₁ : t.first=z) (h₂ : t.last=z) :
    endEdges z t=t.p.edges.head?.toList ++ t.p.edges.getLast?.toList := by
  unfold endEdges
  have ha : firstAt z t.p=t.p.edges.head?.toList := by
    rw [←h₁,first_at_head]
  have hb : lastAt z t.p=t.p.edges.getLast?.toList := by
    rw [←h₂,last_at_last]
  rw [ha,hb]

theorem closing_count {z : V} {t : Trail G} (h₁ : t.first=z) (h₂ : t.last=z) :
    (endEdges z t).length=2 := by
  rw [closing_edges h₁ h₂]
  have hne : t.p.edges≠[] := by
    intro he
    have H := Walk.not_nil_iff_lt_length.mp t.notNil
    have hz : t.p.edges.length=0 := by simp [he]
    rw [Walk.length_edges] at hz
    omega
  have E : ∃ a A, t.p.edges=a::A := List.exists_cons_of_ne_nil hne
  obtain ⟨a,A,he⟩ := E
  simp [he,List.getLast?_cons]

theorem closing_sum {z : V} {t : Trail G} (h₁ : t.first=z) (h₂ : t.last=z)
    (f : Sym2 V → ℕ) : ((endEdges z t).map f).sum=wrapSum t f := by
  rw [closing_edges h₁ h₂]
  unfold wrapSum
  cases t.p.edges.head? <;> cases t.p.edges.getLast? <;> simp

theorem endpoint_in_support {t : Trail G} {z : V} (hz : t.End G z) : z∈t.p.support := by
  rcases hz with hz|hz
  · simpa only [Walk.getVert_zero,hz] using t.p.getVert_mem_support 0
  · simpa only [Walk.getVert_length,hz] using t.p.getVert_mem_support t.p.length

theorem es_eq_no_end (z : V) (Q : List (Trail G)) (h : ∀t∈Q, ¬t.End G z) :
    es z Q=[] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t ht
  exact no_end (h t ht)

theorem es_eq_end (z : V) (Q : List (Trail G)) (t : Trail G)
    (hN : Q.Nodup) (ht : t∈Q) (hz : t.End G z)
    (hEnd : ∀ a∈Q, ∀ b∈Q, a.End G z → b.End G z → a=b) :
    es z Q=endEdges z t := by
  induction Q with
  | nil => cases ht
  | cons u Q ih =>
    change endEdges z u ++ es z Q=endEdges z t
    have hT := (List.nodup_cons.mp hN).1
    have hN' := (List.nodup_cons.mp hN).2
    rcases List.mem_cons.mp ht with rfl|ht'
    · have he : ∀ v∈Q, ¬v.End G z := by
        intro v hv hv'
        have h := hEnd t (by simp) v (by simp [hv]) hz hv'
        exact hT (h.symm ▸ hv)
      simp [es_eq_no_end z Q he]
    · have hu : ¬u.End G z := by
        intro hu
        obtain rfl := hEnd u (by simp) t (by simp [ht']) hu hz
        exact hT ht'
      rw [no_end hu,List.nil_append]
      exact ih hN' ht' (fun a ha b hb => hEnd a (by simp [ha]) b (by simp [hb]))

theorem ends_description (z : V) (Q : List (Trail G))
    (hN : Q.Nodup)
    (hEnd : ∀ a∈Q, ∀ b∈Q, a.End G z → b.End G z → a=b) :
    es z Q=[] ∨ ∃ t∈Q, t.End G z ∧ es z Q=endEdges z t := by
  classical
  by_cases h : ∃ t∈Q, t.End G z
  · obtain ⟨t,ht,hz⟩ := h
    exact Or.inr ⟨t,ht,hz,es_eq_end z Q t hN ht hz hEnd⟩
  · exact Or.inl (es_eq_no_end z Q (fun t ht hz => h ⟨t,ht,hz⟩))

theorem pair_weight_le (L : List ℕ) (T : ℕ) (h : ∀ x∈L, x≤T) :
    L.sum≤L.length*T := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem pair_weight_ge (L : List ℕ) (T : ℕ) (h : ∀ x∈L, T≤x) :
    L.length*T≤L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem even_grouped_sums (z : V) (Q : List (Trail G)) (f : Sym2 V → ℕ)
    (hN : (bag G Q).Nodup) :
    let P := (ps z Q).map (fun p => f p.1+f p.2)
    let E := (es z Q).map f
    (vertexTrailEdges z Q).toFinset.card=2*P.length+E.length ∧
      (∑ e∈(vertexTrailEdges z Q).toFinset,f e)=P.sum+E.sum := by
  intro P E
  have hnd : (vertexTrailEdges z Q).Nodup := hN.filter _
  have hp := grouped_list z Q
  constructor
  · rw [List.toFinset_card_of_nodup hnd,hp.length_eq,List.length_append,length_unpair]
    simp only [P,E,List.length_map]
  · rw [List.sum_toFinset f hnd,(hp.map f).sum_eq,List.map_append,List.sum_append]
    congr 1
    unfold P
    generalize ps z Q = L
    induction L with
    | nil => rfl
    | cons eg L ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,unpair,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

theorem ends_in_window (z : V) (Q : List (Trail G)) (f : Sym2 V → ℕ) {s l : ℕ}
    (hf : Set.MapsTo f (trailSet Q) (Icc s l)) :
    ∀ x∈(es z Q).map f, s≤x ∧ x≤l := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have hm := (grouped_list z Q).mem_iff.mpr (List.mem_append.mpr (Or.inr he))
  exact hf (List.mem_of_mem_filter hm)

theorem pairs_in_window {s l slack : ℕ} (U : Set V) (z : V) (Q : List (Trail G))
    (f : Sym2 V → ℕ) (Bad : Trail G → Prop) [DecidablePred Bad]
    (hgood : ∀ t∈Q, EvenWalkGood U t.p f (s+l) (if Bad t then 1 else 0))
    (hslack : z∈U → ∀ t∈Q, z∈t.p.support → Nat.le (if Bad t then 1 else 0) slack) :
    let P := (ps z Q).map (fun p => f p.1+f p.2)
    (z∈U → P.sum≤P.length*(s+l+slack)) ∧ (z∉U → P.length*(s+l)≤P.sum) := by
  dsimp only
  constructor
  · intro hz
    apply pair_weight_le
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hv,hx,hy⟩ := pair_occurs z t.p hp
    have hsup : z∈t.p.support := hv ▸ t.p.getVert_mem_support (j+1)
    have hh := (hgood t ht j p.1 p.2 hx hy).1 (hv ▸ hz)
    exact hh.trans (Nat.add_le_add_left (hslack hz t ht hsup) _)
  · intro hz
    apply pair_weight_ge
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hv,hx,hy⟩ := pair_occurs z t.p hp
    exact (hgood t ht j p.1 p.2 hx hy).2 (hv ▸ hz)

end AntimagicResearch.RegularEven
