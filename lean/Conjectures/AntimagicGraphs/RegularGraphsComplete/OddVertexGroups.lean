import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailLabels
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddPairSums

namespace AntimagicResearch.RegularOdd
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def ps (z : V) (T : List (Trail G)) : List (Sym2 V × Sym2 V) :=
  T.flatMap (fun t => pairsAt z t.p)

def es (z : V) (T : List (Trail G)) : List (Sym2 V) :=
  T.flatMap (fun t => firstAt z t.p ++ lastAt z t.p)

def vertexTrailEdges (z : V) (T : List (Trail G)) : List (Sym2 V) :=
  (bag G T).filter (fun e => decide (z ∈ e))

theorem grouped_list (z : V) (T : List (Trail G)) :
    (vertexTrailEdges z T).Perm (((ps z T).flatMap unpair) ++ es z T) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [vertexTrailEdges,bag,List.flatMap_cons] at ih ⊢
    rw [List.filter_append]
    have ht := visits_perm z t.p
    have ht' := ht.trans (by
      simpa only [List.append_assoc] using
        (List.perm_append_comm_assoc (firstAt z t.p) ((pairsAt z t.p).flatMap unpair) (lastAt z t.p)))
    have h := ht'.append ih
    simp only [ps,es,List.flatMap_cons,List.flatMap_append]
    have hh := List.perm_append_comm_assoc (firstAt z t.p ++ lastAt z t.p)
      ((T.flatMap fun t => pairsAt z t.p).flatMap unpair)
      (T.flatMap fun t => firstAt z t.p ++ lastAt z t.p)
    exact h.trans (by
      simpa only [ps,es,List.append_assoc] using (hh.append_left ((pairsAt z t.p).flatMap unpair)))

private theorem es_nil (z : V) (T : List (Trail G))
    (h : ∀ t∈T, ¬ t.End G z) : es z T = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t ht
  have ha : t.first ≠ z := fun he => h t ht (Or.inl he.symm)
  have hb : t.last ≠ z := fun he => h t ht (Or.inr he.symm)
  simp [firstAt_nil_of_ne z t.p ha,lastAt_nil_of_ne z t.p hb]

theorem es_le_one (z : V) (T : List (Trail G))
    (hT : T.Nodup) (hOpen : ∀ t∈T, t.first≠t.last)
    (hEnd : ∀ t∈T, ∀ u∈T, t.End G z → u.End G z → t=u) :
    (es z T).length ≤ 1 := by
  induction T with
  | nil => simp [es]
  | cons t T ih =>
    have ht : t∉T := (List.nodup_cons.mp hT).1
    have hh : ∀ u∈T, u.first≠u.last := fun u hu => hOpen u (by simp [hu])
    have hhh : ∀ a∈T, ∀ b∈T, a.End G z → b.End G z → a=b :=
      fun a ha b hb => hEnd a (by simp [ha]) b (by simp [hb])
    change (firstAt z t.p ++ lastAt z t.p ++ es z T).length ≤ 1
    by_cases h : t.End G z
    · have hTail : ∀ u∈T, ¬ u.End G z := fun u hu hu' =>
        ht ((hEnd t (by simp) u (by simp [hu]) h hu').symm ▸ hu)
      rw [es_nil z T hTail,List.append_nil]
      exact open_endAt_short z t.p (hOpen t (by simp))
    · have ha : t.first≠z := fun he => h (Or.inl he.symm)
      have hb : t.last≠z := fun he => h (Or.inr he.symm)
      simp only [firstAt_nil_of_ne z t.p ha,lastAt_nil_of_ne z t.p hb,List.nil_append]
      exact ih (List.nodup_cons.mp hT).2 hh hhh

theorem length_unpair (L : List (Sym2 V × Sym2 V)) :
    (L.flatMap unpair).length = 2*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,unpair,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem sum_unpair (f : Sym2 V → ℕ) (L : List (Sym2 V × Sym2 V)) :
    ((L.flatMap unpair).map f).sum = pairWeight (L.map fun e => (f e.1,f e.2)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [List.flatMap_cons,unpair,pairWeight] at ih ⊢
    omega

theorem pairs_bound {U : Set V} (f : Sym2 V → ℕ) (z : V) (T : List (Trail G)) (c : ℕ)
    (h : ∀ t∈T, WalkGood U t.p f c) :
    (∀ p∈ps z T, z∈U → f p.1+f p.2≤c) ∧
    (∀ p∈ps z T, z∉U → c≤f p.1+f p.2) := by
  have he (p : Sym2 V × Sym2 V) (hp : p∈ps z T) :
      (z∈U → f p.1+f p.2≤c) ∧ (z∉U → c≤f p.1+f p.2) := by
    obtain ⟨t,ht,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hv,hx,hy⟩ := pair_occurs z t.p hp'
    simpa only [hv] using h t ht j p.1 p.2 hx hy
  exact ⟨fun p hp => (he p hp).1,fun p hp => (he p hp).2⟩

structure Groups where
  paired : List (ℕ×ℕ)
  tip : Option ℕ

theorem grouped_sums (f : Sym2 V → ℕ) (z : V) (T : List (Trail G))
    (hT : T.Nodup) (hOpen : ∀ t∈T, t.first≠t.last)
    (hEnd : ∀ t∈T, ∀ u∈T, t.End G z → u.End G z → t=u)
    (hEdges : (bag G T).Nodup) :
    ∃ B : Groups,
      (vertexTrailEdges z T).toFinset.card = 2*B.paired.length+B.tip.toList.length ∧
      (∑ e ∈ (vertexTrailEdges z T).toFinset, f e) = pairWeight B.paired+B.tip.getD 0 ∧
      B.paired = (ps z T).map (fun p => (f p.1,f p.2)) ∧
      (∀ a∈B.tip, ∃ e∈vertexTrailEdges z T, f e=a) := by
  let P := (ps z T).map (fun p => (f p.1,f p.2))
  let E := (es z T).map f
  have hE : E.length ≤ 1 := by
    simpa only [E,List.length_map] using es_le_one z T hT hOpen hEnd
  have aux (L : List ℕ) (hL : L.length ≤ 1) : L.head?.toList=L := by
    cases L with
    | nil => rfl
    | cons a L =>
      cases L with
      | nil => rfl
      | cons b L =>
        simp at hL
  have hEL := aux E hE
  let R : Groups := ⟨P,E.head?⟩
  have hp := grouped_list z T
  have hlen := hp.length_eq
  rw [List.length_append,length_unpair] at hlen
  have hnd : (vertexTrailEdges z T).Nodup := hEdges.filter _
  refine ⟨R,?_ ,?_ ,rfl,?_⟩
  · change (vertexTrailEdges z T).toFinset.card = 2*P.length+E.head?.toList.length
    rw [List.toFinset_card_of_nodup hnd,hEL]
    simpa only [P,E,List.length_map] using hlen
  · rw [List.sum_toFinset f hnd]
    have hsum := (hp.map f).sum_eq
    rw [List.map_append,List.sum_append,sum_unpair] at hsum
    have h0 : E.sum = E.head?.getD 0 := by
      calc
        E.sum = E.head?.toList.sum := congrArg List.sum hEL.symm
        _ = E.head?.getD 0 := by cases E.head? <;> rfl
    change ((vertexTrailEdges z T).map f).sum = pairWeight P+E.head?.getD 0
    rw [← h0]
    exact hsum
  · intro a ha
    change a ∈ E.head? at ha
    have he : a ∈ E := by rw [← hEL]; exact Option.mem_toList.mpr ha
    obtain ⟨e,he,hea⟩ := List.mem_map.mp he
    refine ⟨e,hp.mem_iff.mpr (List.mem_append.mpr (Or.inr he)),hea⟩

end AntimagicResearch.RegularOdd
