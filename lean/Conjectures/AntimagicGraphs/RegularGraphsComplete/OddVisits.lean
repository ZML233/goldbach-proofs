import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddHelpful

namespace AntimagicResearch.RegularOdd
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def firstAt (z : V) : {u v : V} → G.Walk u v → List (Sym2 V)
  | _, _, .nil => []
  | a, _, .cons (v := b) _ _ => if a=z then [s(a,b)] else []

def lastAt (z : V) : {u v : V} → G.Walk u v → List (Sym2 V)
  | _, _, .nil => []
  | a, _, .cons (v := b) _ .nil => if b=z then [s(a,b)] else []
  | _, _, .cons _ (.cons h q) => lastAt z (.cons h q)

def pairsAt (z : V) : {u v : V} → G.Walk u v → List (Sym2 V × Sym2 V)
  | _, _, .nil => []
  | _, _, .cons _ .nil => []
  | a, _, .cons (v := b) _ (.cons (v := c) h q) =>
    (if b=z then [(s(a,b),s(b,c))] else []) ++ pairsAt z (.cons h q)

def unpair (p : Sym2 V × Sym2 V) : List (Sym2 V) := [p.1,p.2]

theorem visits_perm (z : V) {u v : V} (p : G.Walk u v) :
    (p.edges.filter (fun e => decide (z ∈ e))).Perm
      (firstAt z p ++ (pairsAt z p).flatMap unpair ++ lastAt z p) := by
  induction p with
  | nil => simp [firstAt,lastAt,pairsAt]
  | @cons a b c hab p ih =>
    cases p with
    | nil =>
      have hne : a≠b := hab.ne
      by_cases ha : a=z <;> by_cases hb : b=z <;>
        simp_all [firstAt,lastAt,pairsAt,Sym2.mem_iff,eq_comm]
    | @cons b c d hbc p =>
      by_cases ha : a=z <;> by_cases hb : b=z
      · exact False.elim (hab.ne (ha.trans hb.symm))
      · simpa [Walk.edges_cons, List.filter_cons, firstAt,lastAt,pairsAt,
          Sym2.mem_iff,ha,hb,hab.ne,hab.ne.symm] using ih.cons s(a,b)
      · simpa [Walk.edges_cons,List.filter_cons,firstAt,lastAt,pairsAt,unpair,
          List.append_assoc,Sym2.mem_iff,ha,hb,hab.ne,hab.ne.symm] using ih.cons s(a,b)
      · simpa [Walk.edges_cons,List.filter_cons,Sym2.mem_iff,ha,hb,Ne.symm ha,Ne.symm hb,
          firstAt,lastAt,pairsAt] using ih

theorem firstAt_nil_of_ne (z : V) {u v : V} (p : G.Walk u v) (h : u≠z) :
    firstAt z p = [] := by cases p <;> simp [firstAt,h]

theorem lastAt_nil_of_ne (z : V) {u v : V} (p : G.Walk u v) (h : v≠z) :
    lastAt z p = [] := by
  induction p with
  | nil => simp [lastAt]
  | cons _ t ih => cases t <;> simp_all [lastAt]

theorem firstAt_short (z : V) {u v : V} (p : G.Walk u v) : (firstAt z p).length ≤ 1 := by
  cases p <;> simp [firstAt] <;> split_ifs <;> simp

theorem lastAt_short (z : V) {u v : V} (p : G.Walk u v) : (lastAt z p).length ≤ 1 := by
  induction p with
  | nil => simp [lastAt]
  | cons _ t ih =>
    cases t <;> simp_all [lastAt]
    split_ifs <;> simp

theorem open_endAt_short (z : V) {u v : V} (p : G.Walk u v) (hn : u≠v) :
    (firstAt z p ++ lastAt z p).length ≤ 1 := by
  by_cases h : u=z
  · rw [lastAt_nil_of_ne z p (hn.symm.trans_eq h),List.append_nil]
    exact firstAt_short z p
  · rw [firstAt_nil_of_ne z p h,List.nil_append]
    exact lastAt_short z p

theorem pair_occurs (z : V) {u v : V} (p : G.Walk u v) {ef : Sym2 V × Sym2 V}
    (h : ef ∈ pairsAt z p) :
    ∃ j : ℕ, p.getVert (j+1)=z ∧ p.edges[j]?=some ef.1 ∧ p.edges[j+1]?=some ef.2 := by
  induction p with
  | nil => simp [pairsAt] at h
  | @cons a b c hab p ih =>
    cases p with
    | nil => simp [pairsAt] at h
    | @cons b c d hbc p =>
      rw [pairsAt,List.mem_append] at h
      rcases h with h | h
      · split_ifs at h with hz
        · simp only [List.mem_singleton] at h
          subst ef
          exact ⟨0,by simp [Walk.getVert_cons_succ,hz],by simp [Walk.edges_cons],
            by simp [Walk.edges_cons]⟩
        · simp at h
      · obtain ⟨j,hj,h1,h2⟩ := ih h
        refine ⟨j+1,?_⟩
        rw [Walk.getVert_cons_succ]
        exact ⟨hj,by simpa only [Walk.edges_cons,List.getElem?_cons_succ] using h1,
          by simpa only [Walk.edges_cons,List.getElem?_cons_succ] using h2⟩

end AntimagicResearch.RegularOdd
