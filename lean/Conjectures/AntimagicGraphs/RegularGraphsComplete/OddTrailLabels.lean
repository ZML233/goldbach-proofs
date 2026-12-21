import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddVisits
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddWindows

namespace AntimagicResearch.RegularOdd
open SimpleGraph Set

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable (U W : Set V)
variable (hUW : Disjoint U W)
variable (hB : ∀ {u v}, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (v ∈ U ∧ u ∈ W))

include hUW hB in
theorem alternate {u v : V} (h : G.Adj u v) : v ∈ U ↔ u ∉ U := by
  rcases hB h with h | h
  · have hn : v ∉ U := fun hv => Set.disjoint_left.mp hUW hv h.2
    simp [h.1,hn]
  · have hn : u ∉ U := fun hu => Set.disjoint_left.mp hUW hu h.2
    simp [h.1,hn]

include hUW hB in
theorem vert_side {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    p.getVert i ∈ U ↔ if i % 2=0 then u ∈ U else u ∉ U := by
  induction p generalizing i with
  | nil =>
    have h0 : i=0 := by simpa using hi
    subst i
    simp
  | @cons a b c ha p ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Walk.getVert_cons_succ]
      rw [ih i (by simpa only [Walk.length_cons,Nat.succ_le_succ_iff] using hi)]
      have h := alternate U W hUW hB ha
      by_cases hm : i % 2=0
      · have hm' : ¬(i+1) % 2=0 := by omega
        simp [hm,hm',h,Nat.succ_eq_add_one]
      · have hm' : (i+1) % 2=0 := by omega
        simp [hm,hm',h,Nat.succ_eq_add_one]

include hUW hB in
theorem odd_end_side {u v : V} (p : G.Walk u v) (ho : Odd p.length) :
    v ∈ U ↔ u ∉ U := by
  have h := vert_side U W hUW hB p p.length le_rfl
  have hm : p.length % 2 ≠ 0 := by
    rcases ho with ⟨k,hk⟩
    omega
  simpa [hm] using h

def WalkGood {u v : V} (p : G.Walk u v) (f : Sym2 V → ℕ) (bound : ℕ) : Prop :=
  ∀ j e d, p.edges[j]?=some e → p.edges[j+1]?=some d →
    (p.getVert (j+1) ∈ U → f e+f d ≤ bound) ∧ (p.getVert (j+1) ∉ U → bound ≤ f e+f d)

theorem WalkGood.congr {u v : V} {p : G.Walk u v} {f g : Sym2 V → ℕ} {bound : ℕ}
    (h : WalkGood U p f bound) (he : Set.EqOn f g p.edgeSet) : WalkGood U p g bound := by
  intro j a b ha hb
  have h1 : a  ∈  p.edges := List.mem_of_getElem? ha
  have h2 : b  ∈  p.edges := List.mem_of_getElem? hb
  rw [← he h1, ← he h2]
  exact h j a b ha hb

theorem WalkGood.reverse {u v : V} {p : G.Walk u v} {f : Sym2 V → ℕ} {bound : ℕ}
    (h : WalkGood U p.reverse f bound) : WalkGood U p f bound := by
  intro j a b ha hb
  have hj : j + 1 < p.length := by
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hb
    simpa only [Walk.length_edges] using hj
  let i := p.length-(j+2)
  have hi₀ : i+(j+1)+1=p.edges.length := by rw [Walk.length_edges]; dsimp [i]; omega
  have hi₁ : i+1+j+1=p.edges.length := by omega
  have h0 : p.reverse.edges[i]?=some b := by
    rw [Walk.edges_reverse,List.getElem?_reverse' hi₀,hb]
  have h1 : p.reverse.edges[i+1]?=some a := by
    rw [Walk.edges_reverse,List.getElem?_reverse' hi₁,ha]
  have h' := h i b a h0 h1
  have hs : p.length-(i+1)=j+1 := by dsimp [i]; omega
  simpa only [Walk.getVert_reverse,hs,Nat.add_comm (f b) (f a)] using h'

include hUW hB in
/-- The condition with slack is needed only for the second, low-start
trail of a paired odd block. -/
theorem label_single (s l bound : ℕ) (hs : 1 ≤ s) (t : Trail G)
    (hfit : s+t.p.length ≤ l+1) (b : Bool)
    (hb : (b=true ↔ t.first ∈ U))
    (hbound : bound=s+l ∨ (b=false ∧ bound=s+l+1)) :
    ∃ f : Sym2 V → ℕ,
      Set.BijOn f t.p.edgeSet (EdgeWindow.used b s l t.p.length) ∧
      WalkGood U t.p f bound := by
  let f := fun e => EdgeWindow.zig b s l (t.p.edges.idxOf e)
  have hB' := EdgeWindow.zig_split b s l t.p.length hs hfit
  have hh {e : Sym2 V} {j : ℕ} (he : t.p.edges[j]?=some e) :
      t.p.edges.idxOf e = j := by
    obtain ⟨hj,he'⟩ := List.getElem?_eq_some_iff.mp he
    rw [← he']
    exact t.isTrail.edges_nodup.idxOf_getElem j hj
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro e he
    have hi := List.idxOf_lt_length_of_mem he
    rw [Walk.length_edges] at hi
    exact hB'.mapsTo hi
  · intro e he g hg heg
    have hie := List.idxOf_lt_length_of_mem he
    have hig := List.idxOf_lt_length_of_mem hg
    have hm := hB'.injOn (show t.p.edges.idxOf e  ∈  Iio t.p.length from t.p.length_edges ▸ hie)
      (show t.p.edges.idxOf g  ∈  Iio t.p.length from t.p.length_edges ▸ hig) heg
    exact (List.idxOf_inj he).mp hm
  · intro n hn
    obtain ⟨j,hj,he⟩ := hB'.surjOn hn
    have hj' : j<t.p.edges.length := by rw [Walk.length_edges]; exact hj
    let e := t.p.edges[j]'hj'
    have hm : t.p.edges.idxOf e = j := t.isTrail.edges_nodup.idxOf_getElem j hj'
    exact ⟨e,List.getElem_mem _,by simpa only [f,hm] using he⟩
  · intro j e d he hd
    have h0 : f e=EdgeWindow.zig b s l j := by simp only [f,hh he]
    have h1 : f d=EdgeWindow.zig b s l (j+1) := by simp only [f,hh hd]
    have hj : j + 1 < t.p.length := by
      obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hd
      simpa only [Walk.length_edges] using hj
    have hj' : (j+1)/2 ≤ l := by omega
    have hv := vert_side U W hUW hB t.p (j+1) (by omega)
    cases b with
    | false =>
      have hf : t.first ∉ U := by simpa using hb
      have hC : bound = s+l ∨ bound = s+l+1 := by simpa using hbound
      obtain ⟨hEven,hOdd⟩ := EdgeWindow.zig_pair_exact false s l j hj'
      by_cases hc : j % 2 = 0
      · have hc' : (j+1) % 2 ≠ 0 := by omega
        have hm := hv.mpr (by simp [hc',hf])
        have hE := hEven hc
        refine ⟨fun _ => ?_,fun hh => (hh hm).elim⟩
        omega
      · have hc' : (j+1) % 2 = 0 := by omega
        have hm : t.p.getVert (j+1) ∉ U := fun he => hf (by simpa [hc'] using hv.mp he)
        have hO : EdgeWindow.zig false s l j + EdgeWindow.zig false s l (j+1) = s+l+1 :=
          hOdd (by omega)
        refine ⟨fun hh => (hm hh).elim,fun _ => ?_⟩
        omega
    | true =>
      have hf : t.first ∈ U := by simpa using hb
      have hC : bound = s+l := by simpa using hbound
      obtain ⟨hEven,hOdd⟩ := EdgeWindow.zig_pair_exact true s l j hj'
      by_cases hc : j % 2 = 0
      · have hc' : (j+1) % 2 ≠ 0 := by omega
        have hm : t.p.getVert (j+1) ∉ U := fun he => (by simpa [hc'] using hv.mp he : t.first ∉ U) hf
        have hE := hEven hc
        refine ⟨fun hh => (hm hh).elim,fun _ => ?_⟩
        omega
      · have hc' : (j+1) % 2 = 0 := by omega
        have hm := hv.mpr (by simp [hc',hf])
        have hO : EdgeWindow.zig true s l j + EdgeWindow.zig true s l (j+1)+1=s+l :=
          hOdd (by omega)
        refine ⟨fun _ => ?_,fun hh => (hh hm).elim⟩
        omega

end AntimagicResearch.RegularOdd
