import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailBatch

namespace AntimagicResearch.RegularEven
open SimpleGraph Set RegularOdd

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def EvenWalkGood (U : Set V) {u v : V} (p : G.Walk u v)
    (f : Sym2 V → ℕ) (T slack : ℕ) : Prop :=
  ∀ j e d, p.edges[j]? = some e → p.edges[j+1]? = some d →
    (p.getVert (j+1) ∈ U → f e + f d ≤ T+slack) ∧
    (p.getVert (j+1) ∉ U → T ≤ f e + f d)

theorem EvenWalkGood.congr {U : Set V} {u v : V} {p : G.Walk u v}
    {f g : Sym2 V → ℕ} {T slack : ℕ} (h : EvenWalkGood U p f T slack)
    (he : Set.EqOn f g p.edgeSet) : EvenWalkGood U p g T slack := by
  intro j e d h₁ h₂
  rw [←he (List.mem_of_getElem? h₁), ←he (List.mem_of_getElem? h₂)]
  exact h j e d h₁ h₂

theorem EvenWalkGood.of_walkGood {U : Set V} {u v : V} {p : G.Walk u v}
    {f : Sym2 V → ℕ} {T slack : ℕ} (h : WalkGood U p f T) :
    EvenWalkGood U p f T slack := by
  intro j e d h₁ h₂
  exact ⟨fun hz => (h j e d h₁ h₂).1 hz |>.trans (Nat.le_add_right ..),
    (h j e d h₁ h₂).2⟩

def wrapSum (t : Trail G) (f : Sym2 V → ℕ) : ℕ :=
  (t.p.edges.head?.map f).getD 0 + (t.p.edges.getLast?.map f).getD 0

theorem wrap_congr (t : Trail G) {f g : Sym2 V → ℕ}
    (he : Set.EqOn f g t.p.edgeSet) : wrapSum t f = wrapSum t g := by
  have h₁ : t.p.edges.head?.map f = t.p.edges.head?.map g := by
    apply Option.map_congr
    intro x hx
    exact he (List.mem_of_getElem? (by simpa only [List.head?_eq_getElem?] using hx))
  have h₂ : t.p.edges.getLast?.map f = t.p.edges.getLast?.map g := by
    apply Option.map_congr
    intro x hx
    exact he (List.mem_of_getElem? (by simpa only [List.getLast?_eq_getElem?] using hx))
  simp only [wrapSum,h₁,h₂]

variable (U W : Set V) (hUW : Disjoint U W)
variable (hB : ∀ {u v}, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (v ∈ U ∧ u ∈ W))

include hUW hB in
theorem closed_even (t : Trail G) (hc : t.first=t.last) :
    Even t.p.length := by
  by_contra h
  have hp := odd_end_side U W hUW hB t.p (Nat.not_even_iff_odd.mp h)
  rw [←hc] at hp
  tauto

include hUW hB in
theorem label_bad (s l : ℕ) (hs : 1 ≤ s) (t : Trail G)
    (hfit : s+t.p.length ≤ l+1) (hU : t.first∈U) (hc : t.first=t.last) :
    ∃ f : Sym2 V → ℕ,
      Set.BijOn f t.p.edgeSet (EdgeWindow.used false s l t.p.length) ∧
      EvenWalkGood U t.p f (s+l) 1 ∧ wrapSum t f ≤ s+l+1 := by
  let f := fun e => EdgeWindow.zig false s l (t.p.edges.idxOf e)
  have hZ := EdgeWindow.zig_split false s l t.p.length hs hfit
  have hh {e : Sym2 V} {j : ℕ} (he : t.p.edges[j]?=some e) :
      t.p.edges.idxOf e = j := by
    obtain ⟨hj,he'⟩ := List.getElem?_eq_some_iff.mp he
    rw [← he']
    exact t.isTrail.edges_nodup.idxOf_getElem j hj
  refine ⟨f,⟨?_,?_,?_⟩,?_,?_⟩
  · intro e he
    have hi := List.idxOf_lt_length_of_mem he
    rw [Walk.length_edges] at hi
    exact hZ.mapsTo hi
  · intro e he g hg heg
    have hie := List.idxOf_lt_length_of_mem he
    have hig := List.idxOf_lt_length_of_mem hg
    rw [Walk.length_edges] at hie hig
    exact (List.idxOf_inj he).mp (hZ.injOn hie hig heg)
  · intro n hn
    obtain ⟨j,hj,he⟩ := hZ.surjOn hn
    have hj' : j<t.p.edges.length := by rw [Walk.length_edges]; exact hj
    let e := t.p.edges[j]'hj'
    have hm : t.p.edges.idxOf e = j := t.isTrail.edges_nodup.idxOf_getElem j hj'
    exact ⟨e,List.getElem_mem _,by simpa only [f,hm] using he⟩
  · intro j e d he hd
    have h0 : f e=EdgeWindow.zig false s l j := by simp only [f,hh he]
    have h1 : f d=EdgeWindow.zig false s l (j+1) := by simp only [f,hh hd]
    have hj : j+1 < t.p.length := by
      obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hd
      simpa only [Walk.length_edges] using hj
    have hv := vert_side U W hUW hB t.p (j+1) (by omega)
    obtain ⟨heven,hodd⟩ := EdgeWindow.zig_pair_exact false s l j (by omega)
    rw [h0,h1]
    by_cases he : j % 2=0
    · have hn : t.p.getVert (j+1) ∉ U := by
        intro hm
        have hm' := hv.mp hm
        simp [show (j+1) % 2≠0 by omega,hU] at hm'
      have hh' := heven he
      exact ⟨fun hz => (hn hz).elim,fun _ => hh'.ge⟩
    · have hm : t.p.getVert (j+1) ∈ U := hv.mpr (by simp [show (j+1) % 2=0 by omega,hU])
      have hE : EdgeWindow.zig false s l j + EdgeWindow.zig false s l (j+1) = s+l+1 :=
        hodd (by omega)
      exact ⟨fun _ => hE.le,fun h => (h hm).elim⟩
  · obtain ⟨a,ha⟩ := even_iff_exists_two_mul.mp (closed_even U W hUW hB t hc)
    have hpos : 0 < t.p.length := Walk.not_nil_iff_lt_length.mp t.notNil
    have h₀ : 0 < t.p.edges.length := by simpa only [Walk.length_edges] using hpos
    have h₁ : t.p.length-1 < t.p.edges.length := by rw [Walk.length_edges]; omega
    let e := t.p.edges[0]'h₀
    let d := t.p.edges[t.p.length-1]'h₁
    have he : t.p.edges.head? = some e := by
      rw [List.head?_eq_getElem?]
      exact List.getElem?_eq_some_iff.mpr ⟨h₀,rfl⟩
    have hd : t.p.edges.getLast? = some d := by
      rw [List.getLast?_eq_getElem?,Walk.length_edges]
      exact List.getElem?_eq_some_iff.mpr ⟨h₁,rfl⟩
    have he' : t.p.edges.idxOf e = 0 := t.isTrail.edges_nodup.idxOf_getElem _ _
    have hd' : t.p.edges.idxOf d = t.p.length-1 := t.isTrail.edges_nodup.idxOf_getElem _ _
    simp only [wrapSum,he,hd,Option.map_some,Option.getD_some,f,he',hd',
      EdgeWindow.zig,EdgeWindow.highBit]
    norm_num only [Bool.false_eq_true,ite_false]
    rw [ite_eq_left (show (t.p.length-1) % 2=1 by omega)]
    norm_num
    omega

def EvenPacked (U : Set V) (Bad : Trail G → Prop) [DecidablePred Bad]
    (A : List (Trail G)) (D : Set ℕ) (T : ℕ) : Prop :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f (trailSet A) D ∧
    ∀ t∈A, EvenWalkGood U t.p f T (if Bad t then 1 else 0) ∧
      (Bad t → wrapSum t f ≤ T+1)

theorem EvenPacked.append {U : Set V} {Bad : Trail G → Prop} [DecidablePred Bad]
    {A B : List (Trail G)} {D E : Set ℕ} {T : ℕ}
    (hND : (bag G (A++B)).Nodup) (hDE : Disjoint D E)
    (hA : EvenPacked U Bad A D T) (hB : EvenPacked U Bad B E T) :
    EvenPacked U Bad (A++B) (D∪E) T := by
  classical
  have hh : (bag G A).Disjoint (bag G B) :=
    (List.nodup_append'.mp (by simpa only [bag_append] using hND)).2.2
  have hAB : Disjoint (trailSet A) (trailSet B) := Set.disjoint_left.mpr hh
  obtain ⟨f,hf,hf'⟩ := hA
  obtain ⟨g,hg,hg'⟩ := hB
  let q := (trailSet A).piecewise f g
  have hq₁ : EqOn f q (trailSet A) := fun _ h => (Set.piecewise_eq_of_mem _ _ _ h).symm
  have hq₂ : EqOn g q (trailSet B) := fun _ h =>
    (Set.piecewise_eq_of_notMem _ _ _ (fun h' => Set.disjoint_left.mp hAB h' h)).symm
  have hb₁ := hf.congr hq₁
  have hb₂ := hg.congr hq₂
  have hq : InjOn q (trailSet A ∪ trailSet B) := by
    intro e he a ha h
    rcases he with he | he <;> rcases ha with ha | ha
    · exact hb₁.injOn he ha h
    · exact False.elim (Set.disjoint_left.mp hDE (hb₁.mapsTo he) (h.symm ▸ hb₂.mapsTo ha))
    · exact False.elim (Set.disjoint_left.mp hDE (hb₁.mapsTo ha) (h ▸ hb₂.mapsTo he))
    · exact hb₂.injOn he ha h
  have hs : trailSet (A++B) = trailSet A ∪ trailSet B := by
    ext e; simp [trailSet,bag_append]
  refine ⟨q,hs.symm ▸ hb₁.union hb₂ hq,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ha | hb
  · have he : EqOn f q t.p.edgeSet := fun _ h => hq₁ (edge_mem_trailSet ha h)
    exact ⟨(hf' t ha).1.congr he, fun h => wrap_congr t he ▸ (hf' t ha).2 h⟩
  · have he : EqOn g q t.p.edgeSet := fun _ h => hq₂ (edge_mem_trailSet hb h)
    exact ⟨(hg' t hb).1.congr he, fun h => wrap_congr t he ▸ (hg' t hb).2 h⟩

include hUW hB in
theorem label_bad_prefix (Bad : Trail G → Prop) [DecidablePred Bad]
    (A B : List (Trail G)) (s l : ℕ) (hs : 1 ≤ s)
    (hLen : s+(bag G (A++B)).length=l+1) (hND : (bag G (A++B)).Nodup)
    (hA : ∀ t∈A, Bad t ∧ t.first=t.last ∧ t.first∈U)
    (hB' : ∀ t∈B, ¬Bad t) :
    EvenPacked U Bad (A++B) (Icc s l) (s+l) := by
  induction A generalizing s l with
  | nil =>
    obtain ⟨f,hf,hg⟩ := label_trail_batch U W hUW hB B s l hs hLen hND
    exact ⟨f,hf,fun t ht => ⟨EvenWalkGood.of_walkGood (hg t ht),fun h => (hB' t ht h).elim⟩⟩
  | cons t A ih =>
    obtain ⟨hb,hclose,hu⟩ := hA t (by simp)
    obtain ⟨a,ha⟩ := even_iff_exists_two_mul.mp (closed_even U W hUW hB t hclose)
    change s+(bag G (t::(A++B))).length=l+1 at hLen
    rw [length_bag_cons,ha] at hLen
    have hfit : s+t.p.length ≤ l+1 := by omega
    have hf : s+a+(bag G (A++B)).length=l-a+1 := by omega
    have hsl : s+a+(l-a)=s+l := by omega
    have hD : (bag G (A++B)).Nodup :=
      (List.nodup_append'.mp (show (t.edges G++bag G (A++B)).Nodup from hND)).2.1
    have hrr : EdgeWindow.remaining false s l t.p.length = Icc (s+a) (l-a) := by
      rw [ha,EdgeWindow.even_remaining]
    have htail := ih (s+a) (l-a) (by omega) hf hD (fun u hu => hA u (by simp [hu]))
    rw [hsl,←hrr] at htail
    obtain ⟨f,hf,hgood,hwrap⟩ := label_bad U W hUW hB s l hs t hfit hu hclose
    have hst : trailSet [t] = t.p.edgeSet := by ext e; simp [trailSet,bag,Trail.edges]
    have hhead : EvenPacked U Bad [t] (EdgeWindow.used false s l t.p.length) (s+l) := by
      refine ⟨f,hst.symm ▸ hf,?_⟩
      intro u ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨by simpa only [ite_eq_left hb] using hgood, fun _ => hwrap⟩
    obtain ⟨hd,he⟩ := EdgeWindow.used_remaining false s l t.p.length hs hfit
    have hh := EvenPacked.append (A:=[t]) (B:=A++B) hND hd hhead htail
    rwa [he] at hh

include hUW hB in
theorem label_trails (Q : List (Trail G)) (Bad : Trail G → Prop) [DecidablePred Bad]
    (s l : ℕ) (hs : 1 ≤ s) (hLen : s+(bag G Q).length=l+1) (hND : (bag G Q).Nodup)
    (hBad : ∀ t∈Q, Bad t → t.first=t.last ∧ t.first∈U) :
    EvenPacked U Bad Q (Icc s l) (s+l) := by
  let b (t : Trail G) := decide (Bad t)
  let A := Q.filter b
  let B := Q.filter (fun t => !b t)
  have hp : (A++B).Perm Q := List.filter_append_perm b Q
  have he := hp.flatMap_right (Trail.edges G)
  have ⟨f,hf,hgood⟩ := label_bad_prefix U W hUW hB Bad A B s l hs
    (by simpa only [bag,he.length_eq] using hLen)
    (he.nodup_iff.mpr hND)
    (by intro t ht; obtain ⟨hm,hb⟩ := List.mem_filter.mp ht
        have h : Bad t := of_decide_eq_true hb
        exact ⟨h,hBad t hm h⟩)
    (by intro t ht; simpa only [b,Bool.not_eq_true',decide_eq_false_iff_not] using (List.mem_filter.mp ht).2)
  have hEq : trailSet (A++B)=trailSet Q := Set.ext (fun _ => he.mem_iff)
  exact ⟨f,hEq ▸ hf,fun t ht => hgood t (hp.mem_iff.mpr ht)⟩

end AntimagicResearch.RegularEven
