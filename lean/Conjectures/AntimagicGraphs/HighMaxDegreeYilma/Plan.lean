import Conjectures.AntimagicGraphs.HighMaxDegreeYilma.Rank
namespace Hub19
open Finset Classical SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def rest (r : V) := (univ : Finset V).erase r
@[simp] theorem mem_rest {r x : V} : x ∈ rest r ↔ x ≠ r := by simp [rest]
def kids (p : V → V) (r v : V) := (rest r).filter fun x => p x = v
def line (p : V → V) (x : V) := s(x,p x)
def off (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :=
  rest r \ G.neighborFinset r

variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

@[simp] theorem mem_off {x : V} : x ∈ off G r ↔ x ≠ r ∧ ¬G.Adj r x := by
  simp [off]

inductive Shape (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) : Prop
  | zero (e : off G r = ∅)
  | one (x : V) (e : off G r = {x}) (a : G.Adj r (p x))
  | two (x y : V) (e : off G r = {x,y}) (n : x ≠ y)
      (a : G.Adj r (p x)) (b : G.Adj r (p y)) (d : p x ≠ p y)
  | link (x y : V) (e : off G r = {x,y}) (n : x ≠ y)
      (a : p x = y) (b : G.Adj r (p y)) (d : G.degree x ≤ 2)
  | twin (x y : V) (e : off G r = {x,y}) (n : x ≠ y)
      (a : G.Adj r (p x)) (b : p x = p y) (d : G.degree x = 1) (f : G.degree y = 1)

structure Plan (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) : Prop where
  adj : ∀ x ∈ rest r, G.Adj x (p x)
  star : ∀ x ∈ rest r, (p x = r ↔ G.Adj r x)
  shape : Shape G r p

theorem off_pair {x y : V} (e : off G r = {x,y}) :
    (x ≠ r ∧ ¬G.Adj r x) ∧ (y ≠ r ∧ ¬G.Adj r y) :=
  ⟨mem_off.mp (by simp [e]),mem_off.mp (by simp [e])⟩

theorem Plan.no_back (P : Plan G r p) {x y : V} (hx : x ∈ rest r) (hy : y ∈ rest r)
    (a : p x = y) (b : p y = x) : False := by
  have h (x y) (hx : x ∈ rest r) (hy : y ∈ rest r) (a : p x = y) : x ∈ off G r :=
    mem_off.mpr ⟨mem_rest.mp hx,fun e => mem_rest.mp hy (a.symm.trans ((P.star x hx).mpr e))⟩
  have hx' := h x y hx hy a
  have hy' := h y x hy hx b
  have ne : x ≠ y := by simpa [a] using (P.adj x hx).ne
  have hnx := (mem_off.mp hx').2
  have hny := (mem_off.mp hy').2
  cases P.shape with
  | zero e => simp [e] at hx'
  | one z e => simp [e] at hx' hy'; exact ne (hx'.trans hy'.symm)
  | two u v e _ hu hv _ =>
    rw [e,mem_insert,mem_singleton] at hx'
    grind
  | link u v e _ _ hv _ =>
    simp only [e,mem_insert,mem_singleton] at hx' hy'
    grind
  | twin u v e _ hu hv _ _ =>
    simp only [e,mem_insert,mem_singleton] at hx'
    grind

theorem Plan.kids_eq (P : Plan G r p) {v : V} (hv : v ≠ r) :
    kids p r v = (off G r).filter fun x => p x = v := by
  ext x
  simp only [kids,mem_filter,off,mem_sdiff,mem_neighborFinset]
  exact ⟨fun ⟨hx,e⟩ => ⟨⟨hx,fun h => hv (e.symm.trans ((P.star _ hx).mpr h))⟩,e⟩,
    fun ⟨⟨hx,_⟩,e⟩ => ⟨hx,e⟩⟩

theorem Plan.hub (P : Plan G r p) : kids p r r = G.neighborFinset r := by
  ext x
  rw [kids,mem_filter,mem_neighborFinset]
  exact ⟨fun ⟨hx,e⟩ => (P.star _ hx).mp e,fun h =>
    ⟨mem_rest.mpr h.ne.symm,(P.star _ (mem_rest.mpr h.ne.symm)).mpr h⟩⟩

theorem off_size (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (rest r).card = G.degree r + (off G r).card := by
  have h : G.neighborFinset r ⊆ rest r :=
    fun _ hx => mem_rest.mpr ((G.mem_neighborFinset _ _).mp hx).ne.symm
  rw [off,card_sdiff_of_subset h,←card_neighborFinset_eq_degree]
  have := card_le_card h
  omega

theorem meets (h : G.Connected) (hs : (off G r).Nonempty) :
    ∃ y ∈ off G r, ∃ a, G.Adj r a ∧ G.Adj y a := by
  by_contra! he
  have closed (x y : V) (hx : x ∈ off G r) (hxy : G.Adj x y) : y ∈ off G r := by
    have hx' := mem_off.mp hx
    exact mem_off.mpr ⟨fun e => hx'.2 (e ▸ hxy.symm),fun hh => he x hx y hh hxy⟩
  have walk {x y : V} (q : G.Walk x y) (hx : x ∈ off G r) : y ∈ off G r := by
    induction q with
    | nil => exact hx
    | @cons x a y ha q ih => exact ih (closed _ _ hx ha)
  obtain ⟨x,hx⟩ := hs
  exact (h x r).elim fun q => (mem_off.mp (walk q hx)).1 rfl

theorem make_plan (q : V → V) (had : ∀ x ∈ off G r, G.Adj x (q x))
    (hs : ∀ p : V → V, (∀ x ∈ off G r, p x = q x) → Shape G r p) :
    ∃ p, Plan G r p := by
  let p := fun v => if v ∈ off G r then q v else r
  refine ⟨p,?_,?_,hs p (fun x hx => ite_eq_left hx)⟩
  · intro x hx
    by_cases h : G.Adj r x
    · simpa [p,h] using h.symm
    · have he := mem_off.mpr ⟨mem_rest.mp hx,h⟩
      rw [show p x = q x from ite_eq_left he]
      exact had _ he
  · intro x hx
    by_cases h : G.Adj r x
    · simp [p,h]
    · have he := mem_off.mpr ⟨mem_rest.mp hx,h⟩
      have hn : q x ≠ r := fun e => h (e ▸ (had _ he).symm)
      simp only [p,ite_eq_left he]
      exact iff_of_false hn h

theorem build_two {x y a b : V} (e : off G r = {x,y}) (n : x ≠ y)
    (xa : G.Adj x a) (yb : G.Adj y b) (ha : G.Adj r a) (hb : G.Adj r b)
    (d : a ≠ b) : ∃ p, Plan G r p := by
  apply make_plan (fun i => if i = x then a else b)
  · intro i hi
    simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with hi|hi <;> subst i <;> simp [n.symm,xa,yb]
  · intro p hp
    have ax : p x = a := by simpa using hp x (by simp [e])
    have by' : p y = b := by simpa [n.symm] using hp y (by simp [e])
    exact .two x y e n (ax.symm ▸ ha) (by'.symm ▸ hb) (by rwa [ax,by'])

theorem pair_plan (h : G.Connected) {x y a : V} (e : off G r = {x,y}) (n : x ≠ y)
    (ha : G.Adj r a) (ya : G.Adj y a) : ∃ p, Plan G r p := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := off_pair e
  by_cases hb : ∃ b, G.Adj r b ∧ G.Adj x b ∧ b ≠ a
  · obtain ⟨b,hrb,hxb,hba⟩ := hb
    exact build_two e n hxb ya hrb ha hba
  have hsub (v) (hv : G.Adj x v) : v = a ∨ v = y := by
    by_cases hr : G.Adj r v
    · exact Or.inl (Classical.byContradiction fun g => hb ⟨v,hr,hv,g⟩)
    have hvr : v ≠ r := fun e => hx' (e ▸ hv.symm)
    have hv' := mem_off.mpr ⟨hvr,hr⟩
    simp only [e,mem_insert,mem_singleton] at hv'
    exact Or.inr (hv'.resolve_left hv.ne.symm)
  by_cases he : G.Adj x y
  · have hd : G.degree x ≤ 2 := by
      rw [←card_neighborFinset_eq_degree]
      exact (card_le_card (show G.neighborFinset x ⊆ {a,y} from fun v hv => by
        simpa using hsub v ((G.mem_neighborFinset _ _).mp hv))).trans card_le_two
    apply make_plan (fun i => if i = x then y else a)
    · intro i hi
      simp only [e,mem_insert,mem_singleton] at hi
      rcases hi with hi|hi <;> subst i <;> simp [n.symm,he,ya]
    · intro p hp
      have hpx : p x = y := by simpa using hp x (by simp [e])
      have hpy : p y = a := by simpa [n.symm] using hp y (by simp [e])
      exact .link x y e n hpx (by rwa [hpy]) hd
  have subx (v) (hv : G.Adj x v) : v = a :=
    (hsub _ hv).resolve_right (fun h => he (h ▸ hv))
  obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj _).mp ((h x r).degree_pos_left hx)
  have xa : G.Adj x a := subx v hv ▸ hv
  by_cases hc : ∃ b, G.Adj r b ∧ G.Adj y b ∧ a ≠ b
  · obtain ⟨b,hrb,hyb,hab⟩ := hc
    exact build_two e n xa hyb ha hrb hab
  have suby (v) (hv : G.Adj y v) : v = a := by
    by_cases hr : G.Adj r v
    · exact (Classical.byContradiction fun g => hc ⟨v,hr,hv,Ne.symm g⟩)
    have hvr : v ≠ r := fun e => hy' (e ▸ hv.symm)
    have hv' := mem_off.mpr ⟨hvr,hr⟩
    simp only [e,mem_insert,mem_singleton] at hv'
    exact (he ((hv'.resolve_right hv.ne.symm) ▸ hv.symm)).elim
  have ds (z : V) (hz : G.Adj z a) (hs : ∀ i, G.Adj z i → i = a) : G.degree z = 1 := by
    have hh : G.neighborFinset z = {a} := by
      ext i
      rw [mem_neighborFinset,mem_singleton]
      exact ⟨hs i,fun e => e.symm ▸ hz⟩
    rw [←card_neighborFinset_eq_degree,hh,card_singleton]
  apply make_plan (fun _ => a)
  · intro i hi
    simp only [e,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  · intro p hp
    have hpx := hp x (by simp [e])
    have hpy := hp y (by simp [e])
    exact .twin x y e n (by rwa [hpx]) (hpx.trans hpy.symm) (ds x xa subx) (ds y ya suby)

theorem get_plan (h : G.Connected) (hc : (off G r).card ≤ 2) :
    ∃ p, Plan G r p := by
  by_cases he : off G r = ∅
  · exact make_plan (fun _ => r) (by simp [he]) (fun _ _ => .zero he)
  obtain ⟨y,hy,a,ha,ya⟩ := meets h (nonempty_iff_ne_empty.mpr he)
  by_cases hc' : (off G r).card = 2
  · have he' : ((off G r).erase y).card = 1 := by rw [card_erase_of_mem hy,hc']
    obtain ⟨x,hx⟩ := card_eq_one.mp he'
    have hxy : x ≠ y := (mem_erase.mp (by rw [hx]; simp : x ∈ (off G r).erase y)).1
    have e : off G r = {x,y} := by
      calc
        _ = insert y ((off G r).erase y) := (insert_erase hy).symm
        _ = _ := by rw [hx]; ext z; simp [or_comm]
    exact pair_plan h e hxy ha ya
  have hh : off G r = {y} := eq_singleton_iff_unique_mem.mpr
    ⟨hy,fun z hz => card_le_one.mp (by omega : (off G r).card ≤ 1) z hz y hy⟩
  apply make_plan (fun _ => a)
  · simpa [hh] using ya
  · intro p hp
    exact .one y hh (by rw [hp y hy]; exact ha)

def out (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V)
    (L : V → ℕ) (v : V) := ∑ x ∈ off G r, if v = p x then L x else 0

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : V → V) (L : V → ℕ) :=
  ∀ v ∈ rest r,
    (out G r p L v ≤ 3 ∨ (kids p r v).card ≤ 1) ∧
    out G r p L v ≤ (if G.Adj r v then (rest r).card else G.degree r)

theorem single_cap (L : V → ℕ)
    (h : ∀ v ∈ rest r, out G r p L v ≤ 3 ∨
      ((kids p r v).card ≤ 1 ∧ out G r p L v ≤
        (if G.Adj r v then (rest r).card else G.degree r)))
    (hd : 4 ≤ G.degree r) : Bound G r p L := by
  intro v hv
  rcases h v hv with hh|⟨hh,hu⟩
  · have := off_size G r
    exact ⟨Or.inl hh,by split <;> omega⟩
  · exact ⟨Or.inr hh,hu⟩

theorem two_rank (S : Finset V) (H : V → ℕ) (x y a b : V)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x ≠ y) :
    ∃ L, Proper S (fun v => H v + (if v = a then L x else 0) +
      (if v = b then L y else 0)) L := by
  rcases le_total (H x) (H y) with h|h
  · exact two_ordered S H x y a b ha hb hab hxa hxb hya hyb hxy h
  · obtain ⟨L,hl⟩ := two_ordered S H y x b a hb ha hab.symm hyb hya hxb hxa hxy.symm h
    refine ⟨L,?_⟩
    convert hl using 2
    exact add_right_comm _ _ _

theorem Plan.sorted (P : Plan G r p) (hd : 4 ≤ G.degree r)
    (H : V → ℕ) (hleaf : ∀ x ∈ rest r, G.degree x = 1 → H x = 0)
    (hpath : ∀ x ∈ rest r, G.degree x ≤ 2 → kids p r x = ∅ → ∀ y ∈ rest r,
     (kids p r y).Nonempty → H x ≤ H y) :
    ∃ L, Proper (rest r) (fun v => H v + out G r p L v) L ∧ Bound G r p L := by
  have cap (L : V → ℕ) (x y : V) (e : off G r = {x,y}) (n : x ≠ y)
      (hne : p x ≠ p y)
      (h₁ : L x ≤ (if G.Adj r (p x) then (rest r).card else G.degree r))
      (h₂ : L y ≤ (if G.Adj r (p y) then (rest r).card else G.degree r)) :
      Bound G r p L := by
    apply single_cap L _ hd
    intro v hv
    rw [P.kids_eq (mem_rest.mp hv),out,e,sum_pair n]
    by_cases hx : v = p x
    · subst v
      exact Or.inr ⟨by apply card_le_one.mpr; simp only [mem_filter,mem_insert,mem_singleton]; grind,by simpa [hne] using h₁⟩
    by_cases hy : v = p y
    · subst v
      exact Or.inr ⟨by apply card_le_one.mpr; simp only [mem_filter,mem_insert,mem_singleton]; grind,by simpa [hne.symm] using h₂⟩
    · exact Or.inl (by simp [hx,hy])
  cases P.shape with
  | zero e =>
    let L := rank (rest r) H (fun _ => 0)
    exact ⟨L,by simpa [out,e,L] using rank_ok (rest r) H (fun _ => 0),
      single_cap L (fun v _ => Or.inl (by simp [out,e])) hd⟩
  | one x e a =>
    have hx := mem_off.mp (show x ∈ off G r by simp [e])
    have nx := (P.adj x (mem_rest.mpr hx.1)).ne
    obtain ⟨T,i,hi,_⟩ := one_rank (rest r) H (mem_rest.mpr a.ne.symm) nx
    let L := rank (rest r) (liftAt H (p x) i) T
    have ok := rank_ok (rest r) (liftAt H (p x) i) T
    have hl : L x = i := hi
    refine ⟨L,?_,single_cap L ?_ hd⟩
    · simp only [out,e,sum_singleton,hl]
      exact ok
    · intro v hv
      by_cases h : v = p x
      · subst v
        exact Or.inr ⟨by rw [P.kids_eq (mem_rest.mp hv),e]; exact (card_filter_le _ _).trans (by simp),
          by simpa only [out,e,sum_singleton,ite_true,ite_eq_left a,L] using
            (ok.1 x (mem_rest.mpr hx.1)).2⟩
      · exact Or.inl (by simp [out,e,h])
  | two x y e n a b d =>
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := off_pair e
    obtain ⟨L,ok⟩ := two_rank (rest r) H x y (p x) (p y)
      (mem_rest.mpr a.ne.symm) (mem_rest.mpr b.ne.symm) d
      (fun h => hx' (h.symm ▸ a)) (fun h => hx' (h.symm ▸ b))
      (fun h => hy' (h.symm ▸ a)) (fun h => hy' (h.symm ▸ b)) n
    refine ⟨L,by simpa only [out,e,sum_pair n,add_assoc] using ok,cap L x y e n d ?_ ?_⟩
    · rw [ite_eq_left a]
      exact (ok.1 _ (mem_rest.mpr hx)).2
    · rw [ite_eq_left b]
      exact (ok.1 _ (mem_rest.mpr hy)).2
  | link x y e n a b d =>
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := off_pair e
    have hyb : y ≠ p y := (P.adj y (mem_rest.mpr hy)).ne
    have hxb : x ≠ p y := fun h => hx' (h.symm ▸ b)
    have l := hpath x (mem_rest.mpr hx) d (by
      rw [P.kids_eq hx,e]
      simp [filter_insert,a,n.symm,hxb.symm])
    obtain ⟨L,ok,lc⟩ := chain_rank (rest r) H (mem_rest.mpr b.ne.symm)
      (mem_rest.mpr hx) (mem_rest.mpr hy) hyb hxb n
      (l _ (mem_rest.mpr b.ne.symm) ⟨y,mem_filter.mpr ⟨mem_rest.mpr hy,rfl⟩⟩)
      (l _ (mem_rest.mpr hy) ⟨x,mem_filter.mpr ⟨mem_rest.mpr hx,a⟩⟩)
    refine ⟨L,by simp only [out,e,sum_pair n,a,←add_assoc];exact ok,
      cap L x y e n (by rwa [a]) ?_ ?_⟩
    · rw [a,ite_eq_right hy']
      have h := off_size G r
      rw [e,card_pair n] at h
      omega
    · rw [ite_eq_left b]
      exact (ok.1 _ (mem_rest.mpr hy)).2
  | twin x y e n a b d f =>
    obtain ⟨⟨hx,_⟩,hy,_⟩ := off_pair e
    obtain ⟨L,ok,lc⟩ := twins_rank (rest r) H (mem_rest.mpr hx) (mem_rest.mpr hy)
      (P.adj x (mem_rest.mpr hx)).ne (by rw [b]; exact (P.adj y (mem_rest.mpr hy)).ne)
      n (hleaf x (mem_rest.mpr hx) d) (hleaf y (mem_rest.mpr hy) f)
    refine ⟨L,?_,single_cap L ?_ hd⟩
    · have he (v : V) : H v + out G r p L v = liftAt H (p x) (L x + L y) v := by
        rw [out,e,sum_pair n,b,liftAt]
        split <;> simp
      simp only [he]
      exact ok
    · intro v hv
      left
      rw [out,e,sum_pair n,b]
      split <;> omega

end
end Hub19
