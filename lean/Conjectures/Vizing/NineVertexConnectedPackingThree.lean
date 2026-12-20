import Conjectures.Vizing.OneCenterPackingDeficitTable

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace OrderNine

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def A (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)
def N (G : SimpleGraph V) (x : V) := insert x (A G x)
def O (G : SimpleGraph V) (x : V) := univ \ N G x

def Meet (G : SimpleGraph V) (x y : V) := ∃ z, x ∈ N G z ∧ y ∈ N G z
def NoPack (G : SimpleGraph V) := ∀ x y z, Meet G x y ∨ Meet G x z ∨ Meet G y z
def Four (G : SimpleGraph V) := ∀ S : Finset V, S.card ≤ 3 → ∃ v, ∀ u ∈ S, v ∉ N G u

variable {x y z : V}

lemma memA : y ∈ A G x ↔ G.Adj x y := by simp [A]
lemma memN : y ∈ N G x ↔ y = x ∨ G.Adj x y := by rw [N,mem_insert,memA]
lemma memO : y ∈ O G x ↔ y ∉ N G x := by simp [O]
lemma selfN (G : SimpleGraph V) (x : V) : x ∈ N G x := mem_insert_self _ _
lemma selfA (G : SimpleGraph V) (x : V) : x ∉ A G x := by simp [memA]
lemma subAN (G : SimpleGraph V) (x : V) : A G x ⊆ N G x := subset_insert _ _
lemma swapN : y ∈ N G x ↔ x ∈ N G y := by rw [memN,memN,eq_comm,adj_comm]
lemma swapA : y ∈ A G x ↔ x ∈ A G y := by rw [memA,memA,adj_comm]
lemma meetSymm (h : Meet G x y) : Meet G y x := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,hb,ha⟩
lemma meetSelf (G : SimpleGraph V) (x : V) : Meet G x x := ⟨x,selfN G x,selfN G x⟩
lemma notMeet (h : ¬Meet G x y) : y ∉ N G x := fun hy => h ⟨x,selfN G x,hy⟩
lemma meetOr (h : NoPack G) (h1 : ¬Meet G x y) (h2 : ¬Meet G x z) : Meet G y z :=
  ((h x y z).resolve_left h1).resolve_left h2

lemma cardN (G : SimpleGraph V) (x : V) : (N G x).card = (A G x).card + 1 :=
  card_insert_of_notMem (selfA G x)
lemma cardO (G : SimpleGraph V) (x : V) (h : Fintype.card V = 9) :
    (O G x).card + (A G x).card = 8 := by
  have hh := card_sdiff_add_card_eq_card (subset_univ (N G x))
  rw [card_univ,h,cardN] at hh
  unfold O
  omega

omit [Fintype V] in
lemma boundary (hc : G.Connected) (S : Finset V) (hs : S.Nonempty) (ht : ∃ y, y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨w⟩ := hc.preconnected x y
  induction w with
  | nil => contradiction
  | @cons u v w e _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hy
    · exact ⟨u,hx,v,hv,e⟩

lemma miss3 (hf : Four G) (x y z : V) :
    ∃ t ∈ O G x, t ∉ N G y ∧ t ∉ N G z := by
  obtain ⟨t,ht⟩ := hf {x,y,z} card_le_three
  exact ⟨t,memO.mpr (ht x (by simp)),ht y (by simp),ht z (by simp)⟩

lemma miss2 (hf : Four G) (x y : V) : 2 ≤ (O G x \ N G y).card := by
  obtain ⟨u,hu,hu',-⟩ := miss3 hf x y y
  obtain ⟨v,hv,hv',hn⟩ := miss3 hf x y u
  have hsub : ({u,v} : Finset V) ⊆ O G x \ N G y := by
    exact insert_subset (mem_sdiff.mpr ⟨hu,hu'⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,hv'⟩))
  exact le_trans (card_eq_two.mpr ⟨u,v,by rintro rfl; exact hn (selfN G _),rfl⟩).ge
    (card_le_card hsub)

lemma miss2_pair (hf : Four G) (x y : V) (he : (O G x \ N G y).card = 2) :
    ∀ u ∈ O G x \ N G y, ∀ v ∈ O G x \ N G y, u ≠ v → ¬ Meet G u v := by
  intro u hu v hv huv hh
  obtain ⟨z,hz,hz'⟩ := hh
  obtain ⟨t,ht,h1,h2⟩ := miss3 hf x y z
  have hsub : ({u,v} : Finset V) ⊆ O G x \ N G y := insert_subset hu (singleton_subset_iff.mpr hv)
  have e := eq_of_subset_of_card_le hsub (he.trans_le (card_eq_two.mpr ⟨u,v,huv,rfl⟩).ge)
  have hmem : t ∈ ({u,v} : Finset V) := e.symm ▸ (mem_sdiff.mpr ⟨ht,h1⟩ : t ∈ O G x \ N G y)
  simp only [mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl <;> contradiction

lemma miss2_clique (hf : Four G) (x y : V)
    (h : ∀ u ∈ O G x, ∀ v ∈ O G x, Meet G u v) : 3 ≤ (O G x \ N G y).card := by
  by_contra! hlt
  have he : (O G x \ N G y).card = 2 := by have := miss2 hf x y; omega
  obtain ⟨u,v,huv,he'⟩ := card_eq_two.mp he
  have hu : u ∈ O G x \ N G y := he'.symm ▸ (by simp : u ∈ ({u,v} : Finset V))
  have hv : v ∈ O G x \ N G y := he'.symm ▸ (by simp : v ∈ ({u,v} : Finset V))
  exact miss2_pair hf x y he u hu v hv huv (h u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)

lemma meetOpen (hy : (A G y).Nonempty) (h : Meet G y z) : ∃ u ∈ A G y, z ∈ N G u := by
  obtain ⟨u,hu,hz⟩ := h
  rcases mem_insert.mp (swapN.mp hu) with rfl | ha
  · rcases mem_insert.mp hz with rfl|hb
    · obtain ⟨t,ht⟩ := hy
      exact ⟨t,ht,swapN.mp (subAN _ _ ht)⟩
    · exact ⟨z,hb,selfN _ _⟩
  · exact ⟨u,ha,hz⟩

lemma posA (hc : G.Connected) [Nontrivial V] (x : V) : (A G x).Nonempty := by
  obtain ⟨u,hu⟩ := hc.preconnected.exists_adj_of_nontrivial x
  exact ⟨u,memA.mpr hu⟩

lemma lowerO (hf : Four G) (hn : NoPack G) (x : V) : 4 ≤ (O G x).card := by
  have h2 := miss2 hf x x
  have hx : O G x \ N G x = O G x := by ext; simp [memO]
  rw [hx] at h2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (O G x).card)
  have h3 := miss2 hf x u
  have hcard := card_sdiff_add_card_inter (O G x) (N G u)
  have hmem := card_pos.mpr ⟨u,mem_inter.mpr ⟨hu,selfN G u⟩⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp
    (by omega : 2 < (O G x).card)
  have pair (a b : V) (ha : a ∈ O G x) (hb : b ∈ O G x) (hab : a ≠ b) (hh : Meet G a b) :
      4 ≤ (O G x).card := by
    obtain ⟨t,hta,htb⟩ := hh
    have hraw := card_sdiff_add_card_inter (O G x) (N G t)
    have hpair := card_le_card (show ({a,b} : Finset V) ⊆ O G x ∩ N G t from
      insert_subset (mem_inter.mpr ⟨ha,hta⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb,htb⟩)))
    rw [card_eq_two.mpr ⟨a,b,hab,rfl⟩] at hpair
    have := miss2 hf x t
    omega
  rcases hn a b c with h|h|h
  · exact pair _ _ ha hb hab h
  · exact pair _ _ ha hc hac h
  · exact pair _ _ hb hc hbc h

/- A leaf forces all the vertices outside its support's closed
neighborhood to share one more neighbor. -/
lemma noLeaf [Nontrivial V] (h9 : Fintype.card V = 9) (hc : G.Connected)
    (hf : Four G) (hn : NoPack G) (l : V) : 2 ≤ (A G l).card := by
  by_contra! hlt
  have hl := card_pos.mpr (posA hc l)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A G l).card = 1 by omega)
  have hlx : x ∈ A G l := by rw [hx]; exact mem_singleton_self _
  have hfar (y : V) (hy : y ∈ O G x) : ¬ Meet G l y := by
    rintro ⟨u,hu,huy⟩
    have h : u = l ∨ u = x := by
      have hh := swapN.mp hu
      simpa only [N,hx,mem_insert,mem_singleton] using hh
    apply memO.mp hy
    rcases h with rfl|rfl
    · rw [N,hx] at huy
      rcases mem_insert.mp huy with rfl|h
      · exact subAN _ _ (swapA.mp hlx)
      · rw [mem_singleton.mp h]
        exact selfN _ _
    · exact huy
  have hmeet : ∀ u ∈ O G x, ∀ v ∈ O G x, Meet G u v :=
    fun u hu v hv => meetOr hn (hfar u hu) (hfar v hv)
  have hfull (y : V) (hy : y ∈ O G x) : N G y \ O G x = (A G x).erase l := by
    have hdeg : 3 ≤ (A G y).card := by
      by_contra! hsmall
      obtain ⟨w,hw⟩ := hf (insert x (A G y)) (by
        have := card_insert_le x (A G y)
        omega)
      have hw' := memO.mpr (hw x (mem_insert_self _ _))
      obtain ⟨u,hu,hw''⟩ := meetOpen (posA hc y) (hmeet y hy w hw')
      exact hw u (mem_insert_of_mem hu) hw''
    have hsub : N G y \ O G x ⊆ (A G x).erase l := by
      intro u hu
      obtain ⟨huy,hux⟩ := mem_sdiff.mp hu
      refine mem_erase.mpr ⟨?_,?_⟩
      · rintro rfl
        exact hfar y hy ⟨y,huy,selfN _ _⟩
      · have hu' := not_not.mp (mt memO.mpr hux)
        exact (mem_insert.mp hu').resolve_left (by
          rintro rfl
          exact memO.mp hy (swapN.mp huy))
    apply eq_of_subset_of_card_le hsub
    have hmiss := miss2_clique hf x y hmeet
    have he := card_sdiff_add_card_inter (N G y) (O G x)
    rw [inter_comm,cardN] at he
    have hO := cardO G x h9
    have hbb := card_sdiff_add_card_inter (O G x) (N G y)
    have her := card_erase_add_one (swapA.mp hlx)
    omega
  obtain ⟨y,hy,u,hu,he⟩ := boundary hc (O G x)
    (card_pos.mp (by have := lowerO hf hn x; omega))
    ⟨x,fun h => memO.mp h (selfN _ _)⟩
  have hu' : u ∈ (A G x).erase l :=
    hfull y hy ▸ (mem_sdiff.mpr ⟨subAN _ _ (memA.mpr he),hu⟩ : u ∈ N G y \ O G x)
  obtain ⟨v,hv,hv',-⟩ := miss3 hf x u u
  rw [← hfull v hv] at hu'
  exact hv' (swapN.mp (mem_sdiff.mp hu').1)


/- Among four exterior vertices a pair of disjoint intersecting
pairs would let two centers cover the whole exterior. -/
lemma isolate (hf : Four G) (hn : NoPack G) (hO : (O G x).card = 4) :
    ∃ z ∈ O G x, ∀ y ∈ O G x, y ≠ z → ¬Meet G z y := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp hO
  have notBoth (p q r s : V) (h : O G x = {p,q,r,s}) (h1 : Meet G p q) (h2 : Meet G r s) :
      False := by
    obtain ⟨u,hu1,hu2⟩ := h1
    obtain ⟨v,hv1,hv2⟩ := h2
    obtain ⟨w,hw,n1,n2⟩ := miss3 hf x u v
    rw [h] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> contradiction
  have h1 := notBoth a b c d he
  have h2 := notBoth a c b d (by rw [he]; ext; simp; tauto)
  have h3 := notBoth a d b c (by rw [he]; ext; simp; tauto)
  have ha := hn b c d
  have hb := hn a c d
  have hc := hn a b d
  have hd := hn a b c
  have hz : (¬Meet G a b ∧ ¬Meet G a c ∧ ¬Meet G a d) ∨
      (¬Meet G a b ∧ ¬Meet G b c ∧ ¬Meet G b d) ∨
      (¬Meet G a c ∧ ¬Meet G b c ∧ ¬Meet G c d) ∨
      (¬Meet G a d ∧ ¬Meet G b d ∧ ¬Meet G c d) := by
    grind only
  rw [he]
  rcases hz with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · refine ⟨a,by simp,?_⟩
    intro y hy hne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> first | contradiction | assumption
  · refine ⟨b,by simp,?_⟩
    intro y hy hne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> first | contradiction | assumption | exact mt meetSymm h1
  · refine ⟨c,by simp,?_⟩
    intro y hy hne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | assumption | exact mt meetSymm h1 | exact mt meetSymm h2
  · refine ⟨d,by simp,?_⟩
    intro y hy hne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | exact mt meetSymm h1 | exact mt meetSymm h2 | exact mt meetSymm h3

lemma outerAdj (hy : y ∈ O G x) (ht : z ∈ A G y) (hz : z ∉ O G x) : z ∈ A G x := by
  have h : z ∈ N G x := not_not.mp (mt memO.mpr hz)
  exact (mem_insert.mp h).resolve_left fun he => memO.mp hy (by subst z; exact subAN _ _ (swapA.mp ht))

lemma noFour (h9 : Fintype.card V = 9) (hf : Four G) (hn : NoPack G)
    (hdeg : ∀ a, 2 ≤ (A G a).card) (h4 : (A G x).card = 4) : False := by
  have hO : (O G x).card = 4 := by have := cardO G x h9; omega
  obtain ⟨z,hz,hfar⟩ := isolate hf hn hO
  have hadj (y : V) (hy : y ∈ O G x) : ∃ u ∈ A G x, u ∈ A G y := by
    by_contra! hn'
    have hsub : N G y ⊆ O G x := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hy
      · by_contra ht'
        exact hn' t (outerAdj hy ht ht') ht
    have hh := card_sdiff_add_card_eq_card hsub
    rw [cardN] at hh
    have := hdeg y
    have := miss2 hf x y
    omega
  have hsub : A G z ⊆ A G x := by
    intro t ht
    apply outerAdj hz ht
    intro ht'
    exact hfar t ht' (memA.mp ht).ne.symm ⟨z,selfN _ _,subAN _ _ ht⟩
  let S := A G x \ A G z
  have hsmall : S.card ≤ 2 := by
    have hh := card_sdiff_add_card_eq_card hsub
    have := hdeg z
    unfold S
    omega
  have hcover (y : V) (hy : y ∈ O G x) (h : y ≠ z) : ∃ u ∈ S, y ∈ N G u := by
    obtain ⟨u,hu1,hu2⟩ := hadj y hy
    have hu : u ∉ A G z := fun hu3 => hfar y hy h
      ⟨u,swapN.mp (subAN _ _ hu3),swapN.mp (subAN _ _ hu2)⟩
    exact ⟨u,mem_sdiff.mpr ⟨hu1,hu⟩,swapN.mp (subAN _ _ hu2)⟩
  obtain ⟨y,hy,hy',-⟩ := miss3 hf x z z
  obtain ⟨u,hu,-⟩ := hcover y hy (by rintro rfl; exact hy' (selfN _ _))
  obtain ⟨t,ht⟩ := hf (insert z S) (by have := card_insert_le z S; omega)
  have htz := ht z (mem_insert_self _ _)
  by_cases ht1 : t ∈ O G x
  · obtain ⟨q,hq1,hq2⟩ := hcover t ht1 (by rintro rfl; exact htz (selfN _ _))
    exact ht q (mem_insert_of_mem hq1) hq2
  · have ht2 : t ∈ N G x := not_not.mp (mt memO.mpr ht1)
    rcases mem_insert.mp ht2 with rfl|ht2
    · exact ht u (mem_insert_of_mem hu) (swapN.mp (subAN _ _ (mem_sdiff.mp hu).1))
    · have ht3 : t ∈ S := mem_sdiff.mpr ⟨ht2,fun hh => htz (subAN _ _ hh)⟩
      exact ht t (mem_insert_of_mem ht3) (selfN _ _)

omit [Fintype V] in
lemma twoEq {S : Finset V} (h : S.card = 2) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    S = {x,y} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [h,card_eq_two.mpr ⟨x,y,hne,rfl⟩]

omit [Fintype V] in
lemma other {S : Finset V} (h : S.card = 2) (hx : x ∈ S) : ∃ y, y ≠ x ∧ S = {x,y} := by
  have h' : (S.erase x).card = 1 := by have := card_erase_add_one hx; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp h'
  have hy' : y ∈ S.erase x := hy.symm ▸ mem_singleton_self y
  obtain ⟨hne,hy''⟩ := mem_erase.mp hy'
  exact ⟨y,hne,twoEq h hx hy'' hne.symm⟩

/- The radius-two ball has at most five vertices. At a boundary
edge only three vertices outside it can meet the exterior endpoint. -/
lemma noTwo (h9 : Fintype.card V = 9) (hc : G.Connected)
    (hn : NoPack G) (h2 : ∀ a, (A G a).card = 2) : False := by
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (h2 x)
  let S := N G a ∪ N G b
  have hx (t : V) (ht : t ∈ A G x) : x ∈ N G t := swapN.mp (subAN _ _ ht)
  have hxa := hx a (by rw [he]; simp)
  have hxb := hx b (by rw [he]; simp)
  have hsize : 4 ≤ (univ \ S).card := by
    have hh := card_union_add_card_inter (N G a) (N G b)
    rw [cardN,cardN,h2,h2] at hh
    have hi := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hxb⟩⟩
    have hu := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,h9] at hu
    unfold S at hu ⊢
    omega
  have hfar (v : V) (hv : v ∉ S) : ¬ Meet G x v := by
    intro hh
    obtain ⟨u,hu,hv'⟩ := meetOpen (card_pos.mp (by rw [h2]; decide)) hh
    rw [he] at hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hv (mem_union_left _ hv')
    · rw [mem_singleton.mp hu] at hv'
      exact hv (mem_union_right _ hv')
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (univ \ S).card)
  obtain ⟨z,hz,y,hy,hzy⟩ := boundary hc S ⟨x,mem_union_left _ hxa⟩ ⟨v,(mem_sdiff.mp hv).2⟩
  obtain ⟨u,hu,hzu⟩ : ∃ u ∈ S, G.Adj z u := by
    have he' (u : V) (hu : z ∈ N G u) (hsub : N G u ⊆ S) : ∃ u ∈ S, G.Adj z u := by
      rcases memN.mp hu with rfl|h
      · exact (hy (hsub (memN.mpr (Or.inr hzy)))).elim
      · exact ⟨u,hsub (selfN _ _),h.symm⟩
    rcases mem_union.mp hz with hz|hz
    · exact he' a hz subset_union_left
    · exact he' b hz subset_union_right
  have hzu' := twoEq (h2 z) (memA.mpr hzy) (memA.mpr hzu) (by rintro rfl; contradiction)
  obtain ⟨t,ht,ht'⟩ := other (h2 y) (memA.mpr hzy.symm)
  have hsub : univ \ S ⊆ N G t := by
    intro r hr
    have hr' := (mem_sdiff.mp hr).2
    have hm := meetOr hn (hfar y hy) (hfar r hr')
    obtain ⟨s,hs,hrs⟩ := meetOpen (card_pos.mp (by rw [h2]; decide)) hm
    rw [ht'] at hs
    rcases mem_insert.mp hs with rfl|hs
    · have hty : y ∈ N G t := swapN.mp (subAN _ _ (by rw [ht']; simp))
      rw [N,hzu'] at hrs
      simp only [mem_insert,mem_singleton] at hrs
      rcases hrs with rfl|rfl|rfl <;> first | exact hty | contradiction
    · rw [mem_singleton.mp hs] at hrs
      exact hrs
  have hh := card_le_card hsub
  rw [cardN,h2] at hh
  omega

lemma noThree (h9 : Fintype.card V = 9) (hc : G.Connected) (hf : Four G)
    (hdeg : ∀ a, 2 ≤ (A G a).card) (h3 : (A G x).card = 3) : False := by
  have hO : (O G x).card = 5 := by have := cardO G x h9; omega
  obtain ⟨v,hv⟩ := hf (A G x) h3.le
  have hvO : v ∈ O G x := by
    apply memO.mpr
    intro h
    rcases mem_insert.mp h with rfl|h
    · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (A G v).card)
      exact hv t ht (swapN.mp (subAN _ _ ht))
    · exact hv v h (selfN _ _)
  have hvsub : N G v ⊆ O G x := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hvO
    · by_contra hn
      exact hv t (outerAdj hvO ht hn) (swapN.mp (subAN _ _ ht))
  have hcount := card_sdiff_add_card_eq_card hvsub
  rw [cardN,hO] at hcount
  have hmiss := miss2 hf x v
  have hdegV := hdeg v
  have hv2 : (A G v).card = 2 := by omega
  have hpair : (O G x \ N G v).card = 2 := by omega
  obtain ⟨z,hz⟩ := hf (insert x (A G v)) (by have := card_insert_le x (A G v); omega)
  have hzx := memO.mpr (hz x (mem_insert_self _ _))
  have hzv : z ∉ N G v := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (A G z).card)
      exact hz t (mem_insert_of_mem ht) (swapN.mp (subAN _ _ ht))
    · exact hz z (mem_insert_of_mem h) (selfN _ _)
  have hz' := mem_sdiff.mpr ⟨hzx,hzv⟩
  obtain ⟨y,hyz,he⟩ := other hpair hz'
  have hy' : y ∈ O G x \ N G v := by rw [he]; simp
  have hy := (mem_sdiff.mp hy').1
  have hfar := miss2_pair hf x v hpair z hz' y hy' hyz.symm
  have hcases (t : V) (ht : t ∈ O G x) : t ∈ N G v ∨ t = z ∨ t = y := by
    by_cases h : t ∈ N G v
    · exact Or.inl h
    · have ht' := mem_sdiff.mpr ⟨ht,h⟩
      rw [he] at ht'
      exact Or.inr (by simpa only [mem_insert,mem_singleton] using ht')
  have hsub : A G z ⊆ A G x := by
    intro t ht
    apply outerAdj hzx ht
    intro ho
    rcases hcases t ho with ht'|rfl|rfl
    · rcases mem_insert.mp ht' with rfl|ht'
      · exact hzv (swapN.mp (subAN _ _ ht))
      · exact hz t (mem_insert_of_mem ht') (swapN.mp (subAN _ _ ht))
    · exact selfA _ _ ht
    · exact notMeet hfar (subAN _ _ ht)
  have finish (q w : V) (hq : q ∈ A G x)
      (h : ∀ t ∈ O G x, t ≠ z → t ∈ N G q ∨ t ∈ N G w) : False := by
    have hnq : q ∉ A G z := by
      intro hn
      obtain ⟨t,ht,h1,h2⟩ := miss3 hf x q w
      have hne : t ≠ z := by rintro rfl; exact h1 (swapN.mp (subAN _ _ hn))
      exact (h t ht hne).elim h1 h2
    have hall : insert q (A G z) = A G x := by
      apply eq_of_subset_of_card_le (insert_subset hq hsub)
      rw [card_insert_of_notMem hnq,h3]
      have := hdeg z
      omega
    obtain ⟨t,ht,hq',hw'⟩ := miss3 hf z q w
    have htx : t ∈ O G x := by
      apply memO.mpr
      intro hh
      rcases mem_insert.mp hh with rfl|hh
      · exact hq' (swapN.mp (subAN _ _ hq))
      rw [← hall] at hh
      rcases mem_insert.mp hh with rfl|hh
      · exact hq' (selfN _ _)
      · exact memO.mp ht (subAN _ _ hh)
    exact (h t htx (by rintro rfl; exact memO.mp ht (selfN _ _))).elim hq' hw'
  by_cases hya : ∃ q ∈ A G x, y ∈ N G q
  · obtain ⟨q,hq,hyq⟩ := hya
    apply finish q v hq
    intro t ht hne
    rcases hcases t ht with ht'|rfl|rfl
    · exact Or.inr ht'
    · contradiction
    · exact Or.inl hyq
  have hyT : A G y = A G v := by
    apply eq_of_subset_of_card_le _ (by rw [hv2]; exact hdeg _)
    intro t ht
    have ht' : t ∈ O G x := by
      by_contra hn
      exact hya ⟨t,outerAdj hy ht hn,swapN.mp (subAN _ _ ht)⟩
    rcases hcases t ht' with h|rfl|rfl
    · rcases mem_insert.mp h with rfl|h
      · exact ((mem_sdiff.mp hy').2 (swapN.mp (subAN _ _ ht))).elim
      · exact h
    · exact (notMeet hfar (swapN.mp (subAN _ _ ht))).elim
    · exact (selfA _ _ ht).elim
  let R := (O G x).erase z
  obtain ⟨t,ht,q,hq,had⟩ := boundary hc R ⟨y,mem_erase.mpr ⟨hyz,hy⟩⟩ ⟨z,notMem_erase _ _⟩
  have ht' := (mem_erase.mp ht).2
  have hqx : q ∈ A G x := by
    apply outerAdj ht' (memA.mpr had)
    intro h
    apply hq
    refine mem_erase.mpr ⟨?_,h⟩
    rintro rfl
    exact memO.mp ht' (subAN _ _ (hsub (memA.mpr had.symm)))
  have htq := memN.mpr (Or.inr had.symm)
  have htT : t ∈ A G v := by
    rcases hcases t ht' with h|he'|he'
    · exact (mem_insert.mp h).resolve_left (by rintro rfl; exact hv q hqx htq)
    · exact ((mem_erase.mp ht).1 he').elim
    · exact (hya ⟨q,hqx,he' ▸ htq⟩).elim
  obtain ⟨w,hw,htw⟩ := other hv2 htT
  have hwv : w ∈ A G v := by rw [htw]; simp
  apply finish q w hqx
  intro b hb hne
  rcases hcases b hb with h|rfl|rfl
  · rcases mem_insert.mp h with rfl|h
    · exact Or.inr (swapN.mp (subAN _ _ hwv))
    rw [htw] at h
    rcases mem_insert.mp h with rfl|h
    · exact Or.inl htq
    · rw [mem_singleton.mp h]
      exact Or.inr (selfN _ _)
  · contradiction
  · exact Or.inr (swapN.mp (subAN _ _ (hyT.symm ▸ hwv)))

lemma separated [Nontrivial V] (h9 : Fintype.card V = 9) (hc : G.Connected) (hf : Four G) :
    ∃ a b c, ¬Meet G a b ∧ ¬Meet G a c ∧ ¬Meet G b c := by
  by_contra! hh
  have hn : NoPack G := by
    intro a b c
    by_cases h1 : Meet G a b
    · exact Or.inl h1
    by_cases h2 : Meet G a c
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hh a b c h1 h2))
  have hdeg := noLeaf h9 hc hf hn
  apply noTwo h9 hc hn
  intro t
  have h1 := hdeg t
  have h2 := lowerO hf hn t
  have h3 := cardO G t h9
  have h4 : (A G t).card ≠ 4 := fun he => noFour h9 hf hn hdeg he
  have h5 : (A G t).card ≠ 3 := fun he => noThree h9 hc hf hdeg he
  omega

end OrderNine
end

open OrderNine

theorem Conjectures.Vizing.NineVertexConnectedPackingThree : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let pack : SimpleGraph V → Finset V → Prop := fun K P =>
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ¬ ∃ z : V, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    Fintype.card V = 9 → G.Connected → minD G Finset.univ 4 →
    (∃ P : Finset V, pack G P ∧ P.card = 3) ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minD H Finset.univ h → cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card) := by
  classical
  intro V _ G cov minD pack h9 hc hg
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hf : Four G := by
    intro S hs
    by_contra! hn
    have hcov : cov G S univ := by
      intro y _
      obtain ⟨x,hx,hxy⟩ := hn y
      exact ⟨x,hx,(memN.mp hxy).imp Eq.symm id⟩
    have h4 : 4 ≤ S.card := hg.2 ⟨S,rfl,hcov⟩
    omega
  obtain ⟨a,b,c,hab,hac,hbc⟩ := separated h9 hc hf
  have ne {x y : V} (h : ¬ Meet G x y) : x ≠ y := by
    rintro rfl
    exact h (meetSelf _ _)
  let P : Finset V := {a,b,c}
  have h3 : P.card = 3 := card_eq_three.mpr ⟨a,b,c,ne hab,ne hac,ne hbc,rfl⟩
  have hp : pack G P := by
    intro x hx y hy hxy
    rintro ⟨z,hz,hz'⟩
    have hm : Meet G x y :=
      ⟨z,swapN.mp (memN.mpr (hz.imp Eq.symm id)),swapN.mp (memN.mpr (hz'.imp Eq.symm id))⟩
    simp only [P,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | contradiction | exact hab (meetSymm hm) | exact hac (meetSymm hm) | exact hbc (meetSymm hm)
  refine ⟨⟨P,hp,h3⟩,?_⟩
  intro W _ H h D hh hd
  have table := Conjectures.Vizing.OneCenterPackingDeficitTable V G hc.nonempty P 4 hg
    (fun x hx y hy hxy z hz hz' => hp x hx y hy hxy ⟨z,hz,hz'⟩) (by omega)
  apply table.2.2 W H D (fun z => hd z (mem_univ _)) h
  constructor
  · obtain ⟨Q,hQ,hcov⟩ := hh.1
    exact ⟨Q,hQ,fun y => hcov y (mem_univ _)⟩
  · rintro k ⟨Q,hQ,hcov⟩
    exact hh.2 ⟨Q,hQ,fun y _ => hcov y⟩
