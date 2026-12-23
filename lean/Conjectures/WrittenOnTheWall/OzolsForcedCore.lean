import Mathlib

/-!
# The forced incidence graph has no cycle

This file includes my proof of the auxiliary exchange and feasibility results
also used in OzolsIncidenceFeasibility, in a separate namespace.

Originating problem: Goldbach L-written-on-the-wall-forest-cover-bipartite.
The fixed-edge incidence model and the question whether its forced core
is acyclic are from Chris Ozols, version 2, Lemma A°,
https://doi.org/10.5281/zenodo.21778700 .

The proof below uses a maximal set of rows whose selected ends can be
released. It proves a local exchange at every designated column in any
even subfamily. No claim is made that the new selection is acyclic.
-/

namespace ForcedIncidence

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Number of selected incidences at a column from a specified row set. -/
def countAt (J : X → Finset Y) (P : Finset X) (y : Y) : ℕ :=
  (P.filter fun x => y ∈ J x).card

/-- Each row chooses two distinct allowed columns. -/
def Pairs (N J : X → Finset Y) : Prop :=
  ∀ x, J x ⊆ N x ∧ (J x).card = 2

def Feasible (N : X → Finset Y) (c : Y → ℕ) (J : X → Finset Y) : Prop :=
  Pairs N J ∧ ∀ y, countAt J univ y ≤ c y

/-- Removing columns may leave at most as many rows with fewer than two choices. -/
def Budget (N : X → Finset Y) : Prop :=
  ∀ D : Finset Y, (univ.filter fun x => (N x \ D).card ≤ 1).card ≤ D.card

/-- One extra place is allowed at q, with a place reserved at y. -/
def Release (N : X → Finset Y) (c : Y → ℕ) (J : X → Finset Y)
    (q : Y) (T : Finset X) (y : Y) : Prop :=
  ∃ K : X → Finset Y, Pairs N K ∧ (∀ x ∉ T, K x = J x) ∧
    ∀ v, countAt K univ v + (if v = y then 1 else 0) ≤
      c v + (if v = q then 1 else 0)

private lemma sum_boole_nat {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ a ∈ s, if p a then 1 else (0 : ℕ)) = (s.filter p).card := by
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] in
lemma sum_countAt (J : X → Finset Y) (P : Finset X) (D : Finset Y) :
    ∑ y ∈ D, countAt J P y = ∑ x ∈ P, (J x ∩ D).card := by
  simp only [countAt, ← sum_boole_nat]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_boole_nat]
  congr 1
  ext y
  simp [and_comm]

omit [Fintype Y] in
lemma change_load {K K' : X → Finset Y} {x : X} {u v : Y}
    (hu : u ∈ K x) (hv : v ∉ K x)
    (he : K' x = insert v ((K x).erase u)) (ht : ∀ z, z ≠ x → K' z = K z)
    (w : Y) :
    countAt K' univ w + (if w = u then 1 else 0) =
      countAt K univ w + (if w = v then 1 else 0) := by
  have split (L : X → Finset Y) :
      countAt L univ w = countAt L (univ.erase x) w + (if w ∈ L x then 1 else 0) := by
    unfold countAt
    simp only [← sum_boole_nat]
    rw [sum_erase_add _ _ (mem_univ x)]
  have same : countAt K' (univ.erase x) w = countAt K (univ.erase x) w := by
    unfold countAt
    rw [filter_congr fun z hz => by rw [ht z (mem_erase.mp hz).1]]
  rw [split K', split K, same, he]
  by_cases wu : w = u
  · subst w
    have huv : u ≠ v := by rintro rfl; contradiction
    simp [hu, huv]
  by_cases wv : w = v
  · subst w
    simp [hv, wu]
  simp [wu, wv]

variable {N J : X → Finset Y} {c : Y → ℕ} {q : Y} {T : Finset X}

omit [Fintype Y] [DecidableEq X] in
lemma Release.mono {U : Finset X} {v : Y} (h : Release N c J q T v)
    (htu : T ⊆ U) : Release N c J q U v := by
  obtain ⟨K, hp, hK, hb⟩ := h
  exact ⟨K, hp, fun x hx => hK x (fun h' => hx (htu h')), hb⟩

/- Change a fresh row to use the released column, freeing either of its ends. -/
omit [Fintype Y] in
lemma Release.swap {x : X} {u v : Y} (h : Release N c J q T v)
    (hx : x ∉ T) (hu : u ∈ J x) (hv : v ∈ N x) (hv' : v ∉ J x) :
    ∃ K : X → Finset Y, Pairs N K ∧ (∀ z ∉ insert x T, K z = J z) ∧
        u ∉ K x ∧ ∀ w, countAt K univ w + (if w = u then 1 else 0) ≤
          c w + (if w = q then 1 else 0) := by
  obtain ⟨K, hp, hK, hb⟩ := h
  have huK : u ∈ K x := by rwa [hK x hx]
  have hvK : v ∉ K x := by rwa [hK x hx]
  let K' : X → Finset Y := Function.update K x (insert v ((K x).erase u))
  have he : K' x = insert v ((K x).erase u) := Function.update_self ..
  have ht (z : X) (hz : z ≠ x) : K' z = K z := Function.update_of_ne hz ..
  refine ⟨K', ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hxz : z = x
    · subst z
      rw [he]
      refine ⟨insert_subset hv ((erase_subset ..).trans (hp x).1), ?_⟩
      rw [card_insert_of_notMem (fun hf => hvK (mem_of_mem_erase hf)),
          card_erase_of_mem huK, (hp x).2]
    · rw [ht z hxz]
      exact hp z
  · intro z hz
    simp only [mem_insert, not_or] at hz
    rw [ht z hz.1, hK z hz.2]
  · have hne : u ≠ v := by rintro rfl; contradiction
    simp [he, hne]
  · intro w
    rw [change_load huK hvK he ht w]
    exact hb w

omit [Fintype Y] in
lemma Release.step {x : X} {u v : Y} (h : Release N c J q T v)
    (hx : x ∉ T) (hu : u ∈ J x) (hv : v ∈ N x) (hv' : v ∉ J x) :
    Release N c J q (insert x T) u := by
  obtain ⟨K, hp, hK, -, hb⟩ := h.swap hx hu hv hv'
  exact ⟨K, hp, hK, hb⟩

/-- A certificate preventing a change at any of the specified incidences. -/
lemma obstruction (hJ : Feasible N c J) (R : Finset X)
    (hq : ∀ x ∈ R, q ∈ J x)
    (locked : ∀ K, Feasible N c K → ∀ x ∈ R, q ∈ K x) :
    ∃ D : Finset Y, q ∉ D ∧ (∀ y ∈ D, countAt J univ y = c y) ∧
      ∀ x, (x ∈ R ∨ (J x ∩ D).Nonempty) → N x \ D ⊆ J x := by
  classical
  let good := fun U : Finset X =>
    Disjoint U R ∧ ∀ x ∈ U, ∀ w ∈ J x, Release N c J q U w
  have hem : ∅ ∈ univ.filter good := by simp [good]
  obtain ⟨U, hU, hmax⟩ :=
    exists_max_image (univ.filter good) card ⟨∅, hem⟩
  have hg : good U := (mem_filter.mp hU).2
  let D := univ.filter fun w => ¬ Release N c J q U w
  have hd (w : Y) : w ∈ D ↔ ¬ Release N c J q U w := by simp [D]
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [hd, not_not]
    exact ⟨J, hJ.1, fun _ _ => rfl, fun w => Nat.add_le_add_right (hJ.2 w) _⟩
  · intro w hw
    refine le_antisymm (hJ.2 w) (le_of_not_gt fun hlt => ?_)
    apply (hd w).1 hw
    refine ⟨J, hJ.1, fun _ _ => rfl, fun u => ?_⟩
    by_cases huw : u = w
    · subst u
      simp only [↓reduceIte]
      omega
    · simp only [ite_eq_right huw, Nat.add_zero]
      exact (hJ.2 u).trans (Nat.le_add_right ..)
  · intro x h v hv
    obtain ⟨hvn, hvd⟩ := mem_sdiff.mp hv
    have rel := not_not.mp (mt (hd v).2 hvd)
    have hx : x ∉ U := by
      intro hx
      rcases h with hx' | ⟨w, hw⟩
      · exact disjoint_left.mp hg.1 hx hx'
      · obtain ⟨hwj,hwd⟩ := mem_inter.mp hw
        exact (hd w).1 hwd (hg.2 x hx w hwj)
    by_contra hvj
    by_cases hr : x ∈ R
    · obtain ⟨K,hp,-,hout,hb⟩ := rel.swap hx (hq x hr) hvn hvj
      exact hout (locked K ⟨hp, fun w => Nat.le_of_add_le_add_right (hb w)⟩ x hr)
    · have hmore : good (insert x U) := by
        refine ⟨disjoint_insert_left.mpr ⟨hr,hg.1⟩, ?_⟩
        intro z hz w hw
        rcases mem_insert.mp hz with rfl | hz
        · exact rel.step hx hw hvn hvj
        · exact (hg.2 z hz w hw).mono (subset_insert ..)
      have hm := hmax (insert x U) (mem_filter.mpr ⟨mem_univ _, hmore⟩)
      rw [card_insert_of_notMem hx] at hm
      omega

omit [Fintype X] [Fintype Y] in
lemma load_identity (hp : Pairs N J) (D : Finset Y) (U P : Finset X)
    (cover : ∀ x ∈ P, (J x ∩ D).Nonempty → x ∈ U) :
    (∑ x ∈ P ∩ U, (J x \ D).card) + (∑ y ∈ D, countAt J P y) =
        2 * (P ∩ U).card := by
  have hi : (∑ y ∈ D, countAt J P y) = ∑ y ∈ D, countAt J (P ∩ U) y := by
    apply sum_congr rfl
    intro y hy
    unfold countAt
    congr 1
    ext x
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨⟨h.1,cover x h.1 ⟨y,mem_inter.mpr ⟨h.2, hy⟩⟩⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [hi, sum_countAt, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ P ∩ U, 2 := by
      refine sum_congr rfl ?_
      intro x _
      rw [card_sdiff_add_card_inter, (hp x).2]
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
lemma one_out {x : X} (hp : Pairs N J) {D : Finset Y}
    (hs : N x \ D ⊆ J x) (h : (J x ∩ D).Nonempty) :
    (N x \ D).card ≤ 1 := by
  have hc : N x \ D ⊆ J x \ D :=
    fun y hy => mem_sdiff.mpr ⟨hs hy, (mem_sdiff.mp hy).2⟩
  have hle := card_le_card hc
  have hsum := card_sdiff_add_card_inter (J x) D
  have ht := (hp x).2
  have hne := card_pos.mpr h
  omega

/-- At a specified nonisolated column of any even subfamily, one can release a
selected incidence while respecting all demands and capacities. It suffices
that on every column set the total capacity falls short of twice its size by
at most one. -/
theorem alter_at (hJ : Feasible N c J) (budget : Budget N)
    (capacity : ∀ D : Finset Y, 2 * D.card ≤ (∑ y ∈ D, c y) + 1)
    (P : Finset X) (even : ∀ y, Even (countAt J P y))
    (hq : 0 < countAt J P q) :
    ∃ K : X → Finset Y, Feasible N c K ∧ ∃ x ∈ P, q ∈ J x ∧ q ∉ K x := by
  classical
  by_contra! h
  let R := P.filter fun x => q ∈ J x
  have qr : ∀ x ∈ R, q ∈ J x := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨D, hqD, hsat, hclose⟩ := obstruction hJ R qr
    (fun K hK x hx => h K hK x (mem_filter.mp hx).1 (qr x hx))
  let U := univ.filter fun x => (J x ∩ D).Nonempty
  have hu (x : X) : x ∈ U ↔ (J x ∩ D).Nonempty := by simp [U]
  have hd (x : X) (hx : x ∈ U) : (N x \ D).card ≤ 1 :=
    one_out hJ.1 (hclose x (Or.inr ((hu x).1 hx))) ((hu x).1 hx)
  have ubd : U.card ≤ D.card :=
    (card_le_card (show U ⊆ univ.filter (fun x => (N x \ D).card ≤ 1) from
       fun x hx => mem_filter.mpr ⟨mem_univ _, hd x hx⟩)).trans (budget D)
  have he := load_identity hJ.1 D U univ (fun x _ h' => (hu x).2 h')
  rw [univ_inter, sum_congr rfl hsat] at he
  have cb : 2 * D.card ≤ D.sum c + 1 := capacity D
  have eu : U.card = D.card := by omega
  have bd : (∑ x ∈ U, (J x \ D).card) ≤ 1 := by omega
  have pd : (∑ x ∈ P ∩ U, (J x \ D).card) ≤ 1 :=
    le_trans (sum_le_sum_of_subset (inter_subset_right (s₁ := P) (s₂ := U))) bd
  have ep : Even (∑ y ∈ D, countAt J P y) := by
    apply Finset.even_sum
    exact fun y _ => even y
  have pe := load_identity hJ.1 D U P (fun x _ h' => (hu x).2 h')
  have nz : (∑ x ∈ P ∩ U, (J x \ D).card) = 0 := by
    obtain ⟨k,hk⟩ := ep
    omega
  have dis : Disjoint R U := by
    apply disjoint_left.mpr
    intro x hx hx'
    have hl : (J x \ D).card ≤ ∑ z ∈ P ∩ U, (J z \ D).card :=
      single_le_sum (f := fun z => (J z \ D).card) (fun _ _ => Nat.zero_le _)
        (mem_inter.mpr ⟨(mem_filter.mp hx).1, hx'⟩)
    have hp : 0 < (J x \ D).card :=
      card_pos.mpr ⟨q, mem_sdiff.mpr ⟨qr x hx,hqD⟩⟩
    omega
  have er : R ∪ U ⊆ univ.filter fun x => (N x \ insert q D).card ≤ 1 := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hR | hU
    · refine one_out hJ.1 ?_ ⟨q, mem_inter.mpr ⟨qr x hR, mem_insert_self ..⟩⟩
      exact (sdiff_subset_sdiff (Subset.refl _) (subset_insert q D)).trans
        (hclose x (Or.inl hR))
    · exact le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_insert q D)))
        (hd x hU)
  have hlim := (card_le_card er).trans (budget (insert q D))
  rw [card_union_of_disjoint dis, card_insert_of_notMem hqD] at hlim
  change 0 < R.card at hq
  obtain ⟨k,hk⟩ := even q
  change R.card = k + k at hk
  omega

omit [Fintype Y] in
lemma one_reserved (r : Y) (D : Finset Y) :
    2 * D.card ≤ (∑ y ∈ D, if y = r then 1 else 2) + 1 := by
  by_cases hr : r ∈ D
  · rw [← sum_erase_add _ _ hr]
    have hi : (∑ y ∈ D.erase r, if y = r then 1 else 2) = (D.erase r).card * 2 := by
      rw [sum_congr rfl (g := fun _ => 2)
        (fun y hy => ite_eq_right (mem_erase.mp hy).1)]
      simp
    rw [hi, card_erase_of_mem hr, ite_eq_left rfl]
    omega
  · have hnr : ∀ y ∈ D, y ≠ r := by rintro y hy rfl; contradiction
    rw [sum_congr rfl (g := fun _ => 2) (fun y hy => ite_eq_right (hnr y hy))]
    simp
    omega

/-- A forced incidence subgraph contains no nonempty union of selected
two-edge rows having all column degrees even. In particular a simple cycle
would give such a union by taking its demand vertices. -/
theorem no_even_forced (r : Y)
    (hJ : Feasible N (fun y => if y = r then 1 else 2) J)
    (budget : Budget N) (P : Finset X)
    (even : ∀ y, Even (countAt J P y))
    (forced : ∀ K, Feasible N (fun y => if y = r then 1 else 2) K →
      ∀ x ∈ P, J x ⊆ K x) :
    P = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (J x).card by rw [(hJ.1 x).2]; decide)
  have hp : 0 < countAt J P q := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hq⟩⟩
  obtain ⟨K,hK,u,hu,huj,huk⟩ := alter_at hJ budget (one_reserved r) P even hp
  exact huk (forced K hK u hu huj)

/-- Reroute one unit of excess. No column incurs a new overload. -/
theorem reduce_overload (hp : Pairs N J) (budget : Budget N)
    (capacity : ∀ D : Finset Y, 2 * D.card ≤ (∑ y ∈ D, c y) + 1)
    (hOver : c q < countAt J univ q) :
    ∃ K : X → Finset Y, Pairs N K ∧ countAt K univ q < countAt J univ q ∧
      ∀ y, countAt K univ y ≤ max (c y) (countAt J univ y) := by
  classical
  by_contra! h
  let M := fun x => (N x).filter fun y => y ≠ q ∨ q ∈ J x
  let b := fun y => max (c y) (countAt J univ y)
  let R := univ.filter fun x => q ∈ J x
  have hm : Feasible M b J := by
    refine ⟨fun x => ⟨?_, (hp x).2⟩, fun y => le_max_right ..⟩
    intro y hy
    exact mem_filter.mpr ⟨(hp x).1 hy, by
      by_cases he : y = q
      · exact .inr (he ▸ hy)
      · exact .inl he⟩
  have locked (K) (hk : Feasible M b K) (x) (hx : x ∈ R) : q ∈ K x := by
    by_contra he
    have hs : (univ.filter fun z => q ∈ K z) ⊂ R := by
      refine ⟨?_, fun hb => he (mem_filter.mp (hb hx)).2⟩
      intro z hz
      have hz' := (hk.1 z).1 (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz').2.resolve_left (not_not.mpr rfl)⟩
    have hK : Pairs N K := fun z =>
      ⟨((hk.1 z).1.trans (filter_subset ..)), (hk.1 z).2⟩
    obtain ⟨y, hy⟩ := h K hK (card_lt_card hs)
    exact (not_lt_of_ge (hk.2 y)) hy
  obtain ⟨D,hqD,hsat,hclose⟩ := obstruction hm R (fun _ hx => (mem_filter.mp hx).2) locked
  let E := insert q D
  let U := univ.filter fun x => (J x ∩ E).Nonempty
  have hu (x : X) : x ∈ U ↔ (J x ∩ E).Nonempty := by simp [U]
  have hn (x : X) (hx : x ∈ U) : N x \ E ⊆ J x := by
    obtain ⟨y,hy⟩ := (hu x).1 hx
    obtain ⟨hyj,hye⟩ := mem_inter.mp hy
    have hrow : x ∈ R ∨ (J x ∩ D).Nonempty := by
      rcases mem_insert.mp hye with rfl | hd
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hyj⟩)
      · exact Or.inr ⟨y,mem_inter.mpr ⟨hyj,hd⟩⟩
    intro v hv
    obtain ⟨hvn,hve⟩ := mem_sdiff.mp hv
    simp only [E,mem_insert,not_or] at hve
    exact hclose x hrow (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvn,Or.inl hve.1⟩,hve.2⟩)
  have ub : U.card ≤ E.card := by
    refine le_trans (card_le_card ?_) (budget E)
    exact fun x hx => mem_filter.mpr ⟨mem_univ x,one_out hp (hn x hx) ((hu x).1 hx)⟩
  have lb : 2 * E.card ≤ ∑ y ∈ E, countAt J univ y := by
    have hc := capacity E
    unfold E at hc ⊢
    rw [sum_insert hqD] at hc ⊢
    have hs : (∑ y ∈ D, c y) ≤ ∑ y ∈ D, countAt J univ y := by
      apply sum_le_sum
      intro y hy
      rw [hsat y hy]
      exact le_max_left ..
    omega
  have hi := load_identity hp E U univ (fun x _ h' => (hu x).2 h')
  rw [univ_inter] at hi
  have bad : U ⊆ univ.filter fun x => (N x \ D).card ≤ 1 := by
    intro x hx
    have hz : (J x \ E).card ≤ ∑ z ∈ U, (J z \ E).card :=
      single_le_sum (f := fun z => (J z \ E).card) (fun _ _ => Nat.zero_le _) hx
    have hm' : N x \ D ⊆ {q} := by
      intro v hv
      rw [mem_singleton]
      by_contra hne
      have hw : v ∈ N x \ E := mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
        fun he => ((mem_insert.mp he).resolve_left hne |> (mem_sdiff.mp hv).2)⟩
      have hpos : 0 < (J x \ E).card :=
        card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hn x hx hw, (mem_sdiff.mp hw).2⟩⟩
      omega
    exact mem_filter.mpr ⟨mem_univ _, (card_le_card hm').trans (by simp)⟩
  have lim := (card_le_card bad).trans (budget D)
  have hc : E.card = D.card + 1 := card_insert_of_notMem hqD
  omega

/-- The column deletion inequality alone implies existence. No separate
maximum-flow or matching theorem is required. -/
theorem feasible_of_budget (budget : Budget N)
    (capacity : ∀ D : Finset Y, 2 * D.card ≤ (∑ y ∈ D, c y) + 1) :
    ∃ J, Feasible N c J := by
  classical
  have dense (x : X) : 2 ≤ (N x).card := by
    by_contra! hx
    have he := budget ∅
    have hpos : 0 < (univ.filter fun z => (N z \ ∅).card ≤ 1).card := by
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x, by simp; omega⟩⟩
    simp only [card_empty] at he
    omega
  choose J hJ using fun x => exists_subset_card_eq (dense x)
  let score (K : X → Finset Y) := ∑ y, (countAt K univ y - c y)
  let candidates := univ.filter (Pairs N)
  have hmem : J ∈ candidates := mem_filter.mpr ⟨mem_univ _,hJ⟩
  obtain ⟨L,hL,hmin⟩ := exists_min_image candidates score ⟨J,hmem⟩
  have hp : Pairs N L := (mem_filter.mp hL).2
  refine ⟨L,hp,fun q => ?_⟩
  by_contra! hq
  obtain ⟨K,hK,hlt,hb⟩ := reduce_overload hp budget capacity hq
  have hscore : score K < score L := by
    refine sum_lt_sum (fun y _ => ?_) ⟨q,mem_univ q,?_⟩
    · have hh := hb y
      omega
    · omega
  exact (not_lt_of_ge (hmin K (mem_filter.mpr ⟨mem_univ _,hK⟩))) hscore

end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Attaching leaves or isolated vertices preserves an induced forest. -/
lemma attach_leaves {A B : Set V} (ha : (G.induce A).IsAcyclic)
    (hl : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, u ∉ A → G.Adj u v → G.Adj u w → v = w) :
    (G.induce B).IsAcyclic := by
  classical
  intro v p hp
  have hs (u : B) (hu : u ∈ p.support) : (u : V) ∈ A := by
    by_contra hn
    have hc := Walk.IsCycle.rotate hu hp
    have h1 := Walk.adj_snd hc.not_nil
    have h2 := (Walk.adj_penultimate hc.not_nil).symm
    exact hc.snd_ne_penultimate (Subtype.ext (hl u u.property _ (p.rotate u hu).snd.property
      _ (p.rotate u hu).penultimate.property hn h1 h2))
  let e : G.induce B ↪g G := Embedding.induce B
  let w := p.map e.toHom
  have hm (z) (hz : z ∈ w.support) : z ∈ A := by
    rw [show w = p.map e.toHom from rfl, Walk.support_map] at hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact hs u hu
  apply ha (w.induce A hm)
  apply Walk.IsCycle.of_map (f := (Embedding.induce A).toHom)
  rw [Walk.map_induce]
  exact hp.map e.injective

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Incidences of an excluded independent set with the opposite class
of the chosen forest. -/
def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (R Y : Finset V)
    (x : ↥R) : Finset ↥Y :=
  univ.filter fun y => G.Adj x.val y.val

/-- The combinatorial budget follows from maximal cardinality of the forest.
Only the restored rows need to be independent. All of their neighbors in
the old forest must be among the chosen capacity vertices. -/
theorem budget_of_maximum_forest {F R Y : Finset V}
    (hF : (G.induce ↑F).IsAcyclic)
    (hmax : ∀ T : Finset V, (G.induce ↑T).IsAcyclic → T.card ≤ F.card)
    (hY : Y ⊆ F) (hR : Disjoint R F)
    (ind : ∀ x ∈ R, ∀ z ∈ R, ¬ G.Adj x z)
    (cover : ∀ x ∈ R, ∀ y ∈ F, G.Adj x y → y ∈ Y) :
    Budget (neighbors G R Y) := by
  classical
  intro D
  let P := univ.filter fun x => (neighbors G R Y x \ D).card ≤ 1
  let L := P.image (fun x : ↥R => x.val)
  let U := D.image (fun y : ↥Y => y.val)
  have subL : L ⊆ R := by
    intro x hx
    obtain ⟨u,-,rfl⟩ := mem_image.mp hx
    exact u.property
  have subU : U ⊆ F := by
    intro y hy
    obtain ⟨u,-,rfl⟩ := mem_image.mp hy
    exact hY u.property
  have dis : Disjoint (F \ U) L :=
    (hR.symm.mono_left sdiff_subset).mono_right subL
  have ht : (G.induce (↑((F \ U) ∪ L) : Set V)).IsAcyclic := by
    apply attach_leaves hF
    intro u hu v hv w hw huf huv huw
    have hl : u ∈ L :=
      (mem_union.mp hu).resolve_left (fun h => huf (mem_sdiff.mp h).1)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    have hnx (z : V) (hz : z ∈ (F \ U) ∪ L) (hadj : G.Adj x.val z) :
        ∃ y ∈ neighbors G R Y x \ D, y.val = z := by
      have hf := (mem_union.mp hz).resolve_right
        (fun hm => ind _ x.property z (subL hm) hadj)
      obtain ⟨hf',hn⟩ := mem_sdiff.mp hf
      let y : ↥Y := ⟨z, cover _ x.property z hf' hadj⟩
      have hy : y ∈ neighbors G R Y x := mem_filter.mpr ⟨mem_univ _,hadj⟩
      exact ⟨y,mem_sdiff.mpr ⟨hy,fun hy' => hn (mem_image.mpr ⟨y,hy',rfl⟩)⟩,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hnx v hv huv
    obtain ⟨z,hz,rfl⟩ := hnx w hw huw
    have eq : y = z := card_le_one.mp (mem_filter.mp hx).2 y hy z hz
    exact congrArg Subtype.val eq
  have bound := hmax _ ht
  rw [card_union_of_disjoint dis] at bound
  have hl : L.card = P.card := card_image_of_injective _ Subtype.val_injective
  have hu : U.card = D.card := card_image_of_injective _ Subtype.val_injective
  have hf := card_sdiff_add_card_eq_card subU
  change P.card ≤ D.card
  omega

/-- Feasibility and exclusion of forced even row subfamilies on one side of
the bipartite incidence problem, for an arbitrary reserved vertex r. -/
theorem forest_side {F R Y : Finset V}
    (hF : (G.induce ↑F).IsAcyclic)
    (hmax : ∀ T : Finset V, (G.induce ↑T).IsAcyclic → T.card ≤ F.card)
    (hY : Y ⊆ F) (hR : Disjoint R F)
    (ind : ∀ x ∈ R, ∀ z ∈ R, ¬ G.Adj x z)
    (cover : ∀ x ∈ R, ∀ y ∈ F, G.Adj x y → y ∈ Y)
    (r : ↥Y) :
    let valid := Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2)
    (∃ J, valid J) ∧
    ∀ J, valid J → ∀ P : Finset ↥R, (∀ y, Even (countAt J P y)) →
      (∀ K, valid K → ∀ x ∈ P, J x ⊆ K x) → P = ∅ := by
  have hb := budget_of_maximum_forest hF hmax hY hR ind cover
  exact ⟨feasible_of_budget hb (one_reserved r),
    fun _ hJ P he hf => no_even_forced r hJ hb P he hf⟩

end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {R Y : Finset V}

def Ends (J : ↥R → Finset ↥Y) (a b : V) : Prop :=
  ∃ (i : ↥R) (j : ↥Y), i.val = a ∧ j.val = b ∧ j ∈ J i

lemma backs {J : ↥R → Finset ↥Y} {a b : V} (e : Ends J a b) :
    a ∈ R ∧ b ∈ Y := by
  obtain ⟨i,j,rfl,rfl,-⟩ := e
  exact ⟨i.property,j.property⟩

def selected (G : SimpleGraph V) (J : ↥R → Finset ↥Y) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (Ends J a b ∨ Ends J b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Fits (G : SimpleGraph V) (R Y : Finset V) (r : V) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ (∀ a b, H.Adj a b → (a ∈ R ∧ b ∈ Y) ∨ (b ∈ R ∧ a ∈ Y)) ∧
  (∀ a ∈ R, (H.neighborSet a).ncard = 2) ∧
  (∀ b ∈ Y, (H.neighborSet b).ncard ≤ if b = r then 1 else 2)

variable [DecidableRel G.Adj]

lemma row_at {J : ↥R → Finset ↥Y} (dis : Disjoint R Y)
    (hp : Pairs (neighbors G R Y) J) (i : ↥R) :
    (selected G J).neighborSet i.val = Subtype.val '' (↑(J i) : Set ↥Y) := by
  ext b
  constructor
  · rintro ⟨-,e|e⟩
    · obtain ⟨u,j,hu,rfl,hj⟩ := e
      have eq : u = i := Subtype.ext hu
      exact ⟨j,eq ▸ hj,rfl⟩
    · exact (disjoint_left.mp dis i.property (backs e).2).elim
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(mem_filter.mp ((hp i).1 hj)).2,Or.inl ⟨i,j,rfl,rfl,hj⟩⟩

lemma col_at {J : ↥R → Finset ↥Y} (dis : Disjoint R Y)
    (hp : Pairs (neighbors G R Y) J) (j : ↥Y) :
    (selected G J).neighborSet j.val =
      Subtype.val '' (↑(univ.filter fun i => j ∈ J i) : Set ↥R) := by
  ext a
  constructor
  · rintro ⟨-,e|e⟩
    · exact (disjoint_left.mp dis (backs e).1 j.property).elim
    · obtain ⟨i,v,rfl,hv,hj⟩ := e
      have eq : v = j := Subtype.ext hv
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ hj⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hj := (mem_filter.mp hi).2
    exact ⟨(mem_filter.mp ((hp i).1 hj)).2.symm,Or.inr ⟨i,j,rfl,rfl,hj⟩⟩

lemma selected_fits {J : ↥R → Finset ↥Y} {r : ↥Y} (dis : Disjoint R Y)
    (hJ : Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2) J) :
    Fits G R Y r.val (selected G J) := by
  refine ⟨fun _ _ h => h.1,fun _ _ h => h.2.imp backs backs,?_,?_⟩
  · intro a ha
    have he := row_at dis hJ.1 ⟨a,ha⟩
    rw [he,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
    exact (hJ.1 _).2
  · intro b hb
    have he := col_at dis hJ.1 ⟨b,hb⟩
    rw [he,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
    simpa only [countAt,Subtype.ext_iff] using hJ.2 ⟨b,hb⟩
end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {p : V → Bool} {b : Bool} {x y : V} {H K : SimpleGraph V}

def rowsOf (S : Finset V) (p : V → Bool) (b : Bool) := S.filter fun v => p v ≠ b
def colsOf (S : Finset V) (p : V → Bool) (b : Bool) := Sᶜ.filter fun v => p v = b

lemma apart : Disjoint (rowsOf S p b) (colsOf S p b) := by
  exact disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2 (mem_filter.mp hb).2

lemma pick_colors (h : G.Colorable 2) (exy : G.Adj x y) :
    ∃ p : V → Bool, p x = true ∧ p y = false ∧
      ∀ ⦃u v⦄, G.Adj u v → p u ≠ p v := by
  obtain ⟨c⟩ := h
  refine ⟨fun v => decide (c v = c x),by simp,by simp [c.valid exy.symm],?_⟩
  intro u v huv
  have hne := c.valid huv
  simp only [ne_eq,decide_eq_decide]
  omega

lemma comp_coe (T : Finset V) : (↑(Tᶜ) : Set V) = (↑T : Set V)ᶜ := by
  ext
  exact mem_compl

lemma maximum (h : ∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card) :
    ∀ T : Finset V, (G.induce ↑T).IsAcyclic → T.card ≤ Sᶜ.card := by
  intro T hT
  have ht := h Tᶜ (by rw [comp_coe T,compl_compl]; exact hT)
  rw [card_compl] at ht ⊢
  have hS := card_le_univ S
  have hb := card_le_univ T
  omega

variable [DecidableRel G.Adj]

lemma choose_side (hc : ∀ ⦃u v⦄, G.Adj u v → p u ≠ p v)
    (hF : (G.induce ((↑S : Set V)ᶜ)).IsAcyclic)
    (hmin : ∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card)
    (r : ↥(colsOf S p b)) :
    let R := rowsOf S p b
    let Y := colsOf S p b
    let valid := Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2)
    (∃ J, valid J) ∧
    ∀ J, valid J → ∀ P : Finset ↥R, (∀ y, Even (countAt J P y)) →
      (∀ K, valid K → ∀ i ∈ P, J i ⊆ K i) → P = ∅ := by
  apply forest_side (F := Sᶜ) (by rw [comp_coe S]; exact hF) (maximum hmin)
    (filter_subset _ _)
  · exact disjoint_left.mpr fun _ ha hb => (mem_compl.mp hb) (mem_filter.mp ha).1
  · intro a ha z hz e
    have h := hc e
    have u := (mem_filter.mp ha).2
    have v := (mem_filter.mp hz).2
    revert h u v
    cases p a <;> cases p z <;> cases b <;> decide
  · intro a ha z hz e
    refine mem_filter.mpr ⟨hz,?_⟩
    have h := hc e
    have u := (mem_filter.mp ha).2
    revert h u
    cases p a <;> cases p z <;> cases b <;> decide

lemma exists_fit (hc : ∀ ⦃u v⦄, G.Adj u v → p u ≠ p v)
    (hF : (G.induce ((↑S : Set V)ᶜ)).IsAcyclic)
    (hmin : ∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card)
    (hx : x ∉ S) (px : p x = b) :
    ∃ H, Fits G (rowsOf S p b) (colsOf S p b) x H := by
  let r : ↥(colsOf S p b) := ⟨x,mem_filter.mpr ⟨mem_compl.mpr hx,px⟩⟩
  obtain ⟨J,hJ⟩ := (choose_side hc hF hmin r).1
  exact ⟨_,selected_fits apart hJ⟩
end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {p : V → Bool} {b : Bool} {x y : V} {H K : SimpleGraph V}

variable {d : Bool}

lemma crossing (h : Fits G (rowsOf S p b) (colsOf S p b) x H)
    {u v : V} (e : H.Adj u v) :
    (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  rcases h.2.1 u v e with ⟨a,c⟩|⟨a,c⟩
  · exact .inl ⟨(mem_filter.mp a).1,mem_compl.mp (mem_filter.mp c).1⟩
  · exact .inr ⟨(mem_filter.mp a).1,mem_compl.mp (mem_filter.mp c).1⟩

lemma isolated (ne : b ≠ d) (hk : Fits G (rowsOf S p d) (colsOf S p d) y K)
    {u v : V} (hu : u ∈ rowsOf S p b ∨ u ∈ colsOf S p b) : ¬ K.Adj u v := by
  intro e
  have hh := hk.2.1 u v e
  simp only [rowsOf,colsOf,mem_filter,mem_compl] at hu hh
  have all : p u = b ∨ p u = d := by revert ne; cases p u <;> cases b <;> cases d <;> decide
  grind

lemma just_one (ne : b ≠ d) (hk : Fits G (rowsOf S p d) (colsOf S p d) y K)
    {u : V} (hu : u ∈ rowsOf S p b ∨ u ∈ colsOf S p b) :
    (H ⊔ K).neighborSet u = H.neighborSet u := by
  ext v
  exact or_iff_left (isolated ne hk hu)

def validGraph (G : SimpleGraph V) (S : Finset V) (x y : V) (J : SimpleGraph V) : Prop :=
  J ≤ G ∧ (∀ u v, J.Adj u v → (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) ∧
  (∀ u ∈ S, (J.neighborSet u).ncard = 2) ∧
  (∀ v, v ∉ S → (J.neighborSet v).ncard ≤ (if v = x ∨ v = y then 1 else 2))

lemma combine (ne : b ≠ d) (px : p x = b) (py : p y = d)
    (hh : Fits G (rowsOf S p b) (colsOf S p b) x H)
    (hk : Fits G (rowsOf S p d) (colsOf S p d) y K) :
    validGraph G S x y (H ⊔ K) := by
  refine ⟨sup_le hh.1 hk.1,fun _ _ e => Or.elim e (crossing hh) (crossing hk),?_,?_⟩
  · intro u hu
    by_cases he : p u = b
    · have hr : u ∈ rowsOf S p d := mem_filter.mpr ⟨hu,he ▸ ne⟩
      rw [sup_comm,just_one ne.symm hh (.inl hr)]
      exact hk.2.2.1 u hr
    · have hr : u ∈ rowsOf S p b := mem_filter.mpr ⟨hu,he⟩
      rw [just_one ne hk (.inl hr)]
      exact hh.2.2.1 u hr
  · intro v hv
    have all : p v = b ∨ p v = d := by revert ne; cases p v <;> cases b <;> cases d <;> decide
    rcases all with e|e
    · have hv' : v ∈ colsOf S p b := mem_filter.mpr ⟨mem_compl.mpr hv,e⟩
      have vy : v ≠ y := fun eq => ne (e.symm.trans ((congrArg p eq).trans py))
      rw [just_one ne hk (.inr hv')]
      simpa only [vy,or_false] using hh.2.2.2 v hv'
    · have hv' : v ∈ colsOf S p d := mem_filter.mpr ⟨mem_compl.mpr hv,e⟩
      have vx : v ≠ x := fun eq => ne (px.symm.trans ((congrArg p eq.symm).trans e))
      rw [sup_comm,just_one ne.symm hh (.inr hv')]
      simpa only [vx,false_or] using hk.2.2.2 v hv'
end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {p : V → Bool} {b : Bool} {x y : V} {H K : SimpleGraph V}

def Internal (T : SimpleGraph V) (C : Set V) : Prop :=
  ∀ u ∈ C, ∃ v ∈ C, ∃ w ∈ C, v ≠ w ∧ T.Adj u v ∧ T.Adj u w

lemma internal_cycle {T : SimpleGraph V} {a : V} {q : T.Walk a a} (hq : q.IsCycle) :
    Internal T {v | v ∈ q.support} := by
  intro u hu
  have hm : u ∈ q.support := hu
  have hc := Walk.IsCycle.rotate hm hq
  refine ⟨(q.rotate u hm).snd,?_,(q.rotate u hm).penultimate,?_,
    hc.snd_ne_penultimate,Walk.adj_snd hc.not_nil,(Walk.adj_penultimate hc.not_nil).symm⟩
  · exact (Walk.mem_support_rotate_iff q u hm).mp (Walk.getVert_mem_support _ 1)
  · exact (Walk.mem_support_rotate_iff q u hm).mp (Walk.getVert_mem_support _ ((q.rotate u hm).length - 1))

lemma exhaust {U : Type} [DecidableEq U] {A : Finset U} {v w : U}
    (hc : A.card = 2) (hn : v ≠ w) (hv : v ∈ A) (hw : w ∈ A) :
    ∀ i ∈ A, i = v ∨ i = w := by
  have eq : ({v,w} : Finset U) = A :=
    eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by simp [hn,hc])
  rw [← eq]
  simp

variable {R Y : Finset V} {T : SimpleGraph V} {C : Set V} [DecidableRel G.Adj]
lemma rigidity {r : ↥Y} (dis : Disjoint R Y) (hc : Internal T C)
    (ht : ∀ H, Fits G R Y r.val H → ∀ u ∈ R, ∀ v, T.Adj u v → H.Adj u v)
    {J : ↥R → Finset ↥Y}
    (hJ : Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2) J)
    (i : ↥R) (hi : i.val ∈ C) :
    ∀ j ∈ J i, j.val ∈ C ∧ T.Adj i.val j.val := by
  obtain ⟨v,hv,w,hw,hne,ev,ew⟩ := hc _ hi
  have subs (z : V) (e : T.Adj i.val z) : z ∈ Subtype.val '' (↑(J i) : Set ↥Y) := by
    rw [← row_at dis hJ.1]
    exact ht _ (selected_fits dis hJ) _ i.property _ e
  obtain ⟨u,hu,rfl⟩ := subs v ev
  obtain ⟨z,hz,rfl⟩ := subs w ew
  intro j hj
  rcases exhaust (hJ.1 i).2 (fun eq : u = z => hne (congrArg Subtype.val eq)) hu hz j hj
    with rfl|rfl
  · exact ⟨hv,ev⟩
  · exact ⟨hw,ew⟩
end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {p : V → Bool} {b : Bool} {x y : V} {H K : SimpleGraph V}

variable {R Y : Finset V} {T : SimpleGraph V} {C : Set V} [DecidableRel G.Adj]

lemma constrained {J : ↥R → Finset ↥Y} {r : ↥Y} (dis : Disjoint R Y)
    (hJ : Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2) J)
    {i : ↥R} {j : ↥Y} (e : (selected G J).Adj i.val j.val) : j ∈ J i := by
  have h : j.val ∈ (selected G J).neighborSet i.val := e
  rw [row_at dis hJ.1] at h
  obtain ⟨z,hz,eq⟩ := h
  exact (show z = j from Subtype.ext eq) ▸ hz

lemma even_columns {r : ↥Y} (dis : Disjoint R Y) (hc : Internal T C)
    (ht : ∀ H, Fits G R Y r.val H → ∀ u ∈ R, ∀ v, T.Adj u v → H.Adj u v)
    (ht' : ∀ H, Fits G R Y r.val H → ∀ u ∈ Y, ∀ v, T.Adj u v → H.Adj u v)
    {J : ↥R → Finset ↥Y}
    (hJ : Feasible (neighbors G R Y) (fun y => if y = r then 1 else 2) J)
    [DecidablePred (· ∈ C)] (j : ↥Y) :
    Even (countAt J (univ.filter fun i => i.val ∈ C) j) := by
  let P := univ.filter fun i : ↥R => i.val ∈ C
  let A := P.filter fun i => j ∈ J i
  change Even A.card
  by_cases hz : A = ∅
  · simp [hz]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hz
  obtain ⟨hi,hij⟩ := mem_filter.mp hi
  have hj := (rigidity dis hc ht hJ i (mem_filter.mp hi).2 j hij).1
  obtain ⟨v,hv,w,hw,hne,ev,ew⟩ := hc _ hj
  have hit (z : V) (hz : z ∈ C) (e : T.Adj j.val z) : ∃ u ∈ A, u.val = z := by
    have ee := ht' _ (selected_fits dis hJ) j.val j.property z e
    have hm : z ∈ (selected G J).neighborSet j.val := ee
    rw [col_at dis hJ.1] at hm
    obtain ⟨u,hu,rfl⟩ := hm
    exact ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,(mem_filter.mp hu).2⟩,rfl⟩
  obtain ⟨u,hu,rfl⟩ := hit v hv ev
  obtain ⟨z,hh,rfl⟩ := hit w hw ew
  have lb : 1 < A.card := one_lt_card.mpr ⟨u,hu,z,hh,fun e => hne (congrArg Subtype.val e)⟩
  have ub : A.card ≤ countAt J univ j :=
    card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k,(mem_filter.mp hk).2⟩
  have cap : countAt J univ j ≤ if j = r then 1 else 2 := hJ.2 j
  have eq : A.card = 2 := by split at cap <;> omega
  rw [eq]
  exact ⟨1,rfl⟩
end ForcedIncidence

namespace ForcedIncidence
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {p : V → Bool} {b : Bool} {x y : V} {H K : SimpleGraph V}

variable {T : SimpleGraph V} {C : Set V} {d : Bool} [DecidableRel G.Adj]

lemma no_locked (hc : ∀ ⦃u v⦄, G.Adj u v → p u ≠ p v)
    (hF : (G.induce ((↑S : Set V)ᶜ)).IsAcyclic)
    (hmin : ∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card)
    (hx : x ∉ S) (ne : b ≠ d) (px : p x = b) (py : p y = d)
    (hk : Fits G (rowsOf S p d) (colsOf S p d) y K)
    (ht : ∀ J, validGraph G S x y J → T ≤ J) (hC : Internal T C) :
    ∀ a ∈ rowsOf S p b, a ∉ C := by
  classical
  let R := rowsOf S p b
  let Y := colsOf S p b
  let r : ↥Y := ⟨x,mem_filter.mpr ⟨mem_compl.mpr hx,px⟩⟩
  have sub (H) (hh : Fits G R Y r.val H) (u : V) (hu : u ∈ R ∨ u ∈ Y)
      (v : V) (e : T.Adj u v) : H.Adj u v :=
    Or.resolve_right (ht _ (combine ne px py hh hk) e) (isolated ne hk hu)
  have hr (H) (hh : Fits G R Y r.val H) (u : V) (hu : u ∈ R) :=
    sub H hh u (.inl hu)
  have hy (H) (hh : Fits G R Y r.val H) (u : V) (hu : u ∈ Y) :=
    sub H hh u (.inr hu)
  obtain ⟨⟨J,hJ⟩,free⟩ := choose_side hc hF hmin r
  let P := univ.filter fun i : ↥R => i.val ∈ C
  have hem : P = ∅ := by
    apply free J hJ P (even_columns apart hC hr hy hJ)
    intro L hL i hi j hj
    have e := (rigidity apart hC hr hJ i (mem_filter.mp hi).2 j hj).2
    exact constrained apart hL (hr _ (selected_fits apart hL) _ i.property _ e)
  intro a ha hca
  have hm : (⟨a,ha⟩ : ↥R) ∈ P := mem_filter.mpr ⟨mem_univ _,hca⟩
  rw [hem] at hm
  exact notMem_empty _ hm
end ForcedIncidence

open ForcedIncidence Finset
theorem Conjectures.WrittenOnTheWall.OzolsForcedCore : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Colorable 2 →
    ∀ S : Finset V,
    (G.induce ((↑S : Set V)ᶜ)).IsAcyclic →
    (∀ T : Finset V, (G.induce ((↑T : Set V)ᶜ)).IsAcyclic → S.card ≤ T.card) →
    ∀ x y : V, x ∉ S → y ∉ S → G.Adj x y →
    let cross := fun s h : V => (s ∈ S ∧ h ∉ S) ∨ (h ∈ S ∧ s ∉ S)
    let feasible := fun J : SimpleGraph V =>
      J ≤ G ∧ (∀ s h : V, J.Adj s h → cross s h) ∧
      (∀ s ∈ S, (J.neighborSet s).ncard = 2) ∧
      (∀ h : V, h ∉ S → (J.neighborSet h).ncard ≤ (if h = x ∨ h = y then 1 else 2))
    let forced : SimpleGraph V := {
      Adj := fun a b => G.Adj a b ∧ cross a b ∧ ∀ J : SimpleGraph V, feasible J → J.Adj a b
      symm := by
        constructor
        intro a b h
        exact ⟨h.1.symm, Or.comm.mp h.2.1, fun J hj => (h.2.2 J hj).symm⟩
      loopless := by
        constructor
        intro a h
        exact G.loopless.irrefl a h.1 }
    forced.IsAcyclic) := by
  classical
  intro V _ _ G hc S hF hmin x y hx hy hxy
  obtain ⟨p,px,py,hp⟩ := pick_colors hc hxy
  obtain ⟨H,hH⟩ := exists_fit hp hF hmin hx px
  obtain ⟨K,hK⟩ := exists_fit hp hF hmin hy py
  intro cross feasible forced
  have ht (J) (hJ : validGraph G S x y J) : forced ≤ J := by
    intro u v e
    exact e.2.2 J hJ
  have ht' (J) (hJ : validGraph G S y x J) : forced ≤ J := by
    apply ht J
    exact ⟨hJ.1,hJ.2.1,hJ.2.2.1,fun v hv => by
      simpa only [or_comm] using hJ.2.2.2 v hv⟩
  intro a q hq
  have hC := internal_cycle hq
  have out (u) (hu : u ∈ q.support) : u ∉ S := by
    intro hs
    by_cases he : p u = true
    · exact no_locked hp hF hmin hy (by decide) py px hH ht' hC u
        (mem_filter.mpr ⟨hs,by rw [he]; decide⟩) hu
    · exact no_locked hp hF hmin hx (by decide) px py hK ht hC u
        (mem_filter.mpr ⟨hs,he⟩) hu
  obtain ⟨z,hz,w,hw,-,e,-⟩ := hC a q.start_mem_support
  rcases e.2.1 with h|h
  · exact out a q.start_mem_support h.1
  · exact out z hz h.1
