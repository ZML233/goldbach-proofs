import Mathlib
/- Equality for the edge-cover gap via Tutte's theorem with universal auxiliary
vertices. Motivated by Le Cao's WEIGHTED-DIRECTION-COVER and the task brief. -/
open Finset SimpleGraph
namespace Rigid85
noncomputable section
open Classical
variable {n : ℕ}
abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
def Covers (E : Fam n) := ∀ i : Fin n, ∃ e ∈ E, i ∈ e
def Good (E : Fam n) (x : Finset (Fin n) → ℝ) :=
  (∀ e ∈ E, 0 ≤ x e) ∧ ∀ i : Fin n, 1 ≤ ∑ e ∈ E.filter (fun e => i ∈ e), x e
def Part (P : Fam n) :=
  (∀ T ∈ P, T.card = 3) ∧ ∀ i : Fin n, ∃! T, T ∈ P ∧ i ∈ T

variable {E : Fam n} {x : Finset (Fin n) → ℝ}
lemma count (hx : Good E x) (S : Finset (Fin n)) :
    (S.card : ℝ) ≤ ∑ e ∈ E, ((S ∩ e).card : ℝ) * x e := by
  calc
    _ = ∑ _i ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, ∑ e ∈ E.filter (fun e => i ∈ e), x e := sum_le_sum (fun i _ => hx.2 i)
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]

lemma bound (he : ∀ e ∈ E, e.card = 2) (hx : Good E x)
    (D S : Finset (Fin n)) (h : ∀ e ∈ E, (D ∩ e).card ≤ (S ∩ e).card) :
    (n:ℝ) + D.card ≤ 2 * ∑ e ∈ E, x e + S.card := by
  have hs := add_le_add (count hx D) (count hx Sᶜ)
  rw [← sum_add_distrib] at hs
  have hb : (∑ e ∈ E, (((D ∩ e).card : ℝ) * x e + ((Sᶜ ∩ e).card : ℝ) * x e)) ≤
      2 * ∑ e ∈ E, x e := by
    rw [mul_sum]
    refine sum_le_sum fun e he' => ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hx.1 _ he')
    have hh := card_inter_add_card_sdiff e S
    have hy := h e he'
    rw [inter_comm Sᶜ, ← sdiff_eq_inter_compl]
    rw [inter_comm e S] at hh
    exact_mod_cast (show (D ∩ e).card + (e \ S).card ≤ 2 by have := he _ he'; omega)
  have hc : (Sᶜ.card:ℝ) + S.card = n := by exact_mod_cast (by simp : Sᶜ.card + S.card = n)
  linarith

abbrev W (n d : ℕ) := Fin n ⊕ Fin d
def pad (E : Fam n) (d : ℕ) : SimpleGraph (W n d) where
  Adj a b := a ≠ b ∧ (∀ i j, a = Sum.inl i → b = Sum.inl j → ({i,j} : Finset (Fin n)) ∈ E)
  symm := ⟨fun a b h => ⟨Ne.symm h.1, fun i j hi hj => by rw [pair_comm]; exact h.2 j i hj hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma small (d : ℕ) (hc : Covers E) (hn : 0 < n)
    (h : ∃ M : (pad E d).Subgraph, M.IsPerfectMatching) :
    ∃ S : Fam n, S ⊆ E ∧ Covers S ∧ 2*S.card ≤ n+d := by
  obtain ⟨M,hm,hsp⟩ := h
  have hall : ∀ v : W n d, ∃! w, M.Adj v w := fun v => hm (by rw [hsp.verts_eq_univ]; trivial)
  choose f hf using fun v => (hall v).exists
  have inv : ∀ v, f (f v) = v := fun v => (hall _).unique (hf _) (hf v).symm
  have neq : ∀ v, v ≠ f v := fun v => (M.adj_sub (hf v)).1
  choose row hr ht using hc
  let F : W n d → W n d → Finset (Fin n)
    | .inl i, .inl j => {i,j}
    | .inl i, .inr _ => row i
    | .inr _, .inl i => row i
    | .inr _, .inr _ => row ⟨0,hn⟩
  let g := fun i => F i (f i)
  have hg : ∀ a b, (pad E d).Adj a b → F a b ∈ E := by
    rintro (i|i) (j|j) hab
    · exact hab.2 i j rfl rfl
    all_goals exact hr _
  have gf : ∀ i, g (f i) = g i := by
    intro i
    dsimp only [g]
    rw [inv]
    generalize f i = j
    cases i <;> cases j <;> simp [F,pair_comm]
  let S := univ.image g
  refine ⟨S, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := mem_image.mp he
    exact hg _ _ (M.adj_sub (hf v))
  · intro i
    refine ⟨g (.inl i),mem_image_of_mem _ (mem_univ _),?_⟩
    unfold g
    cases f (.inl i) <;> simp [F,ht]
  · have hcount : (univ : Finset (W n d)).card = ∑ e ∈ S, (univ.filter fun i => g i = e).card :=
      card_eq_sum_card_fiberwise (fun _ hi => mem_image_of_mem _ hi)
    simp only [card_univ, W, Fintype.card_sum, Fintype.card_fin] at hcount
    rw [hcount, mul_comm]
    calc
      _ = ∑ _e ∈ S, 2 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        rw [← card_pair (neq i)]
        exact card_le_card (by intro j hj; simp at hj; rcases hj with rfl|rfl <;> simp [gf])

def Pieces (E : Fam n) (S : Finset (Fin n)) (P : Fam n) :=
  (∀ T ∈ P, Odd T.card ∧ Disjoint T S) ∧
  (∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ A, i ∈ B → A = B) ∧
  ∀ T ∈ P, ∀ e ∈ E, Disjoint e S → ∀ i ∈ T, i ∈ e → e ⊆ T

lemma barrier (he : ∀ e ∈ E, e.card = 2) (d : ℕ) (hn : 0 < n)
    (hev : Even (n+d)) (h : ¬ ∃ M : (pad E d).Subgraph, M.IsPerfectMatching) :
    ∃ S P, Pieces E S P ∧ S.card + d + 2 ≤ P.card := by
  rw [tutte] at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  let K := (⊤ : (pad E d).Subgraph).deleteVerts u
  let G := K.coe
  change u.ncard < G.oddComponents.ncard at hu
  have hv : G.oddComponents.ncard % 2 = u.ncard % 2 := by
    have hd : Nat.card K.verts + u.ncard = n+d := by
      have heq : K.verts = uᶜ := by ext i; exact and_iff_right trivial
      rw [heq, Nat.card_coe_set_eq, Set.ncard_compl_add_ncard]
      simp [W]
    have hh := G.odd_ncard_oddComponents
    rw [Nat.odd_iff,Nat.odd_iff] at hh
    rw [Nat.even_iff] at hev
    omega
  have hl : u.ncard + 2 ≤ G.oddComponents.ncard := by omega
  have hr : ∀ j : Fin d, Sum.inr j ∈ u := by
    intro j
    by_contra hj
    let v : K.verts := ⟨Sum.inr j, trivial, hj⟩
    have ht : ∀ a : K.verts, G.connectedComponentMk a = G.connectedComponentMk v := by
      intro a
      by_cases ha : a = v
      · rw [ha]
      apply ConnectedComponent.sound
      apply Adj.reachable
      change K.Adj a.val v.val
      exact Subgraph.deleteVerts_adj.mpr ⟨trivial,a.property.2,trivial,hj,
        Subgraph.top_adj.mpr ⟨fun h => ha (Subtype.ext h),fun _ _ _ hf => by cases hf⟩⟩
    have hm : G.oddComponents.ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      intro c _ b _
      exact ConnectedComponent.ind (fun a => (ht a).trans (ConnectedComponent.ind
        (β := fun z => G.connectedComponentMk v = z) (fun w => (ht w).symm) b)) c
    omega
  let S := univ.filter fun i : Fin n => Sum.inl i ∈ u
  have hS (i : Fin n) : i ∈ S ↔ Sum.inl i ∈ u := by simp [S]
  have hsize : S.card + d ≤ u.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    let a : Fin n → W n d := Sum.inl
    let b : Fin d → W n d := Sum.inr
    have ht : Disjoint (S.image a) (univ.image b) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨_,_,rfl⟩ := mem_image.mp hi
      simp [a,b] at hj
    have hsub : S.image a ∪ univ.image b ⊆ u.toFinset := by
      intro i hi
      rw [Set.mem_toFinset]
      rcases mem_union.mp hi with h|h
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (hS x).mp hx
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h
        exact hr x
    have hc := card_le_card hsub
    rw [card_union_of_disjoint ht, card_image_of_injective S (show Function.Injective a from Sum.inl_injective),
      card_image_of_injective _ (show Function.Injective b from Sum.inr_injective),card_univ,Fintype.card_fin] at hc
    exact hc

  let f : K.verts → Fin n := fun v => Sum.elim id (fun _ => ⟨0,hn⟩) v.val
  have hf (v : K.verts) : Sum.inl (f v) = (v.val : W n d) := by
    obtain ⟨a,ha⟩ := v
    cases a with
    | inl i => rfl
    | inr j => exact (ha.2 (hr j)).elim
  have inj : Function.Injective f := fun a b eq => Subtype.ext (by rw [← hf a,← hf b,eq])
  let t (c : G.ConnectedComponent) : Finset (Fin n) := (f '' c.supp).toFinset
  have mt (c : G.ConnectedComponent) (i : Fin n) :
      i ∈ t c ↔ ∃ v : K.verts, G.connectedComponentMk v = c ∧ f v = i := by
    simp [t, ConnectedComponent.mem_supp_iff]
  have eq (c b : G.ConnectedComponent) (i : Fin n) (hi : i ∈ t c) (hj : i ∈ t b) : c = b := by
    obtain ⟨v,hv,rfl⟩ := (mt _ _).mp hi
    obtain ⟨w,hw,h⟩ := (mt _ _).mp hj
    rw [inj h,hv] at hw
    exact hw
  have it : Function.Injective t := by
    intro c b h
    obtain ⟨v,hv⟩ := c.nonempty_supp
    have ho : f v ∈ t c := (mt _ _).mpr ⟨v,(c.mem_supp_iff _).mp hv,rfl⟩
    exact eq _ _ _ ho (h ▸ ho)
  let P := G.oddComponents.toFinset.image t
  refine ⟨S,P,⟨?_,?_,?_⟩,?_⟩
  · intro T ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    rw [Set.mem_toFinset] at hc
    refine ⟨?_, Finset.disjoint_left.mpr ?_⟩
    · change Odd (f '' c.supp).toFinset.card
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ inj]
      exact hc
    · intro i hi hs
      obtain ⟨v,_,rfl⟩ := (mt _ _).mp hi
      exact v.property.2 ((hf v) ▸ ((hS _).mp hs))
  · intro A ha B hb i hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact congrArg t (eq _ _ _ hi hj)
  · intro T ht e he' hd i hi hie j hje
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,rfl⟩ := (mt _ _).mp hi
    by_cases hij : f v = j
    · exact (mt _ _).mpr ⟨v,hv,hij⟩
    have heq : {f v,j} = e := eq_of_subset_of_card_le (by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl <;> assumption) (by rw [card_pair hij, he _ he'])
    have huj : Sum.inl j ∉ u := fun h => Finset.disjoint_left.mp hd hje ((hS _).mpr h)
    let w : K.verts := ⟨Sum.inl j,trivial,huj⟩
    have hw : f w = j := rfl
    have ha : (pad E d).Adj v.val w.val := by
      rw [← hf v, ← hf w, hw]
      exact ⟨fun h => hij (Sum.inl.inj h), fun a b h k => by
        rw [← Sum.inl.inj h, ← Sum.inl.inj k, heq]; exact he'⟩
    have hadj : G.Adj v w := Subgraph.deleteVerts_adj.mpr
      ⟨trivial,v.property.2,trivial,huj,Subgraph.top_adj.mpr ha⟩
    exact (mt _ _).mpr ⟨w,(ConnectedComponent.sound hadj.reachable).symm.trans hv,hw⟩
  · unfold P
    rw [card_image_of_injective _ it, ← Set.ncard_eq_toFinset_card']
    omega

lemma blocks {S : Finset (Fin n)} {P : Fam n}
    (hp : Pieces E S P) (he : ∀ e ∈ E, e.card = 2) (hx : Good E x)
    (hc : 8 * (∑ e ∈ E, x e) + 3 * S.card ≤ 3 * (n:ℝ) + 3 * P.card) :
    2 * (∑ e ∈ E, x e) ≤ n ∧ S = ∅ ∧ Part P := by
  let B := P.filter fun T => T.card = 1
  let D := B.biUnion id
  have cp (Q : Fam n) (hq : Q ⊆ P) : (Q.biUnion id).card = ∑ T ∈ Q, T.card := by
    apply card_biUnion
    intro A ha C hb hn
    exact Finset.disjoint_left.mpr fun i hi hj => hn (hp.2.1 A (hq ha) C (hq hb) i hi hj)
  have cd : D.card = B.card := by
    unfold D
    rw [cp B (filter_subset _ _)]
    calc
      _ = ∑ _T ∈ B, 1 := sum_congr rfl fun t ht => (mem_filter.mp ht).2
      _ = _ := by simp
  have hh (e) (h : e ∈ E) : (D ∩ e).card ≤ (S ∩ e).card := by
    by_cases ht : (D ∩ e).Nonempty
    · obtain ⟨i,hi⟩ := ht
      obtain ⟨hd,hi⟩ := mem_inter.mp hi
      obtain ⟨T,hT,hTi⟩ := mem_biUnion.mp hd
      obtain ⟨hpT,hsT⟩ := mem_filter.mp hT
      have hs : ¬Disjoint e S := by
        intro heS
        have := card_le_card (hp.2.2 T hpT e h heS i hTi hi)
        rw [he _ h,hsT] at this; omega
      obtain ⟨j,hj,hjs⟩ := Finset.not_disjoint_iff.mp hs
      have hjd : j ∉ D := by
        intro hjd
        obtain ⟨A,ha,haj⟩ := mem_biUnion.mp hjd
        exact Finset.disjoint_left.mp (hp.1 _ (mem_filter.mp ha).1).2 haj hjs
      have h1 : D ∩ e ⊆ e.erase j := fun a ha => mem_erase.mpr
        ⟨fun eq => hjd (eq ▸ (mem_inter.mp ha).1), (mem_inter.mp ha).2⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem hj, he e h] at h2
      have h3 : 0 < (S ∩ e).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨hjs,hj⟩⟩
      omega
    · exact le_of_eq_of_le (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)) (Nat.zero_le _)
  have hX := bound he hx D S hh
  rw [cd] at hX
  have hY := bound he hx ∅ ∅ (fun _ _ => le_rfl)
  simp only [card_empty, Nat.cast_zero, add_zero] at hY
  have hsub : P.biUnion id ⊆ Sᶜ := by
    intro i hi
    obtain ⟨T,ht,hj⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr (Finset.disjoint_left.mp (hp.1 T ht).2 hj)
  have tot := card_le_card hsub
  rw [cp P (Subset.refl _)] at tot
  have sumS : Sᶜ.card + S.card = n := by simp
  have lower : 3 * P.card ≤ (∑ T ∈ P, T.card) + 2 * B.card := by
    have h1 : (∑ _T ∈ P, 3) ≤ ∑ T ∈ P, (T.card + if T.card = 1 then 2 else 0) := by
      refine sum_le_sum fun T hT => ?_
      have := (Nat.odd_iff.mp (hp.1 T hT).1)
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at h1
    simpa [B, mul_comm] using h1
  have hL : (3:ℝ)*P.card + S.card ≤ n+2*(B.card:ℝ) := by
    exact_mod_cast (show 3*P.card + S.card ≤ n + 2*B.card by omega)
  have zb : (B.card:ℝ) ≤ 0 := by linarith
  have bz : B.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast zb)
  have zs : (S.card:ℝ) ≤ 0 := by linarith
  have sz : S.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast zs)
  have hz : (n:ℝ) ≤ 3*P.card := by linarith
  have hn : n ≤ 3*P.card := by exact_mod_cast hz
  have h3 : ∀ T ∈ P, 3 ≤ T.card := by
    intro T hT
    have no : T.card ≠ 1 := fun eq => by
      have ht : 0 < B.card := card_pos.mpr ⟨T,mem_filter.mpr ⟨hT,eq⟩⟩
      omega
    have := (Nat.odd_iff.mp (hp.1 T hT).1)
    omega
  have hu : P.biUnion id = univ := by
    apply eq_univ_of_card
    rw [cp P (Subset.refl _), Fintype.card_fin]
    omega
  refine ⟨by linarith,card_eq_zero.mp sz, ?_, ?_⟩
  · intro T ht
    by_contra hh'
    have hlt := sum_lt_sum h3 ⟨T,ht,lt_of_le_of_ne (h3 T ht) (Ne.symm hh')⟩
    simp at hlt
    rw [mul_comm] at hlt
    omega
  · intro i
    obtain ⟨T,hT,hi⟩ := mem_biUnion.mp (show i ∈ P.biUnion id by rw [hu]; simp)
    exact ⟨T,⟨hT,hi⟩,fun A ha => hp.2.1 A ha.1 T hT i ha.2 hi⟩

lemma finish {P : Fam n} (hp : Pieces E ∅ P) (ht : Part P)
    (he : ∀ e ∈ E, e.card = 2) (hx : Good E x) (hx' : 2 * (∑ e ∈ E, x e) ≤ n) :
    E = P.biUnion (fun T => T.powersetCard 2) := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by rw [he e h];decide)
    obtain ⟨T,⟨hT,hTi⟩,_⟩ := ht.2 i
    exact mem_biUnion.mpr ⟨T,hT,mem_powersetCard.mpr ⟨hp.2.2 _ hT e h (by simp) i hTi hi,he _ h⟩⟩
  · intro h
    obtain ⟨T,hT,hm⟩ := mem_biUnion.mp h
    obtain ⟨hes,hec⟩ := mem_powersetCard.mp hm
    by_contra no
    have hc : (T \ e).card = 1 := by rw [card_sdiff_of_subset hes,ht.1 T hT,hec]
    have hh := bound he hx e (T \ e) (by
      intro a ha
      by_cases h : (e ∩ a).Nonempty
      · obtain ⟨i,hi⟩ := h
        obtain ⟨hi,hj⟩ := mem_inter.mp hi
        have hs := hp.2.2 _ hT a ha (by simp) i (hes hi) hj
        have hn : ¬a ⊆ e := fun h => no ((eq_of_subset_of_card_le h (by rw [he a ha,hec])) ▸ ha)
        obtain ⟨j,hja,hje⟩ := not_subset.mp hn
        have hu : 0 < ((T \ e) ∩ a).card :=
          card_pos.mpr ⟨j,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs hja,hje⟩,hja⟩⟩
        have hle : e ∩ a ⊆ a.erase j := fun u hu => mem_erase.mpr
          ⟨fun hj => hje (hj ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩
        have := card_le_card hle
        rw [card_erase_of_mem hja, he _ ha] at this
        omega
      · simp [not_nonempty_iff_eq_empty.mp h])
    rw [hec,hc] at hh
    norm_num at hh
    linarith

lemma converse {P : Fam n} (ht : Part P)
    (heq : E = P.biUnion (fun T => T.powersetCard 2)) :
    ∃ x, Good E x ∧ ∀ S : Fam n, S ⊆ E ∧ Covers S → 4 * (∑ e ∈ E, x e) ≤ 3 * (S.card:ℝ) := by
  have full (T) (hT : T ∈ P) (e : Finset (Fin n)) (h : e ⊆ T) (hh : e.card = 2) : e ∈ E :=
    heq.symm ▸ mem_biUnion.mpr ⟨T,hT,mem_powersetCard.mpr ⟨h,hh⟩⟩
  have near (e) (he : e ∈ E) : ∃! T, T ∈ P ∧ e ⊆ T := by
    rw [heq] at he
    obtain ⟨T,hT,h⟩ := mem_biUnion.mp he
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by omega)
    exact ⟨T,⟨hT,hsub⟩,fun a ha => (ht.2 i).unique ⟨ha.1,ha.2 hi⟩ ⟨hT,hsub hi⟩⟩
  refine ⟨fun _ => 1/2,⟨fun _ _ => by norm_num,?_⟩,?_⟩
  · intro i
    obtain ⟨T,⟨hT,hi⟩,_⟩ := ht.2 i
    obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp (show (T.erase i).card = 2 by
      rw [card_erase_of_mem hi,ht.1 _ hT])
    have h1 := mem_erase.mp (show j ∈ T.erase i by rw [hjk'];simp)
    have h2 := mem_erase.mp (show k ∈ T.erase i by rw [hjk'];simp)
    have hmem (l : Fin n) (hl : l ≠ i ∧ l ∈ T) :
        {i,l} ∈ E.filter (fun e => i ∈ e) :=
      mem_filter.mpr ⟨full T hT _ (insert_subset hi (singleton_subset_iff.mpr hl.2))
        (card_pair hl.1.symm), by simp⟩
    have hne : ({i,j} : Finset (Fin n)) ≠ {i,k} := by
      intro h
      have hj : j ∈ ({i,k} : Finset (Fin n)) := h ▸ (by simp : j ∈ ({i,j} : Finset (Fin n)))
      simp [h1.1,hjk] at hj
    have hle : 2 ≤ (E.filter (fun e => i ∈ e)).card := by
      rw [← card_pair hne]
      exact card_le_card (insert_subset (hmem _ h1) (singleton_subset_iff.mpr (hmem _ h2)))
    rw [sum_const,nsmul_eq_mul]
    linarith [show (2:ℝ) ≤ (E.filter (fun e => i ∈ e)).card by exact_mod_cast hle]

  · rintro S ⟨hs,hc⟩
    let A := fun T : Finset (Fin n) => S.filter (fun e => e ⊆ T)
    have hA : ∀ T ∈ P, 2 ≤ (A T).card := by
      intro T ht'
      have sub : T ⊆ (A T).biUnion id := by
        intro i hi
        obtain ⟨e,hse,hie⟩ := hc i
        obtain ⟨U,⟨hU,hes⟩,_⟩ := near e (hs hse)
        have heT := (ht.2 i).unique ⟨hU,hes hie⟩ ⟨ht',hi⟩
        subst U
        exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨hse,hes⟩,hie⟩
      have hle := (card_le_card sub).trans card_biUnion_le
      have hh : (∑ e ∈ A T, (id e).card) = ∑ _e ∈ A T, 2 := by
        refine sum_congr rfl fun e h => ?_
        have hu := hs (mem_filter.mp h).1
        rw [heq] at hu
        obtain ⟨_,_,hi⟩ := mem_biUnion.mp hu
        exact (mem_powersetCard.mp hi).2
      rw [ht.1 _ ht',hh] at hle
      simp at hle
      omega
    have hB : 2 * P.card ≤ S.card := by
      have hj : (↑P : Set _).PairwiseDisjoint A := by
        intro T ht' U hu h
        apply Finset.disjoint_left.mpr
        intro e he hf
        exact h ((near _ (hs (mem_filter.mp he).1)).unique ⟨ht',(mem_filter.mp he).2⟩
          ⟨hu,(mem_filter.mp hf).2⟩)
      have hi : P.biUnion A ⊆ S := by
        intro e he
        obtain ⟨_,_,ha⟩ := mem_biUnion.mp he
        exact (mem_filter.mp ha).1
      have hm := card_le_card hi
      rw [card_biUnion hj] at hm
      simpa [mul_comm] using (sum_le_sum hA).trans hm
    have hE : E.card ≤ 3 * P.card := by
      rw [heq]
      refine card_biUnion_le.trans ?_
      have hu : (∑ T ∈ P, (T.powersetCard 2).card) = ∑ _T ∈ P, 3 :=
        sum_congr rfl fun T hT => by rw [card_powersetCard,ht.1 _ hT];decide
      rw [hu];simp [mul_comm]
    rw [sum_const,nsmul_eq_mul]
    have h1 : (2:ℝ)*P.card ≤ S.card := by exact_mod_cast hB
    have h2 : (E.card:ℝ) ≤ 3 * P.card := by exact_mod_cast hE
    linarith

end
end Rigid85
open Rigid85



theorem Conjectures.Goldbach.Hpz85vRigid : (by
  classical
  exact
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = 2) →
      let cover := fun S : Finset (Finset (Fin n)) => S ⊆ E ∧ ∀ i : Fin n, ∃ e ∈ S, i ∈ e
      let ok := fun x : Finset (Fin n) → ℝ => (∀ e ∈ E, 0 ≤ x e) ∧
        ∀ i : Fin n, 1 ≤ ∑ e ∈ E.filter (fun e => i ∈ e), x e
      ((∃ x, ok x ∧ ∀ S, cover S → 4 * (∑ e ∈ E, x e) ≤ 3 * (S.card : ℝ)) ↔
        ∃ P : Finset (Finset (Fin n)), (∀ T ∈ P, T.card = 3) ∧
          (∀ i : Fin n, ∃! T, T ∈ P ∧ i ∈ T) ∧ E = P.biUnion (fun T => T.powersetCard 2))) := by
  classical
  intro n E he
  suffices goal : (∃ x, Good E x ∧ ∀ S : Fam n, S ⊆ E ∧ Covers S →
    4 * (∑ e ∈ E, x e) ≤ 3 * (S.card : ℝ)) ↔
      ∃ P, Rigid85.Part P ∧ E = P.biUnion (fun T => T.powersetCard 2) by
    simpa only [Good, Covers, Rigid85.Part, and_assoc] using goal
  constructor
  · rintro ⟨x,hx,h⟩
    have hc : Covers E := by
      intro i
      by_contra! h'
      have h0 := hx.2 i
      rw [show E.filter (fun e => i ∈ e) = ∅ by ext e; simp; exact h' e,sum_empty] at h0
      norm_num at h0
    have H := bound he hx ∅ ∅ (fun _ _ => le_rfl)
    simp only [card_empty, Nat.cast_zero, add_zero] at H
    obtain ⟨S,hS,hmin⟩ := exists_min_image (E.powerset.filter Covers) card
      ⟨E,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
    have hsmall := h S ⟨mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2⟩
    have hle : 2*n ≤ 3*S.card := by
      exact_mod_cast (by linarith : 2*(n:ℝ) ≤ 3*S.card)
    by_cases h0 : n = 0
    · have hnil : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he'
        have hb := card_le_univ e
        rw [Fintype.card_fin] at hb
        have := he _ he'
        omega
      exact ⟨∅,⟨by simp, fun i => by have := i.isLt; omega⟩,by simp [hnil]⟩
    by_cases hd : n+2 ≤ 2*S.card
    · let d := 2*S.card - (n+2)
      have hnd : n+d+2 = 2*S.card := by unfold d; omega
      have hev : Even (n+d) := by rw [Nat.even_iff]; omega
      have no : ¬∃ M : (pad E d).Subgraph, M.IsPerfectMatching := by
        intro hm
        obtain ⟨A,ha,hca,hn⟩ := small d hc (by omega) hm
        have := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ha,hca⟩)
        omega
      obtain ⟨L,P,hp,hl⟩ := barrier he d (by omega) hev no
      have ha : (L.card:ℝ) + 2*S.card ≤ n+P.card := by
        exact_mod_cast (show L.card+2*S.card ≤ n+P.card by omega)
      obtain ⟨hx',hl',ht⟩ := blocks hp he hx (by linarith)
      subst L
      exact ⟨P,ht, finish hp ht he hx hx'⟩
    · obtain ⟨e,he',_⟩ := hc ⟨0,by omega⟩
      have hb := card_le_univ e
      rw [Fintype.card_fin] at hb
      have := he _ he'
      have hn : n = 3 := by omega
      have ht : Rigid85.Part ({univ} : Fam n) := by
        refine ⟨by simp [hn],fun i => ⟨univ,by simp,fun T hT => mem_singleton.mp hT.1⟩⟩
      have hp : Pieces E ∅ {univ} := by
        simp [Pieces,hn] <;> decide
      have hcard : (S.card:ℝ) = 2 := by exact_mod_cast (show S.card = 2 by omega)
      refine ⟨{univ},ht,finish hp ht he hx ?_⟩
      have hn' : (n:ℝ) = 3 := by exact_mod_cast hn
      linarith
  · rintro ⟨P,hp,h⟩
    exact converse hp h
