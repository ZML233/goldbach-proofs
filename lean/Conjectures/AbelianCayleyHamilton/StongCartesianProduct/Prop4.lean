import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Prop4Win

namespace HamDecomp.StongProp4
open SimpleGraph


section Sets2
variable {V : Type} [DecidableEq V]

theorem r5c {P1 P2 Q1 Q2 R : Finset V} (h1 : P1.card = 3) (h2 : P2.card = 3) (h3 : Q1.card = 3)
    (h4 : Q2.card = 3) (h5 : R.card = 3) (i1 : ¬ Disjoint Q1 P1) (i2 : ¬ Disjoint Q2 P2) :
    (P1 ∪ P2 ∪ Q1 ∪ Q2 ∪ R).card + (R ∩ (P1 ∪ P2 ∪ Q1 ∪ Q2)).card ≤ 13 := by
  have a1 := Finset.card_union_le P1 P2
  have a2 := Finset.card_union_add_card_inter (P1 ∪ P2) Q1
  have a3 := Finset.card_union_add_card_inter (P1 ∪ P2 ∪ Q1) Q2
  have a4 := Finset.card_union_add_card_inter (P1 ∪ P2 ∪ Q1 ∪ Q2) R
  rw [Finset.inter_comm _ R] at a4
  have b1 : 0 < ((P1 ∪ P2) ∩ Q1).card := by
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.1 i1
    exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hy, hx⟩⟩
  have b2 : 0 < ((P1 ∪ P2 ∪ Q1) ∩ Q2).card := by
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.1 i2
    exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hy), hx⟩⟩
  omega

end Sets2

section Main2
variable {V : Type} [DecidableEq V] {ι : Type} {π : ι → Equiv.Perm V} {K : ℕ}

theorem fam3 {D : Finset V} {L : List (ι × V)} (hL : L.Pairwise (Dj π)) (hl : L.length + 3 = K)
    (hD : al π L ⊆ D) {p q s : ι × V} (hpq : Dj π p q) (hps : Dj π p s) (hqs : Dj π q s)
    (hp : ∀ m ∈ L, Dj π p m) (hq : ∀ m ∈ L, Dj π q m) (hs : ∀ m ∈ L, Dj π s m)
    (hpD : W π p ⊆ D) (hqD : W π q ⊆ D) (hsD : W π s ⊆ D) : Fam π K D (p :: q :: s :: L) where
  pw := by
    refine fam_cons (fam_cons (fam_cons hL hs) fun m hm => ?_) fun m hm => ?_
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact hqs
      · exact hq m hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact hpq
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact hps
        · exact hp m hm
  len := hl
  sub := Finset.union_subset hpD (Finset.union_subset hqD (Finset.union_subset hsD hD))

omit [DecidableEq V] in
theorem col3 {L : List (ι × V)} {p q s : ι × V} {f : ι} (h1 : f ≠ p.1) (h2 : f ≠ q.1)
    (h3 : f ≠ s.1) (h : ∀ m ∈ L, f ≠ m.1) : ∀ m ∈ p :: q :: s :: L, f ≠ m.1 := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h1
  · exact col2 h2 h3 h m hm

variable (π) in
/-- The vertices of the five 2-paths `p1, p2, q1, q2, r`. -/
def R5 (p1 p2 q1 q2 r : ι × V) : Finset V := W π p1 ∪ W π p2 ∪ W π q1 ∪ W π q2 ∪ W π r

theorem mem_R5 {p1 p2 q1 q2 r : ι × V} {u : V} : u ∈ R5 π p1 p2 q1 q2 r ↔
    u ∈ W π p1 ∨ u ∈ W π p2 ∨ u ∈ W π q1 ∨ u ∈ W π q2 ∨ u ∈ W π r := by
  simp only [R5, Finset.mem_union, or_assoc]

theorem dis_R5 {p1 p2 q1 q2 r : ι × V} {A : Finset V} : Disjoint A (R5 π p1 p2 q1 q2 r) ↔
    Disjoint A (W π p1) ∧ Disjoint A (W π p2) ∧ Disjoint A (W π q1) ∧ Disjoint A (W π q2) ∧
    Disjoint A (W π r) := by
  simp only [R5, Finset.disjoint_union_right, and_assoc]

variable [Fintype V]

variable (π) in
/-- The member `m` has a single 2-path of cycle `f`. -/
def At (f : ι) (D : Finset V) (m : ι × V) : Prop := ∃ u ∈ W π m, sg π f D u ≠ 0

theorem Fam.s3 (hK : Mx π K) {D : Finset V} {L : List (ι × V)} {p q s : ι × V}
    (h : Fam π K D (p :: q :: s :: L)) {f : ι} (hf : ∀ m ∈ p :: q :: s :: L, f ≠ m.1) {u : V}
    (hu : sg π f D u ≠ 0) (hL : u ∉ al π L) : u ∈ W π p ∨ u ∈ W π q ∨ u ∈ W π s := by
  obtain ⟨z, hz⟩ := sg_pos hu
  have := h.sx hK hf hz
  simp only [al, Finset.mem_union] at this
  tauto

omit [Fintype V] in
theorem Fam.sd {D : Finset V} {G : List (ι × V)} (h : Fam π K D G) {m : ι × V} (hm : m ∈ G)
    {f : ι} (hf : ∀ k ∈ G, f ≠ k.1) {u z : V} (hu : u ∈ W π m) (hz : W π (f, z) ∩ D = {u}) :
    ∀ k ∈ G, k ≠ m → Dj π (f, z) k := by
  obtain ⟨L', _, _, h3, h4, _⟩ := split_fam h.pw hm
  intro k hk hkm
  have hk' := ((h4 k).1 hk).resolve_left hkm
  exact ⟨hf k hk, sdis hz ((W_sub_al hk).trans h.sub) fun e =>
    Finset.disjoint_left.1 (h3 k hk').2 hu e⟩

theorem nc2 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {G : List (ι × V)}
    (hG : G.Pairwise (Dj π)) (hl : G.length = K) {m q r : ι × V} (hm : m ∈ G)
    (hq : ∀ k ∈ G, k ≠ m → Dj π q k) (hr : ∀ k ∈ G, k ≠ m → Dj π r k) (cq : m.1 ≠ q.1)
    (cr : m.1 ≠ r.1) (cqr : q.1 ≠ r.1) : False := by
  obtain ⟨L', h1, h2, h3, h4, _⟩ := split_fam hG hm
  have hne : ∀ k ∈ L', k ≠ m := fun k hk e => (h3 k hk).1 (by rw [e])
  exact nc1 hπ hK hn h2 (by omega) h3 (fun k hk => hq k ((h4 k).2 (Or.inr hk)) (hne k hk))
    (fun k hk => hr k ((h4 k).2 (Or.inr hk)) (hne k hk)) cq cr cqr

theorem nc3 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {D : Finset V}
    {G : List (ι × V)} (h : Fam π K D G) {m : ι × V} (hm : m ∈ G) {f g : ι}
    (hf : ∀ k ∈ G, f ≠ k.1) (hg : ∀ k ∈ G, g ≠ k.1) (hfg : f ≠ g) (h1 : At π f D m)
    (h2 : At π g D m) : False := by
  obtain ⟨u, hu, h1⟩ := h1
  obtain ⟨v, hv, h2⟩ := h2
  obtain ⟨x, hx⟩ := sg_pos h1
  obtain ⟨y, hy⟩ := sg_pos h2
  exact nc2 hπ hK hn h.pw h.len hm (q := (f, x)) (r := (g, y)) (h.sd hm hf hu hx)
    (h.sd hm hg hv hy) (hf m hm).symm (hg m hm).symm hfg

theorem cnt (hπ : Dec π) {f : ι} {D X : Finset V} {L : List (ι × V)} (hL : L.Pairwise (Dj π))
    (hD : D = al π L ∪ X) (hX : Disjoint (al π L) X) (hit : ∀ x, (W π (f, x) ∩ D).Nonempty) {N : ℕ}
    (hN : N ≤ (Finset.univ.filter fun x => W π (f, x) ⊆ D).card) :
    2 * Fintype.card V + N ≤ 9 * cn (At π f D) L + ∑ u ∈ X, sg π f D u + 3 * D.card := by
  have h := count_single hπ f D hit
  have e : ∀ g : V → ℕ, ∑ u ∈ D, g u = ∑ u ∈ al π L, g u + ∑ u ∈ X, g u := by
    intro g; rw [hD, Finset.sum_union hX]
  rw [e, sum_al hL] at h
  have h2 : (L.map fun p => ∑ u ∈ W π p, sg π f D u).sum ≤ 9 * cn (At π f D) L := by
    refine ls_le (fun p _ => ?_) fun p _ hp => ?_
    · have := Finset.sum_le_card_nsmul (W π p) (fun u => sg π f D u) 3 fun u _ => sg_le hπ f D u
      rw [card_W hπ] at this
      exact this
    · by_contra hc
      refine hp (Finset.sum_eq_zero fun u hu => ?_)
      by_contra h0
      exact hc ⟨u, hu, h0⟩
  omega

omit [Fintype V] in
theorem cen_sub (hπ : Dec π) {f : ι} {s y v : V} (hs : v ∈ W π (f, s)) (hy : v ∈ W π (f, y))
    (h : W π (f, s) ∩ W π (f, y) = {v}) : W π (f, v) ⊆ W π (f, s) ∪ W π (f, y) := by
  have ms : s ∈ W π (f, s) := mem_W.2 (Or.inr (Or.inl rfl))
  have my : y ∈ W π (f, y) := mem_W.2 (Or.inr (Or.inl rfl))
  have hne : s ≠ y := by
    rintro rfl
    have := card_W hπ (f, s)
    rw [Finset.inter_self] at h
    rw [h, Finset.card_singleton] at this
    omega
  have h1 := mem_W.1 (mem_W_comm.1 hs)
  have h2 := mem_W.1 (mem_W_comm.1 hy)
  intro z hz
  rw [Finset.mem_union]
  dsimp only at h1 h2
  rcases h1 with h1 | h1 | h1
  · rcases h2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inr (h2 ▸ hz)
    · rcases mem_W.1 hz with e | e | e <;> dsimp only at e
      · left; rw [e, ← h1]; exact ms
      · left; rw [e]; exact hs
      · right; rw [e, ← h2]; exact my
  · exact Or.inl (h1 ▸ hz)
  · rcases h2 with h2 | h2 | h2
    · rcases mem_W.1 hz with e | e | e <;> dsimp only at e
      · right; rw [e, ← h2]; exact my
      · left; rw [e]; exact hs
      · left; rw [e, ← h1]; exact ms
    · exact Or.inr (h2 ▸ hz)
    · exact absurd (h1.trans h2.symm) hne

/-- Replace a 2-path through `v` such that there is no single 2-path at `v`. -/
theorem fix1 (hπ : Dec π) {A : Finset V} {q : ι × V} {v : V} (hv : v ∈ W π q) (hvA : v ∉ A)
    (hq : Disjoint (W π q) A) : ∃ z, v ∈ W π (q.1, z) ∧ Disjoint (W π (q.1, z)) A ∧
      ∀ D, A ⊆ D → W π (q.1, z) ⊆ D → sg π q.1 D v = 0 := by
  by_cases h : ∃ s, v ∈ W π (q.1, s) ∧ Disjoint (W π (q.1, s)) A ∧ W π (q.1, s) ∩ W π q = {v}
  · obtain ⟨s, h1, h2, h3⟩ := h
    refine ⟨v, mem_W.2 (Or.inr (Or.inl rfl)), ?_, fun D _ h => sg_cen hπ h⟩
    exact Disjoint.mono_left (cen_sub hπ h1 (y := q.2) hv h3) (Finset.disjoint_union_left.2 ⟨h2, hq⟩)
  · refine ⟨q.2, hv, hq, fun D hA hD => ?_⟩
    by_contra h0
    obtain ⟨s, hs⟩ := sg_pos h0
    refine h ⟨s, (inter_mem hs).1, sdis hs hA hvA, Finset.Subset.antisymm ?_ ?_⟩
    · rw [← hs]; exact Finset.inter_subset_inter_left hD
    · rw [Finset.singleton_subset_iff]
      exact Finset.mem_inter.2 ⟨(inter_mem hs).1, hv⟩

theorem fix2 (hπ : Dec π) {A : Finset V} {q : ι × V} {v : V} (hvA : v ∉ A)
    (hq : Disjoint (W π q) A) : ∃ z, Disjoint (W π (q.1, z)) A ∧
      ∀ D, A ⊆ D → W π (q.1, z) ⊆ D → sg π q.1 D v = 0 := by
  by_cases h : ∃ s, v ∈ W π (q.1, s) ∧ Disjoint (W π (q.1, s)) A
  · obtain ⟨s, h1, h2⟩ := h
    obtain ⟨z, _, z2, z3⟩ := fix1 hπ (q := (q.1, s)) h1 hvA h2
    exact ⟨z, z2, z3⟩
  · refine ⟨q.2, hq, fun D hA hD => ?_⟩
    by_contra h0
    obtain ⟨s, hs⟩ := sg_pos h0
    exact h ⟨s, (inter_mem hs).1, sdis hs hA hvA⟩

omit [Fintype V] in
variable (π K) in
/-- Two members `p1, p2` of a maximum family with private 2-paths `q1, q2` of the same unused cycle
and a 2-path `r` of another unused cycle that meets only `p1` and `p2`. -/
structure Hc (L : List (ι × V)) (p1 p2 q1 q2 r : ι × V) : Prop where
  hL : L.Pairwise (Dj π)
  hl : L.length + 2 = K
  h1 : ∀ m ∈ L, Dj π p1 m
  h2 : ∀ m ∈ L, Dj π p2 m
  k1 : ∀ m ∈ L, Dj π q1 m
  k2 : ∀ m ∈ L, Dj π q2 m
  hr : ∀ m ∈ L, Dj π r m
  p12 : Dj π p1 p2
  p1q : Dj π p1 q2
  q1p : Dj π q1 p2
  cq : q1.1 = q2.1
  cr1 : r.1 ≠ p1.1
  cr2 : r.1 ≠ p2.1
  crq : r.1 ≠ q1.1
  i1 : ¬ Disjoint (W π r) (W π p1)
  i2 : ¬ Disjoint (W π r) (W π p2)

omit [Fintype V] in
variable (π K) in
/-- A configuration `Hc` and a member `p3` with two disjoint private 2-paths `x, y`. -/
structure Fc (L : List (ι × V)) (p1 p2 q1 q2 r p3 x y : ι × V) (u1 u2 : V) : Prop where
  h : Hc π K (p3 :: L) p1 p2 q1 q2 r
  hx : ∀ m ∈ L, Dj π x m
  hy : ∀ m ∈ L, Dj π y m
  xy : Disjoint (W π x) (W π y)
  xR : Disjoint (W π x) (R5 π p1 p2 q1 q2 r)
  yR : Disjoint (W π y) (R5 π p1 p2 q1 q2 r)
  hu1 : W π x ∩ W π p3 = {u1}
  hu2 : W π y ∩ W π p3 = {u2}

section Hcs
variable {L : List (ι × V)} {p1 p2 q1 q2 r p3 x y : ι × V} {u1 u2 : V}

omit [Fintype V]

theorem Hc.swap (h : Hc π K L p1 p2 q1 q2 r) : Hc π K L p2 p1 q2 q1 r :=
  ⟨h.hL, h.hl, h.h2, h.h1, h.k2, h.k1, h.hr, h.p12.symm, h.q1p.symm, h.p1q.symm, h.cq.symm,
    h.cr2, h.cr1, by rw [← h.cq]; exact h.crq, h.i2, h.i1⟩

theorem R5_swap : R5 π p2 p1 q2 q1 r = R5 π p1 p2 q1 q2 r := by
  ext u; rw [mem_R5, mem_R5]; tauto

theorem Fc.swap (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) :
    Fc π K L p2 p1 q2 q1 r p3 x y u1 u2 :=
  ⟨h.h.swap, h.hx, h.hy, h.xy, by rw [R5_swap]; exact h.xR, by rw [R5_swap]; exact h.yR, h.hu1,
    h.hu2⟩

theorem Fc.swap2 (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) :
    Fc π K L p1 p2 q1 q2 r p3 y x u2 u1 :=
  ⟨h.h, h.hy, h.hx, h.xy.symm, h.yR, h.xR, h.hu2, h.hu1⟩

theorem Hc.iq1 (hK : Mx π K) (h : Hc π K L p1 p2 q1 q2 r) : ¬ Disjoint (W π q1) (W π p1) :=
  fun e => ex3 hK h.hL h.hl ⟨by rw [h.cq]; exact h.p1q.1.symm, e⟩ h.q1p h.p12 h.k1 h.h1 h.h2

theorem Hc.iq2 (hK : Mx π K) (h : Hc π K L p1 p2 q1 q2 r) : ¬ Disjoint (W π q2) (W π p2) :=
  h.swap.iq1 hK

theorem Hc.vv (h : Hc π K L p1 p2 q1 q2 r) : ∃ v1 v2, v1 ∈ W π r ∧ v1 ∈ W π p1 ∧ v2 ∈ W π r ∧
    v2 ∈ W π p2 := by
  obtain ⟨v1, a1, a2⟩ := Finset.not_disjoint_iff.1 h.i1
  obtain ⟨v2, b1, b2⟩ := Finset.not_disjoint_iff.1 h.i2
  exact ⟨v1, v2, a1, a2, b1, b2⟩

variable (π) in
/-- The vertices of `r` in the other 2-paths, except `v1` and `v2`. -/
def Ex (p1 p2 q1 q2 r : ι × V) (v1 v2 : V) : Finset V :=
  ((W π r ∩ (W π p1 ∪ W π p2 ∪ W π q1 ∪ W π q2)).erase v1).erase v2

theorem mem_Ex {v1 v2 u : V} : u ∈ Ex π p1 p2 q1 q2 r v1 v2 ↔ u ≠ v2 ∧ u ≠ v1 ∧ u ∈ W π r ∧
    (u ∈ W π p1 ∨ u ∈ W π p2 ∨ u ∈ W π q1 ∨ u ∈ W π q2) := by
  simp only [Ex, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, or_assoc]

variable [Fintype V]

omit [Fintype V] in
theorem Hc.cR (hπ : Dec π) (hK : Mx π K) (h : Hc π K L p1 p2 q1 q2 r) {v1 v2 : V}
    (a1 : v1 ∈ W π r) (a2 : v1 ∈ W π p1) (b1 : v2 ∈ W π r) (b2 : v2 ∈ W π p2) :
    (R5 π p1 p2 q1 q2 r).card + (Ex π p1 p2 q1 q2 r v1 v2).card ≤ 11 := by
  have := r5c (card_W hπ p1) (card_W hπ p2) (card_W hπ q1) (card_W hπ q2) (card_W hπ r)
    (h.iq1 hK) (h.iq2 hK)
  have hne : v2 ≠ v1 := by
    rintro rfl
    exact Finset.disjoint_left.1 h.p12.2 a2 b2
  have m1 : v1 ∈ W π r ∩ (W π p1 ∪ W π p2 ∪ W π q1 ∪ W π q2) := by
    simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have m2 : v2 ∈ (W π r ∩ (W π p1 ∪ W π p2 ∪ W π q1 ∪ W π q2)).erase v1 := by
    simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union]; tauto
  have e1 := Finset.card_erase_of_mem m1
  have e2 := Finset.card_erase_of_mem m2
  have e3 := Finset.card_pos.2 ⟨_, m1⟩
  have e4 := Finset.card_pos.2 ⟨_, m2⟩
  unfold Ex R5
  omega

/-- The unused cycle of `r` has no single 2-path at the five 2-paths. -/
theorem Hc.nd (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Hc π K L p1 p2 q1 q2 r) {D : Finset V} (sL : al π L ⊆ D)
    (s1 : W π p1 ⊆ D) (s2 : W π p2 ⊆ D) {u : V} (hu : u ∉ al π L) : sg π r.1 D u = 0 := by
  by_contra h0
  have F : Fam π K D (p1 :: p2 :: L) := fam2 h.hL h.hl sL h.p12 h.h1 h.h2 s1 s2
  have cd : ∀ m ∈ p1 :: p2 :: L, r.1 ≠ m.1 := col2 h.cr1 h.cr2 fun m hm => (h.hr m hm).1
  have m1 : p1 ∈ p1 :: p2 :: L := List.mem_cons_self
  have m2 : p2 ∈ p1 :: p2 :: L := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨z, hz⟩ := sg_pos h0
  rcases F.s2 hK cd h0 hu with e | e
  · refine nc2 hπ hK hn F.pw F.len m1 (q := q1) (fun k hk hne => ?_) (F.sd m1 cd e hz)
      (by rw [h.cq]; exact h.p1q.1) h.cr1.symm h.crq.symm
    rcases List.mem_cons.1 hk with rfl | hk
    · exact absurd rfl hne
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact h.q1p
      · exact h.k1 k hk
  · refine nc2 hπ hK hn F.pw F.len m2 (q := q2) (fun k hk hne => ?_) (F.sd m2 cd e hz)
      (by rw [← h.cq]; exact h.q1p.1.symm) h.cr2.symm (by rw [← h.cq]; exact h.crq.symm)
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.p1q.symm
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl hne
      · exact h.k2 k hk

end Hcs

/-! #### Counting in a full configuration -/

section Fcs
variable {L : List (ι × V)} {p1 p2 q1 q2 r p3 x y : ι × V} {u1 u2 : V}

omit [Fintype V]

variable (π) in
def fD (L : List (ι × V)) (p1 p2 q1 q2 r p3 x y : ι × V) : Finset V :=
  al π L ∪ (R5 π p1 p2 q1 q2 r ∪ U3 π p3 x y)

theorem fD_L : al π L ⊆ fD π L p1 p2 q1 q2 r p3 x y := Finset.subset_union_left

theorem fD_R : R5 π p1 p2 q1 q2 r ⊆ fD π L p1 p2 q1 q2 r p3 x y :=
  Finset.subset_union_left.trans Finset.subset_union_right

theorem fD_T : U3 π p3 x y ⊆ fD π L p1 p2 q1 q2 r p3 x y :=
  Finset.subset_union_right.trans Finset.subset_union_right

theorem fD_sub : W π p1 ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧ W π p2 ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧
    W π q1 ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧ W π q2 ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧
    W π r ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧ W π p3 ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧
    W π x ⊆ fD π L p1 p2 q1 q2 r p3 x y ∧ W π y ⊆ fD π L p1 p2 q1 q2 r p3 x y := by
  refine ⟨fun u h => fD_R (mem_R5.2 ?_), fun u h => fD_R (mem_R5.2 ?_),
    fun u h => fD_R (mem_R5.2 ?_), fun u h => fD_R (mem_R5.2 ?_), fun u h => fD_R (mem_R5.2 ?_),
    fun u h => fD_T (mem_U3.2 ?_), fun u h => fD_T (mem_U3.2 ?_), fun u h => fD_T (mem_U3.2 ?_)⟩ <;>
    simp only [h, true_or, or_true]

variable (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2)
include h

theorem Fc.pw : L.Pairwise (Dj π) := (List.pairwise_cons.1 h.h.hL).2
theorem Fc.h3 : ∀ m ∈ L, Dj π p3 m := (List.pairwise_cons.1 h.h.hL).1
theorem Fc.len : L.length + 3 = K := h.h.hl
theorem Fc.h1 : ∀ m ∈ L, Dj π p1 m := fun m hm => h.h.h1 m (List.mem_cons_of_mem _ hm)
theorem Fc.h2 : ∀ m ∈ L, Dj π p2 m := fun m hm => h.h.h2 m (List.mem_cons_of_mem _ hm)
theorem Fc.k1 : ∀ m ∈ L, Dj π q1 m := fun m hm => h.h.k1 m (List.mem_cons_of_mem _ hm)
theorem Fc.k2 : ∀ m ∈ L, Dj π q2 m := fun m hm => h.h.k2 m (List.mem_cons_of_mem _ hm)
theorem Fc.hr : ∀ m ∈ L, Dj π r m := fun m hm => h.h.hr m (List.mem_cons_of_mem _ hm)
theorem Fc.p13 : Dj π p1 p3 := h.h.h1 _ List.mem_cons_self
theorem Fc.p23 : Dj π p2 p3 := h.h.h2 _ List.mem_cons_self
theorem Fc.q13 : Dj π q1 p3 := h.h.k1 _ List.mem_cons_self
theorem Fc.q23 : Dj π q2 p3 := h.h.k2 _ List.mem_cons_self
theorem Fc.r3 : Dj π r p3 := h.h.hr _ List.mem_cons_self

theorem Fc.dRT : Disjoint (R5 π p1 p2 q1 q2 r) (U3 π p3 x y) := by
  rw [dis_U3]
  refine ⟨Disjoint.symm (dis_R5.2 ⟨?_, ?_, ?_, ?_, ?_⟩), h.xR.symm, h.yR.symm⟩
  · exact h.p13.2.symm
  · exact h.p23.2.symm
  · exact h.q13.2.symm
  · exact h.q23.2.symm
  · exact h.r3.2.symm

theorem Fc.dL : Disjoint (al π L) (R5 π p1 p2 q1 q2 r ∪ U3 π p3 x y) := by
  rw [Finset.disjoint_union_right, dis_R5, dis_U3]
  exact ⟨⟨al_dis h.h1, al_dis h.h2, al_dis h.k1, al_dis h.k2, al_dis h.hr⟩, al_dis h.h3,
    al_dis h.hx, al_dis h.hy⟩

theorem Fc.nR {u : V} (hu : u ∈ R5 π p1 p2 q1 q2 r) :
    u ∉ al π L ∧ u ∉ W π p3 ∧ u ∉ W π x ∧ u ∉ W π y := by
  have e : ∀ s, u ∈ s → s ⊆ U3 π p3 x y → False := fun s h1 h2 =>
    Finset.disjoint_left.1 h.dRT hu (h2 h1)
  exact ⟨fun h' => Finset.disjoint_left.1 h.dL h' (Finset.mem_union_left _ hu),
    fun h' => Finset.disjoint_left.1 h.dRT hu (mem_U3.2 (Or.inl h')),
    fun h' => Finset.disjoint_left.1 h.dRT hu (mem_U3.2 (Or.inr (Or.inl h'))),
    fun h' => Finset.disjoint_left.1 h.dRT hu (mem_U3.2 (Or.inr (Or.inr h')))⟩

theorem Fc.nT {u : V} (hu : u ∈ U3 π p3 x y) :
    u ∉ al π L ∧ u ∉ W π p1 ∧ u ∉ W π p2 ∧ u ∉ W π q1 ∧ u ∉ W π q2 ∧ u ∉ W π r := by
  have e : ∀ s : ι × V, W π s ⊆ R5 π p1 p2 q1 q2 r → u ∉ W π s := fun s h1 h2 =>
    Finset.disjoint_left.1 h.dRT (h1 h2) hu
  refine ⟨fun h' => Finset.disjoint_left.1 h.dL h' (Finset.mem_union_right _ hu), e _ ?_, e _ ?_,
    e _ ?_, e _ ?_, e _ ?_⟩ <;> intro v hv <;> rw [mem_R5] <;> simp only [hv, true_or, or_true]

variable [Fintype V]

omit [Fintype V] in
theorem Fc.cD (hπ : Dec π) (hK : Mx π K) {v1 v2 : V}
    (a1 : v1 ∈ W π r) (a2 : v1 ∈ W π p1) (b1 : v2 ∈ W π r) (b2 : v2 ∈ W π p2) :
    (fD π L p1 p2 q1 q2 r p3 x y).card + (Ex π p1 p2 q1 q2 r v1 v2).card ≤ 3 * K + 9 := by
  have e1 := h.h.cR hπ hK a1 a2 b1 b2
  have e2 := card_U3 hπ (p := p3) (q := x) (r := y)
    (fun e => by
      have := (inter_mem h.hu1); exact Finset.disjoint_left.1 e this.2 this.1)
    (fun e => by
      have := (inter_mem h.hu2); exact Finset.disjoint_left.1 e this.2 this.1)
  have e3 := h.len
  rw [fD, Finset.card_union_of_disjoint h.dL, Finset.card_union_of_disjoint h.dRT, card_al hπ h.pw]
  omega

/-- The final count. -/
theorem Fc.fin (hπ : Dec π) {f g z : ι} {Nf Ng Nz : ℕ}
    (tf : ∀ x', (W π (f, x') ∩ fD π L p1 p2 q1 q2 r p3 x y).Nonempty)
    (tg : ∀ x', (W π (g, x') ∩ fD π L p1 p2 q1 q2 r p3 x y).Nonempty)
    (tz : ∀ x', (W π (z, x') ∩ fD π L p1 p2 q1 q2 r p3 x y).Nonempty)
    (nf : Nf ≤ (Finset.univ.filter fun x' => W π (f, x') ⊆ fD π L p1 p2 q1 q2 r p3 x y).card)
    (ng : Ng ≤ (Finset.univ.filter fun x' => W π (g, x') ⊆ fD π L p1 p2 q1 q2 r p3 x y).card)
    (nz : Nz ≤ (Finset.univ.filter fun x' => W π (z, x') ⊆ fD π L p1 p2 q1 q2 r p3 x y).card)
    (c1 : ∀ m ∈ L, At π f (fD π L p1 p2 q1 q2 r p3 x y) m →
      At π g (fD π L p1 p2 q1 q2 r p3 x y) m → False)
    (c2 : ∀ m ∈ L, At π g (fD π L p1 p2 q1 q2 r p3 x y) m →
      At π z (fD π L p1 p2 q1 q2 r p3 x y) m → False)
    (c3 : ∀ m ∈ L, At π z (fD π L p1 p2 q1 q2 r p3 x y) m →
      At π f (fD π L p1 p2 q1 q2 r p3 x y) m → False)
    {Xf Xg Xz Yf Yg Yz : Finset V}
    (hXf : ∀ u ∈ R5 π p1 p2 q1 q2 r, sg π f (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Xf)
    (hXg : ∀ u ∈ R5 π p1 p2 q1 q2 r, sg π g (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Xg)
    (hXz : ∀ u ∈ R5 π p1 p2 q1 q2 r, sg π z (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Xz)
    (hYf : ∀ u ∈ U3 π p3 x y, sg π f (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Yf)
    (hYg : ∀ u ∈ U3 π p3 x y, sg π g (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Yg)
    (hYz : ∀ u ∈ U3 π p3 x y, sg π z (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Yz) :
    ∃ a b c, a + b + c ≤ L.length ∧
      2 * Fintype.card V + Nf ≤ 9 * a + 3 * Xf.card + 3 * Yf.card +
        3 * (fD π L p1 p2 q1 q2 r p3 x y).card ∧
      2 * Fintype.card V + Ng ≤ 9 * b + 3 * Xg.card + 3 * Yg.card +
        3 * (fD π L p1 p2 q1 q2 r p3 x y).card ∧
      2 * Fintype.card V + Nz ≤ 9 * c + 3 * Xz.card + 3 * Yz.card +
        3 * (fD π L p1 p2 q1 q2 r p3 x y).card := by
  have key : ∀ {f : ι} {N : ℕ} {X Y : Finset V},
      (∀ x', (W π (f, x') ∩ fD π L p1 p2 q1 q2 r p3 x y).Nonempty) →
      N ≤ (Finset.univ.filter fun x' => W π (f, x') ⊆ fD π L p1 p2 q1 q2 r p3 x y).card →
      (∀ u ∈ R5 π p1 p2 q1 q2 r, sg π f (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ X) →
      (∀ u ∈ U3 π p3 x y, sg π f (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0 → u ∈ Y) →
      2 * Fintype.card V + N ≤ 9 * cn (At π f (fD π L p1 p2 q1 q2 r p3 x y)) L + 3 * X.card +
        3 * Y.card + 3 * (fD π L p1 p2 q1 q2 r p3 x y).card := by
    intro f N X Y t1 t2 t3 t4
    have e := cnt hπ h.pw (f := f) rfl h.dL t1 t2
    rw [Finset.sum_union h.dRT] at e
    have e1 := bd0 (sg_le hπ f _) t3
    have e2 := bd0 (sg_le hπ f _) t4
    unfold fD at e1 e2 ⊢
    omega
  exact ⟨_, _, _, cn3 c1 c2 c3, key tf nf hXf hYf, key tg ng hXg hYg, key tz nz hXz hYz⟩

end Fcs

end Main2

/-! ### The full configurations are impossible -/

section Main3
variable {V : Type} [DecidableEq V] {ι : Type} {π : ι → Equiv.Perm V} {K : ℕ}
variable {L : List (ι × V)} {p1 p2 q1 q2 r p3 x y : ι × V} {u1 u2 : V}

theorem or3a {A B C : Prop} (h : A ∨ B ∨ C) (hB : ¬ B) (hC : ¬ C) : A := by tauto
theorem or3c {A B C : Prop} (h : A ∨ B ∨ C) (hA : ¬ A) (hB : ¬ B) : C := by tauto
theorem or3l {A B C : Prop} (h : A ∨ B ∨ C) (hC : ¬ C) : A ∨ B := by tauto
theorem or3r {A B C : Prop} (h : A ∨ B ∨ C) (hA : ¬ A) : B ∨ C := by tauto

theorem mem_one {A B : Finset V} {u v : V} (h : A ∩ B = {v}) (h1 : u ∈ A) (h2 : u ∈ B) : u = v := by
  have : u ∈ A ∩ B := Finset.mem_inter.2 ⟨h1, h2⟩
  rwa [h, Finset.mem_singleton] at this

theorem Fc.T2 (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) {u : V} (h1 : u ∈ W π x ∨ u ∈ W π y)
    (h2 : u ∈ W π p3) : u ∈ ({u1, u2} : Finset V) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases h1 with h1 | h1
  · exact Or.inl (mem_one h.hu1 h1 h2)
  · exact Or.inr (mem_one h.hu2 h1 h2)

variable [Fintype V]

theorem Fc.nd (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (u : V) (hu : u ∈ R5 π p1 p2 q1 q2 r)
    (h0 : sg π r.1 (fD π L p1 p2 q1 q2 r p3 x y) u ≠ 0) : u ∈ (∅ : Finset V) := by
  refine absurd (h.h.nd hπ hK hn (Finset.union_subset fD_sub.2.2.2.2.2.1 fD_L) fD_sub.1
    fD_sub.2.1 fun h' => ?_) h0
  rcases Finset.mem_union.1 h' with h' | h'
  · exact (h.nR hu).2.1 h'
  · exact (h.nR hu).1 h'

/-- The full configuration in which `x` and `y` use the cycles of `p1` and `p2`. -/
theorem fcc0 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (cx : x.1 = p1.1) (cy : y.1 = p2.1) {v1 v2 : V}
    (a1 : v1 ∈ W π r) (a2 : v1 ∈ W π p1) (b1 : v2 ∈ W π r) (b2 : v2 ∈ W π p2)
    (s1 : sg π q1.1 (fD π L p1 p2 q1 q2 r p3 x y) v1 = 0)
    (s2 : sg π q1.1 (fD π L p1 p2 q1 q2 r p3 x y) v2 = 0) : False := by
  have hc := h.cD hπ hK a1 a2 b1 b2
  have hnR := fun u hu => h.nR (u := u) hu
  have hnT := fun u hu => h.nT (u := u) hu
  have hlen := h.len
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ :=
    fD_sub (π := π) (L := L) (p1 := p1) (p2 := p2) (q1 := q1) (q2 := q2) (r := r) (p3 := p3)
      (x := x) (y := y)
  obtain ⟨x1, x2, x3, x4, x5⟩ := dis_R5.1 h.xR
  obtain ⟨y1, y2, y3, y4, y5⟩ := dis_R5.1 h.yR
  have e1 : p1.1 ≠ q1.1 := by rw [h.h.cq]; exact h.h.p1q.1
  have e2 : p2.1 ≠ q1.1 := h.h.q1p.1.symm
  have e2' : p2.1 ≠ q2.1 := by rw [← h.h.cq]; exact e2
  have xy' : Dj π x y := ⟨by rw [cx, cy]; exact h.h.p12.1, h.xy⟩
  have cL := fun m hm => (h.k1 m hm).1
  have dL := fun m hm => (h.hr m hm).1
  have eL := fun m hm => (h.h3 m hm).1
  have G1 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: y :: r :: L) :=
    fam3 h.pw h.len fD_L xy' ⟨by rw [cx]; exact h.h.cr1.symm, x5⟩
      ⟨by rw [cy]; exact h.h.cr2.symm, y5⟩ h.hx h.hy h.hr S7 S8 S5
  have G2 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (p3 :: p1 :: p2 :: L) :=
    fam3 h.pw h.len fD_L h.p13.symm h.p23.symm h.h.p12 h.h3 h.h1 h.h2 S6 S1 S2
  have G3 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: y :: q1 :: L) :=
    fam3 h.pw h.len fD_L xy' ⟨by rw [cx]; exact e1, x3⟩ ⟨by rw [cy]; exact e2, y3⟩
      h.hx h.hy h.k1 S7 S8 S3
  have G4 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: y :: q2 :: L) :=
    fam3 h.pw h.len fD_L xy' ⟨by rw [cx]; exact h.h.p1q.1, x4⟩ ⟨by rw [cy]; exact e2', y4⟩
      h.hx h.hy h.k2 S7 S8 S4
  have G5 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (y :: p1 :: q2 :: L) :=
    fam3 h.pw h.len fD_L ⟨by rw [cy]; exact h.h.p12.1.symm, y1⟩ ⟨by rw [cy]; exact e2', y4⟩
      h.h.p1q h.hy h.h1 h.k2 S8 S1 S4
  have G6 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: q1 :: p2 :: L) :=
    fam3 h.pw h.len fD_L ⟨by rw [cx]; exact e1, x3⟩ ⟨by rw [cx]; exact h.h.p12.1, x2⟩
      h.h.q1p h.hx h.k1 h.h2 S7 S3 S2
  have crq2 : r.1 ≠ q2.1 := by rw [← h.h.cq]; exact h.h.crq
  have rx : r.1 ≠ x.1 := by rw [cx]; exact h.h.cr1
  have ry : r.1 ≠ y.1 := by rw [cy]; exact h.h.cr2
  have ex : p3.1 ≠ x.1 := by rw [cx]; exact h.p13.1.symm
  have ey : p3.1 ≠ y.1 := by rw [cy]; exact h.p23.1.symm
  have qx : q1.1 ≠ x.1 := by rw [cx]; exact e1.symm
  have qy : q1.1 ≠ y.1 := by rw [cy]; exact e2.symm
  have c1 := col3 qx qy h.h.crq.symm cL
  have c2 := col3 h.q13.1 e1.symm e2.symm cL
  have d2 := col3 h.r3.1 h.h.cr1 h.h.cr2 dL
  have d3 := col3 rx ry h.h.crq dL
  have d5 := col3 ry h.h.cr1 crq2 dL
  have d6 := col3 rx h.h.crq h.h.cr2 dL
  have e1' := col3 ex ey h.r3.1.symm eL
  have e3 := col3 ex ey h.q13.1.symm eL
  have e4 := col3 ex ey h.q23.1.symm eL
  have e5 := col3 ey h.p13.1.symm h.q23.1.symm eL
  have e6 := col3 ex h.q13.1.symm h.p23.1.symm eL
  have mL : ∀ {m} {a b c : ι × V}, m ∈ L → m ∈ a :: b :: c :: L := fun hm =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have n2 : 2 ≤ (Finset.univ.filter fun x' =>
      W π (q1.1, x') ⊆ fD π L p1 p2 q1 q2 r p3 x y).card := by
    have hne : q1.2 ≠ q2.2 := by
      intro e
      have : q1 = q2 := Prod.ext h.h.cq e
      exact h.h.iq2 hK (by rw [← this]; exact h.h.q1p.2)
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun v hv => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hv with rfl | rfl
    · exact S3
    · rw [h.h.cq]; exact S4
  obtain ⟨a, b, c, k0, k1, k2, k3⟩ := h.fin hπ (f := r.1) (g := p3.1) (z := q1.1)
    (Nf := 1) (Ng := 1) (Nz := 2) (G3.nx hK d3) (G3.nx hK e3) (G1.nx hK c1)
    (n3_pos (x := r.2) S5) (n3_pos (x := p3.2) S6) n2
    (fun m hm h1 h2 => nc3 hπ hK hn G3 (mL hm) d3 e3 h.r3.1 h1 h2)
    (fun m hm h1 h2 => nc3 hπ hK hn G1 (mL hm) e1' c1 h.q13.1.symm h1 h2)
    (fun m hm h1 h2 => nc3 hπ hK hn G2 (mL hm) c2 d2 h.h.crq.symm h1 h2)
    (Xf := ∅) (Yf := ∅) (Xg := Ex π p1 p2 q1 q2 r v1 v2) (Yg := ∅)
    (Xz := Ex π p1 p2 q1 q2 r v1 v2) (Yz := {u1, u2})
    (h.nd hπ hK hn)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4⟩ := hnR u hu
      have f1 := or3c (G1.s3 hK e1' hs n1) n3 n4
      have f2 := or3c (G3.s3 hK e3 hs n1) n3 n4
      have f3 := or3c (G4.s3 hK e4 hs n1) n3 n4
      refine mem_Ex.2 ⟨?_, ?_, f1, Or.inr (Or.inr (Or.inl f2))⟩
      · rintro rfl; exact Finset.disjoint_left.1 h.h.q1p.2 f2 b2
      · rintro rfl; exact Finset.disjoint_left.1 h.h.p1q.2 a2 f3)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4⟩ := hnR u hu
      have f1 := or3c (G1.s3 hK c1 hs n1) n3 n4
      have f2 := or3r (G2.s3 hK c2 hs n1) n2
      refine mem_Ex.2 ⟨?_, ?_, f1, f2.imp_right Or.inl⟩
      · rintro rfl; exact hs s2
      · rintro rfl; exact hs s1)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact absurd (or3a (G5.s3 hK d5 hs n1) n2 n5)
        (Finset.disjoint_left.1 h.xy (or3a (G6.s3 hK d6 hs n1) n4 n3)))
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact absurd (or3a (G5.s3 hK e5 hs n1) n2 n5)
        (Finset.disjoint_left.1 h.xy (or3a (G6.s3 hK e6 hs n1) n4 n3)))
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact h.T2 (or3l (G1.s3 hK c1 hs n1) n6) (or3a (G2.s3 hK c2 hs n1) n2 n3))
  have k4 : ({u1, u2} : Finset V).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_empty] at k1 k2
  omega

omit [Fintype V] in
theorem Hc.repq (h : Hc π K L p1 p2 q1 q2 r) {z1 z2 : V} {A B : Finset V}
    (h1 : Disjoint (W π (q1.1, z1)) (al π L ∪ (A ∪ W π p2)))
    (h2 : Disjoint (W π (q2.1, z2)) (al π L ∪ (B ∪ W π p1))) :
    Hc π K L p1 p2 (q1.1, z1) (q2.1, z2) r := by
  simp only [Finset.disjoint_union_right] at h1 h2
  exact ⟨h.hL, h.hl, h.h1, h.h2, fun m hm => ⟨(h.k1 m hm).1, dis_al.1 h1.1 m hm⟩,
    fun m hm => ⟨(h.k2 m hm).1, dis_al.1 h2.1 m hm⟩, h.hr, h.p12, ⟨h.p1q.1, h2.2.2.symm⟩,
    ⟨h.q1p.1, h1.2.2⟩, h.cq, h.cr1, h.cr2, h.crq, h.i1, h.i2⟩

theorem fcc (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (cx : x.1 = p1.1) (cy : y.1 = p2.1) : False := by
  obtain ⟨v1, v2, a1, a2, b1, b2⟩ := h.h.vv
  obtain ⟨x1, x2, x3, x4, x5⟩ := dis_R5.1 h.xR
  obtain ⟨y1, y2, y3, y4, y5⟩ := dis_R5.1 h.yR
  have n1 := h.nR (mem_R5.2 (Or.inl a2))
  have n2 := h.nR (mem_R5.2 (Or.inr (Or.inl b2)))
  obtain ⟨z1, w1, t1⟩ := fix2 hπ (A := al π (p3 :: L) ∪ (W π x ∪ W π y ∪ W π p2)) (q := q1)
    (v := v1) (by
      simp only [al, Finset.mem_union, not_or]
      exact ⟨⟨n1.2.1, n1.1⟩, ⟨n1.2.2.1, n1.2.2.2⟩, Finset.disjoint_left.1 h.h.p12.2 a2⟩)
    (by
      simp only [Finset.disjoint_union_right]
      exact ⟨(al_dis h.h.k1).symm, ⟨x3.symm, y3.symm⟩, h.h.q1p.2⟩)
  obtain ⟨z2, w2, t2⟩ := fix2 hπ (A := al π (p3 :: L) ∪ (W π x ∪ W π y ∪ W π p1)) (q := q2)
    (v := v2) (by
      simp only [al, Finset.mem_union, not_or]
      exact ⟨⟨n2.2.1, n2.1⟩, ⟨n2.2.2.1, n2.2.2.2⟩, Finset.disjoint_right.1 h.h.p12.2 b2⟩)
    (by
      simp only [Finset.disjoint_union_right]
      exact ⟨(al_dis h.h.k2).symm, ⟨x4.symm, y4.symm⟩, h.h.p1q.2.symm⟩)
  have h' := h.h.repq w1 w2
  simp only [Finset.disjoint_union_right] at w1 w2
  have H : Fc π K L p1 p2 (q1.1, z1) (q2.1, z2) r p3 x y u1 u2 :=
    ⟨h', h.hx, h.hy, h.xy, dis_R5.2 ⟨x1, x2, w1.2.1.1.symm, w2.2.1.1.symm, x5⟩,
      dis_R5.2 ⟨y1, y2, w1.2.1.2.symm, w2.2.1.2.symm, y5⟩, h.hu1, h.hu2⟩
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ :=
    fD_sub (π := π) (L := L) (p1 := p1) (p2 := p2) (q1 := (q1.1, z1)) (q2 := (q2.1, z2)) (r := r)
      (p3 := p3) (x := x) (y := y)
  refine fcc0 hπ hK hn H cx cy a1 a2 b1 b2 (t1 _ ?_ S3) ?_
  · exact Finset.union_subset (Finset.union_subset S6 fD_L)
      (Finset.union_subset (Finset.union_subset S7 S8) S2)
  · have key : ∀ D, sg π q2.1 D v2 = 0 → sg π q1.1 D v2 = 0 := fun D hD => by
      rw [h.h.cq]; exact hD
    exact key _ (t2 _ (Finset.union_subset (Finset.union_subset S6 fD_L)
      (Finset.union_subset (Finset.union_subset S7 S8) S1)) S4)

/-- The full configuration in which `x` and `y` use the cycles of `p2` and `q1`. -/
theorem fca0 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (cx : x.1 = p2.1) (cy : y.1 = q1.1) {v1 v2 : V}
    (a1 : v1 ∈ W π r) (a2 : v1 ∈ W π p1) (b1 : v2 ∈ W π r) (b2 : v2 ∈ W π p2)
    (s1 : sg π p1.1 (fD π L p1 p2 q1 q2 r p3 x y) v1 = 0)
    (s2 : ∀ u ∈ W π r, u ∈ W π p2 → sg π p1.1 (fD π L p1 p2 q1 q2 r p3 x y) u = 0) : False := by
  have hc := h.cD hπ hK a1 a2 b1 b2
  have hnR := fun u hu => h.nR (u := u) hu
  have hnT := fun u hu => h.nT (u := u) hu
  have hlen := h.len
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ :=
    fD_sub (π := π) (L := L) (p1 := p1) (p2 := p2) (q1 := q1) (q2 := q2) (r := r) (p3 := p3)
      (x := x) (y := y)
  obtain ⟨x1, x2, x3, x4, x5⟩ := dis_R5.1 h.xR
  obtain ⟨y1, y2, y3, y4, y5⟩ := dis_R5.1 h.yR
  have e1 : p1.1 ≠ q1.1 := by rw [h.h.cq]; exact h.h.p1q.1
  have e2 : p2.1 ≠ q1.1 := h.h.q1p.1.symm
  have e2' : p2.1 ≠ q2.1 := by rw [← h.h.cq]; exact e2
  have xy' : Dj π x y := ⟨by rw [cx, cy]; exact e2, h.xy⟩
  have aL := fun m hm => (h.h1 m hm).1
  have dL := fun m hm => (h.hr m hm).1
  have eL := fun m hm => (h.h3 m hm).1
  have G1 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: y :: r :: L) :=
    fam3 h.pw h.len fD_L xy' ⟨by rw [cx]; exact h.h.cr2.symm, x5⟩
      ⟨by rw [cy]; exact h.h.crq.symm, y5⟩ h.hx h.hy h.hr S7 S8 S5
  have G2 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (p3 :: q1 :: p2 :: L) :=
    fam3 h.pw h.len fD_L h.q13.symm h.p23.symm h.h.q1p h.h3 h.k1 h.h2 S6 S3 S2
  have G3 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: y :: p1 :: L) :=
    fam3 h.pw h.len fD_L xy' ⟨by rw [cx]; exact h.h.p12.1.symm, x1⟩
      ⟨by rw [cy]; exact e1.symm, y1⟩ h.hx h.hy h.h1 S7 S8 S1
  have G5 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (y :: p1 :: p2 :: L) :=
    fam3 h.pw h.len fD_L ⟨by rw [cy]; exact e1.symm, y1⟩ ⟨by rw [cy]; exact e2.symm, y2⟩
      h.h.p12 h.hy h.h1 h.h2 S8 S1 S2
  have G6 : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (x :: p1 :: q2 :: L) :=
    fam3 h.pw h.len fD_L ⟨by rw [cx]; exact h.h.p12.1.symm, x1⟩ ⟨by rw [cx]; exact e2', x4⟩
      h.h.p1q h.hx h.h1 h.k2 S7 S1 S4
  have crq2 : r.1 ≠ q2.1 := by rw [← h.h.cq]; exact h.h.crq
  have rx : r.1 ≠ x.1 := by rw [cx]; exact h.h.cr2
  have ry : r.1 ≠ y.1 := by rw [cy]; exact h.h.crq
  have ex : p3.1 ≠ x.1 := by rw [cx]; exact h.p23.1.symm
  have ey : p3.1 ≠ y.1 := by rw [cy]; exact h.q13.1.symm
  have ax : p1.1 ≠ x.1 := by rw [cx]; exact h.h.p12.1
  have ay : p1.1 ≠ y.1 := by rw [cy]; exact e1
  have c1 := col3 ax ay h.h.cr1.symm aL
  have c2 := col3 h.p13.1 e1 h.h.p12.1 aL
  have d2 := col3 h.r3.1 h.h.crq h.h.cr2 dL
  have d3 := col3 rx ry h.h.cr1 dL
  have d5 := col3 ry h.h.cr1 h.h.cr2 dL
  have d6 := col3 rx h.h.cr1 crq2 dL
  have e1' := col3 ex ey h.r3.1.symm eL
  have e3 := col3 ex ey h.p13.1.symm eL
  have e5 := col3 ey h.p13.1.symm h.p23.1.symm eL
  have e6 := col3 ex h.p13.1.symm h.q23.1.symm eL
  have mL : ∀ {m} {a b c : ι × V}, m ∈ L → m ∈ a :: b :: c :: L := fun hm =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  obtain ⟨a, b, c, k0, k1, k2, k3⟩ := h.fin hπ (f := r.1) (g := p3.1) (z := p1.1)
    (Nf := 1) (Ng := 1) (Nz := 1) (G3.nx hK d3) (G3.nx hK e3) (G1.nx hK c1)
    (n3_pos (x := r.2) S5) (n3_pos (x := p3.2) S6) (n3_pos (x := p1.2) S1)
    (fun m hm h1 h2 => nc3 hπ hK hn G3 (mL hm) d3 e3 h.r3.1 h1 h2)
    (fun m hm h1 h2 => nc3 hπ hK hn G1 (mL hm) e1' c1 h.p13.1.symm h1 h2)
    (fun m hm h1 h2 => nc3 hπ hK hn G2 (mL hm) c2 d2 h.h.cr1.symm h1 h2)
    (Xf := ∅) (Yf := ∅) (Xg := insert v1 (Ex π p1 p2 q1 q2 r v1 v2)) (Yg := ∅)
    (Xz := Ex π p1 p2 q1 q2 r v1 v2) (Yz := {u1, u2})
    (h.nd hπ hK hn)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4⟩ := hnR u hu
      have f1 := or3c (G1.s3 hK e1' hs n1) n3 n4
      have f2 := or3c (G3.s3 hK e3 hs n1) n3 n4
      by_cases hv : u = v1
      · rw [hv]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (mem_Ex.2 ⟨?_, hv, f1, Or.inl f2⟩)
        rintro rfl; exact Finset.disjoint_left.1 h.h.p12.2 f2 b2)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4⟩ := hnR u hu
      have f1 := or3c (G1.s3 hK c1 hs n1) n3 n4
      rcases or3r (G2.s3 hK c2 hs n1) n2 with f2 | f2
      · refine mem_Ex.2 ⟨?_, ?_, f1, Or.inr (Or.inr (Or.inl f2))⟩
        · rintro rfl; exact Finset.disjoint_left.1 h.h.q1p.2 f2 b2
        · rintro rfl; exact hs s1
      · exact absurd (s2 u f1 f2) hs)
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact absurd (or3a (G5.s3 hK d5 hs n1) n2 n3)
        (Finset.disjoint_left.1 h.xy (or3a (G6.s3 hK d6 hs n1) n2 n5)))
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact absurd (or3a (G5.s3 hK e5 hs n1) n2 n3)
        (Finset.disjoint_left.1 h.xy (or3a (G6.s3 hK e6 hs n1) n2 n5)))
    (fun u hu hs => by
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnT u hu
      exact h.T2 (or3l (G1.s3 hK c1 hs n1) n6) (or3a (G2.s3 hK c2 hs n1) n4 n3))
  have k4 : ({u1, u2} : Finset V).card ≤ 2 := Finset.card_le_two
  have k5 := Finset.card_insert_le v1 (Ex π p1 p2 q1 q2 r v1 v2)
  rw [Finset.card_empty] at k1 k2
  omega

/-- A single 2-path of the cycle of `p1` at `p2` gives a configuration of the first type. -/
theorem fca1 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (cx : x.1 = p2.1) (cy : y.1 = q1.1) (u : V)
    (hu : u ∈ W π p2) : sg π p1.1 (fD π L p1 p2 q1 q2 r p3 x y) u = 0 := by
  by_contra h0
  obtain ⟨s, hs⟩ := sg_pos h0
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ :=
    fD_sub (π := π) (L := L) (p1 := p1) (p2 := p2) (q1 := q1) (q2 := q2) (r := r) (p3 := p3)
      (x := x) (y := y)
  obtain ⟨x1, x2, x3, x4, x5⟩ := dis_R5.1 h.xR
  obtain ⟨y1, y2, y3, y4, y5⟩ := dis_R5.1 h.yR
  have n1 := h.nR (mem_R5.2 (Or.inr (Or.inl hu)))
  have e1 : p1.1 ≠ q1.1 := by rw [h.h.cq]; exact h.h.p1q.1
  have hsm : ∀ m ∈ p3 :: L, Dj π (p1.1, s) m := by
    intro m hm
    refine ⟨(h.h.h1 m hm).1, ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sdis hs S6 n1.2.1
    · exact sdis hs ((W_sub_al hm).trans fD_L) fun e => n1.1 (W_sub_al hm e)
  have hsq : Disjoint (W π (p1.1, s)) (W π q1) := sdis hs S3 (Finset.disjoint_right.1 h.h.q1p.2 hu)
  have hrq : ¬ Disjoint (W π r) (W π q1) := by
    intro e
    have G : Fam π K (fD π L p1 p2 q1 q2 r p3 x y) (p2 :: q1 :: p3 :: L) :=
      fam3 h.pw h.len fD_L h.h.q1p.symm h.p23 h.q13 h.h2 h.k1 h.h3 S2 S3 S6
    refine nc2 hπ hK hn G.pw G.len (m := p2) List.mem_cons_self (q := r) (r := (p1.1, s))
      (fun k hk hne => ?_) (fun k hk hne => ?_) h.h.cr2.symm h.h.p12.1.symm h.h.cr1
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl hne
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨h.h.crq, e⟩
        · exact h.h.hr k hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl hne
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨e1, hsq⟩
        · exact hsm k hk
  have H : Hc π K (p3 :: L) q1 p2 p1 (p1.1, s) r :=
    ⟨h.h.hL, h.h.hl, h.h.k1, h.h.h2, h.h.h1, hsm, h.h.hr, h.h.q1p, ⟨e1.symm, hsq.symm⟩, h.h.p12,
      rfl, h.h.crq, h.h.cr2, h.h.cr1, hrq, h.h.i2⟩
  refine fcc hπ hK hn (L := L) (p1 := q1) (p2 := p2) (q1 := p1) (q2 := (p1.1, s)) (r := r)
    (p3 := p3) (x := y) (y := x) (u1 := u2) (u2 := u1)
    ⟨H, h.hy, h.hx, h.xy.symm, dis_R5.2 ⟨y3, y2, y1, (sdis hs S8 n1.2.2.2).symm, y5⟩,
      dis_R5.2 ⟨x3, x2, x1, (sdis hs S7 n1.2.2.1).symm, x5⟩, h.hu2, h.hu1⟩ cy cx

theorem fca (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V)
    (h : Fc π K L p1 p2 q1 q2 r p3 x y u1 u2) (cx : x.1 = p2.1) (cy : y.1 = q1.1) : False := by
  obtain ⟨v1, v2, a1, a2, b1, b2⟩ := h.h.vv
  obtain ⟨x1, x2, x3, x4, x5⟩ := dis_R5.1 h.xR
  obtain ⟨y1, y2, y3, y4, y5⟩ := dis_R5.1 h.yR
  have n1 := h.nR (mem_R5.2 (Or.inl a2))
  obtain ⟨z, w0, w1, t1⟩ := fix1 hπ
    (A := al π (p3 :: L) ∪ (W π x ∪ W π y ∪ (W π p2 ∪ W π q2))) (q := p1) (v := v1) a2 (by
      simp only [al, Finset.mem_union, not_or]
      exact ⟨⟨n1.2.1, n1.1⟩, ⟨n1.2.2.1, n1.2.2.2⟩, Finset.disjoint_left.1 h.h.p12.2 a2,
        Finset.disjoint_left.1 h.h.p1q.2 a2⟩)
    (by
      simp only [Finset.disjoint_union_right]
      exact ⟨(al_dis h.h.h1).symm, ⟨x1.symm, y1.symm⟩, h.h.p12.2, h.h.p1q.2⟩)
  have w2 := w1
  simp only [Finset.disjoint_union_right] at w2
  have H : Hc π K (p3 :: L) (p1.1, z) p2 q1 q2 r :=
    ⟨h.h.hL, h.h.hl, fun m hm => ⟨(h.h.h1 m hm).1, dis_al.1 w2.1 m hm⟩, h.h.h2, h.h.k1, h.h.k2,
      h.h.hr, ⟨h.h.p12.1, w2.2.2.1⟩, ⟨h.h.p1q.1, w2.2.2.2⟩, h.h.q1p, h.h.cq, h.h.cr1, h.h.cr2,
      h.h.crq, Finset.not_disjoint_iff.2 ⟨v1, a1, w0⟩, h.h.i2⟩
  have H' : Fc π K L (p1.1, z) p2 q1 q2 r p3 x y u1 u2 :=
    ⟨H, h.hx, h.hy, h.xy, dis_R5.2 ⟨w2.2.1.1.symm, x2, x3, x4, x5⟩,
      dis_R5.2 ⟨w2.2.1.2.symm, y2, y3, y4, y5⟩, h.hu1, h.hu2⟩
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ :=
    fD_sub (π := π) (L := L) (p1 := (p1.1, z)) (p2 := p2) (q1 := q1) (q2 := q2) (r := r)
      (p3 := p3) (x := x) (y := y)
  refine fca0 hπ hK hn H' cx cy a1 w0 b1 b2 (t1 _ ?_ S1) fun u _ hu =>
    fca1 hπ hK hn H' cx cy u hu
  exact Finset.union_subset (Finset.union_subset S6 fD_L)
    (Finset.union_subset (Finset.union_subset S7 S8) (Finset.union_subset S2 S4))

end Main3

/-! ### A maximum family misses at most one cycle -/

section Main4
variable {V : Type} [DecidableEq V] {ι : Type} {π : ι → Equiv.Perm V} {K : ℕ}

theorem mem_W' {f : ι} {x y : V} : x ∈ W π (f, y) ↔ x = (π f)⁻¹ y ∨ x = y ∨ x = π f y := mem_W

theorem cn_mix {β : Type} {L : List β} {A B : β → Prop} {g : β → ℕ} (h1 : ∀ p ∈ L, A p → g p = 0)
    (h2 : ∀ p ∈ L, ¬ B p → g p ≤ 3) (h3 : ∀ p ∈ L, g p ≤ 6) :
    (L.map g).sum + 3 * cn A L ≤ 3 * L.length + 3 * cn B L := by
  induction L with
  | nil => simp [cn]
  | cons p L ih =>
    have i := ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
      (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) (fun q hq => h3 q (List.mem_cons_of_mem _ hq))
    have a1 := h1 p List.mem_cons_self
    have a2 := h2 p List.mem_cons_self
    have a3 := h3 p List.mem_cons_self
    by_cases hA : A p <;> by_cases hB : B p <;>
      simp only [cn, List.map_cons, List.sum_cons, List.length_cons, hA, hB, true_implies,
        not_false_eq_true, not_true_eq_false, ite_true, ite_false] at a1 a2 a3 ⊢ <;> omega

variable [Fintype V]

theorem hc_false (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) (h12 : 12 ≤ K)
    {L : List (ι × V)} {p1 p2 q1 q2 r : ι × V} (h : Hc π K L p1 p2 q1 q2 r) : False := by
  obtain ⟨v1, v2, a1, a2, b1, b2⟩ := h.vv
  have hc := h.cR hπ hK a1 a2 b1 b2
  have hdL : Disjoint (al π L) (R5 π p1 p2 q1 q2 r) :=
    dis_R5.2 ⟨al_dis h.h1, al_dis h.h2, al_dis h.k1, al_dis h.k2, al_dis h.hr⟩
  obtain ⟨D, hD⟩ : ∃ D, D = al π L ∪ R5 π p1 p2 q1 q2 r := ⟨_, rfl⟩
  have sL : al π L ⊆ D := by rw [hD]; exact Finset.subset_union_left
  have sR : R5 π p1 p2 q1 q2 r ⊆ D := by rw [hD]; exact Finset.subset_union_right
  have s1 : W π p1 ⊆ D := fun u hu => sR (mem_R5.2 (Or.inl hu))
  have s2 : W π p2 ⊆ D := fun u hu => sR (mem_R5.2 (Or.inr (Or.inl hu)))
  have s3 : W π q1 ⊆ D := fun u hu => sR (mem_R5.2 (Or.inr (Or.inr (Or.inl hu))))
  have s4 : W π q2 ⊆ D := fun u hu => sR (mem_R5.2 (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
  have s5 : W π r ⊆ D := fun u hu => sR (mem_R5.2 (Or.inr (Or.inr (Or.inr (Or.inr hu)))))
  have cD : D.card ≤ 3 * K + 5 := by
    have := h.hl
    rw [hD, Finset.card_union_of_disjoint hdL, card_al hπ h.hL]
    omega
  have hnR : ∀ {u}, u ∈ R5 π p1 p2 q1 q2 r → u ∉ al π L := fun hu h' =>
    Finset.disjoint_left.1 hdL h' hu
  have F1 : Fam π K D (p1 :: p2 :: L) := fam2 h.hL h.hl sL h.p12 h.h1 h.h2 s1 s2
  have F2 : Fam π K D (p1 :: q2 :: L) := fam2 h.hL h.hl sL h.p1q h.h1 h.k2 s1 s4
  have F3 : Fam π K D (q1 :: p2 :: L) := fam2 h.hL h.hl sL h.q1p h.k1 h.h2 s3 s2
  have e1 : p1.1 ≠ q1.1 := by rw [h.cq]; exact h.p1q.1
  have e2 : p2.1 ≠ q1.1 := h.q1p.1.symm
  have e2' : p2.1 ≠ q2.1 := by rw [← h.cq]; exact e2
  have crq2 : r.1 ≠ q2.1 := by rw [← h.cq]; exact h.crq
  have aL := fun m hm => (h.h1 m hm).1
  have bL := fun m hm => (h.h2 m hm).1
  have cL := fun m hm => (h.k1 m hm).1
  have dL := fun m hm => (h.hr m hm).1
  have c1 := col2 e1.symm e2.symm cL
  have b2' := col2 h.p12.1.symm e2' bL
  have a3 := col2 e1 h.p12.1 aL
  have d1 := col2 h.cr1 h.cr2 dL
  have d2 := col2 h.cr1 crq2 dL
  have d3 := col2 h.crq h.cr2 dL
  have mL : ∀ {m} {a b : ι × V}, m ∈ L → m ∈ a :: b :: L := fun hm =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  have six : ∀ a b : ι × V, 3 * (W π a ∪ W π b).card ≤ 18 := fun a b => by
    have := Finset.card_union_le (W π a) (W π b)
    rw [card_W hπ, card_W hπ] at this
    omega
  have Zd : ∑ u ∈ R5 π p1 p2 q1 q2 r, sg π r.1 D u = 0 :=
    Finset.sum_eq_zero fun u hu => h.nd hπ hK hn sL s1 s2 (hnR hu)
  have Za := (bd0 (Z := R5 π p1 p2 q1 q2 r) (X := W π q1 ∪ W π p2) (sg_le hπ p1.1 D)
    fun u hu h0 => Finset.mem_union.2 (F3.s2 hK a3 h0 (hnR hu))).trans (six _ _)
  have Zb := (bd0 (Z := R5 π p1 p2 q1 q2 r) (X := W π p1 ∪ W π q2) (sg_le hπ p2.1 D)
    fun u hu h0 => Finset.mem_union.2 (F2.s2 hK b2' h0 (hnR hu))).trans (six _ _)
  have Zc := (bd0 (Z := R5 π p1 p2 q1 q2 r) (X := W π p1 ∪ W π p2) (sg_le hπ q1.1 D)
    fun u hu h0 => Finset.mem_union.2 (F1.s2 hK c1 h0 (hnR hu))).trans (six _ _)
  have Nd := cnt hπ h.hL hD hdL (F1.nx hK d1) (n3_pos (x := r.2) s5)
  have key : ∀ f, (∀ x, (W π (f, x) ∩ D).Nonempty) → (∃ x, W π (f, x) ⊆ D) →
      2 * Fintype.card V + 1 ≤ (L.map fun p => ∑ u ∈ W π p, sg π f D u).sum +
        ∑ u ∈ R5 π p1 p2 q1 q2 r, sg π f D u + 3 * D.card := by
    intro f h1 ⟨x, hx⟩
    have e := count_single hπ f D h1
    have e' := n3_pos hx
    have e3 : ∑ u ∈ D, sg π f D u = ∑ u ∈ al π L, sg π f D u +
        ∑ u ∈ R5 π p1 p2 q1 q2 r, sg π f D u := by
      conv_lhs => rw [hD]
      rw [Finset.sum_union hdL]
      simp only [← hD]
    rw [e3, sum_al h.hL] at e
    omega
  have Na := key p1.1 (F3.nx hK a3) ⟨p1.2, s1⟩
  have Nb := key p2.1 (F2.nx hK b2') ⟨p2.2, s2⟩
  have Nc := key q1.1 (F1.nx hK c1) ⟨q1.2, s3⟩
  have hlen := h.hl
  by_cases hX : ∃ p3 ∈ L, ∃ f g, ((f = p1.1 ∧ g = p2.1) ∨ (f = p1.1 ∧ g = q1.1) ∨
      (f = p2.1 ∧ g = q1.1)) ∧ ¬ Cr π D (W π p3) f g
  · obtain ⟨p3, hp3, f, g, hfg, hcr⟩ := hX
    simp only [Cr, not_forall, not_not] at hcr
    obtain ⟨x, y, u, v, hu, hv, huv, hx, hy, hxy⟩ := hcr
    obtain ⟨L3, g1, g2, g3, g4, _⟩ := split_fam h.hL hp3
    have m3 : ∀ m ∈ p3 :: L3, m ∈ L := fun m hm => (g4 m).2 (List.mem_cons.1 hm)
    have H : Hc π K (p3 :: L3) p1 p2 q1 q2 r :=
      ⟨fam_cons g2 g3, by rw [List.length_cons]; omega, fun m hm => h.h1 m (m3 m hm),
        fun m hm => h.h2 m (m3 m hm), fun m hm => h.k1 m (m3 m hm), fun m hm => h.k2 m (m3 m hm),
        fun m hm => h.hr m (m3 m hm), h.p12, h.p1q, h.q1p, h.cq, h.cr1, h.cr2, h.crq, h.i1, h.i2⟩
    have s0 : W π p3 ⊆ D := (W_sub_al hp3).trans sL
    have gen : ∀ {f z u}, (∀ m ∈ L, f ≠ m.1) → u ∈ W π p3 → W π (f, z) ∩ D = {u} →
        (∀ m ∈ L3, Dj π (f, z) m) ∧ Disjoint (W π (f, z)) (R5 π p1 p2 q1 q2 r) ∧
        W π (f, z) ∩ W π p3 = {u} := by
      intro f z u hf hu hz
      refine ⟨fun m hm => ⟨hf m (m3 m (List.mem_cons_of_mem _ hm)), ?_⟩, ?_, ?_⟩
      · exact sdis hz ((W_sub_al (m3 m (List.mem_cons_of_mem _ hm))).trans sL) fun e =>
          Finset.disjoint_left.1 (g3 m hm).2 hu e
      · exact sdis hz sR fun e => hnR e (W_sub_al hp3 hu)
      · refine Finset.Subset.antisymm ?_ ?_
        · rw [← hz]; exact Finset.inter_subset_inter_left s0
        · rw [Finset.singleton_subset_iff]
          exact Finset.mem_inter.2 ⟨(inter_mem hz).1, hu⟩
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x1, x2, x3⟩ := gen aL hu hx
      obtain ⟨y1, y2, y3⟩ := gen bL hv hy
      exact fcc hπ hK hn ⟨H, x1, y1, hxy, x2, y2, x3, y3⟩ rfl rfl
    · obtain ⟨x1, x2, x3⟩ := gen aL hu hx
      obtain ⟨y1, y2, y3⟩ := gen cL hv hy
      exact fca hπ hK hn (Fc.swap ⟨H, x1, y1, hxy, x2, y2, x3, y3⟩) rfl h.cq
    · obtain ⟨x1, x2, x3⟩ := gen bL hu hx
      obtain ⟨y1, y2, y3⟩ := gen cL hv hy
      exact fca hπ hK hn ⟨H, x1, y1, hxy, x2, y2, x3, y3⟩ rfl rfl
  · have hX' : ∀ p3 ∈ L, ∀ f g, ((f = p1.1 ∧ g = p2.1) ∨ (f = p1.1 ∧ g = q1.1) ∨
        (f = p2.1 ∧ g = q1.1)) → Cr π D (W π p3) f g := by
      intro p3 hp3 f g hfg
      by_contra hc
      exact hX ⟨p3, hp3, f, g, hfg, hc⟩
    have T : (L.map fun p => ∑ u ∈ W π p, (sg π p1.1 D u + sg π p2.1 D u + sg π q1.1 D u)).sum ≤ 12 * cn (fun p => ¬ At π r.1 D p) L := by
      have zero : ∀ p ∈ L, At π r.1 D p → ∀ u ∈ W π p,
          sg π p1.1 D u = 0 ∧ sg π p2.1 D u = 0 ∧ sg π q1.1 D u = 0 := by
        intro p hp hA u hu
        refine ⟨?_, ?_, ?_⟩ <;> by_contra h0
        · exact nc3 hπ hK hn F3 (mL hp) d3 a3 h.cr1 hA ⟨u, hu, h0⟩
        · exact nc3 hπ hK hn F2 (mL hp) d2 b2' h.cr2 hA ⟨u, hu, h0⟩
        · exact nc3 hπ hK hn F1 (mL hp) d1 c1 h.crq hA ⟨u, hu, h0⟩
      refine ls_le (fun p hp => ?_) fun p hp h0 hA => ?_
      · by_cases hA : At π r.1 D p
        · rw [Finset.sum_eq_zero fun u hu => by
            obtain ⟨z1, z2, z3⟩ := zero p hp hA u hu
            simp only [z1, z2, z3, Nat.add_zero]]
          exact Nat.zero_le _
        · have cr0 : ∀ f, Cr π D (W π p) f r.1 := by
            intro f x y u v hu hv _ _ hy _
            refine hA ⟨v, hv, ?_⟩
            unfold sg
            exact (Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩).ne'
          have := b4 hπ (card_W hπ p) ((W_sub_al hp).trans sL) h.p12.1 e1 h.cr1.symm e2
            h.cr2.symm h.crq.symm (hX' p hp _ _ (Or.inl ⟨rfl, rfl⟩))
            (hX' p hp _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))) (cr0 _)
            (hX' p hp _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))) (cr0 _) (cr0 _)
          refine le_trans (Finset.sum_le_sum fun u _ => ?_) this
          exact Nat.le_add_right _ _
      · refine h0 (Finset.sum_eq_zero fun u hu => ?_)
        obtain ⟨z1, z2, z3⟩ := zero p hp hA u hu
        simp only [z1, z2, z3, Nat.add_zero]
    simp only [Finset.sum_add_distrib] at T
    rw [map_add (fun p => ∑ u ∈ W π p, sg π p1.1 D u + ∑ u ∈ W π p, sg π p2.1 D u), map_add] at T
    have T2 := cn2 (L := L) (A := At π r.1 D) (B := fun p => ¬ At π r.1 D p) fun p _ h1 h2 => h2 h1
    omega

/-- Two unused cycles of a maximum family. -/
theorem case2 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {L : List (ι × V)}
    (hL : L.Pairwise (Dj π)) (hl : L.length = K) {c d : ι} (hcd : c ≠ d) (hc : ∀ m ∈ L, c ≠ m.1)
    (hd : ∀ m ∈ L, d ≠ m.1) (hle : cn (At π d (al π L)) L ≤ cn (At π c (al π L)) L) : False := by
  have F : Fam π K (al π L) L := ⟨hL, hl, Finset.Subset.refl _⟩
  have cA : (al π L).card = 3 * K := by rw [card_al hπ hL, hl]
  have ex := fun p (hp : p ∈ L) h1 h2 => nc3 hπ hK hn F hp hc hd hcd h1 h2
  have T := cn2 (L := L) (A := At π c (al π L)) (B := At π d (al π L)) ex
  have Nd := cnt hπ (N := 0) hL (D := al π L) (X := ∅) (Finset.union_empty _).symm
    (Finset.disjoint_empty_right _) (F.nx hK hd) (Nat.zero_le _)
  rw [Finset.sum_empty] at Nd
  have hsg : ∀ {f z u}, W π (f, z) ∩ al π L = {u} → sg π f (al π L) u ≠ 0 := fun {f z u} h =>
    (Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩).ne'
  have E : ∃ u, u ∉ al π L ∧ ∃ p1 ∈ L, ∃ p2 ∈ L, At π c (al π L) p1 ∧ At π c (al π L) p2 ∧
      (π d)⁻¹ u ∈ W π p1 ∧ π d u ∈ W π p2 := by
    by_contra hno
    obtain ⟨g, hg0, hg⟩ : ∃ g : V → ℕ,
        (∀ v, (∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p) → g v = 0) ∧
        ∀ v, ¬ (∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p) →
          g v = ((al π L)ᶜ.filter fun o => v ∈ W π (d, o)).card := by
      classical
      refine ⟨fun v => if ∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p then 0 else
        ((al π L)ᶜ.filter fun o => v ∈ W π (d, o)).card, fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hv, ite_true]
      · simp only [hv, ite_false]
    have hsum : (al π L)ᶜ.card ≤ ∑ v ∈ al π L, g v := by
      have hsub : (al π L)ᶜ ⊆ ((al π L).filter fun v => g v ≠ 0).biUnion fun v =>
          (al π L)ᶜ.filter fun o => v ∈ W π (d, o) := by
        intro o ho
        have ho' := Finset.mem_compl.1 ho
        have good : ∀ v ∈ al π L, v ∈ W π (d, o) → ¬ (∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p) →
            o ∈ ((al π L).filter fun v => g v ≠ 0).biUnion fun v =>
              (al π L)ᶜ.filter fun o => v ∈ W π (d, o) := by
          intro v hv hvo hnc
          have hm : o ∈ (al π L)ᶜ.filter fun o => v ∈ W π (d, o) := Finset.mem_filter.2 ⟨ho, hvo⟩
          refine Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩, hm⟩
          rw [hg v hnc]
          exact (Finset.card_pos.2 ⟨o, hm⟩).ne'
        have m1 : (π d)⁻¹ o ∈ W π (d, o) := mem_W'.2 (Or.inl rfl)
        have m2 : π d o ∈ W π (d, o) := mem_W'.2 (Or.inr (Or.inr rfl))
        have sing : ∀ v ∈ al π L, v ∈ W π (d, o) → (∀ w ∈ W π (d, o), w ∈ al π L → w = v) →
            ¬ (∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p) := by
          rintro v hv hvo hu ⟨p, hp, hA, hvp⟩
          refine ex p hp hA ⟨v, hvp, hsg (z := o) ?_⟩
          refine Finset.Subset.antisymm (fun w hw => ?_) ?_
          · rw [Finset.mem_inter] at hw
            exact Finset.mem_singleton.2 (hu w hw.1 hw.2)
          · rw [Finset.singleton_subset_iff]
            exact Finset.mem_inter.2 ⟨hvo, hv⟩
        by_cases h1 : (π d)⁻¹ o ∈ al π L <;> by_cases h2 : π d o ∈ al π L
        · by_cases h3 : ∃ p ∈ L, At π c (al π L) p ∧ (π d)⁻¹ o ∈ W π p
          · by_cases h4 : ∃ p ∈ L, At π c (al π L) p ∧ π d o ∈ W π p
            · obtain ⟨p1, i1, i2, i3⟩ := h3
              obtain ⟨p2, j1, j2, j3⟩ := h4
              exact absurd ⟨o, ho', p1, i1, p2, j1, i2, j2, i3, j3⟩ hno
            · exact good _ h2 m2 h4
          · exact good _ h1 m1 h3
        · refine good _ h1 m1 (sing _ h1 m1 fun w hw hwL => ?_)
          rcases mem_W'.1 hw with e | e | e
          · exact e
          · exact absurd (e ▸ hwL) ho'
          · exact absurd (e ▸ hwL) h2
        · refine good _ h2 m2 (sing _ h2 m2 fun w hw hwL => ?_)
          rcases mem_W'.1 hw with e | e | e
          · exact absurd (e ▸ hwL) h1
          · exact absurd (e ▸ hwL) ho'
          · exact e
        · obtain ⟨w, hw⟩ := F.nx hK hd o
          rw [Finset.mem_inter] at hw
          rcases mem_W'.1 hw.1 with e | e | e
          · exact absurd (e ▸ hw.2) h1
          · exact absurd (e ▸ hw.2) ho'
          · exact absurd (e ▸ hw.2) h2
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      rw [← Finset.sum_filter_ne_zero (s := al π L) (f := g)]
      refine Finset.sum_le_sum fun v hv => ?_
      have h0 := (Finset.mem_filter.1 hv).2
      by_cases h' : ∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p
      · exact absurd (hg0 v h') h0
      · exact (hg v h').symm.le
    rw [sum_al hL] at hsum
    have nb : ∀ v, ((al π L)ᶜ.filter fun o => v ∈ W π (d, o)) ⊆ (W π (d, v)).filter (· ∉ al π L) := by
      intro v o ho
      rw [Finset.mem_filter, Finset.mem_compl] at ho
      exact Finset.mem_filter.2 ⟨mem_W_comm.1 ho.2, ho.1⟩
    have g2 : ∀ v ∈ al π L, g v ≤ 2 := by
      intro v hv
      by_cases h' : ∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p
      · rw [hg0 v h']; exact Nat.zero_le _
      · rw [hg v h']
        refine (Finset.card_le_card (t := {(π d)⁻¹ v, π d v}) fun w hw0 => ?_).trans
          Finset.card_le_two
        have hw := nb v hw0
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases mem_W'.1 hw.1 with e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hv) hw.2
        · exact Or.inr e
    have g1 : ∀ p ∈ L, ¬ At π d (al π L) p → ∀ v ∈ W π p, g v ≤ 1 := by
      intro p hp hA v hvp
      have hv := W_sub_al hp hvp
      by_cases h' : ∃ p ∈ L, At π c (al π L) p ∧ v ∈ W π p
      · rw [hg0 v h']; exact Nat.zero_le _
      · rw [hg v h']
        refine (Finset.card_le_card (nb v)).trans (Finset.card_le_one.2 fun a ha b hb => ?_)
        rw [Finset.mem_filter] at ha hb
        by_contra hab
        refine hA ⟨v, hvp, hsg (z := v) (Finset.Subset.antisymm (fun w hw => ?_) ?_)⟩
        · rw [Finset.mem_inter] at hw
          rw [Finset.mem_singleton]
          rcases mem_W'.1 ha.1 with e1 | e1 | e1
          · rcases mem_W'.1 hb.1 with e2 | e2 | e2
            · exact absurd (e1.trans e2.symm) hab
            · exact absurd (e2 ▸ hv) hb.2
            · rcases mem_W'.1 hw.1 with e | e | e
              · exact absurd ((e.trans e1.symm) ▸ hw.2) ha.2
              · exact e
              · exact absurd ((e.trans e2.symm) ▸ hw.2) hb.2
          · exact absurd (e1 ▸ hv) ha.2
          · rcases mem_W'.1 hb.1 with e2 | e2 | e2
            · rcases mem_W'.1 hw.1 with e | e | e
              · exact absurd ((e.trans e2.symm) ▸ hw.2) hb.2
              · exact e
              · exact absurd ((e.trans e1.symm) ▸ hw.2) ha.2
            · exact absurd (e2 ▸ hv) hb.2
            · exact absurd (e1.trans e2.symm) hab
        · rw [Finset.singleton_subset_iff]
          exact Finset.mem_inter.2 ⟨mem_W'.2 (Or.inr (Or.inl rfl)), hv⟩
    have sum3 : ∀ p ∈ L, ∀ k, (∀ v ∈ W π p, g v ≤ k) → ∑ u ∈ W π p, g u ≤ 3 * k := by
      intro p _ k h
      have := Finset.sum_le_card_nsmul (W π p) g k h
      rwa [card_W hπ, smul_eq_mul] at this
    have M := cn_mix (L := L) (A := At π c (al π L)) (B := At π d (al π L))
      (g := fun p => ∑ u ∈ W π p, g u)
      (fun p hp hA => Finset.sum_eq_zero fun v hv => by
        exact hg0 v ⟨p, hp, hA, hv⟩)
      (fun p hp hB => sum3 p hp 1 (g1 p hp hB))
      (fun p hp => sum3 p hp 2 fun v hv => g2 v (W_sub_al hp hv))
    have cc := Finset.card_add_card_compl (al π L)
    omega
  obtain ⟨u, hu, p1, hp1, p2, hp2, A1, A2, m1, m2⟩ := E
  obtain ⟨w1, hw1, z1⟩ := A1
  obtain ⟨w2, hw2, z2⟩ := A2
  obtain ⟨c1, hc1⟩ := sg_pos z1
  obtain ⟨c2, hc2⟩ := sg_pos z2
  have Q1 := F.sd hp1 hc hw1 hc1
  have Q2 := F.sd hp2 hc hw2 hc2
  have hdis : ∀ p ∈ L, ∀ k ∈ L, k ≠ p → Dj π p k := by
    intro p hp k hk hkp
    obtain ⟨L', _, _, h3, h4, _⟩ := split_fam hL hp
    exact h3 k (((h4 k).1 hk).resolve_left hkp)
  have R : ∀ k ∈ L, k ≠ p1 → k ≠ p2 → Dj π (d, u) k := by
    intro k hk k1 k2
    refine ⟨hd k hk, Finset.disjoint_left.2 fun w hw hwk => ?_⟩
    rcases mem_W'.1 hw with e | e | e
    · exact Finset.disjoint_left.1 (hdis p1 hp1 k hk k1).2 (e ▸ m1) hwk
    · exact hu (e ▸ W_sub_al hk hwk)
    · exact Finset.disjoint_left.1 (hdis p2 hp2 k hk k2).2 (e ▸ m2) hwk
  have h12 : p2 ≠ p1 := by
    rintro rfl
    exact nc2 hπ hK hn hL hl hp1 (q := (c, c1)) (r := (d, u)) Q1 (fun k hk h => R k hk h h)
      (hc _ hp1).symm (hd _ hp1).symm hcd
  obtain ⟨L1, a1, a2, a3, a4, _⟩ := split_fam hL hp1
  have hp2' : p2 ∈ L1 := ((a4 p2).1 hp2).resolve_left h12
  obtain ⟨L2, b1, b2, b3, b4', _⟩ := split_fam a2 hp2'
  have s1 : ∀ m ∈ L2, m ∈ L1 := fun m hm => (b4' m).2 (Or.inr hm)
  have s2 : ∀ m ∈ L2, m ∈ L := fun m hm => (a4 m).2 (Or.inr (s1 m hm))
  have n1 : ∀ m ∈ L2, m ≠ p1 := fun m hm e => (a3 m (s1 m hm)).1 (by rw [e])
  have n2 : ∀ m ∈ L2, m ≠ p2 := fun m hm e => (b3 m hm).1 (by rw [e])
  have Nc := cnt hπ (N := 0) hL (D := al π L) (X := ∅) (Finset.union_empty _).symm
    (Finset.disjoint_empty_right _) (F.nx hK hc) (Nat.zero_le _)
  rw [Finset.sum_empty] at Nc
  refine hc_false hπ hK hn (by omega) (L := L2) (p1 := p1) (p2 := p2) (q1 := (c, c1))
    (q2 := (c, c2)) (r := (d, u)) ⟨b2, by omega, fun m hm => a3 m (s1 m hm), b3,
      fun m hm => Q1 m (s2 m hm) (n1 m hm), fun m hm => Q2 m (s2 m hm) (n2 m hm),
      fun m hm => R m (s2 m hm) (n1 m hm) (n2 m hm), a3 p2 hp2', (Q2 p1 hp1 h12.symm).symm,
      Q1 p2 hp2 h12, rfl, hd p1 hp1, hd p2 hp2, hcd.symm, ?_, ?_⟩
  · exact Finset.not_disjoint_iff.2 ⟨_, mem_W'.2 (Or.inl rfl), m1⟩
  · exact Finset.not_disjoint_iff.2 ⟨_, mem_W'.2 (Or.inr (Or.inr rfl)), m2⟩

end Main4

/-! ### The theorem -/

section Final
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} {π : Fin t → Equiv.Perm V}

omit [Fintype V] in
theorem nd_col {L : List (Fin t × V)} (hL : L.Pairwise (Dj π)) : (L.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact hL.imp fun h => h.1

omit [Fintype V] in
theorem col_card {L : List (Fin t × V)} (hL : L.Pairwise (Dj π)) :
    ((L.map Prod.fst).toFinset)ᶜ.card + L.length = t := by
  have h1 := List.toFinset_card_of_nodup (nd_col hL)
  have h2 := Finset.card_add_card_compl (L.map Prod.fst).toFinset
  rw [List.length_map] at h1
  rw [Fintype.card_fin] at h2
  omega

theorem big_fam (hπ : Dec π) (h4 : 4 ≤ t) (hn : 6 * t ≤ Fintype.card V + 3) :
    ∃ L : List (Fin t × V), L.Pairwise (Dj π) ∧ L.length + 1 = t := by
  by_contra hno
  have small : ∀ L : List (Fin t × V), L.Pairwise (Dj π) → L.length + 2 ≤ t := by
    intro L hL
    by_contra hc
    refine hno ⟨L.take (t - 1), hL.sublist (List.take_sublist _ _), ?_⟩
    rw [List.length_take]
    omega
  classical
  obtain ⟨K, ⟨L, hL, hl⟩, hmax⟩ : ∃ K, (∃ L : List (Fin t × V), L.Pairwise (Dj π) ∧ L.length = K) ∧
      Mx π K := by
    have h0 : ∃ L : List (Fin t × V), L.Pairwise (Dj π) ∧ L.length = 0 :=
      ⟨[], List.Pairwise.nil, rfl⟩
    refine ⟨Nat.findGreatest (fun k => ∃ L : List (Fin t × V), L.Pairwise (Dj π) ∧ L.length = k) t,
      Nat.findGreatest_spec (P := fun k => ∃ L : List (Fin t × V), L.Pairwise (Dj π) ∧ L.length = k)
        (Nat.zero_le t) h0, fun L hL => ?_⟩
    exact Nat.le_findGreatest (by have := small L hL; omega) ⟨L, hL, rfl⟩
  have hs := small L hL
  have hc := col_card hL
  obtain ⟨c, hc1, d, hd1, hcd⟩ := Finset.one_lt_card.1
    (show 1 < ((L.map Prod.fst).toFinset)ᶜ.card by omega)
  have mk : ∀ c ∈ ((L.map Prod.fst).toFinset)ᶜ, ∀ m ∈ L, c ≠ m.1 := by
    rintro c hc m hm rfl
    rw [Finset.mem_compl, List.mem_toFinset] at hc
    exact hc (List.mem_map_of_mem hm)
  rcases le_total (cn (At π d (al π L)) L) (cn (At π c (al π L)) L) with h | h
  · exact case2 hπ hmax (by omega) hL hl hcd (mk c hc1) (mk d hd1) h
  · exact case2 hπ hmax (by omega) hL hl hcd.symm (mk d hd1) (mk c hc1) h

/-- A free edge of the cycle `p`. -/
theorem free_edge (p : Equiv.Perm V) (A : Finset V) (h : 2 * A.card < Fintype.card V) :
    ∃ e, e ∉ A ∧ p e ∉ A := by
  by_contra hc
  have : (Finset.univ : Finset V) ⊆ A ∪ A.image (p⁻¹ : Equiv.Perm V) := by
    intro e _
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h1 : e ∈ A
    · exact Or.inl h1
    · refine Or.inr ⟨p e, ?_, pia p e⟩
      by_contra h2
      exact hc ⟨e, h1, h2⟩
  have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := A) (f := (p⁻¹ : Equiv.Perm V))
  rw [Finset.card_univ] at h1
  omega

/-- Two disjoint free edges of the cycle `p`. -/
theorem free_edge2 (p : Equiv.Perm V) (hp : p.IsCycleOn (Set.univ : Set V)) (A : Finset V)
    (hA : A.Nonempty) (h : 2 * A.card + 2 < Fintype.card V) :
    ∃ e1 e2, (e1 ∉ A ∧ p e1 ∉ A) ∧ (e2 ∉ A ∧ p e2 ∉ A) ∧
      Disjoint ({e1, p e1} : Finset V) {e2, p e2} := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨e, he⟩ := free_edge p A (by omega)
  have ex : ∃ k : ℕ, (p ^ k) a ∉ A ∧ p ((p ^ k) a) ∉ A := by
    have h' : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by rwa [Finset.coe_univ]
    obtain ⟨k, _, hk⟩ := h'.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ e)
    exact ⟨k, by rw [hk]; exact he⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, ((p ^ k) a ∉ A ∧ p ((p ^ k) a) ∉ A) ∧
      ∀ j < k, ¬ ((p ^ j) a ∉ A ∧ p ((p ^ j) a) ∉ A) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩
  obtain _ | k := k
  · exact absurd ha hk.1
  have hs : (p ^ (k + 1)) a = p ((p ^ k) a) := by rw [pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨b, hb⟩ : ∃ b, b = (p ^ k) a := ⟨_, rfl⟩
  rw [hs, ← hb] at hk
  have hbA : b ∈ A := by
    by_contra h1
    exact hmin k (Nat.lt_succ_self k) (by rw [← hb]; exact ⟨h1, hk.1⟩)
  have : ∃ e2, e2 ∉ A ∪ (A.image (p⁻¹ : Equiv.Perm V) ∪ {p b, p (p b)}) := by
    by_contra hc
    have h1 : (Finset.univ : Finset V) ⊆ A ∪ (A.image (p⁻¹ : Equiv.Perm V) ∪ {p b, p (p b)}) := by
      intro e _
      by_contra h2
      exact hc ⟨e, h2⟩
    have h1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (A.image (p⁻¹ : Equiv.Perm V)) {p b, p (p b)}
    have h3 := Finset.card_image_le (s := A) (f := (p⁻¹ : Equiv.Perm V))
    have h4 : ({p b, p (p b)} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨e2, h2⟩ := this
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    not_or, not_exists, not_and] at h2
  obtain ⟨g1, g2, g3, g4⟩ := h2
  refine ⟨p b, e2, hk, ⟨g1, fun h' => g2 _ h' (pia p e2)⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [Finset.mem_insert, Finset.mem_singleton] at hu hu'
  rcases hu with rfl | rfl <;> rcases hu' with e | e
  · exact g3 e.symm
  · exact g1 (p.injective e ▸ hbA)
  · exact g4 e.symm
  · exact g3 (p.injective e).symm

end Final

theorem prop4 :
    ∀ (t : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      (π : Fin t → Equiv.Perm V),
      4 ≤ t → 6 * t ≤ Fintype.card V + 3 →
      (∀ i, (π i).IsCycleOn (Set.univ : Set V)) →
      (∀ i x, H.Adj x (π i x)) →
      (∀ i j, i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x) →
      HasOrthogonalCollection π := by
  intro t V _ _ H π h4 hn hcyc _ hdis
  have hπ : Dec π := by
    refine ⟨fun i d hd hd' x h => ?_, fun i j hij x => hdis j i hij.symm x⟩
    have h' : (π i).IsCycleOn ((Finset.univ : Finset V) : Set V) := by
      rw [Finset.coe_univ]; exact hcyc i
    have := (h'.zpow_apply_eq (Finset.mem_univ x)).1 h
    rw [Finset.card_univ] at this
    have := Int.le_of_dvd (abs_pos.2 hd) ((dvd_abs _ _).2 this)
    omega
  obtain ⟨L, hL, hl⟩ := big_fam hπ h4 hn
  have hc := col_card hL
  obtain ⟨last, hlast⟩ := Finset.card_eq_one.1 (show ((L.map Prod.fst).toFinset)ᶜ.card = 1 by omega)
  have hmem : ∀ i, i ≠ last → ∃ x, (i, x) ∈ L := by
    intro i hi
    have : i ∉ ((L.map Prod.fst).toFinset)ᶜ := by
      rw [hlast, Finset.mem_singleton]; exact hi
    rw [Finset.mem_compl, not_not, List.mem_toFinset, List.mem_map] at this
    obtain ⟨⟨j, x⟩, h1, h2⟩ := this
    exact ⟨x, by rw [← h2]; exact h1⟩
  have cA := card_al hπ hL
  have hA : (al π L).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨a0, _⟩ := hA
  obtain ⟨ctr, hctr⟩ : ∃ ctr : Fin t → V, ∀ i, i ≠ last → (i, ctr i) ∈ L := by
    classical
    refine ⟨fun i => if h : i ≠ last then (hmem i h).choose else a0, fun i hi => ?_⟩
    simp only [ne_eq, hi, not_false_eq_true, dite_true]
    exact (hmem i hi).choose_spec
  have hPP : ∀ i j, i ≠ last → j ≠ last → i ≠ j → Disjoint (W π (i, ctr i)) (W π (j, ctr j)) := by
    intro i j hi hj hij
    obtain ⟨L', _, _, h3, h5, _⟩ := split_fam hL (hctr i hi)
    exact (h3 _ (((h5 _).1 (hctr j hj)).resolve_left fun e => hij (congrArg Prod.fst e).symm)).2
  have hE : ∀ e, e ∉ al π L ∧ π last e ∉ al π L → ∀ u ∈ ({e, π last e} : Finset V), u ∉ al π L := by
    intro e he u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact he.1
    · exact he.2
  by_cases hodd : Odd (Fintype.card V)
  · obtain ⟨e, he⟩ := free_edge (π last) (al π L) (by omega)
    refine ⟨last, ctr, e, e, fun h => absurd hodd (Nat.not_odd_iff_even.2 h), fun i hi => ?_, hPP⟩
    simp only [hodd, ite_true]
    exact Finset.disjoint_left.2 fun u hu hu' => hE e he u hu' (W_sub_al (hctr i hi) hu)
  · have heven := Nat.not_odd_iff_even.1 hodd
    obtain ⟨m, hm⟩ := heven
    obtain ⟨e1, e2, h1, h2, h3⟩ := free_edge2 (π last) (hcyc last) (al π L) ⟨a0, by assumption⟩
      (by omega)
    refine ⟨last, ctr, e1, e2, fun _ => h3, fun i hi => ?_, hPP⟩
    simp only [hodd, ite_false]
    refine Finset.disjoint_left.2 fun u hu hu' => ?_
    have hu2 : u ∈ ({e1, π last e1} : Finset V) ∪ {e2, π last e2} := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
      tauto
    rcases Finset.mem_union.1 hu2 with h | h
    · exact hE e1 h1 u h (W_sub_al (hctr i hi) hu)
    · exact hE e2 h2 u h (W_sub_al (hctr i hi) hu)

end HamDecomp.StongProp4
