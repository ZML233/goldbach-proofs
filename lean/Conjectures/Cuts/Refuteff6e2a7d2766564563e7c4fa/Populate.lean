import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Rows

-- Incidence.lean
section
/-! A high prime is given one residue, even when many sources use it.
All collision tests are on source positions before the residue is
assigned. Counts are obtained from the actual two-step joints. -/

namespace GN06.Segments

open GN06.Obstruction
open Finset

namespace Layout

abbrev Edges := Finset (ℕ × ℕ)

variable {P : Layout} {I : Edges} {p q a c b k K m G : ℕ} {S : Segment}
  {e f : ℕ × ℕ}

/-- Choose any source for p. Consistency will make the choice immaterial. -/
noncomputable def representative (I : Edges) (p : ℕ) (hp : p ∈ I.image Prod.snd) : ℕ × ℕ :=
  Classical.choose (mem_image.mp hp)

theorem rep_spec {hp : p ∈ I.image Prod.snd} :
    representative I p hp ∈ I ∧ (representative I p hp).2 = p :=
  Classical.choose_spec (mem_image.mp hp)

noncomputable def charge (P : Layout) (I : Edges) : Layout :=
  { P with
    primes := I.image Prod.snd
    value := fun p => if hp : p ∈ I.image Prod.snd
      then p - (representative I p hp).1 % p else P.value p }

theorem charge_dvd (hp : p ∈ I.image Prod.snd) (hp0 : 0 < p) :
    p ∣ (P.charge I).value p + a ↔ a ≡ (representative I p hp).1 [MOD p] := by
  let x := (representative I p hp).1
  have hx : p ∣ (p - x % p) + x := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod_eq_add_mod_left _ (Nat.mod_mod x p).symm,
      Nat.sub_add_cancel (Nat.mod_lt _ hp0).le, Nat.mod_self]
  have hd := Nat.modEq_zero_iff_dvd.mpr hx
  simp only [charge,dite_eq_left hp,Nat.modEq_zero_iff_dvd.symm]
  exact ⟨fun h => Nat.ModEq.add_left_cancel' _ (h.trans hd.symm),
    fun h => (h.add_left _).trans hd⟩

/-- Low residues and endpoint geometry. The high primes have not
yet been selected. -/
def Low (P : Layout) (b K : ℕ) : Prop :=
  1 < P.start₁ ∧ P.start₁ + 2 < P.start₂ ∧ P.start₂ + 3 < P.stop₁ ∧
  P.stop₁ + 2 < P.stop₂ ∧
  (∀ t ∈ ({P.start₁,P.start₂,P.stop₁,P.stop₂} : Finset ℕ), 15 ∣ t ∧ t % 2 = 1) ∧
  P.value 2 % 2 = 1 ∧ P.value 3 % 3 = 0 ∧ P.value 5 % 5 = 0 ∧
  (∀ t ∈ pair P.stop₁ P.stop₂, ∀ q ≤ cut b K, q.Prime → ¬ q ∣ P.value q + t)

def Admissible (P : Layout) (b K : ℕ) (I : Edges) : Prop :=
  ∀ e ∈ I, e.2.Prime ∧ cut b K < e.2 ∧ scale K < 2*e.2 ∧ e.2 ≤ 2*scale K ∧
    0 < e.1 ∧ e.1 + e.2 + 1 ≤ bound K ∧
    (∀ q ≤ cut b K, q.Prime → ¬ q ∣ P.value q + e.1) ∧
    (∀ f ∈ I, f.1 ≡ e.1 [MOD e.2] ↔ f.2 = e.2) ∧
    (∀ t ∈ pair P.stop₁ P.stop₂, ¬ t ≡ e.1 [MOD e.2])

theorem Admissible.small (h : P.Admissible b K I) (hq : q ≤ cut b K) :
    (P.charge I).value q = P.value q := by
  have hn : q ∉ I.image Prod.snd := by
    intro hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    exact Nat.not_le.mpr (h e he).2.1 hq
  simp only [charge,dite_eq_right hn]

theorem Admissible.high (h : P.Admissible b K I) (hp : p ∈ I.image Prod.snd) :
    p.Prime ∧ cut b K < p ∧ scale K < 2*p ∧ p ≤ 2*scale K := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨h1,h2,h3,h4,_⟩ := h e he
  exact ⟨h1,h2,h3,h4⟩

theorem Admissible.unique (h : P.Admissible b K I) (hp : p ∈ I.image Prod.snd)
    (he : e ∈ I) : p ∣ (P.charge I).value p + e.1 ↔ e.2 = p := by
  have hr := rep_spec (hp := hp)
  rw [charge_dvd hp (h.high hp).1.pos]
  have hu := (h _ hr.1).2.2.2.2.2.2.2.1 e he
  rw [hr.2] at hu
  exact hu

theorem Admissible.stop (h : P.Admissible b K I) (hp : p ∈ I.image Prod.snd)
    (ht : a ∈ pair P.stop₁ P.stop₂) : ¬ p ∣ (P.charge I).value p + a := by
  have hr := rep_spec (hp := hp)
  rw [charge_dvd hp (h.high hp).1.pos]
  have hu := (h _ hr.1).2.2.2.2.2.2.2.2 a ht
  rw [hr.2] at hu
  exact hu

theorem Admissible.localize (h : P.Admissible b K I) (hl : P.Low b K)
    (hc : 2 * scale k ≤ cut b K) (hK : 5 ≤ cut b K) :
    (P.charge I).Local b k K := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hl
  refine ⟨(scale_dominates k b).trans (Nat.le_mul_of_pos_left _ (by decide)),
    hc,h1,h2,h3,h4,h5,?_,?_,?_,?_,?_⟩
  · rw [h.small (by omega : 2 ≤ cut b K)]
    exact h6
  · rw [h.small (by omega : 3 ≤ cut b K)]
    exact h7
  · rw [h.small hK]
    exact h8
  · intro p hp
    obtain ⟨ha,hb,hc',hd⟩ := h.high hp
    exact ⟨ha,by omega,hb,hc',hd⟩
  · intro t ht q hq
    rcases hq.2 with hq' | hq'
    · rw [h.small hq']
      exact h9 t ht q hq' hq.1
    · exact h.stop hq' ht

theorem Admissible.link (h : P.Admissible b K I) (hl : P.Low b K)
    (hc : 2 ≤ cut b K) (he : e ∈ I) :
    (P.charge I).Link b K e.1 e.2 := by
  obtain ⟨hp,hbig,_,_,ha,hb,hsmall,_⟩ := h e he
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 := hl.2.2.2.2.2.1
  have hsafe := hsmall 2 hc Nat.prime_two
  have hm : e.2 ∈ I.image Prod.snd := mem_image_of_mem _ he
  refine ⟨?_,hm,(h.unique hm he).mpr rfl,?_,?_,?_,?_⟩
  · unfold position
    omega
  · intro q hq hprime
    rw [h.small hq]
    exact hsmall q hq hprime
  · exact fun _ hq hn hd => hn ((h.unique hq he).mp hd).symm
  · unfold position
    omega
  · unfold position
    omega

theorem Admissible.aligned (h : P.Admissible b K I) (hs : S.Fits b k)
    (hc : 2 * scale k ≤ cut b K) (ha : P.Aligned S b k K a) :
    (P.charge I).Aligned S b k K a := by
  refine ⟨ha.1,ha.2.1,?_,?_⟩
  · intro q hq
    have hle : q ≤ 2 * scale k := by
      rcases Segment.mem_used hq with hq | hq
      · exact hq.2.trans ((scale_dominates _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
      · exact hs.label_le hq
    rw [h.small (hle.trans hc)]
    exact ha.2.2.1 q hq
  · intro t ht q hq hle hm
    rw [h.small (hle.trans hc)]
    exact ha.2.2.2 t ht q hq hle hm

end Layout

namespace Row

def incidences (S : Segment) (L R : Row) (C : Slot → ℕ) : Layout.Edges :=
  (Finset.univ.image (fun i : Edge => (source S L i, center C i - source S L i))) ∪
  (Finset.univ.image (fun i : Edge => (middle C i, target S R i - middle C i)))

def collected (S : Segment) (rows : ℕ → Row) (C : ℕ → Slot → ℕ) (J : Finset ℕ) :
    Layout.Edges :=
  J.biUnion (fun i => incidences S (rows i) (rows (i+1)) (C i))

end Row

end GN06.Segments

end

-- Populate.lean
section
/-! From raw joint coordinates to a template extension. The cost of the
ordinary joints is automatic. For the grid joints it suffices to exhibit
the repeated labels in the set of actual incidences. -/

namespace GN06.Segments.Row

open Finset

variable {b k K k₀ k₁ A m G t : ℕ} {P : Layout} {S : Segment} {L R : Row} {C : Slot → ℕ}
variable {J : Finset ℕ} {I : Layout.Edges} {rows : ℕ → Row} {centers : ℕ → Slot → ℕ}

theorem incidences_card : (incidences S L R C).card ≤ 16 := by
  apply (card_union_le ..).trans
  have h : (univ : Finset Edge).card = 8 := by simp [Edge,Slot,Fintype.card_prod]
  exact (Nat.add_le_add (card_image_le.trans_eq h) (card_image_le.trans_eq h))

theorem collected_card : (collected S rows centers J).card ≤ 16 * J.card := by
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ 16 (fun _ _ => incidences_card)

theorem charged_joint (h : P.Admissible b K I) (hl : P.Low b K)
    (hc : 2 ≤ cut b K) (hj : incidences S L R C ⊆ I) :
    Joint S (P.charge I) b K L R C := by
  constructor
  · intro i
    have he : (source S L i, center C i - source S L i) ∈ I :=
      hj (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    exact ⟨Nat.lt_of_sub_pos (h _ he).1.pos,h.link hl hc he⟩
  · intro i
    have he : (middle C i, target S R i - middle C i) ∈ I :=
      hj (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    exact ⟨Nat.lt_of_sub_pos (h _ he).1.pos,h.link hl hc he⟩

theorem charged_ready (h : P.Admissible b K I) (hs : S.Fits b k)
    (hc : 2*scale k ≤ cut b K) (hr : Ready S P b k K R) :
    Ready S (P.charge I) b k K R := by
  cases R with
  | free _ _ => trivial
  | copied _ _ => exact ⟨h.aligned hs hc hr.1,h.aligned hs hc hr.2⟩

theorem charged_route (hs : S.Fits b k) (hl : P.Low b K)
    (hc : 2*scale k ≤ cut b K) (hK : 2 ≤ cut b K)
    (h : P.Admissible b K (collected S rows centers (range m)))
    (hr : ∀ t < m, Ready S P b k K (rows (t+1))) :
    Route S (P.charge (collected S rows centers (range m))) b k K m rows centers := by
  intro t ht
  refine ⟨charged_joint h hl hK ?_,charged_ready h hs hc (hr t ht)⟩
  exact fun _ he => mem_biUnion.mpr ⟨t,mem_range.mpr ht,he⟩

def Repeated (I : Layout.Edges) (b : ℕ) : Prop :=
  ∀ p ∈ I.image Prod.snd, b ≤ (I.filter (fun e => e.2 = p)).card

theorem listed (S : Segment) (rows : ℕ → Row) (centers : ℕ → Slot → ℕ) (m : ℕ) (J : Finset ℕ) :
    (collected S rows centers (range m)).image Prod.snd ⊆
      (collected S rows centers J).image Prod.snd ∪
      (collected S rows centers (range m \ J)).image Prod.snd := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  by_cases hj : i ∈ J
  · exact mem_union_left _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hj,h⟩))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,hj⟩,h⟩))

/-- J is the set of joints lying inside retained columns. The complement
may spend all sixteen labels at every joint. -/
noncomputable def ledger (P : Layout) (hJ : J ⊆ range m) (hcard : J.card = b*G)
    (henough : m ≤ (b+4)*G) (hre : Repeated (collected S rows centers J) b) :
    Ledger (P.charge (collected S rows centers (range m))) b G m where
  inner := collected S rows centers J
  ordinary := collected S rows centers (range m \ J)
  listed := listed S rows centers m J
  innerCount := by rw [← hcard]; exact collected_card
  ordinaryCount := by
    rw [← hcard, show m - J.card = (range m \ J).card by rw [card_sdiff_of_subset hJ, card_range]]
    exact collected_card
  repeated := hre
  enough := henough
  fits := by rw [← hcard]; exact (card_le_card hJ).trans_eq (card_range m)

/-- Numerical one-scale input. No high-prime residues, layers, path
witnesses, or counts of distinct labels are supplied. -/
def Populate (b k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (P : Layout) (G : ℕ) (rows : ℕ → Row) (centers : ℕ → Slot → ℕ) (J : Finset ℕ),
      let K := advance k
      let m := copies K
      P.Low b K ∧ rows 0 = free P.start₁ P.start₂ ∧
      rows m = free P.stop₁ P.stop₂ ∧
      (∀ t < m, Ready S P b k K (rows (t+1))) ∧
      P.Admissible b K (collected S rows centers (range m)) ∧
      total rows m = (b+1)*G ∧ J ⊆ range m ∧ J.card = b*G ∧
      m ≤ (b+4)*G ∧ Repeated (collected S rows centers J) b

theorem Populate.arrange (h : Populate b k₀) (hb : 0 < b) :
    Arrange b (k₀ + 239*b + 6) := by
  intro k hk S hs
  obtain ⟨P,G,r,c,J,hl,h0,hm,hr,ha,hn,hJ,hcard,hen,hrep⟩ := h k (by omega) S hs
  have hz : 239 ≤ cut b k := cutoff_at hb (by omega)
  have hc := cut_covers_previous hb (by omega) hz
  have hK : 5 ≤ cut b (advance k) := by
    have := scale_dominates k b
    omega
  exact ⟨_,G,r,c,ha.localize hl hc hK,h0,hm,charged_route hs hl hc (by omega) ha hr,
    hn,⟨ledger P hJ hcard hen hrep⟩⟩

theorem checked_of_populate_finish (hb : 2^32 ≤ b) (ha : Populate b k₀)
    (ht : Finish b k₁ A) : ∃ D : GN06.Obstruction.Data, D.check = true :=
  checked_of_place_finish hb (ha.arrange (by omega)).place ht

theorem refute_of_populate_finish (hb : 2^32 ≤ b) (ha : Populate b k₀)
    (ht : Finish b k₁ A) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := checked_of_populate_finish hb ha ht
  exact D.refute hD

end GN06.Segments.Row

end
