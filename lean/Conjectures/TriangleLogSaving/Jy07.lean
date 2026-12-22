import Mathlib
import Conjectures.TriangleLogSaving.Jy06

namespace OrbitBound
noncomputable section
open Finset Jy06Helpers
open scoped Classical
abbrev Seeds := ℕ → Finset (ℕ × ℕ)
abbrev valid (s : Seeds) :=
  ∀ i ∈ range 5, (s i).card = 3 ∧ (s i).image Prod.fst ⊆ range 35 ∧
    ((s i).image Prod.fst).card = 3 ∧ (s i).image Prod.snd ⊆ range 5

def row (s : Seeds) (r : ℕ) := (range 175).filter fun x =>
  ∃ e ∈ s (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
def line (s : Seeds) (x : ℕ) := (range 175).filter fun r => x ∈ row s r
def cell (s : Seeds) (j g : ℕ) := (range 175).filter fun x =>
  ∃ e ∈ s (x / 35), (e.1 + x % 35) % 35 = g ∧ e.2 = j

abbrev front (s : Seeds) :=
  ∀ i ∈ range 5, (0 ∈ (s i).image Prod.snd ↔ i < 2) ∧
    (i < 2 → ((s i).image Prod.snd).card = 3)
abbrev colors (s : Seeds) (i : ℕ) := (s i).image Prod.snd
abbrev count (s : Seeds) (j : ℕ) := ∑ i ∈ range 5, ((s i).filter fun e => e.2 = j).card
abbrev bounded (s : Seeds) := ∀ x ∈ range 175, ∀ y ∈ range 175, x ≠ y →
  (line s x ∩ line s y).card ≤ 2
abbrev sparse (s : Seeds) := ¬ ∃ W ∈ (range 35).powersetCard 4,
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → (row s i ∩ row s j).Nonempty
abbrev contact (s : Seeds) :=
  ∀ x ∈ range 70, ∀ y ∈ range 175, ∀ z ∈ range 175, x ≠ y → x ≠ z → y ≠ z →
    ∀ i ∈ range 175, ∀ j ∈ range 175, 35 ≤ i → 35 ≤ j → i ≠ j →
      x ∈ row s i → x ∈ row s j → y ∈ row s i → z ∈ row s j → (line s y ∩ line s z).Nonempty

variable {s : Seeds}

lemma in_row {r x : ℕ} : x ∈ row s r ↔ x ∈ range 175 ∧
    ∃ e ∈ s (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35) := by
  simp only [row,mem_filter]

lemma in_cell {j g x : ℕ} : x ∈ cell s j g ↔ x ∈ range 175 ∧
    ∃ e ∈ s (x / 35), (e.1 + x % 35) % 35 = g ∧ e.2 = j := by
  simp only [cell,mem_filter]

lemma cell_eq {j g : ℕ} (hj : 0 < j) (hg : g < 35) :
    cell s j g = row s (35*j+g) := by
  ext x
  simp only [row,cell,mem_filter,show (35*j+g)/35 = j by omega,
    show (35*j+g) % 35 = g by omega,ne_of_gt hj,false_or]

lemma cell_size (hs : valid s) (j : ℕ) {g : ℕ} (hg : g < 35) :
    (cell s j g).card = count s j := by
  let f := fun (i : ℕ) (e : ℕ × ℕ) => 35*i + shift35 e.1 g
  let K := fun i => (s i).filter (fun e => e.2 = j)
  have key (i : ℕ) (hi : i < 5) (e : ℕ × ℕ) (he : e ∈ K i) :
      f i e / 35 = i ∧ f i e < 175 ∧ (e.1 + f i e % 35) % 35 = g := by
    have hl := fst_lt_35 hs hi (mem_filter.mp he).1
    unfold f shift35
    omega
  have eq : cell s j g = (range 5).biUnion fun i => (K i).image (f i) := by
    ext x
    simp only [cell,mem_filter,mem_range,mem_biUnion,mem_image]
    constructor
    · rintro ⟨hx,e,he,hg',hj⟩
      have hl := fst_lt_35 hs (show x / 35 < 5 by omega) he
      exact ⟨x/35,by omega,e,mem_filter.mpr ⟨he,hj⟩,by unfold f shift35; omega⟩
    · rintro ⟨i,hi,e,he,rfl⟩
      obtain ⟨hi',hlt,hg'⟩ := key i hi e he
      exact ⟨hlt,e,by rw [hi']; exact (mem_filter.mp he).1,hg',(mem_filter.mp he).2⟩
  have dis : (range 5 : Set ℕ).PairwiseDisjoint (fun i => (K i).image (f i)) := by
    intro i hi k hk ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,eq'⟩ := mem_image.mp hy
    exact ne ((key i (mem_range.mp hi) a ha).1.symm.trans
      (eq' ▸ (key k (mem_range.mp hk) b hb).1 : f i a / 35 = k))
  rw [eq,card_biUnion dis]
  refine sum_congr rfl fun i hi => card_image_of_injOn ?_
  intro a ha b hb hab
  have hu := (key i (mem_range.mp hi) a ha).2.2
  rw [hab] at hu
  exact seed_unique_at_shift hs (mem_range.mp hi) (mem_filter.mp ha).1
    (mem_filter.mp hb).1 (hu.trans (key i (mem_range.mp hi) b hb).2.2.symm)

private lemma geom07_parent {r p : ℕ} (hrp : r % 35 = p) :
    row s r ⊆ row s p := by
  rw [← hrp]
  exact row_block_subset_row0 (seeds := s) (r := r)

private lemma geom07_joint {r x y : ℕ} (hr : r < 175)
    (hx : x ∈ row s r) (hy : y ∈ row s r) : r ∈ line s x ∩ line s y :=
  mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr, hx⟩,
    mem_filter.mpr ⟨mem_range.mpr hr, hy⟩⟩

-- A common child and its parent exhaust the two shared rows.
private lemma geom07_exclude (hb : bounded s) {r p q x y : ℕ}
    (hr : 35 ≤ r) (hr' : r < 175) (hrp : r % 35 = p)
    (hq : q < 35) (hpq : p ≠ q) (hxy : x ≠ y)
    (hxr : x ∈ row s r) (hyr : y ∈ row s r) (hxq : x ∈ row s q) :
    y ∉ row s q := by
  intro hyq
  have hp : p < 35 := by omega
  have sub := geom07_parent (s := s) hrp
  have hle := hb x (in_row.mp hxr).1 y (in_row.mp hyr).1 hxy
  exact not_three_in_card_le_two hle (a := p) (b := r) (c := q)
    (by omega) hpq (by omega)
    (geom07_joint (by omega) (sub hxr) (sub hyr))
    (geom07_joint hr' hxr hyr) (geom07_joint (by omega) hxq hyq)

private lemma geom07_clique (hk : sparse s) {p q a b x y w z : ℕ}
    (hp : p < 35) (hq : q < 35) (ha : a < 35) (hb : b < 35)
    (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) (hab : a ≠ b)
    (hxp : x ∈ row s p) (hxq : x ∈ row s q)
    (hyp : y ∈ row s p) (hya : y ∈ row s a)
    (hwp : w ∈ row s p) (hwb : w ∈ row s b)
    (hzq : z ∈ row s q) (hza : z ∈ row s a) (hzb : z ∈ row s b) :
    False := by
  let W : Finset ℕ := {p, q, a, b}
  have hW : W ∈ (range 35).powersetCard 4 := by
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [W, mem_insert, mem_singleton] at hu
      rw [mem_range]
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · dsimp [W]
      rw [card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton]
      · simp [hab]
      · simp [haq.symm, hbq.symm]
      · simp [hpq, hap.symm, hbp.symm]
  have star : ∀ u ∈ W, (row s p ∩ row s u).Nonempty := by
    intro u hu
    simp only [W, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨x, mem_inter.mpr ⟨hxp, hxp⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨hxp, hxq⟩⟩
    · exact ⟨y, mem_inter.mpr ⟨hyp, hya⟩⟩
    · exact ⟨w, mem_inter.mpr ⟨hwp, hwb⟩⟩
  have rest : ∀ u ∈ W, u ≠ p → z ∈ row s u := by
    intro u hu hup
    simp only [W, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact False.elim (hup rfl)
    · exact hzq
    · exact hza
    · exact hzb
  apply hk
  refine ⟨W, hW, ?_⟩
  intro u hu v hv _
  by_cases h : u = p
  · subst u
    exact star v hv
  by_cases h' : v = p
  · subst v
    rw [Finset.inter_comm]
    exact star u hu
  exact ⟨z, mem_inter.mpr ⟨rest u hu h, rest v hv h'⟩⟩

-- Fix one other point z at the second child. Each other point at the
-- first child meets z away from both parents, and two would force a clique.
set_option maxHeartbeats 1000000 in
private lemma geom07_bound (hb : bounded s) (hk : sparse s) (ht : contact s)
    {x r t p q : ℕ} (hx : x ∈ range 70)
    (hr : 35 ≤ r) (hr' : r < 175) (hrp : r % 35 = p)
    (ht₀ : 35 ≤ t) (ht₁ : t < 175) (htq : t % 35 = q)
    (hpq : p ≠ q) (hxr : x ∈ row s r) (hxt : x ∈ row s t)
    (htwo : 2 ≤ (row s t).card) : (row s r).card ≤ 2 := by
  have hp : p < 35 := by omega
  have hq : q < 35 := by omega
  have subr := geom07_parent (s := s) hrp
  have subt := geom07_parent (s := s) htq
  have hxp := subr hxr
  have hxq := subt hxt
  have htpos : 0 < ((row s t).erase x).card := by
    rw [card_erase_of_mem hxt]
    omega
  obtain ⟨z, hz⟩ := card_pos.mp htpos
  obtain ⟨hzx, hzt⟩ := mem_erase.mp hz
  have hzp := geom07_exclude hb ht₀ ht₁ htq hp hpq.symm hzx.symm hxt hzt hxp
  have meet : ∀ y ∈ (row s r).erase x,
      ∃ a < 35, a ≠ p ∧ a ≠ q ∧ y ∈ row s a ∧ z ∈ row s a := by
    intro y hy
    obtain ⟨hyx, hyr⟩ := mem_erase.mp hy
    have hyq := geom07_exclude hb hr hr' hrp hq hpq hyx.symm hxr hyr hxq
    have hyz : y ≠ z := by
      intro h
      subst y
      exact hzp (subr hyr)
    have hrt : r ≠ t := by
      intro h
      exact hpq (hrp.symm.trans ((congrArg (fun n : ℕ => n % 35) h).trans htq))
    obtain ⟨u, hu⟩ := ht x hx y (in_row.mp hyr).1 z (in_row.mp hzt).1
      hyx.symm hzx.symm hyz r (mem_range.mpr hr') t (mem_range.mpr ht₁)
      hr ht₀ hrt hxr hxt hyr hzt
    obtain ⟨huy, huz⟩ := mem_inter.mp hu
    have sub := geom07_parent (s := s) (r := u) (p := u % 35) rfl
    have hya := sub (mem_filter.mp huy).2
    have hza := sub (mem_filter.mp huz).2
    refine ⟨u % 35, Nat.mod_lt _ (by decide), ?_, ?_, hya, hza⟩
    · intro h
      rw [h] at hza
      exact hzp hza
    · intro h
      rw [h] at hya
      exact hyq hya
  by_contra! hbig
  have hmany : 1 < ((row s r).erase x).card := by
    rw [card_erase_of_mem hxr]
    omega
  obtain ⟨y, w, hy, hw, hyw⟩ := Finset.one_lt_card_iff.mp hmany
  obtain ⟨a, ha, hap, haq, hya, hza⟩ := meet y hy
  obtain ⟨b, hb', hbp, hbq, hwb, hzb⟩ := meet w hw
  have hyr := (mem_erase.mp hy).2
  have hwr := (mem_erase.mp hw).2
  have hab : a ≠ b := by
    intro h
    subst b
    exact geom07_exclude hb hr hr' hrp ha hap.symm hyw hyr hwr hya hwb
  exact geom07_clique hk hp hq ha hb' hpq hap haq hbp hbq hab
    hxp hxq (subr hyr) hya (subr hwr) hwb (subt hzt) hza hzb

set_option maxHeartbeats 1000000 in
lemma front_bound (hs : valid s) (hf : front s) (hb : bounded s) (hk : sparse s)
    (hc : ∀ j ∈ (range 5).erase 0, 2 ≤ count s j) (ht : contact s)
    {i j : ℕ} (hi : i < 2) (hj : j ∈ colors s i) (hp : j ≠ 0) :
    count s j ≤ 2 := by
  have hi5 : i < 5 := by omega
  have hiR := mem_range.mpr hi5
  have hn : ¬ colors s i ⊆ ({0, j} : Finset ℕ) := by
    intro h
    have hle := card_le_card h
    have hthree : (colors s i).card = 3 := (hf i hiR).2 hi
    have htwo : ({0, j} : Finset ℕ).card = 2 := by
      have h0j : (0 : ℕ) ∉ ({j} : Finset ℕ) := fun h => hp (mem_singleton.mp h).symm
      rw [card_insert_of_notMem h0j, card_singleton]
    rw [hthree, htwo] at hle
    omega
  obtain ⟨k, hkcol, hkout⟩ := Finset.not_subset.mp hn
  have hk0 : k ≠ 0 := fun h => hkout (mem_insert.mpr (Or.inl h))
  have hkj : k ≠ j := fun h => hkout (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
  have hj5 := mem_range.mp ((hs i hiR).2.2.2 hj)
  have hk5 := mem_range.mp ((hs i hiR).2.2.2 hkcol)
  obtain ⟨e, he, hej⟩ := mem_image.mp hj
  obtain ⟨f, hfm, hfk⟩ := mem_image.mp hkcol
  have he35 := fst_lt_35 hs hi5 he
  have hf35 := fst_lt_35 hs hi5 hfm
  have hne : e.1 ≠ f.1 := by
    intro h
    have hef : e = f := fst_inj_on_seeds hs hi5 he hfm h
    exact hkj (hfk.symm.trans ((congrArg Prod.snd hef.symm).trans hej))
  have atSeed : ∀ (a : ℕ × ℕ), a ∈ s i → ∀ c : ℕ, a.2 = c → 0 < c →
      35 * i ∈ row s (35 * c + a.1) := by
    intro a ha c hac hcpos
    have ha35 := fst_lt_35 hs hi5 ha
    rw [← cell_eq (s := s) hcpos ha35]
    refine in_cell.mpr ⟨mem_range.mpr (by omega), a, ?_, ?_, hac⟩
    · rw [show 35 * i / 35 = i by omega]
      exact ha
    · omega
  have htcard : 2 ≤ (row s (35 * k + f.1)).card := by
    rw [← cell_eq (s := s) (Nat.pos_of_ne_zero hk0) hf35, cell_size hs k hf35]
    exact hc k (mem_erase.mpr ⟨hk0, mem_range.mpr hk5⟩)
  rw [← cell_size hs j he35, cell_eq (s := s) (Nat.pos_of_ne_zero hp) he35]
  exact geom07_bound hb hk ht (x := 35 * i) (r := 35 * j + e.1) (t := 35 * k + f.1)
    (p := e.1) (q := f.1) (mem_range.mpr (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hne (atSeed e he j hej (Nat.pos_of_ne_zero hp))
    (atSeed f hfm k hfk (Nat.pos_of_ne_zero hk0)) htcard

lemma split_cells (hs : valid s) {g : ℕ} (hg : g < 35) (A : Finset ℕ) :
    row s g ∩ A = (range 5).biUnion (fun j => cell s j g ∩ A) ∧
      (↑(range 5) : Set ℕ).PairwiseDisjoint (fun j => cell s j g ∩ A) := by
  constructor
  · ext x
    simp only [mem_inter,mem_biUnion,mem_range,row,cell,mem_filter,
      Nat.mod_eq_of_lt hg,Nat.div_eq_of_lt hg,true_or,and_true]
    constructor
    · rintro ⟨⟨hx,e,he,heq⟩,ha⟩
      exact ⟨e.2,snd_lt_5 hs (by omega) he,⟨hx,e,he,heq,rfl⟩,ha⟩
    · rintro ⟨j,_,⟨hx,e,he,heq,_⟩,ha⟩
      exact ⟨⟨hx,e,he,heq⟩,ha⟩
  · intro i _ j _ hij
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hx,e,he,hg₁,hi⟩ := in_cell.mp (mem_inter.mp hx).1
    obtain ⟨_,f,hf,hg₂,hj⟩ := in_cell.mp (mem_inter.mp hy).1
    have := mem_range.mp hx
    obtain rfl := seed_unique_at_shift hs (by omega) he hf (hg₁.trans hg₂.symm)
    exact hij (hi.symm.trans hj)

lemma even_cells (hs : valid s) {S : Finset ℕ}
    (he : ∀ r ∈ range 175, Even (row s r ∩ S).card)
    (j : ℕ) (hj : j < 5) (g : ℕ) (hg : g < 35) :
    Even (cell s j g ∩ S).card := by
  have pos (k : ℕ) (hk : k < 5) (hp : 0 < k) : Even (cell s k g ∩ S).card := by
    rw [cell_eq hp hg]
    exact he _ (mem_range.mpr (by omega))
  by_cases h : j = 0
  · subst j
    obtain ⟨eq,dis⟩ := split_cells hs hg S
    have hh := he g (mem_range.mpr (by omega))
    rw [eq,card_biUnion dis,← add_sum_erase _ _ (show 0 ∈ range 5 by decide)] at hh
    have hh' : Even (∑ k ∈ (range 5).erase 0, (cell s k g ∩ S).card) := by
      apply Finset.even_sum
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
      exact pos _ (mem_range.mp h₂) (Nat.pos_of_ne_zero h₁)
    exact (Nat.even_add.mp hh).mpr hh'
  · exact pos _ hj (Nat.pos_of_ne_zero h)

lemma parent_degree (hs : valid s) {x : ℕ} (hx : x ∈ range 175) :
    ((range 35).filter fun g => x ∈ row s g).card = 3 := by
  have hxl := mem_range.mp hx
  have hi : x / 35 < 5 := by omega
  let v := fun e : ℕ × ℕ => (e.1 + x % 35) % 35
  have eq : (range 35).filter (fun g => x ∈ row s g) = (s (x/35)).image v := by
    ext g
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hg,hm⟩
      obtain ⟨_,e,he,hg',_⟩ := in_row.mp hm
      exact ⟨e,he,hg'.trans (Nat.mod_eq_of_lt hg)⟩
    · rintro ⟨e,he,rfl⟩
      have hl : v e < 35 := Nat.mod_lt _ (by decide)
      exact ⟨hl,in_row.mpr ⟨hx,e,he,(Nat.mod_eq_of_lt hl).symm,Or.inl (Nat.div_eq_of_lt hl)⟩⟩
  have hinj : Set.InjOn v (s (x/35) : Set (ℕ × ℕ)) :=
    fun _ ha _ hb h => seed_unique_at_shift hs hi ha hb h
  rw [eq,card_image_of_injOn hinj,(hs _ (mem_range.mpr hi)).1]

abbrev complete (s : Seeds) (D : Finset ℕ) :=
  ∀ d : ℕ → ℝ, (∀ U ∈ (range 175).image (fun r => row s r ∩ D),
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0

lemma determine (hs : valid s) {D : Finset ℕ} (hd : D ⊆ range 175)
    (hf : complete s D) (d : ℕ → ℝ) (hout : ∀ x ∉ D, d x = 0)
    (hz : ∀ j < 5, ∀ g < 35, ∑ x ∈ cell s j g, d x = 0) : ∀ x ∈ D, d x = 0 := by
  have small (U : Finset ℕ) : ∑ x ∈ U ∩ D, d x = ∑ x ∈ U, d x := by
    apply sum_subset inter_subset_left
    exact fun x hx h => hout x fun hm => h (mem_inter.mpr ⟨hx,hm⟩)
  have par (g : ℕ) (hg : g < 35) : ∑ x ∈ row s g ∩ D, d x = 0 := by
    obtain ⟨eq,dis⟩ := split_cells hs hg D
    rw [eq,sum_biUnion dis]
    exact sum_eq_zero fun j hj => (small _).trans (hz _ (mem_range.mp hj) _ hg)
  have tot : ∑ x ∈ D, d x = 0 := by
    have q : (∑ g ∈ range 35, ∑ x ∈ D, if x ∈ row s g then d x else 0) = 0 := by
      refine sum_eq_zero fun g hg => ?_
      have eq : (D.filter fun x => x ∈ row s g) = row s g ∩ D := by
        ext x
        simp only [mem_filter,mem_inter,and_comm]
      rw [← sum_filter,eq]
      exact par g (mem_range.mp hg)
    rw [sum_comm] at q
    have ht : (∑ x ∈ D, ∑ g ∈ range 35, if x ∈ row s g then d x else 0) =
        3 * ∑ x ∈ D, d x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter,sum_const,parent_degree hs (hd hx),nsmul_eq_mul]
      norm_num
    rw [ht] at q
    linarith
  apply hf d
  intro U hU
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hU
  have hrl := mem_range.mp hr
  have hrow : ∑ x ∈ row s r ∩ D, d x = 0 := by
    by_cases h : r < 35
    · exact par _ h
    rw [small,show r = 35*(r/35)+r % 35 by omega,
      ← cell_eq (show 0 < r/35 by omega) (show r % 35 < 35 by omega)]
    exact hz _ (by omega) _ (by omega)
  have fl : (D.filter fun x => x ∈ row s r ∩ D) = row s r ∩ D := by ext x; simp
  calc
    _ = ∑ x ∈ D, (d x - 2 * (if x ∈ row s r ∩ D then d x else 0)) := by
      apply sum_congr rfl
      intro x _
      split <;> ring
    _ = 0 := by rw [sum_sub_distrib,← mul_sum,← sum_filter,fl,hrow,tot]; ring

lemma enough (hs : valid s) {D : Finset ℕ} (hd : D ⊆ range 175)
    (hf : complete s D) {X : Finset ℕ} (hX : X ⊆ D) (R : Finset (ℕ × ℕ))
    (gen : ∀ d : ℕ → ℝ, (∀ x ∉ X, d x = 0) →
      (∀ p ∈ R, ∑ x ∈ cell s p.1 p.2, d x = 0) →
        ∀ j < 5, ∀ g < 35, ∑ x ∈ cell s j g, d x = 0) :
    X.card ≤ R.card := by
  let extD := fun (f : X → ℝ) (x : ℕ) => if h : x ∈ X then f ⟨x,h⟩ else 0
  let A : (X → ℝ) →ₗ[ℝ] (R → ℝ) := {
    toFun := fun f p => ∑ x ∈ cell s p.val.1 p.val.2, extD f x
    map_add' := by
      intro f g
      funext p
      simp only [Pi.add_apply,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by unfold extD; split <;> simp
    map_smul' := by
      intro c f
      funext p
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun x _ => by unfold extD; split <;> simp }
  by_contra! h
  have lt : Module.finrank ℝ (R → ℝ) < Module.finrank ℝ (X → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using h
  obtain ⟨f,hf₀,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) lt)
  have out (x : ℕ) (hx : x ∉ X) : extD f x = 0 := by simp [extD,hx]
  have all := determine hs hd hf (extD f) (fun x hx => out x fun k => hx (hX k))
    (gen _ out fun p hp => congrFun (LinearMap.mem_ker.mp hf₀) ⟨p,hp⟩)
  exact ne (funext fun x => by simpa [extD,x.property] using all x (hX x.property))

lemma zero_info (hs : valid s) (hf : front s) : count s 0 = 2 := by
  have step (i : ℕ) (hi : i ∈ range 5) :
      ((s i).filter fun e => e.2 = 0).card = if i < 2 then 1 else 0 := by
    split
    next hl =>
      obtain ⟨e,he,h0⟩ := mem_image.mp ((hf i hi).1.mpr hl)
      have hin : Set.InjOn Prod.snd (s i : Set (ℕ × ℕ)) :=
        injOn_of_card_image_eq (((hf i hi).2 hl).trans (hs i hi).1.symm)
      have eq : (s i).filter (fun e => e.2 = 0) = {e} := by
        ext a
        rw [mem_filter,mem_singleton]
        exact ⟨fun h => hin h.1 he (h.2.trans h0.symm),by rintro rfl; exact ⟨he,h0⟩⟩
      rw [eq,card_singleton]
    next hn =>
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he he0 =>
        hn ((hf _ hi).1.mp (mem_image.mpr ⟨e,he,he0⟩)))
  unfold count
  rw [sum_congr rfl step]
  decide

lemma shared_color (hs : valid s) (hf : front s)
    (cap : ∀ i < 2, ∀ j ∈ colors s i, j ≠ 0 → count s j ≤ 2) :
    ∃ j ∈ colors s 0, j ∈ colors s 1 ∧ j ≠ 0 := by
  by_contra! hn
  have hsub : colors s 0 ∩ colors s 1 ⊆ {0} := by
    intro j hj
    exact mem_singleton.mpr (hn _ (mem_inter.mp hj).1 (mem_inter.mp hj).2)
  have a := card_le_card hsub
  have b := card_union_add_card_inter (colors s 0) (colors s 1)
  have c : (colors s 0).card = 3 := (hf _ (by decide)).2 (by decide)
  have d : (colors s 1).card = 3 := (hf _ (by decide)).2 (by decide)
  rw [card_singleton] at a
  have cover : colors s 0 ∪ colors s 1 = range 5 := by
    refine eq_of_subset_of_card_le
      (union_subset (hs 0 (by decide)).2.2.2 (hs 1 (by decide)).2.2.2) ?_
    rw [card_range]
    omega
  have tot : (∑ j ∈ range 5, count s j) = 15 := by
    unfold count
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range 5, 3 := by
        refine sum_congr rfl fun i hi => ?_
        exact (card_eq_sum_card_fiberwise (s := s i) (t := range 5) (f := Prod.snd)
          (fun _ he => (hs i hi).2.2.2 (mem_image_of_mem _ he))).symm.trans (hs i hi).1
      _ = 15 := by decide
  have le : (∑ j ∈ range 5, count s j) ≤ ∑ _j ∈ range 5, 2 := by
    apply sum_le_sum
    intro j hj
    by_cases hp : j = 0
    · subst j
      exact (zero_info hs hf).le
    rw [← cover] at hj
    rcases mem_union.mp hj with h|h
    · exact cap 0 (by decide) _ h hp
    · exact cap 1 (by decide) _ h hp
  rw [sum_const,card_range,smul_eq_mul] at le
  omega

lemma mark_mem (hs : valid s) {i : ℕ} (hi : i < 5) {e : ℕ × ℕ} (he : e ∈ s i)
    {g : ℕ} (hg : g < 35) :
    35*i + shift35 e.1 g ∈ cell s e.2 g := by
  have a := fst_lt_35 hs hi he
  have b := shift35_lt e.1 g
  refine in_cell.mpr ⟨mem_range.mpr (by omega),e,?_,?_,rfl⟩
  · rwa [show (35*i + shift35 e.1 g) / 35 = i by omega]
  · unfold shift35
    omega

def paired (s : Seeds) (j a b : ℕ) :=
  ∀ g < 35, cell s j g = {shift35 a g,35 + shift35 b g}

lemma pair_rows (hs : valid s) {j : ℕ} (hm : j ∈ colors s 0) (hn : j ∈ colors s 1)
    (hc : count s j ≤ 2) : ∃ a < 35, ∃ b < 35, paired s j a b := by
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hm
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hn
  refine ⟨u.1,fst_lt_35 hs (by decide) hu,v.1,fst_lt_35 hs (by decide) hv,?_⟩
  intro g hg
  symm
  apply eq_of_subset_of_card_le
  · have h₁ := mark_mem hs (by decide) hu hg
    have h₂ := mark_mem hs (by decide) hv hg
    rw [hu',Nat.mul_zero,zero_add] at h₁
    rw [hv',Nat.mul_one] at h₂
    exact insert_subset h₁ (singleton_subset_iff.mpr h₂)
  · have lt := shift35_lt u.1 g
    rw [card_pair (by omega),cell_size hs j hg]
    exact hc

lemma twin {x y : ℕ} {S C : Finset ℕ} (hx : x ∈ C) (hy : y ∈ C)
    (hc : C.card ≤ 2) (he : Even (C ∩ S).card) : x ∈ S ↔ y ∈ S := by
  by_cases h : x = y
  · rw [h]
  have eq : C = {x,y} := (eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [card_pair h]; exact hc)).symm
  by_cases h₁ : x ∈ S
  · by_cases h₂ : y ∈ S
    · exact iff_of_true h₁ h₂
    have h' : C ∩ S = {x} := by
      rw [eq]
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    rw [h',card_singleton] at he
    exact False.elim (by exact (by decide : ¬ Even (1 : ℕ)) he)
  · by_cases h₂ : y ∈ S
    · have h' : C ∩ S = {y} := by
        rw [eq]
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      rw [h',card_singleton] at he
      exact False.elim ((by decide : ¬ Even (1 : ℕ)) he)
    exact iff_of_false h₁ h₂

lemma bridge (hs : valid s) (hf : front s) {D : Finset ℕ}
    (hd : D ∈ (range 175).powersetCard 171) (hr : complete s D) :
    ∃ i ∈ range 5, 2 ≤ i ∧ ∃ e ∈ s i, e.2 ∈ colors s 0 := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hd
  by_contra! hn
  let X := D \ range 70
  let R := (range 5 \ colors s 0) ×ˢ range 35
  have hX : 101 ≤ X.card := by
    have := le_card_sdiff (s := range 70) (t := D)
    rw [sz,card_range] at this
    exact this
  have hR : R.card = 70 := by
    unfold R
    rw [card_product,card_sdiff_of_subset (hs 0 (by decide)).2.2.2,
      (hf 0 (by decide)).2 (by decide),card_range,card_range]
  have ineq : X.card ≤ R.card := by
    apply enough hs sub hr sdiff_subset R
    intro d ho hz j hj g hg
    by_cases h : j ∈ colors s 0
    · apply sum_eq_zero
      intro x hx
      apply ho
      intro hx'
      obtain ⟨hl,e,he,_,he'⟩ := in_cell.mp hx
      have hlt := mem_range.mp hl
      have hge : ¬ x < 70 := fun hh => (mem_sdiff.mp hx').2 (mem_range.mpr hh)
      exact hn (x/35) (mem_range.mpr (by omega)) (by omega) e he (by rwa [he'])
    · exact hz (j,g) (mem_product.mpr
        ⟨mem_sdiff.mpr ⟨mem_range.mpr hj,h⟩,mem_range.mpr hg⟩)
  omega

lemma nonconstant (hs : valid s) (hf : front s) {D S : Finset ℕ}
    (hd : D ∈ (range 175).powersetCard 171) (hr : complete s D)
    (hS : S ∈ (range 175).powersetCard 80)
    (he : ∀ j < 5, ∀ g < 35, Even (cell s j g ∩ S).card)
    (cap : ∀ i < 2, ∀ j ∈ colors s i, j ≠ 0 → count s j ≤ 2)
    (P : Prop) (flat : ∀ x < 70, x ∈ S ↔ P) : False := by
  obtain ⟨i,hi,hge,e,he₁,he₂⟩ := bridge hs hf hd hr
  have hil := mem_range.mp hi
  have hj := snd_lt_5 hs hil he₁
  have hp : e.2 ≠ 0 := fun h => not_lt_of_ge hge
    ((hf i hi).1.mp (mem_image.mpr ⟨e,he₁,h⟩))
  have bound := cap 0 (by decide) _ he₂ hp
  obtain ⟨a,ha,ha'⟩ := mem_image.mp he₂
  let A := range 70 ∪ Ico (35*i) (35*i+35)
  have ca : A.card = 105 := by
    have dis : Disjoint (range 70) (Ico (35*i) (35*i+35)) := by
      apply disjoint_left.mpr
      simp only [mem_range,mem_Ico]
      omega
    unfold A
    rw [card_union_of_disjoint dis,card_range,Nat.card_Ico]
    omega
  have all (x : ℕ) (hx : x ∈ A) : x ∈ S ↔ P := by
    rcases mem_union.mp hx with h|h
    · exact flat x (mem_range.mp h)
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    let g := (e.1 + x % 35) % 35
    have hg : g < 35 := Nat.mod_lt _ (by decide)
    have h₁ : x ∈ cell s e.2 g := by
      refine in_cell.mpr ⟨mem_range.mpr (by omega),e,?_,rfl,rfl⟩
      rwa [show x / 35 = i by omega]
    have h₂ := mark_mem hs (by decide) ha hg
    rw [ha',Nat.mul_zero,zero_add] at h₂
    exact (twin h₁ h₂ ((cell_size hs _ hg).le.trans bound) (he _ hj _ hg)).trans
      (flat _ (lt_trans (shift35_lt _ _) (by decide)))
  obtain ⟨ss,cs⟩ := mem_powersetCard.mp hS
  by_cases h : P
  · have sub : A ⊆ S := fun x hx => (all x hx).mpr h
    have := card_le_card sub
    omega
  · have sub : A ⊆ range 175 \ S := by
      intro x hx
      refine mem_sdiff.mpr ⟨?_,fun h' => h ((all x hx).mp h')⟩
      simp only [A,mem_union,mem_range,mem_Ico] at hx ⊢
      omega
    have le := card_le_card sub
    rw [card_sdiff_of_subset ss,card_range,cs] at le
    omega

-- If a step does not span the group, each of the first five indices
-- returns to itself without passing another one of those indices.
def covers35 (k : ℕ) := ∀ i : Fin 35, ∃ n : Fin 35, n.val * k % 35 = i.val
def separated35 (k : ℕ) := ∀ i : Fin 5, ∃ n : Fin 35,
  (i.val + (n.val+1)*k) % 35 = i.val ∧
  ∀ m : Fin 35, m.val ≤ n.val → m.val ≠ 0 → 5 ≤ (i.val + m.val*k) % 35

instance (k : ℕ) : Decidable (covers35 k) := by unfold covers35; infer_instance
instance (k : ℕ) : Decidable (separated35 k) := by unfold separated35; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma dichotomy : ∀ k : Fin 35, covers35 k.val ∨ separated35 k.val := by decide +kernel

lemma walk35 {α : Type} (f : ℕ → α) (k i n : ℕ)
    (step : ∀ m < n, f ((i + m*k) % 35) = f (((i + m*k) % 35 + k) % 35)) :
    f (i % 35) = f ((i + n*k) % 35) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih fun m hm => step m (by omega)).trans ?_
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (step n (by omega)).trans (congrArg f (by omega))

lemma close35 {α : Type} (f : ℕ → α) {k : ℕ} (hc : separated35 k)
    (step : ∀ i < 35, 5 ≤ i → f i = f ((i+k) % 35)) :
    ∀ i < 35, f i = f ((i+k) % 35) := by
  intro i hi
  by_cases h : 5 ≤ i
  · exact step i hi h
  obtain ⟨n,hret,hle⟩ := hc ⟨i,by omega⟩
  change (i + (n.val+1)*k) % 35 = i at hret
  have eq := walk35 f k (i+k) n.val (by
    intro m hm
    have hh := hle ⟨m+1,by omega⟩ (by simp;omega) (by simp)
    change 5 ≤ (i + (m+1)*k) % 35 at hh
    rw [Nat.add_mul,one_mul] at hh
    exact step _ (Nat.mod_lt _ (by decide)) (by omega))
  rw [Nat.add_mul,one_mul] at hret
  rw [show (i+k+n.val*k) % 35 = i by omega] at eq
  exact eq.symm

lemma pair_align {a b u v k : ℕ} (ha : a < 35) (hb : b < 35)
    (hu : u < 35) (hv : v < 35) (hk : k = (b+u+70-a-v) % 35)
    (g : ℕ) (hg : g < 35) :
    ∃ w < 35, shift35 u w = shift35 a g ∧ shift35 v w = shift35 b ((g+k) % 35) := by
  refine ⟨(g+u+35-a) % 35,Nat.mod_lt _ (by decide),?_⟩
  unfold shift35
  omega

lemma pair_even {S : Finset ℕ} {j a b : ℕ} (h : paired s j a b)
    (he : ∀ g < 35, Even (cell s j g ∩ S).card) (g : ℕ) (hg : g < 35) :
    shift35 a g ∈ S ↔ 35+shift35 b g ∈ S := by
  have l := shift35_lt a g
  apply twin (C := cell s j g) _ _ _ (he _ hg)
  · rw [h _ hg]; simp
  · rw [h _ hg]; simp
  · rw [h _ hg,card_pair (by omega)]

lemma pair_sum {j a b : ℕ} (h : paired s j a b) (d : ℕ → ℝ) (g : ℕ) (hg : g < 35) :
    (∑ x ∈ cell s j g, d x) = d (shift35 a g) + d (35 + shift35 b g) := by
  have l := shift35_lt a g
  rw [h _ hg,sum_pair (by omega)]

lemma cyclic_flat {S : Finset ℕ} {j a b u v k : ℕ} (h₀ : paired s 0 a b)
    (h₁ : paired s j u v) (ha : a < 35) (hb : b < 35) (hu : u < 35) (hv : v < 35)
    (hk : k = (b+u+70-a-v) % 35) (hc : covers35 k)
    (he₀ : ∀ g < 35, Even (cell s 0 g ∩ S).card)
    (he₁ : ∀ g < 35, Even (cell s j g ∩ S).card) :
    ∀ x < 70, x ∈ S ↔ 35 + shift35 b 0 ∈ S := by
  let f := fun g => 35 + shift35 b g ∈ S
  have step (g : ℕ) (hg : g < 35) : f g = f ((g+k) % 35) := by
    obtain ⟨w,hw,e₁,e₂⟩ := pair_align ha hb hu hv hk g hg
    have eq := pair_even h₁ he₁ w hw
    rw [e₁,e₂] at eq
    exact propext ((pair_even h₀ he₀ g hg).symm.trans eq)
  have same (g : ℕ) (hg : g < 35) : f g ↔ f 0 := by
    obtain ⟨n,hn⟩ := hc ⟨g,hg⟩
    change n.val*k % 35 = g at hn
    have eq := walk35 f k 0 n.val (fun _ _ => step _ (Nat.mod_lt _ (by decide)))
    rw [zero_add,hn] at eq
    exact Iff.of_eq eq.symm
  intro x hx
  by_cases hx' : x < 35
  · have eq := pair_even h₀ he₀ ((a+x) % 35) (by omega)
    rw [show shift35 a ((a+x) % 35) = x by unfold shift35;omega] at eq
    exact eq.trans (same _ (by omega))
  · have eq : x = 35 + shift35 b ((b+x) % 35) := by unfold shift35;omega
    exact (iff_of_eq (congrArg (fun y => y ∈ S) eq)).trans (same _ (by omega))

lemma cyclic_drop (hs : valid s) {D : Finset ℕ} (hd : D ∈ (range 175).powersetCard 171)
    (hr : complete s D) {j a b u v k : ℕ} (hj : j < 5) (hp : j ≠ 0)
    (h₀ : paired s 0 a b) (h₁ : paired s j u v) (ha : a < 35) (hb : b < 35)
    (hu : u < 35) (hv : v < 35) (hk : k = (b+u+70-a-v) % 35)
    (hc : separated35 k) : False := by
  obtain ⟨hd',hcard⟩ := mem_powersetCard.mp hd
  let R := ((range 5).erase 0 ×ˢ range 35) ∪ ({0} ×ˢ Ico 5 35 : Finset (ℕ × ℕ))
  have sz : R.card ≤ 170 := by
    refine (card_union_le ..).trans ?_
    rw [card_product,card_product,card_erase_of_mem (by decide),card_range,
      card_range,card_singleton,Nat.card_Ico]
  have ne := enough hs hd' hr (Subset.rfl : D ⊆ D) R
  apply (show ¬ D.card ≤ R.card by omega)
  apply ne
  intro d _ hz
  have keep (i : ℕ) (hi : i < 5) (g : ℕ) (hg : g < 35) (h : i ≠ 0 ∨ 5 ≤ g) :
      ∑ x ∈ cell s i g, d x = 0 := by
    apply hz (i,g)
    simp only [R,mem_union,mem_product,mem_erase,mem_range,mem_singleton,mem_Ico]
    omega
  let f := fun g => d (35+shift35 b g)
  have rel (g : ℕ) (hg : g < 35) : d (shift35 a g) + f ((g+k) % 35) = 0 := by
    obtain ⟨w,hw,e₁,e₂⟩ := pair_align ha hb hu hv hk g hg
    have eq := keep _ hj w hw (Or.inl hp)
    rw [pair_sum h₁ d _ hw,e₁,e₂] at eq
    exact eq
  have same := close35 f hc (by
    intro g hg hl
    have eq := keep 0 (by decide) _ hg (Or.inr hl)
    rw [pair_sum h₀ d _ hg] at eq
    exact add_left_cancel (eq.trans (rel g hg).symm))
  intro i hi g hg
  by_cases h : i = 0
  · subst i
    rw [pair_sum h₀ d _ hg]
    change d (shift35 a g) + f g = 0
    rw [same g hg]
    exact rel _ hg
  exact keep _ hi _ hg (Or.inl h)

end
end OrbitBound

open OrbitBound in
theorem Conjectures.TriangleLogSaving.Jy07 : (open scoped Classical in
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let G := Finset.range 35
let I := Finset.range 175
let slots := Finset.range 5
∀ seeds : ℕ → Finset (ℕ × ℕ),
  (∀ i ∈ slots, (seeds i).card = 3 ∧ (seeds i).image Prod.fst ⊆ G ∧
    ((seeds i).image Prod.fst).card = 3 ∧ (seeds i).image Prod.snd ⊆ slots) →
  let row := fun r : ℕ => I.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  let line := fun x : ℕ => I.filter fun r => x ∈ row r
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → (line x ∩ line y).card ≤ 2) →
  (¬ ∃ W ∈ G.powersetCard 4, ∀ i ∈ W, ∀ j ∈ W, i ≠ j → (row i ∩ row j).Nonempty) →
  (∀ i ∈ slots, (0 ∈ (seeds i).image Prod.snd ↔ i < 2) ∧
    (i < 2 → ((seeds i).image Prod.snd).card = 3)) →
  (∀ j ∈ slots.erase 0, 2 ≤ ∑ i ∈ slots, ((seeds i).filter fun e => e.2 = j).card) →
  (∀ x ∈ Finset.range 70, ∀ y ∈ I, ∀ z ∈ I, x ≠ y → x ≠ z → y ≠ z →
    ∀ i ∈ I, ∀ j ∈ I, 35 ≤ i → 35 ≤ j → i ≠ j →
      x ∈ row i → x ∈ row j → y ∈ row i → z ∈ row j → (line y ∩ line z).Nonempty) →
  (∃ S ∈ I.powersetCard 80, ∀ r ∈ I, Even (row r ∩ S).card) →
  ∀ D ∈ I.powersetCard 171, ¬ full D (I.image fun r => row r ∩ D)) := by
  intro full G I slots s hs rows lines hb hk hf hc ht hS D hd hr
  obtain ⟨S,hS,he⟩ := hS
  have cap : ∀ i < 2, ∀ j ∈ colors s i, j ≠ 0 → count s j ≤ 2 :=
    fun _ hi _ hj hp => front_bound hs hf hb hk hc ht hi hj hp
  obtain ⟨j,hj,hj',hp⟩ := shared_color hs hf cap
  have jl := Finset.mem_range.mp ((hs 0 (by decide)).2.2.2 hj)
  obtain ⟨a,ha,b,hb',h₀⟩ := pair_rows hs
    ((hf 0 (by decide)).1.mpr (by decide)) ((hf 1 (by decide)).1.mpr (by decide))
    (zero_info hs hf).le
  obtain ⟨u,hu,v,hv,h₁⟩ := pair_rows hs hj hj' (cap 0 (by decide) _ hj hp)
  let k := (b+u+70-a-v) % 35
  have even := even_cells hs he
  rcases dichotomy ⟨k,Nat.mod_lt _ (by decide)⟩ with h|h
  · exact nonconstant hs hf hd hr hS even cap _
      (cyclic_flat h₀ h₁ ha hb' hu hv rfl h (even 0 (by decide)) (even _ jl))
  · exact cyclic_drop hs hd hr jl hp h₀ h₁ ha hb' hu hv rfl h
