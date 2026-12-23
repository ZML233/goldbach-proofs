import Conjectures.TriangleLogSaving.Jr15.Light

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

open Puncture (mask mark)

/- Finite facts about the block of a special pair `p`, `q = mate p`. With
x0, x1, x2, y0, y1, y2 the points 6j, ..., 6j+5 of the block: the pairs x0x1, x0x2,
x1y1, x2y2 are traces on p and q of two rows each, y0y1 and y0y2 are traces on q and the
block of two rows each, and x0y0, y1y2 lie in two disjoint chains of rows below q. -/

noncomputable section

def block (j : ℕ) : List ℕ := [6*j,6*j+1,6*j+2,6*j+3,6*j+4,6*j+5]

def same (a b : ℕ) : Bool := Nat.beq a b
def edge (M a b r : ℕ) : Bool := same (Nat.land (rb r) M) (mask [a,b])
def okRow (p q r : ℕ) : Bool :=
  cond (Nat.blt r 2962) (cond (Nat.ble 5 r) true (cond (Nat.ble 5 p) (Nat.ble 5 q) false)) false
def twin (p q M a b r t : ℕ) : Bool :=
  cond (ne r t) (cond (cond (okRow p q r) (okRow p q t) false)
    (cond (edge M a b r) (edge M a b t) false) false) false
def under (q g : ℕ) : Bool :=
  cond (Nat.blt g 2962) (cond (Nat.ble 5 g) (same (Nat.lor (rb g) (rb q)) (rb q)) false) false
def chainB (q K a b g c : ℕ) : Bool :=
  cond (ne g c) (cond (cond (under q g) (under q c) false)
    (cond (edge K a b g) (edge K a b c) false) false) false
def far (g h : ℕ) : Bool := same (Nat.land (rb g) (rb h)) 0
def freeRow (K a : ℕ) : Bool := cond (Nat.ble 5 a) (same (Nat.land (rb a) K) 0) false
def loose (j K u : ℕ) : Bool :=
  cond (same (u / 6) j) true
    (anyL (fun a => cond (freeRow K a) (anyL (fun b => cond (ne a b) (freeRow K b) false) (cols u)) false)
      (cols u))

def nookWith (p q j K B M : ℕ) (s : ℕ → ℕ) : Bool :=
  cond (cond (edge K (6*j+1) (6*j+2) p) (same (Nat.land (rb q) K) (mask [6*j,6*j+3,6*j+4,6*j+5])) false)
  (cond (cond (twin p q B (6*j) (6*j+1) (s 2) (s 3)) (twin p q B (6*j) (6*j+2) (s 4) (s 5)) false)
  (cond (cond (twin p q B (6*j+1) (6*j+4) (s 6) (s 7)) (twin p q B (6*j+2) (6*j+5) (s 8) (s 9)) false)
  (cond (cond (twin p q M (6*j+3) (6*j+4) (s 10) (s 11)) (twin p q M (6*j+3) (6*j+5) (s 12) (s 13)) false)
  (cond (cond (chainB q K (6*j) (6*j+3) (s 14) (s 15)) (chainB q K (6*j+4) (6*j+5) (s 16) (s 17)) false)
  (cond (cond (cond (far (s 14) (s 16)) (far (s 14) (s 17)) false)
    (cond (far (s 15) (s 16)) (far (s 15) (s 17)) false) false)
  (cond (cond (Nat.ble 5 p) true (Nat.ble 5 q)) (cond (allL (loose j K) (rows p)) (allL (loose j K) (rows q)) false) false) false) false) false) false) false) false

def nookRow (p : ℕ) : Bool :=
  nookWith p (mate p) (nook p) (mask (block (nook p))) (Nat.lor (rb p) (rb (mate p)))
    (Nat.lor (rb (mate p)) (mask (block (nook p)))) (fun k => (spec p).getD k 0)

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma nookAt0 : Checked nookRow 0 100 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma nookAt100 : Checked nookRow 100 200 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma nookAt200 : Checked nookRow 200 287 := by
  apply checked_range
  decide +kernel

lemma nookPass : Checked nookRow 0 287 :=
  (Checked.merge (Checked.merge nookAt0 nookAt100) nookAt200)


lemma mem_block {j x : ℕ} : x ∈ block j ↔ x / 6 = j := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma block_bit (j y : ℕ) : (mask (block j)).testBit y = true ↔ y / 6 = j := by
  rw [mark,mem_block]

lemma edge_ok {M a b r : ℕ} (h : edge M a b r = true) {x : ℕ} (hx : M.testBit x = true) :
    x ∈ R r ↔ x = a ∨ x = b := by
  have h1 := land_bit (rb r) M x
  rw [beq_iff.mp h,mark,bit] at h1
  simp only [List.mem_cons,List.not_mem_nil,or_false,hx,and_true] at h1
  exact h1.symm

/- One of two rows avoids the erased one. -/
lemma pick {P : ℕ → Prop} {r t : ℕ} (h : r ≠ t) (hr : P r) (ht : P t) (e : ℕ) :
    ∃ k, k ≠ e ∧ P k := by
  by_cases he : r = e
  · exact ⟨t,fun h' => h (he.trans h'.symm),ht⟩
  · exact ⟨r,he,hr⟩

def Edge (p q : ℕ) (B : Finset ℕ) (a b r : ℕ) : Prop :=
  r ∈ I ∧ (5 ≤ r ∨ 5 ≤ p ∧ 5 ≤ q) ∧ ∀ x ∈ B, x ∈ R r ↔ x = a ∨ x = b

def Below (q j a b g : ℕ) : Prop :=
  g ∈ I ∧ 5 ≤ g ∧ R g ⊆ R q ∧ ∀ x, x / 6 = j → (x ∈ R g ↔ x = a ∨ x = b)

lemma okRow_ok {p q r : ℕ} (h : okRow p q r = true) : r ∈ I ∧ (5 ≤ r ∨ 5 ≤ p ∧ 5 ≤ q) := by
  obtain ⟨h1,h2⟩ := cond_and.mp h
  refine ⟨mem_range.mpr (Nat.le_of_ble_eq_true h1),?_⟩
  rcases cond_or.mp h2 with h3|h3
  · exact .inl (Nat.le_of_ble_eq_true h3)
  · obtain ⟨h4,h5⟩ := cond_and.mp h3
    exact .inr ⟨Nat.le_of_ble_eq_true h4,Nat.le_of_ble_eq_true h5⟩

lemma twin_ok {p q M a b r t : ℕ} (h : twin p q M a b r t = true) {B : Finset ℕ}
    (hB : ∀ x ∈ B, M.testBit x = true) (e : ℕ) : ∃ k, k ≠ e ∧ Edge p q B a b k := by
  obtain ⟨h1,h⟩ := cond_and.mp h
  obtain ⟨h2,h⟩ := cond_and.mp h
  obtain ⟨h3,h4⟩ := cond_and.mp h2
  obtain ⟨h5,h6⟩ := cond_and.mp h
  obtain ⟨a1,a2⟩ := okRow_ok h3
  obtain ⟨b1,b2⟩ := okRow_ok h4
  exact pick (ne_iff.mp h1) ⟨a1,a2,fun x hx => edge_ok h5 (hB x hx)⟩
    ⟨b1,b2,fun x hx => edge_ok h6 (hB x hx)⟩ e

lemma under_ok {q g : ℕ} (h : under q g = true) : g ∈ I ∧ 5 ≤ g ∧ R g ⊆ R q := by
  obtain ⟨h1,h⟩ := cond_and.mp h
  obtain ⟨h2,h3⟩ := cond_and.mp h
  refine ⟨mem_range.mpr (Nat.le_of_ble_eq_true h1),Nat.le_of_ble_eq_true h2,fun x hx => ?_⟩
  have h4 := (both_bit g q x).mpr (mem_union_left _ hx)
  rw [beq_iff.mp h3,bit] at h4
  exact h4

lemma far_ok {g h : ℕ} (hh : far g h = true) : Disjoint (R g) (R h) := apart_ok hh

lemma loose_ok {j u : ℕ} (hu : u ∈ D) (h : loose j (mask (block j)) u = true) (hj : u / 6 ≠ j)
    (e : ℕ) : ∃ w ∈ I, w ≠ e ∧ 5 ≤ w ∧ u ∈ R w ∧ ∀ x, x / 6 = j → x ∉ R w := by
  have h := (cond_or.mp h).resolve_left fun h' => hj (beq_iff.mp h')
  obtain ⟨a,ha,h1⟩ := anyL_iff.mp h
  obtain ⟨h2,h3⟩ := cond_and.mp h1
  obtain ⟨b,hb,h4⟩ := anyL_iff.mp h3
  obtain ⟨h5,h6⟩ := cond_and.mp h4
  have key {w : ℕ} (hw : w ∈ cols u) (hh : freeRow (mask (block j)) w = true) :
      w ∈ I ∧ 5 ≤ w ∧ u ∈ R w ∧ ∀ x, x / 6 = j → x ∉ R w := by
    obtain ⟨h7,h8⟩ := cond_and.mp hh
    obtain ⟨h9,h10⟩ := col_row hu (List.mem_toFinset.mpr hw)
    exact ⟨h9,Nat.le_of_ble_eq_true h7,h10,fun x hx hx' =>
      land_zero h8 ((bit _ _).mpr hx') ((block_bit j x).mpr hx)⟩
  obtain ⟨w,hw,h7,h8⟩ := pick (P := fun w => w ∈ I ∧ 5 ≤ w ∧ u ∈ R w ∧ ∀ x, x / 6 = j → x ∉ R w)
    (ne_iff.mp h5) (key ha h2) (key hb h6) e
  exact ⟨w,h7,hw,h8⟩

/- All facts used in `Special`, for a fixed erased row. -/
structure Nook (p q j e : ℕ) : Prop where
  one : 5 ≤ p ∨ 5 ≤ q
  inP : ∀ x, x / 6 = j → (x ∈ R p ↔ x = 6*j+1 ∨ x = 6*j+2)
  inQ : ∀ x, x / 6 = j → (x ∈ R q ↔ x = 6*j ∨ x = 6*j+3 ∨ x = 6*j+4 ∨ x = 6*j+5)
  e01 : ∃ r, r ≠ e ∧ Edge p q (R p ∪ R q) (6*j) (6*j+1) r
  e02 : ∃ r, r ≠ e ∧ Edge p q (R p ∪ R q) (6*j) (6*j+2) r
  e14 : ∃ r, r ≠ e ∧ Edge p q (R p ∪ R q) (6*j+1) (6*j+4) r
  e25 : ∃ r, r ≠ e ∧ Edge p q (R p ∪ R q) (6*j+2) (6*j+5) r
  e34 : ∃ r, r ≠ e ∧ Edge p q (R q ∪ (block j).toFinset) (6*j+3) (6*j+4) r
  e35 : ∃ r, r ≠ e ∧ Edge p q (R q ∪ (block j).toFinset) (6*j+3) (6*j+5) r
  down : ∃ g h, g ≠ e ∧ h ≠ e ∧ Below q j (6*j) (6*j+3) g ∧ Below q j (6*j+4) (6*j+5) h ∧
    Disjoint (R g) (R h)
  free : ∀ u ∈ R p ∪ R q, u / 6 ≠ j →
    ∃ w ∈ I, w ≠ e ∧ 5 ≤ w ∧ u ∈ R w ∧ ∀ x, x / 6 = j → x ∉ R w

lemma nook_facts {p : ℕ} (hp : p < 287) (hq : mate p < 287) (e : ℕ) :
    Nook p (mate p) (nook p) e := by
  have h : nookRow p = true := nookPass p (Nat.zero_le p) hp
  unfold nookRow nookWith at h
  generalize mate p = q at h hq ⊢
  generalize nook p = j at h ⊢
  generalize (fun k => (spec p).getD k 0) = s at h
  obtain ⟨h1,h⟩ := cond_and.mp h
  obtain ⟨h2,h⟩ := cond_and.mp h
  obtain ⟨h3,h⟩ := cond_and.mp h
  obtain ⟨h4,h⟩ := cond_and.mp h
  obtain ⟨h5,h⟩ := cond_and.mp h
  obtain ⟨h6,h7⟩ := cond_and.mp h
  obtain ⟨p1,p2⟩ := cond_and.mp h1
  obtain ⟨a1,a2⟩ := cond_and.mp h2
  obtain ⟨b1,b2⟩ := cond_and.mp h3
  obtain ⟨c1,c2⟩ := cond_and.mp h4
  obtain ⟨d1,d2⟩ := cond_and.mp h5
  obtain ⟨f1,f2⟩ := cond_and.mp h6
  obtain ⟨f3,f4⟩ := cond_and.mp f1
  obtain ⟨f5,f6⟩ := cond_and.mp f2
  obtain ⟨o1,h7⟩ := cond_and.mp h7
  obtain ⟨g1,g2⟩ := cond_and.mp h7
  have hB (x) (hx : x ∈ R p ∪ R q) := (both_bit p q x).mpr hx
  have hM (x) (hx : x ∈ R q ∪ (block j).toFinset) :
      (Nat.lor (rb q) (mask (block j))).testBit x = true := by
    change (rb q ||| mask (block j)).testBit x = true
    rw [Nat.testBit_or,Bool.or_eq_true,bit,mark,← List.mem_toFinset]
    exact mem_union.mp hx
  refine ⟨(cond_or.mp o1).imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true,
    fun x hx => edge_ok p1 ((block_bit j x).mpr hx),fun x hx => ?_,
    twin_ok a1 hB e,twin_ok a2 hB e,twin_ok b1 hB e,twin_ok b2 hB e,
    twin_ok c1 hM e,twin_ok c2 hM e,?_,fun u hu hj => ?_⟩
  · have h8 := land_bit (rb q) (mask (block j)) x
    rw [beq_iff.mp p2,mark,bit] at h8
    simp only [List.mem_cons,List.not_mem_nil,or_false,(block_bit j x).mpr hx,and_true] at h8
    exact h8.symm
  · obtain ⟨n1,d1⟩ := cond_and.mp d1
    obtain ⟨n2,d2⟩ := cond_and.mp d2
    obtain ⟨u1,d1⟩ := cond_and.mp d1
    obtain ⟨u2,d2⟩ := cond_and.mp d2
    obtain ⟨u3,u4⟩ := cond_and.mp u1
    obtain ⟨u5,u6⟩ := cond_and.mp u2
    obtain ⟨u7,u8⟩ := cond_and.mp d1
    obtain ⟨u9,u10⟩ := cond_and.mp d2
    have mk {a b g : ℕ} (hu : under q g = true) (he : edge (mask (block j)) a b g = true) :
        Below q j a b g := by
      obtain ⟨v1,v2,v3⟩ := under_ok hu
      exact ⟨v1,v2,v3,fun x hx => edge_ok he ((block_bit j x).mpr hx)⟩
    obtain ⟨g,hg,hg1,hg2,hg3⟩ := pick (P := fun g => Below q j (6*j) (6*j+3) g ∧
      Disjoint (R g) (R (s 16)) ∧ Disjoint (R g) (R (s 17))) (ne_iff.mp n1)
      ⟨mk u3 u7,far_ok f3,far_ok f4⟩ ⟨mk u4 u8,far_ok f5,far_ok f6⟩ e
    obtain ⟨k,hk,hk1,hk2⟩ := pick (P := fun k => Below q j (6*j+4) (6*j+5) k ∧
      Disjoint (R g) (R k)) (ne_iff.mp n2) ⟨mk u5 u9,hg2⟩ ⟨mk u6 u10,hg3⟩ e
    exact ⟨g,k,hg,hk,hg1,hk1,hk2⟩
  · refine loose_ok (union_D hp hq hu) ?_ hj e
    rcases mem_union.mp hu with hu|hu
    · exact allL_iff.mp g1 u (List.mem_toFinset.mp hu)
    · exact allL_iff.mp g2 u (List.mem_toFinset.mp hu)

/- The two hand arguments on the differences d0, ..., d5 of the block points. -/
lemma nook_zero {b1 b2 b3 b4 b5 b6 : Prop} {d0 d1 d2 d3 d4 d5 : ℝ}
    (h1 : b1 ∨ d0 + d1 = 0) (h2 : b2 ∨ d0 + d2 = 0) (h3 : b3 ∨ d1 + d4 = 0)
    (h4 : b4 ∨ d2 + d5 = 0) (h5 : b5 ∨ d3 + d4 = 0) (h6 : b6 ∨ d3 + d5 = 0)
    (g : d0 + d3 = 0) (g' : d4 + d5 = 0) (t : d0 + d1 + d2 + d3 + d4 + d5 = 0)
    (n1 : b1 → b4 → False) (n2 : b2 → b3 → False) (n3 : b3 → b4 → False)
    (n4 : b1 → b5 → False) (n5 : b2 → b6 → False) : d0 = 0 := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;>
    rcases h4 with h4|h4 <;> rcases h5 with h5|h5 <;> rcases h6 with h6|h6 <;>
    first
    | exact (n1 h1 h4).elim
    | exact (n2 h2 h3).elim
    | exact (n3 h3 h4).elim
    | exact (n4 h1 h5).elim
    | exact (n5 h2 h6).elim
    | linarith

lemma nook_extra {d0 d1 d2 d3 d4 d5 u : ℝ} (h1 : d0 + d1 = 0) (h2 : d0 + d2 = 0)
    (h3 : d1 + d4 = 0) (h4 : d2 + d5 = 0)
    (g : d4 + d5 = 0 ∨ (d4 + d5 + u = 0 ∧ d0 + d3 = 0))
    (t : d0 + d1 + d2 + d3 + d4 + d5 + u = 0) : d0 = 0 ∨ u = 0 := by
  rcases g with g|⟨g,g'⟩
  · left; linarith
  · right; linarith

end

end TLS09.J15
