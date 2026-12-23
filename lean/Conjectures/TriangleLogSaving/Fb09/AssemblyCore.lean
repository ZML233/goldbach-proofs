import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

section FrozenBridge

theorem fb09_of_eventually_good (c : ℝ) (hc : 0 < c)
    (hEv : ∀ᶠ k : ℕ in Filter.atTop,
      ∃ Q ∈ (J k).powerset,
        (∀ d ∈ Finset.Icc 1 (w k), ∀ a < d,
          ∀ l t : ℝ, lo k ≤ l → l ≤ t → t ≤ hi k → ∀ e f : Bool,
            |((intervalFilter Q d a l t e f).card : ℝ) - mainTerm d a l t| ≤
              Real.sqrt (X k) * (L k) ^ 2) ∧
        ∀ h ∈ Finset.range (H k + 1),
          let n := center k h
          let S := Q ∩ win n
          c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧
            (if h = 0 then gap n S ≤ -(c * scale n) else c * scale n ≤ gap n S)) :
    (open scoped Classical in
    let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
    let rough := fun n x : ℕ =>
     ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
    let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
     Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
    let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
    let r := fun n S => ((keep n S).card:ℝ)
    let hits := fun n S => (keep n S).filter (hit n)
    let margin := fun n S => r n S - 4*((hits n S).card:ℝ)
    let gap := fun n S =>
     let a := ((hits n S).card:ℝ)
     let d := (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
     r n S + 30*a - 10*d
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
     let X : ℕ := 2^k
     let L := Real.log X
     let H := ⌈L^2⌉₊
     let lo := (X:ℝ)/2
     let hi := 3*((X:ℝ)+2*H)/4
     let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
     ∃ Q ∈ J.powerset,
      (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
       ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
        let V := Q.filter fun q => q % d = a ∧
         (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
        let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
        |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
      ∀ h ∈ Finset.range (H+1),
       let n := X+2*h
       let S := Q ∩ win n
       c*scale n ≤ r n S ∧ c*scale n ≤ margin n S ∧
        (if h = 0 then gap n S ≤ -(c*scale n) else c*scale n ≤ gap n S)) := by
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨K, hK⟩ := hEv
  refine ⟨c, hc, fun b => ?_⟩
  let k : ℕ := max (max b 11) K
  have hbk : b ≤ k := le_trans (le_max_left b 11) (le_max_left _ K)
  have h11k : 11 ≤ k := le_trans (le_max_right b 11) (le_max_left _ K)
  have hKk : K ≤ k := le_max_right _ K
  obtain ⟨Q, hQJ, hDisc, hCenters⟩ := hK k hKk
  refine ⟨k, hbk, h11k, Q, ?_, ?_, ?_⟩
  · simpa [Fb09.J, Fb09.X, Fb09.L, Fb09.H, Fb09.lo, Fb09.hi] using hQJ
  · intro d hd a ha l t hlo hlt hhi e f
    have hD := hDisc d hd a ha l t hlo hlt hhi e f
    simpa [Fb09.intervalFilter, Fb09.mainTerm, Fb09.w, Fb09.X, Fb09.L, Fb09.lo, Fb09.hi] using hD
  · intro h hh
    let n : ℕ := 2 ^ k + 2 * h
    have hn : Fb09.center k h = n := rfl
    let S : Finset ℕ := Q ∩ Fb09.win n
    have hwin : (Finset.range n).filter (fun q => n < 2 * q ∧ 4 * q ≤ 3 * n) = Fb09.win n := by
      ext q; simp [Fb09.win]
    have hkeep : S.filter (fun q =>
        ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ n - q) = Fb09.keep n S := by
      ext q; simp [Fb09.keep, Fb09.rough]
    have hhits : (Fb09.keep n S).filter (fun q =>
        ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ p ^ 5 ≤ n ^ 2 ∧ p ∣ n - q) =
        Fb09.hits n S := by
      ext q; simp [Fb09.hits, Fb09.hit]
    have hC := hCenters h hh
    dsimp only [Fb09.r, Fb09.margin, Fb09.gap, Fb09.scale] at hC ⊢
    rw [hn] at hC
    rw [hwin, hkeep, hhits]
    exact hC

end FrozenBridge

section DeterministicCenterBridge

lemma disjoint_Z0_of_pPrime_ne_zero {k : ℕ} {Q : Finset ℕ}
    (hp : ∀ q ∈ Q, pPrime k q ≠ 0) : Disjoint Q (Z0 k) := by
  rw [Finset.disjoint_left]
  intro q hqQ hqZ
  exact hp q hqQ (by simp [pPrime, hqZ])

lemma keep_center_zero_eq_inter_B0 {k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k)) :
    keep (X k) (Q ∩ win (X k)) = Q ∩ B0 k := by
  ext q
  simp only [keep, B0, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨⟨hqQ, hqWin⟩, hqRough⟩
    refine ⟨hqQ, hQ hqQ, hqWin, hqRough, ?_, ?_⟩
    · intro hPrime
      have hqZ : q ∈ Z0 k := by
        simp only [Z0, Finset.mem_filter]
        exact ⟨hQ hqQ, hqWin, hqRough, Or.inl hPrime⟩
      exact Finset.disjoint_left.mp hDisj hqQ hqZ
    · intro hHit
      have hqZ : q ∈ Z0 k := by
        simp only [Z0, Finset.mem_filter]
        exact ⟨hQ hqQ, hqWin, hqRough, Or.inr hHit⟩
      exact Finset.disjoint_left.mp hDisj hqQ hqZ
  · rintro ⟨hqQ, _, hqWin, hqRough, _, _⟩
    exact ⟨⟨hqQ, hqWin⟩, hqRough⟩

lemma hits_center_zero_eq_empty {k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k)) :
    hits (X k) (Q ∩ win (X k)) = ∅ := by
  rw [hits, keep_center_zero_eq_inter_B0 hQ hDisj]
  ext q
  simp only [B0, Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, _, _, _, _, hNotHit⟩, hHit⟩
  exact hNotHit hHit

lemma r_center_zero_eq_card_B0 {k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k)) :
    r (X k) (Q ∩ win (X k)) = ((Q ∩ B0 k).card : ℝ) := by
  rw [r, keep_center_zero_eq_inter_B0 hQ hDisj]

lemma margin_center_zero_eq_card_B0 {k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k)) :
    margin (X k) (Q ∩ win (X k)) = ((Q ∩ B0 k).card : ℝ) := by
  rw [margin, r_center_zero_eq_card_B0 hQ hDisj, hits_center_zero_eq_empty hQ hDisj]
  simp

lemma gap_center_zero_eq_neg_nine_card_B0 {k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k)) :
    gap (X k) (Q ∩ win (X k)) = -9 * ((Q ∩ B0 k).card : ℝ) := by
  have hcomp :
      (keep (X k) (Q ∩ win (X k))).filter (fun q => ¬ Nat.Prime (X k - q)) = Q ∩ B0 k := by
    rw [keep_center_zero_eq_inter_B0 hQ hDisj]
    ext q
    simp only [B0, Finset.mem_filter, Finset.mem_inter]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, h.2.2.2.2.1⟩
  rw [gap, r_center_zero_eq_card_B0 hQ hDisj, hits_center_zero_eq_empty hQ hDisj, hcomp]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  ring

lemma center_zero_good_of_B0_lower {k : ℕ} {c : ℝ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hDisj : Disjoint Q (Z0 k))
    (hB0 : c * scale (X k) ≤ ((Q ∩ B0 k).card : ℝ)) :
    let n := center k 0
    let S := Q ∩ win n
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ gap n S ≤ -(c * scale n) := by
  have hcn : center k 0 = X k := by simp [center]
  have hnn : (0 : ℝ) ≤ ((Q ∩ B0 k).card : ℝ) := Nat.cast_nonneg _
  dsimp only
  rw [hcn, r_center_zero_eq_card_B0 hQ hDisj, margin_center_zero_eq_card_B0 hQ hDisj,
    gap_center_zero_eq_neg_nine_card_B0 hQ hDisj]
  exact ⟨hB0, hB0, by linarith only [hB0, hnn]⟩

lemma r_eq_prime_add_comp (n : ℕ) (S : Finset ℕ) :
    r n S =
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ) := by
  have hDisj :
      Disjoint ((keep n S).filter fun q => Nat.Prime (n - q))
        ((keep n S).filter fun q => ¬ Nat.Prime (n - q)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hUnion :
      ((keep n S).filter fun q => Nat.Prime (n - q)) ∪
        ((keep n S).filter fun q => ¬ Nat.Prime (n - q)) = keep n S := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [r, ← Nat.cast_add, ← Finset.card_union_of_disjoint hDisj, hUnion]

lemma margin_eq_prime_add_comp_sub_four_hits (n : ℕ) (S : Finset ℕ) :
    margin n S =
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ) -
      4 * ((hits n S).card : ℝ) := by
  rw [margin, r_eq_prime_add_comp]

lemma gap_eq_prime_add_thirty_hits_sub_nine_comp (n : ℕ) (S : Finset ℕ) :
    gap n S =
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      30 * ((hits n S).card : ℝ) -
      9 * (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ) := by
  rw [gap, r_eq_prime_add_comp]
  ring

lemma pos_center_good_of_PAD {c : ℝ} {n : ℕ} {S : Finset ℕ}
    (hr : c * scale n ≤
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ))
    (hm : c * scale n ≤
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ) -
      4 * ((hits n S).card : ℝ))
    (hg : c * scale n ≤
      (((keep n S).filter fun q => Nat.Prime (n - q)).card : ℝ) +
      30 * ((hits n S).card : ℝ) -
      9 * (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ)) :
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S := by
  rw [r_eq_prime_add_comp, margin_eq_prime_add_comp_sub_four_hits,
    gap_eq_prime_add_thirty_hits_sub_nine_comp]
  exact ⟨hr, hm, hg⟩

theorem forall_centers_good_of_zero_and_pos {k : ℕ} {c : ℝ} {Q : Finset ℕ}
    (h0 : let n := center k 0; let S := Q ∩ win n;
      c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ gap n S ≤ -(c * scale n))
    (hpos : ∀ h ∈ Finset.Icc 1 (H k),
      let n := center k h; let S := Q ∩ win n;
      c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S) :
    ∀ h ∈ Finset.range (H k + 1),
      let n := center k h
      let S := Q ∩ win n
      c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧
        (if h = 0 then gap n S ≤ -(c * scale n) else c * scale n ≤ gap n S) := by
  intro h hh
  rw [Finset.mem_range] at hh
  by_cases hz : h = 0
  · subst hz
    simpa only [ite_true] using h0
  · have hIcc : h ∈ Finset.Icc 1 (H k) := by
      rw [Finset.mem_Icc]
      omega
    simpa only [hz, ite_false] using hpos h hIcc

end DeterministicCenterBridge

section EventIndexPacking

abbrev EventIdx : Type := (ℕ × ℕ × ℕ) ⊕ (Unit ⊕ (ℕ × Fin 3))

def discIdx (d a m : ℕ) : EventIdx := Sum.inl (d, a, m)

def zeroCenterIdx : EventIdx := Sum.inr (Sum.inl ())

def posCenterIdx (h : ℕ) (j : Fin 3) : EventIdx := Sum.inr (Sum.inr (h, j))

def discTriples (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 (w k) ×ˢ (Finset.range (w k) ×ˢ Finset.range (numBlks k + 1))).filter
    fun t => t.2.1 < t.1

def posCenterPairs (k : ℕ) : Finset (ℕ × Fin 3) :=
  Finset.Icc 1 (H k) ×ˢ (Finset.univ : Finset (Fin 3))

def discEventIndices (k : ℕ) : Finset EventIdx :=
  (discTriples k).image Sum.inl

def zeroCenterEventIndices : Finset EventIdx :=
  {zeroCenterIdx}

def posCenterEventIndices (k : ℕ) : Finset EventIdx :=
  (posCenterPairs k).image (fun p => Sum.inr (Sum.inr p))

def eventIndexSet (k : ℕ) : Finset EventIdx :=
  discEventIndices k ∪ (zeroCenterEventIndices ∪ posCenterEventIndices k)

lemma mem_discTriples {k d a m : ℕ} :
    (d, a, m) ∈ discTriples k ↔
      d ∈ Finset.Icc 1 (w k) ∧ a < d ∧ m ∈ Finset.range (numBlks k + 1) := by
  simp only [discTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1, hdw⟩, _, hm⟩, had⟩
    exact ⟨⟨hd1, hdw⟩, had, hm⟩
  · rintro ⟨⟨hd1, hdw⟩, had, hm⟩
    exact ⟨⟨⟨hd1, hdw⟩, lt_of_lt_of_le had hdw, hm⟩, had⟩

lemma card_discTriples_le (k : ℕ) :
    (discTriples k).card ≤ (w k) ^ 2 * (numBlks k + 1) := by
  calc
    (discTriples k).card
        ≤ (Finset.Icc 1 (w k) ×ˢ (Finset.range (w k) ×ˢ Finset.range (numBlks k + 1))).card :=
      Finset.card_filter_le _ _
    _ = (Finset.Icc 1 (w k)).card *
          ((Finset.range (w k)).card * (Finset.range (numBlks k + 1)).card) := by
      simp only [Finset.card_product]
    _ = w k * (w k * (numBlks k + 1)) := by
      simp only [Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
    _ = (w k) ^ 2 * (numBlks k + 1) := by ring

lemma mem_posCenterPairs {k h : ℕ} {j : Fin 3} :
    (h, j) ∈ posCenterPairs k ↔ h ∈ Finset.Icc 1 (H k) := by
  simp only [posCenterPairs, Finset.mem_product, Finset.mem_univ, and_true]

lemma card_posCenterPairs (k : ℕ) :
    (posCenterPairs k).card = 3 * H k := by
  simp only [posCenterPairs, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
    Finset.card_univ, Fintype.card_fin]
  ring

private lemma disjoint_disc_rest (k : ℕ) :
    Disjoint (discEventIndices k) (zeroCenterEventIndices ∪ posCenterEventIndices k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rcases Finset.mem_image.mp hi1 with ⟨t, _, rfl⟩
  simp only [zeroCenterEventIndices, posCenterEventIndices, zeroCenterIdx,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hi2
  rcases hi2 with h | ⟨_, _, h⟩ <;> cases h

private lemma disjoint_zero_pos (k : ℕ) :
    Disjoint zeroCenterEventIndices (posCenterEventIndices k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [zeroCenterEventIndices, zeroCenterIdx, Finset.mem_singleton] at hi1
  subst hi1
  rcases Finset.mem_image.mp hi2 with ⟨_, _, h⟩
  cases h

lemma mem_eventIndexSet_discIdx {k d a m : ℕ} :
    discIdx d a m ∈ eventIndexSet k ↔
      d ∈ Finset.Icc 1 (w k) ∧ a < d ∧ m ∈ Finset.range (numBlks k + 1) := by
  simp only [eventIndexSet, discEventIndices, zeroCenterEventIndices, posCenterEventIndices,
    discIdx, zeroCenterIdx, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro (⟨t, ht, hEq⟩ | hEq | ⟨p, _, hEq⟩)
    · cases hEq
      exact mem_discTriples.mp ht
    · cases hEq
    · cases hEq
  · intro h
    exact Or.inl ⟨(d, a, m), mem_discTriples.mpr h, rfl⟩

lemma zeroCenterIdx_mem_eventIndexSet (k : ℕ) :
    zeroCenterIdx ∈ eventIndexSet k := by
  simp only [eventIndexSet, zeroCenterEventIndices, Finset.mem_union, Finset.mem_singleton]
  exact Or.inr (Or.inl trivial)

lemma mem_eventIndexSet_posCenterIdx {k h : ℕ} {j : Fin 3} :
    posCenterIdx h j ∈ eventIndexSet k ↔ h ∈ Finset.Icc 1 (H k) := by
  simp only [eventIndexSet, discEventIndices, zeroCenterEventIndices, posCenterEventIndices,
    posCenterIdx, zeroCenterIdx, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro (⟨_, _, hEq⟩ | hEq | ⟨p, hp, hEq⟩)
    · cases hEq
    · cases hEq
    · cases hEq
      exact mem_posCenterPairs.mp hp
  · intro hh
    exact Or.inr (Or.inr ⟨(h, j), mem_posCenterPairs.mpr hh, rfl⟩)

lemma card_eventIndexSet_le (k : ℕ) :
    (eventIndexSet k).card ≤ (w k) ^ 2 * (numBlks k + 1) + 1 + 3 * H k := by
  have h1 : (eventIndexSet k).card =
      (discEventIndices k).card + (zeroCenterEventIndices.card + (posCenterEventIndices k).card) := by
    rw [eventIndexSet, Finset.card_union_of_disjoint (disjoint_disc_rest k),
      Finset.card_union_of_disjoint (disjoint_zero_pos k)]
  have hD : (discEventIndices k).card = (discTriples k).card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact Sum.inl.inj h
  have hZ : zeroCenterEventIndices.card = 1 := Finset.card_singleton _
  have hP : (posCenterEventIndices k).card = (posCenterPairs k).card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact Sum.inr.inj (Sum.inr.inj h)
  rw [h1, hD, hZ, hP, card_posCenterPairs]
  have hle := card_discTriples_le k
  omega

theorem sum_eventIndexSet (k : ℕ) (f : EventIdx → ℝ) :
    ∑ i ∈ eventIndexSet k, f i =
      (∑ t ∈ discTriples k, f (discIdx t.1 t.2.1 t.2.2)) +
      f zeroCenterIdx +
      (∑ p ∈ posCenterPairs k, f (posCenterIdx p.1 p.2)) := by
  rw [eventIndexSet, Finset.sum_union (disjoint_disc_rest k),
    Finset.sum_union (disjoint_zero_pos k)]
  have hD : ∑ i ∈ discEventIndices k, f i =
      ∑ t ∈ discTriples k, f (discIdx t.1 t.2.1 t.2.2) := by
    rw [discEventIndices, Finset.sum_image]
    · rfl
    · intro x _ y _ h
      exact Sum.inl.inj h
  have hZ : ∑ i ∈ zeroCenterEventIndices, f i = f zeroCenterIdx := by
    rw [zeroCenterEventIndices, Finset.sum_singleton]
  have hP : ∑ i ∈ posCenterEventIndices k, f i =
      ∑ p ∈ posCenterPairs k, f (posCenterIdx p.1 p.2) := by
    rw [posCenterEventIndices, Finset.sum_image]
    · rfl
    · intro x _ y _ h
      exact Sum.inr.inj (Sum.inr.inj h)
  rw [hD, hZ, hP, add_assoc]

theorem sum_posCenterPairs_eq (k : ℕ) (f : EventIdx → ℝ) :
    ∑ p ∈ posCenterPairs k, f (posCenterIdx p.1 p.2) =
      (∑ h ∈ Finset.Icc 1 (H k), f (posCenterIdx h 0)) +
      (∑ h ∈ Finset.Icc 1 (H k), f (posCenterIdx h 1)) +
      (∑ h ∈ Finset.Icc 1 (H k), f (posCenterIdx h 2)) := by
  rw [posCenterPairs, Finset.sum_product]
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib]

def packBadEvents
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop) :
    EventIdx → Finset ℕ → Prop
  | Sum.inl (d, a, m), Q => badDisc d a m Q
  | Sum.inr (Sum.inl ()), Q => badZero Q
  | Sum.inr (Sum.inr (h, ⟨0, _⟩)), Q => badP h Q
  | Sum.inr (Sum.inr (h, ⟨1, _⟩)), Q => badA h Q
  | Sum.inr (Sum.inr (h, ⟨2, _⟩)), Q => badD h Q

@[simp]
lemma packBadEvents_discIdx
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (d a m : ℕ) (Q : Finset ℕ) :
    packBadEvents badDisc badZero badP badA badD (discIdx d a m) Q = badDisc d a m Q := rfl

@[simp]
lemma packBadEvents_zeroCenterIdx
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (Q : Finset ℕ) :
    packBadEvents badDisc badZero badP badA badD zeroCenterIdx Q = badZero Q := rfl

@[simp]
lemma packBadEvents_posCenterIdx_zero
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (h : ℕ) (Q : Finset ℕ) :
    packBadEvents badDisc badZero badP badA badD (posCenterIdx h 0) Q = badP h Q := rfl

@[simp]
lemma packBadEvents_posCenterIdx_one
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (h : ℕ) (Q : Finset ℕ) :
    packBadEvents badDisc badZero badP badA badD (posCenterIdx h 1) Q = badA h Q := rfl

@[simp]
lemma packBadEvents_posCenterIdx_two
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (h : ℕ) (Q : Finset ℕ) :
    packBadEvents badDisc badZero badP badA badD (posCenterIdx h 2) Q = badD h Q := rfl

theorem forall_not_packBadEvents_iff (k : ℕ)
    (badDisc : ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (badZero : Finset ℕ → Prop)
    (badP badA badD : ℕ → Finset ℕ → Prop)
    (Q : Finset ℕ) :
    (∀ i ∈ eventIndexSet k, ¬ packBadEvents badDisc badZero badP badA badD i Q) ↔
      (∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1), ¬ badDisc d a m Q) ∧
      (¬ badZero Q) ∧
      (∀ h ∈ Finset.Icc 1 (H k), ¬ badP h Q ∧ ¬ badA h Q ∧ ¬ badD h Q) := by
  constructor
  · intro hAll
    refine ⟨?_, ?_, ?_⟩
    · intro d hd a ha m hm
      exact hAll (discIdx d a m) (mem_eventIndexSet_discIdx.mpr ⟨hd, ha, hm⟩)
    · exact hAll zeroCenterIdx (zeroCenterIdx_mem_eventIndexSet k)
    · intro h hh
      exact ⟨hAll (posCenterIdx h 0) (mem_eventIndexSet_posCenterIdx.mpr hh),
        hAll (posCenterIdx h 1) (mem_eventIndexSet_posCenterIdx.mpr hh),
        hAll (posCenterIdx h 2) (mem_eventIndexSet_posCenterIdx.mpr hh)⟩
  · rintro ⟨hD, hZ, hP⟩ i hi
    rcases i with ⟨d, a, m⟩ | (⟨⟩ | ⟨h, j⟩)
    · rcases mem_eventIndexSet_discIdx.mp hi with ⟨hd, ha, hm⟩
      exact hD d hd a ha m hm
    · exact hZ
    · have hh : h ∈ Finset.Icc 1 (H k) := mem_eventIndexSet_posCenterIdx.mp hi
      fin_cases j
      · exact (hP h hh).1
      · exact (hP h hh).2.1
      · exact (hP h hh).2.2

end EventIndexPacking

section SumBadWeightBounds

theorem sum_badWeight_le (k : ℕ) (badWeight : EventIdx → ℝ)
    (pDisc pZero pPos : ℝ) (hpDisc : 0 ≤ pDisc)
    (hDisc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
      badWeight (discIdx d a m) ≤ pDisc)
    (hZero : badWeight zeroCenterIdx ≤ pZero)
    (hPos : ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
      badWeight (posCenterIdx h j) ≤ pPos) :
    ∑ i ∈ eventIndexSet k, badWeight i ≤
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc + pZero + (3 * (H k : ℝ)) * pPos := by
  rw [sum_eventIndexSet]
  have h1 : ∑ t ∈ discTriples k, badWeight (discIdx t.1 t.2.1 t.2.2) ≤
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc := by
    calc
      ∑ t ∈ discTriples k, badWeight (discIdx t.1 t.2.1 t.2.2)
          ≤ ∑ _t ∈ discTriples k, pDisc := by
        apply Finset.sum_le_sum
        intro t ht
        rcases mem_discTriples.mp ht with ⟨hd, ha, hm⟩
        exact hDisc t.1 hd t.2.1 ha t.2.2 hm
      _ = ((discTriples k).card : ℝ) * pDisc := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((w k) ^ 2 * (numBlks k + 1) : ℕ) : ℝ) * pDisc := by
        gcongr
        exact_mod_cast card_discTriples_le k
      _ = ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc := by
        push_cast
        ring
  have h3 : ∑ p ∈ posCenterPairs k, badWeight (posCenterIdx p.1 p.2) ≤
      (3 * (H k : ℝ)) * pPos := by
    calc
      ∑ p ∈ posCenterPairs k, badWeight (posCenterIdx p.1 p.2)
          ≤ ∑ _p ∈ posCenterPairs k, pPos := by
        apply Finset.sum_le_sum
        intro p hp
        exact hPos p.1 (mem_posCenterPairs.mp hp) p.2
      _ = ((posCenterPairs k).card : ℝ) * pPos := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (3 * (H k : ℝ)) * pPos := by
        rw [card_posCenterPairs]
        push_cast
        ring
  linarith only [h1, hZero, h3]

theorem sum_badWeight_le_sep (k : ℕ) (badWeight : EventIdx → ℝ)
    (pDisc pZero pP pA pD : ℝ) (hpDisc : 0 ≤ pDisc)
    (hDisc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
      badWeight (discIdx d a m) ≤ pDisc)
    (hZero : badWeight zeroCenterIdx ≤ pZero)
    (hP : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 0) ≤ pP)
    (hA : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 1) ≤ pA)
    (hD : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 2) ≤ pD) :
    ∑ i ∈ eventIndexSet k, badWeight i ≤
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc + pZero +
        (H k : ℝ) * (pP + pA + pD) := by
  rw [sum_eventIndexSet, sum_posCenterPairs_eq]
  have h1 : ∑ t ∈ discTriples k, badWeight (discIdx t.1 t.2.1 t.2.2) ≤
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc := by
    calc
      ∑ t ∈ discTriples k, badWeight (discIdx t.1 t.2.1 t.2.2)
          ≤ ∑ _t ∈ discTriples k, pDisc := by
        apply Finset.sum_le_sum
        intro t ht
        rcases mem_discTriples.mp ht with ⟨hd, ha, hm⟩
        exact hDisc t.1 hd t.2.1 ha t.2.2 hm
      _ = ((discTriples k).card : ℝ) * pDisc := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((w k) ^ 2 * (numBlks k + 1) : ℕ) : ℝ) * pDisc := by
        gcongr
        exact_mod_cast card_discTriples_le k
      _ = ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc := by
        push_cast
        ring
  have hP' : ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 0) ≤ (H k : ℝ) * pP := by
    calc
      ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 0)
          ≤ ∑ _h ∈ Finset.Icc 1 (H k), pP := Finset.sum_le_sum hP
      _ = (H k : ℝ) * pP := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hA' : ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 1) ≤ (H k : ℝ) * pA := by
    calc
      ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 1)
          ≤ ∑ _h ∈ Finset.Icc 1 (H k), pA := Finset.sum_le_sum hA
      _ = (H k : ℝ) * pA := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hD' : ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 2) ≤ (H k : ℝ) * pD := by
    calc
      ∑ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 2)
          ≤ ∑ _h ∈ Finset.Icc 1 (H k), pD := Finset.sum_le_sum hD
      _ = (H k : ℝ) * pD := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  linarith only [h1, hZero, hP', hA', hD']

theorem sum_badWeight_lt_one (k : ℕ) (badWeight : EventIdx → ℝ)
    (pDisc pZero pPos : ℝ) (hpDisc : 0 ≤ pDisc)
    (hDisc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
      badWeight (discIdx d a m) ≤ pDisc)
    (hZero : badWeight zeroCenterIdx ≤ pZero)
    (hPos : ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
      badWeight (posCenterIdx h j) ≤ pPos)
    (hSum : ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc + pZero + (3 * (H k : ℝ)) * pPos < 1) :
    ∑ i ∈ eventIndexSet k, badWeight i < 1 :=
  lt_of_le_of_lt (sum_badWeight_le k badWeight pDisc pZero pPos hpDisc hDisc hZero hPos) hSum

theorem sum_badWeight_lt_one_sep (k : ℕ) (badWeight : EventIdx → ℝ)
    (pDisc pZero pP pA pD : ℝ) (hpDisc : 0 ≤ pDisc)
    (hDisc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
      badWeight (discIdx d a m) ≤ pDisc)
    (hZero : badWeight zeroCenterIdx ≤ pZero)
    (hP : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 0) ≤ pP)
    (hA : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 1) ≤ pA)
    (hD : ∀ h ∈ Finset.Icc 1 (H k), badWeight (posCenterIdx h 2) ≤ pD)
    (hSum : ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc + pZero +
      (H k : ℝ) * (pP + pA + pD) < 1) :
    ∑ i ∈ eventIndexSet k, badWeight i < 1 :=
  lt_of_le_of_lt (sum_badWeight_le_sep k badWeight pDisc pZero pP pA pD hpDisc hDisc hZero hP hA hD) hSum

theorem sum_badWeight_lt_one_of_thirds (k : ℕ) (badWeight : EventIdx → ℝ)
    (pDisc pZero pPos : ℝ) (hpDisc : 0 ≤ pDisc)
    (hDisc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
      badWeight (discIdx d a m) ≤ pDisc)
    (hZero : badWeight zeroCenterIdx ≤ pZero)
    (hPos : ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
      badWeight (posCenterIdx h j) ≤ pPos)
    (hDiscTot : ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * pDisc < 1 / 3)
    (hZeroTot : pZero < 1 / 3)
    (hPosTot : (3 * (H k : ℝ)) * pPos < 1 / 3) :
    ∑ i ∈ eventIndexSet k, badWeight i < 1 :=
  sum_badWeight_lt_one k badWeight pDisc pZero pPos hpDisc hDisc hZero hPos
    (by linarith only [hDiscTot, hZeroTot, hPosTot])

end SumBadWeightBounds

section AsymptoticUnionBound

private lemma L_eq_mul_log_two (k : ℕ) : L k = (k : ℝ) * Real.log 2 := by
  simp only [L, X, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma tendsto_L_atTop : Filter.Tendsto L Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hEq : L = fun k : ℕ => (k : ℝ) * Real.log 2 := funext L_eq_mul_log_two
  rw [hEq]
  exact Filter.Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop

private lemma exp_L_eq_X (k : ℕ) : Real.exp (L k) = (X k : ℝ) := by
  have hXpos : (0 : ℝ) < (X k : ℝ) := by
    simp only [X]
    positivity
  exact Real.exp_log hXpos

private lemma H_cast_le (k : ℕ) : (H k : ℝ) ≤ (L k) ^ 2 + 1 :=
  le_of_lt (Nat.ceil_lt_add_one (sq_nonneg (L k)))

private lemma w_cast_le_L {k : ℕ} (hL : 1 ≤ L k) : (w k : ℝ) ≤ L k := by
  have hlog_nn : 0 ≤ Real.log (L k) := Real.log_nonneg hL
  have h1 : (w k : ℝ) ≤ Real.log (L k) := Nat.floor_le hlog_nn
  have h2 : Real.log (L k) ≤ L k - 1 := Real.log_le_sub_one_of_pos (by linarith only [hL])
  linarith only [h1, h2]

private lemma sq_le_sixteen_exp_half {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 ≤ 16 * Real.exp (y / 2) := by
  have h1 : y / 4 ≤ Real.exp (y / 4) := by
    have := Real.add_one_le_exp (y / 4)
    linarith only [this]
  have h2 : (y / 4) ^ 2 ≤ (Real.exp (y / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hy]) h1 2
  have h3 : (Real.exp (y / 4)) ^ 2 = Real.exp (y / 2) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [h3] at h2
  linarith only [h2]

private lemma six_H_le_X_of_L_ge {k : ℕ} (hL : 204 ≤ L k) :
    6 * (H k : ℝ) ≤ (X k : ℝ) := by
  have hy0 : 0 ≤ L k := by linarith only [hL]
  have hH : (H k : ℝ) ≤ (L k) ^ 2 + 1 := H_cast_le k
  have hsq : (L k) ^ 2 ≤ 16 * Real.exp (L k / 2) := sq_le_sixteen_exp_half hy0
  have hone : (1 : ℝ) ≤ Real.exp (L k / 2) := Real.one_le_exp (by linarith only [hy0])
  have hhalf : (102 : ℝ) ≤ Real.exp (L k / 2) := by
    have := Real.add_one_le_exp (L k / 2)
    linarith only [this, hL]
  have hexp_nn : 0 ≤ Real.exp (L k / 2) := le_of_lt (Real.exp_pos _)
  have hmul : 102 * Real.exp (L k / 2) ≤ Real.exp (L k / 2) * Real.exp (L k / 2) :=
    mul_le_mul_of_nonneg_right hhalf hexp_nn
  have hcombine : Real.exp (L k / 2) * Real.exp (L k / 2) = (X k : ℝ) := by
    rw [← Real.exp_add]
    have hEq : L k / 2 + L k / 2 = L k := by ring
    rw [hEq, exp_L_eq_X]
  linarith only [hH, hsq, hone, hmul, hcombine]

private lemma numBlks_add_one_le_exp_half {k : ℕ} (hL : 204 ≤ L k) :
    (numBlks k : ℝ) + 1 ≤ 4 * Real.exp (L k / 2) := by
  have h6H : 6 * (H k : ℝ) ≤ (X k : ℝ) := six_H_le_X_of_L_ge hL
  have hhi_le : hi k ≤ (X k : ℝ) := by
    simp only [hi]
    linarith only [h6H]
  have hqHi : qHi k ≤ X k := by
    rw [qHi]
    exact Nat.floor_le_of_le (by exact_mod_cast hhi_le)
  have hXpos : 1 ≤ X k := by
    simp only [X]
    exact Nat.one_le_pow k 2 (by omega)
  have hs_pos : 1 ≤ blkStep k := by
    rw [blkStep]
    exact Nat.sqrt_pos.mpr hXpos
  have hX_le : X k ≤ blkStep k * (blkStep k + 2) := by
    have hlt : X k < (blkStep k + 1) * (blkStep k + 1) := by
      simpa only [blkStep] using Nat.lt_succ_sqrt (X k)
    have hexp : (blkStep k + 1) * (blkStep k + 1) = blkStep k * (blkStep k + 2) + 1 := by ring
    omega
  have hnum_le : numBlks k ≤ blkStep k + 2 := by
    rw [numBlks]
    calc
      (qHi k - qLo k) / blkStep k ≤ qHi k / blkStep k := Nat.div_le_div_right (Nat.sub_le _ _)
      _ ≤ X k / blkStep k := Nat.div_le_div_right hqHi
      _ ≤ (blkStep k * (blkStep k + 2)) / blkStep k := Nat.div_le_div_right hX_le
      _ = blkStep k + 2 := Nat.mul_div_right (blkStep k + 2) hs_pos
  have hs_real : (blkStep k : ℝ) ≤ Real.exp (L k / 2) := by
    have hsq : (blkStep k : ℝ) ^ 2 ≤ (Real.exp (L k / 2)) ^ 2 := by
      have hnat : blkStep k * blkStep k ≤ X k := Nat.sqrt_le (X k)
      have hcast : (blkStep k : ℝ) ^ 2 ≤ (X k : ℝ) := by
        rw [sq]
        exact_mod_cast hnat
      have hexp2 : (Real.exp (L k / 2)) ^ 2 = (X k : ℝ) := by
        rw [sq, ← Real.exp_add]
        have hEq : L k / 2 + L k / 2 = L k := by ring
        rw [hEq, exp_L_eq_X]
      rw [hexp2]
      exact hcast
    nlinarith only [hsq, Real.exp_pos (L k / 2), (Nat.cast_nonneg (blkStep k) : (0 : ℝ) ≤ blkStep k)]
  have hone : (1 : ℝ) ≤ Real.exp (L k / 2) := Real.one_le_exp (by linarith only [hL])
  have hnum_cast : (numBlks k : ℝ) ≤ (blkStep k : ℝ) + 2 := by exact_mod_cast hnum_le
  linarith only [hnum_cast, hs_real, hone]

theorem eventually_disc_bad_sum_lt_third {cDisc : ℝ} (hcDisc : 0 < cDisc) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * (2 * Real.exp (-(cDisc * (L k) ^ 2))) < 1 / 3 := by
  have hEv : ∀ᶠ k : ℕ in Filter.atTop, max (max (204 : ℝ) 384) (2 / cDisc) ≤ L k :=
    tendsto_L_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hEv] with k hk
  have hL204 : 204 ≤ L k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hL384 : 384 ≤ L k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hLc : 2 / cDisc ≤ L k := le_trans (le_max_right _ _) hk
  have hL1 : 1 ≤ L k := by linarith only [hL204]
  have hy0 : 0 ≤ L k := by linarith only [hL204]
  have hw_le : (w k : ℝ) ^ 2 ≤ (L k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (w_cast_le_L hL1) 2
  have hsq : (L k) ^ 2 ≤ 16 * Real.exp (L k / 2) := sq_le_sixteen_exp_half hy0
  have hblk : (numBlks k : ℝ) + 1 ≤ 4 * Real.exp (L k / 2) := numBlks_add_one_le_exp_half hL204
  have hprod :
      (w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1) ≤ 64 * Real.exp (L k) := by
    have hmul :
        (w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1) ≤
          (16 * Real.exp (L k / 2)) * (4 * Real.exp (L k / 2)) :=
      mul_le_mul (le_trans hw_le hsq) hblk (by positivity) (by positivity)
    have hEq :
        (16 * Real.exp (L k / 2)) * (4 * Real.exp (L k / 2)) = 64 * Real.exp (L k) := by
      have hadd : Real.exp (L k / 2) * Real.exp (L k / 2) = Real.exp (L k) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith only [hadd]
    linarith only [hmul, hEq]
  have h2le : 2 ≤ cDisc * L k := by
    have := (div_le_iff₀ hcDisc).mp hLc
    linarith only [this]
  have hquad : 2 * L k ≤ cDisc * (L k) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2le hy0
    linarith only [this]
  have hexp_le : Real.exp (L k) * Real.exp (-(cDisc * (L k) ^ 2)) ≤ Real.exp (-(L k)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hquad]
  have h385 : (385 : ℝ) ≤ Real.exp (L k) := by
    have := Real.add_one_le_exp (L k)
    linarith only [this, hL384]
  have hinv : Real.exp (-(L k)) ≤ 1 / 385 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 385) h385
  have hstep1 :
      ((w k : ℝ) ^ 2 * ((numBlks k : ℝ) + 1)) * (2 * Real.exp (-(cDisc * (L k) ^ 2))) ≤
        128 * (Real.exp (L k) * Real.exp (-(cDisc * (L k) ^ 2))) := by
    have := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(cDisc * (L k) ^ 2)))
    linarith only [this]
  have hstep2 : 128 * (Real.exp (L k) * Real.exp (-(cDisc * (L k) ^ 2))) ≤ 128 * (1 / 385) := by
    linarith only [hexp_le, hinv]
  linarith only [hstep1, hstep2]

theorem eventually_zero_bad_lt_third {cZero : ℝ} (hcZero : 0 < cZero) :
    ∀ᶠ k : ℕ in Filter.atTop,
      2 * Real.exp (-(cZero * L k)) < 1 / 3 := by
  have hEv : ∀ᶠ k : ℕ in Filter.atTop, 6 / cZero ≤ L k :=
    tendsto_L_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hEv] with k hk
  have h6 : 6 ≤ cZero * L k := by
    have := (div_le_iff₀ hcZero).mp hk
    linarith only [this]
  have h7 : (7 : ℝ) ≤ Real.exp (cZero * L k) := by
    have := Real.add_one_le_exp (cZero * L k)
    linarith only [this, h6]
  have hinv : Real.exp (-(cZero * L k)) ≤ 1 / 7 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 7) h7
  linarith only [hinv]

theorem eventually_pos_bad_sum_lt_third {cPos : ℝ} (hcPos : 0 < cPos) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (3 * (H k : ℝ)) * (2 * Real.exp (-(cPos * L k))) < 1 / 3 := by
  let M : ℝ := 192 / cPos ^ 2
  have hMpos : 0 < M := by positivity
  have hEv : ∀ᶠ k : ℕ in Filter.atTop, max (1 : ℝ) (6 * M / cPos) ≤ L k :=
    tendsto_L_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hEv] with k hk
  have hL1 : 1 ≤ L k := le_trans (le_max_left _ _) hk
  have hLM : 6 * M / cPos ≤ L k := le_trans (le_max_right _ _) hk
  have hy0 : 0 ≤ L k := by linarith only [hL1]
  have hH : (H k : ℝ) ≤ 2 * (L k) ^ 2 := by
    have h1 : (H k : ℝ) ≤ (L k) ^ 2 + 1 := H_cast_le k
    have h2 : (1 : ℝ) ≤ (L k) ^ 2 := by nlinarith only [hL1]
    linarith only [h1, h2]
  have hq : cPos * L k / 4 ≤ Real.exp (cPos * L k / 4) := by
    have := Real.add_one_le_exp (cPos * L k / 4)
    linarith only [this]
  have hsq : (cPos * L k / 4) ^ 2 ≤ Real.exp (cPos * L k / 2) := by
    have hpow : (cPos * L k / 4) ^ 2 ≤ (Real.exp (cPos * L k / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hEq : (Real.exp (cPos * L k / 4)) ^ 2 = Real.exp (cPos * L k / 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rwa [hEq] at hpow
  have h12 : 12 * (L k) ^ 2 ≤ M * Real.exp (cPos * L k / 2) := by
    have hrewrite : 12 * (L k) ^ 2 = M * (cPos * L k / 4) ^ 2 := by
      dsimp only [M]
      field_simp
      ring
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hsq (le_of_lt hMpos)
  have h3M : 3 * M ≤ cPos * L k / 2 := by
    have h6M : 6 * M ≤ L k * cPos := (div_le_iff₀ hcPos).mp hLM
    linarith only [h6M]
  have hden : 3 * M + 1 ≤ Real.exp (cPos * L k / 2) := by
    have := Real.add_one_le_exp (cPos * L k / 2)
    linarith only [this, h3M]
  have hden_gt : 3 * M < Real.exp (cPos * L k / 2) := by linarith only [hden]
  have hstep1 :
      (3 * (H k : ℝ)) * (2 * Real.exp (-(cPos * L k))) ≤
        (12 * (L k) ^ 2) * Real.exp (-(cPos * L k)) := by
    have := mul_le_mul_of_nonneg_right hH (by positivity : (0 : ℝ) ≤ 6 * Real.exp (-(cPos * L k)))
    linarith only [this]
  have hstep2 :
      (12 * (L k) ^ 2) * Real.exp (-(cPos * L k)) ≤
        M * Real.exp (-(cPos * L k / 2)) := by
    have hmul := mul_le_mul_of_nonneg_right h12 (le_of_lt (Real.exp_pos (-(cPos * L k))))
    have hEq :
        M * Real.exp (cPos * L k / 2) * Real.exp (-(cPos * L k)) =
          M * Real.exp (-(cPos * L k / 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith only [hmul, hEq]
  have hstep3 : M * Real.exp (-(cPos * L k / 2)) < 1 / 3 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 3)]
    linarith only [hden_gt]
  linarith only [hstep1, hstep2, hstep3]

theorem eventually_sum_badWeight_lt_one_of_exp_bounds
    (badWeight : ℕ → EventIdx → ℝ)
    (cDisc cZero cPos : ℝ) (hcDisc : 0 < cDisc) (hcZero : 0 < cZero) (hcPos : 0 < cPos)
    (hDisc : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
        badWeight k (discIdx d a m) ≤ 2 * Real.exp (-(cDisc * (L k) ^ 2)))
    (hZero : ∀ᶠ k : ℕ in Filter.atTop,
      badWeight k zeroCenterIdx ≤ 2 * Real.exp (-(cZero * L k)))
    (hPos : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
        badWeight k (posCenterIdx h j) ≤ 2 * Real.exp (-(cPos * L k))) :
    ∀ᶠ k : ℕ in Filter.atTop, ∑ i ∈ eventIndexSet k, badWeight k i < 1 := by
  filter_upwards [hDisc, hZero, hPos,
    eventually_disc_bad_sum_lt_third hcDisc,
    eventually_zero_bad_lt_third hcZero,
    eventually_pos_bad_sum_lt_third hcPos] with k hkD hkZ hkP hTotD hTotZ hTotP
  exact sum_badWeight_lt_one_of_thirds k (badWeight k)
    (2 * Real.exp (-(cDisc * (L k) ^ 2)))
    (2 * Real.exp (-(cZero * L k)))
    (2 * Real.exp (-(cPos * L k)))
    (by positivity) hkD hkZ hkP hTotD hTotZ hTotP

theorem eventually_sum_badWeight_lt_one_of_L4_bounds
    (badWeight : ℕ → EventIdx → ℝ)
    (cDisc cZero cPos : ℝ) (hcDisc : 0 < cDisc) (hcZero : 0 < cZero) (hcPos : 0 < cPos)
    (hDisc : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
        badWeight k (discIdx d a m) ≤ 2 * Real.exp (-(cDisc * (L k) ^ 4)))
    (hZero : ∀ᶠ k : ℕ in Filter.atTop,
      badWeight k zeroCenterIdx ≤ 2 * Real.exp (-(cZero * (L k) ^ 2)))
    (hPos : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
        badWeight k (posCenterIdx h j) ≤ 2 * Real.exp (-(cPos * (L k) ^ 2))) :
    ∀ᶠ k : ℕ in Filter.atTop, ∑ i ∈ eventIndexSet k, badWeight k i < 1 := by
  have hL1 : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ L k :=
    tendsto_L_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hDisc2 : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, ∀ m ∈ Finset.range (numBlks k + 1),
        badWeight k (discIdx d a m) ≤ 2 * Real.exp (-(cDisc * (L k) ^ 2)) := by
    filter_upwards [hDisc, hL1] with k hkD h1 d hd a ha m hm
    have hpow : (L k) ^ 2 ≤ (L k) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ (L k) ^ 2 := by nlinarith only [h1]
      nlinarith only [hsq1]
    have hexp : Real.exp (-(cDisc * (L k) ^ 4)) ≤ Real.exp (-(cDisc * (L k) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hcDisc, hpow]
    linarith only [hkD d hd a ha m hm, hexp]
  have hZero1 : ∀ᶠ k : ℕ in Filter.atTop,
      badWeight k zeroCenterIdx ≤ 2 * Real.exp (-(cZero * L k)) := by
    filter_upwards [hZero, hL1] with k hkZ h1
    have hpow : L k ≤ (L k) ^ 2 := by nlinarith only [h1]
    have hexp : Real.exp (-(cZero * (L k) ^ 2)) ≤ Real.exp (-(cZero * L k)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hcZero, hpow]
    linarith only [hkZ, hexp]
  have hPos1 : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k), ∀ j : Fin 3,
        badWeight k (posCenterIdx h j) ≤ 2 * Real.exp (-(cPos * L k)) := by
    filter_upwards [hPos, hL1] with k hkP h1 h hh j
    have hpow : L k ≤ (L k) ^ 2 := by nlinarith only [h1]
    have hexp : Real.exp (-(cPos * (L k) ^ 2)) ≤ Real.exp (-(cPos * L k)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hcPos, hpow]
    linarith only [hkP h hh j, hexp]
  exact eventually_sum_badWeight_lt_one_of_exp_bounds badWeight cDisc cZero cPos
    hcDisc hcZero hcPos hDisc2 hZero1 hPos1

end AsymptoticUnionBound

end Fb09
