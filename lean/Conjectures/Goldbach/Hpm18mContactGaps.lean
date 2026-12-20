import Mathlib

open scoped BigOperators

namespace ContactGapsAux

lemma prod_nonneg_iff_even_neg (R : Finset ℤ) (f : ℤ → ℤ)
    (h : ∀ y ∈ R, f y ≠ 0) :
    0 ≤ ∏ y ∈ R, f y ↔ Even (R.filter (fun y => f y < 0)).card := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h' : ∀ y ∈ s, f y ≠ 0 := fun y hy => h y (Finset.mem_insert_of_mem hy)
    have ha0 : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hPne : ∏ y ∈ s, f y ≠ 0 := Finset.prod_ne_zero_iff.mpr h'
    rw [Finset.prod_insert ha, Finset.filter_insert]
    have ih' := ih h'
    by_cases hneg : f a < 0
    · have hcard : (insert a (s.filter (fun y => f y < 0))).card
          = (s.filter (fun y => f y < 0)).card + 1 :=
        Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)
      have hsign : 0 ≤ f a * (∏ y ∈ s, f y) ↔ ¬ 0 ≤ ∏ y ∈ s, f y := by
        constructor
        · intro hge hP
          have hPpos : 0 < ∏ y ∈ s, f y := lt_of_le_of_ne hP (Ne.symm hPne)
          have hlt : f a * (∏ y ∈ s, f y) < 0 := mul_neg_of_neg_of_pos hneg hPpos
          omega
        · intro hP
          have hPlt : ∏ y ∈ s, f y < 0 := lt_of_not_ge hP
          exact le_of_lt (mul_pos_of_neg_of_neg hneg hPlt)
      simp only [hneg, ite_true]
      rw [hcard, Nat.even_add_one, hsign, ih']
    · have hpos : 0 < f a := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm ha0)
      simp only [hneg, ite_false]
      rw [mul_nonneg_iff_of_pos_left hpos, ih']

lemma mul_sub_sub_neg_iff (x y t : ℤ) :
    (x - y) * (t - y) < 0 ↔ (x < y ∧ y < t) ∨ (t < y ∧ y < x) := by
  rw [mul_neg_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · rintro (h | h)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩

lemma between_comm (R : Finset ℤ) (x y : ℤ) :
    R.filter (fun r => (x < r ∧ r < y) ∨ (y < r ∧ r < x)) =
      R.filter (fun r => (y < r ∧ r < x) ∨ (x < r ∧ r < y)) := by
  ext r
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, h.symm⟩

lemma between_union (R : Finset ℤ) (x y z : ℤ) (hy : y ∉ R)
    (hxy : x < y) (hyz : y < z) :
    R.filter (fun r => (x < r ∧ r < z) ∨ (z < r ∧ r < x)) =
      R.filter (fun r => (x < r ∧ r < y) ∨ (y < r ∧ r < x)) ∪
        R.filter (fun r => (y < r ∧ r < z) ∨ (z < r ∧ r < y)) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hr, h | h⟩
    · have hne : r ≠ y := fun h' => hy (h' ▸ hr)
      rcases lt_or_gt_of_ne hne with hry | hyr
      · exact Or.inl ⟨hr, Or.inl ⟨by omega, by omega⟩⟩
      · exact Or.inr ⟨hr, Or.inl ⟨by omega, by omega⟩⟩
    · rcases h with ⟨h1, h2⟩
      omega
  · rintro (⟨hr, h | h⟩ | ⟨hr, h | h⟩)
    · exact ⟨hr, Or.inl ⟨by omega, by omega⟩⟩
    · rcases h with ⟨h1, h2⟩; omega
    · exact ⟨hr, Or.inl ⟨by omega, by omega⟩⟩
    · rcases h with ⟨h1, h2⟩; omega

lemma between_eq_interval (R : Finset ℤ) (a b : ℤ) (hab : a < b) :
    R.filter (fun r => (a < r ∧ r < b) ∨ (b < r ∧ r < a)) =
      R.filter (fun r => a < r ∧ r < b) := by
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, h | h⟩
    · exact ⟨hr, h⟩
    · rcases h with ⟨h1, h2⟩; omega
  · rintro ⟨hr, h⟩
    exact ⟨hr, Or.inl h⟩

lemma between_trans_left {x c t z : ℤ}
    (hc : (x < c ∧ c < t) ∨ (t < c ∧ c < x))
    (hz : (x < z ∧ z < c) ∨ (c < z ∧ z < x)) :
    (x < z ∧ z < t) ∨ (t < z ∧ z < x) := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · omega
  · omega
  · exact Or.inr ⟨by omega, by omega⟩

lemma between_trans_right {x c t z : ℤ}
    (hc : (x < c ∧ c < t) ∨ (t < c ∧ c < x))
    (hz : (c < z ∧ z < t) ∨ (t < z ∧ z < c)) :
    (x < z ∧ z < t) ∨ (t < z ∧ z < x) := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · omega
  · omega
  · exact Or.inr ⟨by omega, by omega⟩

end ContactGapsAux

open ContactGapsAux

theorem Conjectures.Goldbach.Hpm18mContactGaps : (by
  classical
  exact
    ∀ (S : Finset ℤ) (t : ℤ), t ∈ S →
    let P := fun (R : Finset ℤ) (x : ℤ) => ∏ y ∈ R, (x-y)

    ∀ R : Finset ℤ, R ⊆ S.erase t →
    ((∀ x ∈ S, 0 ≤ P R x * P R t) ↔
      (∀ a ∈ S \ R, ∀ b ∈ S \ R, a < b →
        (∀ c ∈ S \ R, ¬ (a < c ∧ c < b)) →
        Even (R.filter (fun y => a < y ∧ y < b)).card))) := by
  classical
  intro S t ht
  dsimp only
  intro R hR
  let P : ℤ → ℤ := fun x => ∏ y ∈ R, (x - y)
  let B : ℤ → ℤ → Finset ℤ := fun x y =>
    R.filter (fun r => (x < r ∧ r < y) ∨ (y < r ∧ r < x))
  let T : Finset ℤ := S \ R
  change (∀ x ∈ S, 0 ≤ P x * P t) ↔
    (∀ a ∈ T, ∀ b ∈ T, a < b →
      (∀ c ∈ T, ¬ (a < c ∧ c < b)) →
      Even (R.filter (fun y => a < y ∧ y < b)).card)
  have htR : t ∉ R := by
    intro h
    exact (Finset.mem_erase.mp (hR h)).1 rfl
  have hRS : R ⊆ S := by
    intro y hy
    exact (Finset.mem_erase.mp (hR hy)).2
  have htT : t ∈ T := Finset.mem_sdiff.mpr ⟨ht, htR⟩
  have hA : ∀ x ∈ S, x ∉ R → (0 ≤ P x * P t ↔ Even (B x t).card) := by
    intro x hx hxR
    have hx0 : ∀ y ∈ R, (x - y) * (t - y) ≠ 0 := by
      intro y hy
      have h1 : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hxR (h ▸ hy))
      have h2 : t - y ≠ 0 := sub_ne_zero.mpr (fun h => htR (h ▸ hy))
      exact mul_ne_zero h1 h2
    have h1 : P x * P t = ∏ y ∈ R, ((x - y) * (t - y)) := by
      dsimp [P]
      rw [← Finset.prod_mul_distrib]
    rw [h1, prod_nonneg_iff_even_neg R (fun y => (x - y) * (t - y)) hx0]
    have hfilter : R.filter (fun y => (x - y) * (t - y) < 0) = B x t := by
      dsimp [B]
      apply Finset.filter_congr
      intro y hy
      exact mul_sub_sub_neg_iff x y t
    rw [hfilter]
  have hL : (∀ x ∈ S, 0 ≤ P x * P t) ↔ (∀ x ∈ T, Even (B x t).card) := by
    constructor
    · intro h x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
      exact (hA x hxS hxR).mp (h x hxS)
    · intro h x hx
      by_cases hxR : x ∈ R
      · have hPx0 : P x = 0 := by
          dsimp [P]
          exact Finset.prod_eq_zero hxR (sub_self x)
        simp [hPx0]
      · exact (hA x hx hxR).mpr (h x (Finset.mem_sdiff.mpr ⟨hx, hxR⟩))
  have hpar : ∀ a b : ℤ, a < b → a ∉ R → b ∉ R →
      Even ((B a t).card + (B b t).card + (B a b).card) := by
    intro a b hab haR hbR
    rcases lt_trichotomy t a with hta | hta | hta
    · have h1 : B b t = B t b := by
        dsimp [B]
        exact (between_comm R t b).symm
      have h2 : B t b = B t a ∪ B a b := by
        dsimp [B]
        exact between_union R t a b haR hta hab
      have h3 : B t a = B a t := by
        dsimp [B]
        exact between_comm R t a
      have hdis : Disjoint (B a t) (B a b) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [B, Finset.mem_filter] at hr1 hr2
        rcases hr1 with ⟨_, h⟩
        rcases hr2 with ⟨_, h'⟩
        rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h' with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega
      have hcard : (B b t).card = (B a t).card + (B a b).card := by
        rw [h1, h2, h3, Finset.card_union_of_disjoint hdis]
      refine ⟨(B a t).card + (B a b).card, ?_⟩
      omega
    · have hempty : B a t = ∅ := by
        rw [hta]
        ext r
        simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hr h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hcomm : (B b t).card = (B a b).card := by
        rw [hta]
        congr 1
        dsimp [B]
        exact between_comm R b a
      rw [hempty]
      simp only [Finset.card_empty, zero_add]
      exact ⟨(B a b).card, by omega⟩
    · rcases lt_trichotomy t b with htb | htb | htb
      · have h2 : B a b = B a t ∪ B t b := by
          dsimp [B]
          exact between_union R a t b htR hta htb
        have h3 : B t b = B b t := by
          dsimp [B]
          exact between_comm R t b
        have hdis : Disjoint (B a t) (B b t) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [B, Finset.mem_filter] at hr1 hr2
          rcases hr1 with ⟨_, h⟩
          rcases hr2 with ⟨_, h'⟩
          rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h' with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega
        have hcard : (B a b).card = (B a t).card + (B b t).card := by
          rw [h2, h3, Finset.card_union_of_disjoint hdis]
        refine ⟨(B a b).card, ?_⟩
        omega
      · have hempty : B b t = ∅ := by
          rw [htb]
          ext r
          simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hr h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hcomm : (B a t).card = (B a b).card := by
          rw [htb]
        rw [hempty]
        simp only [Finset.card_empty, add_zero]
        exact ⟨(B a b).card, by omega⟩
      · have h2 : B a t = B a b ∪ B b t := by
          dsimp [B]
          exact between_union R a b t hbR hab htb
        have hdis : Disjoint (B a b) (B b t) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [B, Finset.mem_filter] at hr1 hr2
          rcases hr1 with ⟨_, h⟩
          rcases hr2 with ⟨_, h'⟩
          rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h' with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega
        have hcard : (B a t).card = (B a b).card + (B b t).card := by
          rw [h2, Finset.card_union_of_disjoint hdis]
        refine ⟨(B a t).card, ?_⟩
        omega
  have hB_even : (∀ x ∈ T, Even (B x t).card) ↔
      (∀ a ∈ T, ∀ b ∈ T, a < b →
        (∀ c ∈ T, ¬ (a < c ∧ c < b)) → Even (B a b).card) := by
    constructor
    · intro h a ha b hb hab hno
      have haR : a ∉ R := (Finset.mem_sdiff.mp ha).2
      have hbR : b ∉ R := (Finset.mem_sdiff.mp hb).2
      have hsum := hpar a b hab haR hbR
      obtain ⟨k, hk⟩ := hsum
      obtain ⟨i, hi⟩ := h a ha
      obtain ⟨j, hj⟩ := h b hb
      exact ⟨k - i - j, by omega⟩
    · intro hgap
      have main : ∀ m : ℕ, ∀ x y : ℤ, x ∈ T → y ∈ T →
          (T.filter (fun z => (x < z ∧ z < y) ∨ (y < z ∧ z < x))).card = m →
          Even (B x y).card := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro x y hx hy hm
          by_cases hxy : x = y
          · subst hxy
            have hempty : B x x = ∅ := by
              ext r
              simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hr h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            rw [hempty]
            simp
          · let I : Finset ℤ :=
              T.filter (fun z => (x < z ∧ z < y) ∨ (y < z ∧ z < x))
            have hIm : I.card = m := hm
            rcases Finset.eq_empty_or_nonempty I with hI | ⟨c, hcI⟩
            · have hno : ∀ c ∈ T, ¬ ((x < c ∧ c < y) ∨ (y < c ∧ c < x)) := by
                intro c hc h
                have hmem : c ∈ I := by
                  simp only [I, Finset.mem_filter]
                  exact ⟨hc, h⟩
                rw [hI] at hmem
                simp at hmem
              rcases lt_or_gt_of_ne hxy with hlt | hgt
              · exact hgap x hx y hy hlt (fun c hc hcb => hno c hc (Or.inl hcb))
              · have hrev := hgap y hy x hx hgt (fun c hc hcb => hno c hc (Or.inr hcb))
                have hcomm : B y x = B x y := by
                  dsimp [B]
                  exact between_comm R y x
                rwa [hcomm] at hrev
            · have hcT : c ∈ T := (Finset.mem_filter.mp hcI).1
              have hcBtw : (x < c ∧ c < y) ∨ (y < c ∧ c < x) := (Finset.mem_filter.mp hcI).2
              have hcR : c ∉ R := (Finset.mem_sdiff.mp hcT).2
              let I1 : Finset ℤ :=
                T.filter (fun z => (x < z ∧ z < c) ∨ (c < z ∧ z < x))
              let I2 : Finset ℤ :=
                T.filter (fun z => (c < z ∧ z < y) ∨ (y < z ∧ z < c))
              have hsub1 : I1 ⊆ I := by
                intro z hz
                simp only [I1, I, Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, between_trans_left hcBtw hz.2⟩
              have hsub2 : I2 ⊆ I := by
                intro z hz
                simp only [I2, I, Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, between_trans_right hcBtw hz.2⟩
              have hcnot1 : c ∉ I1 := by
                intro hc1
                simp only [I1, Finset.mem_filter] at hc1
                rcases hc1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              have hcnot2 : c ∉ I2 := by
                intro hc2
                simp only [I2, Finset.mem_filter] at hc2
                rcases hc2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              have hlt1 : I1.card < m := by
                have hss : I1 ⊂ I := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨hsub1, fun heq => hcnot1 (heq ▸ hcI)⟩
                have := Finset.card_lt_card hss
                omega
              have hlt2 : I2.card < m := by
                have hss : I2 ⊂ I := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨hsub2, fun heq => hcnot2 (heq ▸ hcI)⟩
                have := Finset.card_lt_card hss
                omega
              have h1 : Even (B x c).card := ih I1.card hlt1 x c hx hcT rfl
              have h2 : Even (B c y).card := ih I2.card hlt2 c y hcT hy rfl
              have hunion : B x y = B x c ∪ B c y := by
                rcases hcBtw with ⟨hxc, hcy⟩ | ⟨hyc, hcx⟩
                · exact between_union R x c y hcR hxc hcy
                · have h := between_union R y c x hcR hyc hcx
                  have h' : B y x = B y c ∪ B c x := h
                  have h1 : B x y = B y x := between_comm R x y
                  have h2 : B x c = B c x := between_comm R x c
                  have h3 : B c y = B y c := between_comm R c y
                  rw [h1, h', h2, h3]
                  exact Finset.union_comm _ _
              have hdis : Disjoint (B x c) (B c y) := by
                rw [Finset.disjoint_left]
                intro r hr1 hr2
                simp only [B, Finset.mem_filter] at hr1 hr2
                rcases hr1 with ⟨hr, h⟩
                rcases hr2 with ⟨_, h'⟩
                have hne : r ≠ c := fun h' => hcR (h' ▸ hr)
                rcases h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h' with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega
              rw [hunion, Finset.card_union_of_disjoint hdis]
              obtain ⟨k1, hk1⟩ := h1
              obtain ⟨k2, hk2⟩ := h2
              exact ⟨k1 + k2, by omega⟩
      intro x hx
      exact main (T.filter (fun z => (x < z ∧ z < t) ∨ (t < z ∧ z < x))).card x t hx htT rfl
  rw [hL, hB_even]
  constructor
  · intro h a ha b hb hab hno
    have h' := h a ha b hb hab hno
    rw [← between_eq_interval R a b hab]
    exact h'
  · intro h a ha b hb hab hno
    have h' := h a ha b hb hab hno
    have hB : B a b = R.filter (fun y => a < y ∧ y < b) := by
      dsimp [B]
      exact between_eq_interval R a b hab
    rw [hB]
    exact h'
