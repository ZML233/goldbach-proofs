import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpm18sPairBudget : (by
  classical
  exact
    ∀ (R V : Finset ℕ) (D : ℕ → Finset ℕ) (M : ℕ),
    (∀ r ∈ R, r ≤ M ∧ D r ⊆ V ∧ (D r).card ≤ 3 ∧ ((D r).card = 3 → (∏ p ∈ D r, p) = r)) →
    let cap := fun e : Finset ℕ => (R.filter (fun r => e ⊆ D r)).card
    let T := (V.powersetCard 3).filter (fun t =>
      (∏ p ∈ t, p) ≤ M ∧ ∀ e ∈ t.powersetCard 2, 0 < cap e)
    ∃ W ⊆ T, W.card = (R.filter (fun r => (D r).card = 3)).card ∧
      (∀ e ∈ V.powersetCard 2, (W.filter (fun t => e ⊆ t)).card ≤ cap e) ∧
      ∀ p ∈ V, (∑ q ∈ V.erase p, cap {p,q}) ≤
        (R.filter (fun r => p ∈ D r)).card + (W.filter (fun t => p ∈ t)).card) := by
  classical
  intro R V D M hD
  dsimp only
  let cap : Finset ℕ → ℕ := fun e => (R.filter (fun r => e ⊆ D r)).card
  let T : Finset (Finset ℕ) := (V.powersetCard 3).filter (fun t =>
    (∏ p ∈ t, p) ≤ M ∧ ∀ e ∈ t.powersetCard 2, 0 < cap e)
  let R3 : Finset ℕ := R.filter (fun r => (D r).card = 3)
  let W : Finset (Finset ℕ) := R3.image D
  change ∃ W ⊆ T, W.card = R3.card ∧
    (∀ e ∈ V.powersetCard 2, (W.filter (fun t => e ⊆ t)).card ≤ cap e) ∧
    ∀ p ∈ V, (∑ q ∈ V.erase p, cap {p,q}) ≤
      (R.filter (fun r => p ∈ D r)).card + (W.filter (fun t => p ∈ t)).card
  have hinj : ∀ r1 ∈ R3, ∀ r2 ∈ R3, D r1 = D r2 → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    have hr1R : r1 ∈ R := (Finset.mem_filter.mp hr1).1
    have hr2R : r2 ∈ R := (Finset.mem_filter.mp hr2).1
    have hc1 : (D r1).card = 3 := (Finset.mem_filter.mp hr1).2
    have hc2 : (D r2).card = 3 := (Finset.mem_filter.mp hr2).2
    have hp1 : (∏ p ∈ D r1, p) = r1 := (hD r1 hr1R).2.2.2 hc1
    have hp2 : (∏ p ∈ D r2, p) = r2 := (hD r2 hr2R).2.2.2 hc2
    rw [← hp1, ← hp2, heq]
  have himg : ∀ (Q : Finset ℕ → Prop) [DecidablePred Q],
      W.filter Q = (R3.filter (fun r => Q (D r))).image D := by
    intro Q _
    dsimp only [W]
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, hr3, rfl⟩, hQ⟩
      exact ⟨r, ⟨hr3, hQ⟩, rfl⟩
    · rintro ⟨r, ⟨hr3, hQ⟩, rfl⟩
      exact ⟨⟨r, hr3, rfl⟩, hQ⟩
  have hWcard : W.card = R3.card := by
    dsimp only [W]
    exact Finset.card_image_of_injOn
      (fun a ha b hb h => hinj a ha b hb h)
  refine ⟨W, ?_, hWcard, ?_, ?_⟩
  · intro t ht
    dsimp only [W] at ht
    obtain ⟨r, hr3, rfl⟩ := Finset.mem_image.mp ht
    have hrR : r ∈ R := (Finset.mem_filter.mp hr3).1
    have hc3 : (D r).card = 3 := (Finset.mem_filter.mp hr3).2
    have hrD := hD r hrR
    dsimp only [T]
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_powersetCard]
      exact ⟨hrD.2.1, hc3⟩
    · constructor
      · have hprod : (∏ p ∈ D r, p) = r := hrD.2.2.2 hc3
        rw [hprod]
        exact hrD.1
      · intro e he
        rw [Finset.mem_powersetCard] at he
        dsimp only [cap]
        apply Finset.card_pos.mpr
        refine ⟨r, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨hrR, he.1⟩
  · intro e he
    rw [himg (fun t => e ⊆ t)]
    have hsp : R3.filter (fun r => e ⊆ D r) ⊆ R.filter (fun r => e ⊆ D r) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨(Finset.mem_filter.mp hr.1).1, hr.2⟩
    have hcardimg : ((R3.filter (fun r => e ⊆ D r)).image D).card =
        (R3.filter (fun r => e ⊆ D r)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      have ha3 : a ∈ R3 := (Finset.mem_filter.mp ha).1
      have hb3 : b ∈ R3 := (Finset.mem_filter.mp hb).1
      exact hinj a ha3 b hb3 h
    rw [hcardimg]
    exact Finset.card_le_card hsp
  · intro p hp
    have hcap_ite : ∀ e : Finset ℕ,
        cap e = ∑ r ∈ R, if e ⊆ D r then (1 : ℕ) else 0 := by
      intro e
      dsimp only [cap]
      rw [Finset.card_filter]
    have hLsum : (∑ q ∈ V.erase p, cap {p,q}) =
        ∑ r ∈ R, (if p ∈ D r then (D r).card - 1 else 0) := by
      simp_rw [hcap_ite]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      have hrD := hD r hr
      by_cases hpD : p ∈ D r
      · rw [if_pos hpD]
        have hfilter_eq : (V.erase p).filter (fun q => ({p,q} : Finset ℕ) ⊆ D r) =
            (D r).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hqp, hqV⟩, hsub⟩
            have hqD : q ∈ D r := hsub (by simp)
            exact ⟨hqp, hqD⟩
          · rintro ⟨hqp, hqD⟩
            refine ⟨⟨hqp, hrD.2.1 hqD⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hpD
            · exact hqD
        have hsum_ite : (∑ q ∈ V.erase p,
              (if ({p,q} : Finset ℕ) ⊆ D r then (1 : ℕ) else 0)) =
            ((V.erase p).filter (fun q => ({p,q} : Finset ℕ) ⊆ D r)).card := by
          rw [Finset.card_filter]
        rw [hsum_ite, hfilter_eq, Finset.card_erase_of_mem hpD]
      · rw [if_neg hpD]
        apply Finset.sum_eq_zero
        intro q hq
        have hnot : ¬ (({p,q} : Finset ℕ) ⊆ D r) := by
          intro hsub
          exact hpD (hsub (by simp))
        simp [hnot]
    have hRp : (W.filter (fun t => p ∈ t)).card =
        (R.filter (fun r => (D r).card = 3 ∧ p ∈ D r)).card := by
      rw [himg (fun t => p ∈ t)]
      have hcardimg : ((R3.filter (fun r => p ∈ D r)).image D).card =
          (R3.filter (fun r => p ∈ D r)).card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb h
        exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h
      rw [hcardimg]
      congr 1
      ext r
      simp only [R3, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hrR, hc3⟩, hpD⟩
        exact ⟨hrR, hc3, hpD⟩
      · rintro ⟨hrR, hc3, hpD⟩
        exact ⟨⟨hrR, hc3⟩, hpD⟩
    rw [hLsum, hRp]
    have hRsum : (R.filter (fun r => p ∈ D r)).card =
        ∑ r ∈ R, if p ∈ D r then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
    have hR3sum : (R.filter (fun r => (D r).card = 3 ∧ p ∈ D r)).card =
        ∑ r ∈ R, if (D r).card = 3 ∧ p ∈ D r then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
    rw [hRsum, hR3sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r hr
    have hc3le : (D r).card ≤ 3 := (hD r hr).2.2.1
    by_cases hpD : p ∈ D r
    · have hpos : 0 < (D r).card := Finset.card_pos.mpr ⟨p, hpD⟩
      have hleft : (if p ∈ D r then (D r).card - 1 else 0) = (D r).card - 1 := if_pos hpD
      have hright1 : (if p ∈ D r then (1 : ℕ) else 0) = 1 := if_pos hpD
      rw [hleft, hright1]
      by_cases h3 : (D r).card = 3
      · have hright2 : (if (D r).card = 3 ∧ p ∈ D r then (1 : ℕ) else 0) = 1 :=
          if_pos ⟨h3, hpD⟩
        rw [hright2, h3]
      · have hright2 : (if (D r).card = 3 ∧ p ∈ D r then (1 : ℕ) else 0) = 0 :=
          if_neg (fun h => h3 h.1)
        rw [hright2]
        omega
    · have hleft : (if p ∈ D r then (D r).card - 1 else 0) = 0 := if_neg hpD
      have hright1 : (if p ∈ D r then (1 : ℕ) else 0) = 0 := if_neg hpD
      have hright2 : (if (D r).card = 3 ∧ p ∈ D r then (1 : ℕ) else 0) = 0 :=
        if_neg (fun h => hpD h.2)
      rw [hleft, hright1, hright2]

