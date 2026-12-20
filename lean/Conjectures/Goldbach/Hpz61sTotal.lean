import Mathlib

theorem Conjectures.Goldbach.Hpz61sTotal : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (A H : Finset (ZMod p)), (0 : ZMod p) ∉ A →
        let b := fun j : ZMod p => -(2 * j^2)
        let G := fun t : ZMod p => A.filter (fun x => ∀ h ∈ H, x ≠ b (t+h))
        let C := ((H.product H).filter (fun z => b ((z.1-z.2)/2) ∈ A)).card
        let R := (Finset.univ.filter (fun j : ZMod p => b j ∈ A)).card
        2*(∑ t : ZMod p, (G t).card) + 2*H.card*R = 2*p*A.card + C) := by
  classical
  intro p hpFact hp2 A H h0A
  dsimp only
  set b : ZMod p → ZMod p := fun j => -(2 * j ^ 2)
  set G : ZMod p → Finset (ZMod p) := fun t => A.filter (fun x => ∀ h ∈ H, x ≠ b (t + h))
  set HH : Finset (ZMod p × ZMod p) := H ×ˢ H
  have hHH : H.product H = HH := rfl
  rw [hHH]
  have : NeZero p := ⟨by omega⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set S : ZMod p → Finset (ZMod p) := fun x =>
    Finset.univ.filter (fun t : ZMod p => ∀ h ∈ H, x ≠ b (t + h))
  set F : ZMod p → Finset (ZMod p) := fun x =>
    Finset.univ.filter (fun j : ZMod p => b j = x)
  set P : ZMod p → Finset (ZMod p × ZMod p) := fun x =>
    HH.filter (fun z => b ((z.1 - z.2) / 2) = x)
  have hsumG : (∑ t : ZMod p, (G t).card) = ∑ x ∈ A, (S x).card := by
    simp only [G, S, Finset.card_filter]
    exact Finset.sum_comm
  have hsumR : (Finset.univ.filter (fun j : ZMod p => b j ∈ A)).card = ∑ x ∈ A, (F x).card := by
    simp only [F, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq]
  have hsumC : (HH.filter (fun z => b ((z.1 - z.2) / 2) ∈ A)).card = ∑ x ∈ A, (P x).card := by
    simp only [P, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hsumG, hsumR, hsumC]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h2pA : 2 * p * A.card = ∑ _x ∈ A, 2 * p := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2pA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hxA => ?_
  have hx0 : x ≠ 0 := fun h => h0A (h ▸ hxA)
  by_cases hex : ∃ r : ZMod p, b r = x
  · rcases hex with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h
      apply hx0
      rw [← hr, h]
      simp [b]
    have hr_ne_neg : r ≠ -r := by
      intro h
      have h2r : (2 : ZMod p) * r = 0 := by
        calc (2 : ZMod p) * r = r + r := by ring
          _ = r + -r := by nth_rw 2 [h]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2r).elim h2ne hr0
    have hb_iff : ∀ j : ZMod p, b j = x ↔ j = r ∨ j = -r := by
      intro j
      rw [← hr]
      constructor
      · intro h
        have hsq : j ^ 2 = r ^ 2 := by
          have h1 : (2 : ZMod p) * j ^ 2 = 2 * r ^ 2 := neg_inj.mp h
          exact mul_left_cancel₀ h2ne h1
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      · rintro (rfl | rfl)
        · rfl
        · simp [b]
    have hF_eq : F x = {r, -r} := by
      ext j
      simp [F, hb_iff]
    have hF_card : (F x).card = 2 := by
      rw [hF_eq, Finset.card_pair hr_ne_neg]
    set U1 : Finset (ZMod p) := H.image (fun h => r - h)
    set U2 : Finset (ZMod p) := H.image (fun h => -r - h)
    have hU1_card : U1.card = H.card := by
      refine Finset.card_image_of_injective H fun a b hab => ?_
      exact sub_right_injective hab
    have hU2_card : U2.card = H.card := by
      refine Finset.card_image_of_injective H fun a b hab => ?_
      exact sub_right_injective hab
    have hdisjSU : Disjoint (S x) (U1 ∪ U2) := by
      rw [Finset.disjoint_left]
      intro t htS htU
      have ht' : ∀ h ∈ H, x ≠ b (t + h) := (Finset.mem_filter.mp htS).2
      rcases Finset.mem_union.mp htU with ht1 | ht2
      · rcases Finset.mem_image.mp ht1 with ⟨h, hhH, rfl⟩
        apply ht' h hhH
        have : r - h + h = r := by ring
        rw [this, hr]
      · rcases Finset.mem_image.mp ht2 with ⟨h, hhH, rfl⟩
        apply ht' h hhH
        have : -r - h + h = -r := by ring
        rw [this]
        exact ((hb_iff (-r)).mpr (Or.inr rfl)).symm
    have hunionSU : S x ∪ (U1 ∪ U2) = Finset.univ := by
      ext t
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases ht : ∀ h ∈ H, x ≠ b (t + h)
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      · right
        push Not at ht
        rcases ht with ⟨h, hhH, hxb⟩
        rcases (hb_iff (t + h)).mp hxb.symm with htr | htnr
        · left
          refine Finset.mem_image.mpr ⟨h, hhH, ?_⟩
          linear_combination -htr
        · right
          refine Finset.mem_image.mpr ⟨h, hhH, ?_⟩
          linear_combination -htnr
    have hcardSU : (S x).card + (U1 ∪ U2).card = p := by
      rw [← Finset.card_union_of_disjoint hdisjSU, hunionSU, Finset.card_univ, ZMod.card]
    have hcardUI : (U1 ∪ U2).card + (U1 ∩ U2).card = 2 * H.card := by
      rw [Finset.card_union_add_card_inter, hU1_card, hU2_card]
      omega
    set P1 : Finset (ZMod p × ZMod p) := HH.filter (fun z => (z.1 - z.2) / 2 = r)
    set P2 : Finset (ZMod p × ZMod p) := HH.filter (fun z => (z.1 - z.2) / 2 = -r)
    have hP_union : P x = P1 ∪ P2 := by
      ext z
      simp only [P, P1, P2, Finset.mem_filter, Finset.mem_union, hb_iff]
      tauto
    have hP_disj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2
      have h2 := (Finset.mem_filter.mp hz2).2
      exact hr_ne_neg (h1.symm.trans h2)
    have hP1_eq : P1.card = (U1 ∩ U2).card := by
      refine Finset.card_bij (fun z _ => r - z.1) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzHH, hzr⟩
        rcases Finset.mem_product.mp hzHH with ⟨hz1, hz2⟩
        have hdiff : z.1 - z.2 = r * 2 := (div_eq_iff h2ne).mp hzr
        have heq : r - z.1 = -r - z.2 := by
          linear_combination -hdiff
        rw [Finset.mem_inter]
        refine ⟨Finset.mem_image.mpr ⟨z.1, hz1, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨z.2, hz2, heq.symm⟩
      · intro z hz w hw hzw
        have hz1w1 : z.1 = w.1 := sub_right_injective hzw
        have hdz : z.1 - z.2 = r * 2 := (div_eq_iff h2ne).mp (Finset.mem_filter.mp hz).2
        have hdw : w.1 - w.2 = r * 2 := (div_eq_iff h2ne).mp (Finset.mem_filter.mp hw).2
        have hz2w2 : z.2 = w.2 := by
          linear_combination hz1w1 - hdz + hdw
        exact Prod.ext hz1w1 hz2w2
      · intro t ht
        rcases Finset.mem_inter.mp ht with ⟨ht1, ht2⟩
        rcases Finset.mem_image.mp ht1 with ⟨h1, hh1, rfl⟩
        rcases Finset.mem_image.mp ht2 with ⟨h2, hh2, h12⟩
        refine ⟨(h1, h2), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh1, hh2⟩, ?_⟩
        rw [div_eq_iff h2ne]
        linear_combination h12
    have hP2_eq : P2.card = P1.card := by
      refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzHH, hzr⟩
        rcases Finset.mem_product.mp hzHH with ⟨hz1, hz2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2, hz1⟩, ?_⟩
        rw [div_eq_iff h2ne] at hzr ⊢
        linear_combination -hzr
      · intro z _ w _ hzw
        have h1 : z.2 = w.2 := congrArg Prod.fst hzw
        have h2 : z.1 = w.1 := congrArg Prod.snd hzw
        exact Prod.ext h2 h1
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzHH, hzr⟩
        rcases Finset.mem_product.mp hzHH with ⟨hz1, hz2⟩
        refine ⟨(z.2, z.1), ?_, Prod.ext rfl rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2, hz1⟩, ?_⟩
        rw [div_eq_iff h2ne] at hzr ⊢
        linear_combination -hzr
    have hP_card : (P x).card = 2 * (U1 ∩ U2).card := by
      rw [hP_union, Finset.card_union_of_disjoint hP_disj, hP2_eq, hP1_eq]
      omega
    rw [hF_card, hP_card]
    omega
  · push Not at hex
    have hF_empty : F x = ∅ := by
      ext j
      simp [F, hex j]
    have hP_empty : P x = ∅ := by
      ext z
      simp [P, hex]
    have hS_univ : S x = Finset.univ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h _
      exact (hex (t + h)).symm
    simp [hF_empty, hP_empty, hS_univ, ZMod.card]
