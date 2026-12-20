import Mathlib

open Finset

private lemma hpz79v_count_col (U c x y : ℕ) (hc : 0 < c)
    (hx : Nat.Prime x) (hy : Nat.Prime y) (hxy : x ≠ y) :
    ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
      (fun a : ℕ × ℕ => c * x * a.1 = c * y * a.2)).card = U / max x y := by
  classical
  have hm0 : 0 < max x y := lt_of_lt_of_le hx.pos (le_max_left x y)
  have hx0 : 0 < x := hx.pos
  have hy0 : 0 < y := hy.pos
  have hyx : ¬ y ∣ x := by
    intro hd
    have hEq : y = x := (Nat.prime_dvd_prime_iff_eq hy hx).mp hd
    exact hxy hEq.symm
  have hxy' : ¬ x ∣ y := by
    intro hd
    exact hxy ((Nat.prime_dvd_prime_iff_eq hx hy).mp hd)
  have hcard : (Finset.Icc 1 (U / max x y)).card =
      ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
        (fun a : ℕ × ℕ => c * x * a.1 = c * y * a.2)).card := by
    refine Finset.card_bij (s := Finset.Icc 1 (U / max x y))
      (t := (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
        (fun a : ℕ × ℕ => c * x * a.1 = c * y * a.2))
      (fun k _ => (y * k, x * k)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hk1, hk2⟩ := hk
      have hkm : k * max x y ≤ U := (Nat.le_div_iff_mul_le hm0).mp hk2
      have hyk_le : y * k ≤ U := by
        calc y * k ≤ max x y * k := Nat.mul_le_mul_right k (le_max_right x y)
          _ = k * max x y := Nat.mul_comm _ _
          _ ≤ U := hkm
      have hxk_le : x * k ≤ U := by
        calc x * k ≤ max x y * k := Nat.mul_le_mul_right k (le_max_left x y)
          _ = k * max x y := Nat.mul_comm _ _
          _ ≤ U := hkm
      have hyk1 : 1 ≤ y * k := Nat.succ_le_of_lt (Nat.mul_pos hy0 (by omega))
      have hxk1 : 1 ≤ x * k := Nat.succ_le_of_lt (Nat.mul_pos hx0 (by omega))
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hyk1, hyk_le⟩, Finset.mem_Icc.mpr ⟨hxk1, hxk_le⟩⟩
      · ring
    · intro a1 ha1 a2 ha2 h
      have h2 : x * a1 = x * a2 := congrArg Prod.snd h
      exact Nat.mul_left_cancel hx0 h2
    · rintro ⟨b1, b2⟩ hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbR, hbpred⟩ := hb
      obtain ⟨hb1R, hb2R⟩ := Finset.mem_product.mp hbR
      rw [Finset.mem_Icc] at hb1R hb2R
      obtain ⟨hb1ge, hb1le⟩ := hb1R
      obtain ⟨_, hb2le⟩ := hb2R
      have hcx : c * (x * b1) = c * (y * b2) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact hbpred
      have hxb : x * b1 = y * b2 := Nat.mul_left_cancel hc hcx
      have hdvd1 : y ∣ b1 := by
        have h1 : y ∣ x * b1 := by
          rw [hxb]
          exact dvd_mul_right y b2
        rcases hy.dvd_mul.mp h1 with h | h
        · exact absurd h hyx
        · exact h
      obtain ⟨k, hk⟩ := hdvd1
      have hb2 : b2 = x * k := by
        have htmp : y * (x * k) = y * b2 := by
          calc y * (x * k) = x * (y * k) := by ring
            _ = x * b1 := by rw [← hk]
            _ = y * b2 := hxb
        exact (Nat.mul_left_cancel hy0 htmp).symm
      have hk1 : 1 ≤ k := by
        have hk0 : k ≠ 0 := by
          intro h0
          have hb10 : b1 = 0 := by rw [hk, h0]; simp
          omega
        exact Nat.one_le_iff_ne_zero.mpr hk0
      have hky : k * y ≤ U := by
        rw [Nat.mul_comm, ← hk]
        exact hb1le
      have hkx : k * x ≤ U := by
        rw [Nat.mul_comm, ← hb2]
        exact hb2le
      have hkm : k * max x y ≤ U := by
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle]
          exact hky
        · rw [max_eq_left hle]
          exact hkx
      have hkM : k ≤ U / max x y := (Nat.le_div_iff_mul_le hm0).mpr hkm
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkM⟩, Prod.ext hk.symm hb2.symm⟩
  rw [Nat.card_Icc] at hcard
  simpa using hcard.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.Hpz79vSpectrum : ((by
  classical
  exact
    ∀ (P Q : Finset ℕ) (E : Finset (ℕ × ℕ)), E ⊆ P ×ˢ Q →
      let good := fun S : Finset (ℕ × ℕ) =>
        Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ))
      ∀ U D : ℕ, 0 < D → Disjoint P Q →
      (∀ p ∈ P ∪ Q, Nat.Prime p ∧ p ≤ U) → (∀ p ∈ P, ∀ q ∈ Q, U < p*q) →
      let R := Finset.Icc 1 U
      let code := fun e : ℕ × ℕ => D * e.1 * e.2
      let C := ∑ e ∈ E, ∑ f ∈ E.erase e,
        ((R ×ˢ R).filter fun a => code e * a.1 = code f * a.2).card
      C = (∑ e ∈ E, ∑ f ∈ E.erase e,
        if e.1 = f.1 then U / max e.2 f.2 else if e.2 = f.2 then U / max e.1 f.1 else 0)
        ∧ (C = 0 ↔ good E))) := by
  intro P Q E hE
  dsimp only
  intro U D hD hdisj hprime hprod
  have hmem : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ Q := by
    intro e he
    exact Finset.mem_product.mp (hE he)
  have hpr : ∀ e ∈ E, Nat.Prime e.1 ∧ Nat.Prime e.2 := by
    intro e he
    have h := hmem e he
    exact ⟨(hprime e.1 (Finset.mem_union.mpr (Or.inl h.1))).1,
      (hprime e.2 (Finset.mem_union.mpr (Or.inr h.2))).1⟩
  have hle : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U := by
    intro e he
    have h := hmem e he
    exact ⟨(hprime e.1 (Finset.mem_union.mpr (Or.inl h.1))).2,
      (hprime e.2 (Finset.mem_union.mpr (Or.inr h.2))).2⟩
  have hdisjne : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := (Finset.disjoint_iff_ne.mp hdisj)
  have hcount : ∀ e ∈ E, ∀ f ∈ E.erase e,
      ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
          (fun a : ℕ × ℕ => D * e.1 * e.2 * a.1 = D * f.1 * f.2 * a.2)).card =
        (if e.1 = f.1 then U / max e.2 f.2
          else if e.2 = f.2 then U / max e.1 f.1 else 0) := by
    intro e he f hf
    obtain ⟨hne, hfE⟩ := Finset.mem_erase.mp hf
    have hef : e ≠ f := fun h => hne h.symm
    have hpe : Nat.Prime e.1 := (hpr e he).1
    have hqe : Nat.Prime e.2 := (hpr e he).2
    have hpf : Nat.Prime f.1 := (hpr f hfE).1
    have hqf : Nat.Prime f.2 := (hpr f hfE).2
    by_cases h1 : e.1 = f.1
    · rw [if_pos h1]
      have h2ne : e.2 ≠ f.2 := by
        intro h2
        exact hef (Prod.ext h1 h2)
      have hfilt : ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
            (fun a : ℕ × ℕ => D * e.1 * e.2 * a.1 = D * f.1 * f.2 * a.2)) =
          ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
            (fun a : ℕ × ℕ => e.1 * e.2 * a.1 = e.1 * f.2 * a.2)) := by
        apply Finset.filter_congr
        intro a ha
        rw [← h1]
        constructor
        · intro h
          have h' : D * (e.1 * e.2 * a.1) = D * (e.1 * f.2 * a.2) := by
            calc D * (e.1 * e.2 * a.1) = D * e.1 * e.2 * a.1 := by ring
              _ = D * e.1 * f.2 * a.2 := h
              _ = D * (e.1 * f.2 * a.2) := by ring
          exact (Nat.mul_left_cancel_iff hD).mp h'
        · intro h
          have h' : D * (e.1 * e.2 * a.1) = D * (e.1 * f.2 * a.2) := by rw [h]
          calc D * e.1 * e.2 * a.1 = D * (e.1 * e.2 * a.1) := by ring
            _ = D * (e.1 * f.2 * a.2) := h'
            _ = D * e.1 * f.2 * a.2 := by ring
      rw [hfilt]
      exact hpz79v_count_col U e.1 e.2 f.2 hpe.pos hqe hqf h2ne
    · by_cases h2 : e.2 = f.2
      · rw [if_neg h1, if_pos h2]
        have hfilt : ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
              (fun a : ℕ × ℕ => D * e.1 * e.2 * a.1 = D * f.1 * f.2 * a.2)) =
            ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
              (fun a : ℕ × ℕ => e.2 * e.1 * a.1 = e.2 * f.1 * a.2)) := by
          apply Finset.filter_congr
          intro a ha
          rw [← h2]
          constructor
          · intro h
            have h' : D * (e.2 * e.1 * a.1) = D * (e.2 * f.1 * a.2) := by
              calc D * (e.2 * e.1 * a.1) = D * e.1 * e.2 * a.1 := by ring
                _ = D * f.1 * e.2 * a.2 := h
                _ = D * (e.2 * f.1 * a.2) := by ring
            exact (Nat.mul_left_cancel_iff hD).mp h'
          · intro h
            have h' : D * (e.2 * e.1 * a.1) = D * (e.2 * f.1 * a.2) := by rw [h]
            calc D * e.1 * e.2 * a.1 = D * (e.2 * e.1 * a.1) := by ring
              _ = D * (e.2 * f.1 * a.2) := h'
              _ = D * f.1 * e.2 * a.2 := by ring
        rw [hfilt]
        exact hpz79v_count_col U e.2 e.1 f.1 hqe.pos hpe hpf h1
      · rw [if_neg h1, if_neg h2]
        rw [Finset.card_eq_zero]
        apply Finset.filter_eq_empty_iff.mpr
        intro a ha hpred
        obtain ⟨ha1I, ha2I⟩ := Finset.mem_product.mp ha
        rw [Finset.mem_Icc] at ha1I ha2I
        obtain ⟨_, ha1le⟩ := ha1I
        obtain ⟨ha2ge, ha2le⟩ := ha2I
        have hDa : D * (e.1 * e.2 * a.1) = D * (f.1 * f.2 * a.2) := by
          rw [show D * e.1 * e.2 * a.1 = D * (e.1 * e.2 * a.1) by ring,
              show D * f.1 * f.2 * a.2 = D * (f.1 * f.2 * a.2) by ring] at hpred
          exact hpred
        have heq : e.1 * e.2 * a.1 = f.1 * f.2 * a.2 := Nat.mul_left_cancel hD hDa
        have hp_not_f1 : ¬ e.1 ∣ f.1 := by
          intro hd
          exact h1 ((Nat.prime_dvd_prime_iff_eq hpe hpf).mp hd)
        have hp_not_f2 : ¬ e.1 ∣ f.2 := by
          intro hd
          have hEq : e.1 = f.2 := (Nat.prime_dvd_prime_iff_eq hpe hqf).mp hd
          exact hdisjne e.1 (hmem e he).1 f.2 (hmem f hfE).2 hEq
        have hq_not_f1 : ¬ e.2 ∣ f.1 := by
          intro hd
          have hEq : e.2 = f.1 := (Nat.prime_dvd_prime_iff_eq hqe hpf).mp hd
          exact hdisjne f.1 (hmem f hfE).1 e.2 (hmem e he).2 hEq.symm
        have hq_not_f2 : ¬ e.2 ∣ f.2 := by
          intro hd
          exact h2 ((Nat.prime_dvd_prime_iff_eq hqe hqf).mp hd)
        have hp_dvd_a2 : e.1 ∣ a.2 := by
          have hdiv : e.1 ∣ f.1 * f.2 * a.2 := by
            rw [← heq]
            exact ⟨e.2 * a.1, by ring⟩
          rcases hpe.dvd_mul.mp hdiv with h | h
          · rcases hpe.dvd_mul.mp h with h' | h'
            · exact absurd h' hp_not_f1
            · exact absurd h' hp_not_f2
          · exact h
        have hq_dvd_a2 : e.2 ∣ a.2 := by
          have hdiv : e.2 ∣ f.1 * f.2 * a.2 := by
            rw [← heq]
            exact ⟨e.1 * a.1, by ring⟩
          rcases hqe.dvd_mul.mp hdiv with h | h
          · rcases hqe.dvd_mul.mp h with h' | h'
            · exact absurd h' hq_not_f1
            · exact absurd h' hq_not_f2
          · exact h
        have hpqne : e.1 ≠ e.2 := hdisjne e.1 (hmem e he).1 e.2 (hmem e he).2
        have hdvd : e.1 * e.2 ∣ a.2 :=
          Nat.Prime.dvd_mul_of_dvd_ne hpqne hpe hqe hp_dvd_a2 hq_dvd_a2
        have ha2pos : 0 < a.2 := by omega
        have hle' : e.1 * e.2 ≤ a.2 := Nat.le_of_dvd ha2pos hdvd
        have hgt : U < e.1 * e.2 := hprod e.1 (hmem e he).1 e.2 (hmem e he).2
        omega
  have hsum : (∑ e ∈ E, ∑ f ∈ E.erase e,
        ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
          (fun a : ℕ × ℕ => D * e.1 * e.2 * a.1 = D * f.1 * f.2 * a.2)).card) =
      (∑ e ∈ E, ∑ f ∈ E.erase e,
        if e.1 = f.1 then U / max e.2 f.2 else if e.2 = f.2 then U / max e.1 f.1 else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    exact hcount e he f hf
  have hpos1 : ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → 0 < U / max a.2 b.2 := by
    intro a ha b hb _
    have hbnd : max a.2 b.2 ≤ U := max_le (hle a ha).2 (hle b hb).2
    have hpos0 : 0 < max a.2 b.2 := lt_of_lt_of_le (hpr a ha).2.pos (le_max_left _ _)
    exact lt_of_lt_of_le Nat.zero_lt_one ((Nat.one_le_div_iff hpos0).mpr hbnd)
  have hpos2 : ∀ a ∈ E, ∀ b ∈ E, a.2 = b.2 → 0 < U / max a.1 b.1 := by
    intro a ha b hb _
    have hbnd : max a.1 b.1 ≤ U := max_le (hle a ha).1 (hle b hb).1
    have hpos0 : 0 < max a.1 b.1 := lt_of_lt_of_le (hpr a ha).1.pos (le_max_left _ _)
    exact lt_of_lt_of_le Nat.zero_lt_one ((Nat.one_le_div_iff hpos0).mpr hbnd)
  refine ⟨hsum, ?_⟩
  rw [hsum]
  constructor
  · intro hzero
    have hstep1 : ∀ e ∈ E, (∑ f ∈ E.erase e,
        (if e.1 = f.1 then U / max e.2 f.2 else if e.2 = f.2 then U / max e.1 f.1 else 0)) = 0 := by
      intro e he
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero e he
    have hstep2 : ∀ e ∈ E, ∀ f ∈ E.erase e,
        (if e.1 = f.1 then U / max e.2 f.2 else if e.2 = f.2 then U / max e.1 f.1 else 0) = 0 := by
      intro e he f hf
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hstep1 e he) f hf
    have hinj1 : Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      have haE : a ∈ E := Finset.mem_coe.mp ha
      have hbE : b ∈ E := Finset.mem_coe.mp hb
      by_contra hne
      have hbEa : b ∈ E.erase a := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hbE⟩
      have h0 := hstep2 a haE b hbEa
      rw [if_pos hab] at h0
      have hp := hpos1 a haE b hbE hab
      omega
    have hinj2 : Set.InjOn Prod.snd (↑E : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      have haE : a ∈ E := Finset.mem_coe.mp ha
      have hbE : b ∈ E := Finset.mem_coe.mp hb
      by_contra hne
      have hbEa : b ∈ E.erase a := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hbE⟩
      have h1ne : a.1 ≠ b.1 := by
        intro h1
        exact hne (hinj1 ha hb h1)
      have h0 := hstep2 a haE b hbEa
      rw [if_neg h1ne, if_pos hab] at h0
      have hp := hpos2 a haE b hbE hab
      omega
    exact ⟨hinj1, hinj2⟩
  · intro hgood
    have hgood1 : Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ)) := hgood.1
    have hgood2 : Set.InjOn Prod.snd (↑E : Set (ℕ × ℕ)) := hgood.2
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
    intro e he
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
    intro f hf
    obtain ⟨hfne, hfE⟩ := Finset.mem_erase.mp hf
    have hef : e ≠ f := fun h => hfne h.symm
    have h1ne : e.1 ≠ f.1 := by
      intro h1
      exact hef (hgood1 (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hfE) h1)
    have h2ne : e.2 ≠ f.2 := by
      intro h2
      exact hef (hgood2 (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr hfE) h2)
    rw [if_neg h1ne, if_neg h2ne]
