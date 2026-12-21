import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Bridge
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model

namespace MinimalCell

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinEightTail EightSecondProof
open scoped Classical

noncomputable section

lemma abel_sum_Icc_c (g : ℕ → ℝ) (c : ℝ) (n u₀ u₁ : ℕ) (hle : u₀ ≤ u₁) :
    (∑ u' ∈ Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * g u') =
      (((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * (∑ u' ∈ Icc u₀ u₁, g u') -
      (1 / (((1 : ℝ)) * (n : ℝ))) * ∑ m ∈ Ico u₀ u₁, (∑ u' ∈ Icc u₀ m, g u') := by
  induction u₁, hle using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, sum_singleton, Ico_self, sum_empty, mul_zero, sub_zero]
  | succ m hm ih =>
    have hIcc : Icc u₀ (m + 1) = insert (m + 1) (Icc u₀ m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Icc u₀ m := by simp
    have hIco : Ico u₀ (m + 1) = insert m (Ico u₀ m) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    have hnot2 : m ∉ Ico u₀ m := by simp
    rw [hIcc, sum_insert hnot1, sum_insert hnot1, ih, hIco, sum_insert hnot2]
    push_cast
    rw [one_div, mul_inv]
    ring

lemma sqfree_Z_eq_sum_slices_c {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1 / 2) (hbpos : 0 < b)
    {n u₀ u₁ : ℕ} (hn : 1 ≤ n)
    (hu0 : u₀ = ⌈a * (n : ℝ)⌉₊)
    (hu1 : u₁ = ⌈b * (n : ℝ)⌉₊ - 1)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    (∑ S : Finset ↥(EightSecondProof.mLabels (DswLeastPrime.degType Y)),
      let t := ∑ a ∈ S, EightSecondProof.mWt n (DswLeastPrime.degType Y) a
      if t ∈ Set.Ico a b then (if t = 1/2 then (1 : ℝ)/2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card else 0) =
    ∑ u' ∈ Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) *
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
        (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m := DswLeastPrime.degType Y
  set P_Y : Finset (Polynomial F) := (normalizedFactors Y).toFinset
  have hnodup : (normalizedFactors Y).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hYm.ne_zero).mp hYsq
  have hPY_val : P_Y.val = normalizedFactors Y := Multiset.dedup_eq_self.mpr hnodup
  have hPY_info : ∀ P ∈ P_Y, P.Monic ∧ Irreducible P ∧ P ∣ Y := fun P hP => by
    obtain ⟨⟨hPm, hPi⟩, hPd⟩ := (mem_pr hYm.ne_zero).mp hP
    exact ⟨hPm, hPi, hPd⟩
  have hPY_prod : (∏ P ∈ P_Y, P) = Y := by
    have hPm : (∏ P ∈ P_Y, P).Monic :=
      Polynomial.monic_prod_of_monic P_Y id fun P hP => (hPY_info P hP).1
    have hassoc : Associated (∏ P ∈ P_Y, P) Y := by
      rw [Finset.prod_eq_multiset_prod, show (fun P : Polynomial F => P) = id from rfl,
        Multiset.map_id, hPY_val]
      exact prod_normalizedFactors hYm.ne_zero
    exact Polynomial.eq_of_monic_of_associated hPm hYm hassoc
  have hcard_d : ∀ d : ℕ, (P_Y.filter fun P => P.natDegree = d).card = m.count d := by
    intro d
    change ((P_Y.filter fun P => P.natDegree = d).val).card =
      ((normalizedFactors Y).map Polynomial.natDegree).count d
    rw [Finset.filter_val, hPY_val, Multiset.count_map]
    congr 1
    ext P
    simp only [Multiset.count_filter, eq_comm]
  let e_d (d : ℕ) : Fin (m.count d) ≃ ↥(P_Y.filter fun P => P.natDegree = d) :=
    (finCongr (hcard_d d).symm).trans (Finset.equivFin _).symm
  let e : ↥(EightSecondProof.mLabels m) ≃ ↥P_Y :=
    { toFun := fun x =>
        let hlt : x.1.2 < m.count x.1.1 := (EightSecondProof.mem_mLabels m x.1).mp x.2
        let p := e_d x.1.1 ⟨x.1.2, hlt⟩
        ⟨p.1, (mem_filter.mp p.2).1⟩
      invFun := fun q =>
        let d := q.1.natDegree
        let q' : ↥(P_Y.filter fun P => P.natDegree = d) := ⟨q.1, mem_filter.mpr ⟨q.2, rfl⟩⟩
        let i := (e_d d).symm q'
        ⟨(d, i.1), (EightSecondProof.mem_mLabels m (d, i.1)).mpr i.2⟩
      left_inv := fun x => by
        rcases x with ⟨⟨d, k⟩, hx⟩
        dsimp only
        have hlt : k < m.count d := (EightSecondProof.mem_mLabels m (d, k)).mp hx
        have hdeg : (e_d d ⟨k, hlt⟩).1.natDegree = d := (mem_filter.mp (e_d d ⟨k, hlt⟩).2).2
        apply Subtype.ext
        ext
        · exact hdeg
        · dsimp only
          have hcast : ∀ (d' : ℕ) (h : d' = d) (q : ↥(P_Y.filter fun P => P.natDegree = d'))
              (q0 : ↥(P_Y.filter fun P => P.natDegree = d)), q.1 = q0.1 →
              ((e_d d').symm q).1 = ((e_d d).symm q0).1 := by
            intro d' hd'
            subst hd'
            intro q q0 hq
            have : q = q0 := Subtype.ext hq
            rw [this]
          have h1 := hcast (e_d d ⟨k, hlt⟩).1.natDegree hdeg
            ⟨(e_d d ⟨k, hlt⟩).1, mem_filter.mpr ⟨(mem_filter.mp (e_d d ⟨k, hlt⟩).2).1, rfl⟩⟩
            (e_d d ⟨k, hlt⟩) rfl
          rw [h1, Equiv.symm_apply_apply]
      right_inv := fun q => by
        rcases q with ⟨P, hP⟩
        dsimp only
        apply Subtype.ext
        dsimp only
        rw [Fin.eta]
        have h := Equiv.apply_symm_apply (e_d P.natDegree) ⟨P, mem_filter.mpr ⟨hP, rfl⟩⟩
        exact congrArg Subtype.val h }
  have he_deg : ∀ x : ↥(EightSecondProof.mLabels m), (e x).1.natDegree = x.1.1 := fun x => by
    dsimp only [e]
    exact (mem_filter.mp (e_d x.1.1 ⟨x.1.2, (EightSecondProof.mem_mLabels m x.1).mp x.2⟩).2).2
  let Φ : Finset ↥(EightSecondProof.mLabels m) → Polynomial F := fun S => ∏ x ∈ S, (e x).1
  have hΦ_eq : ∀ S : Finset ↥(EightSecondProof.mLabels m), Φ S = ∏ P ∈ S.image (fun x => (e x).1), P := fun S => by
    dsimp only [Φ]
    rw [prod_image fun x₁ _ x₂ _ h => e.injective (Subtype.ext h)]
  have hΦ_info : ∀ S : Finset ↥(EightSecondProof.mLabels m),
      Φ S ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y) ∧
      (Φ S).natDegree = ∑ x ∈ S, x.1.1 ∧
      (normalizedFactors (Y / Φ S)).card = Sᶜ.card := by
    intro S
    let T : Finset (Polynomial F) := S.image (fun x => (e x).1)
    have hTsub : T ⊆ P_Y := fun P hP => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hP
      exact (e x).2
    have hTmi : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(hPY_info P (hTsub hP)).1, (hPY_info P (hTsub hP)).2.1⟩
    have hCmi : ∀ P ∈ P_Y \ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(hPY_info P (sdiff_subset hP)).1, (hPY_info P (sdiff_subset hP)).2.1⟩
    have hΦT : Φ S = ∏ P ∈ T, P := hΦ_eq S
    obtain ⟨hTm, hTdeg⟩ := prod_irred_monic hTmi
    obtain ⟨hCm, _⟩ := prod_irred_monic hCmi
    have hmul : (∏ P ∈ T, P) * (∏ P ∈ P_Y \ T, P) = Y := by
      rw [mul_comm, Finset.prod_sdiff hTsub, hPY_prod]
    have hTdvd : Φ S ∣ Y := by rw [hΦT]; exact ⟨∏ P ∈ P_Y \ T, P, hmul.symm⟩
    have hTdeg_le : (Φ S).natDegree ≤ n := hYd ▸ natDegree_le_of_dvd hTdvd hYm.ne_zero
    have hmem : Φ S ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y) :=
      mem_filter.mpr ⟨DswLeastPrime.mem_dswUpto_iff.mpr ⟨hΦT ▸ hTm, hTdeg_le⟩, hTdvd⟩
    have hdeg_eq : (Φ S).natDegree = ∑ x ∈ S, x.1.1 := by
      rw [hΦT, hTdeg, sum_image fun x₁ _ x₂ _ h => e.injective (Subtype.ext h)]
      exact sum_congr rfl fun x _ => he_deg x
    have hdiv_eq : Y / Φ S = ∏ P ∈ P_Y \ T, P := by
      rw [hΦT, ← hmul]
      have hmod : ((∏ P ∈ T, P) * (∏ P ∈ P_Y \ T, P)) % (∏ P ∈ T, P) = 0 :=
        EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
      have hdm := EuclideanDomain.div_add_mod ((∏ P ∈ T, P) * (∏ P ∈ P_Y \ T, P)) (∏ P ∈ T, P)
      rw [hmod, add_zero] at hdm
      exact mul_left_cancel₀ hTm.ne_zero hdm
    obtain ⟨hCsq, hCpr⟩ := prod_irred_squarefree_and_pr hCmi
    have hCcard : (normalizedFactors (Y / Φ S)).card = (P_Y \ T).card := by
      rw [hdiv_eq]
      have hnd := (squarefree_iff_nodup_normalizedFactors hCm.ne_zero).mp hCsq
      have hval : (pr (∏ P ∈ P_Y \ T, P)).val = normalizedFactors (∏ P ∈ P_Y \ T, P) :=
        Multiset.dedup_eq_self.mpr hnd
      rw [← hval, hCpr]
      rfl
    have hScard : (P_Y \ T).card = Sᶜ.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, card_compl]
      have hPYc : P_Y.card = Fintype.card ↥(EightSecondProof.mLabels m) := by
        rw [Fintype.card_coe, EightSecondProof.card_mLabels]
        have h1 : m.card = (normalizedFactors Y).card := Multiset.card_map _ _
        rw [h1, ← hPY_val]
        rfl
      have hTc : T.card = S.card :=
        card_image_of_injective S fun x₁ x₂ h => e.injective (Subtype.ext h)
      omega
    exact ⟨hmem, hdeg_eq, hCcard.trans hScard⟩
  have hsum_div :
      (∑ S : Finset ↥(EightSecondProof.mLabels m),
        let t := ∑ a ∈ S, EightSecondProof.mWt n m a
        if t ∈ Set.Ico a b then (if t = 1/2 then (1 : ℝ)/2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card else 0) =
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y),
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico a b then
          (((D.natDegree : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
        else 0 := by
    refine sum_bij (fun S _ => Φ S) ?_ ?_ ?_ ?_
    · intro S _
      exact (hΦ_info S).1
    · intro S₁ _ S₂ _ heq
      have hT1sub : S₁.image (fun x => (e x).1) ⊆ P_Y := fun P hP => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hP; exact (e x).2
      have hT2sub : S₂.image (fun x => (e x).1) ⊆ P_Y := fun P hP => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hP; exact (e x).2
      have h1 := (prod_irred_squarefree_and_pr fun P hP =>
        ⟨(hPY_info P (hT1sub hP)).1, (hPY_info P (hT1sub hP)).2.1⟩).2
      have h2 := (prod_irred_squarefree_and_pr fun P hP =>
        ⟨(hPY_info P (hT2sub hP)).1, (hPY_info P (hT2sub hP)).2.1⟩).2
      rw [← hΦ_eq S₁] at h1
      rw [← hΦ_eq S₂] at h2
      have himg : S₁.image (fun x => (e x).1) = S₂.image (fun x => (e x).1) := by
        rw [← h1, ← h2, heq]
      ext x
      have hx_iff : ∀ S : Finset ↥(EightSecondProof.mLabels m), x ∈ S ↔ (e x).1 ∈ S.image (fun y => (e y).1) :=
        fun S => ⟨fun hx => mem_image_of_mem _ hx, fun hx => by
          obtain ⟨y, hy, he⟩ := mem_image.mp hx
          have : y = x := e.injective (Subtype.ext he)
          exact this ▸ hy⟩
      rw [hx_iff S₁, hx_iff S₂, himg]
    · intro D hD
      obtain ⟨hDu, hDdvd⟩ := mem_filter.mp hD
      obtain ⟨hDm, _⟩ := DswLeastPrime.mem_dswUpto_iff.mp hDu
      have hDsq : Squarefree D := hYsq.squarefree_of_dvd hDdvd
      have hprsub : pr D ⊆ P_Y := fun P hP => by
        obtain ⟨⟨hPm, hPi⟩, hPd⟩ := (mem_pr hDm.ne_zero).mp hP
        exact Multiset.mem_toFinset.mpr ((mem_pr hYm.ne_zero).mpr ⟨⟨hPm, hPi⟩, hPd.trans hDdvd⟩ |> Multiset.mem_toFinset.mp)
      let S : Finset ↥(EightSecondProof.mLabels m) := univ.filter fun x => (e x).1 ∈ pr D
      refine ⟨S, mem_univ S, ?_⟩
      have himg : S.image (fun x => (e x).1) = pr D := by
        ext P
        simp only [S, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hP
          refine ⟨e.symm ⟨P, hprsub hP⟩, ?_, ?_⟩
          · simpa only [Equiv.apply_symm_apply] using hP
          · exact congrArg Subtype.val (Equiv.apply_symm_apply e ⟨P, hprsub hP⟩)
      rw [hΦ_eq S, himg]
      have hDprod_m : (∏ P ∈ pr D, P).Monic :=
        Polynomial.monic_prod_of_monic (pr D) id fun P hP => ((mem_pr hDm.ne_zero).mp hP).1.1
      have hDval : (pr D).val = normalizedFactors D :=
        Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq)
      have hDassoc : Associated (∏ P ∈ pr D, P) D := by
        rw [Finset.prod_eq_multiset_prod, show (fun P : Polynomial F => P) = id from rfl,
          Multiset.map_id, hDval]
        exact prod_normalizedFactors hDm.ne_zero
      exact Polynomial.eq_of_monic_of_associated hDprod_m hDm hDassoc
    · intro S _
      obtain ⟨_, hdeg_eq, hcard_eq⟩ := hΦ_info S
      have ht_eq : (∑ a ∈ S, EightSecondProof.mWt n m a) = ((Φ S).natDegree : ℝ) / (n : ℝ) := by
        simp only [EightSecondProof.mWt, ← sum_div, ← Nat.cast_sum, hdeg_eq]
      dsimp only
      rw [ht_eq, hcard_eq]
      by_cases hmem : ((Φ S).natDegree : ℝ) / (n : ℝ) ∈ Set.Ico a b
      · have hne := (hmem.2.trans hb).ne
        simp only [hmem, ite_true, hne, ite_false, one_mul]
      · simp only [hmem, ite_false]
  rw [hsum_div]
  have hIco_iff : ∀ u' : ℕ,
      ((u' : ℝ) / (n : ℝ)) ∈ Set.Ico a b ↔ u' ∈ Icc u₀ u₁ := by
    intro u'
    rw [Set.mem_Ico, mem_Icc, hu0, hu1, le_div_iff₀ hn_pos, div_lt_iff₀ hn_pos,
      Nat.ceil_le, ← Nat.lt_ceil]
    have hpos : 0 < ⌈b * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hbpos hn_pos)
    exact and_congr_right fun _ => by omega
  have hfilt :
      (∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y),
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico a b then
          (((D.natDegree : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
        else 0) =
      ∑ D ∈ ((DswCartierPellet.dswUpto n).filter (· ∣ Y)).filter (fun D => D.natDegree ∈ Icc u₀ u₁),
        (((D.natDegree : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
    symm
    rw [sum_filter]
    symm
    refine sum_congr rfl fun D _ => ?_
    by_cases hc : D.natDegree ∈ Icc u₀ u₁
    · rw [ite_eq_left ((hIco_iff D.natDegree).mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt (hIco_iff D.natDegree).mp hc), ite_eq_right hc]
  rw [hfilt]
  have hmaps : ∀ D ∈ ((DswCartierPellet.dswUpto n).filter (· ∣ Y)).filter (fun D => D.natDegree ∈ Icc u₀ u₁),
      D.natDegree ∈ Icc u₀ u₁ := fun D hD => (mem_filter.mp hD).2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u' hu' => ?_
  have hfib_eq : (((DswCartierPellet.dswUpto n).filter (· ∣ Y)).filter (fun D => D.natDegree ∈ Icc u₀ u₁)).filter
      (fun D => D.natDegree = u') =
      (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u') := by
    ext D
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3 ▸ hu'⟩, h3⟩
  rw [hfib_eq, mul_sum]
  exact sum_congr rfl fun D hD => by rw [(mem_filter.mp hD).2.2]

lemma peeled_zero_of_large (l e dY : ℝ) (hl : 0 < l) (he : e < 1/2) (hY : 1/4 < dY) (hlY : 1 < l + 2*dY) {n : ℕ} (hn : 0 < n) {m : Multiset ℕ} (hm : m.sum = n)
    (c : ℝ) (hbig : ∀ j ∈ m, dY * (n : ℝ) < (j : ℝ)) :
    (∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
      let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
      if t ∈ Set.Ico l e then
        (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
      else 0) -
    (∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
      let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
      if l ≤ t ∧ t < e then
        (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ S.card
      else 0) = 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hcard_univ : (Finset.univ : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m)).card = m.card := by
    rw [card_univ, Fintype.card_coe]
    exact EightSecondProof.card_mLabels m
  have hwt_big : ∀ x : ↥(OddtwinHalfOddPeelingProof.mLabels m), dY < (x.1.1 : ℝ) / n := by
    intro x
    have hmem : x.1.1 ∈ m := by
      have h1 : x.1.1 ∈ (Finset.univ : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m)).val.map fun y => y.1.1 :=
        Multiset.mem_map_of_mem _ (mem_univ x)
      rwa [OddtwinHalfOddPeelingProof.mLabels_map_fst] at h1
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (hbig x.1.1 hmem)
  have htot : (∑ x ∈ S, (x.1.1 : ℝ) / n) + (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) = 1 := by
    rw [sum_add_sum_compl, OddtwinHalfOddPeelingProof.sum_mLabels_wt hn hm]
  by_cases hev : Even m.card
  · have hsum_card : S.card + Sᶜ.card = m.card := by
      have hcm : (OddtwinHalfOddPeelingProof.mLabels m).card = m.card :=
        EightSecondProof.card_mLabels m
      rw [card_compl, Fintype.card_coe, hcm]
      have hle : S.card ≤ m.card := (card_le_univ S).trans_eq hcard_univ
      omega
    have hpow : (-1 : ℝ) ^ Sᶜ.card = (-1 : ℝ) ^ S.card := by
      obtain ⟨k, hk⟩ := hev
      have h1 : (-1 : ℝ) ^ Sᶜ.card * (-1 : ℝ) ^ S.card = 1 := by
        rw [← pow_add, add_comm, hsum_card, hk, ← two_mul, pow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (h1.trans h2.symm)
    dsimp only
    simp only [Set.mem_Ico, hpow, sub_self]
  · have hm_lt4 : m.card ≤ 3 := by
      by_contra hge
      have hge4 : 4 ≤ m.card := by omega
      have hsum_ge : (m.card : ℝ) * dY < 1 := by
        rw [← OddtwinHalfOddPeelingProof.sum_mLabels_wt hn hm]
        have hlt : ∑ _x : ↥(OddtwinHalfOddPeelingProof.mLabels m), dY <
            ∑ x : ↥(OddtwinHalfOddPeelingProof.mLabels m), (x.1.1 : ℝ) / n := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun x _ => hwt_big x
          rw [← Finset.card_pos, hcard_univ]; omega
        rw [sum_const, hcard_univ, nsmul_eq_mul] at hlt
        exact hlt
      have : (4 : ℝ) ≤ (m.card : ℝ) := by exact_mod_cast hge4
      nlinarith
    have hnot_in : ¬ (l ≤ (∑ x ∈ S, (x.1.1 : ℝ) / n) ∧ (∑ x ∈ S, (x.1.1 : ℝ) / n) < e) := by
      intro hmem
      have hScard_sum : S.card + Sᶜ.card = m.card := by
        have hcm : (OddtwinHalfOddPeelingProof.mLabels m).card = m.card :=
          EightSecondProof.card_mLabels m
        rw [card_compl, Fintype.card_coe, hcm]
        have hle : S.card ≤ m.card := (card_le_univ S).trans_eq hcard_univ
        omega
      by_cases hS0 : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        rw [hSe, sum_empty] at hmem
        linarith
      by_cases hS2 : 2 ≤ S.card
      · have hgt : (2 : ℝ) * dY < ∑ x ∈ S, (x.1.1 : ℝ) / n := by
          have hlt : ∑ _x ∈ S, dY < ∑ x ∈ S, (x.1.1 : ℝ) / n :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun x _ => hwt_big x
          rw [sum_const, nsmul_eq_mul] at hlt
          have hS2R : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
          nlinarith
        linarith
      have hS1 : S.card = 1 := by omega
      have hm_odd : m.card = 1 ∨ m.card = 3 := by
        rcases Nat.even_or_odd m.card with he | ⟨k, hk⟩
        · exact (hev he).elim
        · omega
      rcases hm_odd with hm1 | hm3
      · have hSc0 : Sᶜ.card = 0 := by omega
        have hSce : Sᶜ = ∅ := Finset.card_eq_zero.mp hSc0
        rw [hSce, sum_empty, add_zero] at htot
        linarith
      · have hSc2 : Sᶜ.card = 2 := by omega
        have hgt : (2 : ℝ) * dY < ∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n := by
          have hlt : ∑ _x ∈ Sᶜ, dY < ∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun x _ => hwt_big x
          rw [sum_const, nsmul_eq_mul, hSc2] at hlt
          simpa using hlt
        linarith
    dsimp only
    simp only [Set.mem_Ico, hnot_in, ↓reduceIte, sub_self]

lemma scaled_A_bound (a b : ℝ) (ha : 0 < a) (hb : b < 1/2) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (m : Multiset ℕ) :
    |∑ S : Finset ↥(EightSecondProof.mLabels m),
      let t := ∑ x ∈ S, EightSecondProof.mWt n m x
      if t ∈ Set.Ico a b then
        (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
      else 0| ≤ (2 : ℝ) ^ m.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ S : Finset ↥(EightSecondProof.mLabels m),
      |(let t := ∑ x ∈ S, EightSecondProof.mWt n m x
        if t ∈ Set.Ico a b then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
        else 0)| ≤ 1 := by
    intro S
    dsimp only
    split
    next ht =>
      have hne : (∑ x ∈ S, EightSecondProof.mWt n m x) ≠ 1 / 2 := by
        linarith [ht.2]
      rw [ite_eq_right hne, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ)),
        div_le_one (by positivity : (0 : ℝ) < (1 : ℝ)), abs_le]
      constructor <;> linarith [ht.1, ht.2, hc, hc1]
    next => norm_num
  refine (sum_le_sum fun S _ => hpt S).trans ?_
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, EightSecondProof.card_mLabels,
    nsmul_eq_mul, mul_one]
  norm_cast

lemma scaled_peeled_bound (l e : ℝ) (hl : 0 < l) (he : e < 1/2) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (m : Multiset ℕ) :
    |(∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
        let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
        if t ∈ Set.Ico l e then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
        else 0) -
      (∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
        let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
        if l ≤ t ∧ t < e then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ S.card
        else 0)| ≤ 6 * (2 : ℝ) ^ m.card := by
  have hterm (sgn : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m) → ℕ) :
      |∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
        let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
        if l ≤ t ∧ t < e then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ (sgn S)
        else 0| ≤ (2 : ℝ) ^ m.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
        |(let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
          if l ≤ t ∧ t < e then
            (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ (sgn S)
          else 0)| ≤ 1 := by
      intro S
      dsimp only
      split
      next ht =>
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        have h1 : |(if (∑ x ∈ S, (x.1.1 : ℝ) / n) = 1 / 2 then (1 : ℝ) / 2 else 1)| ≤ 1 := by
          split_ifs <;> norm_num
        have h2 : |((∑ x ∈ S, (x.1.1 : ℝ) / n) - c) / ((1 : ℝ))| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ)),
            div_le_one (by positivity : (0 : ℝ) < (1 : ℝ)), abs_le]
          constructor <;> linarith [ht.1, ht.2, hc, hc1]
        calc
          _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      next => norm_num
    refine (sum_le_sum fun S _ => hpt S).trans ?_
    have hcm : (OddtwinHalfOddPeelingProof.mLabels m).card = m.card :=
      EightSecondProof.card_mLabels m
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, hcm, nsmul_eq_mul, mul_one]
    norm_cast
  have h1 := hterm (fun S => Sᶜ.card)
  have h2 := hterm (fun S => S.card)
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m.card := by positivity
  simp only [Set.mem_Ico]
  have htri := abs_sub
    (∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
      let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
      if l ≤ t ∧ t < e then
        (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
      else 0)
    (∑ S : Finset ↥(OddtwinHalfOddPeelingProof.mLabels m),
      let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
      if l ≤ t ∧ t < e then
        (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ S.card
      else 0)
  linarith only [htri, h1, h2, hpow]

end
end MinimalCell
