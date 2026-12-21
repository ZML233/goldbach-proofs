import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDefs
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseWeight

namespace BoxBase

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinEightTail EightSecondProof
open scoped Classical

noncomputable section

-- 对平方自由的 G，按次数给不可约因子编号，标签的子集恰好对应 G 的首一因子。
theorem T0_eq_Z_real {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (l e dY : ℝ) {G : Polynomial F}
    (hG : G.Monic) (hg : G.natDegree = n) (hsq : Squarefree G) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    T0 l e dY n (DswLeastPrime.degType G) =
      BoxBase.Z_real (BoxBase.mark n l e dY) l e n G := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m := DswLeastPrime.degType G
  set P_G : Finset (Polynomial F) := (normalizedFactors G).toFinset
  have hnodup : (normalizedFactors G).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hG.ne_zero).mp hsq
  have hPG_val : P_G.val = normalizedFactors G := Multiset.dedup_eq_self.mpr hnodup
  have hPG_info : ∀ P ∈ P_G, P.Monic ∧ Irreducible P ∧ P ∣ G := fun P hP => by
    obtain ⟨⟨hPm, hPi⟩, hPd⟩ := (mem_pr hG.ne_zero).mp hP
    exact ⟨hPm, hPi, hPd⟩
  have hPG_prod : (∏ P ∈ P_G, P) = G := by
    have hPm : (∏ P ∈ P_G, P).Monic :=
      Polynomial.monic_prod_of_monic P_G id fun P hP => (hPG_info P hP).1
    have hassoc : Associated (∏ P ∈ P_G, P) G := by
      rw [Finset.prod_eq_multiset_prod, show (fun P : Polynomial F => P) = id from rfl,
        Multiset.map_id, hPG_val]
      exact prod_normalizedFactors hG.ne_zero
    exact Polynomial.eq_of_monic_of_associated hPm hG hassoc
  have hcard_d : ∀ d : ℕ, (P_G.filter fun P => P.natDegree = d).card = m.count d := by
    intro d
    change ((P_G.filter fun P => P.natDegree = d).val).card =
      ((normalizedFactors G).map Polynomial.natDegree).count d
    rw [Finset.filter_val, hPG_val, Multiset.count_map]
    congr 1
    ext P
    simp only [Multiset.count_filter, eq_comm]
  let e_d (d : ℕ) : Fin (m.count d) ≃ ↥(P_G.filter fun P => P.natDegree = d) :=
    (finCongr (hcard_d d).symm).trans (Finset.equivFin _).symm
  let lab : ↥(mLabels m) ≃ ↥P_G :=
    { toFun := fun x =>
        let hlt : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
        let p := e_d x.1.1 ⟨x.1.2, hlt⟩
        ⟨p.1, (mem_filter.mp p.2).1⟩
      invFun := fun q =>
        let d := q.1.natDegree
        let q' : ↥(P_G.filter fun P => P.natDegree = d) := ⟨q.1, mem_filter.mpr ⟨q.2, rfl⟩⟩
        let i := (e_d d).symm q'
        ⟨(d, i.1), (mem_mLabels m (d, i.1)).mpr i.2⟩
      left_inv := fun x => by
        rcases x with ⟨⟨d, k⟩, hx⟩
        dsimp only
        have hlt : k < m.count d := (mem_mLabels m (d, k)).mp hx
        have hdeg : (e_d d ⟨k, hlt⟩).1.natDegree = d := (mem_filter.mp (e_d d ⟨k, hlt⟩).2).2
        apply Subtype.ext
        ext
        · exact hdeg
        · dsimp only
          have hcast : ∀ (d' : ℕ) (h : d' = d) (q : ↥(P_G.filter fun P => P.natDegree = d'))
              (q0 : ↥(P_G.filter fun P => P.natDegree = d)), q.1 = q0.1 →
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
  have he_deg : ∀ x : ↥(mLabels m), (lab x).1.natDegree = x.1.1 := fun x => by
    dsimp only [lab]
    exact (mem_filter.mp (e_d x.1.1 ⟨x.1.2, (mem_mLabels m x.1).mp x.2⟩).2).2
  let Φ : Finset ↥(mLabels m) → Polynomial F := fun S => ∏ x ∈ S, (lab x).1
  have hΦ_eq : ∀ S : Finset ↥(mLabels m), Φ S = ∏ P ∈ S.image (fun x => (lab x).1), P := fun S => by
    dsimp only [Φ]
    rw [prod_image fun x₁ _ x₂ _ h => lab.injective (Subtype.ext h)]
  have hΦ_info : ∀ S : Finset ↥(mLabels m),
      Φ S ∈ (DswCartierPellet.dswUpto n).filter (· ∣ G) ∧
      (Φ S).natDegree = ∑ x ∈ S, x.1.1 ∧
      (normalizedFactors (G / Φ S)).card = Sᶜ.card ∧
      ((∀ x ∈ S, dY < mWt n m x) ↔
        ∀ j ∈ DswLeastPrime.degType (Φ S), dY < (j : ℝ) / n) := by
    intro S
    let T : Finset (Polynomial F) := S.image (fun x => (lab x).1)
    have hTsub : T ⊆ P_G := fun P hP => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hP
      exact (lab x).2
    have hTmi : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(hPG_info P (hTsub hP)).1, (hPG_info P (hTsub hP)).2.1⟩
    have hCmi : ∀ P ∈ P_G \ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(hPG_info P (sdiff_subset hP)).1, (hPG_info P (sdiff_subset hP)).2.1⟩
    have hΦT : Φ S = ∏ P ∈ T, P := hΦ_eq S
    obtain ⟨hTm, hTdeg⟩ := prod_irred_monic hTmi
    obtain ⟨hCm, _⟩ := prod_irred_monic hCmi
    have hmul : (∏ P ∈ T, P) * (∏ P ∈ P_G \ T, P) = G := by
      rw [mul_comm, Finset.prod_sdiff hTsub, hPG_prod]
    have hTdvd : Φ S ∣ G := by rw [hΦT]; exact ⟨∏ P ∈ P_G \ T, P, hmul.symm⟩
    have hTdeg_le : (Φ S).natDegree ≤ n := hg ▸ natDegree_le_of_dvd hTdvd hG.ne_zero
    have hmem : Φ S ∈ (DswCartierPellet.dswUpto n).filter (· ∣ G) :=
      mem_filter.mpr ⟨DswLeastPrime.mem_dswUpto_iff.mpr ⟨hΦT ▸ hTm, hTdeg_le⟩, hTdvd⟩
    have hdeg_eq : (Φ S).natDegree = ∑ x ∈ S, x.1.1 := by
      rw [hΦT, hTdeg, sum_image fun x₁ _ x₂ _ h => lab.injective (Subtype.ext h)]
      exact sum_congr rfl fun x _ => he_deg x
    have hdiv_eq : G / Φ S = ∏ P ∈ P_G \ T, P := by
      rw [hΦT, ← hmul]
      have hmod : ((∏ P ∈ T, P) * (∏ P ∈ P_G \ T, P)) % (∏ P ∈ T, P) = 0 :=
        EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
      have hdm := EuclideanDomain.div_add_mod ((∏ P ∈ T, P) * (∏ P ∈ P_G \ T, P)) (∏ P ∈ T, P)
      rw [hmod, add_zero] at hdm
      exact mul_left_cancel₀ hTm.ne_zero hdm
    obtain ⟨hCsq, hCpr⟩ := prod_irred_squarefree_and_pr hCmi
    have hCcard : (normalizedFactors (G / Φ S)).card = (P_G \ T).card := by
      rw [hdiv_eq]
      have hnd := (squarefree_iff_nodup_normalizedFactors hCm.ne_zero).mp hCsq
      have hval : (pr (∏ P ∈ P_G \ T, P)).val = normalizedFactors (∏ P ∈ P_G \ T, P) :=
        Multiset.dedup_eq_self.mpr hnd
      rw [← hval, hCpr]
      rfl
    have hScard : (P_G \ T).card = Sᶜ.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, card_compl]
      have hPGc : P_G.card = Fintype.card ↥(mLabels m) := by
        rw [Fintype.card_coe, card_mLabels]
        have h1 : m.card = (normalizedFactors G).card := Multiset.card_map _ _
        rw [h1, ← hPG_val]
        rfl
      have hTc : T.card = S.card :=
        card_image_of_injective S fun x₁ x₂ h => lab.injective (Subtype.ext h)
      omega
    have hpr : pr (Φ S) = T := by
      rw [hΦT]
      exact (prod_irred_squarefree_and_pr hTmi).2
    refine ⟨hmem, hdeg_eq, hCcard.trans hScard, ?_⟩
    constructor
    · intro h j hj
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hj
      have hPT : P ∈ T := by rw [← hpr]; exact Multiset.mem_toFinset.mpr hP
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hPT
      rw [he_deg]
      exact h x hx
    · intro h x hx
      have hPT : (lab x).1 ∈ T := mem_image_of_mem (fun x => (lab x).1) hx
      rw [← hpr] at hPT
      apply h x.1.1
      exact Multiset.mem_map.mpr ⟨(lab x).1, Multiset.mem_toFinset.mp hPT, he_deg x⟩
  -- 闭区间筛选之外的项已有零权重，包含右端点也不会改变和。
  unfold T0 BoxBase.Z_real
  trans ∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ G),
    BoxBase.mark n l e dY D * (-1 : ℝ) ^ (normalizedFactors (G / D)).card
  · refine sum_bij (fun S _ => Φ S) ?_ ?_ ?_ ?_
    · intro S _
      exact (hΦ_info S).1
    · intro S₁ _ S₂ _ heq
      have hT1sub : S₁.image (fun x => (lab x).1) ⊆ P_G := fun P hP => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hP; exact (lab x).2
      have hT2sub : S₂.image (fun x => (lab x).1) ⊆ P_G := fun P hP => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hP; exact (lab x).2
      have h1 := (prod_irred_squarefree_and_pr fun P hP =>
        ⟨(hPG_info P (hT1sub hP)).1, (hPG_info P (hT1sub hP)).2.1⟩).2
      have h2 := (prod_irred_squarefree_and_pr fun P hP =>
        ⟨(hPG_info P (hT2sub hP)).1, (hPG_info P (hT2sub hP)).2.1⟩).2
      rw [← hΦ_eq S₁] at h1
      rw [← hΦ_eq S₂] at h2
      have himg : S₁.image (fun x => (lab x).1) = S₂.image (fun x => (lab x).1) := by
        rw [← h1, ← h2, heq]
      ext x
      have hx_iff : ∀ S : Finset ↥(mLabels m), x ∈ S ↔ (lab x).1 ∈ S.image (fun y => (lab y).1) :=
        fun S => ⟨fun hx => mem_image_of_mem _ hx, fun hx => by
          obtain ⟨y, hy, he⟩ := mem_image.mp hx
          have : y = x := lab.injective (Subtype.ext he)
          exact this ▸ hy⟩
      rw [hx_iff S₁, hx_iff S₂, himg]
    · intro D hD
      obtain ⟨hDu, hDdvd⟩ := mem_filter.mp hD
      obtain ⟨hDm, _⟩ := DswLeastPrime.mem_dswUpto_iff.mp hDu
      have hDsq : Squarefree D := hsq.squarefree_of_dvd hDdvd
      have hprsub : pr D ⊆ P_G := fun P hP => by
        obtain ⟨⟨hPm, hPi⟩, hPd⟩ := (mem_pr hDm.ne_zero).mp hP
        exact Multiset.mem_toFinset.mpr ((mem_pr hG.ne_zero).mpr ⟨⟨hPm, hPi⟩, hPd.trans hDdvd⟩ |> Multiset.mem_toFinset.mp)
      let S : Finset ↥(mLabels m) := univ.filter fun x => (lab x).1 ∈ pr D
      refine ⟨S, mem_univ S, ?_⟩
      have himg : S.image (fun x => (lab x).1) = pr D := by
        ext P
        simp only [S, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hP
          refine ⟨lab.symm ⟨P, hprsub hP⟩, ?_, ?_⟩
          · simpa only [Equiv.apply_symm_apply] using hP
          · exact congrArg Subtype.val (Equiv.apply_symm_apply lab ⟨P, hprsub hP⟩)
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
      obtain ⟨_, hdeg, hcard, htag⟩ := hΦ_info S
      have hwt : (∑ x ∈ S, mWt n m x) = ((Φ S).natDegree : ℝ) / n := by
        simp only [mWt, ← sum_div, ← Nat.cast_sum, hdeg]
      unfold BoxBase.mark
      rw [hwt, hcard]
      have hvalid : ((∀ x ∈ S, dY < mWt n m x) ∧ ((Φ S).natDegree : ℝ) / n ∈ Set.Ico l e) ↔
          (((Φ S).natDegree : ℝ) / n ∈ Set.Ico l e ∧
            ∀ j ∈ DswLeastPrime.degType (Φ S), dY < (j : ℝ) / n) :=
        ⟨fun h => ⟨h.2, htag.mp h.1⟩, fun h => ⟨htag.mpr h.2, h.1⟩⟩
      by_cases h : (∀ x ∈ S, dY < mWt n m x) ∧ ((Φ S).natDegree : ℝ) / n ∈ Set.Ico l e
      · rw [if_pos h, if_pos (hvalid.mp h)]
      · rw [if_neg h, if_neg (mt hvalid.mpr h), zero_mul]
  · symm
    refine sum_subset ?_ ?_
    · intro D hD
      obtain ⟨hd, hdv, _⟩ := mem_filter.mp hD
      exact mem_filter.mpr ⟨hd, hdv⟩
    · intro D hD hnot
      obtain ⟨hd, hdv⟩ := mem_filter.mp hD
      have hx : (D.natDegree : ℝ) / n ∉ Set.Ico l e := by
        intro h
        exact hnot (mem_filter.mpr ⟨hd, hdv, (le_div_iff₀ hn_pos).mp h.1,
          ((div_lt_iff₀ hn_pos).mp h.2).le⟩)
      unfold BoxBase.mark
      simp only [hx, false_and, ↓reduceIte, zero_mul]

end
end BoxBase
