import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Conjectures.TwinPrimes.OddtwinBoxMinimumTube
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail

section CombinatoricsAndBridge

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinEightTail
open scoped Classical

namespace EightSecondProof

noncomputable section

def mLabels (m : Multiset ℕ) : Finset (ℕ × ℕ) :=
  m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d, i)

def mWt (n : ℕ) (m : Multiset ℕ) (x : ↥(mLabels m)) : ℝ := (x.1.1 : ℝ) / (n : ℝ)

lemma mem_mLabels (m : Multiset ℕ) (x : ℕ × ℕ) :
    x ∈ mLabels m ↔ x.2 < m.count x.1 := by
  rcases x with ⟨d, i⟩
  simp only [mLabels, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨d', _, i', hi', rfl, rfl⟩
    exact hi'
  · intro hi
    exact ⟨d, Multiset.count_pos.mp (by omega), i, hi, rfl, rfl⟩

lemma card_mLabels (m : Multiset ℕ) : (mLabels m).card = m.card := by
  have hdisj : (m.toFinset : Set ℕ).PairwiseDisjoint
      fun d => (Finset.range (m.count d)).image fun i => (d, i) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp h1
    obtain ⟨i₂, _, heq⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj heq).1.symm
  rw [mLabels, card_biUnion hdisj]
  have hterm : ∀ d ∈ m.toFinset, ((Finset.range (m.count d)).image fun i => (d, i)).card = m.count d :=
    fun d _ => by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_range]
  rw [sum_congr rfl hterm]
  exact Multiset.toFinset_sum_count_eq m

lemma sqfree_Z_eq_sum_slices {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1 / 2) (hbpos : 0 < b)
    {n u₀ u₁ : ℕ} (hn : 1 ≤ n)
    (hu0 : u₀ = ⌈a * (n : ℝ)⌉₊)
    (hu1 : u₁ = ⌈b * (n : ℝ)⌉₊ - 1)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    (∑ S : Finset ↥(mLabels (DswLeastPrime.degType Y)),
      let t := ∑ a ∈ S, mWt n (DswLeastPrime.degType Y) a
      if t ∈ Set.Ico a b then (if t = 1/2 then (1 : ℝ)/2 else 1) * (t - 425/1000) * (-1 : ℝ) ^ Sᶜ.card else 0) =
    ∑ u' ∈ Icc u₀ u₁, ((u' : ℝ) / (n : ℝ) - 425/1000) *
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
  let e : ↥(mLabels m) ≃ ↥P_Y :=
    { toFun := fun x =>
        let hlt : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
        let p := e_d x.1.1 ⟨x.1.2, hlt⟩
        ⟨p.1, (mem_filter.mp p.2).1⟩
      invFun := fun q =>
        let d := q.1.natDegree
        let q' : ↥(P_Y.filter fun P => P.natDegree = d) := ⟨q.1, mem_filter.mpr ⟨q.2, rfl⟩⟩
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
  have he_deg : ∀ x : ↥(mLabels m), (e x).1.natDegree = x.1.1 := fun x => by
    dsimp only [e]
    exact (mem_filter.mp (e_d x.1.1 ⟨x.1.2, (mem_mLabels m x.1).mp x.2⟩).2).2
  let Φ : Finset ↥(mLabels m) → Polynomial F := fun S => ∏ x ∈ S, (e x).1
  have hΦ_eq : ∀ S : Finset ↥(mLabels m), Φ S = ∏ P ∈ S.image (fun x => (e x).1), P := fun S => by
    dsimp only [Φ]
    rw [prod_image fun x₁ _ x₂ _ h => e.injective (Subtype.ext h)]
  have hΦ_info : ∀ S : Finset ↥(mLabels m),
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
      have hPYc : P_Y.card = Fintype.card ↥(mLabels m) := by
        rw [Fintype.card_coe, card_mLabels]
        have h1 : m.card = (normalizedFactors Y).card := Multiset.card_map _ _
        rw [h1, ← hPY_val]
        rfl
      have hTc : T.card = S.card :=
        card_image_of_injective S fun x₁ x₂ h => e.injective (Subtype.ext h)
      omega
    exact ⟨hmem, hdeg_eq, hCcard.trans hScard⟩
  have hsum_div :
      (∑ S : Finset ↥(mLabels m),
        let t := ∑ a ∈ S, mWt n m a
        if t ∈ Set.Ico a b then (if t = 1/2 then (1 : ℝ)/2 else 1) * (t - 425/1000) * (-1 : ℝ) ^ Sᶜ.card else 0) =
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y),
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico a b then
          ((D.natDegree : ℝ) / (n : ℝ) - 425/1000) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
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
      have hx_iff : ∀ S : Finset ↥(mLabels m), x ∈ S ↔ (e x).1 ∈ S.image (fun y => (e y).1) :=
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
      let S : Finset ↥(mLabels m) := univ.filter fun x => (e x).1 ∈ pr D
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
      have ht_eq : (∑ a ∈ S, mWt n m a) = ((Φ S).natDegree : ℝ) / (n : ℝ) := by
        simp only [mWt, ← sum_div, ← Nat.cast_sum, hdeg_eq]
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
          ((D.natDegree : ℝ) / (n : ℝ) - 425/1000) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
        else 0) =
      ∑ D ∈ ((DswCartierPellet.dswUpto n).filter (· ∣ Y)).filter (fun D => D.natDegree ∈ Icc u₀ u₁),
        ((D.natDegree : ℝ) / (n : ℝ) - 425/1000) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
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

lemma Z_real_eq_sum_slices {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {b : ℝ} (hb : b < 1 / 2)
    {n u₀ m : ℕ} (hn : 1 ≤ n) (hm_le : (m : ℝ) ≤ b * (n : ℝ)) (Y : Polynomial F) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    DswLeastPrime.Z_real ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) n Y =
    ∑ u' ∈ Icc u₀ m,
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
        (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold DswLeastPrime.Z_real
  trans ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree ∈ Icc u₀ m),
      (if 2 * D.natDegree = n then (1 / 2 : ℝ) else 1) *
        (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext D
    simp only [mem_filter, mem_Icc, div_mul_cancel₀ _ hn_pos.ne', Nat.cast_le]
  have hmaps : ∀ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree ∈ Icc u₀ m),
      D.natDegree ∈ Icc u₀ m := fun D hD => (mem_filter.mp hD).2.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u' hu' => ?_
  have hfib_eq : ((DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree ∈ Icc u₀ m)).filter
      (fun D => D.natDegree = u') =
      (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u') := by
    ext D
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hu'⟩, h3⟩
  rw [hfib_eq]
  refine sum_congr rfl fun D hD => ?_
  have hDdeg : D.natDegree = u' := (mem_filter.mp hD).2.2
  have hu'm : u' ≤ m := (mem_Icc.mp hu').2
  have hne : 2 * D.natDegree ≠ n := by
    have h1 : (D.natDegree : ℝ) ≤ b * (n : ℝ) :=
      (by exact_mod_cast (hDdeg ▸ hu'm) : (D.natDegree : ℝ) ≤ (m : ℝ)).trans hm_le
    intro heq
    have h2 : (2 : ℝ) * (D.natDegree : ℝ) = (n : ℝ) := by exact_mod_cast heq
    have hstrict := h1.trans_lt (mul_lt_mul_of_pos_right hb hn_pos)
    linarith only [hstrict, h2]
  simp only [hne, ↓reduceIte, one_mul]

lemma avoid_le_sing_ratio {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (ho : Odd (Fintype.card F)) {h : Polynomial F} (hh : h ≠ 0) (y : ℕ) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    ((y : ℝ) + 1) ^ 2 * OddGoldbach.avoid y h ≤ TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F) := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  rw [← DswCartierPellet.dswDensity_eq_avoid]
  have hset : (DswCartierPellet.dswUpto y).filter Irreducible = TubeSieve.primes F y := by
    ext P
    simp only [mem_filter, TubeSieve.primes, DswLeastPrime.mem_dswUpto_iff, FqtShort.mem_upto]
  have hprod : DswCartierPellet.dswDensity y h = ∏ P ∈ TubeSieve.primes F y, (1 - TubeSieve.p₂ h P) := by
    unfold DswCartierPellet.dswDensity
    refine Finset.prod_congr hset fun P _ => ?_
    unfold TubeSieve.p₂ TubeSieve.p₁ FqtShort.normP FqtShort.orderF
    by_cases hd : P ∣ h
    · rw [ite_eq_left hd, ite_eq_left hd, one_div]; rfl
    · rw [ite_eq_right hd, ite_eq_right hd, div_eq_mul_inv]; rfl
  rw [hprod]
  exact TubeSieve.prod_two ho hh y

lemma monics_eq_mon {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p) (n : ℕ) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    (OddGoldbach.monics n : Finset (Polynomial F)) = FqtShort.mon F n := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  ext X
  rw [OddGoldbach.mem_monics, FqtShort.mem_mon]

lemma dswRough_iff_rough_shape {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {y n : ℕ} {X Y : Polynomial F} (hXm : X.Monic) (hYm : Y.Monic) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    DswCartierPellet.dswRough y (X * Y) ↔
      Squarefree (X * Y) ∧
      (∀ j ∈ TubeSieve.shape X, y < j) ∧
      (∀ j ∈ TubeSieve.shape Y, y < j) := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hrough_char : ∀ (A : Polynomial F), A.Monic →
      ((∀ P ∈ DswCartierPellet.dswUpto y, Irreducible P → ¬ P ∣ A) ↔
      (∀ j ∈ TubeSieve.shape A, y < j)) := by
    intro A hAm
    constructor
    · intro hr j hj
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hj
      obtain ⟨⟨hPm, hPi⟩, hPd⟩ := (mem_pr hAm.ne_zero).mp (Multiset.mem_toFinset.mpr hP)
      by_contra hle
      exact hr P (DswLeastPrime.mem_dswUpto_iff.mpr ⟨hPm, by omega⟩) hPi hPd
    · intro hj P hPu hPi hPd
      obtain ⟨hPm, hPdeg⟩ := DswLeastPrime.mem_dswUpto_iff.mp hPu
      have hPmem : P ∈ normalizedFactors A :=
        Multiset.mem_toFinset.mp ((mem_pr hAm.ne_zero).mpr ⟨⟨hPm, hPi⟩, hPd⟩)
      have hlt := hj P.natDegree (Multiset.mem_map.mpr ⟨P, hPmem, rfl⟩)
      omega
  unfold DswCartierPellet.dswRough
  constructor
  · rintro ⟨hsq, hr⟩
    refine ⟨hsq, (hrough_char X hXm).mp fun P hPu hPi hPX => hr P hPu hPi (dvd_mul_of_dvd_left hPX Y),
      (hrough_char Y hYm).mp fun P hPu hPi hPY => hr P hPu hPi (dvd_mul_of_dvd_right hPY X)⟩
  · rintro ⟨hsq, hX, hY⟩
    refine ⟨hsq, fun P hPu hPi hPXY => ?_⟩
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi).dvd_or_dvd hPXY with hPX | hPY
    · exact (hrough_char X hXm).mpr hX P hPu hPi hPX
    · exact (hrough_char Y hYm).mpr hY P hPu hPi hPY

end

end EightSecondProof

end CombinatoricsAndBridge
