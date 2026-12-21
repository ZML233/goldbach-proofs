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
import Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond.Tail
import Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond.Subband

section CombinatoricsAndBridge

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinPeelTail
open scoped Classical

namespace OddtwinPeelSecond

noncomputable section

private lemma abel_sum_Icc (g : ℕ → ℝ) (n u₀ u₁ : ℕ) (hle : u₀ ≤ u₁) :
    (∑ u' ∈ Icc u₀ u₁, ((u' : ℝ) / (n : ℝ)) * g u') =
      ((u₁ : ℝ) / (n : ℝ)) * (∑ u' ∈ Icc u₀ u₁, g u') -
      (1 / (n : ℝ)) * ∑ m ∈ Ico u₀ u₁, (∑ u' ∈ Icc u₀ m, g u') := by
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
    ring

private def mLabels (m : Multiset ℕ) : Finset (ℕ × ℕ) :=
  m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d, i)

private def mWt (n : ℕ) (m : Multiset ℕ) (x : ↥(mLabels m)) : ℝ := (x.1.1 : ℝ) / (n : ℝ)

private lemma mem_mLabels (m : Multiset ℕ) (x : ℕ × ℕ) :
    x ∈ mLabels m ↔ x.2 < m.count x.1 := by
  rcases x with ⟨d, i⟩
  simp only [mLabels, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨d', _, i', hi', rfl, rfl⟩
    exact hi'
  · intro hi
    exact ⟨d, Multiset.count_pos.mp (by omega), i, hi, rfl, rfl⟩

private lemma card_mLabels (m : Multiset ℕ) : (mLabels m).card = m.card := by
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

private lemma abs_peeled_le (n : ℕ) (m : Multiset ℕ) :
    |(if ∃ i : ↥(mLabels m), mWt n m i < 41 / 162 then
        let T := ∑ S : Finset ↥(mLabels m),
          let t := ∑ a ∈ S, mWt n m a
          if t ≤ 1 / 2 then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * (-1 : ℝ) ^ S.card else 0
        3 * (if m.card = 1 then (1 : ℝ) else 0) - (T + 1 - (-1 : ℝ) ^ m.card)
      else 0)| ≤ 6 * (2 : ℝ) ^ m.card := by
  by_cases hex : ∃ i : ↥(mLabels m), mWt n m i < 41 / 162
  · rw [ite_eq_left hex]
    dsimp only
    set T := ∑ S : Finset ↥(mLabels m),
      let t := ∑ a ∈ S, mWt n m a
      if t ≤ 1 / 2 then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * (-1 : ℝ) ^ S.card else 0
    have hT : |T| ≤ (2 : ℝ) ^ m.card := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ S : Finset ↥(mLabels m),
          |(let t := ∑ a ∈ S, mWt n m a
            if t ≤ 1 / 2 then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * (-1 : ℝ) ^ S.card else 0)| ≤ 1 := by
        intro S
        dsimp only
        split_ifs <;> norm_num
      refine (sum_le_sum fun S _ => hpt S).trans ?_
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels, nsmul_eq_mul, mul_one]
      norm_cast
    have hp1 : |(if m.card = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hpar : |(-1 : ℝ) ^ m.card| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ m.card := one_le_pow₀ (by norm_num)
    have htri : |3 * (if m.card = 1 then (1 : ℝ) else 0) - (T + 1 - (-1 : ℝ) ^ m.card)| ≤
        3 * |(if m.card = 1 then (1 : ℝ) else 0)| + |T| + 1 + |(-1 : ℝ) ^ m.card| := by
      have h1 := abs_sub (3 * (if m.card = 1 then (1 : ℝ) else 0)) (T + 1 - (-1 : ℝ) ^ m.card)
      have h2 := abs_sub (T + 1) ((-1 : ℝ) ^ m.card)
      have h3 := abs_add_le T 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
      rw [abs_one] at h3
      linarith
    linarith
  · rw [ite_eq_right hex, abs_zero]
    positivity

private lemma abs_Z_Ioc_le (n : ℕ) (m : Multiset ℕ) :
    |∑ S : Finset ↥(mLabels m),
        let t := ∑ a ∈ S, mWt n m a
        if t ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then id t * (-1 : ℝ) ^ Sᶜ.card else 0| ≤
      (2 : ℝ) ^ m.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ S : Finset ↥(mLabels m),
      |(let t := ∑ a ∈ S, mWt n m a
        if t ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then id t * (-1 : ℝ) ^ Sᶜ.card else 0)| ≤ 1 := by
    intro S
    dsimp only
    split_ifs with ht
    · obtain ⟨h1, h2⟩ := ht
      rw [id_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_le]
      constructor <;> linarith
    · norm_num
  refine (sum_le_sum fun S _ => hpt S).trans ?_
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels, nsmul_eq_mul, mul_one]
  norm_cast

private lemma exists_label_iff {n : ℕ} (hn : 0 < n) (m : Multiset ℕ) (d : ℝ) :
    (∃ i : ↥(mLabels m), mWt n m i < d) ↔ (∃ j ∈ m, (j : ℝ) < d * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨⟨⟨j, k⟩, hjk⟩, hlt⟩
    have hjc : k < m.count j := (mem_mLabels m (j, k)).mp hjk
    have hjm : j ∈ m := Multiset.count_pos.mp (by omega)
    exact ⟨j, hjm, (div_lt_iff₀ hn_pos).mp hlt⟩
  · rintro ⟨j, hjm, hlt⟩
    have hpos : 0 < m.count j := Multiset.count_pos.mpr hjm
    refine ⟨⟨(j, 0), (mem_mLabels m (j, 0)).mpr hpos⟩, ?_⟩
    exact (div_lt_iff₀ hn_pos).mpr hlt

private lemma sqfree_Z_eq_sum_slices {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n u₀ u₁ : ℕ} (hn : 1 ≤ n)
    (hu0 : u₀ = ⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ + 1)
    (hu1 : u₁ = ⌊(10 : ℝ) / 27 * (n : ℝ)⌋₊)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    (∑ S : Finset ↥(mLabels (DswLeastPrime.degType Y)),
      let t := ∑ a ∈ S, mWt n (DswLeastPrime.degType Y) a
      if t ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then id t * (-1 : ℝ) ^ Sᶜ.card else 0) =
    ∑ u' ∈ Icc u₀ u₁, ((u' : ℝ) / (n : ℝ)) *
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
        (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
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
        if t ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then id t * (-1 : ℝ) ^ Sᶜ.card else 0) =
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y),
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then
          ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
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
      rw [ht_eq, hcard_eq, id_eq]
  rw [hsum_div]
  have hIoc_iff : ∀ u' : ℕ,
      ((u' : ℝ) / (n : ℝ)) ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) ↔ u' ∈ Icc u₀ u₁ := by
    intro u'
    rw [Set.mem_Ioc, mem_Icc, hu0, hu1, lt_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, Nat.le_floor h2⟩
      have hlt : ⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ < u' := by
        have hfl : (⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ : ℝ) ≤ (17 : ℝ) / 50 * (n : ℝ) :=
          Nat.floor_le (by positivity)
        have hstrict : (⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ : ℝ) < (u' : ℝ) := hfl.trans_lt h1
        exact_mod_cast hstrict
      omega
    · rintro ⟨h1, h2⟩
      have hlt1 : (17 : ℝ) / 50 * (n : ℝ) < (⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle1 : ((⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (u' : ℝ) := by exact_mod_cast h1
      have hle2 : (u' : ℝ) ≤ (⌊(10 : ℝ) / 27 * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast h2
      have hfl2 : (⌊(10 : ℝ) / 27 * (n : ℝ)⌋₊ : ℝ) ≤ (10 : ℝ) / 27 * (n : ℝ) :=
        Nat.floor_le (by positivity)
      push_cast at hle1
      exact ⟨by linarith, by linarith⟩
  have hfilt :
      (∑ D ∈ (DswCartierPellet.dswUpto n).filter (· ∣ Y),
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then
          ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
        else 0) =
      ∑ D ∈ ((DswCartierPellet.dswUpto n).filter (· ∣ Y)).filter (fun D => D.natDegree ∈ Icc u₀ u₁),
        ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
    symm
    rw [sum_filter]
    symm
    refine sum_congr rfl fun D _ => ?_
    by_cases hc : D.natDegree ∈ Icc u₀ u₁
    · rw [ite_eq_left ((hIoc_iff D.natDegree).mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt (hIoc_iff D.natDegree).mp hc), ite_eq_right hc]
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

private lemma Z_real_eq_sum_slices {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n u₀ m : ℕ} (hn : 1 ≤ n) (hm_le : (m : ℝ) ≤ (10 : ℝ) / 27 * (n : ℝ)) (Y : Polynomial F) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    DswLeastPrime.Z_real ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) n Y =
    ∑ u' ∈ Icc u₀ m,
      ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
        (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold DswLeastPrime.Z_real
  have hset : (DswCartierPellet.dswUpto n).filter
      (fun D => D ∣ Y ∧ (u₀ : ℝ) / n * n ≤ D.natDegree ∧ (D.natDegree : ℝ) ≤ (m : ℝ) / n * n) =
      (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree ∈ Icc u₀ m) := by
    ext D
    simp only [mem_filter, mem_Icc, div_mul_cancel₀ _ hn_pos.ne', Nat.cast_le]
  trans ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree ∈ Icc u₀ m),
      (if 2 * D.natDegree = n then (1/2:ℝ) else 1) * (-1:ℝ) ^ (normalizedFactors (Y / D)).card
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
    have h1 : (D.natDegree : ℝ) ≤ (10 : ℝ) / 27 * (n : ℝ) :=
      (by exact_mod_cast (hDdeg ▸ hu'm) : (D.natDegree : ℝ) ≤ (m : ℝ)).trans hm_le
    intro heq
    have h2 : (2 : ℝ) * (D.natDegree : ℝ) = (n : ℝ) := by exact_mod_cast heq
    linarith
  rw [ite_eq_right hne, one_mul]

private lemma avoid_le_sing_ratio {F : Type} [Field F] [Fintype F] [CharP F 3]
    (ho : Odd (Fintype.card F)) {h : Polynomial F} (hh : h ≠ 0) (y : ℕ) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    ((y : ℝ) + 1) ^ 2 * OddGoldbach.avoid y h ≤ TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F) := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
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

private lemma monics_eq_mon {F : Type} [Field F] [Fintype F] [CharP F 3] (n : ℕ) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    (OddGoldbach.monics n : Finset (Polynomial F)) = FqtShort.mon F n := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  ext X
  rw [OddGoldbach.mem_monics, FqtShort.mem_mon] <;> rfl

private lemma dswRough_iff_rough_shape {F : Type} [Field F] [Fintype F] [CharP F 3]
    {y n : ℕ} {X Y : Polynomial F} (hXm : X.Monic) (hYm : Y.Monic) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    DswCartierPellet.dswRough y (X * Y) ↔
      Squarefree (X * Y) ∧
      (∀ j ∈ TubeSieve.shape X, y < j) ∧
      (∀ j ∈ TubeSieve.shape Y, y < j) := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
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

end OddtwinPeelSecond

end CombinatoricsAndBridge

theorem Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3],
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
      if ∃ i : ↥(labels m), wt n m i < 41/162 then
        let T := ∑ S : Finset ↥(labels m),
          let t := ∑ a ∈ S, wt n m a
          if t≤1/2 then (if t=1/2 then (1:ℝ)/2 else 1)*(-1:ℝ)^S.card else 0
        3*p1 m - (T+1-(-1:ℝ)^m.card)
      else 0
    vanish (fun κ n s h => emp κ n s h (peeled n) (Z n (Set.Ioc (17/50) (10/27)) id))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish p1 peeled ε hε
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h2)
    omega
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hsing_eq : ∀ h : Polynomial F, sing h = TubeSieve.sing h := fun h =>
    TubeSieve.series_eq h
  have hpeel_bound : ∀ n m, |peeled n m| ≤ 6 * (2 : ℝ) ^ m.card := fun n m =>
    OddtwinPeelSecond.abs_peeled_le n m
  have hZeq (n : ℕ) (m : Multiset ℕ) : Z n (Set.Ioc (17 / 50) (10 / 27)) id m =
        ∑ S : Finset ↥(OddtwinPeelSecond.mLabels m),
          let t := ∑ a ∈ S, OddtwinPeelSecond.mWt n m a
          if t ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27) then id t * (-1 : ℝ) ^ Sᶜ.card else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [wt, OddtwinPeelSecond.mWt]
      by_cases ht : (∑ a ∈ S, (a.1.1 : ℝ) / (n : ℝ)) ∈ Set.Ioc ((17 : ℝ) / 50) ((10 : ℝ) / 27)
      · simp only [ht, ↓reduceIte]
        symm
        apply @ite_eq_left
        exact ht
      · simp only [ht, ↓reduceIte]
        symm
        apply @ite_eq_right
        exact ht
  have hZ_bound : ∀ n m, |Z n (Set.Ioc (17 / 50) (10 / 27)) id m| ≤ (2 : ℝ) ^ m.card := fun n m => by
    rw [hZeq]
    exact OddtwinPeelSecond.abs_Z_Ioc_le n m
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinPeelTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := peeled) (g := fun n => Z n (Set.Ioc (17 / 50) (10 / 27)) id)
      hpeel_bound hZ_bound (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    OddtwinPeelSecond.target_real_subband_bound_96 (41 / 162) (17 / 50) (10 / 27) ε_b
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100)] with n htail_n hn
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  have hsum_mon :
      emp κ n s h (peeled n) (Z n (Set.Ioc (17 / 50) (10 / 27)) id) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then peeled n (TubeSieve.shape X) * Z n (Set.Ioc (17 / 50) (10 / 27)) id (TubeSieve.shape Y)
          else 0 := by
    dsimp only [emp]
    rw [hsing_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
      then peeled n (typ X) * Z n (Set.Ioc (17 / 50) (10 / 27)) id (typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [hsum_mon]
  let M_cut : ℝ := 6 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then peeled n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hpeel_bound n m).trans (by
        unfold M_cut
        exact mul_le_mul_of_nonneg_left hle (by norm_num))
    · norm_num
  -- Split sum into body and tail at `(κ⁻¹ ^ 12) ^ 8`
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) *
            Z n (Set.Ioc (17 / 50) (10 / 27)) id (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then peeled n (TubeSieve.shape X) *
            Z n (Set.Ioc (17 / 50) (10 / 27)) id (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then peeled n (TubeSieve.shape X) * Z n (Set.Ioc (17 / 50) (10 / 27)) id (TubeSieve.shape Y)
        else 0) = bodySum + tailSum := by
    dsimp only [bodySum, tailSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : (Polynomial.C (s : F) * X + h).Monic ∧
        (Polynomial.C (s : F) * X + h).natDegree = n ∧
        Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
        (∀ j ∈ TubeSieve.shape X, y0 < j) ∧
        (∀ j ∈ TubeSieve.shape (Polynomial.C (s : F) * X + h), y0 < j)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hle : (2 : ℝ) ^ (TubeSieve.shape X).card ≤ (κ⁻¹ ^ 12) ^ 8
      · have hnot : ¬ (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := not_lt.mpr hle
        rw [ite_eq_right (fun hc => hnot hc.2.2.2.2.2), add_zero]
        dsimp only [f_norm]
        rw [ite_eq_left hle, mul_div_cancel₀ _ hM_pos.ne']
      · have hgt : (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := lt_of_not_ge hle
        rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hgt⟩]
        dsimp only [f_norm]
        rw [ite_eq_right hle, mul_zero, zero_mul, zero_add]
    · rw [ite_eq_right hcond, ite_eq_right hcond,
        ite_eq_right (fun hc => hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩), add_zero]
  have htail_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum| ≤ ε / 2 := by
    have h1 : |tailSum| ≤ ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
        then |peeled n (TubeSieve.shape X) * Z n (Set.Ioc (17 / 50) (10 / 27)) id (TubeSieve.shape Y)|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  -- Express bodySum via discrete Abel summation on `targetRealSum`
  set u₀ : ℕ := ⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ + 1
  set u₁ : ℕ := ⌊(10 : ℝ) / 27 * (n : ℝ)⌋₊
  have hu0_le_u1 : u₀ ≤ u₁ := by
    have h1 : (17 : ℝ) / 50 * (n : ℝ) + 2 ≤ (10 : ℝ) / 27 * (n : ℝ) := by
      have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    have h2 : (⌊(17 : ℝ) / 50 * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (10 : ℝ) / 27 * (n : ℝ) := by
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (17 : ℝ) / 50 * (n : ℝ))]
    exact Nat.le_floor (by dsimp only [u₀]; rw [Nat.cast_add, Nat.cast_one]; linarith only [h2])
  have hu0_ge : (17 : ℝ) / 50 ≤ (u₀ : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hlt := Nat.lt_floor_add_one ((17 : ℝ) / 50 * (n : ℝ))
    dsimp only [u₀]
    push_cast
    linarith
  have hu1_le : (u₁ : ℝ) / (n : ℝ) ≤ (10 : ℝ) / 27 := by
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (by positivity)
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let slice : ℕ → ℝ := fun u' =>
    ∑ X ∈ OddGoldbach.monics n,
      let Y := DswLeastPrime.dswG (s : F) h X
      if DswCartierPellet.dswRough y0 (X * Y) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
      then f_norm (DswLeastPrime.degType X) *
            ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
              (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
      else 0
  have hbody_eq_abel : bodySum = M_cut * ∑ u' ∈ Finset.Icc u₀ u₁, ((u' : ℝ) / (n : ℝ)) * slice u' := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) *
              Z n (Set.Ioc (17 / 50) (10 / 27)) id (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← OddtwinPeelSecond.monics_eq_mon n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := OddtwinPeelSecond.dswRough_iff_rough_shape (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · obtain ⟨hsq, hrx, hry⟩ := hrough_iff.mp hr
        have hcond : (Polynomial.C (s : F) * X + h).Monic ∧
            (Polynomial.C (s : F) * X + h).natDegree = n ∧
            Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree, y0 < j) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree, y0 < j) :=
          ⟨hGmon.1, hGmon.2, hsq, hrx, hry⟩
        trans M_cut * f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          Z n (Set.Ioc (17 / 50) (10 / 27)) id
            ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact hcond
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          ring
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ¬ ∃ i : ↥(labels ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree)),
              wt n ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) i < 41 / 162 := by
            intro hi
            exact hex ((OddtwinPeelSecond.exists_label_iff hn1 _ (41 / 162)).mp hi)
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm, peeled]
            rw [if_neg hno, zero_div]
            split_ifs <;> rfl
          rw [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ)) := fun hc => hr hc.1
        have hnot : ¬ ((Polynomial.C (s : F) * X + h).Monic ∧
            (Polynomial.C (s : F) * X + h).natDegree = n ∧
            Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree, y0 < j) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree, y0 < j)) :=
          fun hc => hr (hrough_iff.mpr ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
        simp only [hnot, hncond, ↓reduceIte, mul_zero]
    rw [h1]
    congr 1
    have hinner : ∀ X ∈ OddGoldbach.monics n,
        (let Y := DswLeastPrime.dswG (s : F) h X
         if DswCartierPellet.dswRough y0 (X * Y) ∧
             (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
         then f_norm (DswLeastPrime.degType X) *
               Z n (Set.Ioc (17 / 50) (10 / 27)) id (DswLeastPrime.degType Y)
         else 0) =
        ∑ u' ∈ Finset.Icc u₀ u₁, ((u' : ℝ) / (n : ℝ)) *
          (let Y := DswLeastPrime.dswG (s : F) h X
           if DswCartierPellet.dswRough y0 (X * Y) ∧
               (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
           then f_norm (DswLeastPrime.degType X) *
                 ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
                   (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
           else 0) := by
      intro X hX
      dsimp only
      by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
      · rw [if_pos hcond]
        have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
        have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
          (squarefree_mul_iff.mp hcond.1.1).2.2
        have hZ_sl := OddtwinPeelSecond.sqfree_Z_eq_sum_slices hn1 rfl rfl hGmon.1 hGmon.2 hYsq
        rw [hZeq]
        rw [hZ_sl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [if_pos hcond]
        ring
      · rw [if_neg hcond]
        symm
        exact Finset.sum_eq_zero fun u' _ => by rw [if_neg hcond, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [slice]
    rw [Finset.mul_sum]
  have hprefix_eq : ∀ m ∈ Finset.Icc u₀ u₁,
      (∑ u' ∈ Finset.Icc u₀ m, slice u') =
      DswLeastPrime.targetRealSum (41 / 162) ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
        y0 n (s : F) h f_norm := by
    intro m hm
    have hm_le : (m : ℝ) ≤ (10 : ℝ) / 27 * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2 := (div_le_iff₀ hn_pos).mp hu1_le
      linarith
    dsimp only [slice, DswLeastPrime.targetRealSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
        (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < (41 : ℝ) / 162 * (n : ℝ))
    · simp only [if_pos hcond, ← Finset.mul_sum]
      congr 1
      exact (OddtwinPeelSecond.Z_real_eq_sum_slices hn1 hm_le _).symm
    · simp only [if_neg hcond, Finset.sum_const_zero]
  have hprefix_bound : ∀ m ∈ Finset.Icc u₀ u₁,
      |∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
      (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
        (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h := by
    intro m hm
    rw [hprefix_eq m hm]
    have hm_U : (m : ℝ) / (n : ℝ) ≤ (10 : ℝ) / 27 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hn_pos.le).trans hu1_le
    exact hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm
      ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) hu0_ge hm_U
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
    (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hB_nn : 0 ≤ B_val := by
    have ha := (OddGoldbach.avoid_positive y0 h).le
    unfold B_val
    positivity
  have hbody_abs : |bodySum| ≤ M_cut * B_val := by
    rw [hbody_eq_abel, OddtwinPeelSecond.abel_sum_Icc slice n u₀ u₁ hu0_le_u1,
      abs_mul, abs_of_pos hM_pos]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    have htri := abs_sub (((u₁ : ℝ) / (n : ℝ)) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u')
      ((1 / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u')
    have h1 : |((u₁ : ℝ) / (n : ℝ)) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u'| ≤ ((u₁ : ℝ) / (n : ℝ)) * B_val := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hprefix_bound u₁ (Finset.mem_Icc.mpr ⟨hu0_le_u1, le_rfl⟩)) (by positivity)
    have h2 : |(1 / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
        ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
          ((u₁ - u₀ : ℕ) : ℝ) * B_val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm => hprefix_bound m (Finset.Ico_subset_Icc_self hm)).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc
        1 / (n : ℝ) * |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'|
            ≤ 1 / (n : ℝ) * (((u₁ - u₀ : ℕ) : ℝ) * B_val) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
        _ = ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by ring
    have hcoef : ((u₁ : ℝ) / (n : ℝ)) + ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      have hle : ((u₁ - u₀ : ℕ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast Nat.sub_le u₁ u₀
      have hdiv : ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) ≤ (10 : ℝ) / 27 :=
        (div_le_div_of_nonneg_right hle hn_pos.le).trans hu1_le
      linarith
    calc
      _ ≤ ((u₁ : ℝ) / (n : ℝ)) * B_val + ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by linarith
      _ = (((u₁ : ℝ) / (n : ℝ)) + ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ)) * B_val := by ring
      _ ≤ 1 * B_val := mul_le_mul_of_nonneg_right hcoef hB_nn
      _ = B_val := one_mul _
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := OddtwinPeelSecond.avoid_le_sing_ratio ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : M_cut * B_val =
        (6 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        6 * (κ⁻¹ ^ 12) ^ 8 * (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h)
            = (6 * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (6 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (M_cut * B_val) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (6 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (6 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hmul := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hmul
  linarith
