import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

private lemma powerset_filter_card_eq_powersetCard {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) :
    S.powerset.filter (fun T => T.card = k) = S.powersetCard k := by
  ext T
  simp [Finset.mem_powersetCard, Finset.mem_powerset]

private lemma sum_powerset_le_card_eq_sum_range {α : Type*} [DecidableEq α]
    (S : Finset α) (m : ℕ) (f : ℕ → ℝ) :
    ∑ T ∈ S.powerset with T.card ≤ m, f T.card =
      ∑ k ∈ Finset.range (m + 1), (S.card.choose k : ℝ) * f k := by
  have hmaps : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ m),
      T.card ∈ Finset.range (m + 1) := by
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilt : (S.powerset.filter (fun T => T.card ≤ m)).filter (fun T => T.card = k) =
      S.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTS, _⟩, hcard⟩
      exact ⟨hTS, hcard⟩
    · rintro ⟨hTS, hcard⟩
      exact ⟨⟨hTS, hcard.symm ▸ hkm⟩, hcard⟩
  rw [hfilt]
  calc
    ∑ T ∈ S.powersetCard k, f T.card = ∑ _T ∈ S.powersetCard k, f k := by
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]
    _ = ((S.powersetCard k).card : ℝ) * f k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card.choose k : ℝ) * f k := by
      rw [Finset.card_powersetCard]

private lemma sum_alternating_choose_succ (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k =
      (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

lemma bonferroni_even_upper {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ) :
    (if S = ∅ then (1 : ℝ) else 0) ≤
      ∑ T ∈ S.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.powerset_empty]
    rw [Finset.sum_filter]
    simp
  · simp only [hS, ↓reduceIte]
    rw [sum_powerset_le_card_eq_sum_range]
    have hcard_ne : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_ne
    rw [hn, sum_alternating_choose_succ]
    have hpow : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
    exact Nat.cast_nonneg _

private lemma prod_dvd_iff_forall_dvd (P T : Finset ℕ) (m : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hT : T ⊆ P) :
    (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m := by
  constructor
  · intro hd p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) hd
  · revert hT
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro hT hall
      rw [Finset.prod_insert ha]
      have haP : a ∈ P := hT (Finset.mem_insert_self a s)
      have hsP : s ⊆ P := Finset.Subset.trans (Finset.subset_insert a s) hT
      have ha_dvd : a ∣ m := hall a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ m :=
        ih hsP (fun p hp => hall p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes (hP a haP) (hP p (hsP hp))).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma bonferroni_sieve_indicator (P : Finset ℕ) (r : ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (if ∀ p ∈ P, ¬ p ∣ f x then (1 : ℝ) else 0) ≤
      ∑ T ∈ P.powerset with T.card ≤ 2 * r,
        (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ f x then (1 : ℝ) else 0) := by
  set S : Finset ℕ := P.filter fun p => p ∣ f x
  have hS_iff : (∀ p ∈ P, ¬ p ∣ f x) ↔ S = ∅ := by
    simp only [S, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, not_and]
  have h1 : (if ∀ p ∈ P, ¬ p ∣ f x then (1 : ℝ) else 0) = if S = ∅ then (1 : ℝ) else 0 :=
    if_congr hS_iff rfl rfl
  rw [h1]
  refine le_trans (bonferroni_even_upper S r) ?_
  have hfilt : S.powerset.filter (fun T => T.card ≤ 2 * r) =
      (P.powerset.filter (fun T => T.card ≤ 2 * r)).filter
        (fun T => (∏ p ∈ T, p) ∣ f x) := by
    ext T
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
    constructor
    · rintro ⟨hTS, hcard⟩
      have hTP : T ⊆ P := fun p hp => (hTS hp).1
      have hall : ∀ p ∈ T, p ∣ f x := fun p hp => (hTS hp).2
      exact ⟨⟨hTP, hcard⟩, (prod_dvd_iff_forall_dvd P T (f x) hP hTP).mpr hall⟩
    · rintro ⟨⟨hTP, hcard⟩, hdvd⟩
      have hall := (prod_dvd_iff_forall_dvd P T (f x) hP hTP).mp hdvd
      exact ⟨fun p hp => ⟨hTP hp, hall p hp⟩, hcard⟩
  have heq : ∑ T ∈ S.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card =
      ∑ T ∈ P.powerset with T.card ≤ 2 * r,
        (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ f x then (1 : ℝ) else 0) := by
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro T _
    split_ifs <;> ring
  exact le_of_eq heq

private lemma card_succ_mul_sum_powersetCard_le (P : Finset ℕ) (m : ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    ((m + 1 : ℕ) : ℝ) * (∑ T ∈ P.powerset with T.card = m + 1, ∏ p ∈ T, g p) ≤
      (∑ U ∈ P.powerset with U.card = m, ∏ p ∈ U, g p) * (∑ p ∈ P, g p) := by
  have hstep1 :
      ∑ U ∈ P.powerset with U.card = m,
        ∑ p ∈ P with p ∉ U, (∏ q ∈ U, g q) * g p ≤
      (∑ U ∈ P.powerset with U.card = m, ∏ p ∈ U, g p) * (∑ p ∈ P, g p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro U hU
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro p hp _
    have hUP : U ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    exact mul_nonneg (Finset.prod_nonneg fun q hq => hg q (hUP hq)) (hg p hp)
  have hstep2 :
      ((m + 1 : ℕ) : ℝ) * (∑ T ∈ P.powerset with T.card = m + 1, ∏ p ∈ T, g p) =
      ∑ U ∈ P.powerset with U.card = m,
        ∑ p ∈ P with p ∉ U, (∏ q ∈ U, g q) * g p := by
    have hA :
        ∑ U ∈ P.powerset with U.card = m,
          ∑ p ∈ P with p ∉ U, (∏ q ∈ U, g q) * g p =
        ∑ p ∈ P, ∑ U ∈ (P.powerset.filter (fun U => U.card = m)).filter (fun U => p ∉ U),
          (∏ q ∈ U, g q) * g p := by
      trans ∑ U ∈ P.powerset with U.card = m,
          ∑ p ∈ P, if p ∉ U then (∏ q ∈ U, g q) * g p else 0
      · refine Finset.sum_congr rfl ?_
        intro U _
        rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [← Finset.sum_filter]
    have hB :
        ∑ p ∈ P, ∑ U ∈ (P.powerset.filter (fun U => U.card = m)).filter (fun U => p ∉ U),
          (∏ q ∈ U, g q) * g p =
        ∑ p ∈ P, ∑ T ∈ (P.powerset.filter (fun T => T.card = m + 1)).filter (fun T => p ∈ T),
          ∏ q ∈ T, g q := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      refine Finset.sum_nbij (fun U => insert p U) ?_ ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
        rcases hU with ⟨⟨hUP, hcard⟩, hpU⟩
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hp, hUP⟩, ?_⟩, Finset.mem_insert_self p U⟩
        rw [Finset.card_insert_of_notMem hpU, hcard]
      · intro U1 hU1 U2 hU2 heq
        have hp1 : p ∉ U1 := (Finset.mem_filter.mp hU1).2
        have hp2 : p ∉ U2 := (Finset.mem_filter.mp hU2).2
        have h1 := congrArg (fun S => S.erase p) heq
        simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using h1
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
        rcases hT with ⟨⟨hTP, hcard⟩, hpT⟩
        refine ⟨T.erase p, ?_, Finset.insert_erase hpT⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.Subset.trans (Finset.erase_subset p T) hTP, ?_⟩,
          Finset.notMem_erase p T⟩
        rw [Finset.card_erase_of_mem hpT, hcard]
        omega
      · intro U hU
        have hpU : p ∉ U := (Finset.mem_filter.mp hU).2
        rw [Finset.prod_insert hpU, mul_comm]
    have hC :
        ∑ p ∈ P, ∑ T ∈ (P.powerset.filter (fun T => T.card = m + 1)).filter (fun T => p ∈ T),
          ∏ q ∈ T, g q =
        ((m + 1 : ℕ) : ℝ) * (∑ T ∈ P.powerset with T.card = m + 1, ∏ p ∈ T, g p) := by
      trans ∑ p ∈ P, ∑ T ∈ P.powerset with T.card = m + 1,
          if p ∈ T then ∏ q ∈ T, g q else 0
      · refine Finset.sum_congr rfl ?_
        intro p _
        rw [Finset.sum_filter]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hcard : T.card = m + 1 := (Finset.mem_filter.mp hT).2
        rw [← Finset.sum_filter]
        have hPT : P.filter (fun p => p ∈ T) = T := by
          ext p
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hp => hTP hp
        rw [hPT, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hA, hB, hC]
  exact hstep2 ▸ hstep1

lemma sum_powerset_card_mul_le (P : Finset ℕ) (m : ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    (∑ T ∈ P.powerset with T.card = m, ∏ p ∈ T, g p) ≤
      (∑ p ∈ P, g p) ^ m / (m.factorial : ℝ) := by
  suffices hmain :
      (m.factorial : ℝ) * (∑ T ∈ P.powerset with T.card = m, ∏ p ∈ T, g p) ≤
        (∑ p ∈ P, g p) ^ m by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact hmain
  induction m with
  | zero =>
    have hfilt : P.powerset.filter (fun T => T.card = 0) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset P, h⟩⟩
    rw [hfilt]
    simp
  | succ m ih =>
    have hsum_nn : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hg
    have hstep := card_succ_mul_sum_powersetCard_le P m g hg
    calc
      ((m + 1).factorial : ℝ) * (∑ T ∈ P.powerset with T.card = m + 1, ∏ p ∈ T, g p)
          = (m.factorial : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (∑ T ∈ P.powerset with T.card = m + 1, ∏ p ∈ T, g p)) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
      _ ≤ (m.factorial : ℝ) *
            ((∑ U ∈ P.powerset with U.card = m, ∏ p ∈ U, g p) * (∑ p ∈ P, g p)) := by
            exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((m.factorial : ℝ) * (∑ U ∈ P.powerset with U.card = m, ∏ p ∈ U, g p)) *
            (∑ p ∈ P, g p) := by ring
      _ ≤ (∑ p ∈ P, g p) ^ m * (∑ p ∈ P, g p) := by
            exact mul_le_mul_of_nonneg_right ih hsum_nn
      _ = (∑ p ∈ P, g p) ^ (m + 1) := by rw [pow_succ]

private lemma bonferroni_even_upper_le_next {α : Type*} [DecidableEq α]
    (A : Finset α) (r : ℕ) :
    ∑ T ∈ A.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card ≤
      (if A = ∅ then (1 : ℝ) else 0) +
        ∑ T ∈ A.powerset with T.card = 2 * r + 1, (1 : ℝ) := by
  by_cases hA : A = ∅
  · subst hA
    simp only [↓reduceIte, Finset.powerset_empty]
    rw [Finset.sum_filter, Finset.sum_filter]
    simp
  · simp only [hA, ↓reduceIte, zero_add]
    rw [sum_powerset_le_card_eq_sum_range, powerset_filter_card_eq_powersetCard,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
    have hcard_ne : A.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_ne
    rw [hn, sum_alternating_choose_succ]
    have hpow : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
    have hle : n.choose (2 * r) ≤ (n + 1).choose (2 * r + 1) := by
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    exact Nat.cast_le.mpr hle

private lemma sum_bernoulli_weights_eq_one (Q : Finset ℕ) (g : ℕ → ℝ) :
    ∑ B ∈ Q.powerset, (∏ p ∈ B, g p) * (∏ p ∈ Q \ B, (1 - g p)) = 1 := by
  have h := Finset.prod_add (fun p => g p) (fun p => 1 - g p) Q
  have h1 : ∏ p ∈ Q, (g p + (1 - g p)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro p _
    ring
  rw [h1] at h
  exact h.symm

private lemma sum_powerset_bernoulli_marginal (P T : Finset ℕ) (g : ℕ → ℝ) (hT : T ⊆ P) :
    ∑ A ∈ P.powerset with T ⊆ A, (∏ p ∈ A, g p) * (∏ p ∈ P \ A, (1 - g p)) =
      ∏ p ∈ T, g p := by
  have hbij :
      ∑ B ∈ (P \ T).powerset,
        (∏ p ∈ T ∪ B, g p) * (∏ p ∈ P \ (T ∪ B), (1 - g p)) =
      ∑ A ∈ P.powerset with T ⊆ A,
        (∏ p ∈ A, g p) * (∏ p ∈ P \ A, (1 - g p)) := by
    refine Finset.sum_nbij (fun B => T ∪ B) ?_ ?_ ?_ ?_
    · intro B hB
      have hB' : B ⊆ P \ T := Finset.mem_powerset.mp hB
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hT (Finset.Subset.trans hB' Finset.sdiff_subset),
        Finset.subset_union_left⟩
    · intro B1 hB1 B2 hB2 heq
      have h1 : Disjoint T B1 :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB1) disjoint_sdiff_self_right
      have h2 : Disjoint T B2 :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB2) disjoint_sdiff_self_right
      have h3 := congrArg (fun S => S \ T) heq
      simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using h3
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA
      rcases hA with ⟨hAP, hTA⟩
      refine ⟨A \ T, ?_, Finset.union_sdiff_of_subset hTA⟩
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hAP (Finset.Subset.refl T)
    · intro _ _
      rfl
  rw [← hbij]
  have hrew :
      ∑ B ∈ (P \ T).powerset,
        (∏ p ∈ T ∪ B, g p) * (∏ p ∈ P \ (T ∪ B), (1 - g p)) =
      (∏ p ∈ T, g p) *
        ∑ B ∈ (P \ T).powerset, (∏ p ∈ B, g p) * (∏ p ∈ (P \ T) \ B, (1 - g p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro B hB
    have hdisj : Disjoint T B :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hB) disjoint_sdiff_self_right
    have hsdiff : P \ (T ∪ B) = (P \ T) \ B := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      tauto
    rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
  rw [hrew, sum_bernoulli_weights_eq_one, mul_one]

lemma prod_one_sub_add_tail (P : Finset ℕ) (r : ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1) :
    (∑ T ∈ P.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) ≤
      (∏ p ∈ P, (1 - g p)) +
        (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) := by
  let w : Finset ℕ → ℝ := fun A => (∏ p ∈ A, g p) * (∏ p ∈ P \ A, (1 - g p))
  have hw_nn : ∀ A ∈ P.powerset, 0 ≤ w A := by
    intro A hA
    have hAP : A ⊆ P := Finset.mem_powerset.mp hA
    refine mul_nonneg (Finset.prod_nonneg fun p hp => hg0 p (hAP hp)) ?_
    refine Finset.prod_nonneg fun p hp => ?_
    linarith only [hg1 p (Finset.mem_sdiff.mp hp).1]
  have hsum_le :
      ∑ A ∈ P.powerset, w A * (∑ T ∈ A.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card) ≤
      ∑ A ∈ P.powerset, w A *
        ((if A = ∅ then (1 : ℝ) else 0) +
          ∑ T ∈ A.powerset with T.card = 2 * r + 1, (1 : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro A hA
    exact mul_le_mul_of_nonneg_left (bonferroni_even_upper_le_next A r) (hw_nn A hA)
  have hLHS :
      ∑ A ∈ P.powerset, w A * (∑ T ∈ A.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card) =
      ∑ T ∈ P.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
    have hsub : ∀ A ∈ P.powerset,
        A.powerset.filter (fun T => T.card ≤ 2 * r) =
        (P.powerset.filter (fun T => T.card ≤ 2 * r)).filter (fun T => T ⊆ A) := by
      intro A hA
      have hAP : A ⊆ P := Finset.mem_powerset.mp hA
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTA, hcard⟩
        exact ⟨⟨Finset.Subset.trans hTA hAP, hcard⟩, hTA⟩
      · rintro ⟨⟨_, hcard⟩, hTA⟩
        exact ⟨hTA, hcard⟩
    trans ∑ A ∈ P.powerset,
        ∑ T ∈ P.powerset with T.card ≤ 2 * r,
          if T ⊆ A then w A * (-1 : ℝ) ^ T.card else 0
    · refine Finset.sum_congr rfl ?_
      intro A hA
      rw [hsub A hA, Finset.mul_sum, Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro T hT
      have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
      rw [sum_powerset_bernoulli_marginal P T g hTP]
  have hRHS1 :
      ∑ A ∈ P.powerset, w A * (if A = ∅ then (1 : ℝ) else 0) = ∏ p ∈ P, (1 - g p) := by
    have hempty : (∅ : Finset ℕ) ∈ P.powerset := Finset.mem_powerset.mpr (Finset.empty_subset P)
    rw [Finset.sum_eq_single ∅]
    · simp [w]
    · intro A _ hAne
      simp [hAne]
    · intro hne
      exact absurd hempty hne
  have hRHS2 :
      ∑ A ∈ P.powerset, w A * (∑ T ∈ A.powerset with T.card = 2 * r + 1, (1 : ℝ)) =
      ∑ T ∈ P.powerset with T.card = 2 * r + 1, ∏ p ∈ T, g p := by
    have hsub : ∀ A ∈ P.powerset,
        A.powerset.filter (fun T => T.card = 2 * r + 1) =
        (P.powerset.filter (fun T => T.card = 2 * r + 1)).filter (fun T => T ⊆ A) := by
      intro A hA
      have hAP : A ⊆ P := Finset.mem_powerset.mp hA
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTA, hcard⟩
        exact ⟨⟨Finset.Subset.trans hTA hAP, hcard⟩, hTA⟩
      · rintro ⟨⟨_, hcard⟩, hTA⟩
        exact ⟨hTA, hcard⟩
    trans ∑ A ∈ P.powerset,
        ∑ T ∈ P.powerset with T.card = 2 * r + 1,
          if T ⊆ A then w A else 0
    · refine Finset.sum_congr rfl ?_
      intro A hA
      rw [hsub A hA, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro T _
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro T hT
      have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      rw [← Finset.sum_filter]
      exact sum_powerset_bernoulli_marginal P T g hTP
  have hRHS_split :
      ∑ A ∈ P.powerset, w A *
        ((if A = ∅ then (1 : ℝ) else 0) +
          ∑ T ∈ A.powerset with T.card = 2 * r + 1, (1 : ℝ)) =
      (∏ p ∈ P, (1 - g p)) +
        ∑ T ∈ P.powerset with T.card = 2 * r + 1, ∏ p ∈ T, g p := by
    trans (∑ A ∈ P.powerset, w A * (if A = ∅ then (1 : ℝ) else 0)) +
        (∑ A ∈ P.powerset, w A * (∑ T ∈ A.powerset with T.card = 2 * r + 1, (1 : ℝ)))
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro A _
      ring
    · rw [hRHS1, hRHS2]
  rw [hLHS, hRHS_split] at hsum_le
  have htail := sum_powerset_card_mul_le P (2 * r + 1) g hg0
  linarith only [hsum_le, htail]

private lemma prod_one_sub_le_exp_neg_sum (P : Finset ℕ) (g : ℕ → ℝ)
    (hg1 : ∀ p ∈ P, g p ≤ 1) :
    ∏ p ∈ P, (1 - g p) ≤ Real.exp (- ∑ p ∈ P, g p) := by
  induction P using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
    have h1 : 1 - g a ≤ Real.exp (- g a) := by
      have h := Real.add_one_le_exp (- g a)
      linarith only [h]
    have h2 : ∏ p ∈ s, (1 - g p) ≤ Real.exp (- ∑ p ∈ s, g p) :=
      ih fun p hp => hg1 p (Finset.mem_insert_of_mem hp)
    have h3 : 0 ≤ ∏ p ∈ s, (1 - g p) :=
      Finset.prod_nonneg fun p hp => by linarith only [hg1 p (Finset.mem_insert_of_mem hp)]
    exact mul_le_mul h1 h2 h3 (Real.exp_nonneg _)

theorem brun_2d_upper_bound {A B h r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ 2 * h ∧ 2 < p)
    (hS : ∑ p ∈ P, (2 : ℝ) / p ≤ (r : ℝ))
    (hCrt : ∀ T ∈ P.powerset,
      |(((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
        (2 : ℝ) ^ T.card * (((B + 1 - A : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))| ≤
          (2 : ℝ) ^ T.card) :
    (((Finset.Icc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h).card : ℝ) ≤
      ((B + 1 - A : ℕ) : ℝ) *
        (Real.exp (- ∑ p ∈ P, (2 : ℝ) / p) +
          2 * (∑ p ∈ P, (2 : ℝ) / p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) +
        ∑ T ∈ P.powerset with T.card ≤ 2 * r, (2 : ℝ) ^ T.card := by
  let _ := hS
  let N : ℝ := ((B + 1 - A : ℕ) : ℝ)
  let g : ℕ → ℝ := fun p => (2 : ℝ) / (p : ℝ)
  have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  have hg0 : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_trans Nat.two_pos (hP p hp).2.2
    exact div_nonneg (by norm_num) (le_of_lt hp_pos)
  have hg1 : ∀ p ∈ P, g p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).2.2
    rw [div_le_one (by linarith only [hp2])]
    linarith only [hp2]
  have hfilter_eq :
      ((Finset.Icc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h) =
      ((Finset.Icc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x * (x + 2 * h)) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    refine forall₂_congr fun p hp => ?_
    rw [(hPprime p hp).dvd_mul, not_or]
  have hcard_eq :
      (((Finset.Icc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h).card : ℝ) =
      ∑ x ∈ Finset.Icc A B,
        (if ∀ p ∈ P, ¬ p ∣ x * (x + 2 * h) then (1 : ℝ) else 0) := by
    rw [hfilter_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hstep1 :
      (((Finset.Icc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h).card : ℝ) ≤
      ∑ T ∈ P.powerset with T.card ≤ 2 * r,
        (-1 : ℝ) ^ T.card *
          (((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) := by
    rw [hcard_eq]
    calc
      ∑ x ∈ Finset.Icc A B, (if ∀ p ∈ P, ¬ p ∣ x * (x + 2 * h) then (1 : ℝ) else 0)
          ≤ ∑ x ∈ Finset.Icc A B,
              ∑ T ∈ P.powerset with T.card ≤ 2 * r,
                (-1 : ℝ) ^ T.card *
                  (if (∏ p ∈ T, p) ∣ x * (x + 2 * h) then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum ?_
            intro x _
            exact bonferroni_sieve_indicator P r (fun y => y * (y + 2 * h)) x hPprime
      _ = ∑ T ∈ P.powerset with T.card ≤ 2 * r,
            (-1 : ℝ) ^ T.card *
              ∑ x ∈ Finset.Icc A B,
                (if (∏ p ∈ T, p) ∣ x * (x + 2 * h) then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro T _
            rw [← Finset.mul_sum]
      _ = ∑ T ∈ P.powerset with T.card ≤ 2 * r,
            (-1 : ℝ) ^ T.card *
              (((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro T _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmain_eq : ∀ T ∈ P.powerset,
      (2 : ℝ) ^ T.card * (N / ((∏ p ∈ T, p : ℕ) : ℝ)) = N * ∏ p ∈ T, g p := by
    intro T _
    have hprod : ∏ p ∈ T, g p = (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [g, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    rw [hprod]
    ring
  have hstep2 :
      ∑ T ∈ P.powerset with T.card ≤ 2 * r,
        (-1 : ℝ) ^ T.card *
          (((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) ≤
      N * (∑ T ∈ P.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) +
        ∑ T ∈ P.powerset with T.card ≤ 2 * r, (2 : ℝ) ^ T.card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro T hT
    have hTpow : T ∈ P.powerset := (Finset.mem_filter.mp hT).1
    have hcrt := hCrt T hTpow
    rw [hmain_eq T hTpow] at hcrt
    have hsign : |(-1 : ℝ) ^ T.card| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have herr :
        (-1 : ℝ) ^ T.card *
          ((((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
            N * ∏ p ∈ T, g p) ≤ (2 : ℝ) ^ T.card := by
      calc
        (-1 : ℝ) ^ T.card *
            ((((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
              N * ∏ p ∈ T, g p)
            ≤ |(-1 : ℝ) ^ T.card *
                ((((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
                  N * ∏ p ∈ T, g p)| := le_abs_self _
        _ = |(((Finset.Icc A B).filter fun x => (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
              N * ∏ p ∈ T, g p| := by
            rw [abs_mul, hsign, one_mul]
        _ ≤ (2 : ℝ) ^ T.card := hcrt
    linarith only [herr]
  have hstep3 :
      ∑ T ∈ P.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p ≤
      Real.exp (- ∑ p ∈ P, g p) +
        2 * (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) := by
    have htail_nn : 0 ≤ (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) :=
      div_nonneg (pow_nonneg (Finset.sum_nonneg hg0) _) (Nat.cast_nonneg _)
    have htail_le :
        (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) ≤
        2 * (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) := by
      rw [mul_div_assoc]
      linarith only [htail_nn]
    have h1 := prod_one_sub_add_tail P r g hg0 hg1
    have h2 := prod_one_sub_le_exp_neg_sum P g hg1
    linarith only [h1, h2, htail_le]
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hstep4 :
      N * (∑ T ∈ P.powerset with T.card ≤ 2 * r, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) ≤
      N * (Real.exp (- ∑ p ∈ P, g p) +
        2 * (∑ p ∈ P, g p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hstep3 hN_nn
  linarith only [hstep1, hstep2, hstep4]

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h1 : n.choose k ≤ n ^ k := ih k
      have h2 : n.choose (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      have hmul : (n + 1) * n ^ k ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_left _ hpow
      calc
        n.choose k + n.choose (k + 1) ≤ n ^ k + n ^ (k + 1) := Nat.add_le_add h1 h2
        _ = (n + 1) * n ^ k := by rw [pow_succ]; ring
        _ ≤ (n + 1) * (n + 1) ^ k := hmul
        _ = (n + 1) ^ (k + 1) := by rw [pow_succ, mul_comm]

lemma sum_powerset_le_card_two_pow {P : Finset ℕ} {m Y : ℕ}
    (hPY : P.card ≤ Y) (hY : 1 ≤ Y) :
    (∑ T ∈ P.powerset with T.card ≤ m, (2 : ℝ) ^ T.card) ≤ (2 * (Y : ℝ) + 1) ^ m := by
  let _ := hY
  rw [sum_powerset_le_card_eq_sum_range, add_pow]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose_pos : 1 ≤ m.choose k := Nat.choose_pos hkm
  have hnat : P.card.choose k ≤ m.choose k * Y ^ k := by
    calc
      P.card.choose k ≤ P.card ^ k := nat_choose_le_pow P.card k
      _ ≤ Y ^ k := Nat.pow_le_pow_left hPY k
      _ = 1 * Y ^ k := (one_mul _).symm
      _ ≤ m.choose k * Y ^ k := Nat.mul_le_mul_right _ hchoose_pos
  have hreal : (P.card.choose k : ℝ) ≤ (m.choose k : ℝ) * (Y : ℝ) ^ k := by
    exact_mod_cast hnat
  have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  calc
    (P.card.choose k : ℝ) * (2 : ℝ) ^ k
        ≤ ((m.choose k : ℝ) * (Y : ℝ) ^ k) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hreal h2_nn
    _ = (2 * (Y : ℝ)) ^ k * 1 ^ (m - k) * (m.choose k : ℝ) := by
          rw [one_pow, mul_one, mul_pow]
          ring

end Fb09
