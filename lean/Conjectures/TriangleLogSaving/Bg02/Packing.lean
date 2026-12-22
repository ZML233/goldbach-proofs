import Mathlib

namespace Conjectures.TriangleLogSaving.Bg02.Packing

/-- (M + 1) * C(M, M/2) ≥ 2^M. -/
lemma mul_choose_middle_ge_two_pow (M : ℕ) :
    2 ^ M ≤ (M + 1) * M.choose (M / 2) := by
  have hsum : ∑ k ∈ Finset.range (M + 1), M.choose k = 2 ^ M := Nat.sum_range_choose M
  rw [← hsum]
  calc ∑ k ∈ Finset.range (M + 1), M.choose k
      ≤ ∑ _k ∈ Finset.range (M + 1), M.choose (M / 2) := by
          apply Finset.sum_le_sum
          intro k _
          exact Nat.choose_le_middle k M
    _ = (M + 1) * M.choose (M / 2) := by simp

/-- Weighted binomial tail bound: for 0 < t ≤ 1, (∑_{k ≤ r} C(M, k)) * t^r ≤ (1 + t)^M. -/
lemma sum_choose_mul_pow_le (M r : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ)) * t ^ r ≤ (1 + t) ^ M := by
  rw [Finset.sum_mul]
  calc ∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ) * t ^ r
      ≤ ∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ) * t ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact pow_le_pow_of_le_one ht0.le ht1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ ≤ ∑ k ∈ Finset.range (max M r + 1), (M.choose k : ℝ) * t ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ (le_max_right M r)))
          · intro k _ _; positivity
    _ = ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * t ^ k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ (le_max_left M r)))
          · intro k _ hk_not
            have hgt : M < k := by
              rw [Finset.mem_range] at hk_not
              omega
            rw [Nat.choose_eq_zero_of_lt hgt]
            simp
    _ = (1 + t) ^ M := by
          rw [show (1 + t) ^ M = (t + 1) ^ M by ring, add_pow]
          apply Finset.sum_congr rfl
          intro k _; ring

private lemma nat_key_100 : (100 : ℕ) * 121 ^ 100 ≤ 150 ^ 100 := by
  have h5 : 2 * 121 ^ 5 ≤ 150 ^ 5 := by norm_num
  have h20 : (2 * 121 ^ 5) ^ 20 ≤ (150 ^ 5) ^ 20 := Nat.pow_le_pow_left h5 20
  have hrew : (2 * 121 ^ 5) ^ 20 = 2 ^ 20 * 121 ^ 100 := by ring
  have hrew2 : (150 ^ 5) ^ 20 = 150 ^ 100 := by ring
  rw [hrew, hrew2] at h20
  exact le_trans (Nat.mul_le_mul_right _ (by norm_num : 100 ≤ 2 ^ 20)) h20

private lemma pow_key_le {M r : ℕ} (hr : 100 * r ≤ M) :
    (100 : ℝ) ^ r * (121 / 100 : ℝ) ^ M ≤ (3 / 2 : ℝ) ^ M := by
  have h100_le : ((100 : ℝ) ^ r) ^ 100 ≤ (100 : ℝ) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega : r * 100 ≤ M)
  have hlhs : ((100 : ℝ) ^ r * (121 / 100 : ℝ) ^ M) ^ 100 ≤ ((3 / 2 : ℝ) ^ M) ^ 100 := by
    calc ((100 : ℝ) ^ r * (121 / 100 : ℝ) ^ M) ^ 100
        = ((100 : ℝ) ^ r) ^ 100 * ((121 / 100 : ℝ) ^ M) ^ 100 := mul_pow _ _ _
      _ ≤ (100 : ℝ) ^ M * ((121 / 100 : ℝ) ^ 100) ^ M := by
          apply mul_le_mul h100_le _ (by positivity) (by positivity)
          rw [← pow_mul, ← pow_mul, mul_comm M 100]
      _ = (100 * (121 / 100 : ℝ) ^ 100) ^ M := by rw [← mul_pow]
      _ ≤ ((3 / 2 : ℝ) ^ 100) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hreal : (100 : ℝ) * (121 : ℝ) ^ 100 ≤ (150 : ℝ) ^ 100 := by exact_mod_cast nat_key_100
          have : (100 : ℝ) * (121 / 100 : ℝ) ^ 100 ≤ (150 / 100 : ℝ) ^ 100 := by
            rw [div_pow, div_pow, mul_div_assoc']
            exact div_le_div_of_nonneg_right hreal (by positivity)
          simpa [show (150 / 100 : ℝ) = 3 / 2 by norm_num] using this
      _ = ((3 / 2 : ℝ) ^ M) ^ 100 := by rw [← pow_mul, ← pow_mul, mul_comm 100 M]
  exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (by positivity) hlhs

/-- For r ≤ M / 100, (∑_{k < r} C(M, k))^2 ≤ (3/2)^M. -/
lemma sq_sum_choose_le_three_halves_pow {M r : ℕ} (hr : 100 * r ≤ M) :
    (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ M := by
  have h1 : (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ≤ (∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self r))
    · intro _ _ _; positivity
  have htail := sum_choose_mul_pow_le M r (1 / 10 : ℝ) (by norm_num) (by norm_num)
  have hbound1 : (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ≤ (10 : ℝ) ^ r * (11 / 10 : ℝ) ^ M := by
    have hpow_pos : (0 : ℝ) < (1 / 10 : ℝ) ^ r := by positivity
    have h2 : (∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ)) ≤ (11 / 10 : ℝ) ^ M / (1 / 10 : ℝ) ^ r := by
      rw [le_div_iff₀ hpow_pos]
      convert htail using 1; norm_num
    have h3 : (11 / 10 : ℝ) ^ M / (1 / 10 : ℝ) ^ r = (10 : ℝ) ^ r * (11 / 10 : ℝ) ^ M := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    exact le_trans h1 (h3 ▸ h2)
  have hsq : (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ^ 2 ≤ (100 : ℝ) ^ r * (121 / 100 : ℝ) ^ M := by
    calc (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ^ 2
        ≤ ((10 : ℝ) ^ r * (11 / 10 : ℝ) ^ M) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity) hbound1 2
      _ = ((10 : ℝ) ^ 2) ^ r * ((11 / 10 : ℝ) ^ 2) ^ M := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm M 2, pow_mul, pow_mul]
      _ = (100 : ℝ) ^ r * (121 / 100 : ℝ) ^ M := by norm_num
  exact le_trans hsq (pow_key_le hr)

/-- Upper bound on the number of subsets B ∈ powersetCard (M/2) with |A \ B| < r. -/
lemma hamming_ball_card_le {α : Type*} [DecidableEq α]
    (S A : Finset α) (hA : A ∈ S.powersetCard (S.card / 2)) {r : ℕ} (hr : 100 * r ≤ S.card) :
    (((S.powersetCard (S.card / 2)).filter fun B => (A \ B).card < r).card : ℝ) ≤
      (3 / 2 : ℝ) ^ S.card := by
  let M := S.card
  let ball := (S.powersetCard (M / 2)).filter fun B => (A \ B).card < r
  let smallA := (Finset.range r).biUnion fun k => A.powersetCard k
  let smallC := (Finset.range r).biUnion fun k => (S \ A).powersetCard k
  have hsub : ball ⊆ (smallA ×ˢ smallC).image (fun p => (A \ p.1) ∪ p.2) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    rw [Finset.mem_powersetCard] at hA
    have hk_lt : (A \ B).card < r := hB.2
    have hBA_eq : (B \ A).card = (A \ B).card := by
      have h1 : A.card = (A \ B).card + (A ∩ B).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
      have h2 : B.card = (B \ A).card + (A ∩ B).card := by
        rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
            Finset.sdiff_union_inter]
      omega
    refine Finset.mem_image.mpr ⟨(A \ B, B \ A), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨(A \ B).card, Finset.mem_range.mpr hk_lt,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(B \ A).card, Finset.mem_range.mpr (hBA_eq ▸ hk_lt),
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hB.1.1 Finset.Subset.rfl, rfl⟩⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  have hcardA : smallA.card ≤ ∑ k ∈ Finset.range r, M.choose k := by
    calc smallA.card
        ≤ ∑ k ∈ Finset.range r, (A.powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range r, A.card.choose k := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.card_powersetCard k A
      _ ≤ ∑ k ∈ Finset.range r, M.choose k := by
            apply Finset.sum_le_sum; intro k _
            have : A.card ≤ M := Finset.card_le_card (Finset.mem_powersetCard.mp hA).1
            exact Nat.choose_le_choose k this
  have hcardC : smallC.card ≤ ∑ k ∈ Finset.range r, M.choose k := by
    calc smallC.card
        ≤ ∑ k ∈ Finset.range r, ((S \ A).powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range r, (S \ A).card.choose k := by
            apply Finset.sum_congr rfl; intro k _; exact Finset.card_powersetCard k (S \ A)
      _ ≤ ∑ k ∈ Finset.range r, M.choose k := by
            apply Finset.sum_le_sum; intro k _
            exact Nat.choose_le_choose k (Finset.card_le_card Finset.sdiff_subset)
  have hnat : ball.card ≤ (∑ k ∈ Finset.range r, M.choose k) ^ 2 := by
    calc ball.card
        ≤ ((smallA ×ˢ smallC).image (fun p => (A \ p.1) ∪ p.2)).card := Finset.card_le_card hsub
      _ ≤ (smallA ×ˢ smallC).card := Finset.card_image_le
      _ = smallA.card * smallC.card := Finset.card_product _ _
      _ ≤ (∑ k ∈ Finset.range r, M.choose k) * (∑ k ∈ Finset.range r, M.choose k) :=
            Nat.mul_le_mul hcardA hcardC
      _ = (∑ k ∈ Finset.range r, M.choose k) ^ 2 := (sq _).symm
  have hreal : (ball.card : ℝ) ≤ (∑ k ∈ Finset.range r, (M.choose k : ℝ)) ^ 2 := by
    exact_mod_cast hnat
  exact le_trans hreal (sq_sum_choose_le_three_halves_pow hr)

/-- Greedy packing: for any finite set S and r with 100 * r ≤ S.card, there exists
a family F ⊆ S.powersetCard (S.card / 2) of pairwise distance ≥ r with
(4/3)^|S| / (|S| + 1) ≤ |F|. -/
lemma exists_large_packing {α : Type*} [DecidableEq α]
    (S : Finset α) {r : ℕ} (hr_pos : 0 < r) (hr : 100 * r ≤ S.card) :
    ∃ F : Finset (Finset α),
      F ⊆ S.powersetCard (S.card / 2) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → r ≤ (A \ B).card) ∧
      (4 / 3 : ℝ) ^ S.card / (S.card + 1 : ℝ) ≤ (F.card : ℝ) := by
  let P := S.powersetCard (S.card / 2)
  have hmax : ∃ F : Finset (Finset α),
      F ⊆ P ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → r ≤ (A \ B).card) ∧
      (∀ B ∈ P, ∃ A ∈ F, (A \ B).card < r) := by
    let good : Finset (Finset (Finset α)) := P.powerset.filter fun F =>
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → r ≤ (A \ B).card
    have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
    obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image good Finset.card hne
    have hFsub : F ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hFmem).1
    have hFsep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → r ≤ (A \ B).card := (Finset.mem_filter.mp hFmem).2
    refine ⟨F, hFsub, hFsep, ?_⟩
    intro B hBP
    by_contra hno
    push Not at hno
    have hBnot : B ∉ F := by
      intro hBF
      have := hno B hBF
      have : (B \ B).card = 0 := by simp
      omega
    let F' := insert B F
    have hF'good : F' ∈ good := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hBP hFsub, ?_⟩
      intro X hX Y hY hXY
      simp only [F', Finset.mem_insert] at hX hY
      rcases hX with rfl | hXF <;> rcases hY with rfl | hYF
      · exact absurd rfl hXY
      · -- (B \ Y).card = (Y \ B).card since both are in powersetCard (S.card/2)
        have hBeq : (X \ Y).card = (Y \ X).card := by
          have hXc : X.card = S.card / 2 := (Finset.mem_powersetCard.mp hBP).2
          have hYc : Y.card = S.card / 2 := (Finset.mem_powersetCard.mp (hFsub hYF)).2
          have h1 : X.card = (X \ Y).card + (X ∩ Y).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
          have h2 : Y.card = (Y \ X).card + (X ∩ Y).card := by
            rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
                Finset.sdiff_union_inter]
          omega
        rw [hBeq]; exact hno Y hYF
      · exact hno X hXF
      · exact hFsep X hXF Y hYF hXY
    have hle := hFmax F' hF'good
    have hlt : F.card < F'.card := by
      simp [F', Finset.card_insert_of_notMem hBnot]
    omega
  rcases hmax with ⟨F, hFsub, hFsep, hFcov⟩
  refine ⟨F, hFsub, hFsep, ?_⟩
  have hP_le : P.card ≤ ∑ A ∈ F, (P.filter fun B => (A \ B).card < r).card := by
    calc P.card
        ≤ (F.biUnion fun A => P.filter fun B => (A \ B).card < r).card := by
            apply Finset.card_le_card
            intro B hBP
            rcases hFcov B hBP with ⟨A, hAF, hlt⟩
            exact Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_filter.mpr ⟨hBP, hlt⟩⟩
      _ ≤ ∑ A ∈ F, (P.filter fun B => (A \ B).card < r).card := Finset.card_biUnion_le
  have hP_le_real : (P.card : ℝ) ≤ (F.card : ℝ) * (3 / 2 : ℝ) ^ S.card := by
    calc (P.card : ℝ)
        ≤ ∑ A ∈ F, ((P.filter fun B => (A \ B).card < r).card : ℝ) := by exact_mod_cast hP_le
      _ ≤ ∑ _A ∈ F, (3 / 2 : ℝ) ^ S.card := by
            apply Finset.sum_le_sum
            intro A hAF
            exact hamming_ball_card_le S A (hFsub hAF) hr
      _ = (F.card : ℝ) * (3 / 2 : ℝ) ^ S.card := by simp
  have hP_ge : (2 : ℝ) ^ S.card ≤ (S.card + 1 : ℝ) * (P.card : ℝ) := by
    have hnat := mul_choose_middle_ge_two_pow S.card
    rw [show P.card = S.card.choose (S.card / 2) from Finset.card_powersetCard _ _]
    exact_mod_cast hnat
  have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ S.card := by positivity
  have hM1_pos : (0 : ℝ) < (S.card + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hM1_pos]
  have h2_eq : (2 : ℝ) ^ S.card = (4 / 3 : ℝ) ^ S.card * (3 / 2 : ℝ) ^ S.card := by
    rw [← mul_pow]; norm_num
  have hcomb : (4 / 3 : ℝ) ^ S.card * (3 / 2 : ℝ) ^ S.card ≤
      (F.card : ℝ) * (S.card + 1 : ℝ) * (3 / 2 : ℝ) ^ S.card := by
    calc (4 / 3 : ℝ) ^ S.card * (3 / 2 : ℝ) ^ S.card
        = (2 : ℝ) ^ S.card := h2_eq.symm
      _ ≤ (S.card + 1 : ℝ) * (P.card : ℝ) := hP_ge
      _ ≤ (S.card + 1 : ℝ) * ((F.card : ℝ) * (3 / 2 : ℝ) ^ S.card) :=
            mul_le_mul_of_nonneg_left hP_le_real hM1_pos.le
      _ = (F.card : ℝ) * (S.card + 1 : ℝ) * (3 / 2 : ℝ) ^ S.card := by ring
  exact le_of_mul_le_mul_right hcomb h32_pos

/-- Pigeonhole on degree + quantized mass vectors over active vertices W. -/
lemma pigeonhole_close_pair
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (W : Finset ℕ)
    (mass : (ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (tol B_mass : ℝ)
    (htol : 0 < tol)
    (hB_nonneg : 0 ≤ B_mass)
    (hS_vert : ∀ e ∈ S, e.2.1 ∈ W ∧ e.2.2 ∈ W)
    (hS_mass : ∀ e ∈ S, 0 ≤ mass e ∧ mass e ≤ B_mass)
    {r : ℕ} (hr_pos : 0 < r) (hr : 100 * r ≤ S.card)
    (hpig : (((S.card + 1) * (Nat.floor ((S.card : ℝ) * B_mass / tol) + 1)) ^ (2 * W.card) : ℝ) <
      (4 / 3 : ℝ) ^ S.card / (S.card + 1 : ℝ)) :
    ∃ U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧ r ≤ U.card ∧
      ∀ t : ℕ,
        let rowU := U.filter fun e => e.2.1 = t
        let rowV := V.filter fun e => e.2.1 = t
        let colU := U.filter fun e => e.2.2 = t
        let colV := V.filter fun e => e.2.2 = t
        (rowU.card = rowV.card ∧ |(∑ e ∈ rowU, mass e) - (∑ e ∈ rowV, mass e)| ≤ tol) ∧
        (colU.card = colV.card ∧ |(∑ e ∈ colU, mass e) - (∑ e ∈ colV, mass e)| ≤ tol) := by
  obtain ⟨F, hFsub, hFsep, hFcard⟩ := exists_large_packing S hr_pos hr
  let D : ℕ := S.card + 1
  let Q : ℕ := Nat.floor ((S.card : ℝ) * B_mass / tol) + 1
  let Bucket := (W → Fin D × Fin Q) × (W → Fin D × Fin Q)
  have hcardB : Fintype.card Bucket = (D * Q) ^ (2 * W.card) := by
    simp [Bucket, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, pow_mul, mul_comm, sq]
  have hlt : Fintype.card Bucket < F.card := by
    have hr' : (Fintype.card Bucket : ℝ) < (F.card : ℝ) := by
      rw [hcardB]
      exact lt_of_lt_of_le (by exact_mod_cast hpig) hFcard
    exact_mod_cast hr'
  let bucketOf : Finset ((ℕ × ℕ) × (ℕ × ℕ)) → Bucket := fun A =>
    (fun t =>
      let rA := A.filter fun e => e.2.1 = t.1
      (⟨min rA.card S.card, by omega⟩,
       ⟨min (Nat.floor ((∑ e ∈ rA, mass e) / tol)) (Nat.floor ((S.card : ℝ) * B_mass / tol)), by omega⟩),
     fun t =>
      let cA := A.filter fun e => e.2.2 = t.1
      (⟨min cA.card S.card, by omega⟩,
       ⟨min (Nat.floor ((∑ e ∈ cA, mass e) / tol)) (Nat.floor ((S.card : ℝ) * B_mass / tol)), by omega⟩))
  obtain ⟨A, hAF, B, hBF, hAB, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := bucketOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hAsub : A ⊆ S := (Finset.mem_powersetCard.mp (hFsub hAF)).1
  have hBsub : B ⊆ S := (Finset.mem_powersetCard.mp (hFsub hBF)).1
  refine ⟨A \ B, B \ A,
    Finset.Subset.trans Finset.sdiff_subset hAsub,
    Finset.Subset.trans Finset.sdiff_subset hBsub,
    Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1),
    hFsep A hAF B hBF hAB,
    ?_⟩
  have hclose_diff : ∀ (X Y : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
      (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p],
      X ⊆ S → Y ⊆ S →
      (X.filter p).card = (Y.filter p).card →
      Nat.floor ((∑ e ∈ X.filter p, mass e) / tol) = Nat.floor ((∑ e ∈ Y.filter p, mass e) / tol) →
      ((X \ Y).filter p).card = ((Y \ X).filter p).card ∧
      |(∑ e ∈ (X \ Y).filter p, mass e) - (∑ e ∈ (Y \ X).filter p, mass e)| ≤ tol := by
    intro X Y p _ hXS hYS hc hf
    have hsplit : ∀ (P Q' : Finset ((ℕ × ℕ) × (ℕ × ℕ))),
        (P.filter p).card = ((P \ Q').filter p).card + ((P ∩ Q').filter p).card := by
      intro P Q'
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_sdiff_inter _ _)),
          ← Finset.filter_union, Finset.sdiff_union_inter]
    have hsplit_sum : ∀ (P Q' : Finset ((ℕ × ℕ) × (ℕ × ℕ))),
        (∑ e ∈ P.filter p, mass e) = (∑ e ∈ (P \ Q').filter p, mass e) + (∑ e ∈ (P ∩ Q').filter p, mass e) := by
      intro P Q'
      rw [← Finset.sum_union (Finset.disjoint_filter_filter (Finset.disjoint_sdiff_inter _ _)), ← Finset.filter_union, Finset.sdiff_union_inter]
    refine ⟨?_, ?_⟩
    · have h1 := hsplit X Y
      have h2 := hsplit Y X
      rw [Finset.inter_comm] at h2
      omega
    · have h1 := hsplit_sum X Y
      have h2 := hsplit_sum Y X
      rw [Finset.inter_comm] at h2
      have hsub_eq : (∑ e ∈ (X \ Y).filter p, mass e) - (∑ e ∈ (Y \ X).filter p, mass e) =
          (∑ e ∈ X.filter p, mass e) - (∑ e ∈ Y.filter p, mass e) := by linarith
      rw [hsub_eq]
      have hx0 : 0 ≤ (∑ e ∈ X.filter p, mass e) / tol :=
        div_nonneg (Finset.sum_nonneg fun e he => (hS_mass e (hXS (Finset.mem_filter.mp he).1)).1) htol.le
      have hy0 : 0 ≤ (∑ e ∈ Y.filter p, mass e) / tol :=
        div_nonneg (Finset.sum_nonneg fun e he => (hS_mass e (hYS (Finset.mem_filter.mp he).1)).1) htol.le
      have hfx1 : (Nat.floor ((∑ e ∈ X.filter p, mass e) / tol) : ℝ) ≤ (∑ e ∈ X.filter p, mass e) / tol :=
        Nat.floor_le hx0
      have hfx2 : (∑ e ∈ X.filter p, mass e) / tol < (Nat.floor ((∑ e ∈ X.filter p, mass e) / tol) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hfy1 : (Nat.floor ((∑ e ∈ Y.filter p, mass e) / tol) : ℝ) ≤ (∑ e ∈ Y.filter p, mass e) / tol :=
        Nat.floor_le hy0
      have hfy2 : (∑ e ∈ Y.filter p, mass e) / tol < (Nat.floor ((∑ e ∈ Y.filter p, mass e) / tol) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hf] at hfx1 hfx2
      have habs_div : |(∑ e ∈ X.filter p, mass e) / tol - (∑ e ∈ Y.filter p, mass e) / tol| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_le] at habs_div ⊢
      have hx := div_mul_cancel₀ (∑ e ∈ X.filter p, mass e) htol.ne'
      have hy := div_mul_cancel₀ (∑ e ∈ Y.filter p, mass e) htol.ne'
      constructor <;> nlinarith
  intro t
  by_cases ht : t ∈ W
  · have hrow_eq := congr_fun (congr_arg Prod.fst hbeq) ⟨t, ht⟩
    have hcol_eq := congr_fun (congr_arg Prod.snd hbeq) ⟨t, ht⟩
    have hrc : ∀ (X : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p],
        X ⊆ S → (X.filter p).card ≤ S.card := fun X p _ hX =>
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_le_card hX)
    have hrf : ∀ (X : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p],
        X ⊆ S → Nat.floor ((∑ e ∈ X.filter p, mass e) / tol) ≤
          Nat.floor ((S.card : ℝ) * B_mass / tol) := by
      intro X p _ hX
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right _ htol.le
      calc (∑ e ∈ X.filter p, mass e)
          ≤ ∑ _e ∈ X.filter p, B_mass := Finset.sum_le_sum fun e he => (hS_mass e (hX (Finset.mem_filter.mp he).1)).2
        _ = ((X.filter p).card : ℝ) * B_mass := by simp
        _ ≤ (S.card : ℝ) * B_mass := mul_le_mul_of_nonneg_right (by exact_mod_cast hrc X p hX) hB_nonneg
    have h1 := congr_arg (Fin.val ∘ Prod.fst) hrow_eq
    have h2 := congr_arg (Fin.val ∘ Prod.snd) hrow_eq
    have h3 := congr_arg (Fin.val ∘ Prod.fst) hcol_eq
    have h4 := congr_arg (Fin.val ∘ Prod.snd) hcol_eq
    dsimp [bucketOf, Function.comp] at h1 h2 h3 h4
    rw [min_eq_left (hrc A _ hAsub), min_eq_left (hrc B _ hBsub)] at h1 h3
    rw [min_eq_left (hrf A _ hAsub), min_eq_left (hrf B _ hBsub)] at h2 h4
    exact ⟨hclose_diff A B (fun e => e.2.1 = t) hAsub hBsub h1 h2,
           hclose_diff A B (fun e => e.2.2 = t) hAsub hBsub h3 h4⟩
  · have hrA : (A \ B).filter (fun e => e.2.1 = t) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he, heq⟩; exact ht (heq ▸ (hS_vert e (hAsub (Finset.mem_sdiff.mp he).1)).1)
    have hrB : (B \ A).filter (fun e => e.2.1 = t) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he, heq⟩; exact ht (heq ▸ (hS_vert e (hBsub (Finset.mem_sdiff.mp he).1)).1)
    have hcA : (A \ B).filter (fun e => e.2.2 = t) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he, heq⟩; exact ht (heq ▸ (hS_vert e (hAsub (Finset.mem_sdiff.mp he).1)).2)
    have hcB : (B \ A).filter (fun e => e.2.2 = t) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he, heq⟩; exact ht (heq ▸ (hS_vert e (hBsub (Finset.mem_sdiff.mp he).1)).2)
    simp [hrA, hrB, hcA, hcB, htol.le]

end Conjectures.TriangleLogSaving.Bg02.Packing
