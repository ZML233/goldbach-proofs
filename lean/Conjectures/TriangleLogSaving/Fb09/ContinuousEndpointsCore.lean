import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

def blkEnd (k m : ℕ) : ℕ :=
  if m < numBlks k then blkLo k m else qHi k

def blkEndR (k m : ℕ) : ℝ :=
  if m < numBlks k then blkLoR k m else hi k

def prefixSet (k d a m : ℕ) : Finset ℕ :=
  (JW k).filter fun q => q % d = a ∧ q ≤ blkEnd k m

theorem prefixSet_subset_JW (k d a m : ℕ) : prefixSet k d a m ⊆ JW k :=
  Finset.filter_subset _ _

private lemma coprime_mod_of_coprime {q d : ℕ} (h : Nat.Coprime q d) :
    Nat.Coprime (q % d) d := by
  rw [Nat.Coprime, ← Nat.gcd_rec d q, Nat.gcd_comm]
  exact h

private lemma W_pos (k : ℕ) : 0 < W k := by
  apply Nat.pos_of_ne_zero
  unfold W
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, hx, hx0⟩
  have h1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  simp only [id_eq] at hx0
  omega

theorem intervalFilter_empty_of_not_coprime {k d a : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hd : d ∣ W k) (hnc : ¬ Nat.Coprime a d) (l t : ℝ) (e f : Bool) :
    intervalFilter Q d a l t e f = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  have hq' := Finset.mem_filter.mp hq
  have hqJW : q ∈ JW k := hQ hq'.1
  have hqW : Nat.Coprime q (W k) := (Finset.mem_filter.mp hqJW).2
  have hqd : Nat.Coprime q d := hqW.coprime_dvd_right hd
  have hmod : Nat.Coprime (q % d) d := coprime_mod_of_coprime hqd
  rw [hq'.2.1] at hmod
  exact hnc hmod

theorem blkEnd_mono {k n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (h2 : n₂ ≤ numBlks k) :
    blkEnd k n₁ ≤ blkEnd k n₂ := by
  by_cases h2lt : n₂ < numBlks k
  · have h1lt : n₁ < numBlks k := lt_of_le_of_lt h12 h2lt
    simp only [blkEnd, h1lt, h2lt, ↓reduceIte, blkLo]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (blkStep k) h12) (qLo k)
  · have h2eq : n₂ = numBlks k := Nat.le_antisymm h2 (Nat.not_lt.mp h2lt)
    by_cases h1lt : n₁ < numBlks k
    · simp only [blkEnd, h1lt, h2lt, ↓reduceIte, blkLo]
      have hnb_pos : 0 < numBlks k := lt_of_le_of_lt (Nat.zero_le n₁) h1lt
      have hdiff_pos : 0 < qHi k - qLo k := by
        by_contra h0
        have h0' : qHi k - qLo k = 0 := by omega
        simp only [numBlks, h0', Nat.zero_div] at hnb_pos
        omega
      have hmul : numBlks k * blkStep k ≤ qHi k - qLo k := Nat.div_mul_le_self _ _
      have h1le : n₁ * blkStep k ≤ numBlks k * blkStep k :=
        Nat.mul_le_mul_right (blkStep k) (le_of_lt h1lt)
      omega
    · have h1eq : n₁ = numBlks k := Nat.le_antisymm (le_trans h12 h2) (Nat.not_lt.mp h1lt)
      rw [h1eq, h2eq]

theorem blkHi_le_blkEnd_succ (k j : ℕ) (hj : j < numBlks k) :
    blkHi k j ≤ blkEnd k (j + 1) ∧ blkEnd k j = blkLo k j := by
  constructor
  · by_cases hjs : j + 1 < numBlks k
    · simp only [blkHi, blkEnd, hjs, ↓reduceIte, blkLo]
      exact le_refl _
    · simp only [blkHi, blkEnd, hjs, ↓reduceIte]
      exact le_refl _
  · simp only [blkEnd, hj, ↓reduceIte]

private lemma prefixSet_eq_biUnion {k d a m : ℕ}
    (hm : m ≤ numBlks k)
    (hPart : JW k = (Finset.range (numBlks k)).biUnion (B k))
    (hBsub : ∀ j < numBlks k, ∀ q ∈ B k j, blkLo k j < q ∧ q ≤ blkHi k j)
    (hMono : ∀ j < numBlks k, blkHi k j ≤ blkEnd k (j + 1) ∧ blkEnd k j = blkLo k j) :
    prefixSet k d a m = (Finset.range m).biUnion fun j => (B k j).filter fun q => q % d = a := by
  ext q
  simp only [prefixSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hqJW, hmod, hle⟩
    rw [hPart, Finset.mem_biUnion] at hqJW
    rcases hqJW with ⟨j, hjR, hqB⟩
    have hj : j < numBlks k := Finset.mem_range.mp hjR
    refine ⟨j, ?_, hqB, hmod⟩
    by_contra hjm
    have hmj : m ≤ j := Nat.not_lt.mp hjm
    have hmlt : m < numBlks k := lt_of_le_of_lt hmj hj
    have hEndEq : blkEnd k m = blkLo k m := (hMono m hmlt).2
    have hloLe : blkLo k m ≤ blkLo k j := by
      simp only [blkLo]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (blkStep k) hmj) (qLo k)
    have hgt : blkLo k j < q := (hBsub j hj q hqB).1
    omega
  · rintro ⟨j, hjm, hqB, hmod⟩
    have hj : j < numBlks k := lt_of_lt_of_le hjm hm
    have hqJW : q ∈ JW k := by
      rw [hPart, Finset.mem_biUnion]
      exact ⟨j, Finset.mem_range.mpr hj, hqB⟩
    have hqHi : q ≤ blkHi k j := (hBsub j hj q hqB).2
    have hHiEnd : blkHi k j ≤ blkEnd k (j + 1) := (hMono j hj).1
    have hEndMono : blkEnd k (j + 1) ≤ blkEnd k m := blkEnd_mono hjm hm
    exact ⟨hqJW, hmod, le_trans hqHi (le_trans hHiEnd hEndMono)⟩

private lemma block_filter_eq_biUnion_Bja {k d a j : ℕ} (hd : d ∣ W k) :
    ((B k j).filter fun q => q % d = a) =
      ((Finset.range (W k)).filter fun b => b % d = a ∧ Nat.Coprime b (W k)).biUnion
        (fun b => Bja k j b) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Bja]
  constructor
  · rintro ⟨hqB, hmod⟩
    have hqJW : q ∈ JW k := (Finset.mem_filter.mp hqB).1
    have hqW : Nat.Coprime q (W k) := (Finset.mem_filter.mp hqJW).2
    refine ⟨q % W k, ⟨Nat.mod_lt q (W_pos k), ?_, coprime_mod_of_coprime hqW⟩, hqB, rfl⟩
    rw [Nat.mod_mod_of_dvd q hd]
    exact hmod
  · rintro ⟨b, ⟨_, hbMod, _⟩, hqB, hqMod⟩
    refine ⟨hqB, ?_⟩
    rw [← Nat.mod_mod_of_dvd q hd, hqMod]
    exact hbMod

theorem sum_prefixSet_pPrime {k d a m : ℕ}
    (hm : m ≤ numBlks k) (hd : d ∣ W k) (ha : a < d) (hcop : Nat.Coprime a d)
    (hPart : JW k = (Finset.range (numBlks k)).biUnion (B k))
    (hDisj : Set.PairwiseDisjoint ↑(Finset.range (numBlks k)) (B k))
    (hBsub : ∀ j < numBlks k, ∀ q ∈ B k j, blkLo k j < q ∧ q ≤ blkHi k j)
    (hMono : ∀ j < numBlks k, blkHi k j ≤ blkEnd k (j + 1) ∧ blkEnd k j = blkLo k j)
    (hBlockSum : ∀ j < numBlks k, ∀ b < W k, Nat.Coprime b (W k) →
      (∑ q ∈ Bja k j b, pPrime k q) =
        (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ))
    (hFiber : ((Finset.range (W k)).filter fun b => b % d = a ∧ Nat.Coprime b (W k)).card *
      d.totient = (W k).totient)
    (hIntTel : (∑ j ∈ Finset.range m, ∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) =
      ∫ y in lo k..blkEndR k m, 1 / Real.log y) :
    (∑ q ∈ prefixSet k d a m, pPrime k q) =
      (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ) := by
  have _ := hcop
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le a) ha
  have hdt : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hWt : ((W k).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (W_pos k)).ne'
  let F : Finset ℕ := (Finset.range (W k)).filter fun b => b % d = a ∧ Nat.Coprime b (W k)
  have hFiberR : (F.card : ℝ) * (d.totient : ℝ) = ((W k).totient : ℝ) := by
    exact_mod_cast hFiber
  rw [prefixSet_eq_biUnion hm hPart hBsub hMono]
  rw [Finset.sum_biUnion]
  · have hEach : ∀ j ∈ Finset.range m,
        (∑ q ∈ (B k j).filter fun q => q % d = a, pPrime k q) =
          (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / (d.totient : ℝ) := by
      intro j hjR
      have hj : j < numBlks k := lt_of_lt_of_le (Finset.mem_range.mp hjR) hm
      rw [block_filter_eq_biUnion_Bja hd]
      rw [Finset.sum_biUnion]
      · have hInner : ∀ b ∈ F,
            (∑ q ∈ Bja k j b, pPrime k q) =
              (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ) := by
          intro b hb
          have hb' := Finset.mem_filter.mp hb
          exact hBlockSum j hj b (Finset.mem_range.mp hb'.1) hb'.2.2
        rw [Finset.sum_congr rfl hInner, Finset.sum_const, nsmul_eq_mul]
        rw [eq_div_iff hdt]
        calc
          (F.card : ℝ) * ((∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ)) *
              (d.totient : ℝ)
              = ((F.card : ℝ) * (d.totient : ℝ)) / ((W k).totient : ℝ) *
                  (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) := by ring
          _ = ((W k).totient : ℝ) / ((W k).totient : ℝ) *
                (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) := by rw [hFiberR]
          _ = ∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y := by rw [div_self hWt, one_mul]
      · intro b₁ _ b₂ _ hne
        change Disjoint (Bja k j b₁) (Bja k j b₂)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 : q % W k = b₁ := (Finset.mem_filter.mp hq1).2
        have h2 : q % W k = b₂ := (Finset.mem_filter.mp hq2).2
        exact hne (h1.symm.trans h2)
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_div, hIntTel]
  · intro i hi j hj hij
    have hi' : i ∈ (Finset.range (numBlks k) : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
      omega
    have hj' : j ∈ (Finset.range (numBlks k) : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
      omega
    exact (hDisj hi' hj' hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma three_le_k_of_three_le_lo {k : ℕ} (hlo : 3 ≤ lo k) : 3 ≤ k := by
  have hX6 : (6 : ℝ) ≤ (X k : ℝ) := by
    unfold lo at hlo
    linarith only [hlo]
  have hX6N : 6 ≤ 2 ^ k := by
    unfold X at hX6
    exact_mod_cast hX6
  rcases k with _ | _ | _ | k
  · norm_num at hX6N
  · norm_num at hX6N
  · norm_num at hX6N
  · omega

private lemma cast_qLo_eq_lo {k : ℕ} (hlo : 3 ≤ lo k) : (qLo k : ℝ) = lo k := by
  have hk3 : 3 ≤ k := three_le_k_of_three_le_lo hlo
  have hX2 : X k = 2 * 2 ^ (k - 1) := by
    unfold X
    calc
      2 ^ k = 2 ^ (1 + (k - 1)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 ^ 1 * 2 ^ (k - 1) := pow_add 2 1 (k - 1)
      _ = 2 * 2 ^ (k - 1) := by norm_num
  have hqLo : qLo k = 2 ^ (k - 1) := by
    unfold qLo
    rw [hX2]
    omega
  unfold lo
  rw [hqLo, hX2]
  push_cast
  ring

private lemma blkStep_pos_of_three_le_lo {k : ℕ} (hlo : 3 ≤ lo k) : 0 < blkStep k := by
  have hk3 : 3 ≤ k := three_le_k_of_three_le_lo hlo
  have hX8 : 8 ≤ X k := by
    unfold X
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  unfold blkStep
  by_contra h0
  have hsq : Nat.sqrt (X k) = 0 := by omega
  have hlt := Nat.lt_succ_sqrt (X k)
  rw [hsq] at hlt
  omega

private lemma numBlks_pos_of_three_le_lo {k : ℕ} (hlo : 3 ≤ lo k) : 1 ≤ numBlks k := by
  have hk3 : 3 ≤ k := three_le_k_of_three_le_lo hlo
  have hX4 : X k = 4 * 2 ^ (k - 2) := by
    unfold X
    calc
      2 ^ k = 2 ^ (2 + (k - 2)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 ^ 2 * 2 ^ (k - 2) := pow_add 2 2 (k - 2)
      _ = 4 * 2 ^ (k - 2) := by norm_num
  have hqLo : qLo k = 2 * 2 ^ (k - 2) := by
    unfold qLo
    rw [hX4]
    omega
  have hqHi : 3 * 2 ^ (k - 2) ≤ qHi k := by
    unfold qHi
    apply Nat.le_floor
    unfold hi
    have hH : (0 : ℝ) ≤ (H k : ℝ) := Nat.cast_nonneg _
    have hX4R : (X k : ℝ) = 4 * (2 ^ (k - 2) : ℝ) := by exact_mod_cast hX4
    push_cast
    linarith only [hH, hX4R]
  have hdiff : 2 ^ (k - 2) ≤ qHi k - qLo k := by omega
  have hstep_le : blkStep k ≤ 2 ^ (k - 2) := by
    unfold blkStep
    by_cases hk4 : 4 ≤ k
    · have hpow : X k ≤ (2 ^ (k - 2)) * (2 ^ (k - 2)) := by
        unfold X
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsq : Nat.sqrt (X k) * Nat.sqrt (X k) ≤ X k := Nat.sqrt_le (X k)
      by_contra hgt
      have hlt : 2 ^ (k - 2) < Nat.sqrt (X k) := Nat.not_le.mp hgt
      have hmul : 2 ^ (k - 2) * 2 ^ (k - 2) < Nat.sqrt (X k) * Nat.sqrt (X k) :=
        Nat.mul_lt_mul'' hlt hlt
      omega
    · have hk_eq : k = 3 := by omega
      subst hk_eq
      unfold X
      have hsq : Nat.sqrt (2 ^ 3) * Nat.sqrt (2 ^ 3) ≤ 2 ^ 3 := Nat.sqrt_le (2 ^ 3)
      by_contra hgt
      have hge : 3 ≤ Nat.sqrt (2 ^ 3) := by omega
      have h9 : 3 * 3 ≤ Nat.sqrt (2 ^ 3) * Nat.sqrt (2 ^ 3) := Nat.mul_le_mul hge hge
      omega
  have hpos : 0 < blkStep k := blkStep_pos_of_three_le_lo hlo
  unfold numBlks
  exact Nat.div_pos (le_trans hstep_le hdiff) hpos

private lemma lo_le_hi (k : ℕ) : lo k ≤ hi k := by
  unfold lo hi
  have hX : (0 : ℝ) ≤ (X k : ℝ) := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ (H k : ℝ) := Nat.cast_nonneg _
  linarith only [hX, hH]

private lemma blkEndR_zero_of_three_le_lo {k : ℕ} (hlo : 3 ≤ lo k) :
    blkEndR k 0 = lo k := by
  have hnb : 0 < numBlks k := numBlks_pos_of_three_le_lo hlo
  simp only [blkEndR, hnb, blkLoR, ↓reduceIte]

private lemma blkEndR_eq_cast_of_lt {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m < numBlks k) :
    blkEndR k m = (blkEnd k m : ℝ) := by
  simp only [blkEndR, blkEnd, hm, ↓reduceIte]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [blkLoR, ↓reduceIte, blkLo, zero_mul, Nat.add_zero]
    exact (cast_qLo_eq_lo hlo).symm
  · simp only [blkLoR, hm0, ↓reduceIte]

private lemma cast_blkEnd_le_blkEndR {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m ≤ numBlks k) :
    (blkEnd k m : ℝ) ≤ blkEndR k m := by
  by_cases hlt : m < numBlks k
  · rw [blkEndR_eq_cast_of_lt hlo hlt]
  · have heq : m = numBlks k := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst heq
    simp only [blkEnd, blkEndR, lt_irrefl, ↓reduceIte, qHi]
    have hhi0 : 0 ≤ hi k := le_trans (by linarith only [hlo]) (lo_le_hi k)
    exact Nat.floor_le hhi0

private lemma blkEndR_lt_cast_blkEnd_add_one {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m ≤ numBlks k) :
    blkEndR k m < (blkEnd k m : ℝ) + 1 := by
  by_cases hlt : m < numBlks k
  · rw [blkEndR_eq_cast_of_lt hlo hlt]
    linarith only
  · have heq : m = numBlks k := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst heq
    simp only [blkEnd, blkEndR, lt_irrefl, ↓reduceIte, qHi]
    exact Nat.lt_floor_add_one (hi k)

private lemma blkEnd_succ_sub_le {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m < numBlks k) :
    blkEnd k (m + 1) - blkEnd k m ≤ 2 * blkStep k := by
  by_cases hms : m + 1 < numBlks k
  · simp only [blkEnd, hm, hms, ↓reduceIte, blkLo]
    have hmul : (m + 1) * blkStep k = m * blkStep k + blkStep k := Nat.add_one_mul m (blkStep k)
    omega
  · have heq : m + 1 = numBlks k := by omega
    simp only [blkEnd, hm, hms, ↓reduceIte, blkLo]
    have hpos : 0 < blkStep k := blkStep_pos_of_three_le_lo hlo
    have hmod_lt : (qHi k - qLo k) % blkStep k < blkStep k := Nat.mod_lt _ hpos
    have hdiv : blkStep k * numBlks k + (qHi k - qLo k) % blkStep k = qHi k - qLo k := by
      unfold numBlks
      exact Nat.div_add_mod (qHi k - qLo k) (blkStep k)
    have hnb_pos : 0 < numBlks k := numBlks_pos_of_three_le_lo hlo
    have hqle : qLo k ≤ qHi k := by
      by_contra hgt
      have h0 : qHi k - qLo k = 0 := by omega
      simp only [numBlks, h0, Nat.zero_div] at hnb_pos
      omega
    have hmul : blkStep k * numBlks k = m * blkStep k + blkStep k := by
      rw [← heq, Nat.mul_comm, Nat.add_one_mul]
    omega

private lemma blkEnd_min_succ_sub_le {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m ≤ numBlks k) :
    blkEnd k (min (m + 1) (numBlks k)) - blkEnd k m ≤ 2 * blkStep k := by
  by_cases hlt : m < numBlks k
  · have hmin : min (m + 1) (numBlks k) = m + 1 := Nat.min_eq_left hlt
    rw [hmin]
    exact blkEnd_succ_sub_le hlo hlt
  · have heq : m = numBlks k := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst heq
    have hmin : min (numBlks k + 1) (numBlks k) = numBlks k := Nat.min_eq_right (Nat.le_succ _)
    rw [hmin, Nat.sub_self]
    exact Nat.zero_le _

private lemma blkEndR_succ_sub_le {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m < numBlks k) :
    blkEndR k (m + 1) - blkEndR k m ≤ 2 * (blkStep k : ℝ) + 1 := by
  have hm_eq : blkEndR k m = (blkEnd k m : ℝ) := blkEndR_eq_cast_of_lt hlo hm
  have hms_lt : blkEndR k (m + 1) < (blkEnd k (m + 1) : ℝ) + 1 :=
    blkEndR_lt_cast_blkEnd_add_one hlo hm
  have hle : blkEnd k m ≤ blkEnd k (m + 1) := blkEnd_mono (Nat.le_succ m) hm
  have hsub : blkEnd k (m + 1) - blkEnd k m ≤ 2 * blkStep k := blkEnd_succ_sub_le hlo hm
  have hsubR : (blkEnd k (m + 1) : ℝ) - (blkEnd k m : ℝ) ≤ 2 * (blkStep k : ℝ) := by
    have h1 : ((blkEnd k (m + 1) - blkEnd k m : ℕ) : ℝ) ≤ (2 * blkStep k : ℕ) := by
      exact_mod_cast hsub
    rw [Nat.cast_sub hle] at h1
    push_cast at h1
    exact h1
  linarith only [hm_eq, hms_lt, hsubR]

private lemma blkEndR_mono {k n₁ n₂ : ℕ} (hlo : 3 ≤ lo k)
    (h12 : n₁ ≤ n₂) (h2 : n₂ ≤ numBlks k) : blkEndR k n₁ ≤ blkEndR k n₂ := by
  by_cases h2lt : n₂ < numBlks k
  · have h1lt : n₁ < numBlks k := lt_of_le_of_lt h12 h2lt
    rw [blkEndR_eq_cast_of_lt hlo h1lt, blkEndR_eq_cast_of_lt hlo h2lt]
    exact_mod_cast blkEnd_mono h12 h2
  · have h2eq : n₂ = numBlks k := Nat.le_antisymm h2 (Nat.not_lt.mp h2lt)
    subst h2eq
    by_cases h1lt : n₁ < numBlks k
    · rw [blkEndR_eq_cast_of_lt hlo h1lt]
      have h1 : (blkEnd k n₁ : ℝ) ≤ (blkEnd k (numBlks k) : ℝ) := by
        exact_mod_cast blkEnd_mono h12 (le_refl _)
      exact le_trans h1 (cast_blkEnd_le_blkEndR hlo (le_refl _))
    · have h1eq : n₁ = numBlks k := Nat.le_antisymm h12 (Nat.not_lt.mp h1lt)
      rw [h1eq]

private lemma one_lt_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 < Real.log y := by
  have hexp : Real.exp 1 < y := by
    have h := Real.exp_one_lt_d9
    linarith only [h, hy]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log y := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma one_div_log_nonneg {y : ℝ} (hy : 3 ≤ y) : 0 ≤ 1 / Real.log y := by
  have hlog : 0 < Real.log y := lt_trans zero_lt_one (one_lt_log_of_three_le hy)
  exact div_nonneg zero_le_one (le_of_lt hlog)

private lemma one_div_log_le_one {y : ℝ} (hy : 3 ≤ y) : 1 / Real.log y ≤ 1 := by
  have hlog : 1 < Real.log y := one_lt_log_of_three_le hy
  exact (div_le_one (lt_trans zero_lt_one hlog)).mpr (le_of_lt hlog)

private lemma intervalIntegrable_one_div_log {a b : ℝ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    IntervalIntegrable (fun y => 1 / Real.log y) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · apply Real.continuousOn_log.mono
    intro y hy
    have hmin : 3 ≤ min a b := le_min ha hb
    have hy3 : 3 ≤ y := le_trans hmin hy.1
    exact Set.mem_compl_singleton_iff.mpr (by linarith only [hy3])
  · intro y hy
    have hmin : 3 ≤ min a b := le_min ha hb
    have hy3 : 3 ≤ y := le_trans hmin hy.1
    have hlog : 1 < Real.log y := one_lt_log_of_three_le hy3
    exact ne_of_gt (lt_trans zero_lt_one hlog)

private lemma integral_one_div_log_nonneg {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, 1 / Real.log y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  exact one_div_log_nonneg (le_trans ha hy.1)

private lemma integral_one_div_log_le_sub {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (∫ y in a..b, 1 / Real.log y) ≤ b - a := by
  calc
    (∫ y in a..b, 1 / Real.log y) ≤ ∫ _ in a..b, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hab
        (intervalIntegrable_one_div_log ha (le_trans ha hab))
        intervalIntegrable_const
      intro y hy
      exact one_div_log_le_one (le_trans ha hy.1)
    _ = b - a := by simp

theorem integral_sum_blks_eq_blkEndR {k m : ℕ} (hlo : 3 ≤ lo k) (hm : m ≤ numBlks k) :
    (∑ j ∈ Finset.range m, ∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) =
      ∫ y in lo k..blkEndR k m, 1 / Real.log y := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero, blkEndR_zero_of_three_le_lo hlo, intervalIntegral.integral_same]
  | succ m ih =>
    have hm_lt : m < numBlks k := hm
    have hm_le : m ≤ numBlks k := le_of_lt hm_lt
    rw [Finset.sum_range_succ, ih hm_le]
    have hLo : blkLoR k m = blkEndR k m := by
      simp only [blkEndR, hm_lt, ↓reduceIte]
    have hHi : blkHiR k m = blkEndR k (m + 1) := by
      by_cases hms : m + 1 < numBlks k
      · simp only [blkHiR, blkHi, blkEndR, blkLoR, hms, Nat.succ_ne_zero m, ↓reduceIte, blkLo]
      · simp only [blkHiR, blkEndR, hms, ↓reduceIte]
    rw [hLo, hHi]
    have h3_m : 3 ≤ blkEndR k m := by
      have h0 : lo k ≤ blkEndR k m := by
        rw [← blkEndR_zero_of_three_le_lo hlo]
        exact blkEndR_mono hlo (Nat.zero_le m) hm_le
      linarith only [hlo, h0]
    have h3_ms : 3 ≤ blkEndR k (m + 1) := by
      have h0 : lo k ≤ blkEndR k (m + 1) := by
        rw [← blkEndR_zero_of_three_le_lo hlo]
        exact blkEndR_mono hlo (Nat.zero_le (m + 1)) hm
      linarith only [hlo, h0]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log hlo h3_m)
      (intervalIntegrable_one_div_log h3_m h3_ms)

private lemma exists_blkEndR_max_le {k : ℕ} (hlo : 3 ≤ lo k) {x : ℝ}
    (hxl : lo k ≤ x) (hxh : x ≤ hi k) :
    ∃ m ≤ numBlks k, blkEndR k m ≤ x ∧
      x - blkEndR k m ≤ 2 * (blkStep k : ℝ) + 1 ∧
      (∀ m' ≤ numBlks k, blkEndR k m' ≤ x → m' ≤ m) ∧
      (∀ q ∈ JW k, (q : ℝ) ≤ x → q ≤ blkEnd k (min (m + 1) (numBlks k))) := by
  let S : Finset ℕ := (Finset.range (numBlks k + 1)).filter fun m => blkEndR k m ≤ x
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [blkEndR_zero_of_three_le_lo hlo]
    exact hxl
  let m : ℕ := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hm_le : m ≤ numBlks k := by
    have hlt : m < numBlks k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
    omega
  have hm_rx : blkEndR k m ≤ x := (Finset.mem_filter.mp hmS).2
  have hmax : ∀ m' ≤ numBlks k, blkEndR k m' ≤ x → m' ≤ m := by
    intro m' hm' hrx'
    apply Finset.le_max'
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hrx'⟩
  have hgap : x - blkEndR k m ≤ 2 * (blkStep k : ℝ) + 1 := by
    by_cases hlt : m < numBlks k
    · have hgt : x < blkEndR k (m + 1) := by
        by_contra hle
        have hle' : blkEndR k (m + 1) ≤ x := not_lt.mp hle
        have := hmax (m + 1) hlt hle'
        omega
      have hstep := blkEndR_succ_sub_le hlo hlt
      linarith only [hgt, hstep]
    · have heq : m = numBlks k := Nat.le_antisymm hm_le (Nat.not_lt.mp hlt)
      have hrx_hi : blkEndR k m = hi k := by
        rw [heq]
        simp only [blkEndR, lt_irrefl, ↓reduceIte]
      have hstep0 : (0 : ℝ) ≤ (blkStep k : ℝ) := Nat.cast_nonneg _
      linarith only [hxh, hrx_hi, hstep0]
  have hq_bound : ∀ q ∈ JW k, (q : ℝ) ≤ x → q ≤ blkEnd k (min (m + 1) (numBlks k)) := by
    intro q hqJW hqx
    by_cases hms : m + 1 < numBlks k
    · have hmin : min (m + 1) (numBlks k) = m + 1 := Nat.min_eq_left (le_of_lt hms)
      rw [hmin]
      have hgt : x < blkEndR k (m + 1) := by
        by_contra hle
        have hle' : blkEndR k (m + 1) ≤ x := not_lt.mp hle
        have := hmax (m + 1) (le_of_lt hms) hle'
        omega
      rw [blkEndR_eq_cast_of_lt hlo hms] at hgt
      have hqlt : (q : ℝ) < (blkEnd k (m + 1) : ℝ) := lt_of_le_of_lt hqx hgt
      have hqltN : q < blkEnd k (m + 1) := by exact_mod_cast hqlt
      exact le_of_lt hqltN
    · have hmin : min (m + 1) (numBlks k) = numBlks k := Nat.min_eq_right (by omega)
      rw [hmin]
      simp only [blkEnd, lt_irrefl, ↓reduceIte, qHi]
      have hqJ : q ∈ J k := JW_subset_J k hqJW
      have hqhi : (q : ℝ) ≤ hi k := (Finset.mem_filter.mp hqJ).2.2.2
      exact Nat.le_floor hqhi
  exact ⟨m, hm_le, hm_rx, hgap, hmax, hq_bound⟩

private lemma card_sub_abs_le {V D : Finset ℕ} {B : ℕ}
    (hVD : (V \ D).card ≤ B) (hDV : (D \ V).card ≤ B) :
    |(V.card : ℝ) - (D.card : ℝ)| ≤ (B : ℝ) := by
  have h1 : V.card ≤ D.card + B := by
    calc
      V.card ≤ (D ∪ (V \ D)).card := by
        apply Finset.card_le_card
        intro x hx
        by_cases hxD : x ∈ D
        · exact Finset.mem_union_left _ hxD
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
      _ ≤ D.card + (V \ D).card := Finset.card_union_le _ _
      _ ≤ D.card + B := Nat.add_le_add_left hVD _
  have h2 : D.card ≤ V.card + B := by
    calc
      D.card ≤ (V ∪ (D \ V)).card := by
        apply Finset.card_le_card
        intro x hx
        by_cases hxV : x ∈ V
        · exact Finset.mem_union_left _ hxV
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxV⟩)
      _ ≤ V.card + (D \ V).card := Finset.card_union_le _ _
      _ ≤ V.card + B := Nat.add_le_add_left hDV _
  have h1R : (V.card : ℝ) ≤ (D.card : ℝ) + (B : ℝ) := by exact_mod_cast h1
  have h2R : (D.card : ℝ) ≤ (V.card : ℝ) + (B : ℝ) := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor
  · linarith only [h1R]
  · linarith only [h2R]

private lemma card_sdiff_intervalFilter_le {k d a m₁ m₂ : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ JW k) (hlo : 3 ≤ lo k)
    (hm₁ : m₁ ≤ numBlks k) (hm₂ : m₂ ≤ numBlks k)
    {l t : ℝ} (hml₁ : blkEndR k m₁ ≤ l) (hmt₂ : blkEndR k m₂ ≤ t)
    (hql : ∀ q ∈ JW k, (q : ℝ) ≤ l → q ≤ blkEnd k (min (m₁ + 1) (numBlks k)))
    (hqt : ∀ q ∈ JW k, (q : ℝ) ≤ t → q ≤ blkEnd k (min (m₂ + 1) (numBlks k)))
    (e f : Bool) :
    |((intervalFilter Q d a l t e f).card : ℝ) -
      (((Q ∩ prefixSet k d a m₂) \ (Q ∩ prefixSet k d a m₁)).card : ℝ)| ≤
      2 * (blkStep k : ℝ) + 1 := by
  let V := intervalFilter Q d a l t e f
  let D := (Q ∩ prefixSet k d a m₂) \ (Q ∩ prefixSet k d a m₁)
  have hmemP : ∀ m q, q ∈ Q → (q ∈ Q ∩ prefixSet k d a m ↔ q % d = a ∧ q ≤ blkEnd k m) := by
    intro m q hqQ
    simp only [prefixSet, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hmod, hle⟩
      exact ⟨hmod, hle⟩
    · rintro ⟨hmod, hle⟩
      exact ⟨hqQ, hQ hqQ, hmod, hle⟩
  have hVD_sub : V \ D ⊆ insert (blkEnd k m₁)
      (Finset.Ioc (blkEnd k m₂) (blkEnd k (min (m₂ + 1) (numBlks k)))) := by
    intro q hq
    have hq' := Finset.mem_sdiff.mp hq
    have hqV := Finset.mem_filter.mp hq'.1
    have hqQ : q ∈ Q := hqV.1
    have hmod : q % d = a := hqV.2.1
    have hlq : l ≤ (q : ℝ) := by
      rcases hqV.2.2.1 with hlt | ⟨_, heq⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hqt' : (q : ℝ) ≤ t := by
      rcases hqV.2.2.2 with hlt | ⟨_, heq⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hnotD : ¬ (q ≤ blkEnd k m₂ ∧ ¬ q ≤ blkEnd k m₁) := by
      intro h
      apply hq'.2
      rw [Finset.mem_sdiff, hmemP m₂ q hqQ, hmemP m₁ q hqQ]
      exact ⟨⟨hmod, h.1⟩, fun h1 => h.2 h1.2⟩
    by_cases hq2 : q ≤ blkEnd k m₂
    · have hq1 : q ≤ blkEnd k m₁ := by
        by_contra h1
        exact hnotD ⟨hq2, h1⟩
      have hq1R : (q : ℝ) ≤ (blkEnd k m₁ : ℝ) := by exact_mod_cast hq1
      have h1R : (blkEnd k m₁ : ℝ) ≤ l := le_trans (cast_blkEnd_le_blkEndR hlo hm₁) hml₁
      have heqR : (q : ℝ) = (blkEnd k m₁ : ℝ) := le_antisymm hq1R (le_trans h1R hlq)
      have heq : q = blkEnd k m₁ := by exact_mod_cast heqR
      exact Finset.mem_insert.mpr (Or.inl heq)
    · have hgt2 : blkEnd k m₂ < q := Nat.not_le.mp hq2
      have hle_u2 : q ≤ blkEnd k (min (m₂ + 1) (numBlks k)) := hqt q (hQ hqQ) hqt'
      exact Finset.mem_insert_of_mem (Finset.mem_Ioc.mpr ⟨hgt2, hle_u2⟩)
  have hDV_sub : D \ V ⊆ insert (blkEnd k m₂)
      (Finset.Ioc (blkEnd k m₁) (blkEnd k (min (m₁ + 1) (numBlks k)))) := by
    intro q hq
    have hq' := Finset.mem_sdiff.mp hq
    have hqD := Finset.mem_sdiff.mp hq'.1
    have hqQ : q ∈ Q := (Finset.mem_inter.mp hqD.1).1
    have hP2 := (hmemP m₂ q hqQ).mp hqD.1
    have hmod : q % d = a := hP2.1
    have hq2 : q ≤ blkEnd k m₂ := hP2.2
    have hgt1 : blkEnd k m₁ < q := by
      by_contra h1
      have h1' : q ≤ blkEnd k m₁ := Nat.not_lt.mp h1
      exact hqD.2 ((hmemP m₁ q hqQ).mpr ⟨hmod, h1'⟩)
    have hnotV : ¬ ((l < (q : ℝ) ∨ (e = true ∧ l = (q : ℝ))) ∧
        ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))) := by
      intro h
      apply hq'.2
      exact Finset.mem_filter.mpr ⟨hqQ, hmod, h.1, h.2⟩
    by_cases hql' : (q : ℝ) ≤ l
    · have hle_u1 : q ≤ blkEnd k (min (m₁ + 1) (numBlks k)) := hql q (hQ hqQ) hql'
      exact Finset.mem_insert_of_mem (Finset.mem_Ioc.mpr ⟨hgt1, hle_u1⟩)
    · have hlq : l < (q : ℝ) := not_le.mp hql'
      have htq : t ≤ (q : ℝ) := by
        by_contra hlt
        exact hnotV ⟨Or.inl hlq, Or.inl (not_le.mp hlt)⟩
      have hq2R : (q : ℝ) ≤ (blkEnd k m₂ : ℝ) := by exact_mod_cast hq2
      have h2R : (blkEnd k m₂ : ℝ) ≤ t := le_trans (cast_blkEnd_le_blkEndR hlo hm₂) hmt₂
      have heqR : (q : ℝ) = (blkEnd k m₂ : ℝ) := le_antisymm hq2R (le_trans h2R htq)
      have heq : q = blkEnd k m₂ := by exact_mod_cast heqR
      exact Finset.mem_insert.mpr (Or.inl heq)
  have hVD_card : (V \ D).card ≤ 2 * blkStep k + 1 := by
    calc
      (V \ D).card ≤ (insert (blkEnd k m₁)
          (Finset.Ioc (blkEnd k m₂) (blkEnd k (min (m₂ + 1) (numBlks k))))).card :=
        Finset.card_le_card hVD_sub
      _ ≤ (Finset.Ioc (blkEnd k m₂) (blkEnd k (min (m₂ + 1) (numBlks k)))).card + 1 :=
        Finset.card_insert_le _ _
      _ = (blkEnd k (min (m₂ + 1) (numBlks k)) - blkEnd k m₂) + 1 := by rw [Nat.card_Ioc]
      _ ≤ 2 * blkStep k + 1 := Nat.add_le_add_right (blkEnd_min_succ_sub_le hlo hm₂) 1
  have hDV_card : (D \ V).card ≤ 2 * blkStep k + 1 := by
    calc
      (D \ V).card ≤ (insert (blkEnd k m₂)
          (Finset.Ioc (blkEnd k m₁) (blkEnd k (min (m₁ + 1) (numBlks k))))).card :=
        Finset.card_le_card hDV_sub
      _ ≤ (Finset.Ioc (blkEnd k m₁) (blkEnd k (min (m₁ + 1) (numBlks k)))).card + 1 :=
        Finset.card_insert_le _ _
      _ = (blkEnd k (min (m₁ + 1) (numBlks k)) - blkEnd k m₁) + 1 := by rw [Nat.card_Ioc]
      _ ≤ 2 * blkStep k + 1 := Nat.add_le_add_right (blkEnd_min_succ_sub_le hlo hm₁) 1
  have hAbs := card_sub_abs_le hVD_card hDV_card
  push_cast at hAbs
  exact hAbs

private lemma integral_diff_abs_le {k m₁ m₂ : ℕ} (hlo : 3 ≤ lo k)
    (hm₁ : m₁ ≤ numBlks k) (hm₂ : m₂ ≤ numBlks k)
    {l t : ℝ} (hl : lo k ≤ l) (hlt : l ≤ t)
    (hml₁ : blkEndR k m₁ ≤ l) (hmt₂ : blkEndR k m₂ ≤ t)
    (hgap₁ : l - blkEndR k m₁ ≤ 2 * (blkStep k : ℝ) + 1)
    (hgap₂ : t - blkEndR k m₂ ≤ 2 * (blkStep k : ℝ) + 1) :
    |(∫ y in l..t, 1 / Real.log y) -
      ((∫ y in lo k..blkEndR k m₂, 1 / Real.log y) -
       (∫ y in lo k..blkEndR k m₁, 1 / Real.log y))| ≤
      2 * (blkStep k : ℝ) + 1 := by
  have h3_m1 : 3 ≤ blkEndR k m₁ := by
    have h0 : lo k ≤ blkEndR k m₁ := by
      rw [← blkEndR_zero_of_three_le_lo hlo]
      exact blkEndR_mono hlo (Nat.zero_le m₁) hm₁
    linarith only [hlo, h0]
  have h3_m2 : 3 ≤ blkEndR k m₂ := by
    have h0 : lo k ≤ blkEndR k m₂ := by
      rw [← blkEndR_zero_of_three_le_lo hlo]
      exact blkEndR_mono hlo (Nat.zero_le m₂) hm₂
    linarith only [hlo, h0]
  have h3_l : 3 ≤ l := by linarith only [hlo, hl]
  have h3_t : 3 ≤ t := by linarith only [h3_l, hlt]
  have hSplit1 : (∫ y in lo k..blkEndR k m₁, 1 / Real.log y) +
      (∫ y in blkEndR k m₁..blkEndR k m₂, 1 / Real.log y) =
      ∫ y in lo k..blkEndR k m₂, 1 / Real.log y :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log hlo h3_m1)
      (intervalIntegrable_one_div_log h3_m1 h3_m2)
  have hSplit2 : (∫ y in blkEndR k m₁..l, 1 / Real.log y) +
      (∫ y in l..t, 1 / Real.log y) =
      ∫ y in blkEndR k m₁..t, 1 / Real.log y :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log h3_m1 h3_l)
      (intervalIntegrable_one_div_log h3_l h3_t)
  have hSplit3 : (∫ y in blkEndR k m₁..blkEndR k m₂, 1 / Real.log y) +
      (∫ y in blkEndR k m₂..t, 1 / Real.log y) =
      ∫ y in blkEndR k m₁..t, 1 / Real.log y :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log h3_m1 h3_m2)
      (intervalIntegrable_one_div_log h3_m2 h3_t)
  have hEq : (∫ y in l..t, 1 / Real.log y) -
      ((∫ y in lo k..blkEndR k m₂, 1 / Real.log y) -
       (∫ y in lo k..blkEndR k m₁, 1 / Real.log y)) =
      (∫ y in blkEndR k m₂..t, 1 / Real.log y) -
      (∫ y in blkEndR k m₁..l, 1 / Real.log y) := by
    linarith only [hSplit1, hSplit2, hSplit3]
  rw [hEq]
  have h1_nonneg : 0 ≤ ∫ y in blkEndR k m₁..l, 1 / Real.log y :=
    integral_one_div_log_nonneg h3_m1 hml₁
  have h1_le : (∫ y in blkEndR k m₁..l, 1 / Real.log y) ≤ 2 * (blkStep k : ℝ) + 1 :=
    le_trans (integral_one_div_log_le_sub h3_m1 hml₁) hgap₁
  have h2_nonneg : 0 ≤ ∫ y in blkEndR k m₂..t, 1 / Real.log y :=
    integral_one_div_log_nonneg h3_m2 hmt₂
  have h2_le : (∫ y in blkEndR k m₂..t, 1 / Real.log y) ≤ 2 * (blkStep k : ℝ) + 1 :=
    le_trans (integral_one_div_log_le_sub h3_m2 hmt₂) hgap₂
  rw [abs_sub_le_iff]
  constructor
  · linarith only [h1_nonneg, h2_le]
  · linarith only [h2_nonneg, h1_le]

theorem continuous_endpoints_of_coprime {k d a : ℕ} {Q : Finset ℕ} {E : ℝ}
    (hQ : Q ⊆ JW k) (hlo : 3 ≤ lo k) (hd : 0 < d) (hcop : Nat.Coprime a d)
    (hConc : ∀ m ≤ numBlks k,
      |((Q ∩ prefixSet k d a m).card : ℝ) -
        (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ)| ≤ E)
    {l t : ℝ} (hl : lo k ≤ l) (hlt : l ≤ t) (ht : t ≤ hi k) (e f : Bool) :
    |((intervalFilter Q d a l t e f).card : ℝ) - mainTerm d a l t| ≤
      2 * E + 12 * (blkStep k : ℝ) + 12 := by
  rcases exists_blkEndR_max_le hlo hl (le_trans hlt ht) with
    ⟨m₁, hm₁, hml₁, hgap₁, _, hql⟩
  rcases exists_blkEndR_max_le hlo (le_trans hl hlt) ht with
    ⟨m₂, hm₂, hmt₂, hgap₂, hmax₂, hqt⟩
  have hm12 : m₁ ≤ m₂ := hmax₂ m₁ hm₁ (le_trans hml₁ hlt)
  have hSub : Q ∩ prefixSet k d a m₁ ⊆ Q ∩ prefixSet k d a m₂ := by
    intro q hq
    simp only [prefixSet, Finset.mem_inter, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1, hq.2.2.1, le_trans hq.2.2.2 (blkEnd_mono hm12 hm₂)⟩
  have hCardDiff : (((Q ∩ prefixSet k d a m₂) \ (Q ∩ prefixSet k d a m₁)).card : ℝ) =
      ((Q ∩ prefixSet k d a m₂).card : ℝ) - ((Q ∩ prefixSet k d a m₁).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, Nat.cast_sub (Finset.card_le_card hSub)]
  have hTerm1 : |((intervalFilter Q d a l t e f).card : ℝ) -
      (((Q ∩ prefixSet k d a m₂).card : ℝ) - ((Q ∩ prefixSet k d a m₁).card : ℝ))| ≤
      2 * (blkStep k : ℝ) + 1 := by
    rw [← hCardDiff]
    exact card_sdiff_intervalFilter_le hQ hlo hm₁ hm₂ hml₁ hmt₂ hql hqt e f
  have hTerm2 : |((Q ∩ prefixSet k d a m₂).card : ℝ) -
      (∫ y in lo k..blkEndR k m₂, 1 / Real.log y) / (d.totient : ℝ)| ≤ E := hConc m₂ hm₂
  have hTerm3 : |((Q ∩ prefixSet k d a m₁).card : ℝ) -
      (∫ y in lo k..blkEndR k m₁, 1 / Real.log y) / (d.totient : ℝ)| ≤ E := hConc m₁ hm₁
  have hdt_ge : (1 : ℝ) ≤ (d.totient : ℝ) := by
    have : 1 ≤ d.totient := Nat.totient_pos.mpr hd
    exact_mod_cast this
  have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := lt_of_lt_of_le zero_lt_one hdt_ge
  have hIntDiff := integral_diff_abs_le hlo hm₁ hm₂ hl hlt hml₁ hmt₂ hgap₁ hgap₂
  have hTerm4 : |(∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) -
      ((∫ y in lo k..blkEndR k m₂, 1 / Real.log y) / (d.totient : ℝ) -
       (∫ y in lo k..blkEndR k m₁, 1 / Real.log y) / (d.totient : ℝ))| ≤
      2 * (blkStep k : ℝ) + 1 := by
    have hDiv : (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) -
        ((∫ y in lo k..blkEndR k m₂, 1 / Real.log y) / (d.totient : ℝ) -
         (∫ y in lo k..blkEndR k m₁, 1 / Real.log y) / (d.totient : ℝ)) =
        ((∫ y in l..t, 1 / Real.log y) -
         ((∫ y in lo k..blkEndR k m₂, 1 / Real.log y) -
          (∫ y in lo k..blkEndR k m₁, 1 / Real.log y))) / (d.totient : ℝ) := by
      ring
    rw [hDiv, abs_div, abs_of_pos hdt_pos]
    exact le_trans (div_le_self (abs_nonneg _) hdt_ge) hIntDiff
  have hMain : mainTerm d a l t = (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ) := by
    unfold mainTerm
    split_ifs
    rfl
  rw [hMain]
  set Vc : ℝ := ((intervalFilter Q d a l t e f).card : ℝ)
  set C1 : ℝ := ((Q ∩ prefixSet k d a m₁).card : ℝ)
  set C2 : ℝ := ((Q ∩ prefixSet k d a m₂).card : ℝ)
  set M1 : ℝ := (∫ y in lo k..blkEndR k m₁, 1 / Real.log y) / (d.totient : ℝ)
  set M2 : ℝ := (∫ y in lo k..blkEndR k m₂, 1 / Real.log y) / (d.totient : ℝ)
  set Mlt : ℝ := (∫ y in l..t, 1 / Real.log y) / (d.totient : ℝ)
  have hDecomp : Vc - Mlt = (Vc - (C2 - C1)) + (C2 - M2) - (C1 - M1) - (Mlt - (M2 - M1)) := by
    ring
  have hTri : |Vc - Mlt| ≤ |Vc - (C2 - C1)| + |C2 - M2| + |C1 - M1| + |Mlt - (M2 - M1)| := by
    rw [hDecomp]
    have hA := abs_sub ((Vc - (C2 - C1)) + (C2 - M2) - (C1 - M1)) (Mlt - (M2 - M1))
    have hB := abs_sub ((Vc - (C2 - C1)) + (C2 - M2)) (C1 - M1)
    have hC := abs_add_le (Vc - (C2 - C1)) (C2 - M2)
    linarith only [hA, hB, hC]
  have hStep0 : (0 : ℝ) ≤ (blkStep k : ℝ) := Nat.cast_nonneg _
  linarith only [hTri, hTerm1, hTerm2, hTerm3, hTerm4, hStep0]

theorem continuous_endpoints_reduction {k d a : ℕ} {Q : Finset ℕ} {E : ℝ}
    (hQ : Q ⊆ JW k) (hlo : 3 ≤ lo k) (hd_pos : 0 < d) (hd_dvd : d ∣ W k) (hE : 0 ≤ E)
    (hConc : Nat.Coprime a d → ∀ m ≤ numBlks k,
      |((Q ∩ prefixSet k d a m).card : ℝ) -
        (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ)| ≤ E)
    {l t : ℝ} (hl : lo k ≤ l) (hlt : l ≤ t) (ht : t ≤ hi k) (e f : Bool) :
    |((intervalFilter Q d a l t e f).card : ℝ) - mainTerm d a l t| ≤
      2 * E + 12 * (blkStep k : ℝ) + 12 := by
  by_cases hcop : Nat.Coprime a d
  · exact continuous_endpoints_of_coprime hQ hlo hd_pos hcop (hConc hcop) hl hlt ht e f
  · rw [intervalFilter_empty_of_not_coprime hQ hd_dvd hcop l t e f]
    simp only [mainTerm, hcop, ↓reduceIte, Finset.card_empty, Nat.cast_zero, sub_zero, abs_zero]
    have hStep0 : (0 : ℝ) ≤ (blkStep k : ℝ) := Nat.cast_nonneg _
    linarith only [hE, hStep0]

theorem continuous_endpoints_all {k : ℕ} {Q : Finset ℕ} {E : ℝ}
    (hQ : Q ⊆ JW k) (hlo : 3 ≤ lo k) (hE : 0 ≤ E)
    (hConc : ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d, Nat.Coprime a d → ∀ m ≤ numBlks k,
      |((Q ∩ prefixSet k d a m).card : ℝ) -
        (∫ y in lo k..blkEndR k m, 1 / Real.log y) / (d.totient : ℝ)| ≤ E) :
    ∀ d ∈ Finset.Icc 1 (w k), ∀ a < d,
      ∀ l t : ℝ, lo k ≤ l → l ≤ t → t ≤ hi k → ∀ e f : Bool,
        |((intervalFilter Q d a l t e f).card : ℝ) - mainTerm d a l t| ≤
          2 * E + 12 * (blkStep k : ℝ) + 12 := by
  intro d hd a ha l t hl hlt ht e f
  have hd_pos : 0 < d := by
    have h1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    omega
  have hd_dvd : d ∣ W k := by
    unfold W
    exact Finset.dvd_lcm (f := id) hd
  exact continuous_endpoints_reduction hQ hlo hd_pos hd_dvd hE (hConc d hd a ha) hl hlt ht e f

end Fb09
