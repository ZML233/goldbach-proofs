import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

private lemma two_dvd_X {k : ℕ} (hk : 1 ≤ k) : 2 ∣ X k := by
  unfold X
  exact dvd_pow_self 2 (by omega)

private lemma lo_eq_coe_qLo {k : ℕ} (hk : 1 ≤ k) : lo k = (qLo k : ℝ) := by
  unfold lo qLo
  have hdiv : 2 * (X k / 2) = X k := Nat.mul_div_cancel' (two_dvd_X hk)
  have hcast : (2 : ℝ) * ((X k / 2 : ℕ) : ℝ) = (X k : ℝ) := by
    exact_mod_cast hdiv
  linarith only [hcast]

private lemma hi_nonneg (k : ℕ) : 0 ≤ hi k := by
  unfold hi
  positivity

private lemma odd_of_coprime_of_two_dvd {q m : ℕ} (h2 : 2 ∣ m) (hcop : Nat.Coprime q m) : Odd q := by
  have h2cop : Nat.Coprime q 2 := hcop.coprime_dvd_right h2
  rcases Nat.even_or_odd q with hq | hq
  · exfalso
    rcases hq with ⟨t, rfl⟩
    have hd : 2 ∣ Nat.gcd (t + t) 2 := Nat.dvd_gcd ⟨t, by omega⟩ dvd_rfl
    rw [h2cop.gcd_eq_one] at hd
    omega
  · exact hq

lemma JW_eq_Ioc_filter {k : ℕ} (hk : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k) :
    JW k = (Finset.Ioc (qLo k) (qHi k)).filter fun q => Nat.Coprime q (W k) := by
  ext q
  simp only [JW, J, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  have hlo : lo k = (qLo k : ℝ) := lo_eq_coe_qLo (by omega)
  have hhi0 : 0 ≤ hi k := hi_nonneg k
  constructor
  · rintro ⟨⟨_, _, h1, h2⟩, hcop⟩
    refine ⟨⟨?_, ?_⟩, hcop⟩
    · rw [hlo] at h1
      exact_mod_cast h1
    · exact (Nat.le_floor_iff hhi0).mpr h2
  · rintro ⟨⟨h1, h2⟩, hcop⟩
    have hqhi : (q : ℝ) ≤ hi k := (Nat.le_floor_iff hhi0).mp h2
    refine ⟨⟨?_, odd_of_coprime_of_two_dvd h2W hcop, ?_, hqhi⟩, hcop⟩
    · have hH : (0 : ℝ) ≤ (H k : ℝ) := Nat.cast_nonneg _
      have hlt : (q : ℝ) < ((X k + 2 * H k : ℕ) : ℝ) := by
        push_cast
        linarith only [hqhi, hhi, hH]
      exact_mod_cast hlt
    · rw [hlo]
      exact_mod_cast h1

private lemma qLo_le_qHi_of_numBlks {k : ℕ} (hnum : 1 ≤ numBlks k) : qLo k ≤ qHi k := by
  by_contra h
  have hlt : qHi k < qLo k := Nat.lt_of_not_ge h
  have h0 : qHi k - qLo k = 0 := by omega
  simp [numBlks, h0] at hnum

private lemma blkStep_pos_of_numBlks {k : ℕ} (hnum : 1 ≤ numBlks k) : 0 < blkStep k := by
  by_contra h
  have h0 : blkStep k = 0 := by omega
  simp [numBlks, h0] at hnum

lemma blk_len_bounds {k j : ℕ} (hnum : 1 ≤ numBlks k) (hj : j < numBlks k) :
    blkStep k ≤ blkHi k j - blkLo k j ∧ blkHi k j - blkLo k j < 2 * blkStep k := by
  have hstep : 0 < blkStep k := blkStep_pos_of_numBlks hnum
  have hqle : qLo k ≤ qHi k := qLo_le_qHi_of_numBlks hnum
  by_cases hlt : j + 1 < numBlks k
  · simp only [blkHi, blkLo, hlt, ↓reduceIte]
    have hmul : (j + 1) * blkStep k = j * blkStep k + blkStep k := by ring
    omega
  · simp only [blkHi, blkLo, hlt, ↓reduceIte]
    have hjEq : j + 1 = numBlks k := by omega
    have hdiv : blkStep k * numBlks k + (qHi k - qLo k) % blkStep k = qHi k - qLo k := by
      simpa [numBlks] using Nat.div_add_mod (qHi k - qLo k) (blkStep k)
    have hmod : (qHi k - qLo k) % blkStep k < blkStep k := Nat.mod_lt _ hstep
    have hmul : blkStep k * numBlks k = j * blkStep k + blkStep k := by
      rw [← hjEq]
      ring
    omega

lemma blkLo_lt_blkHi {k j : ℕ} (hstep : 1 ≤ blkStep k) (hnum : 1 ≤ numBlks k)
    (hj : j < numBlks k) : blkLo k j < blkHi k j := by
  have h := (blk_len_bounds hnum hj).1
  omega

private lemma blkLoR_eq_coe {k j : ℕ} (hk : 1 ≤ k) : blkLoR k j = (blkLo k j : ℝ) := by
  unfold blkLoR
  split_ifs with hj
  · subst hj
    simp only [blkLo, zero_mul, add_zero]
    exact lo_eq_coe_qLo hk
  · rfl

private lemma coe_blkHi_le_blkHiR (k j : ℕ) : (blkHi k j : ℝ) ≤ blkHiR k j := by
  unfold blkHiR blkHi
  split_ifs with hlt
  · exact le_rfl
  · exact Nat.floor_le (hi_nonneg k)

private lemma blkHiR_le_coe_blkHi_add_one (k j : ℕ) : blkHiR k j ≤ (blkHi k j : ℝ) + 1 := by
  unfold blkHiR blkHi
  split_ifs with hlt
  · linarith only []
  · exact le_of_lt (Nat.lt_floor_add_one (hi k))

lemma blkLoR_le_blkHiR {k j : ℕ} (hk : 11 ≤ k) (hstep : 1 ≤ blkStep k)
    (hnum : 1 ≤ numBlks k) (hj : j < numBlks k) : blkLoR k j ≤ blkHiR k j := by
  rw [blkLoR_eq_coe (by omega)]
  have hlt : (blkLo k j : ℝ) < (blkHi k j : ℝ) := by
    exact_mod_cast blkLo_lt_blkHi hstep hnum hj
  exact le_trans (le_of_lt hlt) (coe_blkHi_le_blkHiR k j)

lemma blkHiR_eq_blkLoR_succ {k j : ℕ} (hj : j + 1 < numBlks k) :
    blkHiR k j = blkLoR k (j + 1) := by
  simp [blkHiR, blkHi, blkLoR, blkLo, hj]

lemma blkIdx_lt_numBlks {k q : ℕ} (hnum : 1 ≤ numBlks k) : blkIdx k q < numBlks k := by
  unfold blkIdx
  have hle : min ((q - qLo k - 1) / blkStep k) (numBlks k - 1) ≤ numBlks k - 1 :=
    min_le_right _ _
  omega

private lemma div_eq_iff_bounds {t j s : ℕ} (hs : 0 < s) :
    t / s = j ↔ j * s ≤ t ∧ t < (j + 1) * s := by
  have hdm := Nat.div_add_mod t s
  have hml := Nat.mod_lt t hs
  constructor
  · intro h
    subst h
    have h1 : s * (t / s) = (t / s) * s := Nat.mul_comm _ _
    have h2 : (t / s + 1) * s = (t / s) * s + s := by ring
    omega
  · rintro ⟨h1, h2⟩
    have h3 : (t / s) * s ≤ t := by
      have hcomm := Nat.mul_comm s (t / s)
      omega
    have h4 : t < (t / s + 1) * s := by
      have hmul : (t / s + 1) * s = s * (t / s) + s := by ring
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (t / s + 1) * s ≤ j * s := Nat.mul_le_mul_right s hlt
      omega
    · have hle : (j + 1) * s ≤ (t / s) * s := Nat.mul_le_mul_right s hgt
      omega

lemma blkIdx_spec {k q j : ℕ} (hk : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k)
    (hstep : 1 ≤ blkStep k) (hnum : 1 ≤ numBlks k) (hq : q ∈ JW k) (hj : j < numBlks k) :
    (q ∈ B k j) ↔ blkIdx k q = j := by
  have hqIoc := hq
  rw [JW_eq_Ioc_filter hk hhi h2W, Finset.mem_filter, Finset.mem_Ioc] at hqIoc
  obtain ⟨⟨hqlo, hqhi⟩, _⟩ := hqIoc
  simp only [B, Finset.mem_filter, hq, true_and]
  have hs : 0 < blkStep k := by omega
  by_cases hlt : j + 1 < numBlks k
  · simp only [blkLo, blkHi, hlt, ↓reduceIte, blkIdx]
    have hmin : min ((q - qLo k - 1) / blkStep k) (numBlks k - 1) = j ↔
        (q - qLo k - 1) / blkStep k = j := by
      constructor
      · intro h
        by_cases hc : (q - qLo k - 1) / blkStep k ≤ numBlks k - 1
        · rwa [min_eq_left hc] at h
        · rw [min_eq_right (by omega)] at h
          omega
      · intro h
        rw [h]
        exact min_eq_left (by omega)
    rw [hmin, div_eq_iff_bounds hs]
    omega
  · simp only [blkLo, blkHi, hlt, ↓reduceIte, blkIdx]
    have hjEq : j = numBlks k - 1 := by omega
    rw [← hjEq, min_eq_right_iff, Nat.le_div_iff_mul_le hs]
    constructor
    · rintro ⟨h1, _⟩
      omega
    · intro h1
      exact ⟨by omega, hqhi⟩

lemma mem_B_blkIdx {k q : ℕ} (hk : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k)
    (hstep : 1 ≤ blkStep k) (hnum : 1 ≤ numBlks k) (hq : q ∈ JW k) :
    q ∈ B k (blkIdx k q) :=
  (blkIdx_spec hk hhi h2W hstep hnum hq (blkIdx_lt_numBlks hnum)).mpr rfl

lemma JW_eq_biUnion_B {k : ℕ} (hk : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k)
    (hstep : 1 ≤ blkStep k) (hnum : 1 ≤ numBlks k) :
    JW k = (Finset.range (numBlks k)).biUnion (B k) := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro hq
    exact ⟨blkIdx k q, blkIdx_lt_numBlks hnum, mem_B_blkIdx hk hhi h2W hstep hnum hq⟩
  · rintro ⟨j, _, hqB⟩
    exact (Finset.mem_filter.mp hqB).1

lemma pairwiseDisjoint_B (k : ℕ) (hstep : 1 ≤ blkStep k) (hnum : 1 ≤ numBlks k) :
    Set.PairwiseDisjoint ↑(Finset.range (numBlks k)) (B k) := by
  have _ := hstep
  have _ := hnum
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  rw [Function.onFun, Finset.disjoint_left]
  intro q hqi hqj
  have hiB := (Finset.mem_filter.mp hqi).2
  have hjB := (Finset.mem_filter.mp hqj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi1 : i + 1 < numBlks k := by omega
    have hhiEq : blkHi k i = qLo k + (i + 1) * blkStep k := by simp [blkHi, hi1]
    have hmul : (i + 1) * blkStep k ≤ j * blkStep k := Nat.mul_le_mul_right _ hlt
    have hloEq : blkLo k j = qLo k + j * blkStep k := rfl
    omega
  · have hj1 : j + 1 < numBlks k := by omega
    have hhiEq : blkHi k j = qLo k + (j + 1) * blkStep k := by simp [blkHi, hj1]
    have hmul : (j + 1) * blkStep k ≤ i * blkStep k := Nat.mul_le_mul_right _ hgt
    have hloEq : blkLo k i = qLo k + i * blkStep k := rfl
    omega

private lemma blkHi_le_qHi {k j : ℕ} (hnum : 1 ≤ numBlks k) :
    blkHi k j ≤ qHi k := by
  unfold blkHi
  split_ifs with hlt
  · have hqle : qLo k ≤ qHi k := qLo_le_qHi_of_numBlks hnum
    have hmul : (j + 1) * blkStep k ≤ numBlks k * blkStep k :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv : numBlks k * blkStep k ≤ qHi k - qLo k := by
      simpa [numBlks] using Nat.div_mul_le_self (qHi k - qLo k) (blkStep k)
    omega
  · exact le_rfl

private lemma coprime_of_mod_eq {q m a : ℕ} (hmod : q % m = a) (hcop : Nat.Coprime a m) :
    Nat.Coprime q m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
  exact hcop.gcd_eq_one

lemma Bja_eq_Ioc_modEq {k j a : ℕ} (hk : 11 ≤ k) (hhi : hi k < (X k : ℝ)) (h2W : 2 ∣ W k)
    (hnum : 1 ≤ numBlks k) (hj : j < numBlks k) (ha : a < W k) (hcop : Nat.Coprime a (W k)) :
    Bja k j a = (Finset.Ioc (blkLo k j) (blkHi k j)).filter fun q => q % W k = a := by
  have _ := hj
  have _ := ha
  ext q
  simp only [Bja, B, Finset.mem_filter, Finset.mem_Ioc]
  rw [JW_eq_Ioc_filter hk hhi h2W, Finset.mem_filter, Finset.mem_Ioc]
  have hlo : qLo k ≤ blkLo k j := Nat.le_add_right _ _
  have hhiB : blkHi k j ≤ qHi k := blkHi_le_qHi hnum
  constructor
  · rintro ⟨⟨_, h1, h2⟩, hmod⟩
    exact ⟨⟨h1, h2⟩, hmod⟩
  · rintro ⟨⟨h1, h2⟩, hmod⟩
    refine ⟨⟨⟨⟨by omega, by omega⟩, coprime_of_mod_eq hmod hcop⟩, h1, h2⟩, hmod⟩

lemma sum_Bja_p0 {k j a : ℕ} (hpos : 0 < (Bja k j a).card) :
    (∑ _q ∈ Bja k j a, p0 k j a) =
      (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold p0
  have hne : ((Bja k j a).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  rw [mul_comm]
  exact div_mul_cancel₀ _ hne

private lemma card_Ioc_modEq_le_one (u v m a : ℕ) (huv : v ≤ u + m) :
    ((Finset.Ioc u v).filter fun q => q % m = a).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro q₁ hq₁ q₂ hq₂
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
  have hd1 := Nat.div_add_mod q₁ m
  have hd2 := Nat.div_add_mod q₂ m
  by_contra hne
  have hqne : q₁ / m ≠ q₂ / m := by
    intro hdiv
    rw [hdiv, hq₁.2, ← hq₂.2] at hd1
    omega
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · have hmul : m * (q₁ / m + 1) ≤ m * (q₂ / m) := Nat.mul_le_mul_left m hlt
    have hexp : m * (q₁ / m + 1) = m * (q₁ / m) + m := by ring
    omega
  · have hmul : m * (q₂ / m + 1) ≤ m * (q₁ / m) := Nat.mul_le_mul_left m hgt
    have hexp : m * (q₂ / m + 1) = m * (q₂ / m) + m := by ring
    omega

private lemma card_Ioc_modEq_eq_one (u m a : ℕ) (ha : a < m) :
    ((Finset.Ioc u (u + m)).filter fun q => q % m = a).card = 1 := by
  have hle : ((Finset.Ioc u (u + m)).filter fun q => q % m = a).card ≤ 1 :=
    card_Ioc_modEq_le_one u (u + m) m a le_rfl
  have hm : 0 < m := by omega
  have hge : 1 ≤ ((Finset.Ioc u (u + m)).filter fun q => q % m = a).card := by
    refine Finset.one_le_card.mpr ?_
    let r : ℕ := (a + m - (u + 1) % m) % m
    refine ⟨u + 1 + r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, ?_⟩⟩
    · have hr : r < m := Nat.mod_lt _ hm
      omega
    · have hmod_u : (u + 1) % m < m := Nat.mod_lt _ hm
      have h1 : (u + 1 + r) % m = ((u + 1) % m + (a + m - (u + 1) % m)) % m := by
        calc
          (u + 1 + r) % m = ((u + 1) % m + (a + m - (u + 1) % m) % m) % m := by
            dsimp only [r]
            rw [Nat.add_mod, Nat.mod_mod]
          _ = ((u + 1) % m + (a + m - (u + 1) % m)) % m := by
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have h2 : (u + 1) % m + (a + m - (u + 1) % m) = a + m := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  omega

private lemma card_Ioc_filter_split (u v w : ℕ) (huv : u ≤ v) (hvw : v ≤ w)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ioc u w).filter P).card =
      ((Finset.Ioc u v).filter P).card + ((Finset.Ioc v w).filter P).card := by
  have hunion : (Finset.Ioc u w).filter P =
      (Finset.Ioc u v).filter P ∪ (Finset.Ioc v w).filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hP⟩
      by_cases hxv : x ≤ v
      · exact Or.inl ⟨⟨h1, hxv⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hP⟩
    · rintro (⟨⟨h1, h2⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
      · exact ⟨⟨h1, le_trans h2 hvw⟩, hP⟩
      · exact ⟨⟨lt_of_le_of_lt huv h1, h2⟩, hP⟩
  have hdisj : Disjoint ((Finset.Ioc u v).filter P) ((Finset.Ioc v w).filter P) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_Ioc_add_mul_modEq (u q₀ m a : ℕ) (ha : a < m) :
    ((Finset.Ioc u (u + q₀ * m)).filter fun q => q % m = a).card = q₀ := by
  induction q₀ with
  | zero =>
    simp
  | succ q₀ ih =>
    have hmul : u + (q₀ + 1) * m = u + q₀ * m + m := by ring
    rw [hmul, card_Ioc_filter_split u (u + q₀ * m) (u + q₀ * m + m)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [ih, card_Ioc_modEq_eq_one (u + q₀ * m) m a ha]

private lemma card_Ioc_modEq_bounds {A B m a : ℕ} (hAB : A ≤ B) (ha : a < m) :
    (B - A) / m ≤ ((Finset.Ioc A B).filter fun q => q % m = a).card ∧
      ((Finset.Ioc A B).filter fun q => q % m = a).card ≤ (B - A) / m + 1 := by
  have hm : 0 < m := by omega
  let q₀ : ℕ := (B - A) / m
  have hdm : m * q₀ + (B - A) % m = B - A := Nat.div_add_mod (B - A) m
  have hrem : (B - A) % m < m := Nat.mod_lt _ hm
  have hcomm : m * q₀ = q₀ * m := Nat.mul_comm _ _
  have hmid1 : A ≤ A + q₀ * m := Nat.le_add_right _ _
  have hmid2 : A + q₀ * m ≤ B := by omega
  have htop : B ≤ A + q₀ * m + m := by omega
  rw [card_Ioc_filter_split A (A + q₀ * m) B hmid1 hmid2]
  rw [card_Ioc_add_mul_modEq A q₀ m a ha]
  have htail : ((Finset.Ioc (A + q₀ * m) B).filter fun q => q % m = a).card ≤ 1 :=
    card_Ioc_modEq_le_one (A + q₀ * m) B m a htop
  omega

private lemma finset_lcm_id_ne_zero (s : Finset ℕ) (h : ∀ x ∈ s, x ≠ 0) : s.lcm id ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert x s hx ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private lemma W_pos (k : ℕ) : 0 < W k := by
  unfold W
  refine Nat.pos_of_ne_zero (finset_lcm_id_ne_zero _ ?_)
  intro x hx
  have h1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  omega

private lemma pow_two_ge_300_cube (m : ℕ) (hm : 24 ≤ m) : 300 * m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hm2 : 24 * m ≤ m ^ 2 := by nlinarith only [hm]
    have hm3 : 24 * m ^ 2 ≤ m ^ 3 := by nlinarith only [hm, hm2]
    have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
    have hcube : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by linarith only [hm, hm2, hm3, hexp]
    linarith only [hpow, ih, hcube]

private lemma blkStep_ge_10_cube {k : ℕ} (hk : 48 ≤ k) : 10 * k ^ 3 ≤ blkStep k := by
  let m : ℕ := k / 2
  have hm24 : 24 ≤ m := by omega
  have h300 : 300 * m ^ 3 ≤ 2 ^ m := pow_two_ge_300_cube m hm24
  have hkm : k ≤ 3 * m := by omega
  have hcube : 10 * k ^ 3 ≤ 300 * m ^ 3 := by
    have h1 : k ^ 3 ≤ (3 * m) ^ 3 := Nat.pow_le_pow_left hkm 3
    have h2 : (3 * m) ^ 3 = 27 * m ^ 3 := by ring
    omega
  have hpow_le : 2 ^ m * 2 ^ m ≤ 2 ^ k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsqrt : 2 ^ m ≤ blkStep k := by
    unfold blkStep X
    exact Nat.le_sqrt.mpr hpow_le
  omega

private lemma one_le_blkStep (k : ℕ) : 1 ≤ blkStep k := by
  unfold blkStep X
  refine Nat.le_sqrt.mpr ?_
  simpa using Nat.one_le_two_pow (n := k)

private lemma one_le_numBlks {k : ℕ} (hk : 4 ≤ k) : 1 ≤ numBlks k := by
  have hstep_pos : 0 < blkStep k := one_le_blkStep k
  unfold numBlks
  rw [Nat.one_le_div_iff hstep_pos]
  have hXeq : X k = 4 * 2 ^ (k - 2) := by
    unfold X
    have hk2 : k = k - 2 + 2 := by omega
    conv_lhs => rw [hk2, pow_add]
    ring
  have hqLo : qLo k = 2 * 2 ^ (k - 2) := by
    unfold qLo
    rw [hXeq]
    omega
  have hqHi : 3 * 2 ^ (k - 2) ≤ qHi k := by
    unfold qHi
    refine Nat.le_floor ?_
    unfold hi
    have hXcast : (X k : ℝ) = 4 * (2 : ℝ) ^ (k - 2) := by exact_mod_cast hXeq
    have hH : (0 : ℝ) ≤ (H k : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith only [hXcast, hH]
  have hstep_le : blkStep k ≤ 2 ^ (k - 2) := by
    unfold blkStep X
    have hpow : 2 ^ k ≤ 2 ^ (k - 2) * 2 ^ (k - 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      Nat.sqrt (2 ^ k) ≤ Nat.sqrt (2 ^ (k - 2) * 2 ^ (k - 2)) := Nat.sqrt_le_sqrt hpow
      _ = 2 ^ (k - 2) := Nat.sqrt_eq (2 ^ (k - 2))
  omega

private lemma L_bounds {k : ℕ} (hk : 48 ≤ k) : (10 : ℝ) ≤ L k ∧ L k ≤ (k : ℝ) := by
  have hL : L k = (k : ℝ) * Real.log 2 := by
    unfold L X
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hkR : (48 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  constructor <;> nlinarith only [hL, hlog_gt, hlog_lt, hkR]

private lemma hi_lt_X {k : ℕ} (hk : 48 ≤ k) : hi k < (X k : ℝ) := by
  have hLb := L_bounds hk
  have hH : (H k : ℝ) < (L k) ^ 2 + 1 := by
    unfold H
    exact Nat.ceil_lt_add_one (sq_nonneg _)
  have hstep : 10 * k ^ 3 ≤ blkStep k := blkStep_ge_10_cube hk
  have hsqrt_le : blkStep k ≤ X k := Nat.sqrt_le_self (X k)
  have hXge : (10 : ℝ) * (k : ℝ) ^ 3 ≤ (X k : ℝ) := by
    have hnat : 10 * k ^ 3 ≤ X k := le_trans hstep hsqrt_le
    exact_mod_cast hnat
  have hkR : (48 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL2 : (L k) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith only [hLb.1, hLb.2]
  have h6H : 6 * (H k : ℝ) < (X k : ℝ) := by nlinarith only [hH, hL2, hXge, hkR]
  unfold hi
  linarith only [h6H]

private lemma blkHiR_le_hi {k j : ℕ} (hnum : 1 ≤ numBlks k) :
    blkHiR k j ≤ hi k := by
  unfold blkHiR
  split_ifs with hlt
  · have hle : (blkHi k j : ℝ) ≤ (qHi k : ℝ) := by
      exact_mod_cast blkHi_le_qHi hnum
    exact le_trans hle (Nat.floor_le (hi_nonneg k))
  · exact le_rfl

private lemma integral_inv_log_bounds {k j : ℕ} (hk : 48 ≤ k) (hj : j < numBlks k) :
    (blkHiR k j - blkLoR k j) / L k ≤ ∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y ∧
      (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) ≤
        (blkHiR k j - blkLoR k j) / (L k - Real.log 2) := by
  have hstep : 1 ≤ blkStep k := one_le_blkStep k
  have hnum : 1 ≤ numBlks k := one_le_numBlks (by omega)
  have hab : blkLoR k j ≤ blkHiR k j := blkLoR_le_blkHiR (by omega) hstep hnum hj
  have hLb := L_bounds hk
  have hlog_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLsub_pos : 0 < L k - Real.log 2 := by linarith only [hLb.1, hlog_lt]
  have hlo_le : lo k ≤ blkLoR k j := by
    rw [blkLoR_eq_coe (by omega), lo_eq_coe_qLo (by omega)]
    exact_mod_cast Nat.le_add_right (qLo k) (j * blkStep k)
  have hhi_le : blkHiR k j ≤ (X k : ℝ) :=
    le_trans (blkHiR_le_hi hnum) (le_of_lt (hi_lt_X hk))
  have hXpos : (0 : ℝ) < (X k : ℝ) := by
    unfold X
    positivity
  have hlo_pos : 0 < lo k := by
    unfold lo
    linarith only [hXpos]
  have hlog_lo : Real.log (lo k) = L k - Real.log 2 := by
    unfold lo L
    exact Real.log_div (ne_of_gt hXpos) (by norm_num)
  have hlog_mem : ∀ y ∈ Set.Icc (blkLoR k j) (blkHiR k j),
      L k - Real.log 2 ≤ Real.log y ∧ Real.log y ≤ L k := by
    intro y hy
    have hy_lo : lo k ≤ y := le_trans hlo_le hy.1
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy_lo
    have hy_X : y ≤ (X k : ℝ) := le_trans hy.2 hhi_le
    refine ⟨?_, ?_⟩
    · rw [← hlog_lo]
      exact Real.log_le_log hlo_pos hy_lo
    · unfold L
      exact Real.log_le_log hy_pos hy_X
  have hf_cont : ContinuousOn (fun y => 1 / Real.log y) (Set.uIcc (blkLoR k j) (blkHiR k j)) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.log continuousOn_id ?_
      intro y hy
      exact ne_of_gt (lt_of_lt_of_le hlo_pos (le_trans hlo_le hy.1))
    · intro y hy
      exact ne_of_gt (lt_of_lt_of_le hLsub_pos (hlog_mem y hy).1)
  have hf_int : IntervalIntegrable (fun y => 1 / Real.log y) MeasureTheory.volume
      (blkLoR k j) (blkHiR k j) :=
    hf_cont.intervalIntegrable
  constructor
  · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf_int
      fun y hy => one_div_le_one_div_of_le
        (lt_of_lt_of_le hLsub_pos (hlog_mem y hy).1) (hlog_mem y hy).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on hab hf_int intervalIntegrable_const
      fun y hy => one_div_le_one_div_of_le hLsub_pos (hlog_mem y hy).1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hmono
    exact hmono

private lemma p0_sandwich_algebra {D N Wℝ φℝ Lℝ Δ I : ℝ}
    (hL10 : 10 ≤ Lℝ) (hlog_lt : Real.log 2 < 0.7)
    (hWpos : 1 ≤ Wℝ) (hφpos : 0 < φℝ) (hNpos : 0 < N)
    (hWL_le_D : 10 * Wℝ * Lℝ ≤ D) (hW_le_D : 100 * Wℝ ≤ D)
    (hNW_lo : D - Wℝ ≤ N * Wℝ) (hNW_hi : N * Wℝ ≤ D + Wℝ)
    (hΔ_lo : D ≤ Δ) (hΔ_hi : Δ ≤ D + Wℝ)
    (hI_lo : Δ / Lℝ ≤ I) (hI_hi : I ≤ Δ / (Lℝ - Real.log 2)) :
    (Wℝ / (φℝ * Lℝ)) * (1 - 2 / Lℝ) ≤ (I / φℝ) / N ∧
      (I / φℝ) / N ≤ (Wℝ / (φℝ * Lℝ)) * (1 + 2 / Lℝ) := by
  have hLpos : 0 < Lℝ := by linarith only [hL10]
  have hLsub_pos : 0 < Lℝ - Real.log 2 := by linarith only [hL10, hlog_lt]
  have hφN_pos : 0 < φℝ * N := mul_pos hφpos hNpos
  have hφL_pos : 0 < φℝ * Lℝ := mul_pos hφpos hLpos
  rw [div_div]
  constructor
  · have hI1 : D / Lℝ ≤ I := le_trans (div_le_div_of_nonneg_right hΔ_lo hLpos.le) hI_lo
    have hstep1 : (D / Lℝ) / (φℝ * N) ≤ I / (φℝ * N) :=
      div_le_div_of_nonneg_right hI1 hφN_pos.le
    refine le_trans ?_ hstep1
    have hlhs : (Wℝ / (φℝ * Lℝ)) * (1 - 2 / Lℝ) = (Wℝ * (1 - 2 / Lℝ)) / (φℝ * Lℝ) := by ring
    have hrhs : (D / Lℝ) / (φℝ * N) = (D / N) / (φℝ * Lℝ) := by ring
    rw [hlhs, hrhs]
    refine div_le_div_of_nonneg_right ?_ hφL_pos.le
    rw [le_div_iff₀ hNpos]
    have h1sub : 0 ≤ 1 - 2 / Lℝ := by
      have : 2 / Lℝ ≤ 1 := (div_le_one hLpos).mpr (by linarith only [hL10])
      linarith only [this]
    have h2 : Wℝ * (1 - 2 / Lℝ) * N = (N * Wℝ) * (1 - 2 / Lℝ) := by ring
    rw [h2]
    refine le_trans (mul_le_mul_of_nonneg_right hNW_hi h1sub) ?_
    have hLne : Lℝ ≠ 0 := ne_of_gt hLpos
    have hrew : (D + Wℝ) * (1 - 2 / Lℝ) = ((D + Wℝ) * (Lℝ - 2)) / Lℝ := by
      field_simp [hLne]
    rw [hrew, div_le_iff₀ hLpos]
    nlinarith only [hWL_le_D, hWpos, hL10]
  · have hI1 : I ≤ (D + Wℝ) / (Lℝ - Real.log 2) :=
      le_trans hI_hi (div_le_div_of_nonneg_right hΔ_hi hLsub_pos.le)
    have hstep1 : I / (φℝ * N) ≤ ((D + Wℝ) / (Lℝ - Real.log 2)) / (φℝ * N) :=
      div_le_div_of_nonneg_right hI1 hφN_pos.le
    refine le_trans hstep1 ?_
    have hlhs : ((D + Wℝ) / (Lℝ - Real.log 2)) / (φℝ * N) =
        ((D + Wℝ) / ((Lℝ - Real.log 2) * N)) / φℝ := by
      rw [div_div, div_div]
      congr 1
      ring
    have hrhs : (Wℝ / (φℝ * Lℝ)) * (1 + 2 / Lℝ) = (Wℝ * (1 + 2 / Lℝ) / Lℝ) / φℝ := by ring
    rw [hlhs, hrhs]
    refine div_le_div_of_nonneg_right ?_ hφpos.le
    rw [div_le_div_iff₀ (mul_pos hLsub_pos hNpos) hLpos]
    have h1add_pos : 0 < 1 + 2 / Lℝ := by positivity
    have hprod_nonneg : 0 ≤ (1 + 2 / Lℝ) * (Lℝ - Real.log 2) :=
      mul_nonneg h1add_pos.le hLsub_pos.le
    have hrhs2 : Wℝ * (1 + 2 / Lℝ) * ((Lℝ - Real.log 2) * N) =
        (N * Wℝ) * ((1 + 2 / Lℝ) * (Lℝ - Real.log 2)) := by ring
    rw [hrhs2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hNW_lo hprod_nonneg)
    have hLne : Lℝ ≠ 0 := ne_of_gt hLpos
    have hrew : (D - Wℝ) * ((1 + 2 / Lℝ) * (Lℝ - Real.log 2)) =
        ((D - Wℝ) * ((Lℝ + 2) * (Lℝ - Real.log 2))) / Lℝ := by
      field_simp [hLne]
    rw [hrew, le_div_iff₀ hLpos]
    have hpoly : Lℝ ^ 2 + Lℝ ≤ (Lℝ + 2) * (Lℝ - Real.log 2) := by
      nlinarith only [hL10, hlog_lt]
    have hDsub : 0 ≤ D - Wℝ := by linarith only [hW_le_D, hWpos]
    have hDW : (D + Wℝ) * Lℝ * Lℝ ≤ (D - Wℝ) * (Lℝ ^ 2 + Lℝ) := by
      have hmid : 2 * Wℝ * Lℝ + Wℝ ≤ D := by linarith only [hWL_le_D, hW_le_D, hWpos]
      nlinarith only [hmid, hL10]
    exact le_trans hDW (mul_le_mul_of_nonneg_left hpoly hDsub)

lemma p0_sandwich :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((W k : ℝ) ≤ (L k) ^ 2 → 2 ∣ W k → ∀ j < numBlks k, ∀ a < W k,
        Nat.Coprime a (W k) →
          0 < (Bja k j a).card ∧
          ((W k : ℝ) / ((W k).totient * L k)) * (1 - 2 / L k) ≤ p0 k j a ∧
          p0 k j a ≤ ((W k : ℝ) / ((W k).totient * L k)) * (1 + 2 / L k)) := by
  refine Filter.eventually_atTop.mpr ⟨48, ?_⟩
  intro k hk Wle h2W j hj a ha hcop
  have hk11 : 11 ≤ k := by omega
  have hstep : 1 ≤ blkStep k := one_le_blkStep k
  have hnum : 1 ≤ numBlks k := one_le_numBlks (by omega)
  have hhi : hi k < (X k : ℝ) := hi_lt_X hk
  have hLb := L_bounds hk
  have hlog_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hWposNat : 0 < W k := W_pos k
  have hWpos : (1 : ℝ) ≤ (W k : ℝ) := by exact_mod_cast hWposNat
  have hφpos : (0 : ℝ) < ((W k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hWposNat
  have hlen : blkStep k ≤ blkHi k j - blkLo k j := (blk_len_bounds hnum hj).1
  have hblk_le : blkLo k j ≤ blkHi k j := le_of_lt (blkLo_lt_blkHi hstep hnum hj)
  have h10k3 : 10 * k ^ 3 ≤ blkHi k j - blkLo k j :=
    le_trans (blkStep_ge_10_cube hk) hlen
  have h10L3_le_D : 10 * (L k) ^ 3 ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) := by
    have h1 : (10 : ℝ) * (k : ℝ) ^ 3 ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) := by
      exact_mod_cast h10k3
    have h2 : (L k) ^ 3 ≤ (k : ℝ) ^ 3 := by
      have hL0 : 0 ≤ L k := by linarith only [hLb.1]
      exact pow_le_pow_left₀ hL0 hLb.2 3
    linarith only [h1, h2]
  have hWL_le_D : 10 * (W k : ℝ) * L k ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) := by
    nlinarith only [Wle, h10L3_le_D, hLb.1]
  have hW_le_D : 100 * (W k : ℝ) ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) := by
    nlinarith only [hWL_le_D, hLb.1, hWpos]
  have hBja_eq := Bja_eq_Ioc_modEq hk11 hhi h2W hnum hj ha hcop
  have hcard := card_Ioc_modEq_bounds hblk_le ha
  rw [← hBja_eq] at hcard
  have hW_le_D_nat : W k ≤ blkHi k j - blkLo k j := by
    have hcast : (W k : ℝ) ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) := by
      linarith only [hW_le_D, hWpos]
    exact_mod_cast hcast
  have hNposNat : 0 < (Bja k j a).card := by
    have hdiv1 : 1 ≤ (blkHi k j - blkLo k j) / W k :=
      (Nat.one_le_div_iff hWposNat).mpr hW_le_D_nat
    omega
  refine ⟨hNposNat, ?_⟩
  have hNpos : (0 : ℝ) < ((Bja k j a).card : ℝ) := by exact_mod_cast hNposNat
  have hNW_lo : ((blkHi k j - blkLo k j : ℕ) : ℝ) - (W k : ℝ) ≤
      ((Bja k j a).card : ℝ) * (W k : ℝ) := by
    have hdm := Nat.div_add_mod (blkHi k j - blkLo k j) (W k)
    have hmod := Nat.mod_lt (blkHi k j - blkLo k j) hWposNat
    have hnat : blkHi k j - blkLo k j ≤ (Bja k j a).card * W k + W k := by
      have hmul : W k * ((blkHi k j - blkLo k j) / W k) ≤ (Bja k j a).card * W k := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right (W k) hcard.1
      omega
    have hcast : ((blkHi k j - blkLo k j : ℕ) : ℝ) ≤
        ((Bja k j a).card : ℝ) * (W k : ℝ) + (W k : ℝ) := by
      exact_mod_cast hnat
    linarith only [hcast]
  have hNW_hi : ((Bja k j a).card : ℝ) * (W k : ℝ) ≤
      ((blkHi k j - blkLo k j : ℕ) : ℝ) + (W k : ℝ) := by
    have hnat : (Bja k j a).card * W k ≤ blkHi k j - blkLo k j + W k := by
      have h1 : (Bja k j a).card * W k ≤ ((blkHi k j - blkLo k j) / W k + 1) * W k :=
        Nat.mul_le_mul_right (W k) hcard.2
      have h2 : ((blkHi k j - blkLo k j) / W k) * W k ≤ blkHi k j - blkLo k j :=
        Nat.div_mul_le_self _ _
      have h3 : ((blkHi k j - blkLo k j) / W k + 1) * W k =
          ((blkHi k j - blkLo k j) / W k) * W k + W k := by ring
      omega
    exact_mod_cast hnat
  have hD_cast : ((blkHi k j - blkLo k j : ℕ) : ℝ) = (blkHi k j : ℝ) - (blkLo k j : ℝ) :=
    Nat.cast_sub hblk_le
  have hΔ_lo : ((blkHi k j - blkLo k j : ℕ) : ℝ) ≤ blkHiR k j - blkLoR k j := by
    rw [hD_cast, blkLoR_eq_coe (by omega)]
    linarith only [coe_blkHi_le_blkHiR k j]
  have hΔ_hi : blkHiR k j - blkLoR k j ≤ ((blkHi k j - blkLo k j : ℕ) : ℝ) + (W k : ℝ) := by
    rw [hD_cast, blkLoR_eq_coe (by omega)]
    linarith only [blkHiR_le_coe_blkHi_add_one k j, hWpos]
  have hInt := integral_inv_log_bounds hk hj
  unfold p0
  exact p0_sandwich_algebra hLb.1 hlog_lt hWpos hφpos hNpos
    hWL_le_D hW_le_D hNW_lo hNW_hi hΔ_lo hΔ_hi hInt.1 hInt.2

end Fb09
