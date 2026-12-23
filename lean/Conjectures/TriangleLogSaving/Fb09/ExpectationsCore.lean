import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)

/-! ### Exact `h = 0` deterministic reduction -/

theorem h0_exact_identities {k : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ JW k) (hZ : Disjoint Q (Z0 k)) :
    let S := Q ∩ win (X k)
    keep (X k) S = Q ∩ B0 k ∧
      hits (X k) S = ∅ ∧
      margin (X k) S = r (X k) S ∧
      gap (X k) S = -9 * r (X k) S := by
  intro S
  have hkeep : keep (X k) S = Q ∩ B0 k := by
    ext q
    simp only [S, keep, B0, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hqQ, hqwin⟩, hrough⟩
      have hqJW : q ∈ JW k := hQ hqQ
      have hqnotZ : q ∉ Z0 k := Finset.disjoint_left.mp hZ hqQ
      have hnotOr : ¬ (Nat.Prime (X k - q) ∨ hit (X k) q) := by
        intro hOr
        exact hqnotZ (Finset.mem_filter.mpr ⟨hqJW, hqwin, hrough, hOr⟩)
      rw [not_or] at hnotOr
      exact ⟨hqQ, hqJW, hqwin, hrough, hnotOr.1, hnotOr.2⟩
    · rintro ⟨hqQ, _, hqwin, hrough, _, _⟩
      exact ⟨⟨hqQ, hqwin⟩, hrough⟩
  have hhits : hits (X k) S = ∅ := by
    ext q
    simp only [hits, hkeep, B0, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨_, _, _, _, _, hnhit⟩, hhit⟩
      exact absurd hhit hnhit
    · intro h
      simp at h
  have hmargin : margin (X k) S = r (X k) S := by
    simp only [margin, hhits, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
  have hfilter : ((keep (X k) S).filter fun q => ¬ Nat.Prime (X k - q)) = keep (X k) S := by
    apply Finset.filter_true_of_mem
    intro q hq
    rw [hkeep, Finset.mem_inter] at hq
    exact (Finset.mem_filter.mp hq.2).2.2.2.1
  have hgap : gap (X k) S = -9 * r (X k) S := by
    simp only [gap, hhits, hfilter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    change r (X k) S - 10 * r (X k) S = -9 * r (X k) S
    ring
  exact ⟨hkeep, hhits, hmargin, hgap⟩

theorem h0_all_three_of_B0 {k : ℕ} {Q : Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hQ : Q ⊆ JW k) (hZ : Disjoint Q (Z0 k))
    (hB : c * scale (X k) ≤ ((Q ∩ B0 k).card : ℝ)) :
    let S := Q ∩ win (X k)
    c * scale (X k) ≤ r (X k) S ∧
      c * scale (X k) ≤ margin (X k) S ∧
      gap (X k) S ≤ -(c * scale (X k)) := by
  intro S
  rcases h0_exact_identities hQ hZ with ⟨hkeep, _, hmargin, hgap⟩
  have hr_eq : r (X k) S = ((Q ∩ B0 k).card : ℝ) := by
    rw [r, hkeep]
  have hr : c * scale (X k) ≤ r (X k) S := by
    rw [hr_eq]
    exact hB
  have hsc : 0 ≤ c * scale (X k) := mul_nonneg hc.le (scale_nonneg (X k))
  refine ⟨hr, ?_, ?_⟩
  · rw [hmargin]
    exact hr
  · rw [hgap]
    linarith only [hr, hsc]

theorem h0_all_three_of_hoeffding {k : ℕ} {Q : Finset ℕ} {c μ δ : ℝ}
    (hc : 0 < c) (hQ : Q ⊆ JW k) (hZ : Disjoint Q (Z0 k))
    (hdev : |((Q ∩ B0 k).card : ℝ) - μ| ≤ δ)
    (hμ : c * scale (X k) ≤ μ - δ) :
    let S := Q ∩ win (X k)
    c * scale (X k) ≤ r (X k) S ∧
      c * scale (X k) ≤ margin (X k) S ∧
      gap (X k) S ≤ -(c * scale (X k)) := by
  have hlo : μ - δ ≤ ((Q ∩ B0 k).card : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hdev).2
    linarith only [h1]
  exact h0_all_three_of_B0 hc hQ hZ (le_trans hμ hlo)

/-! ### Exact decomposition of `r`, `margin`, `gap` into `Pset`, `Aset`, `Dset` (and `Bset`) -/

def Pset (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (keep n S).filter fun q => Nat.Prime (n - q)

def Aset (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  hits n S

def Dset (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (keep n S).filter fun q => ¬ Nat.Prime (n - q)

def Bset (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Dset n S).filter fun q => ¬ hit n q

theorem keep_subset (n : ℕ) (S : Finset ℕ) : keep n S ⊆ S :=
  Finset.filter_subset _ _

theorem Pset_subset_keep (n : ℕ) (S : Finset ℕ) : Pset n S ⊆ keep n S :=
  Finset.filter_subset _ _

theorem Aset_subset_keep (n : ℕ) (S : Finset ℕ) : Aset n S ⊆ keep n S :=
  Finset.filter_subset _ _

theorem Dset_subset_keep (n : ℕ) (S : Finset ℕ) : Dset n S ⊆ keep n S :=
  Finset.filter_subset _ _

theorem Bset_subset_Dset (n : ℕ) (S : Finset ℕ) : Bset n S ⊆ Dset n S :=
  Finset.filter_subset _ _

theorem Pset_subset (n : ℕ) (S : Finset ℕ) : Pset n S ⊆ S :=
  (Pset_subset_keep n S).trans (keep_subset n S)

theorem Aset_subset (n : ℕ) (S : Finset ℕ) : Aset n S ⊆ S :=
  (Aset_subset_keep n S).trans (keep_subset n S)

theorem Dset_subset (n : ℕ) (S : Finset ℕ) : Dset n S ⊆ S :=
  (Dset_subset_keep n S).trans (keep_subset n S)

theorem Bset_subset (n : ℕ) (S : Finset ℕ) : Bset n S ⊆ S :=
  (Bset_subset_Dset n S).trans (Dset_subset n S)

theorem disjoint_Pset_Dset (n : ℕ) (S : Finset ℕ) : Disjoint (Pset n S) (Dset n S) := by
  rw [Finset.disjoint_left]
  intro q hP hD
  exact (Finset.mem_filter.mp hD).2 (Finset.mem_filter.mp hP).2

theorem Pset_union_Dset (n : ℕ) (S : Finset ℕ) : Pset n S ∪ Dset n S = keep n S := by
  ext q
  simp only [Pset, Dset, Finset.mem_union, Finset.mem_filter]
  tauto

theorem r_eq_P_add_D (n : ℕ) (S : Finset ℕ) :
    r n S = ((Pset n S).card : ℝ) + ((Dset n S).card : ℝ) := by
  unfold r
  have hcard : (Pset n S).card + (Dset n S).card = (keep n S).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_Pset_Dset n S), Pset_union_Dset]
  exact_mod_cast hcard.symm

theorem margin_eq (n : ℕ) (S : Finset ℕ) :
    margin n S = ((Pset n S).card : ℝ) + ((Dset n S).card : ℝ) - 4 * ((Aset n S).card : ℝ) := by
  rw [margin, r_eq_P_add_D, Aset]

theorem gap_eq (n : ℕ) (S : Finset ℕ) :
    gap n S = ((Pset n S).card : ℝ) + 30 * ((Aset n S).card : ℝ) - 9 * ((Dset n S).card : ℝ) := by
  change r n S + 30 * ((Aset n S).card : ℝ) - 10 * ((Dset n S).card : ℝ) = _
  rw [r_eq_P_add_D]
  ring

theorem keep_inter (n : ℕ) (Q T : Finset ℕ) : keep n (Q ∩ T) = Q ∩ keep n T := by
  ext q
  simp only [keep, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem hits_inter (n : ℕ) (Q T : Finset ℕ) : hits n (Q ∩ T) = Q ∩ hits n T := by
  ext q
  simp only [hits, keep_inter, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem Pset_inter (n : ℕ) (Q T : Finset ℕ) : Pset n (Q ∩ T) = Q ∩ Pset n T := by
  ext q
  simp only [Pset, keep_inter, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem Aset_inter (n : ℕ) (Q T : Finset ℕ) : Aset n (Q ∩ T) = Q ∩ Aset n T :=
  hits_inter n Q T

theorem Dset_inter (n : ℕ) (Q T : Finset ℕ) : Dset n (Q ∩ T) = Q ∩ Dset n T := by
  ext q
  simp only [Dset, keep_inter, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem Bset_inter (n : ℕ) (Q T : Finset ℕ) : Bset n (Q ∩ T) = Q ∩ Bset n T := by
  ext q
  simp only [Bset, Dset_inter, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem Pset_inter_win_of_subset {n : ℕ} {Q U : Finset ℕ} (hQ : Q ⊆ U) :
    Pset n (Q ∩ win n) = Q ∩ Pset n (U ∩ win n) := by
  have hQU : Q ∩ win n = Q ∩ (U ∩ win n) := by
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hQ]
  rw [hQU, Pset_inter]

theorem Aset_inter_win_of_subset {n : ℕ} {Q U : Finset ℕ} (hQ : Q ⊆ U) :
    Aset n (Q ∩ win n) = Q ∩ Aset n (U ∩ win n) := by
  have hQU : Q ∩ win n = Q ∩ (U ∩ win n) := by
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hQ]
  rw [hQU, Aset_inter]

theorem Dset_inter_win_of_subset {n : ℕ} {Q U : Finset ℕ} (hQ : Q ⊆ U) :
    Dset n (Q ∩ win n) = Q ∩ Dset n (U ∩ win n) := by
  have hQU : Q ∩ win n = Q ∩ (U ∩ win n) := by
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hQ]
  rw [hQU, Dset_inter]

theorem Bset_inter_win_of_subset {n : ℕ} {Q U : Finset ℕ} (hQ : Q ⊆ U) :
    Bset n (Q ∩ win n) = Q ∩ Bset n (U ∩ win n) := by
  have hQU : Q ∩ win n = Q ∩ (U ∩ win n) := by
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hQ]
  rw [hQU, Bset_inter]

theorem disjoint_Aset_Bset (n : ℕ) (S : Finset ℕ) : Disjoint (Aset n S) (Bset n S) := by
  rw [Finset.disjoint_left]
  intro q hA hB
  exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2

theorem Aset_subset_Dset {n : ℕ} {S : Finset ℕ} (hn : 11 ≤ n) (hS : S ⊆ win n) :
    Aset n S ⊆ Dset n S := by
  intro q hq
  rw [Aset, hits, Finset.mem_filter] at hq
  rw [Dset, Finset.mem_filter]
  refine ⟨hq.1, ?_⟩
  have hqwin : q ∈ win n := hS (keep_subset n S hq.1)
  have hwin : n < 2 * q ∧ 4 * q ≤ 3 * n := (Finset.mem_filter.mp hqwin).2
  rcases hq.2 with ⟨p, _, hpPrime, _, hp5, hpdvd⟩
  have h4p_lt : 4 * p < n := by
    by_contra hge
    have hle : n ≤ 4 * p := Nat.le_of_not_lt hge
    have hpow1 : n ^ 5 ≤ (4 * p) ^ 5 := Nat.pow_le_pow_left hle 5
    have hpow2 : (4 * p) ^ 5 = 1024 * p ^ 5 := by ring
    have hpow3 : 1024 * p ^ 5 ≤ 1024 * n ^ 2 := Nat.mul_le_mul_left 1024 hp5
    have h1024 : 1024 < n ^ 3 := by
      have h11 : 11 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      omega
    have hn2_pos : 0 < n ^ 2 := by positivity
    have hpow4 : 1024 * n ^ 2 < n ^ 3 * n ^ 2 := Nat.mul_lt_mul_of_pos_right h1024 hn2_pos
    have hpow5 : n ^ 3 * n ^ 2 = n ^ 5 := by ring
    omega
  have hplt : p < n - q := by omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hpdvd with hp1 | hpeq
  · exact hpPrime.ne_one hp1
  · omega

theorem Aset_union_Bset_of_subset {n : ℕ} {S : Finset ℕ} (hAD : Aset n S ⊆ Dset n S) :
    Aset n S ∪ Bset n S = Dset n S := by
  ext q
  simp only [Finset.mem_union, Bset, Finset.mem_filter]
  constructor
  · rintro (hA | ⟨hD, _⟩)
    · exact hAD hA
    · exact hD
  · intro hD
    by_cases hhit : hit n q
    · left
      exact Finset.mem_filter.mpr ⟨Dset_subset_keep n S hD, hhit⟩
    · right
      exact ⟨hD, hhit⟩

theorem Dset_card_eq_A_add_B {n : ℕ} {S : Finset ℕ} (hAD : Aset n S ⊆ Dset n S) :
    ((Dset n S).card : ℝ) = ((Aset n S).card : ℝ) + ((Bset n S).card : ℝ) := by
  have hcard : (Aset n S).card + (Bset n S).card = (Dset n S).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_Aset_Bset n S), Aset_union_Bset_of_subset hAD]
  exact_mod_cast hcard.symm

theorem r_eq_P_add_A_add_B {n : ℕ} {S : Finset ℕ} (hAD : Aset n S ⊆ Dset n S) :
    r n S = ((Pset n S).card : ℝ) + ((Aset n S).card : ℝ) + ((Bset n S).card : ℝ) := by
  rw [r_eq_P_add_D, Dset_card_eq_A_add_B hAD]
  ring

theorem margin_eq_PAB {n : ℕ} {S : Finset ℕ} (hAD : Aset n S ⊆ Dset n S) :
    margin n S =
      ((Pset n S).card : ℝ) - 3 * ((Aset n S).card : ℝ) + ((Bset n S).card : ℝ) := by
  rw [margin_eq, Dset_card_eq_A_add_B hAD]
  ring

theorem gap_eq_PAB {n : ℕ} {S : Finset ℕ} (hAD : Aset n S ⊆ Dset n S) :
    gap n S =
      ((Pset n S).card : ℝ) + 21 * ((Aset n S).card : ℝ) - 9 * ((Bset n S).card : ℝ) := by
  rw [gap_eq, Dset_card_eq_A_add_B hAD]
  ring

theorem Bset_X_eq_B0 (k : ℕ) : Bset (X k) (JW k ∩ win (X k)) = B0 k := by
  ext q
  simp only [Bset, Dset, keep, B0, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem Pset_union_Aset_X_eq_Z0 (k : ℕ) :
    Pset (X k) (JW k ∩ win (X k)) ∪ Aset (X k) (JW k ∩ win (X k)) = Z0 k := by
  ext q
  simp only [Pset, Aset, hits, keep, Z0, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
  tauto

/-! ### Perturbation bound comparing `pPrime` against `p0` -/

theorem sum_pPrime_sub_p0_eq (k : ℕ) (T : Finset ℕ) :
    (∑ q ∈ T, pPrime k q) - (∑ q ∈ T, p0 k (blkIdx k q) (q % W k)) =
      (∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)) -
        (∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k)) := by
  rw [← Finset.sum_sub_distrib]
  have hsumN :
      (∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)) =
        ∑ q ∈ T, if q ∈ N0 k then bonus k (blkIdx k q) (q % W k) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hsumZ :
      (∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k)) =
        ∑ q ∈ T, if q ∈ Z0 k then p0 k (blkIdx k q) (q % W k) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [hsumN, hsumZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro q _
  by_cases hqZ : q ∈ Z0 k
  · have hqN : q ∉ N0 k := Finset.disjoint_left.mp (disjoint_Z0_N0 k) hqZ
    simp [pPrime, hqZ, hqN]
  · by_cases hqN : q ∈ N0 k
    · simp [pPrime, hqZ, hqN]
    · simp [pPrime, hqZ, hqN]

theorem sum_pPrime_eq_sum_p0_of_disjoint {k : ℕ} {T : Finset ℕ}
    (hZ : Disjoint T (Z0 k)) (hN : Disjoint T (N0 k)) :
    ∑ q ∈ T, pPrime k q = ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) := by
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hqZ : q ∉ Z0 k := Finset.disjoint_left.mp hZ hq
  have hqN : q ∉ N0 k := Finset.disjoint_left.mp hN hq
  simp [pPrime, hqZ, hqN]

theorem sum_pPrime_B0_eq (k : ℕ) :
    ∑ q ∈ B0 k, pPrime k q = ∑ q ∈ B0 k, p0 k (blkIdx k q) (q % W k) :=
  sum_pPrime_eq_sum_p0_of_disjoint (disjoint_B0_Z0 k) (disjoint_B0_N0 k)

theorem sum_pPrime_sub_p0_le {k : ℕ} {T : Finset ℕ} (hT : T ⊆ JW k)
    {ε Pmax : ℝ} (hε : 0 ≤ ε)
    (hPmax : ∀ q ∈ T, 0 ≤ p0 k (blkIdx k q) (q % W k) ∧ p0 k (blkIdx k q) (q % W k) ≤ Pmax)
    (hbon : ∀ q ∈ T ∩ N0 k, 0 ≤ bonus k (blkIdx k q) (q % W k) ∧
      bonus k (blkIdx k q) (q % W k) ≤ ε * p0 k (blkIdx k q) (q % W k)) :
    |(∑ q ∈ T, pPrime k q) - (∑ q ∈ T, p0 k (blkIdx k q) (q % W k))| ≤
      ε * (∑ q ∈ T, p0 k (blkIdx k q) (q % W k)) + Pmax * ((T ∩ Z0 k).card : ℝ) := by
  have _ := hT
  rw [sum_pPrime_sub_p0_eq]
  have hN_nonneg : 0 ≤ ∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k) :=
    Finset.sum_nonneg fun q hq => (hbon q hq).1
  have hZ_nonneg : 0 ≤ ∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k) :=
    Finset.sum_nonneg fun q hq => (hPmax q (Finset.mem_inter.mp hq).1).1
  have hN_le :
      ∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k) ≤
        ε * ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) := by
    calc
      ∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)
          ≤ ∑ q ∈ T ∩ N0 k, ε * p0 k (blkIdx k q) (q % W k) :=
            Finset.sum_le_sum fun q hq => (hbon q hq).2
      _ ≤ ∑ q ∈ T, ε * p0 k (blkIdx k q) (q % W k) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun q hq _ =>
              mul_nonneg hε (hPmax q hq).1
      _ = ε * ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) := by
            rw [Finset.mul_sum]
  have hZ_le :
      ∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k) ≤ Pmax * ((T ∩ Z0 k).card : ℝ) := by
    calc
      ∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k)
          ≤ ∑ _q ∈ T ∩ Z0 k, Pmax :=
            Finset.sum_le_sum fun q hq => (hPmax q (Finset.mem_inter.mp hq).1).2
      _ = Pmax * ((T ∩ Z0 k).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    |(∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)) -
        (∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k))|
        ≤ |∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)| +
            |∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k)| := abs_sub _ _
    _ = (∑ q ∈ T ∩ N0 k, bonus k (blkIdx k q) (q % W k)) +
          (∑ q ∈ T ∩ Z0 k, p0 k (blkIdx k q) (q % W k)) := by
            rw [abs_of_nonneg hN_nonneg, abs_of_nonneg hZ_nonneg]
    _ ≤ ε * (∑ q ∈ T, p0 k (blkIdx k q) (q % W k)) + Pmax * ((T ∩ Z0 k).card : ℝ) := by
            linarith only [hN_le, hZ_le]

theorem abs_sum_sub_mul_card_le {T : Finset ℕ} {f : ℕ → ℝ} {c η : ℝ}
    (h : ∀ q ∈ T, |f q - c| ≤ η) :
    |(∑ q ∈ T, f q) - c * (T.card : ℝ)| ≤ η * (T.card : ℝ) := by
  have hconst : c * (T.card : ℝ) = ∑ _q ∈ T, c := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst, ← Finset.sum_sub_distrib]
  calc
    |∑ q ∈ T, (f q - c)| ≤ ∑ q ∈ T, |f q - c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ T, η := Finset.sum_le_sum h
    _ = η * (T.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sum_p0_bounds {k : ℕ} {T : Finset ℕ} {pMin pMax : ℝ}
    (h : ∀ q ∈ T, pMin ≤ p0 k (blkIdx k q) (q % W k) ∧ p0 k (blkIdx k q) (q % W k) ≤ pMax) :
    pMin * (T.card : ℝ) ≤ ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤ pMax * (T.card : ℝ) := by
  constructor
  · calc
      pMin * (T.card : ℝ) = ∑ _q ∈ T, pMin := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) := Finset.sum_le_sum fun q hq => (h q hq).1
  · calc
      ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤ ∑ _q ∈ T, pMax :=
        Finset.sum_le_sum fun q hq => (h q hq).2
      _ = pMax * (T.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sum_pPrime_sub_const_le {k : ℕ} {T : Finset ℕ} (hT : T ⊆ JW k)
    {ε Pmax pBar η : ℝ} (hε : 0 ≤ ε)
    (hPmax : ∀ q ∈ T, 0 ≤ p0 k (blkIdx k q) (q % W k) ∧ p0 k (blkIdx k q) (q % W k) ≤ Pmax)
    (hbon : ∀ q ∈ T ∩ N0 k, 0 ≤ bonus k (blkIdx k q) (q % W k) ∧
      bonus k (blkIdx k q) (q % W k) ≤ ε * p0 k (blkIdx k q) (q % W k))
    (hpBar : ∀ q ∈ T, |p0 k (blkIdx k q) (q % W k) - pBar| ≤ η) :
    |(∑ q ∈ T, pPrime k q) - pBar * (T.card : ℝ)| ≤
      (η + ε * Pmax) * (T.card : ℝ) + Pmax * ((T ∩ Z0 k).card : ℝ) := by
  have h1 := sum_pPrime_sub_p0_le hT hε hPmax hbon
  have h2 := abs_sum_sub_mul_card_le hpBar
  have h3 : ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤ Pmax * (T.card : ℝ) := by
    calc
      ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤ ∑ _q ∈ T, Pmax :=
        Finset.sum_le_sum fun q hq => (hPmax q hq).2
      _ = Pmax * (T.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h4 : ε * ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤ ε * (Pmax * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 hε
  have htri :
      |(∑ q ∈ T, pPrime k q) - pBar * (T.card : ℝ)| ≤
        |(∑ q ∈ T, pPrime k q) - (∑ q ∈ T, p0 k (blkIdx k q) (q % W k))| +
          |(∑ q ∈ T, p0 k (blkIdx k q) (q % W k)) - pBar * (T.card : ℝ)| :=
    abs_sub_le _ _ _
  linarith only [h1, h2, h4, htri]

/-! ### Margin transfer lemmas for `h ≥ 1` (and concrete `c = 1 / 50` specializations) -/

theorem margin_transfer_of_bounds {n : ℕ} {S : Finset ℕ}
    {c pLo aLo aHi dLo dHi : ℝ}
    (hP : pLo ≤ ((Pset n S).card : ℝ))
    (hAlo : aLo ≤ ((Aset n S).card : ℝ))
    (hAhi : ((Aset n S).card : ℝ) ≤ aHi)
    (hDlo : dLo ≤ ((Dset n S).card : ℝ))
    (hDhi : ((Dset n S).card : ℝ) ≤ dHi)
    (hr : c * scale n ≤ pLo + dLo)
    (hmargin : c * scale n ≤ pLo + dLo - 4 * aHi)
    (hgap : c * scale n ≤ pLo + 30 * aLo - 9 * dHi) :
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [r_eq_P_add_D]
    linarith only [hP, hDlo, hr]
  · rw [margin_eq]
    linarith only [hP, hDlo, hAhi, hmargin]
  · rw [gap_eq]
    linarith only [hP, hAlo, hDhi, hgap]

theorem margin_transfer_of_hoeffding {n : ℕ} {S : Finset ℕ}
    {c μP μA μD pLo aLo aHi dLo dHi δ : ℝ}
    (hμP : pLo ≤ μP)
    (hμAlo : aLo ≤ μA) (hμAhi : μA ≤ aHi)
    (hμDlo : dLo ≤ μD) (hμDhi : μD ≤ dHi)
    (hdevP : |((Pset n S).card : ℝ) - μP| ≤ δ)
    (hdevA : |((Aset n S).card : ℝ) - μA| ≤ δ)
    (hdevD : |((Dset n S).card : ℝ) - μD| ≤ δ)
    (hr : c * scale n ≤ pLo + dLo - 2 * δ)
    (hmargin : c * scale n ≤ pLo + dLo - 4 * aHi - 6 * δ)
    (hgap : c * scale n ≤ pLo + 30 * aLo - 9 * dHi - 40 * δ) :
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S := by
  have hP : pLo - δ ≤ ((Pset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevP).2
    linarith only [h, hμP]
  have hAlo : aLo - δ ≤ ((Aset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevA).2
    linarith only [h, hμAlo]
  have hAhi : ((Aset n S).card : ℝ) ≤ aHi + δ := by
    have h := (abs_sub_le_iff.mp hdevA).1
    linarith only [h, hμAhi]
  have hDlo : dLo - δ ≤ ((Dset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevD).2
    linarith only [h, hμDlo]
  have hDhi : ((Dset n S).card : ℝ) ≤ dHi + δ := by
    have h := (abs_sub_le_iff.mp hdevD).1
    linarith only [h, hμDhi]
  refine margin_transfer_of_bounds hP hAlo hAhi hDlo hDhi ?_ ?_ ?_
  · linarith only [hr]
  · linarith only [hmargin]
  · linarith only [hgap]

theorem margin_transfer_of_abs_dev {n : ℕ} {S : Finset ℕ}
    {c μP μA μD δ : ℝ}
    (hdevP : |((Pset n S).card : ℝ) - μP| ≤ δ)
    (hdevA : |((Aset n S).card : ℝ) - μA| ≤ δ)
    (hdevD : |((Dset n S).card : ℝ) - μD| ≤ δ)
    (hr : c * scale n ≤ μP + μD - 2 * δ)
    (hmargin : c * scale n ≤ μP + μD - 4 * μA - 6 * δ)
    (hgap : c * scale n ≤ μP + 30 * μA - 9 * μD - 40 * δ) :
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S :=
  margin_transfer_of_hoeffding le_rfl le_rfl le_rfl le_rfl le_rfl
    hdevP hdevA hdevD hr hmargin hgap

theorem margin_transfer_of_hoeffding_PAB {n : ℕ} {S : Finset ℕ}
    {c μP μA μB pLo aLo aHi bLo bHi δ : ℝ}
    (hAD : Aset n S ⊆ Dset n S)
    (hμP : pLo ≤ μP)
    (hμAlo : aLo ≤ μA) (hμAhi : μA ≤ aHi)
    (hμBlo : bLo ≤ μB) (hμBhi : μB ≤ bHi)
    (hdevP : |((Pset n S).card : ℝ) - μP| ≤ δ)
    (hdevA : |((Aset n S).card : ℝ) - μA| ≤ δ)
    (hdevB : |((Bset n S).card : ℝ) - μB| ≤ δ)
    (hr : c * scale n ≤ pLo + aLo + bLo - 3 * δ)
    (hmargin : c * scale n ≤ pLo - 3 * aHi + bLo - 5 * δ)
    (hgap : c * scale n ≤ pLo + 21 * aLo - 9 * bHi - 31 * δ) :
    c * scale n ≤ r n S ∧ c * scale n ≤ margin n S ∧ c * scale n ≤ gap n S := by
  have hP : pLo - δ ≤ ((Pset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevP).2
    linarith only [h, hμP]
  have hAlo : aLo - δ ≤ ((Aset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevA).2
    linarith only [h, hμAlo]
  have hAhi : ((Aset n S).card : ℝ) ≤ aHi + δ := by
    have h := (abs_sub_le_iff.mp hdevA).1
    linarith only [h, hμAhi]
  have hBlo : bLo - δ ≤ ((Bset n S).card : ℝ) := by
    have h := (abs_sub_le_iff.mp hdevB).2
    linarith only [h, hμBlo]
  have hBhi : ((Bset n S).card : ℝ) ≤ bHi + δ := by
    have h := (abs_sub_le_iff.mp hdevB).1
    linarith only [h, hμBhi]
  refine ⟨?_, ?_, ?_⟩
  · rw [r_eq_P_add_A_add_B hAD]
    linarith only [hP, hAlo, hBlo, hr]
  · rw [margin_eq_PAB hAD]
    linarith only [hP, hAhi, hBlo, hmargin]
  · rw [gap_eq_PAB hAD]
    linarith only [hP, hAlo, hBhi, hgap]

theorem margin_transfer_one_fiftieth {n : ℕ} {S : Finset ℕ}
    {κ μP μA μD δ : ℝ}
    (hκ : (3 / 10 : ℝ) * scale n ≤ κ)
    (hδ : 40 * δ ≤ (1 / 20 : ℝ) * scale n)
    (hμP : (9 / 10 : ℝ) * κ ≤ μP)
    (hμAlo : (26 / 100 : ℝ) * κ ≤ μA) (hμAhi : μA ≤ (32 / 100 : ℝ) * κ)
    (hμDlo : (64 / 100 : ℝ) * κ ≤ μD) (hμDhi : μD ≤ (75 / 100 : ℝ) * κ)
    (hdevP : |((Pset n S).card : ℝ) - μP| ≤ δ)
    (hdevA : |((Aset n S).card : ℝ) - μA| ≤ δ)
    (hdevD : |((Dset n S).card : ℝ) - μD| ≤ δ) :
    (1 / 50 : ℝ) * scale n ≤ r n S ∧
      (1 / 50 : ℝ) * scale n ≤ margin n S ∧
      (1 / 50 : ℝ) * scale n ≤ gap n S := by
  have hsc : 0 ≤ scale n := scale_nonneg n
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hdevP
  refine margin_transfer_of_hoeffding hμP hμAlo hμAhi hμDlo hμDhi hdevP hdevA hdevD ?_ ?_ ?_
  · linarith only [hκ, hδ, hsc, hδ0]
  · linarith only [hκ, hδ, hsc, hδ0]
  · linarith only [hκ, hδ, hsc, hδ0]

theorem margin_transfer_one_fiftieth_PAB {n : ℕ} {S : Finset ℕ}
    {κ μP μA μB δ : ℝ}
    (hAD : Aset n S ⊆ Dset n S)
    (hκ : (3 / 10 : ℝ) * scale n ≤ κ)
    (hδ : 31 * δ ≤ (1 / 20 : ℝ) * scale n)
    (hμP : (9 / 10 : ℝ) * κ ≤ μP)
    (hμAlo : (26 / 100 : ℝ) * κ ≤ μA) (hμAhi : μA ≤ (32 / 100 : ℝ) * κ)
    (hμBlo : (36 / 100 : ℝ) * κ ≤ μB) (hμBhi : μB ≤ (45 / 100 : ℝ) * κ)
    (hdevP : |((Pset n S).card : ℝ) - μP| ≤ δ)
    (hdevA : |((Aset n S).card : ℝ) - μA| ≤ δ)
    (hdevB : |((Bset n S).card : ℝ) - μB| ≤ δ) :
    (1 / 50 : ℝ) * scale n ≤ r n S ∧
      (1 / 50 : ℝ) * scale n ≤ margin n S ∧
      (1 / 50 : ℝ) * scale n ≤ gap n S := by
  have hsc : 0 ≤ scale n := scale_nonneg n
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hdevP
  refine margin_transfer_of_hoeffding_PAB hAD hμP hμAlo hμAhi hμBlo hμBhi
    hdevP hdevA hdevB ?_ ?_ ?_
  · linarith only [hκ, hδ, hsc, hδ0]
  · linarith only [hκ, hδ, hsc, hδ0]
  · linarith only [hκ, hδ, hsc, hδ0]

theorem h0_all_three_one_fiftieth {k : ℕ} {Q : Finset ℕ} {κ μB0 δ : ℝ}
    (hQ : Q ⊆ JW k) (hZ : Disjoint Q (Z0 k))
    (hκ : (3 / 10 : ℝ) * scale (X k) ≤ κ)
    (hμB0 : (36 / 100 : ℝ) * κ ≤ μB0)
    (hδ : δ ≤ (1 / 20 : ℝ) * scale (X k))
    (hdev : |((Q ∩ B0 k).card : ℝ) - μB0| ≤ δ) :
    let S := Q ∩ win (X k)
    (1 / 50 : ℝ) * scale (X k) ≤ r (X k) S ∧
      (1 / 50 : ℝ) * scale (X k) ≤ margin (X k) S ∧
      gap (X k) S ≤ -((1 / 50 : ℝ) * scale (X k)) := by
  have hc : (0 : ℝ) < 1 / 50 := by norm_num
  have hsc : 0 ≤ scale (X k) := scale_nonneg (X k)
  refine h0_all_three_of_hoeffding hc hQ hZ hdev ?_
  linarith only [hκ, hμB0, hδ, hsc]

end Fb09
