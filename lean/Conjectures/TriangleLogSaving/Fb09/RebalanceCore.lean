import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

open scoped Classical

def M1 (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Ioc (w k) (Nat.sqrt ⌊L k⌋₊)).filter Nat.Prime, p

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ m ∈ s, m → ∃ m ∈ s, p ∣ m := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact (hp.not_dvd_one (by simpa using h)).elim
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨m, hms, hpm⟩
      exact ⟨m, Finset.mem_insert_of_mem hms, hpm⟩

lemma coprime_M1_W (k : ℕ) : Nat.Coprime (M1 k) (W k) := by
  unfold M1
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpMem := Finset.mem_filter.mp hp
  have hpGt : w k < p := (Finset.mem_Ioc.mp hpMem.1).1
  have hpPrime : Nat.Prime p := hpMem.2
  rw [hpPrime.coprime_iff_not_dvd]
  intro hpDvdW
  have hW_dvd : W k ∣ ∏ m ∈ Finset.Icc 1 (w k), m :=
    Finset.lcm_dvd fun m hm => Finset.dvd_prod_of_mem (fun x => x) hm
  have hpDvdProd : p ∣ ∏ m ∈ Finset.Icc 1 (w k), m := dvd_trans hpDvdW hW_dvd
  rcases prime_dvd_finset_prod hpPrime (Finset.Icc 1 (w k)) hpDvdProd with ⟨m, hmIcc, hpm⟩
  have hmBounds := Finset.mem_Icc.mp hmIcc
  have hpLe : p ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hmBounds.1) hpm
  exact Nat.not_le_of_gt hpGt (le_trans hpLe hmBounds.2)

private lemma coprime_M1_of_rough {k x : ℕ}
    (hY3 : (Nat.sqrt ⌊L k⌋₊) ^ 3 ≤ X k) (hY2 : Nat.sqrt ⌊L k⌋₊ ≤ X k)
    (hrough : rough (X k) x) : Nat.Coprime x (M1 k) := by
  unfold M1
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpMem := Finset.mem_filter.mp hp
  have hpLeY : p ≤ Nat.sqrt ⌊L k⌋₊ := (Finset.mem_Ioc.mp hpMem.1).2
  have hpPrime : Nat.Prime p := hpMem.2
  rw [Nat.coprime_comm, hpPrime.coprime_iff_not_dvd]
  have hpIcc : p ∈ Finset.Icc 2 (X k) :=
    Finset.mem_Icc.mpr ⟨hpPrime.two_le, le_trans hpLeY hY2⟩
  have hp3 : p ^ 3 ≤ X k :=
    le_trans (Nat.pow_le_pow_left hpLeY 3) hY3
  exact hrough p hpIcc hpPrime hp3

lemma Z0ja_subset_coprime_M1 {k j a : ℕ}
    (hY3 : (Nat.sqrt ⌊L k⌋₊) ^ 3 ≤ X k) (hY2 : Nat.sqrt ⌊L k⌋₊ ≤ X k) :
    Z0ja k j a ⊆ (Bja k j a).filter fun q => Nat.Coprime (X k - q) (M1 k) := by
  intro q hq
  have hqMem := Finset.mem_filter.mp hq
  have hrough : rough (X k) (X k - q) := (Finset.mem_filter.mp hqMem.2).2.2.1
  exact Finset.mem_filter.mpr ⟨hqMem.1, coprime_M1_of_rough hY3 hY2 hrough⟩

lemma not_coprime_M1_subset_N0ja {k j a : ℕ}
    (hY3 : (Nat.sqrt ⌊L k⌋₊) ^ 3 ≤ X k) (hY2 : Nat.sqrt ⌊L k⌋₊ ≤ X k) :
    ((Bja k j a).filter fun q => ¬ Nat.Coprime (X k - q) (M1 k)) ⊆ N0ja k j a := by
  intro q hq
  have hqMem := Finset.mem_filter.mp hq
  have hqJW : q ∈ JW k :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hqMem.1).1).1
  refine Finset.mem_filter.mpr ⟨hqMem.1, Finset.mem_filter.mpr ⟨hqJW, ?_⟩⟩
  intro hrough
  exact hqMem.2 (coprime_M1_of_rough hY3 hY2 hrough)

theorem rebalance_ratio_le {k j a : ℕ} {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε : δ / (1 - δ) ≤ ε)
    (hNpos : 0 < (Bja k j a).card)
    (hZle : ((Z0ja k j a).card : ℝ) ≤ δ * ((Bja k j a).card : ℝ))
    (hNge : (1 - δ) * ((Bja k j a).card : ℝ) ≤ ((N0ja k j a).card : ℝ)) :
    0 < (N0ja k j a).card ∧ ((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ) ≤ ε := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hBpos : (0 : ℝ) < (Bja k j a).card := Nat.cast_pos.mpr hNpos
  have hN0R : (0 : ℝ) < (N0ja k j a).card := lt_of_lt_of_le (mul_pos h1δ hBpos) hNge
  have hN0 : 0 < (N0ja k j a).card := Nat.cast_pos.mp hN0R
  refine ⟨hN0, le_trans ?_ hε⟩
  rw [div_le_div_iff₀ hN0R h1δ]
  have h1 : ((Z0ja k j a).card : ℝ) * (1 - δ) ≤ δ * ((1 - δ) * ((Bja k j a).card : ℝ)) := by
    calc
      ((Z0ja k j a).card : ℝ) * (1 - δ)
          ≤ (δ * ((Bja k j a).card : ℝ)) * (1 - δ) :=
        mul_le_mul_of_nonneg_right hZle h1δ.le
      _ = δ * ((1 - δ) * ((Bja k j a).card : ℝ)) := by ring
  exact le_trans h1 (mul_le_mul_of_nonneg_left hNge hδ0)

theorem bonus_bounds {k j a : ℕ} {ε : ℝ}
    (hp0 : 0 ≤ p0 k j a)
    (hratio : ((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ) ≤ ε) :
    0 ≤ bonus k j a ∧ bonus k j a ≤ ε * p0 k j a := by
  unfold bonus
  refine ⟨div_nonneg (mul_nonneg hp0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _), ?_⟩
  rw [mul_div_assoc]
  calc
    p0 k j a * (((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ))
        ≤ p0 k j a * ε := mul_le_mul_of_nonneg_left hratio hp0
    _ = ε * p0 k j a := mul_comm _ _

theorem pPrime_mem_Icc {k q : ℕ}
    (hq : q ∈ JW k)
    (hp0 : 0 ≤ p0 k (blkIdx k q) (q % W k))
    (hp0_le : p0 k (blkIdx k q) (q % W k) ≤ 1 / 2)
    (hbon : 0 ≤ bonus k (blkIdx k q) (q % W k) ∧
      bonus k (blkIdx k q) (q % W k) ≤ p0 k (blkIdx k q) (q % W k)) :
    0 ≤ pPrime k q ∧ pPrime k q ≤ 1 := by
  have _ := hq
  unfold pPrime
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith only [hp0, hbon.1], by linarith only [hp0_le, hbon.2]⟩
  · exact ⟨hp0, by linarith only [hp0_le]⟩

private lemma pPrime_eq_decomp {k j a q : ℕ}
    (hidx : blkIdx k q = j) (hmod : q % W k = a) :
    pPrime k q =
      p0 k j a
      - (if q ∈ Z0 k then p0 k j a else 0)
      + (if q ∈ N0 k then bonus k j a else 0) := by
  unfold pPrime
  rw [hidx, hmod]
  by_cases hZ : q ∈ Z0 k
  · have hN : q ∉ N0 k := Finset.disjoint_left.mp (disjoint_Z0_N0 k) hZ
    simp [hZ, hN]
  · by_cases hN : q ∈ N0 k
    · simp [hZ, hN]
    · simp [hZ, hN]

theorem sum_Bja_pPrime_eq {k j a : ℕ}
    (hidx : ∀ q ∈ Bja k j a, blkIdx k q = j)
    (hmod : ∀ q ∈ Bja k j a, q % W k = a)
    (hN0pos : 0 < (N0ja k j a).card)
    (hsum0 : (∑ _q ∈ Bja k j a, p0 k j a) =
      (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ)) :
    (∑ q ∈ Bja k j a, pPrime k q) =
      (∫ y in blkLoR k j..blkHiR k j, 1 / Real.log y) / ((W k).totient : ℝ) := by
  have hcongr :
      (∑ q ∈ Bja k j a, pPrime k q) =
        ∑ q ∈ Bja k j a,
          (p0 k j a
            - (if q ∈ Z0 k then p0 k j a else 0)
            + (if q ∈ N0 k then bonus k j a else 0)) :=
    Finset.sum_congr rfl fun q hq => pPrime_eq_decomp (hidx q hq) (hmod q hq)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hZsum :
      (∑ q ∈ Bja k j a, if q ∈ Z0 k then p0 k j a else 0) =
        ((Z0ja k j a).card : ℝ) * p0 k j a := by
    rw [← Finset.sum_filter]
    change (∑ _q ∈ Z0ja k j a, p0 k j a) = ((Z0ja k j a).card : ℝ) * p0 k j a
    rw [Finset.sum_const, nsmul_eq_mul]
  have hNsum :
      (∑ q ∈ Bja k j a, if q ∈ N0 k then bonus k j a else 0) =
        ((N0ja k j a).card : ℝ) * bonus k j a := by
    rw [← Finset.sum_filter]
    change (∑ _q ∈ N0ja k j a, bonus k j a) = ((N0ja k j a).card : ℝ) * bonus k j a
    rw [Finset.sum_const, nsmul_eq_mul]
  have hN0ne : ((N0ja k j a).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN0pos)
  have hcancel :
      ((N0ja k j a).card : ℝ) * bonus k j a = ((Z0ja k j a).card : ℝ) * p0 k j a := by
    unfold bonus
    calc
      ((N0ja k j a).card : ℝ) *
          (p0 k j a * ((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ))
          = p0 k j a * ((Z0ja k j a).card : ℝ) / ((N0ja k j a).card : ℝ) *
              ((N0ja k j a).card : ℝ) := mul_comm _ _
      _ = p0 k j a * ((Z0ja k j a).card : ℝ) := div_mul_cancel₀ _ hN0ne
      _ = ((Z0ja k j a).card : ℝ) * p0 k j a := mul_comm _ _
  rw [hZsum, hNsum, hcancel, sub_add_cancel, hsum0]

end Fb09
