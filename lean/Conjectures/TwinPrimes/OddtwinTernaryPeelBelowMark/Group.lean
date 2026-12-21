import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Slices
import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Target

namespace Below

open Finset Polynomial OddCarrier OddGoldbach DswLeastPrime
open scoped Classical

noncomputable def sumSlice {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
    (d : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ v ∈ primeDegRange d y n,
    if v ≤ t then targetRealSum (dv n v) ((t : ℝ) / n) ((t : ℝ) / n) y n a h (fv f v)
    else 0

-- 最小次数重复出现时，这个多重集也只计一次。
private lemma select_minimum {n y t : ℕ} (hn : 1 ≤ n) (m : Multiset ℕ)
    (hy : ∀ j ∈ m, y < j) (f : Multiset ℕ → ℝ) (z : ℝ) :
    (if ∃ j ∈ m, (j : ℝ) < 61 / 200 * (n : ℝ) then
      f m * (if ∃ j ∈ m, j ≤ t then z else 0) else 0) =
    ∑ v ∈ (primeDegRange (61 / 200) y n).filter (fun v => v ≤ t),
      if ∃ j ∈ m, (j : ℝ) < dv n v * (n : ℝ) then fv f v m * z else 0 := by
  by_cases hok : (∃ j ∈ m, (j : ℝ) < 61 / 200 * (n : ℝ)) ∧ (∃ j ∈ m, j ≤ t)
  · obtain ⟨hsmall, hmark⟩ := hok
    rw [ite_eq_left hsmall, ite_eq_left hmark]
    obtain ⟨i, hi, hi'⟩ := hsmall
    obtain ⟨k, hk, hk'⟩ := hmark
    have hne : m.toFinset.Nonempty := ⟨i, Multiset.mem_toFinset.mpr hi⟩
    let v := m.toFinset.min' hne
    have hvm : v ∈ m := Multiset.mem_toFinset.mp (min'_mem _ hne)
    have hmin : ∀ j ∈ m, v ≤ j := fun j hj => min'_le _ j (Multiset.mem_toFinset.mpr hj)
    have hvs : (v : ℝ) < 61 / 200 * (n : ℝ) := (Nat.cast_le.mpr (hmin i hi)).trans_lt hi'
    have hvn : v < n := Nat.cast_lt.mp (show (v : ℝ) < n by
      linarith only [hvs, Nat.cast_nonneg (α := ℝ) n])
    have hv : v ∈ (primeDegRange (61 / 200) y n).filter (fun v => v ≤ t) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hy v hvm, hvn⟩, hvs⟩,
        (hmin k hk).trans hk'⟩
    symm
    rw [sum_eq_single_of_mem v hv]
    · have hex : ∃ j ∈ m, (j : ℝ) < dv n v * (n : ℝ) :=
        ⟨v, hvm, (lt_dv_iff hn v v).mpr le_rfl⟩
      rw [ite_eq_left hex, fv, ite_eq_left hmin]
    · intro w _ hw
      by_cases hex : ∃ j ∈ m, (j : ℝ) < dv n w * (n : ℝ)
      · rw [ite_eq_left hex, fv]
        obtain ⟨j, hj, hj'⟩ := hex
        have hnot : ¬ (∀ i ∈ m, w ≤ i) := fun hwmin =>
          hw (le_antisymm (hwmin v hvm) ((hmin j hj).trans ((lt_dv_iff hn w j).mp hj')))
        rw [ite_eq_right hnot, zero_mul]
      · rw [ite_eq_right hex]
  · trans 0
    · by_cases hs : ∃ j ∈ m, (j : ℝ) < 61 / 200 * (n : ℝ)
      · have ht : ¬ (∃ j ∈ m, j ≤ t) := fun h => hok ⟨hs, h⟩
        rw [ite_eq_left hs, ite_eq_right ht, mul_zero]
      · rw [ite_eq_right hs]
    symm
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨hv', hvt⟩ := mem_filter.mp hv
    have hvs : (v : ℝ) < 61 / 200 * (n : ℝ) := (mem_filter.mp hv').2
    have hnot : ¬ (∃ j ∈ m, (j : ℝ) < dv n v * (n : ℝ)) := by
      rintro ⟨j, hj, hj'⟩
      have hjv := (lt_dv_iff hn v j).mp hj'
      exact hok ⟨⟨j, hj, (Nat.cast_le.mpr hjv).trans_lt hvs⟩, ⟨j, hj, hjv.trans hvt⟩⟩
    rw [ite_eq_right hnot]

private lemma transpose_slices {α : Type} (n : ℕ) (A : Finset α) (T V : Finset ℕ)
    (g : ℕ → ℕ → α → ℝ) :
    (∑ t ∈ T, ((t : ℝ) / n) * ∑ v ∈ V, if v ≤ t then ∑ P ∈ A, g t v P else 0) =
    ∑ P ∈ A, ∑ t ∈ T, ((t : ℝ) / n) * ∑ v ∈ V.filter (fun v => v ≤ t), g t v P := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, sum_comm, mul_sum]

private lemma group_term {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n y : ℕ} (hn : 1 ≤ n) {P Q : Polynomial F}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q.natDegree = n) (f : Multiset ℕ → ℝ) :
    letI : OddCarrier.Data 3 := mkOddData3 F 3 (by decide)
    (if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j) ∧
        (∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ))
      then f (TubeSieve.shape P) * side n (TubeSieve.shape P) (TubeSieve.shape Q) else 0) =
    ∑ t ∈ Icc 1 ⌊(17 / 50 : ℝ) * n⌋₊, ((t : ℝ) / n) *
      ∑ v ∈ (primeDegRange (61 / 200) y n).filter (fun v => v ≤ t),
        if DswCartierPellet.dswRough y (P * Q) ∧
            (∃ j ∈ TubeSieve.shape P, (j : ℝ) < dv n v * (n : ℝ))
        then fv f v (TubeSieve.shape P) * Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Q else 0 := by
  letI : OddCarrier.Data 3 := mkOddData3 F 3 (by decide)
  have hriff := EightSecondProof.dswRough_iff_rough_shape (p := 3) (by decide)
    (n := n) (y := y) hP hQ
  by_cases hr : DswCartierPellet.dswRough y (P * Q)
  · obtain ⟨hsq, hyP, hyQ⟩ := hriff.mp hr
    have hkeep : (Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j) ∧
        (∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ))) ↔
        (∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ)) :=
      ⟨fun hc => hc.2.2.2.2.2, fun hs => ⟨hQ, hd, hsq, hyP, hyQ, hs⟩⟩
    simp only [hkeep, hr, true_and]
    rw [side_slices hn _ hQ hd (squarefree_mul_iff.mp hsq).2.2]
    by_cases hs : ∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ)
    · rw [ite_eq_left hs, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← select_minimum hn _ hyP f, ite_eq_left hs, mul_left_comm]
    · rw [ite_eq_right hs]
      symm
      refine sum_eq_zero fun t _ => ?_
      rw [← select_minimum hn _ hyP f, ite_eq_right hs, mul_zero]
  · have hnot : ¬ (Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j) ∧
        (∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ))) :=
      fun hc => hr (hriff.mpr ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    rw [ite_eq_right hnot]
    simp only [hr, false_and, ↓reduceIte, sum_const_zero, mul_zero]

lemma group_sum {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n y : ℕ} (hn : 1 ≤ n) (s : Fˣ) (h : Polynomial F)
    (hh : h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n) (f : Multiset ℕ → ℝ) :
    letI : OddCarrier.Data 3 := mkOddData3 F 3 (by decide)
    (∑ P ∈ FqtShort.mon F n,
      let Q := C (s : F) * P + h
      if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
          (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j) ∧
          (∃ j ∈ TubeSieve.shape P, (j : ℝ) < 61 / 200 * (n : ℝ))
      then f (TubeSieve.shape P) * side n (TubeSieve.shape P) (TubeSieve.shape Q) else 0) =
    ∑ t ∈ Icc 1 ⌊(17 / 50 : ℝ) * n⌋₊, ((t : ℝ) / n) * sumSlice (61 / 200) y n (s : F) h f t := by
  letI : OddCarrier.Data 3 := mkOddData3 F 3 (by decide)
  have hv : h - C (1 - (s : F)) * X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (mem_degreeLT.mp hh)
  rw [← EightSecondProof.monics_eq_mon (p := 3) (by decide) n]
  unfold sumSlice targetRealSum
  rw [transpose_slices]
  refine sum_congr rfl fun P hP => ?_
  have hQ := OddGoldbach.mem_monics.mp (G_mem_monics hv hP)
  exact group_term (y := y) hn (OddGoldbach.mem_monics.mp hP).1 hQ.1 hQ.2 f

end Below
