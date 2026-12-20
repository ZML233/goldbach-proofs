import Mathlib

namespace Conjectures.Goldbach

theorem Hpz52aDrop : (by
  classical
  exact
    ∀ (S J : Finset ℕ) (a h c : ℕ → ℝ) (M : ℕ → ℕ → ℝ),
      (∀ i ∈ S, a i ≠ 0 ∧ 0 ≤ c i) → (∃ i ∈ S, h i ≠ 0) →
      (∀ j ∈ J, (∑ i ∈ S, h i * M i j) = 0) →
      ∃ t : ℝ, (∃ i ∈ S, a i + t*h i = 0) ∧
        (∀ i ∈ S, 0 ≤ a i * (a i + t*h i)) ∧
        (∑ i ∈ S, c i * |a i + t*h i|) ≤ ∑ i ∈ S, c i * |a i|) := by
  classical
  intro S J a h c M hS hh hM
  let root : ℕ → ℝ := fun i => -(a i) / h i
  let s : ℝ := ∑ i ∈ S, c i * (if 0 < a i then h i else - h i)
  have hroot_ne : ∀ i ∈ S, h i ≠ 0 → root i ≠ 0 := by
    intro i hi hhi
    dsimp [root]
    exact div_ne_zero (neg_ne_zero.mpr (hS i hi).1) hhi
  have hterm_nonneg_of_nonpos : ∀ i ∈ S, h i ≠ 0 → root i ≤ 0 →
      0 ≤ c i * (if 0 < a i then h i else - h i) := by
    intro i hi hhi hrootle
    have hc : 0 ≤ c i := (hS i hi).2
    have ha : a i ≠ 0 := (hS i hi).1
    have haz : 0 ≤ a i * h i := by
      have hdiv : 0 ≤ a i / h i := by
        dsimp [root] at hrootle
        rw [neg_div] at hrootle
        linarith
      have hmul : a i * h i = (a i / h i) * (h i * h i) := by
        field_simp [hhi]
      rw [hmul]
      exact mul_nonneg hdiv (mul_self_nonneg (h i))
    split_ifs with hpos
    · have hhpos : 0 < h i := by
        by_contra hnot
        have hhneg : h i < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hhi
        have : a i * h i < 0 := mul_neg_of_pos_of_neg hpos hhneg
        linarith
      have hhiabs : h i = |h i| := (abs_of_pos hhpos).symm
      calc c i * h i = c i * |h i| := congrArg (fun x => c i * x) hhiabs
        _ ≥ 0 := mul_nonneg hc (abs_nonneg _)
    · have haneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      have hhneg : h i < 0 := by
        by_contra hnot
        have hhpos : 0 < h i := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hhi)
        have : a i * h i < 0 := mul_neg_of_neg_of_pos haneg hhpos
        linarith
      have hhiabs : - h i = |h i| := by rw [abs_of_neg hhneg]
      calc c i * (- h i) = c i * |h i| := congrArg (fun x => c i * x) hhiabs
        _ ≥ 0 := mul_nonneg hc (abs_nonneg _)
  have hterm_nonpos_of_nonneg : ∀ i ∈ S, h i ≠ 0 → 0 ≤ root i →
      c i * (if 0 < a i then h i else - h i) ≤ 0 := by
    intro i hi hhi hrootge
    have hc : 0 ≤ c i := (hS i hi).2
    have ha : a i ≠ 0 := (hS i hi).1
    have haz : a i * h i ≤ 0 := by
      have hdiv : a i / h i ≤ 0 := by
        dsimp [root] at hrootge
        rw [neg_div] at hrootge
        linarith
      have hmul : a i * h i = (a i / h i) * (h i * h i) := by
        field_simp [hhi]
      rw [hmul]
      exact mul_nonpos_of_nonpos_of_nonneg hdiv (mul_self_nonneg (h i))
    split_ifs with hpos
    · have hhneg : h i < 0 := by
        by_contra hnot
        have hhpos : 0 < h i := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hhi)
        have : 0 < a i * h i := mul_pos hpos hhpos
        linarith
      have hhiabs : h i = - |h i| := by
        rw [abs_of_neg hhneg]
        ring
      calc c i * h i = c i * (- |h i|) := congrArg (fun x => c i * x) hhiabs
        _ = -(c i * |h i|) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hc (abs_nonneg _))
    · have haneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      have hhpos : 0 < h i := by
        by_contra hnot
        have hhneg : h i < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hhi
        have : 0 < a i * h i := mul_pos_of_neg_of_neg haneg hhneg
        linarith
      have hhiabs : - h i = - |h i| := by
        rw [abs_of_pos hhpos]
      calc c i * (- h i) = c i * (- |h i|) := congrArg (fun x => c i * x) hhiabs
        _ = -(c i * |h i|) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hc (abs_nonneg _))
  have hpos_nonempty_of_sneg : s < 0 → ∃ i ∈ S, h i ≠ 0 ∧ 0 < root i := by
    intro hsneg
    by_contra hno
    have hall : ∀ i ∈ S, h i ≠ 0 → root i ≤ 0 := by
      intro i hi hhi
      by_contra hle
      exact hno ⟨i, hi, hhi, lt_of_not_ge hle⟩
    have hnonneg : ∀ i ∈ S, 0 ≤ c i * (if 0 < a i then h i else - h i) := by
      intro i hi
      by_cases hhi : h i = 0
      · have hzero : c i * (if 0 < a i then h i else - h i) = 0 := by
          rw [hhi]
          simp
        rw [hzero]
      · exact hterm_nonneg_of_nonpos i hi hhi (hall i hi hhi)
    have hsge : 0 ≤ s := by
      dsimp [s]
      exact Finset.sum_nonneg hnonneg
    linarith
  have hneg_nonempty_of_spos : 0 < s → ∃ i ∈ S, h i ≠ 0 ∧ root i < 0 := by
    intro hspos
    by_contra hno
    have hall : ∀ i ∈ S, h i ≠ 0 → 0 ≤ root i := by
      intro i hi hhi
      by_contra hle
      exact hno ⟨i, hi, hhi, lt_of_not_ge hle⟩
    have hnonpos : ∀ i ∈ S, c i * (if 0 < a i then h i else - h i) ≤ 0 := by
      intro i hi
      by_cases hhi : h i = 0
      · have hzero : c i * (if 0 < a i then h i else - h i) = 0 := by
          rw [hhi]
          simp
        rw [hzero]
      · exact hterm_nonpos_of_nonneg i hi hhi (hall i hi hhi)
    have hsle : s ≤ 0 := by
      dsimp [s]
      exact Finset.sum_nonpos hnonpos
    linarith
  have hneg_nonempty_of_no_pos : (¬ ∃ i ∈ S, h i ≠ 0 ∧ 0 < root i) →
      ∃ i ∈ S, h i ≠ 0 ∧ root i < 0 := by
    intro hno
    rcases hh with ⟨i, hi, hhi⟩
    have hrne : root i ≠ 0 := hroot_ne i hi hhi
    have hrle : root i ≤ 0 := by
      by_contra hgt
      exact hno ⟨i, hi, hhi, lt_of_not_ge hgt⟩
    exact ⟨i, hi, hhi, lt_of_le_of_ne hrle hrne⟩
  have key : ∀ t : ℝ,
      (∀ i ∈ S, root i * (t - root i) ≤ 0) →
      (∀ i ∈ S, 0 ≤ a i * (a i + t * h i)) ∧
      (∑ i ∈ S, c i * |a i + t * h i|) = (∑ i ∈ S, c i * |a i|) + t * s := by
    intro t hcond
    have hprod : ∀ i ∈ S, 0 ≤ a i * (a i + t * h i) := by
      intro i hi
      by_cases hhi : h i = 0
      · have hzero : a i + t * h i = a i := by
          rw [hhi]
          ring
        rw [hzero]
        exact mul_self_nonneg (a i)
      · have hprod_eq : a i * (a i + t * h i) = -(root i) * (h i ^ 2) * (t - root i) := by
          dsimp [root]
          field_simp [hhi]
          ring
        rw [hprod_eq]
        have h1 : 0 ≤ (-root i) * (t - root i) := by
          have h0 : 0 ≤ -(root i * (t - root i)) := by
            linarith [hcond i hi]
          have h0' : -(root i * (t - root i)) = (-root i) * (t - root i) := by ring
          rw [← h0']
          exact h0
        have h2 : 0 ≤ h i ^ 2 := sq_nonneg _
        have h3 : 0 ≤ ((-root i) * (t - root i)) * (h i ^ 2) := mul_nonneg h1 h2
        have hrew : -(root i) * (h i ^ 2) * (t - root i) =
            ((-root i) * (t - root i)) * (h i ^ 2) := by ring
        rw [hrew]
        exact h3
    have habs_a : ∀ i ∈ S, |a i| = if 0 < a i then a i else - a i := by
      intro i hi
      have ha : a i ≠ 0 := (hS i hi).1
      by_cases hpos : 0 < a i
      · rw [if_pos hpos]
        exact abs_of_pos hpos
      · have hneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
        rw [if_neg hpos]
        exact abs_of_neg hneg
    have habs_t : ∀ i ∈ S, |a i + t * h i| =
        if 0 < a i then a i + t * h i else -(a i + t * h i) := by
      intro i hi
      have ha : a i ≠ 0 := (hS i hi).1
      have hp : 0 ≤ a i * (a i + t * h i) := hprod i hi
      by_cases hpos : 0 < a i
      · rw [if_pos hpos]
        have hnonneg : 0 ≤ a i + t * h i := by
          by_contra hnot
          have hlt : a i + t * h i < 0 := lt_of_not_ge hnot
          have : a i * (a i + t * h i) < 0 := mul_neg_of_pos_of_neg hpos hlt
          linarith
        exact abs_of_nonneg hnonneg
      · rw [if_neg hpos]
        have hneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
        have hnonpos : a i + t * h i ≤ 0 := by
          by_contra hnot
          have hgt : 0 < a i + t * h i := lt_of_not_ge hnot
          have : a i * (a i + t * h i) < 0 := mul_neg_of_neg_of_pos hneg hgt
          linarith
        exact abs_of_nonpos hnonpos
    constructor
    · exact hprod
    · calc
        (∑ i ∈ S, c i * |a i + t * h i|)
          = ∑ i ∈ S, (c i * (if 0 < a i then a i else - a i)
              + t * (c i * (if 0 < a i then h i else - h i))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [habs_t i hi]
            split_ifs <;> ring
        _ = (∑ i ∈ S, c i * (if 0 < a i then a i else - a i))
              + t * ∑ i ∈ S, c i * (if 0 < a i then h i else - h i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ i ∈ S, c i * |a i|) + t * s := by
            have hsumA : (∑ i ∈ S, c i * (if 0 < a i then a i else - a i))
                = ∑ i ∈ S, c i * |a i| := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [habs_a i hi]
            dsimp [s]
            rw [hsumA]
  let P : Finset ℕ := S.filter (fun i => h i ≠ 0 ∧ 0 < root i)
  let N : Finset ℕ := S.filter (fun i => h i ≠ 0 ∧ root i < 0)
  have memP : ∀ i, i ∈ P ↔ i ∈ S ∧ h i ≠ 0 ∧ 0 < root i := by
    intro i
    dsimp [P]
    exact Finset.mem_filter
  have memN : ∀ i, i ∈ N ↔ i ∈ S ∧ h i ≠ 0 ∧ root i < 0 := by
    intro i
    dsimp [N]
    exact Finset.mem_filter
  have positive_case : P.Nonempty → s ≤ 0 →
      ∃ t : ℝ, (∃ i ∈ S, a i + t * h i = 0) ∧
        (∀ i ∈ S, 0 ≤ a i * (a i + t * h i)) ∧
        (∑ i ∈ S, c i * |a i + t * h i|) ≤ ∑ i ∈ S, c i * |a i| := by
    intro hPne hsle
    rcases hPne with ⟨i0, hi0P⟩
    have hmin := Finset.exists_min_image P root ⟨i0, hi0P⟩
    rcases hmin with ⟨j0, hj0P, hj0min⟩
    have hj0S : j0 ∈ S := (memP j0).mp hj0P |>.1
    have hj0h : h j0 ≠ 0 := (memP j0).mp hj0P |>.2.1
    have hj0pos : 0 < root j0 := (memP j0).mp hj0P |>.2.2
    let t : ℝ := root j0
    have htroot : a j0 + t * h j0 = 0 := by
      dsimp [t, root]
      field_simp [hj0h]
      ring
    have hcond : ∀ i ∈ S, root i * (t - root i) ≤ 0 := by
      intro i hi
      by_cases hhi : h i = 0
      · have hr0 : root i = 0 := by
          dsimp [root]
          rw [hhi]
          simp
        rw [hr0]
        simp
      · by_cases hpos : 0 < root i
        · have hiP : i ∈ P := (memP i).mpr ⟨hi, hhi, hpos⟩
          have hle : t ≤ root i := by
            dsimp [t]
            exact hj0min i hiP
          have hsub : t - root i ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hsub
        · have hle : root i ≤ 0 := le_of_not_gt hpos
          have htpos : 0 < t := by dsimp [t]; exact hj0pos
          have hsub : 0 ≤ t - root i := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg hle hsub
    obtain ⟨hprod, hcost⟩ := key t hcond
    refine ⟨t, ⟨j0, hj0S, htroot⟩, hprod, ?_⟩
    have htpos : 0 < t := by dsimp [t]; exact hj0pos
    have hts : t * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htpos) hsle
    linarith
  have negative_case : N.Nonempty → 0 ≤ s →
      ∃ t : ℝ, (∃ i ∈ S, a i + t * h i = 0) ∧
        (∀ i ∈ S, 0 ≤ a i * (a i + t * h i)) ∧
        (∑ i ∈ S, c i * |a i + t * h i|) ≤ ∑ i ∈ S, c i * |a i| := by
    intro hNne hsge
    rcases hNne with ⟨i0, hi0N⟩
    have hmax := Finset.exists_max_image N root ⟨i0, hi0N⟩
    rcases hmax with ⟨j0, hj0N, hj0max⟩
    have hj0S : j0 ∈ S := (memN j0).mp hj0N |>.1
    have hj0h : h j0 ≠ 0 := (memN j0).mp hj0N |>.2.1
    have hj0neg : root j0 < 0 := (memN j0).mp hj0N |>.2.2
    let t : ℝ := root j0
    have htroot : a j0 + t * h j0 = 0 := by
      dsimp [t, root]
      field_simp [hj0h]
      ring
    have hcond : ∀ i ∈ S, root i * (t - root i) ≤ 0 := by
      intro i hi
      by_cases hhi : h i = 0
      · have hr0 : root i = 0 := by
          dsimp [root]
          rw [hhi]
          simp
        rw [hr0]
        simp
      · by_cases hneg : root i < 0
        · have hiN : i ∈ N := (memN i).mpr ⟨hi, hhi, hneg⟩
          have hle : root i ≤ t := by
            dsimp [t]
            exact hj0max i hiN
          have htneg : t < 0 := by dsimp [t]; exact hj0neg
          have hsub : 0 ≤ t - root i := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hsub
        · have hge : 0 ≤ root i := le_of_not_gt hneg
          have htneg : t < 0 := by dsimp [t]; exact hj0neg
          have hsub : t - root i ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos hge hsub
    obtain ⟨hprod, hcost⟩ := key t hcond
    refine ⟨t, ⟨j0, hj0S, htroot⟩, hprod, ?_⟩
    have htneg : t < 0 := by dsimp [t]; exact hj0neg
    have hts : t * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt htneg) hsge
    linarith
  by_cases hs : s ≤ 0
  · by_cases hPne : P.Nonempty
    · exact positive_case hPne hs
    · have hPempty : ¬ ∃ i ∈ S, h i ≠ 0 ∧ 0 < root i := by
        intro hex
        rcases hex with ⟨i, hi, hhi, hpos⟩
        exact hPne ⟨i, (memP i).mpr ⟨hi, hhi, hpos⟩⟩
      have hsge : 0 ≤ s := by
        dsimp [s]
        apply Finset.sum_nonneg
        intro i hi
        by_cases hhi : h i = 0
        · have hzero : c i * (if 0 < a i then h i else - h i) = 0 := by
            rw [hhi]
            simp
          rw [hzero]
        · apply hterm_nonneg_of_nonpos i hi hhi
          by_contra hgt
          exact hPempty ⟨i, hi, hhi, lt_of_not_ge hgt⟩
      have hs0 : s = 0 := le_antisymm hs hsge
      have hexN := hneg_nonempty_of_no_pos hPempty
      rcases hexN with ⟨i, hi, hhi, hneg⟩
      have hNne : N.Nonempty := ⟨i, (memN i).mpr ⟨hi, hhi, hneg⟩⟩
      exact negative_case hNne (le_of_eq hs0.symm)
  · have hspos : 0 < s := lt_of_not_ge hs
    have hexN := hneg_nonempty_of_spos hspos
    rcases hexN with ⟨i, hi, hhi, hneg⟩
    have hNne : N.Nonempty := ⟨i, (memN i).mpr ⟨hi, hhi, hneg⟩⟩
    exact negative_case hNne (le_of_lt hspos)

end Conjectures.Goldbach
