import Mathlib

open Finset

namespace Conjectures.Goldbach

private def outMass {n : ℕ} (w : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, w i j

private def inMass {n : ℕ} (w : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, w j i

private lemma span_eq_balance_weighted {m : ℕ}
    (w : Fin (m + 1) → Fin (m + 1) → ℕ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
       (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)))
    = ∑ i : Fin (m + 1),
       (((outMass w i : ℤ) - (inMass w i : ℤ)) *
         ((m : ℤ) - (i.val : ℤ))) := by
  have hterm : ∀ i j : Fin (m + 1),
      (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ))
        = (w i j : ℤ) * ((m : ℤ) - (i.val : ℤ))
          - (w i j : ℤ) * ((m : ℤ) - (j.val : ℤ)) := by
    intro i j
    congr 1
    ring
  have hstep1 :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)))
      = ∑ i : Fin (m + 1),
          ((∑ j : Fin (m + 1), (w i j : ℤ) * ((m : ℤ) - (i.val : ℤ)))
            - (∑ j : Fin (m + 1), (w i j : ℤ) * ((m : ℤ) - (j.val : ℤ)))) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [hterm i]
    rw [Finset.sum_sub_distrib]
  rw [hstep1, Finset.sum_sub_distrib]
  have hfirst :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (w i j : ℤ) * ((m : ℤ) - (i.val : ℤ)))
      = ∑ i : Fin (m + 1), (outMass w i : ℤ) * ((m : ℤ) - (i.val : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul]
    simp [outMass]
  have hsecond :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (w i j : ℤ) * ((m : ℤ) - (j.val : ℤ)))
      = ∑ j : Fin (m + 1), (inMass w j : ℤ) * ((m : ℤ) - (j.val : ℤ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul]
    simp [inMass]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma weighted_span_split {m : ℕ}
    (w : Fin (m + 1) → Fin (m + 1) → ℕ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
       (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)))
    = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
         if i.val < j.val then (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) else 0)
      - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
         if j.val ≤ i.val then (w i j : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) else 0) := by
  have hp : ∀ i j : Fin (m + 1),
      (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ))
        = (if i.val < j.val then (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) else 0)
          - (if j.val ≤ i.val then (w i j : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) else 0) := by
    intro i j
    by_cases h : i.val < j.val
    · have hle : ¬ j.val ≤ i.val := by omega
      rw [if_pos h, if_neg hle]
      ring
    · have hle : j.val ≤ i.val := by omega
      rw [if_neg h, if_pos hle]
      ring
  have houter :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)))
      = ∑ i : Fin (m + 1),
        ((∑ j : Fin (m + 1),
          if i.val < j.val then (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) else 0)
          - (∑ j : Fin (m + 1),
          if j.val ≤ i.val then (w i j : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_congr rfl (fun j _ => hp i j)]
    rw [Finset.sum_sub_distrib]
  rw [houter, Finset.sum_sub_distrib]

private lemma cast_forward_distance {m : ℕ}
    (w : Fin (m + 1) → Fin (m + 1) → ℕ) :
    ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val < j.val then w i j * (j.val - i.val) else 0 : ℕ) : ℤ)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val < j.val then (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) else 0 := by
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.val < j.val
  · rw [if_pos h, if_pos h]
    push_cast
    have hsub : ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) - (i.val : ℤ) := by omega
    rw [hsub]
  · rw [if_neg h, if_neg h]

private lemma cast_backward_distance {m : ℕ}
    (w : Fin (m + 1) → Fin (m + 1) → ℕ) :
    ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if j.val ≤ i.val then w i j * (i.val - j.val) else 0 : ℕ) : ℤ)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if j.val ≤ i.val then (w i j : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) else 0 := by
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j.val ≤ i.val
  · rw [if_pos h, if_pos h]
    push_cast
    have hsub : ((i.val - j.val : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) := by omega
    rw [hsub]
  · rw [if_neg h, if_neg h]

private def surplus {n : ℕ} (w : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  outMass w i - inMass w i

private lemma weighted_span_le {m B : ℕ}
    (w : Fin (m + 1) → Fin (m + 1) → ℕ)
    (hB : ∑ i, surplus w i ≤ B) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
       (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ)))
    ≤ (m : ℤ) * (B : ℤ) := by
  rw [span_eq_balance_weighted]
  calc
    (∑ i : Fin (m + 1),
       (((outMass w i : ℤ) - (inMass w i : ℤ)) *
         ((m : ℤ) - (i.val : ℤ))))
        ≤ ∑ i : Fin (m + 1), (surplus w i : ℤ) * (m : ℤ) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases h : inMass w i ≤ outMass w i
          · have hs : (outMass w i : ℤ) - (inMass w i : ℤ) =
                (surplus w i : ℤ) := by
              simp [surplus]
              omega
            have hspos : (0 : ℤ) ≤ (surplus w i : ℤ) := by positivity
            have hd : (m : ℤ) - (i.val : ℤ) ≤ (m : ℤ) := by
              have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := by positivity
              omega
            rw [hs]
            exact mul_le_mul_of_nonneg_left hd hspos
          · have hneg : (outMass w i : ℤ) - (inMass w i : ℤ) ≤ 0 := by
              omega
            have hd0 : (0 : ℤ) ≤ (m : ℤ) - (i.val : ℤ) := by
              have him : (i.val : ℤ) ≤ (m : ℤ) := by
                exact_mod_cast Nat.le_of_lt_succ i.isLt
              omega
            have hmul : ((outMass w i : ℤ) - (inMass w i : ℤ)) *
                ((m : ℤ) - (i.val : ℤ)) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hneg hd0
            have hright : (0 : ℤ) ≤ (surplus w i : ℤ) * (m : ℤ) := by positivity
            exact hmul.trans hright
    _ = ((∑ i, surplus w i : ℕ) : ℤ) * (m : ℤ) := by
      rw [← Finset.sum_mul]
      push_cast
      rfl
    _ ≤ (B : ℤ) * (m : ℤ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hB
      · positivity
    _ = (m : ℤ) * (B : ℤ) := by ring

private def totalMass {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, w i j

private def forwardMass {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if i.val < j.val then w i j else 0

private def forwardDistance {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if i.val < j.val then w i j * (j.val - i.val) else 0

private def backwardMass {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if j.val ≤ i.val then w i j else 0

private def backwardDistance {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if j.val ≤ i.val then w i j * (i.val - j.val) else 0

private def backwardWeighted {n : ℕ} (w : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if j.val ≤ i.val then w i j * (1 + (i.val - j.val)) else 0

private lemma totalMass_split {n : ℕ} (w : Fin n → Fin n → ℕ) :
    totalMass w = forwardMass w + backwardMass w := by
  unfold totalMass forwardMass backwardMass
  calc
    (∑ i, ∑ j, w i j) = ∑ i, ∑ j,
        ((if i.val < j.val then w i j else 0) +
         (if j.val ≤ i.val then w i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : i.val < j.val
      · have hn : ¬ j.val ≤ i.val := by omega
        simp [h, hn]
      · have hy : j.val ≤ i.val := by omega
        simp [h, hy]
    _ = (∑ i, ∑ j, if i.val < j.val then w i j else 0)
          + (∑ i, ∑ j, if j.val ≤ i.val then w i j else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_add_distrib]

private lemma forwardMass_le_distance {n : ℕ} (w : Fin n → Fin n → ℕ) :
    forwardMass w ≤ forwardDistance w := by
  unfold forwardMass forwardDistance
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : i.val < j.val
  · rw [if_pos h, if_pos h]
    have hd : 0 < j.val - i.val := by omega
    calc
      w i j = w i j * 1 := (Nat.mul_one _).symm
      _ ≤ w i j * (j.val - i.val) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hd)
  · rw [if_neg h, if_neg h]

private lemma backwardWeighted_eq {n : ℕ} (w : Fin n → Fin n → ℕ) :
    backwardWeighted w = backwardMass w + backwardDistance w := by
  unfold backwardWeighted backwardMass backwardDistance
  calc
    (∑ i, ∑ j, if j.val ≤ i.val then w i j * (1 + (i.val - j.val)) else 0)
      = ∑ i, ∑ j,
          ((if j.val ≤ i.val then w i j else 0) +
           (if j.val ≤ i.val then w i j * (i.val - j.val) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j.val ≤ i.val
        · rw [if_pos h, if_pos h, if_pos h, Nat.mul_add, Nat.mul_one]
        · rw [if_neg h, if_neg h, if_neg h]
    _ = (∑ i, ∑ j, if j.val ≤ i.val then w i j else 0)
          + (∑ i, ∑ j, if j.val ≤ i.val then w i j * (i.val - j.val) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_add_distrib]

private lemma backwardWeighted_mono {n : ℕ}
    (w H : Fin n → Fin n → ℕ)
    (hcap : ∀ i j, j.val ≤ i.val → w i j ≤ H i j) :
    backwardWeighted w ≤ backwardWeighted H := by
  unfold backwardWeighted
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : j.val ≤ i.val
  · rw [if_pos h, if_pos h]
    exact Nat.mul_le_mul_right _ (hcap i j h)
  · rw [if_neg h, if_neg h]

private lemma extremal_upper {m B : ℕ}
    (w H : Fin (m + 1) → Fin (m + 1) → ℕ)
    (hcap : ∀ i j, j.val ≤ i.val → w i j ≤ H i j)
    (hB : ∑ i, surplus w i ≤ B) :
    totalMass w ≤ B * m + backwardWeighted H := by
  have hspan := weighted_span_le w hB
  have hdistI :
      ((forwardDistance w : ℕ) : ℤ) - ((backwardDistance w : ℕ) : ℤ)
        ≤ (m : ℤ) * (B : ℤ) := by
    calc
      ((forwardDistance w : ℕ) : ℤ) - ((backwardDistance w : ℕ) : ℤ)
          = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (w i j : ℤ) * ((j.val : ℤ) - (i.val : ℤ))) := by
            unfold forwardDistance backwardDistance
            rw [cast_forward_distance, cast_backward_distance, weighted_span_split]
      _ ≤ (m : ℤ) * (B : ℤ) := hspan
  have hdistI_comm :
      ((forwardDistance w : ℕ) : ℤ) - ((backwardDistance w : ℕ) : ℤ)
        ≤ (B : ℤ) * (m : ℤ) := by
    simpa [mul_comm] using hdistI
  have hdist : forwardDistance w ≤ backwardDistance w + B * m := by
    omega
  have hfw := forwardMass_le_distance w
  have hbw := backwardWeighted_eq w
  have hcapb := backwardWeighted_mono w H hcap
  have htot := totalMass_split w
  calc
    totalMass w = forwardMass w + backwardMass w := htot
    _ ≤ forwardDistance w + backwardMass w := Nat.add_le_add_right hfw _
    _ ≤ (backwardDistance w + B * m) + backwardMass w := Nat.add_le_add_right hdist _
    _ = (backwardMass w + backwardDistance w) + B * m := by omega
    _ = backwardWeighted w + B * m := by rw [hbw]
    _ = B * m + backwardWeighted w := by omega
    _ ≤ B * m + backwardWeighted H := Nat.add_le_add_left hcapb _


private def cutAt {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → ℕ) (k : ℕ) : ℕ :=
  ∑ i, ∑ j, if k < i.val ∧ j.val ≤ k then H i j else 0

private def extremalWitness {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    Fin (m + 1) → Fin (m + 1) → ℕ :=
  fun i j =>
    if i.val < j.val then
      if j.val = i.val + 1 then cutAt H i.val + B else 0
    else H i j

private lemma extremalWitness_cap {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    ∀ i j : Fin (m + 1), j.val ≤ i.val →
      extremalWitness H B i j ≤ H i j := by
  intro i j hji
  unfold extremalWitness
  have hnot : ¬ i.val < j.val := by omega
  rw [if_neg hnot]

private lemma extremalWitness_backwardWeighted {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    backwardWeighted (extremalWitness H B) = backwardWeighted H := by
  unfold backwardWeighted extremalWitness
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j.val ≤ i.val
  · have hnot : ¬ i.val < j.val := by omega
    simp [h, hnot]
  · have hnot : ¬ j.val ≤ i.val := h
    by_cases hij : i.val < j.val
    · simp [hnot, hij]
    · simp [hnot, hij]

private lemma extremalWitness_backwardMass {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    backwardMass (extremalWitness H B) = backwardMass H := by
  unfold backwardMass extremalWitness
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j.val ≤ i.val
  · have hnot : ¬ i.val < j.val := by omega
    simp [h, hnot]
  · have hnot : ¬ j.val ≤ i.val := h
    by_cases hij : i.val < j.val
    · simp [hnot, hij]
    · simp [hnot, hij]


private lemma extremalWitness_forwardMass {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    forwardMass (extremalWitness H B) =
      ∑ k : Fin m, (cutAt H k.val + B) := by
  unfold forwardMass
  have hinner : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1),
        if i.val < j.val then extremalWitness H B i j else 0)
        = if i.val < m then cutAt H i.val + B else 0 := by
    intro i
    by_cases hi : i.val < m
    · let j₁ : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      rw [if_pos hi]
      rw [Finset.sum_eq_single j₁]
      · have hij : i.val < j₁.val := by simp [j₁]
        have hstep : j₁.val = i.val + 1 := rfl
        simp [extremalWitness, hij, hstep]
      · intro j hj hne
        by_cases hij : i.val < j.val
        · rw [if_pos hij]
          unfold extremalWitness
          rw [if_pos hij]
          by_cases hstep : j.val = i.val + 1
          · exfalso
            apply hne
            apply Fin.ext
            exact hstep
          · rw [if_neg hstep]
        · rw [if_neg hij]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₁))
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      have him : i.val = m := by
        have := i.isLt
        omega
      have hnot : ¬ i.val < j.val := by
        have := j.isLt
        omega
      rw [if_neg hnot]
  calc
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val < j.val then extremalWitness H B i j else 0)
      = ∑ i : Fin (m + 1),
          if i.val < m then cutAt H i.val + B else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hinner i
    _ = ∑ k : Fin m, (cutAt H k.val + B) := by
      rw [Fin.sum_univ_castSucc]
      simp


private lemma cut_indicator_sum (m a b : ℕ) (ha : a ≤ m) :
    (∑ k : Fin m, if k.val < a ∧ b ≤ k.val then 1 else 0) = a - b := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < a ∧ b ≤ k then 1 else 0) m]
  rw [← Finset.card_filter]
  have hset :
      (Finset.range m).filter (fun k => k < a ∧ b ≤ k) = Finset.Ico b a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]

private lemma sum_cutAt_eq_backwardDistance {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) :
    (∑ k : Fin m, cutAt H k.val) = backwardDistance H := by
  unfold cutAt backwardDistance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    (∑ k : Fin m,
      if k.val < i.val ∧ j.val ≤ k.val then H i j else 0)
        = ∑ k : Fin m,
            H i j * (if k.val < i.val ∧ j.val ≤ k.val then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : k.val < i.val ∧ j.val ≤ k.val
          · simp [h]
          · simp [h]
    _ = H i j *
          (∑ k : Fin m,
            if k.val < i.val ∧ j.val ≤ k.val then 1 else 0) := by
          rw [Finset.mul_sum]
    _ = H i j * (i.val - j.val) := by
          rw [cut_indicator_sum m i.val j.val (Nat.le_of_lt_succ i.isLt)]
    _ = if j.val ≤ i.val then H i j * (i.val - j.val) else 0 := by
          by_cases h : j.val ≤ i.val
          · rw [if_pos h]
          · rw [if_neg h]
            have hsub : i.val - j.val = 0 := by omega
            simp [hsub]


private lemma extremalWitness_totalMass {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    totalMass (extremalWitness H B) = B * m + backwardWeighted H := by
  rw [totalMass_split]
  rw [extremalWitness_forwardMass]
  rw [extremalWitness_backwardMass]
  rw [Finset.sum_add_distrib]
  have hsumB : (∑ _k : Fin m, B) = m * B := by
    simp
  rw [sum_cutAt_eq_backwardDistance H, hsumB]
  rw [backwardWeighted_eq H]
  rw [Nat.mul_comm m B]
  omega


private lemma cast_cutAt {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (k : ℕ) :
    ((cutAt H k : ℕ) : ℤ)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if k < i.val ∧ j.val ≤ k then (H i j : ℤ) else 0 := by
  unfold cutAt
  push_cast
  rfl

private lemma cutAt_step {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (t : Fin (m + 1))
    (ht0 : 1 ≤ t.val) :
    ((cutAt H t.val : ℕ) : ℤ) - ((cutAt H (t.val - 1) : ℕ) : ℤ)
      = ((∑ i : Fin (m + 1),
            if t.val < i.val then H i t else 0 : ℕ) : ℤ)
        - ((∑ j : Fin (m + 1),
            if j.val < t.val then H t j else 0 : ℕ) : ℤ) := by
  rw [cast_cutAt H t.val, cast_cutAt H (t.val - 1)]
  have hstep :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val < i.val ∧ j.val ≤ t.val then (H i j : ℤ) else 0)
      - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val - 1 < i.val ∧ j.val ≤ t.val - 1 then (H i j : ℤ) else 0)
      = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val < i.val ∧ j.val = t.val then (H i j : ℤ) else 0)
        - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val = t.val ∧ j.val < t.val then (H i j : ℤ) else 0) := by
    have hleft :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val < i.val ∧ j.val ≤ t.val then (H i j : ℤ) else 0)
        - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val - 1 < i.val ∧ j.val ≤ t.val - 1 then (H i j : ℤ) else 0)
        = ∑ i : Fin (m + 1),
            ((∑ j : Fin (m + 1),
              if t.val < i.val ∧ j.val ≤ t.val then (H i j : ℤ) else 0)
            - (∑ j : Fin (m + 1),
              if t.val - 1 < i.val ∧ j.val ≤ t.val - 1 then (H i j : ℤ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
    have hright :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if t.val < i.val ∧ j.val = t.val then (H i j : ℤ) else 0)
        - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val = t.val ∧ j.val < t.val then (H i j : ℤ) else 0)
        = ∑ i : Fin (m + 1),
            ((∑ j : Fin (m + 1),
              if t.val < i.val ∧ j.val = t.val then (H i j : ℤ) else 0)
            - (∑ j : Fin (m + 1),
              if i.val = t.val ∧ j.val < t.val then (H i j : ℤ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
    rw [hleft, hright]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> omega
  rw [hstep]
  have hrow :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if t.val < i.val ∧ j.val = t.val then (H i j : ℤ) else 0)
      = ((∑ i : Fin (m + 1),
            if t.val < i.val then H i t else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single t]
    · by_cases h : t.val < i.val
      · simp [h]
      · simp [h]
    · intro j hj hne
      have hnot : j.val ≠ t.val := by
        intro heq
        apply hne
        apply Fin.ext
        exact heq
      simp [hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ t))
  have hcol :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val = t.val ∧ j.val < t.val then (H i j : ℤ) else 0)
      = ((∑ j : Fin (m + 1),
            if j.val < t.val then H t j else 0 : ℕ) : ℤ) := by
    rw [Finset.sum_eq_single t]
    · rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j.val < t.val
      · simp [h]
      · simp [h]
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro j hj
      have hnot : i.val ≠ t.val := by
        intro heq
        apply hne
        apply Fin.ext
        exact heq
      simp [hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ t))
  rw [hrow, hcol]

private lemma extremalWitness_outMass {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) :
    outMass (extremalWitness H B) t =
      (∑ j, if j.val ≤ t.val then H t j else 0)
        + (if t.val < m then cutAt H t.val + B else 0) := by
  unfold outMass
  have hterm : ∀ j : Fin (m + 1),
      extremalWitness H B t j =
        (if j.val ≤ t.val then H t j else 0)
          + (if t.val < m ∧ j.val = t.val + 1
              then cutAt H t.val + B else 0) := by
    intro j
    by_cases hle : j.val ≤ t.val
    · have hnot : ¬ t.val < j.val := by omega
      have hnc : ¬ (t.val < m ∧ j.val = t.val + 1) := by omega
      simp [extremalWitness, hle, hnot, hnc]
    · have hlt : t.val < j.val := by omega
      by_cases hstep : j.val = t.val + 1
      · have htm : t.val < m := by
          have hj := j.isLt
          omega
        simp [extremalWitness, hle, hlt, hstep, htm]
      · simp [extremalWitness, hle, hlt, hstep]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases ht : t.val < m
  · rw [if_pos ht]
    let j₁ : Fin (m + 1) := ⟨t.val + 1, by omega⟩
    rw [Finset.sum_eq_single j₁]
    · simp [j₁, ht]
    · intro j hj hne
      have hneq : j.val ≠ t.val + 1 := by
        intro heq
        apply hne
        exact Fin.ext heq
      simp [ht, hneq]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₁))
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro j hj
    simp [ht]

private lemma extremalWitness_inMass {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) :
    inMass (extremalWitness H B) t =
      (∑ i, if t.val ≤ i.val then H i t else 0)
        + (if 1 ≤ t.val then cutAt H (t.val - 1) + B else 0) := by
  unfold inMass
  have hterm : ∀ i : Fin (m + 1),
      extremalWitness H B i t =
        (if t.val ≤ i.val then H i t else 0)
          + (if t.val = i.val + 1
              then cutAt H i.val + B else 0) := by
    intro i
    by_cases hle : t.val ≤ i.val
    · have hnot : ¬ i.val < t.val := by omega
      have hnc : t.val ≠ i.val + 1 := by omega
      simp [extremalWitness, hle, hnot, hnc]
    · have hlt : i.val < t.val := by omega
      simp [extremalWitness, hle, hlt, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases ht : 1 ≤ t.val
  · rw [if_pos ht]
    let i₁ : Fin (m + 1) := ⟨t.val - 1, by omega⟩
    rw [Finset.sum_eq_single i₁]
    · have hi : i₁.val + 1 = t.val := by simp [i₁]; omega
      simp [i₁, hi]
    · intro i hi hne
      have hneq : t.val ≠ i.val + 1 := by
        intro heq
        have hiv : i.val = t.val - 1 := by omega
        apply hne
        exact Fin.ext hiv
      simp [hneq]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₁))
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro i hi
    have hneq : t.val ≠ i.val + 1 := by omega
    simp [hneq]

private lemma lower_row_split {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (t : Fin (m + 1)) :
    (∑ j, if j.val ≤ t.val then H t j else 0)
      = H t t + (∑ j, if j.val < t.val then H t j else 0) := by
  have hsum :
      (∑ j : Fin (m + 1), if j.val ≤ t.val then H t j else 0)
        = ∑ j : Fin (m + 1),
            ((if j = t then H t j else 0)
              + (if j.val < t.val then H t j else 0)) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hlt : j.val < t.val
    · have hne : j ≠ t := by
        intro heq
        subst j
        omega
      have hle : j.val ≤ t.val := by omega
      have hnotgt : ¬ t.val < j.val := by omega
      simp [hlt, hne, hle, hnotgt]
    · by_cases heq : j = t
      · subst j
        simp
      · have hgt : t.val < j.val := by
          have hv : j.val ≠ t.val := by
            intro hval
            exact heq (Fin.ext hval)
          omega
        have hnotle : ¬ j.val ≤ t.val := by omega
        have hnotlt : ¬ j.val < t.val := hlt
        simp [hlt, heq, hgt, hnotle, hnotlt]
  rw [hsum, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq]

private lemma upper_col_split {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (t : Fin (m + 1)) :
    (∑ i, if t.val ≤ i.val then H i t else 0)
      = H t t + (∑ i, if t.val < i.val then H i t else 0) := by
  have hsum :
      (∑ i : Fin (m + 1), if t.val ≤ i.val then H i t else 0)
        = ∑ i : Fin (m + 1),
            ((if i = t then H i t else 0)
              + (if t.val < i.val then H i t else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hgt : t.val < i.val
    · have hne : i ≠ t := by
        intro heq
        subst i
        omega
      have hle : t.val ≤ i.val := by omega
      have hnotlt : ¬ i.val < t.val := by omega
      simp [hgt, hne, hle, hnotlt]
    · by_cases heq : i = t
      · subst i
        simp
      · have hlt : i.val < t.val := by
          have hv : i.val ≠ t.val := by
            intro hval
            exact heq (Fin.ext hval)
          omega
        have hnotle : ¬ t.val ≤ i.val := by omega
        have hnotgt : ¬ t.val < i.val := hgt
        simp [hgt, heq, hlt, hnotle, hnotgt]
  rw [hsum, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq]

private lemma lower_upper_cut_identity {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (t : Fin (m + 1))
    (ht : 1 ≤ t.val) :
    (∑ j, if j.val ≤ t.val then H t j else 0) + cutAt H t.val
      = (∑ i, if t.val ≤ i.val then H i t else 0) + cutAt H (t.val - 1) := by
  rw [lower_row_split H t, upper_col_split H t]
  have hstep := cutAt_step H t ht
  have hrow_nat :
      ((∑ j : Fin (m + 1),
          if j.val < t.val then H t j else 0 : ℕ) : ℤ)
        = ∑ j : Fin (m + 1),
            if j.val < t.val then (H t j : ℤ) else 0 := by
    push_cast
    rfl
  have hcol_nat :
      ((∑ i : Fin (m + 1),
          if t.val < i.val then H i t else 0 : ℕ) : ℤ)
        = ∑ i : Fin (m + 1),
            if t.val < i.val then (H i t : ℤ) else 0 := by
    push_cast
    rfl
  have hcast :
      ((H t t +
          (∑ j : Fin (m + 1),
            if j.val < t.val then H t j else 0) + cutAt H t.val : ℕ) : ℤ)
        = ((H t t +
          (∑ i : Fin (m + 1),
            if t.val < i.val then H i t else 0) + cutAt H (t.val - 1) : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hcast

private lemma cutAt_zero {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) :
    cutAt H 0 =
      ∑ i : Fin (m + 1), if 0 < i.val then H i 0 else 0 := by
  unfold cutAt
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · by_cases h : 0 < i.val <;> simp [h]
  · intro j hj hne
    have hjv : j.val ≠ 0 := by
      intro h0
      apply hne
      exact Fin.ext h0
    have hnot : ¬ j.val ≤ 0 := by omega
    simp [hnot]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (0 : Fin (m + 1))))

private lemma cutAt_top {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) :
    cutAt H m = 0 := by
  unfold cutAt
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hnot : ¬ m < i.val := by
    have := i.isLt
    omega
  simp [hnot]

private lemma extremalWitness_outMass_zero {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) (hm : 0 < m) :
    outMass (extremalWitness H B) (0 : Fin (m + 1)) = H 0 0 + cutAt H 0 + B := by
  have ho := extremalWitness_outMass H B (0 : Fin (m + 1))
  have hsum :
      (∑ j : Fin (m + 1),
        if j.val ≤ (0 : Fin (m + 1)).val then H (0 : Fin (m + 1)) j else 0)
        = H 0 0 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j hj hne
      have hjv : j.val ≠ 0 := by
        intro h0
        apply hne
        exact Fin.ext h0
      have hnot : ¬ j.val ≤ 0 := by omega
      simp [hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ (0 : Fin (m + 1))))
  simpa [hsum, hm, add_assoc] using ho

private lemma extremalWitness_inMass_zero {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    inMass (extremalWitness H B) (0 : Fin (m + 1)) = H 0 0 + cutAt H 0 := by
  have hi := extremalWitness_inMass H B (0 : Fin (m + 1))
  have hsum :
      (∑ i : Fin (m + 1), if 0 ≤ i.val then H i 0 else 0)
        = H 0 0 + cutAt H 0 := by
    simpa [Fin.val_zero, cutAt_zero H] using
      upper_col_split H (0 : Fin (m + 1))
  have hi' : inMass (extremalWitness H B) (0 : Fin (m + 1)) =
      (∑ i : Fin (m + 1), if 0 ≤ i.val then H i 0 else 0) := by
    simpa [Fin.val_zero] using hi
  rw [hi', hsum]

private lemma extremalWitness_outMass_middle {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) (ht0 : 1 ≤ t.val) (htm : t.val < m) :
    outMass (extremalWitness H B) t =
      (∑ j, if j.val ≤ t.val then H t j else 0) + cutAt H t.val + B := by
  have ho := extremalWitness_outMass H B t
  simpa [htm, add_assoc] using ho

private lemma extremalWitness_inMass_middle {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) (ht0 : 1 ≤ t.val) :
    inMass (extremalWitness H B) t =
      (∑ i, if t.val ≤ i.val then H i t else 0)
        + cutAt H (t.val - 1) + B := by
  have hi := extremalWitness_inMass H B t
  simpa [ht0, add_assoc] using hi

private lemma extremalWitness_out_eq_in_middle {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) (ht0 : 1 ≤ t.val) (htm : t.val < m) :
    outMass (extremalWitness H B) t = inMass (extremalWitness H B) t := by
  rw [extremalWitness_outMass_middle H B t ht0 htm]
  rw [extremalWitness_inMass_middle H B t ht0]
  have hid := lower_upper_cut_identity H t ht0
  calc
    (∑ j, if j.val ≤ t.val then H t j else 0) + cutAt H t.val + B
        = ((∑ j, if j.val ≤ t.val then H t j else 0) + cutAt H t.val) + B := by omega
    _ = ((∑ i, if t.val ≤ i.val then H i t else 0) + cutAt H (t.val - 1)) + B := by
      rw [hid]
    _ = (∑ i, if t.val ≤ i.val then H i t else 0)
          + cutAt H (t.val - 1) + B := by omega

private lemma extremalWitness_outMass_top {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    outMass (extremalWitness H B) (Fin.last m) =
      ∑ j, if j.val ≤ m then H (Fin.last m) j else 0 := by
  have ho := extremalWitness_outMass H B (Fin.last m)
  simp [ho]

private lemma upper_col_last {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) :
    (∑ i : Fin (m + 1),
      if (Fin.last m).val ≤ i.val then H i (Fin.last m) else 0)
      = H (Fin.last m) (Fin.last m) := by
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro i hi hne
    have hiv : i.val ≠ m := by
      intro hv
      apply hne
      exact Fin.ext hv
    have hnot : ¬ m ≤ i.val := by
      have := i.isLt
      omega
    simp [Fin.last, hnot]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (Fin.last m)))

private lemma extremalWitness_inMass_top {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) (hm : 1 ≤ m) :
    inMass (extremalWitness H B) (Fin.last m) =
      H (Fin.last m) (Fin.last m) + cutAt H (m - 1) + B := by
  have hi := extremalWitness_inMass H B (Fin.last m)
  rw [upper_col_last H] at hi
  have hi' : inMass (extremalWitness H B) (Fin.last m) =
      H (Fin.last m) (Fin.last m) + (cutAt H (m - 1) + B) := by
    simpa [Fin.last, hm] using hi
  rw [add_assoc]
  exact hi'

private lemma extremalWitness_out_eq_in_top {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) (hm : 1 ≤ m) :
    inMass (extremalWitness H B) (Fin.last m) =
      outMass (extremalWitness H B) (Fin.last m) + B := by
  rw [extremalWitness_inMass_top H B hm]
  rw [extremalWitness_outMass_top H B]
  have hid := lower_upper_cut_identity H (Fin.last m) (by simpa [Fin.last] using hm)
  have htop : cutAt H (Fin.last m).val = 0 := by
    rw [show (Fin.last m).val = m from rfl]
    exact cutAt_top H
  rw [htop] at hid
  rw [upper_col_last H] at hid
  have hout :
      (∑ j : Fin (m + 1), if j.val ≤ m then H (Fin.last m) j else 0)
        = H (Fin.last m) (Fin.last m) + cutAt H (m - 1) := by
    simpa [Fin.last] using hid
  rw [hout]

private lemma extremalWitness_surplus_zero_of_ne_zero {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ)
    (t : Fin (m + 1)) (ht : t.val ≠ 0) :
    surplus (extremalWitness H B) t = 0 := by
  unfold surplus
  by_cases htm : t.val < m
  · have ht0 : 1 ≤ t.val := by omega
    rw [extremalWitness_out_eq_in_middle H B t ht0 htm, Nat.sub_self]
  · have htm_eq : t.val = m := by
      have := t.isLt
      omega
    have hm : 1 ≤ m := by omega
    have htlast : t = Fin.last m := Fin.ext htm_eq
    subst t
    have hle : outMass (extremalWitness H B) (Fin.last m) ≤
        inMass (extremalWitness H B) (Fin.last m) := by
      rw [extremalWitness_out_eq_in_top H B hm]
      omega
    exact Nat.sub_eq_zero_of_le hle

private lemma extremalWitness_surplus_zero {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) (hm : 0 < m) :
    surplus (extremalWitness H B) (0 : Fin (m + 1)) = B := by
  unfold surplus
  rw [extremalWitness_outMass_zero H B hm]
  rw [extremalWitness_inMass_zero H B]
  omega

private lemma extremalWitness_surplus_sum {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) (hm : 0 < m) :
    (∑ i, surplus (extremalWitness H B) i) = B := by
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · exact extremalWitness_surplus_zero H B hm
  · intro i hi hne
    have hiv : i.val ≠ 0 := by
      intro h0
      apply hne
      exact Fin.ext h0
    exact extremalWitness_surplus_zero_of_ne_zero H B i hiv
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (0 : Fin (m + 1))))

private lemma extremalWitness_surplus_sum_le {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) (B : ℕ) :
    (∑ i, surplus (extremalWitness H B) i) ≤ B := by
  by_cases hm : m = 0
  · subst m
    simp [surplus, outMass, inMass, extremalWitness]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [extremalWitness_surplus_sum H B hpos]

private lemma extremal_core {m B : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → ℕ) :
    IsGreatest
      {r : ℕ | ∃ w : Fin (m + 1) → Fin (m + 1) → ℕ,
        (∀ i j, j.val ≤ i.val → w i j ≤ H i j) ∧
        (∑ i, surplus w i) ≤ B ∧
        r = totalMass w}
      (B * m + backwardWeighted H) := by
  constructor
  · refine ⟨extremalWitness H B, extremalWitness_cap H B,
      extremalWitness_surplus_sum_le H B, (extremalWitness_totalMass H B).symm⟩
  · intro r hr
    rcases hr with ⟨w, hcap, hB, rfl⟩
    exact extremal_upper w H hcap hB

private lemma sum_perm_reindex {n : ℕ} {α : Type*}
    [AddCommMonoid α] (p : Equiv.Perm (Fin n))
    (f : Fin n → Fin n → α) :
    (∑ i, ∑ j, f (p i) (p j)) = ∑ r, ∑ s, f r s := by
  calc
    (∑ i, ∑ j, f (p i) (p j))
        = ∑ i, ∑ s, f (p i) s := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Equiv.sum_comp p (fun s => f (p i) s)
    _ = ∑ r, ∑ s, f r s :=
          Equiv.sum_comp p (fun r => ∑ s, f r s)

private def pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    Fin n → Fin n → ℕ :=
  fun i j => w (p i) (p j)

private def pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    Fin n → Fin n → ℕ :=
  fun r s => w (p.symm r) (p.symm s)

private lemma outMass_pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    outMass (pullRank p w) i = outMass w (p i) := by
  unfold outMass pullRank
  exact Equiv.sum_comp p (fun j => w (p i) j)

private lemma inMass_pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    inMass (pullRank p w) i = inMass w (p i) := by
  unfold inMass pullRank
  exact Equiv.sum_comp p (fun j => w j (p i))

private lemma surplus_pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    surplus (pullRank p w) i = surplus w (p i) := by
  rw [surplus, surplus, outMass_pullRank, inMass_pullRank]

private lemma sum_surplus_pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    (∑ i, surplus (pullRank p w) i) = ∑ i, surplus w i := by
  calc
    (∑ i, surplus (pullRank p w) i)
        = ∑ i, surplus w (p i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact surplus_pullRank p w i
    _ = ∑ i, surplus w i :=
          Equiv.sum_comp p (fun i => surplus w i)

private lemma totalMass_pullRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    totalMass (pullRank p w) = totalMass w := by
  unfold totalMass pullRank
  -- Expand the inner sum first to expose the permutation reindexing.
  calc
    (∑ i, ∑ j, w (p i) (p j))
        = ∑ i, ∑ r, w (p i) r := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Equiv.sum_comp p (fun r => w (p i) r)
    _ = ∑ r, ∑ j, w r j :=
          Equiv.sum_comp p (fun r => ∑ j, w r j)

private lemma outMass_pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    outMass (pushRank p w) i = outMass w (p.symm i) := by
  unfold outMass pushRank
  exact Equiv.sum_comp p.symm (fun j => w (p.symm i) j)

private lemma inMass_pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    inMass (pushRank p w) i = inMass w (p.symm i) := by
  unfold inMass pushRank
  exact Equiv.sum_comp p.symm (fun j => w j (p.symm i))

private lemma surplus_pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) (i : Fin n) :
    surplus (pushRank p w) i = surplus w (p.symm i) := by
  rw [surplus, surplus, outMass_pushRank, inMass_pushRank]

private lemma sum_surplus_pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    (∑ i, surplus (pushRank p w) i) = ∑ i, surplus w i := by
  calc
    (∑ i, surplus (pushRank p w) i)
        = ∑ i, surplus w (p.symm i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact surplus_pushRank p w i
    _ = ∑ i, surplus w i :=
          Equiv.sum_comp p.symm (fun i => surplus w i)

private lemma totalMass_pushRank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (w : Fin n → Fin n → ℕ) :
    totalMass (pushRank p w) = totalMass w := by
  unfold totalMass pushRank
  calc
    (∑ r, ∑ s, w (p.symm r) (p.symm s))
        = ∑ r, ∑ i, w (p.symm r) i := by
          apply Finset.sum_congr rfl
          intro r hr
          exact Equiv.sum_comp p.symm (fun i => w (p.symm r) i)
    _ = ∑ i, ∑ j, w i j :=
          Equiv.sum_comp p.symm (fun i => ∑ j, w i j)

private lemma backwardWeighted_rank {n : ℕ}
    (p : Equiv.Perm (Fin n)) (H : Fin n → Fin n → ℕ) :
    backwardWeighted (fun r s => H (p.symm r) (p.symm s)) =
      ∑ i, ∑ j,
        if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 := by
  unfold backwardWeighted
  calc
    (∑ r, ∑ s,
      if s.val ≤ r.val then
        H (p.symm r) (p.symm s) * (1 + (r.val - s.val)) else 0)
        = ∑ i, ∑ j,
          if (p j).val ≤ (p i).val then
            H (p.symm (p i)) (p.symm (p j)) *
              (1 + ((p i).val - (p j).val)) else 0 := by
          exact (sum_perm_reindex p (fun r s =>
            if s.val ≤ r.val then
              H (p.symm r) (p.symm s) * (1 + (r.val - s.val)) else 0)).symm
    _ = ∑ i, ∑ j,
        if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 := by
      simp

private lemma extremal_reindexed {n B : ℕ}
    (p : Equiv.Perm (Fin n)) (H : Fin n → Fin n → ℕ) (hn : 0 < n) :
    IsGreatest
      {m : ℕ | ∃ w : Fin n → Fin n → ℕ,
        (∀ i j, p j ≤ p i → w i j ≤ H i j) ∧
        (∑ i, ((∑ j, w i j) - (∑ j, w j i))) ≤ B ∧
        m = ∑ i, ∑ j, w i j}
      (B * (n - 1) +
        ∑ i, ∑ j,
          if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0) := by
  cases n with
  | zero => omega
  | succ m =>
    let K : Fin (m + 1) → Fin (m + 1) → ℕ :=
      fun r s => H (p.symm r) (p.symm s)
    have hcore := extremal_core (m := m) (B := B) K
    have hval :
        (B * (m + 1 - 1) +
          ∑ i, ∑ j,
            if p j ≤ p i then
              H i j * (1 + ((p i).val - (p j).val)) else 0)
          = B * m + backwardWeighted K := by
      rw [Nat.add_sub_cancel]
      congr 1
      exact (backwardWeighted_rank p H).symm
    change IsGreatest
      {r : ℕ | ∃ w : Fin (m + 1) → Fin (m + 1) → ℕ,
        (∀ i j, p j ≤ p i → w i j ≤ H i j) ∧
        (∑ i, surplus w i) ≤ B ∧
        r = totalMass w}
      (B * (m + 1 - 1) +
        ∑ i, ∑ j,
          if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0)
    constructor
    · rcases hcore.1 with ⟨wRank, hcapRank, hsurplusRank, htmassRank⟩
      let w : Fin (m + 1) → Fin (m + 1) → ℕ := pullRank p wRank
      refine ⟨w, ?_, ?_, ?_⟩
      · intro i j hij
        simpa [w, pullRank, K] using hcapRank (p i) (p j) hij
      · rw [sum_surplus_pullRank p wRank]
        simpa [w] using hsurplusRank
      · rw [hval, totalMass_pullRank p wRank]
        exact htmassRank
    · intro r hr
      rcases hr with ⟨w, hcap, hsurplus, rfl⟩
      let wRank : Fin (m + 1) → Fin (m + 1) → ℕ := pushRank p w
      have hcapRank : ∀ r s : Fin (m + 1), s.val ≤ r.val →
          wRank r s ≤ K r s := by
        intro r s hs
        simpa [wRank, pushRank, K] using
          hcap (p.symm r) (p.symm s) (by simpa using hs)
      have hsurplusRank : (∑ r, surplus wRank r) ≤ B := by
        rw [sum_surplus_pushRank p w]
        simpa [wRank] using hsurplus
      have hup := hcore.2 ⟨wRank, hcapRank, hsurplusRank, rfl⟩
      calc
        totalMass w = totalMass wRank := (totalMass_pushRank p w).symm
        _ ≤ B * m + backwardWeighted K := hup
        _ = B * (m + 1 - 1) +
              ∑ i, ∑ j,
                if p j ≤ p i then
                  H i j * (1 + ((p i).val - (p j).val)) else 0 := hval.symm

theorem Hpz77aExtremal :
    (by
      classical
      exact
        ∀ (n B : ℕ) (p : Equiv.Perm (Fin n)) (H : Fin n → Fin n → ℕ),
          0 < n →
          let V := ∑ i, ∑ j, if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0
          IsGreatest {m : ℕ | ∃ w : Fin n → Fin n → ℕ,
            (∀ i j, p j ≤ p i → w i j ≤ H i j) ∧
            (∑ i, ((∑ j, w i j) - (∑ j, w j i))) ≤ B ∧
            m = ∑ i, ∑ j, w i j} (B*(n-1) + V)) := by
  intro n B p H hn
  exact extremal_reindexed (n := n) (B := B) p H hn

end Conjectures.Goldbach
