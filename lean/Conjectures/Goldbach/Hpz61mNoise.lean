import Mathlib

theorem Conjectures.Goldbach.Hpz61mNoise : (by
  classical
  exact
    ∀ (A : Finset ℕ) (l : ℕ) (t : ℚ), (∀ h ∈ A, 0 < h) → 0 ≤ t →
      let C := fun S : Finset ℕ => (-1 : ℚ)^(A.card - S.card) *
        (∏ h ∈ S, (1 + (h : ℚ)^2)) / (∏ h ∈ A, (h : ℚ)^2)
      let R := fun M : ℕ → ℚ => ∑ S ∈ A.powerset, C S * M (l + S.card)
      let B := t^l * ∏ h ∈ A, ((1 + t*(1 + (h : ℚ)^2)) / (h : ℚ)^2)
      let ok := fun e : ℕ → ℚ => ∀ k : ℕ, |e k| ≤ t^k
      (∀ e, ok e → |R e| ≤ B) ∧ ∃ e, ok e ∧ R e = B) := by
  classical
  intro A l t hA ht C R B ok
  let P : ℚ := ∏ h ∈ A, (h : ℚ) ^ 2
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun h hh => ?_
    have hh_pos : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (hA h hh)
    positivity
  let absC : Finset ℕ → ℚ := fun S => (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / P
  have habsC_nonneg : ∀ S : Finset ℕ, 0 ≤ absC S := by
    intro S
    refine div_nonneg ?_ (le_of_lt hP_pos)
    refine Finset.prod_nonneg fun h _ => ?_
    positivity
  have hC_eq : ∀ S : Finset ℕ, C S = (-1 : ℚ) ^ (A.card - S.card) * absC S := by
    intro S
    exact mul_div_assoc _ _ _
  have habsC : ∀ S : Finset ℕ, |C S| = absC S := by
    intro S
    rw [hC_eq S, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (habsC_nonneg S)]
  have hB : B = ∑ S ∈ A.powerset, absC S * t ^ (l + S.card) := by
    have hprod_div : ∏ h ∈ A, ((1 + t * (1 + (h : ℚ) ^ 2)) / (h : ℚ) ^ 2) =
        (∏ h ∈ A, (1 + t * (1 + (h : ℚ) ^ 2))) / P := by
      rw [Finset.prod_div_distrib]
    have hexp : ∏ h ∈ A, (1 + t * (1 + (h : ℚ) ^ 2)) =
        ∑ S ∈ A.powerset, t ^ S.card * ∏ h ∈ S, (1 + (h : ℚ) ^ 2) := by
      have hcomm : ∏ h ∈ A, (1 + t * (1 + (h : ℚ) ^ 2)) =
          ∏ h ∈ A, (t * (1 + (h : ℚ) ^ 2) + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_mul_distrib]
    dsimp only [B, absC]
    rw [hprod_div, hexp, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [pow_add]
    ring
  constructor
  · intro e he
    rw [hB]
    calc
      |R e| = |∑ S ∈ A.powerset, C S * e (l + S.card)| := rfl
      _ ≤ ∑ S ∈ A.powerset, |C S * e (l + S.card)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ A.powerset, absC S * |e (l + S.card)| := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [abs_mul, habsC S]
      _ ≤ ∑ S ∈ A.powerset, absC S * t ^ (l + S.card) := by
            refine Finset.sum_le_sum fun S _ => ?_
            exact mul_le_mul_of_nonneg_left (he (l + S.card)) (habsC_nonneg S)
  · refine ⟨fun k => (-1 : ℚ) ^ (A.card + l + k) * t ^ k, ?_, ?_⟩
    · intro k
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg ht k)]
    · rw [hB]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : S.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have heven : (A.card - S.card) + (A.card + l + (l + S.card)) = 2 * (A.card + l) := by omega
      have hsign : (-1 : ℚ) ^ (A.card - S.card) * (-1 : ℚ) ^ (A.card + l + (l + S.card)) = 1 := by
        rw [← pow_add, heven, pow_mul]
        norm_num
      rw [hC_eq S]
      calc
        (-1 : ℚ) ^ (A.card - S.card) * absC S *
            ((-1 : ℚ) ^ (A.card + l + (l + S.card)) * t ^ (l + S.card))
            = ((-1 : ℚ) ^ (A.card - S.card) * (-1 : ℚ) ^ (A.card + l + (l + S.card))) *
                (absC S * t ^ (l + S.card)) := by ring
        _ = absC S * t ^ (l + S.card) := by rw [hsign, one_mul]
