import Mathlib

private lemma sum_powerset_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (f : Finset α → ℝ) :
    ∑ S ∈ (insert a s).powerset, f S = ∑ S ∈ s.powerset, (f S + f (insert a S)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.sum_add_distrib]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have hErase := congrArg (fun T => T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using hErase
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

private lemma rademacher_insert_self {α : Type*} [DecidableEq α] {a : α} {s S : Finset α}
    (ha : a ∉ s) (_hS : S ∈ s.powerset) (X : α → ℝ) :
    (∑ χ ∈ insert a s, if χ ∈ insert a S then X χ else -X χ) =
      X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ := by
  rw [Finset.sum_insert ha, ite_eq_left (Finset.mem_insert_self a S)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro χ hχ
  have hne : χ ≠ a := fun h => ha (h ▸ hχ)
  simp [hne]

private lemma rademacher_insert_not_mem {α : Type*} [DecidableEq α] {a : α} {s S : Finset α}
    (ha : a ∉ s) (hS : S ∈ s.powerset) (X : α → ℝ) :
    (∑ χ ∈ insert a s, if χ ∈ S then X χ else -X χ) =
      -X a + ∑ χ ∈ s, if χ ∈ S then X χ else -X χ := by
  have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
  rw [Finset.sum_insert ha, ite_eq_right haS]

private lemma rademacher_sum_sq {α : Type*} [DecidableEq α] (O : Finset α) (X : α → ℝ) :
    ∑ S ∈ O.powerset, (∑ χ ∈ O, if χ ∈ S then X χ else -X χ) ^ 2 =
      (2 : ℝ) ^ O.card * ∑ χ ∈ O, (X χ) ^ 2 := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha]
    have hstep :
        ∑ S ∈ s.powerset,
            ((∑ χ ∈ insert a s, if χ ∈ S then X χ else -X χ) ^ 2 +
              (∑ χ ∈ insert a s, if χ ∈ insert a S then X χ else -X χ) ^ 2) =
          ∑ S ∈ s.powerset,
            (2 * (X a) ^ 2 + 2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [rademacher_insert_not_mem ha hS X, rademacher_insert_self ha hS X]
      ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ih,
      Finset.card_powerset, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring

private lemma rademacher_sum_pow_four_le {α : Type*} [DecidableEq α] (O : Finset α) (X : α → ℝ) :
    ∑ S ∈ O.powerset, (∑ χ ∈ O, if χ ∈ S then X χ else -X χ) ^ 4 ≤
      3 * (2 : ℝ) ^ O.card * (∑ χ ∈ O, (X χ) ^ 2) ^ 2 := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha]
    have hstep :
        ∑ S ∈ s.powerset,
            ((∑ χ ∈ insert a s, if χ ∈ S then X χ else -X χ) ^ 4 +
              (∑ χ ∈ insert a s, if χ ∈ insert a S then X χ else -X χ) ^ 4) =
          ∑ S ∈ s.powerset,
            (2 * (X a) ^ 4 +
              12 * (X a) ^ 2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 2 +
              2 * (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4) := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [rademacher_insert_not_mem ha hS X, rademacher_insert_self ha hS X]
      ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.mul_sum, ← Finset.mul_sum, rademacher_sum_sq, Finset.card_powerset,
      Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    calc
      (2 : ℝ) ^ s.card * (2 * X a ^ 4) +
            12 * X a ^ 2 * ((2 : ℝ) ^ s.card * ∑ χ ∈ s, X χ ^ 2) +
            2 * ∑ S ∈ s.powerset, (∑ χ ∈ s, if χ ∈ S then X χ else -X χ) ^ 4
          ≤ (2 : ℝ) ^ s.card * (2 * X a ^ 4) +
              12 * X a ^ 2 * ((2 : ℝ) ^ s.card * ∑ χ ∈ s, X χ ^ 2) +
              2 * (3 * (2 : ℝ) ^ s.card * (∑ χ ∈ s, X χ ^ 2) ^ 2) := by
            gcongr
      _ = 3 * ((2 : ℝ) ^ s.card * 2) * (X a ^ 2 + ∑ χ ∈ s, X χ ^ 2) ^ 2 -
            4 * ((2 : ℝ) ^ s.card * X a ^ 4) := by ring
      _ ≤ 3 * ((2 : ℝ) ^ s.card * 2) * (X a ^ 2 + ∑ χ ∈ s, X χ ^ 2) ^ 2 :=
            sub_le_self _ (by positivity)

private lemma rademacher_small_ball {α : Type*} [DecidableEq α] (O : Finset α) (X : α → ℝ) :
    let V := ∑ χ ∈ O, (X χ) ^ 2
    let H := O.powerset.filter (fun S => V ≤ 2 * (∑ χ ∈ O, if χ ∈ S then X χ else -X χ) ^ 2)
    (2 : ℝ) ^ O.card ≤ 12 * (H.card : ℝ) := by
  intro V H
  set R : Finset α → ℝ := fun S => ∑ χ ∈ O, if χ ∈ S then X χ else -X χ with hR
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun χ _ => sq_nonneg (X χ)
  by_cases hV0 : V = 0
  · have hH_eq : H = O.powerset := by
      ext S
      simp only [H, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      rw [hV0]
      positivity
    rw [hH_eq, Finset.card_powerset]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hpow : 0 ≤ (2 : ℝ) ^ O.card := by positivity
    linarith only [hpow]
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
    set B : Finset (Finset α) := O.powerset.filter (fun S => ¬ V ≤ 2 * (R S) ^ 2)
    have hsplit : ∑ S ∈ H, (R S) ^ 2 + ∑ S ∈ B, (R S) ^ 2 = (2 : ℝ) ^ O.card * V := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact rademacher_sum_sq O X
    have hB_le : ∑ S ∈ B, (R S) ^ 2 ≤ (2 : ℝ) ^ O.card * V / 2 := by
      calc ∑ S ∈ B, (R S) ^ 2
          ≤ ∑ _S ∈ B, (V / 2) := by
            refine Finset.sum_le_sum ?_
            intro S hS
            have hlt : ¬ V ≤ 2 * (R S) ^ 2 := (Finset.mem_filter.mp hS).2
            linarith only [hlt]
        _ = (B.card : ℝ) * (V / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (O.powerset.card : ℝ) * (V / 2) := by
            gcongr
            exact Finset.filter_subset _ _
        _ = (2 : ℝ) ^ O.card * V / 2 := by
            rw [Finset.card_powerset]
            simp only [Nat.cast_pow, Nat.cast_ofNat]
            ring
    have hH_ge : (2 : ℝ) ^ O.card * V / 2 ≤ ∑ S ∈ H, (R S) ^ 2 := by
      linarith only [hsplit, hB_le]
    have hH_sq_ge : ((2 : ℝ) ^ O.card * V / 2) ^ 2 ≤ (∑ S ∈ H, (R S) ^ 2) ^ 2 := by
      have hnn : 0 ≤ (2 : ℝ) ^ O.card * V / 2 := by positivity
      exact pow_le_pow_left₀ hnn hH_ge 2
    have hcs : (∑ S ∈ H, (R S) ^ 2) ^ 2 ≤ (H.card : ℝ) * ∑ S ∈ H, ((R S) ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hH_four_le : ∑ S ∈ H, ((R S) ^ 2) ^ 2 ≤ 3 * (2 : ℝ) ^ O.card * V ^ 2 := by
      calc ∑ S ∈ H, ((R S) ^ 2) ^ 2
          = ∑ S ∈ H, (R S) ^ 4 := by
            refine Finset.sum_congr rfl ?_
            intro S _
            ring
        _ ≤ ∑ S ∈ O.powerset, (R S) ^ 4 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro S _ _
            positivity
        _ ≤ 3 * (2 : ℝ) ^ O.card * V ^ 2 := rademacher_sum_pow_four_le O X
    have hcard_nn : 0 ≤ (H.card : ℝ) := Nat.cast_nonneg H.card
    have hcomb : ((2 : ℝ) ^ O.card * V / 2) ^ 2 ≤
        (H.card : ℝ) * (3 * (2 : ℝ) ^ O.card * V ^ 2) :=
      hH_sq_ge.trans (hcs.trans (mul_le_mul_of_nonneg_left hH_four_le hcard_nn))
    have hpos : 0 < (2 : ℝ) ^ O.card * V ^ 2 := by positivity
    have hmul : (2 : ℝ) ^ O.card * ((2 : ℝ) ^ O.card * V ^ 2) ≤
        (12 * (H.card : ℝ)) * ((2 : ℝ) ^ O.card * V ^ 2) := by
      have h4 := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 4 by norm_num)
      have hl : 4 * ((2 : ℝ) ^ O.card * V / 2) ^ 2 =
          (2 : ℝ) ^ O.card * ((2 : ℝ) ^ O.card * V ^ 2) := by ring
      have hr : 4 * ((H.card : ℝ) * (3 * (2 : ℝ) ^ O.card * V ^ 2)) =
          (12 * (H.card : ℝ)) * ((2 : ℝ) ^ O.card * V ^ 2) := by ring
      rw [hl, hr] at h4
      exact h4
    exact le_of_mul_le_mul_right hmul hpos

theorem Conjectures.Goldbach.ExplorepEZeroSignSmallBall : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let R := fun S : Finset (DirichletCharacter ℂ N) => ∑ χ ∈ O, if χ ∈ S then X χ else -X χ
    let V := ∑ χ ∈ O, (X χ)^2
    let H := O.powerset.filter (fun S => V ≤ 2*(R S)^2)
    (2:ℝ)^O.card ≤ 12*(H.card:ℝ)) := by
  classical
  intro N _ _ _
  dsimp only
  exact rademacher_small_ball _ _
