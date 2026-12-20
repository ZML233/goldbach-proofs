import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz60vWeights : (by
  classical
  exact
    ∀ (A B : Finset ℂ) (f g : ℂ → ℂ) (ε : ℝ),
      0 ≤ ε →
      let E := fun h : ℂ → ℂ => (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y
      (∀ x ∈ A, ‖x‖ ≤ 1) → (∀ y ∈ B, ‖y‖ ≤ 1) →
      ∀ a ∈ A, ∀ b ∈ B, ∀ δ : ℝ, 0 < δ →
      let U := (A.erase a) ∪ (B.erase b)
      (∀ u ∈ U, δ ≤ ‖a-u‖) →
      (∀ k : ℕ, k ≤ U.card → ‖E (fun z => z^k)‖ ≤ ε) →
      δ^U.card * ‖f a - g b‖ ≤ 2^U.card * (ε + (U.card : ℝ) * ‖g b‖ * ‖a-b‖)) := by
  classical
  have roots :
    ∀ (A B : Finset ℂ) (f g : ℂ → ℂ) (ε : ℝ),
      0 ≤ ε →
      let E := fun h : ℂ → ℂ => (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y
      ∀ U : Finset ℂ, (∀ u ∈ U, ‖u‖ ≤ 1) →
      (∀ k : ℕ, k ≤ U.card → ‖E (fun z => z^k)‖ ≤ ε) →
      ‖E (fun z => ∏ u ∈ U, (z-u))‖ ≤ ε * 2^U.card := by
    intro A B f g ε ep E U unit small
    let P := fun (S : Finset ℂ) (z : ℂ) => ∏ u ∈ S, (z-u)
    have bound (S : Finset ℂ) (sub : S ⊆ U) (j : ℕ) (hj : j + S.card ≤ U.card) :
        ‖E (fun z => z^j * P S z)‖ ≤ ε * 2^S.card := by
      induction S using Finset.induction_on generalizing j with
      | empty =>
        simp only [P,Finset.prod_empty,mul_one,Finset.card_empty,pow_zero]
        exact small j (by simpa using hj)
      | @insert u S hu ih =>
        rw [Finset.card_insert_of_notMem hu] at hj ⊢
        have s := (Finset.subset_insert u S).trans sub
        have l := ih s (j+1) (by omega)
        have r := ih s j (by omega)
        have a := unit u (sub (Finset.mem_insert_self _ _))
        have eq : E (fun z => z ^ j * P (insert u S) z) =
            E (fun z => z^(j+1) * P S z) - u * E (fun z => z^j * P S z) := by
          have e (z : ℂ) : z^j * P (insert u S) z = z^(j+1)*P S z - u*(z^j*P S z) := by
            unfold P
            rw [Finset.prod_insert hu,pow_succ]
            ring
          simp only [E,e,mul_sub,Finset.sum_sub_distrib,show ∀ x y : ℂ, x*(u*y) = u*(x*y) by intros;ring,
            ← Finset.mul_sum]
          ring
        rw [eq,pow_succ]
        apply le_trans (norm_sub_le _ _)
        rw [norm_mul]
        have t := mul_le_mul_of_nonneg_right a (norm_nonneg (E (fun z => z^j * P S z)))
        linarith
    simpa [P] using bound U (Finset.Subset.refl _) 0 (by simp)
  intro A B f g ε ep E ua ub a ha b hb δ hd U sep small
  let P := fun (S : Finset ℂ) z => ∏ u ∈ S, (z-u)
  have unit (z) (hz : z ∈ U) : ‖z‖ ≤ 1 := (Finset.mem_union.mp hz).elim
    (fun h => ua z (Finset.mem_of_mem_erase h)) (fun h => ub z (Finset.mem_of_mem_erase h))
  have bound (z u : ℂ) (hz : ‖z‖ ≤ 1) (hu : u ∈ U) : ‖z-u‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [unit u hu])
  have diff (S : Finset ℂ) (sub : S ⊆ U) :
      ‖P S b - P S a‖ ≤ 2^S.card * S.card * ‖a-b‖ := by
    induction S using Finset.induction_on with
    | empty => simp [P]
    | @insert u S hu ih =>
      have l := (Finset.subset_insert u S).trans sub
      have p : ‖P S a‖ ≤ 2^S.card := by
        unfold P
        rw [norm_prod,← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i h => bound _ _ (ua a ha) (l h))
      have eq : P (insert u S) b - P (insert u S) a =
          (b-u)*(P S b-P S a) + (b-a)*P S a := by
        unfold P
        rw [Finset.prod_insert hu,Finset.prod_insert hu]
        ring
      rw [eq,Finset.card_insert_of_notMem hu,pow_succ,Nat.cast_add,Nat.cast_one]
      apply le_trans (norm_add_le _ _)
      rw [norm_mul,norm_mul,norm_sub_rev b a]
      have e := mul_le_mul (bound _ _ (ub b hb) (sub (Finset.mem_insert_self _ _))) (ih l)
        (norm_nonneg _) (by norm_num)
      have d := mul_le_mul_of_nonneg_left p (norm_nonneg (a-b))
      linarith [show 0 ≤ 2^S.card * ‖a-b‖ by positivity]
  have z (u) (hu : u ∈ U) : P U u = 0 := Finset.prod_eq_zero hu (by simp)
  have ex : E (P U) = f a * P U a - g b * P U b := by
    have e : (∑ u ∈ A, f u * P U u) = f a * P U a :=
      Finset.sum_eq_single_of_mem a ha fun x h ne => by
        rw [z x (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,h⟩)),mul_zero]
    have t : (∑ u ∈ B, g u * P U u) = g b * P U b :=
      Finset.sum_eq_single_of_mem b hb fun x h ne => by
        rw [z x (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,h⟩)),mul_zero]
    unfold E
    rw [e,t]
  have p : δ^U.card ≤ ‖P U a‖ := by
    unfold P
    rw [norm_prod,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hd.le) sep
  have l : ‖E (P U)‖ ≤ ε * 2^U.card := roots A B f g ε ep U unit small
  apply le_trans (mul_le_mul_of_nonneg_right p (norm_nonneg (f a - g b)))
  rw [← norm_mul,show P U a * (f a - g b) = E (P U) + g b * (P U b - P U a) by rw [ex];ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left (diff U (Finset.Subset.refl _)) (norm_nonneg (g b))]
