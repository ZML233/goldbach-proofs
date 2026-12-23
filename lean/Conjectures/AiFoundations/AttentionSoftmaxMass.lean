import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.AiFoundations.AttentionSoftmaxMass : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ t : ℝ, 0 ≤ t → ∀ i,
    1 / (1 + ((n:ℝ)-1)*Real.exp (-t*g)) ≤
    Real.exp (t*D (Q i) (K i)) / ∑ j, Real.exp (t*D (Q i) (K j))) := by
  intro n d hn _ Q K g
  dsimp only
  intro _ _ gap t ht i
  let u := fun j => t * ∑ l, Q i l * K j l
  let s := Finset.univ.erase i
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : (s.card:ℝ) = n - 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hb : (∑ j ∈ s, Real.exp (u j)) ≤ ∑ _j ∈ s, Real.exp (u i)*Real.exp (-t*g) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := gap i j (Finset.mem_erase.mp hj).1.symm
    dsimp [u]
    linarith [mul_le_mul_of_nonneg_left h ht]
  rw [Finset.sum_const, nsmul_eq_mul, hs] at hb
  have hpos : 0 < 1+((n:ℝ)-1)*Real.exp (-t*g) :=
    by linarith [mul_nonneg (sub_nonneg.mpr hnn) (Real.exp_pos (-t*g)).le]
  have he : 0 < ∑ j, Real.exp (u j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ _⟩
  apply (div_le_div_iff₀ hpos he).mpr
  change 1 * (∑ j, Real.exp (u j)) ≤ Real.exp (u i) * _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  dsimp [s] at hb
  linarith only [hb]
