import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz64vAlign : (by
  classical
  exact
    ∀ (n p : ℕ) (w : Fin n → ℚ) (f : Fin n → ℕ → ℕ), 0 < p →
      let I := Finset.range p
      (∀ i, 0 ≤ w i) → (∀ i, Set.BijOn (f i) (↑I : Set ℕ) (↑I : Set ℕ)) →
      let z := fun j : ℕ => (p : ℚ)-1-2*(j : ℚ)
      let X := fun j => ∑ i, w i * z (f i j)
      let Y := fun j => (∑ i, w i) * z j
      let C := fun (v : ℕ → ℚ) (t : ℚ) => ∑ j ∈ I, max 0 (v j - t)
      (∀ t, C X t ≤ C Y t) ∧ ((∀ t, C X t = C Y t) ↔
        (∀ i k, 0 < w i → 0 < w k → ∀ j ∈ I, f i j = f k j))) := by
  classical

  intro n p w f _ I hw hf z X Y C
  let W := ∑ i, w i
  have wp : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  let A := fun j t => ∑ i, w i*max 0 (Y (f i j)-t)
  have non (t j i) : 0 ≤ w i*max 0 (Y (f i j)-t) := mul_nonneg (hw i) (le_max_left _ _)
  have lin (t j) : (∑ i, w i*(Y (f i j)-t)) = W*(X j-t) := by
    unfold X Y W
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mul_left_comm (w _) (∑ i, w i),← Finset.mul_sum]
  have row (t j) : W*max 0 (X j-t) ≤ A j t := by
    rw [mul_max_of_nonneg _ _ wp,mul_zero,← lin]
    exact max_le (Finset.sum_nonneg (fun i _ => non t j i))
      (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i)))
  have col (t) : (∑ j ∈ I, A j t) = W*C Y t := by
    unfold A
    rw [Finset.sum_comm]
    unfold W
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_bij (fun j _ => f i j) (fun j hj => (hf i).1 hj)
      (fun _ ha _ hb h => (hf i).2.1 ha hb h) (fun _ h => by obtain ⟨u,hu,v⟩ := (hf i).2.2 h;exact ⟨u,hu,v⟩) (fun _ _ => rfl)
  rcases wp.eq_or_lt with e|pos
  · have zero (i) : w i = 0 := le_antisymm ((Finset.single_le_sum (f := w) (fun j _ => hw j)
      (Finset.mem_univ i)).trans e.ge) (hw i)
    simp [X,Y,zero]
  constructor
  · intro t
    apply le_of_mul_le_mul_left _ pos
    rw [← col]
    unfold C
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => row t j)
  constructor
  · intro eq i k hi hk j hj
    have t : (∑ l ∈ I, (A l (X j)-W*max 0 (X l-X j))) = 0 := by
      rw [Finset.sum_sub_distrib,col,← Finset.mul_sum,← eq]
      exact sub_self _
    have u := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sub_nonneg.mpr (row (X j) l))).mp t j hj
    simp only [sub_self,max_self,mul_zero,sub_zero] at u
    have v := lin (X j) j
    rw [sub_self,mul_zero] at v
    have m (r) (_ : r ∈ Finset.univ) : 0 ≤ w r*max 0 (Y (f r j)-X j)-w r*(Y (f r j)-X j) :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (hw r))
    have a := (Finset.sum_eq_zero_iff_of_nonneg m).mp (by rw [Finset.sum_sub_distrib,v,sub_zero];exact u)
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => non (X j) j r)).mp u
    have c (r) (pr : 0 < w r) : Y (f r j) = X j := by
      have l := a r (Finset.mem_univ _)
      rw [b r (Finset.mem_univ _),zero_sub,neg_eq_zero] at l
      exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left pr.ne')
    have d := mul_left_cancel₀ pos.ne' (show W*z (f i j) = W*z (f k j) from (c i hi).trans (c k hk).symm)
    unfold z at d
    exact_mod_cast (show (f i j:ℚ) = f k j by linarith)
  intro eq t
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    exact pos.not_ge (Finset.sum_nonpos fun j _ => h j)
  have b (j) (hj : j ∈ I) : X j = Y (f i j) := by
    unfold X Y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rcases (hw k).eq_or_lt with l|l
    · rw [← l,zero_mul,zero_mul]
    rw [eq k i l hi j hj]
  unfold C
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun v => max 0 (v-t)) (b j hj))]
  exact Finset.sum_bij (fun j _ => f i j) (fun j hj => (hf i).1 hj)
    (fun _ ha _ hb h => (hf i).2.1 ha hb h) (fun _ h => by obtain ⟨u,hu,v⟩ := (hf i).2.2 h;exact ⟨u,hu,v⟩) (fun _ _ => rfl)
