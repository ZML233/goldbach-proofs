import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpg18mIntegerZero : (by
  classical
  exact
    ∀ (E : Finset ℤ) (r : ℤ → ℕ) (k : ℕ), 0 < k →
    let m := ∑ e ∈ E, (r e : ℝ)
    let s := ∑ e ∈ E, (r e : ℝ)^2
    let a := (k : ℝ)
    a*m ≤ s → s ≤ (a+1)*m →
    let z := (∑ e ∈ E, ((r e : ℝ)-a)*((r e : ℝ)-a-1))/(a*(a+1))
    ((E.filter (fun e => r e = 0)).card : ℝ) ≤ z ∧ 0 ≤ z ∧
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ z+u+v = (E.card : ℝ) ∧
        a*u+(a+1)*v = m ∧ a^2*u+(a+1)^2*v = s) := by
  classical
  intro E r k hk
  dsimp only
  intro hlo hhi
  let a : ℝ := k
  let m : ℝ := ∑ e ∈ E, (r e : ℝ)
  let s : ℝ := ∑ e ∈ E, (r e : ℝ)^2
  let b : ℝ := ∑ e ∈ E, ((r e : ℝ)-a)*((r e : ℝ)-a-1)
  change a*m ≤ s at hlo
  change s ≤ (a+1)*m at hhi
  change _ ≤ b/(a*(a+1)) ∧ 0 ≤ b/(a*(a+1)) ∧ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    b/(a*(a+1))+u+v = (E.card : ℝ) ∧ a*u+(a+1)*v = m ∧ a^2*u+(a+1)^2*v = s
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hk
  have ha1 : 0 < a+1 := by linarith
  have hd : 0 < a*(a+1) := mul_pos ha ha1
  have hpos (e : ℤ) : 0 ≤ ((r e : ℝ)-a)*((r e : ℝ)-a-1) := by
    rcases Nat.lt_or_ge k (r e) with h | h
    · have hh : k+1 ≤ r e := h
      have h' : a+1 ≤ (r e : ℝ) := by dsimp [a]; exact_mod_cast hh
      exact mul_nonneg (by linarith) (by linarith)
    · have h' : (r e : ℝ) ≤ a := by dsimp [a]; exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hbound : ((E.filter (fun e => r e = 0)).card : ℝ) ≤ b/(a*(a+1)) := by
    apply (le_div_iff₀ hd).2
    calc
      _ = ∑ e ∈ E.filter (fun e => r e = 0), ((r e : ℝ)-a)*((r e : ℝ)-a-1) := by
        rw [Finset.sum_congr rfl (g := fun _ => a*(a+1)) (by
          intro e he
          have hx := (Finset.mem_filter.mp he).2
          rw [hx]
          push_cast
          ring)]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hpos i)
  have hb : b = s - (2*a+1)*m + (E.card:ℝ)*(a*(a+1)) := by
    dsimp only [b,m,s]
    rw [Finset.mul_sum]
    calc
      _ = ∑ e ∈ E, (((r e:ℝ)^2 - (2*a+1)*(r e:ℝ)) + a*(a+1)) := by
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  refine ⟨hbound, le_trans (by positivity) hbound, ((a+1)*m-s)/a, (s-a*m)/(a+1),
    div_nonneg (sub_nonneg.mpr hhi) ha.le, div_nonneg (sub_nonneg.mpr hlo) ha1.le, ?_, ?_, ?_⟩
  · rw [hb]
    field_simp [ne_of_gt ha,ne_of_gt ha1]; ring
  · field_simp [ne_of_gt ha,ne_of_gt ha1]; ring
  · field_simp [ne_of_gt ha,ne_of_gt ha1]; ring
