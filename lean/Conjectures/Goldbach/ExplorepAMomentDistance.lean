import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExplorepAMomentDistance : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let M := fun k : ℕ => ∑ m ∈ A, (x m)^k
    ∀ (d : ℕ) (c : Fin d → ℝ) (e : ℝ), 0 ≤ e → (∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → (∑ i, c i * t^i.val) ≤ 0) → e*(∑ i, |c i|) < ∑ i, c i * M i.val → B.Nonempty ∧ ∀ (s : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ s, 0 ≤ t ∧ t ≤ 1/2 ∧ 0 ≤ w t) → ∃ i : Fin d, e < |M i.val - ∑ t ∈ s, w t * t^i.val|) := by
  classical
  intro N hN _heven A x B M d c e he hP hgt
  have hsum_swap : ∑ i : Fin d, c i * M i.val = ∑ m ∈ A, ∑ i : Fin d, c i * (x m)^i.val := by
    dsimp only [M]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hnonneg_err : 0 ≤ e * ∑ i : Fin d, |c i| :=
    mul_nonneg he (Finset.sum_nonneg fun i _ => abs_nonneg (c i))
  have hpos_sum : 0 < ∑ m ∈ A, ∑ i : Fin d, c i * (x m)^i.val := by
    linarith [hsum_swap, hnonneg_err, hgt]
  constructor
  · by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hle : ∑ m ∈ A, ∑ i : Fin d, c i * (x m)^i.val ≤ 0 := by
      refine Finset.sum_nonpos fun m hm => ?_
      have hnp : ¬ m.Prime := by
        intro hp
        have hmem : m ∈ B := Finset.mem_filter.mpr ⟨hm, hp⟩
        rw [hB] at hmem
        simp at hmem
      have hmA := (Finset.mem_filter.mp hm).2
      have h4m : N ≤ 4 * m := hmA.1
      have hm2 : 2 ≤ m := by omega
      have hfact : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a * b := hmA.2.2.2.2.resolve_left hnp
      rcases hfact with ⟨a, b, ha, hb, hab⟩
      have hmin_a : m.minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le (hab ▸ dvd_mul_right a b)
      have hmin_b : m.minFac ≤ b := Nat.minFac_le_of_dvd hb.two_le (hab ▸ dvd_mul_left b a)
      have hsq : m.minFac ^ 2 ≤ m :=
        calc m.minFac ^ 2 = m.minFac * m.minFac := sq _
          _ ≤ a * b := Nat.mul_le_mul hmin_a hmin_b
          _ = m := hab.symm
      have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hlog_min_pos : 0 < Real.log (m.minFac : ℝ) :=
        Real.log_pos (by exact_mod_cast hmin_prime.one_lt)
      have hlog_m_pos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hx0 : 0 ≤ x m := le_of_lt (div_pos hlog_min_pos hlog_m_pos)
      have hx_half : x m ≤ 1 / 2 := by
        dsimp only [x]
        rw [div_le_iff₀ hlog_m_pos]
        have hsqR : ((m.minFac : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hsq
        have hlog_sq : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (pow_pos (by exact_mod_cast hmin_prime.pos) 2) hsqR
        rw [Real.log_pow] at hlog_sq
        push_cast at hlog_sq
        linarith [hlog_sq]
      exact hP (x m) hx0 hx_half
    linarith [hpos_sum, hle]
  · intro s w hw
    by_contra hall
    push Not at hall
    let S := fun k : ℕ => ∑ t ∈ s, w t * t ^ k
    have h1 : ∑ i : Fin d, c i * (M i.val - S i.val) ≤ e * ∑ i : Fin d, |c i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        c i * (M i.val - S i.val) ≤ |c i * (M i.val - S i.val)| := le_abs_self _
        _ = |c i| * |M i.val - S i.val| := abs_mul _ _
        _ ≤ |c i| * e := mul_le_mul_of_nonneg_left (hall i) (abs_nonneg _)
        _ = e * |c i| := mul_comm _ _
    have h2 : ∑ i : Fin d, c i * S i.val ≤ 0 := by
      calc
        ∑ i : Fin d, c i * S i.val
            = ∑ i : Fin d, ∑ t ∈ s, c i * (w t * t ^ i.val) := by
              dsimp only [S]
              simp_rw [Finset.mul_sum]
        _ = ∑ t ∈ s, ∑ i : Fin d, c i * (w t * t ^ i.val) := Finset.sum_comm
        _ = ∑ t ∈ s, w t * ∑ i : Fin d, c i * t ^ i.val := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ ≤ 0 := Finset.sum_nonpos fun t ht =>
              mul_nonpos_of_nonneg_of_nonpos (hw t ht).2.2 (hP t (hw t ht).1 (hw t ht).2.1)
    have hsplit : ∑ i : Fin d, c i * M i.val =
        (∑ i : Fin d, c i * (M i.val - S i.val)) + ∑ i : Fin d, c i * S i.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith [hgt, h1, h2, hsplit]
