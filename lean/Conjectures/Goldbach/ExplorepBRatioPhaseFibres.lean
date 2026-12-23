import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

private lemma phase_mem_Icc {N q r : ℕ} (hN : 4 ≤ N) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hmul : q * r < N) :
    Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ)) ∈
      Set.Icc 0 Real.pi := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have := hq.two_le
    exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast hqr)
  have hr_lt_N : r < N := by
    have hr_pos_nat : 0 < r := hr.pos
    calc r < 2 * r := by omega
    _ ≤ q * r := Nat.mul_le_mul_right r hq.two_le
    _ < N := hmul
  have hlogr_lt : Real.log (r : ℝ) < Real.log (N : ℝ) :=
    Real.log_lt_log hr_pos (by exact_mod_cast hr_lt_N)
  have habs : |Real.log (r : ℝ) - Real.log (q : ℝ)| = Real.log (r : ℝ) - Real.log (q : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr hlog_le)
  rw [habs]
  have hdiv_nonneg : 0 ≤ (Real.log (r : ℝ) - Real.log (q : ℝ)) / Real.log (N : ℝ) :=
    div_nonneg (by linarith) hlogN_pos.le
  have hdiv_le_one : (Real.log (r : ℝ) - Real.log (q : ℝ)) / Real.log (N : ℝ) ≤ 1 :=
    (div_le_one hlogN_pos).2 (by linarith)
  constructor
  · exact mul_nonneg Real.pi_pos.le (by linarith)
  · exact mul_le_of_le_one_right Real.pi_pos.le (by linarith)

private lemma prime_cross_mul {q1 r1 q2 r2 : ℕ}
    (hq1 : q1.Prime) (hr1 : r1.Prime) (hq2 : q2.Prime)
    (hcross : r1 * q2 = r2 * q1) :
    (q1, r1) = (q2, r2) ∨ (q1 = r1 ∧ q2 = r2) := by
  have hdvd : q1 ∣ r1 * q2 := ⟨r2, by linarith⟩
  rcases hq1.dvd_mul.mp hdvd with h1 | h2
  · right
    have heq1 : q1 = r1 := (Nat.prime_dvd_prime_iff_eq hq1 hr1).mp h1
    have heq2 : q2 = r2 := by
      have hmul : q1 * q2 = q1 * r2 := by
        calc q1 * q2 = r1 * q2 := by rw [heq1]
        _ = r2 * q1 := hcross
        _ = q1 * r2 := Nat.mul_comm r2 q1
      exact Nat.eq_of_mul_eq_mul_left hq1.pos hmul
    exact ⟨heq1, heq2⟩
  · left
    have heq1 : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h2
    have heq2 : r1 = r2 := by
      have hmul : r1 * q1 = r2 * q1 := by
        calc r1 * q1 = r1 * q2 := by rw [heq1]
        _ = r2 * q1 := hcross
      exact Nat.eq_of_mul_eq_mul_right hq1.pos hmul
    exact Prod.ext heq1 heq2

theorem Conjectures.Goldbach.ExplorepBRatioPhaseFibres : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    ∀ a ∈ S, ∀ b ∈ S, (y a = y b ↔ a = b ∨ (a.1 = a.2 ∧ b.1 = b.2))) := by
  intro N hN _ S x y a ha b hb
  rcases a with ⟨q1, r1⟩
  rcases b with ⟨q2, r2⟩
  simp only [S, Finset.mem_filter] at ha hb
  rcases ha.2 with ⟨hq1, hr1, hle1, hmul1, _⟩
  rcases hb.2 with ⟨hq2, hr2, hle2, hmul2, _⟩
  constructor
  · intro hy
    have hcos : Real.cos (x (q1, r1)) = Real.cos (x (q2, r2)) := by
      dsimp only [y] at hy
      linarith
    have hx1 : x (q1, r1) ∈ Set.Icc 0 Real.pi := phase_mem_Icc hN hq1 hr1 hle1 hmul1
    have hx2 : x (q2, r2) ∈ Set.Icc 0 Real.pi := phase_mem_Icc hN hq2 hr2 hle2 hmul2
    have hx : x (q1, r1) = x (q2, r2) := Real.injOn_cos hx1 hx2 hcos
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlogN : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
    have habs_eq : |Real.log (r1 : ℝ) - Real.log (q1 : ℝ)| =
        |Real.log (r2 : ℝ) - Real.log (q2 : ℝ)| := by
      dsimp only [x] at hx
      have h1 : 1 - |Real.log (r1 : ℝ) - Real.log (q1 : ℝ)| / Real.log (N : ℝ) =
          1 - |Real.log (r2 : ℝ) - Real.log (q2 : ℝ)| / Real.log (N : ℝ) :=
        mul_left_cancel₀ hpi hx
      have h2 : |Real.log (r1 : ℝ) - Real.log (q1 : ℝ)| / Real.log (N : ℝ) =
          |Real.log (r2 : ℝ) - Real.log (q2 : ℝ)| / Real.log (N : ℝ) := by linarith
      have h3 := congrArg (· * Real.log (N : ℝ)) h2
      rwa [div_mul_cancel₀ _ hlogN, div_mul_cancel₀ _ hlogN] at h3
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1.pos
    have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast hr1.pos
    have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2.pos
    have hr2_pos : (0 : ℝ) < (r2 : ℝ) := by exact_mod_cast hr2.pos
    have hle1_log : Real.log (q1 : ℝ) ≤ Real.log (r1 : ℝ) :=
      Real.log_le_log hq1_pos (by exact_mod_cast hle1)
    have hle2_log : Real.log (q2 : ℝ) ≤ Real.log (r2 : ℝ) :=
      Real.log_le_log hq2_pos (by exact_mod_cast hle2)
    rw [abs_of_nonneg (sub_nonneg.mpr hle1_log), abs_of_nonneg (sub_nonneg.mpr hle2_log)] at habs_eq
    have hlog_sum : Real.log (r1 : ℝ) + Real.log (q2 : ℝ) =
        Real.log (r2 : ℝ) + Real.log (q1 : ℝ) := by linarith
    have hexp := congrArg Real.exp hlog_sum
    rw [Real.exp_add, Real.exp_add,
        Real.exp_log hr1_pos, Real.exp_log hq2_pos,
        Real.exp_log hr2_pos, Real.exp_log hq1_pos] at hexp
    have hcross : r1 * q2 = r2 * q1 := by exact_mod_cast hexp
    exact prime_cross_mul hq1 hr1 hq2 hcross
  · rintro (heq | ⟨heq1, heq2⟩)
    · rw [heq]
    · dsimp only [y, x] at heq1 heq2 ⊢
      rw [heq1, heq2]
      simp
