import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma cos_le_zero_iff_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.cos x ≤ 0 ↔ Real.pi / 2 ≤ x := by
  have hanti := Real.strictAntiOn_cos
  have hx : x ∈ Set.Icc 0 Real.pi := ⟨hx0, hxpi⟩
  have hmid : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro hle
    by_contra hlt
    have hlt' : x < Real.pi / 2 := lt_of_not_ge hlt
    have h1 : Real.cos (Real.pi / 2) < Real.cos x := hanti hx hmid hlt'
    rw [Real.cos_pi_div_two] at h1
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have h1 : Real.cos x < Real.cos (Real.pi / 2) := hanti hmid hx hlt
      rw [Real.cos_pi_div_two] at h1
      linarith
    · rw [Real.cos_pi_div_two]

private lemma cos_eq_zero_iff_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.cos x = 0 ↔ x = Real.pi / 2 := by
  have hanti := Real.strictAntiOn_cos
  have hx : x ∈ Set.Icc 0 Real.pi := ⟨hx0, hxpi⟩
  have hmid : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro heq
    rcases lt_trichotomy x (Real.pi / 2) with hlt | hEq | hgt
    · have h1 := hanti hx hmid hlt
      rw [Real.cos_pi_div_two] at h1
      linarith
    · exact hEq
    · have h1 := hanti hmid hx hgt
      rw [Real.cos_pi_div_two] at h1
      linarith
  · rintro rfl
    exact Real.cos_pi_div_two

private lemma ratio_balanced_iff {q r N : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) (hrN : r < N) :
    let x : ℝ := Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))
    (r ^ 2 ≤ N * q ^ 2 ↔ 1 ≤ 1 - Real.cos x) ∧ (1 - Real.cos x = 1 ↔ r ^ 2 = N * q ^ 2) := by
  intro x
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hrq : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hrN' : (r : ℝ) < (N : ℝ) := by exact_mod_cast hrN
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog_qr : Real.log (q : ℝ) ≤ Real.log (r : ℝ) := Real.log_le_log hq0 hrq
  have hlog_rN : Real.log (r : ℝ) < Real.log (N : ℝ) := Real.log_lt_log hr0 hrN'
  have habs : |Real.log (r : ℝ) - Real.log (q : ℝ)| = Real.log (r : ℝ) - Real.log (q : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr hlog_qr)
  set d : ℝ := (Real.log (r : ℝ) - Real.log (q : ℝ)) / Real.log (N : ℝ)
  have hx_eq : x = Real.pi * (1 - d) := by
    simp only [x, d, habs]
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hlog_qr) (le_of_lt hlogN_pos)
  have hd1 : d ≤ 1 := by
    rw [div_le_one hlogN_pos]
    linarith
  have hx0 : 0 ≤ x := by
    rw [hx_eq]
    exact mul_nonneg (le_of_lt Real.pi_pos) (by linarith)
  have hxpi : x ≤ Real.pi := by
    rw [hx_eq]
    nlinarith [Real.pi_pos, hd0]
  have hpi_le : Real.pi / 2 ≤ x ↔ d ≤ 1 / 2 := by
    rw [hx_eq]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]
  have hpi_eq : x = Real.pi / 2 ↔ d = 1 / 2 := by
    rw [hx_eq]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]
  have hd_le : d ≤ 1 / 2 ↔ 2 * Real.log (r : ℝ) ≤ Real.log (N : ℝ) + 2 * Real.log (q : ℝ) := by
    dsimp only [d]
    rw [div_le_iff₀ hlogN_pos]
    constructor <;> intro h <;> linarith
  have hd_eq : d = 1 / 2 ↔ 2 * Real.log (r : ℝ) = Real.log (N : ℝ) + 2 * Real.log (q : ℝ) := by
    dsimp only [d]
    rw [div_eq_iff (ne_of_gt hlogN_pos)]
    constructor <;> intro h <;> linarith
  have hlog_lhs : Real.log ((r ^ 2 : ℕ) : ℝ) = 2 * Real.log (r : ℝ) := by
    push_cast
    rw [Real.log_pow]
    norm_num
  have hlog_rhs : Real.log ((N * q ^ 2 : ℕ) : ℝ) = Real.log (N : ℝ) + 2 * Real.log (q : ℝ) := by
    push_cast
    rw [Real.log_mul (ne_of_gt hN0) (pow_ne_zero 2 (ne_of_gt hq0)), Real.log_pow]
    norm_num
  have hpos_lhs : (0 : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  have hpos_rhs : (0 : ℝ) < ((N * q ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  have hlog_le_iff :
      2 * Real.log (r : ℝ) ≤ Real.log (N : ℝ) + 2 * Real.log (q : ℝ) ↔ r ^ 2 ≤ N * q ^ 2 := by
    rw [← hlog_lhs, ← hlog_rhs, Real.log_le_log_iff hpos_lhs hpos_rhs]
    exact Nat.cast_le
  have hlog_eq_iff :
      2 * Real.log (r : ℝ) = Real.log (N : ℝ) + 2 * Real.log (q : ℝ) ↔ r ^ 2 = N * q ^ 2 := by
    rw [← hlog_lhs, ← hlog_rhs]
    constructor
    · intro h
      have hcast : ((r ^ 2 : ℕ) : ℝ) = ((N * q ^ 2 : ℕ) : ℝ) :=
        Real.log_injOn_pos hpos_lhs hpos_rhs h
      exact Nat.cast_injective hcast
    · intro h
      rw [h]
  constructor
  · have h1 : 1 ≤ 1 - Real.cos x ↔ Real.cos x ≤ 0 := by constructor <;> intro h <;> linarith
    rw [h1, cos_le_zero_iff_of_mem_Icc hx0 hxpi, hpi_le, hd_le, hlog_le_iff]
  · have h2 : 1 - Real.cos x = 1 ↔ Real.cos x = 0 := by constructor <;> intro h <;> linarith
    rw [h2, cos_eq_zero_iff_of_mem_Icc hx0 hxpi, hpi_eq, hd_eq, hlog_eq_iff]

theorem Conjectures.Goldbach.ExplorepBRatioBalancedThreshold : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let B := S.filter (fun a => a.2^2 ≤ N * a.1^2)
    ∀ a ∈ S, (a ∈ B ↔ 1 ≤ y a) ∧ (y a = 1 ↔ a.2^2 = N * a.1^2)) := by
  intro N hN _hEven S x y B a ha
  have ha' := ha
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha'
  rcases ha' with ⟨⟨_hqN, hrN⟩, hqPrime, _hrPrime, hqr, _hmul, _hsubPrime⟩
  have hmain := ratio_balanced_iff hqPrime.two_le hqr hrN
  dsimp only at hmain
  have hB : a ∈ B ↔ a.2 ^ 2 ≤ N * a.1 ^ 2 := by
    simp only [B, Finset.mem_filter, ha, true_and]
  rw [hB]
  exact hmain
