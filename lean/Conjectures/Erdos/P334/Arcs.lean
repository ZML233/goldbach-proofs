import Conjectures.Erdos.P334.Form
import Conjectures.Erdos.P334.PrimeBand
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Assembly

/- Adapted from KcThm26.thm26_of_blocks in
   Conjectures.Goldbach.KcTargetThm26BilinearV2.Assembly.
   We sum over all marks without dividing by Vmass.  The prime interval
   estimate comes from PD334.hypP_of_family. -/

noncomputable section
open Filter Finset KcThm26
open scoped Classical

namespace PD334

private lemma arcsum_decomp {N k M B : ℕ} (lam : ℕ → ℝ) (α β c : ℕ → ℂ)
    (hk : 1 ≤ k)
    (hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc B (2*B), m * n < N) :
    arcsum N M B ((Icc 1 N).filter (InA N k lam)) α β c =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ q ∈ Icc 1 N,
        c q * SY N k lam bump0 (Ioc M (2*M)) (Ioc B (2*B)) α β (2 ^ j) q := by
  refine decomp N k lam (Nat.log 2 N + 1) (Ioc M (2*M)) (Ioc B (2*B)) α β c
    (fun u => ((Icc 1 N).filter (InA N k lam)).filter (fun a => a ∣ u)) ?_ hmn ?_
  · intro u a
    simp only [mem_filter, and_assoc]
  · intro a ha haN hin
    refine ⟨?_, haN.trans (Nat.lt_pow_succ_log_self (by norm_num) N).le⟩
    by_contra h
    have ha1 : a = 1 := by omega
    have hcard := hin.2.1
    rw [ha1, Nat.primeFactors_one, card_empty] at hcard
    omega

private lemma arcs_triangle {Q C₃ C₄ X Y P : ℝ} {Qm : ℂ}
    (h₃ : ‖Qm‖ ≤ C₃ * X * Y * P)
    (h₄ : ‖(Q : ℂ) - Qm‖ ≤ C₄ * X * Y * P) :
    Q ≤ (C₃ + C₄) * X * Y * P := by
  calc
    Q ≤ ‖(Q : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    _ ≤ ‖(Q : ℂ) - Qm‖ + ‖Qm‖ := by simpa using norm_add_le ((Q : ℂ) - Qm) Qm
    _ ≤ C₄ * X * Y * P + C₃ * X * Y * P := add_le_add h₄ h₃
    _ = (C₃ + C₄) * X * Y * P := by ring

private lemma arcs_scale {N k Y : ℕ} {lam : ℕ → ℝ} {I J : Finset ℕ} {α β c : ℕ → ℂ}
    {A C X : ℝ} (hY : 1 ≤ Y) (hX : X ≤ (N : ℝ)) (hC : 0 < C)
    (hL : 0 < Real.log (N : ℝ)) (hmn : ∀ m ∈ I, ∀ n ∈ J, m * n < N)
    (hc : ∀ u, ‖c u‖ ≤ 1)
    (hQ : (AY N k lam Y).Nonempty →
      QY N k lam bump0 I J α β Y ≤ C * X * (Y : ℝ) * Real.log (N : ℝ) ^ (-(2 * (A + 1)))) :
    ‖∑ q ∈ Icc 1 N, c q * SY N k lam bump0 I J α β Y q‖ ≤
      Real.sqrt C * (N : ℝ) * Real.log (N : ℝ) ^ (-(A + 1)) := by
  have hK : 0 ≤ Real.sqrt C * (N : ℝ) * Real.log (N : ℝ) ^ (-(A + 1)) := by positivity
  by_cases hne : (AY N k lam Y).Nonempty
  · have hYpos : (0 : ℝ) < Y := by exact_mod_cast Nat.lt_of_succ_le hY
    have hpow : Real.log (N : ℝ) ^ (-(2 * (A + 1))) =
        (Real.log (N : ℝ) ^ (-(A + 1))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).mp
    refine (cauchy_scale N k lam bump0 I J α β c hc hmn Y hY).trans ?_
    calc
      _ ≤ ((N : ℝ) / Y) * (C * X * Y * Real.log (N : ℝ) ^ (-(2 * (A + 1)))) :=
        mul_le_mul_of_nonneg_left (hQ hne) (by positivity)
      _ = C * X * N * Real.log (N : ℝ) ^ (-(2 * (A + 1))) := by field_simp
      _ ≤ C * N * N * Real.log (N : ℝ) ^ (-(2 * (A + 1))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC.le)
            (Nat.cast_nonneg N)) (by positivity)
      _ = (Real.sqrt C * (N : ℝ) * Real.log (N : ℝ) ^ (-(A + 1))) ^ 2 := by
        rw [hpow, mul_pow, mul_pow, Real.sq_sqrt hC.le]
        ring
  · have hz : ∀ q, SY N k lam bump0 I J α β Y q = 0 :=
      fun q => SY_empty _ _ _ _ _ _ _ _ _ _ hne
    simpa only [hz, mul_zero, sum_const_zero, norm_zero] using hK

private lemma arcs_total {N : ℕ} {A C : ℝ} {f : ℕ → ℂ} (hN : 100 ≤ N)
    (hf : ∀ j : ℕ, ‖f j‖ ≤ Real.sqrt C * (N : ℝ) * Real.log (N : ℝ) ^ (-(A + 1))) :
    ‖∑ j ∈ range (Nat.log 2 N + 1), f j‖ ≤
      3 * Real.sqrt C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
  let L := Real.log (N : ℝ)
  have hL : 3 ≤ L := log_ge_three hN
  have hLpos : 0 < L := by linarith
  have hJ : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have hj : (Nat.log 2 N : ℝ) ≤ 2 * L := natLog_le (by omega)
    push_cast
    linarith
  have hpow : L * L ^ (-(A + 1)) = L ^ (-A) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (-(A + 1)) := by rw [Real.rpow_one]
      _ = L ^ (-A) := by rw [← Real.rpow_add hLpos]; congr 1; ring
  calc
    _ ≤ ∑ j ∈ range (Nat.log 2 N + 1), ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (Nat.log 2 N + 1), Real.sqrt C * (N : ℝ) * L ^ (-(A + 1)) :=
      sum_le_sum fun j _ => hf j
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * (Real.sqrt C * N * L ^ (-(A + 1))) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 3 * L * (Real.sqrt C * N * L ^ (-(A + 1))) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 3 * Real.sqrt C * N * (L * L ^ (-(A + 1))) := by ring
    _ = 3 * Real.sqrt C * N * L ^ (-A) := by rw [hpow]

/-- The unnormalized bilinear sum over all the marks, uniformly in the family,
    the ranges, the coefficients and the bounded test function. -/
theorem arcsum_bound (h33 : Prop33Stmt) (h34 : Prop34Stmt) (A δ : ℝ)
    (hA : 0 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ B₀ : ℝ, 2 ≤ B₀ ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℕ → ℝ,
      Family N k lam B₀ (1 / 4) → ∀ M B : ℕ,
      Ranges N δ (1 / 64) M B M (2*M) B (2*B) → ∀ α β : ℕ → ℂ,
      Coeffs N 1 (3 / 4) M (2*M) B (2*B) α β → CondM N A₀ A₁ M α →
      ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
        ‖arcsum N M B ((Icc 1 N).filter (InA N k lam)) α β c‖ ≤
          C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
  have hE : 0 < 2 * (A + 1) := by positivity
  obtain ⟨A₀, hA₀, k, hk, hmin⟩ := h34 (1 / 4) (3 / 4) (1 / 8) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    1 (2 * (A + 1)) (by norm_num) hE bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  obtain ⟨B₁, hmin'⟩ := hmin k le_rfl
  obtain ⟨A₁, hA₁, hmaj⟩ := h33 (1 / 4) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 (2 * (A + 1)) A₀ (by norm_num) hE hA₀ bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  let B₀ : ℝ := max (max 2 B₁) (max (A₁ + 2) (6 * (A₁ + 4)))
  have hB₂ : 2 ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hBmin : B₁ ≤ B₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hBmaj : A₁ + 2 ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hBP : 6 * (A₁ + 4) ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₃, hC₃, N₃, h₃⟩ := hmaj k hk B₀ hB₂ hBmaj δ (1 / 64)
    hδ hδ' (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, N₄, h₄⟩ := hmin' B₀ hB₂ hBmin δ (1 / 64)
    hδ hδ' (by norm_num) (by norm_num)
  have hP := hypP_of_family A₀ A₁ (1 / 4) B₀ hA₀ hA₁ (by norm_num) hBP
  refine ⟨A₀, A₁, hA₀, hA₁, k, hk, B₀, hB₂, 3 * Real.sqrt (C₃ + C₄), by positivity, ?_⟩
  filter_upwards [hP, eventually_ge_atTop N₃, eventually_ge_atTop N₄,
    eventually_ge_atTop 100] with N hPN hN₃ hN₄ hN
  intro lam hfam M B hr α β hco hd c hc
  let _ : NeZero N := ⟨by omega⟩
  have hL : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) (log_ge_three hN)
  have hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc B (2*B), m * n < N := by
    intro m hm n hn
    have h1 := hr.2.2.2.2.2.2.2.2 m hm n hn
    have hNpos : (0 : ℝ) < N := by positivity
    have h2 : (m : ℝ) * n < N := by linarith only [h1, hNpos]
    exact_mod_cast h2
  have hmajN := h₃ N hN₃ lam hfam M B M (2*M) B (2*B) hr α β hco hd (hPN k lam hk hfam)
  have hminN := h₄ N hN₄ lam hfam M B M (2*M) B (2*B) hr α β hco
  rw [arcsum_decomp lam α β c hk hmn]
  refine arcs_total (A := A) (C := C₃ + C₄) hN ?_
  intro j
  have hY : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  refine arcs_scale hY hr.2.2.2.1 (add_pos hC₃ hC₄) hL hmn hc ?_
  intro hne
  exact arcs_triangle (hmajN _ hY hne) (hminN _ hY hne)

end PD334
