import Conjectures.BrownianBuriedPoints.Clock.Grid
import Conjectures.BrownianBuriedPoints.Clock.Repeat

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

def abundant (μ : Measure Ω) (c : ℝ) (M : ℕ) :=
  ∀ j : ℕ, 1-(dy j)^24 ≤ μ.real (paid 0 ((dy j)^16/32) (c*(dy j)^(2*M)))

variable {P : Measure F} [IsProbabilityMeasure P] {B p c N : ℝ} {M ℓ D : ℕ}

lemma fit (hb : 1 < B) (hd : (1/2:ℝ)^D < (B^ℓ)⁻¹) (j : ℕ) :
    2 * B^(ℓ*j) * ((dy j)^(16+D)/64) ≤ (dy j)^16/32 := by
  have hb₀ : 0 < B := by linarith
  have h₁ : B^ℓ * (1/2:ℝ)^D ≤ 1 := by
    rw [mul_comm]
    rw [← one_div] at hd
    exact ((lt_div_iff₀ (by positivity : 0 < B^ℓ)).mp hd).le
  have h₂ := pow_le_one₀ (by positivity) h₁ (n := j)
  rw [mul_pow,← pow_mul,pow_right_comm _ D j] at h₂
  change B^(ℓ*j) * (dy j)^D ≤ 1 at h₂
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (dy j)^16 by positivity)]

lemma abundance (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hn : ¬∀ᵐ f ∂P.prod P, vacant f) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧ abundant (P.prod P) c M := by
  obtain ⟨B,m,p,hb,hm,hp,hp',hc⟩ := seed hB hn
  have hb₀ : 0 < B := by linarith
  obtain ⟨ℓ,hℓ⟩ := exists_pow_lt_of_lt_one (show 0 < (1/2:ℝ)^24 by positivity)
    (show 1-p < 1 by linarith)
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (show 0 < (B^ℓ)⁻¹ by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  refine ⟨m/64^2,by positivity,16+D,by omega,fun j => ?_⟩
  have h₁ : (1-p)^(ℓ*j) ≤ (dy j)^24 := by
    rw [pow_mul,dy,pow_right_comm _ j 24]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hp') _) hℓ.le _
  have h₂ := centered_trials hB hb hm hp hp' (grow hB.toIsPreBrownianReal hc) (ℓ*j)
    (by unfold dy; positivity) (fit hb hD j)
  rw [show m * ((dy j)^(16+D)/64)^2 = (m/64^2)*(dy j)^(2*(16+D)) by
    rw [mul_comm 2 (16+D),pow_mul]; ring] at h₂
  exact (sub_le_sub_left h₁ _).trans h₂

lemma unit_price {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (N : ℝ) :
    ENNReal.ofReal (2*N^2/r^8) * ENNReal.ofReal (r^24 + 2*(r^16/32)^2/r^8)
      ≤ ENNReal.ofReal (6*N^2 * r^12) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_ofReal (by positivity)]
  calc
    _ = (2+1/256)*N^2*r^16 := by field_simp; ring
    _ ≤ 6*N^2*r^12 := by
      have hp : r^16 ≤ r^12 := pow_le_pow_of_le_one hr.le hr' (by omega)
      gcongr
      norm_num

lemma price_cell (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : abundant (P.prod P) c M) (hN : 0 ≤ N) (e : Option Route)
    (j : ℕ) (i : Cell j) :
    ((P.prod P).prod uni) {p : Ω × ℝ |
      bad p.1 p.2 e (left i) (right i) (dy j) (c * (dy j)^(2*M)) N} ≤
        ENNReal.ofReal (6*N^2 * (dy j)^12) := by
  have hr := dy_pos j
  have hR : (dy j)^16 / 32 ≤ dy j / 32 := by
    gcongr; exact pow_le_of_le_one hr.le (dy_le j) (by norm_num)
  have he := bad_bound hB (left_nonneg i) (cell_lt i) (right_le i) hN
    (by positivity) hR (hc j) e
  rw [cell_len] at he
  exact he.trans (unit_price hr (dy_le j) N)

end
end Conjectures.BrownianBuriedPoints.ClockAux
