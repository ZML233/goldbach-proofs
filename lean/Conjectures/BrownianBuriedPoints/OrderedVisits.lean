import Mathlib
import Conjectures.BrownianBuriedPoints.OrderedVisits.ChainBound

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsExitHarmonic
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.OrderedVisitsChain

theorem Conjectures.BrownianBuriedPoints.OrderedVisits : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let area := (MeasureTheory.volume : MeasureTheory.Measure ℂ)
    let bound (Q : MeasureTheory.Measure ℂ) (B : ℝ) := MeasureTheory.IsProbabilityMeasure Q ∧ 0 < B ∧ Q ≤ ENNReal.ofReal B • area
    let Y (z : ℂ × Ω) (t : ℝ) := z.1 + X z.2 t
    let H := {z : ℂ | 0 < z.im}
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set ℂ, IsCompact S → IsConnected S → ¬S.Subsingleton →
    (∃ γ : ℝ → ℂ, ContinuousOn γ I ∧ γ '' I = S) →
    ∀ x : ℂ, x ∉ S → let V := connectedComponentIn Sᶜ x
    Bornology.IsBounded V → ∀ g : ℂ → ℂ, DifferentiableOn ℂ g H → Set.BijOn g H V →
    ∀ Q : MeasureTheory.Measure ℂ, ∀ B h l : ℝ, bound Q B → 0 < h → 4 ≤ l → ∀ k : ℕ, 1 ≤ k →
    let δ := min (Metric.diam S / 10) (Metric.infDist (g Complex.I) S)
    let d := max 0 (Real.log (Real.sqrt h / δ))
    let cover (z : ℂ × Ω) := ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ∧ ∃ a b : Fin n → ℝ,
    (∀ i, 0 < a i ∧ a i < b i ∧ b i < h ∧ Y z (a i) ∉ V ∧ Y z (b i) ∉ V ∧
    Set.MapsTo (Y z) (Set.Ioo (a i) (b i)) V) ∧ (∀ i j, i < j → b i ≤ a j) ∧
    (∀ u ∈ Set.Icc (-l) 0, ∃ i, u ∈ closure {v : ℝ | ∃ t ∈ Set.Ioo (a i) (b i), ∃ p ∈ H, g p = Y z t ∧ v = Real.log ‖p‖})
    (Q.prod μ).real {z | cover z} ≤ (1+h*B)*Real.exp (-l)*(C*(1+l)^2*(1+l+d))^k) := by
  classical
  dsimp only
  intro P hP hB
  refine ⟨orderedVisitsConst P, orderedVisitsConst_pos P, ?_⟩
  intro S hS_comp hS_conn hS_nsub _ x hx_notS hV_bdd g hg hbij Q B h l ⟨hQ_prob, hB_pos, _⟩ hh hl k hk
  haveI : IsProbabilityMeasure P := hP
  haveI : IsProbabilityMeasure Q := hQ_prob
  set V : Set ℂ := connectedComponentIn Sᶜ x
  set δ : ℝ := min (Metric.diam S / 10) (Metric.infDist (g Complex.I) S)
  set d : ℝ := max 0 (Real.log (Real.sqrt h / δ))
  have hd_nn : 0 ≤ d := le_max_left _ _
  have h1hB : 1 ≤ 1 + h * B := by nlinarith
  have hC_ge : Real.exp 4 ≤ orderedVisitsConst P := orderedVisitsConst_ge_exp4 P
  by_cases hlk : 4 * (k : ℝ) < l
  · have hV_open : IsOpen V := by
      rw [← hbij.image_eq]
      exact holo_isOpen_image isOpen_UHP isOpen_UHP (fun _ hz => hz) hg hbij.injOn
    have hV_sub : V ⊆ Sᶜ := connectedComponentIn_subset Sᶜ x
    have hS_sub : S ⊆ Vᶜ := Set.subset_compl_comm.mp hV_sub
    have hVne : Vᶜ.Nonempty := hS_conn.nonempty.mono hS_sub
    have hdiam_pos : 0 < Metric.diam S := by
      have hnt : S.Nontrivial := Set.not_subsingleton_iff.mp hS_nsub
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hnt
      exact lt_of_lt_of_le (dist_pos.mpr hne) (Metric.dist_le_diam_of_mem hS_comp.isBounded hp₁ hp₂)
    have hI_UHP : Complex.I ∈ UHP := by simp [UHP]
    have hgI_V : g Complex.I ∈ V := hbij.mapsTo hI_UHP
    have hinf_pos : 0 < Metric.infDist (g Complex.I) S :=
      (hS_comp.isClosed.notMem_iff_infDist_pos hS_conn.nonempty).mp (hV_sub hgI_V)
    have hδ_pos : 0 < δ := lt_min (by positivity) hinf_pos
    have hinf_eq : Metric.infDist (g Complex.I) Vᶜ = Metric.infDist (g Complex.I) S :=
      infDist_connectedComponentIn_eq hS_comp.isClosed hS_conn.nonempty hx_notS hgI_V
    have hδ_le : δ ≤ Metric.infDist (g Complex.I) Vᶜ := by
      rw [hinf_eq]; exact min_le_right _ _
    have hmain := ordered_visits_main_bound hB hV_open hVne hg hbij Q hδ_pos hδ_le hh hl hk hlk
    have hmain_nn : 0 ≤ Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
      have := orderedVisitsConst_pos P; positivity
    have hstep : Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k ≤
        (1 + h * B) * Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
      have hmul := mul_le_mul_of_nonneg_right h1hB hmain_nn
      linarith
    exact hmain.trans hstep
  · -- Trivial regime `l ≤ 4 * k`: RHS is already `≥ 1`, while any probability is `≤ 1`!
    push Not at hlk
    have hbase : Real.exp 4 ≤ orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d) := by
      have h1l : 1 ≤ (1 + l) ^ 2 := by nlinarith
      have h1ld : 1 ≤ 1 + l + d := by linarith
      have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
      have hC_pos : 0 < orderedVisitsConst P := orderedVisitsConst_pos P
      have h1 : Real.exp 4 ≤ orderedVisitsConst P * (1 + l) ^ 2 := by nlinarith
      nlinarith
    have hpow : (Real.exp 4) ^ k ≤ (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k :=
      pow_le_pow_left₀ (Real.exp_pos 4).le hbase k
    have hexp_ge1 : 1 ≤ Real.exp (-l) * (Real.exp 4) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hprod_ge1 : 1 ≤ Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k :=
      hexp_ge1.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
    have hrhs_ge1 : 1 ≤ (1 + h * B) * Real.exp (-l) *
        (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
      have : (1 + h * B) * (Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k) =
          (1 + h * B) * Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
        ring
      rw [← this]
      nlinarith
    exact probReal_le_one.trans hrhs_ge1
