import Mathlib
import Conjectures.BrownianBuriedPoints.Avoidance.HarmonicCarleman
import Conjectures.BrownianBuriedPoints.Avoidance.MeasureReduce
import Conjectures.BrownianBuriedPoints.Avoidance.BrownianMarkov

theorem Conjectures.BrownianBuriedPoints.Avoidance : (by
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
    ∀ P : MeasureTheory.Measure F, ∀ [hP : MeasureTheory.IsProbabilityMeasure P],
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ c : ℂ, ∀ r R : ℝ, 0 < r → r < R → 10 ≤ Real.log (R/r) →
    ∀ J : Set (Set ℂ), J.Countable → (∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V) →
    (∀ U ∈ J, IsCompact U ∧ IsConnected U ∧ (∀ x ∈ U, r ≤ dist x c ∧ dist x c ≤ R) ∧
    (U ∩ Metric.sphere c r).Nonempty ∧ (U ∩ Metric.sphere c R).Nonempty) →
    ∀ a : Fin k → ℂ, (∀ i, dist (a i) c < r) →
    let Y (f : Fin k → Ω) (i : Fin k) (t : ℝ) := a i + X (f i) t
    let τ (f : Fin k → Ω) (i : Fin k) := sInf {t : ℝ | 0 ≤ t ∧ dist (Y f i t) c = R}
    let ν := MeasureTheory.Measure.pi (fun _ : Fin k => μ)
    ν.real {f | ∃ U ∈ J, ∀ i, Disjoint U (Y f i '' Set.Icc 0 (τ f i))} ≤
    C * (1+Real.log (R/r))^(k+1) * Real.exp (-(k:ℝ)*Real.log (R/r)/2)) := by
  dsimp only
  intro P hP hB k hk
  let F := ContinuousMap NNReal ℝ
  let Ω := F × F
  let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
  have hgood : ∀ (z : ℂ) (R : ℝ), ‖z‖ < R →
      ∀ᵐ f ∂(P.prod P), X f 0 = 0 ∧ ∃ T : ℝ, 0 ≤ T ∧ ‖z + X f T‖ = R := by
    intro z R hR
    have h0_1 : ∀ᵐ f ∂(P.prod P), f.1 0 = 0 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hB.eval_zero_ae_eq_zero
    have h0_2 : ∀ᵐ f ∂(P.prod P), f.2 0 = 0 :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hB.eval_zero_ae_eq_zero
    have hX0 : ∀ᵐ f ∂(P.prod P), X f 0 = 0 := by
      filter_upwards [h0_1, h0_2] with f h1 h2
      have h1' : f.1 0 = 0 := h1
      have h2' : f.2 0 = 0 := h2
      simp [X, h1', h2']
    have hhit := Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.ae_hits_sphere hB z hR
    exact hX0.and hhit
  have hstrip : ∀ (l : ℝ), 10 ≤ l → ∀ (z : ℂ), ‖z‖ < 1 →
      ∀ (W : Set (ℝ × ℝ)) (M : ℝ), 1 ≤ M → IsOpen W →
        W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M →
        (∀ x ∈ Set.Ioo (0 : ℝ) l,
          MeasureTheory.volume {y : ℝ | (x, y) ∈ W} ≤ ENNReal.ofReal (4 * Real.pi)) →
        (∫ x in (0 : ℝ)..l, (MeasureTheory.volume {y : ℝ | (x, y) ∈ W}).toReal ≤
          2 * Real.pi * l + 1) →
        (∀ x ∈ Set.Ioo (0 : ℝ) l, ∀ y : ℝ,
          ∃ q₁ q₂ : ℤ, ∀ q : ℤ, (x, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂) →
        (P.prod P) (Conjectures.BrownianBuriedPoints.AvoidanceMeasureReduce.SingleCrossInStrip z l W) ≤
          ENNReal.ofReal (200000 * l * Real.exp (-l / 2)) := by
    intro l hl z hz W M hM hW_open hW_sub hW_slice hW_int hW_lifts
    have hreal : (P.prod P).real
        (Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.SingleCrossInStrip z l W) ≤
        2 * l * (100000 * Real.exp (-l / 2)) := by
      refine Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.single_bm_cross_in_strip_bound
        hB hl hM (by positivity) hz hW_open hW_sub (hW_lifts 1 ⟨by norm_num, by linarith⟩) ?_
      intro h hh S U hU_sub_W _hU_cl y₀ hy₀
      have hU_open : IsOpen U := isOpen_interior.inter (isOpen_Ioo.prod isOpen_univ)
      obtain ⟨hu_bd, hu_c2_harm⟩ :=
        Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.stripExitProb_contDiff_harmonic
          hB hh hl S
      have hu_vanish : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
          ∀ p ∈ U, p.1 ≤ l - 1 → Metric.infDist p Uᶜ < η →
            Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.stripExitProb
              (P.prod P) U l p ≤ δ :=
        fun δ hδ =>
          Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.stripExitProb_vanish_bdry
            hB hh hl S hδ
      exact Conjectures.BrownianBuriedPoints.AvoidanceCarleman.carleman_harmonic_exit_bound
        hl hM hW_open hW_sub hU_open hU_sub_W hW_slice hW_int hu_bd
        (fun p hp => (hu_c2_harm p hp).1) (fun p hp => (hu_c2_harm p hp).2) hu_vanish hy₀
    have hset_eq :
        Conjectures.BrownianBuriedPoints.AvoidanceMeasureReduce.SingleCrossInStrip z l W =
        Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.SingleCrossInStrip z l W := rfl
    rw [hset_eq]
    have hne : (P.prod P)
        (Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov.SingleCrossInStrip z l W) ≠ ⊤ :=
      MeasureTheory.measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    change (P.prod P).real _ ≤ _
    linarith
  exact Conjectures.BrownianBuriedPoints.AvoidanceMeasureReduce.avoidance_of_single_strip_bound
    hB hgood (K₀ := 200000) (by norm_num) hstrip k hk
