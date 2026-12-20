import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.Avoidance.HarmonicMVP
import Conjectures.BrownianBuriedPoints.Avoidance.RotationalTube
import Conjectures.BrownianBuriedPoints.Avoidance.ExitHarmonic
import Conjectures.BrownianBuriedPoints.Avoidance.AnnulusExit

namespace Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Target definitions and Theorem 1 (`ae_hits_sphere`) -/

abbrev E : ℝ × ℝ → ℂ :=
  AvoidanceHarmonicMVP.E

def gridCell (h : ℝ) (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((c.1 : ℝ) * h) (((c.1 : ℝ) + 1) * h) ×ˢ
  Set.Icc ((c.2 : ℝ) * h) (((c.2 : ℝ) + 1) * h)

def gridDomain (h : ℝ) (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  interior (⋃ c ∈ S,
    Set.Icc ((c.1 : ℝ) * h) (((c.1 : ℝ) + 1) * h) ×ˢ
    Set.Icc ((c.2 : ℝ) * h) (((c.2 : ℝ) + 1) * h))

def StripHitEvent (U : Set (ℝ × ℝ)) (l : ℝ) (p₀ : ℝ × ℝ) : Set Ω :=
  {f : Ω | ∃ T : ℝ, 0 < T ∧ ∃ Z : ℝ → ℝ × ℝ,
    ContinuousOn Z (Set.Icc 0 T) ∧ Z 0 = p₀ ∧
    (∀ t ∈ Set.Icc 0 T, E (Z t) = E p₀ + X f t) ∧
    (∀ t ∈ Set.Ico 0 T, Z t ∈ U) ∧ (Z T).1 = l - 1 / 2}

noncomputable def stripExitProb (μ : Measure Ω) (U : Set (ℝ × ℝ)) (l : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  μ.real (StripHitEvent U l p₀)

/-- Theorem 1: Almost surely, planar Brownian motion started at `a` (`‖a‖ < R`) hits `sphere 0 R`. -/
theorem ae_hits_sphere {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (a : ℂ) {R : ℝ} (hR : ‖a‖ < R) :
    ∀ᵐ f ∂(P.prod P), ∃ t : ℝ, 0 ≤ t ∧ ‖a + X f t‖ = R :=
  AvoidanceRotationalTube.ae_hits_sphere hB a hR

/-! ### Joint measurability and locality of `StripHitEventFrom` -/

/-- Local-chart version of `StripHitEvent` parametrized by `z ∈ Metric.ball (E p_ref) R_ref`,
automatically handling `X f 0 ≠ 0` so locality holds identically for all `f : Ω`. -/
def StripHitEventFrom (U : Set (ℝ × ℝ)) (l : ℝ) (p_ref : ℝ × ℝ) (R_ref : ℝ) (z : ℂ) : Set Ω :=
  {f : Ω | dist (z + X f 0) (E p_ref) < R_ref ∧
    ∃ T : ℝ, 0 < T ∧ ∃ Z : ℝ → ℝ × ℝ,
      ContinuousOn Z (Set.Icc 0 T) ∧ Z 0 = invE p_ref (z + X f 0) ∧
      (∀ t ∈ Set.Icc 0 T, E (Z t) = z + X f t) ∧
      (∀ t ∈ Set.Ico 0 T, Z t ∈ U) ∧ (Z T).1 = l - 1 / 2}

private lemma measurable_invE_comp {α : Type*} [MeasurableSpace α]
    {p : α → ℝ × ℝ} {w : α → ℂ} (hp : Measurable p) (hw : Measurable w) :
    Measurable (fun a => invE (p a) (w a)) := by
  have hE : Measurable (fun a => AvoidanceHarmonicMVP.E (p a)) :=
    continuous_E.measurable.comp hp
  have hlog : Measurable (fun a => Complex.log (w a / AvoidanceHarmonicMVP.E (p a))) :=
    Complex.measurable_log.comp (hw.div hE)
  exact ((measurable_fst.comp hp).add (Complex.measurable_re.comp hlog)).prodMk
    ((measurable_snd.comp hp).add (Complex.measurable_im.comp hlog))

private def iterLiftZ (N : ℕ) (q : ℚ) (p_ref : ℝ × ℝ) (z : ℂ) (f : Ω) : ℕ → ℝ × ℝ
  | 0 => invE p_ref (z + X f 0)
  | j + 1 => invE (iterLiftZ N q p_ref z f j)
      (z + X f (((j + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ)))

private lemma measurable_iterLiftZ (N : ℕ) (q : ℚ) (p_ref : ℝ × ℝ) (j : ℕ) :
    Measurable (fun pf : ℂ × Ω => iterLiftZ N q p_ref pf.1 pf.2 j) := by
  induction j with
  | zero =>
    exact (measurable_invE p_ref).comp (measurable_fst.add ((measurable_X_eval 0).comp measurable_snd))
  | succ j ih =>
    have hw : Measurable (fun pf : ℂ × Ω =>
        pf.1 + X pf.2 (((j + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ))) :=
      measurable_fst.add ((measurable_X_eval _).comp measurable_snd)
    exact measurable_invE_comp ih hw

private def GoodStepZ (U : Set (ℝ × ℝ)) (p_ref : ℝ × ℝ) (z : ℂ) (f : Ω) (q : ℚ) (N k : ℕ) : Prop :=
  ∀ j : Fin N, ∀ r : ℚ,
    ((j.val : ℝ) * (q : ℝ) / (N : ℝ) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ)) →
    ‖X f (r : ℝ) - X f ((j.val : ℝ) * (q : ℝ) / (N : ℝ))‖ ≤ 1 / 4 ∧
    1 / ((k : ℝ) + 1) ≤ Metric.infDist (invE (iterLiftZ N q p_ref z f j.val) (z + X f (r : ℝ))) Uᶜ

private lemma lift_of_goodStepZ {U : Set (ℝ × ℝ)} {l : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    {p_ref : ℝ × ℝ} {R_ref : ℝ} (hR_le : R_ref ≤ Real.exp p_ref.1 / 2)
    {z : ℂ} {f : Ω} (hz0 : dist (z + X f 0) (E p_ref) < R_ref)
    {q : ℚ} (hq0 : (0 : ℝ) < (q : ℝ)) {N k : ℕ} (hN : 1 ≤ N)
    (hgood : GoodStepZ U p_ref z f q N k) :
    ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc 0 (q : ℝ)) ∧
      Z 0 = invE p_ref (z + X f 0) ∧
      Z (q : ℝ) = iterLiftZ N q p_ref z f N ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), E (Z t) = z + X f t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), Z t ∈ U) := by
  have hUc_ne : Uᶜ.Nonempty := ⟨(0, 0), fun h => by linarith [(hU_sub h).1.1]⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let tpt : ℕ → ℝ := fun j => (j : ℝ) * (q : ℝ) / (N : ℝ)
  have htpt_lt : ∀ j : ℕ, tpt j < tpt (j + 1) := fun j => by
    dsimp only [tpt]; gcongr; exact_mod_cast Nat.lt_succ_self j
  -- By induction on `j ≤ N`, build a continuous lift on `[0, tpt j]` ending at `iterLiftZ ... j`
  suffices hrec : ∀ j : ℕ, j ≤ N →
      ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc 0 (tpt j)) ∧
        Z 0 = invE p_ref (z + X f 0) ∧
        Z (tpt j) = iterLiftZ N q p_ref z f j ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (tpt j), E (Z t) = z + X f t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (tpt j), Z t ∈ U) by
    obtain ⟨Z, hZc, hZ0, hZN, hZE, hZU⟩ := hrec N le_rfl
    have hq_eq : tpt N = (q : ℝ) := by dsimp only [tpt]; field_simp [hNpos.ne']
    rw [hq_eq] at hZc hZN hZE hZU
    exact ⟨Z, hZc, hZ0, hZN, hZE, hZU⟩
  intro j hj
  induction j with
  | zero =>
    have hE0 : AvoidanceHarmonicMVP.E (invE p_ref (z + X f 0)) = z + X f 0 :=
      E_invE (hz0.trans_le hR_le)
    have h0U : invE p_ref (z + X f 0) ∈ U := by
      have h0step := (hgood ⟨0, hN⟩ 0 ⟨by simp, by positivity⟩).2
      have hself : invE (iterLiftZ N q p_ref z f 0) (z + X f ((0 : ℚ) : ℝ)) =
          invE p_ref (z + X f 0) := by
        simp only [iterLiftZ, Rat.cast_zero]
        have h1 : invE (invE p_ref (z + X f 0)) (AvoidanceHarmonicMVP.E (invE p_ref (z + X f 0))) =
            invE p_ref (z + X f 0) := invE_self _
        rwa [hE0] at h1
      rw [hself] at h0step
      have hpos : 0 < Metric.infDist (invE p_ref (z + X f 0)) Uᶜ :=
        lt_of_lt_of_le (by positivity) h0step
      by_contra hnot
      have : Metric.infDist (invE p_ref (z + X f 0)) Uᶜ = 0 :=
        Metric.infDist_zero_of_mem hnot
      linarith
    refine ⟨fun _ => invE p_ref (z + X f 0), continuousOn_const, rfl, rfl, fun t ht => ?_, fun _ _ => h0U⟩
    have ht0 : t = 0 := le_antisymm (by simpa [tpt] using ht.2) ht.1
    subst ht0; exact hE0
  | succ j ih =>
    have hjlt : j < N := Nat.lt_of_succ_le hj
    obtain ⟨Z, hZc, hZ0, hZj, hZE, hZU⟩ := ih hjlt.le
    set pj : ℝ × ℝ := iterLiftZ N q p_ref z f j
    have hpjU : pj ∈ U := by rw [← hZj]; exact hZU (tpt j) ⟨by dsimp [tpt]; positivity, le_rfl⟩
    have hpjE : E pj = z + X f (tpt j) := by rw [← hZj]; exact hZE (tpt j) ⟨by dsimp [tpt]; positivity, le_rfl⟩
    have hexp_gt1 : 1 < Real.exp pj.1 := Real.one_lt_exp_iff.mpr (hU_sub hpjU).1.1
    have hosc_all : ∀ t ∈ Set.Icc (tpt j) (tpt (j + 1)), ‖X f t - X f (tpt j)‖ ≤ 1 / 4 := by
      intro t ht
      exact le_on_Icc_of_rat ((continuous_X f).sub continuous_const).norm (htpt_lt j)
        (fun r hr1 hr2 => (hgood ⟨j, hjlt⟩ r ⟨hr1, hr2⟩).1) t ht
    have hball_all : ∀ t ∈ Set.Icc (tpt j) (tpt (j + 1)),
        dist (z + X f t) (E pj) < Real.exp pj.1 / 2 := fun t ht => by
      rw [hpjE, dist_eq_norm, show z + X f t - (z + X f (tpt j)) = X f t - X f (tpt j) by ring]
      exact (hosc_all t ht).trans_lt (by linarith)
    let piece : ℝ → ℝ × ℝ := fun t => invE pj (z + X f t)
    have hpiece_cont : ContinuousOn piece (Set.Icc (tpt j) (tpt (j + 1))) :=
      (continuousOn_invE pj).comp (continuous_const.add (continuous_X f)).continuousOn
        fun t ht => Metric.mem_ball.mpr (hball_all t ht)
    have hpiece_U : ∀ t ∈ Set.Icc (tpt j) (tpt (j + 1)), piece t ∈ U := by
      have hinf_ge : ∀ t ∈ Set.Icc (tpt j) (tpt (j + 1)),
          1 / ((k : ℝ) + 1) ≤ Metric.infDist (piece t) Uᶜ := by
        intro t ht
        -- Use `le_on_Icc_of_rat` via density of rationals on `[tpt j, tpt (j+1)]`
        by_contra hlt; push Not at hlt
        have hcont_d : ContinuousOn (fun s => Metric.infDist (piece s) Uᶜ) (Set.Icc (tpt j) (tpt (j + 1))) :=
          (Metric.continuous_infDist_pt Uᶜ).comp_continuousOn hpiece_cont
        have hnhds : (fun s => Metric.infDist (piece s) Uᶜ) ⁻¹' Set.Iio (1 / ((k : ℝ) + 1)) ∈
            𝓝[Set.Icc (tpt j) (tpt (j + 1))] t :=
          hcont_d t ht (isOpen_Iio.mem_nhds hlt)
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨δ, hδ, hbδ⟩ := hnhds
        by_cases hrt : t < tpt (j + 1)
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hrt (lt_add_of_pos_right t hδ))
          have hr_mem : (r : ℝ) ∈ Set.Icc (tpt j) (tpt (j + 1)) :=
            ⟨ht.1.trans hr1.le, (hr2.trans_le (min_le_left _ _)).le⟩
          have hr_ball : (r : ℝ) ∈ Metric.ball t δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
            exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr (hr2.trans_le (min_le_right _ _))) le_rfl
          have hbad : Metric.infDist (piece r) Uᶜ < 1 / ((k : ℝ) + 1) := hbδ ⟨hr_ball, hr_mem⟩
          linarith [(hgood ⟨j, hjlt⟩ r hr_mem).2]
        · have ht_eq : t = tpt (j + 1) := le_antisymm ht.2 (not_lt.mp hrt)
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (ht_eq ▸ htpt_lt j) (sub_lt_self t hδ))
          have hr_mem : (r : ℝ) ∈ Set.Icc (tpt j) (tpt (j + 1)) :=
            ⟨(le_max_left _ _).trans hr1.le, ht_eq ▸ hr2.le⟩
          have hr_ball : (r : ℝ) ∈ Metric.ball t δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (ht_eq ▸ hr2))]
            linarith [lt_of_le_of_lt (le_max_right _ _) hr1]
          have hbad : Metric.infDist (piece r) Uᶜ < 1 / ((k : ℝ) + 1) := hbδ ⟨hr_ball, hr_mem⟩
          linarith [(hgood ⟨j, hjlt⟩ r hr_mem).2]
      intro t ht
      have hpos : 0 < Metric.infDist (piece t) Uᶜ := lt_of_lt_of_le (by positivity) (hinf_ge t ht)
      by_contra hnot
      have : Metric.infDist (piece t) Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
      linarith
    have hglue_eq : Z (tpt j) = piece (tpt j) := by
      dsimp only [piece]; rw [hZj, ← hpjE, invE_self]
    let Z' : ℝ → ℝ × ℝ := fun t => if t ≤ tpt j then Z t else piece t
    have hZ'_cont : ContinuousOn Z' (Set.Icc 0 (tpt (j + 1))) := by
      have hcov : Set.Icc (0 : ℝ) (tpt (j + 1)) =
          Set.Icc 0 (tpt j) ∪ Set.Icc (tpt j) (tpt (j + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (by dsimp [tpt]; positivity) (htpt_lt j).le).symm
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact hZc.congr fun t ht => by dsimp only [Z']; simp [ht.2]
      · refine hpiece_cont.congr fun t ht => ?_
        by_cases hle : t ≤ tpt j
        · have heq : t = tpt j := le_antisymm hle ht.1
          subst heq; dsimp only [Z']; simp [hglue_eq]
        · dsimp only [Z']; simp [hle]
    refine ⟨Z', hZ'_cont, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · dsimp only [Z']; simp [show (0 : ℝ) ≤ tpt j by dsimp [tpt]; positivity, hZ0]
    · dsimp only [Z']; simp only [not_le_of_gt (htpt_lt j), ↓reduceIte]; rfl
    · by_cases hle : t ≤ tpt j
      · dsimp only [Z']; simp only [hle, ↓reduceIte]; exact hZE t ⟨ht.1, hle⟩
      · dsimp only [Z']; simp only [hle, ↓reduceIte, piece]
        exact E_invE (hball_all t ⟨(not_le.mp hle).le, ht.2⟩)
    · by_cases hle : t ≤ tpt j
      · dsimp only [Z']; simp only [hle, ↓reduceIte]; exact hZU t ⟨ht.1, hle⟩
      · dsimp only [Z']; simp only [hle, ↓reduceIte]; exact hpiece_U t ⟨(not_le.mp hle).le, ht.2⟩

set_option maxHeartbeats 600000 in
lemma measurableSet_stripHitEventFrom {U : Set (ℝ × ℝ)} {l : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    (p_ref : ℝ × ℝ) {R_ref : ℝ} (hR_le : R_ref ≤ Real.exp p_ref.1 / 2) :
    MeasurableSet {pf : ℂ × Ω | pf.2 ∈ StripHitEventFrom U l p_ref R_ref pf.1} := by
  have heq : {pf : ℂ × Ω | pf.2 ∈ StripHitEventFrom U l p_ref R_ref pf.1} =
      {pf : ℂ × Ω | dist (pf.1 + X pf.2 0) (E p_ref) < R_ref} ∩
      ⋃ K : ℕ, ⋂ m : ℕ, ⋃ q : ℚ, ⋃ (_ : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (K : ℝ)),
        ⋃ N : ℕ, ⋃ (_ : 1 ≤ N), ⋃ k : ℕ,
          {pf : ℂ × Ω | GoodStepZ U p_ref pf.1 pf.2 q N k ∧
            l - 1 / 2 - 1 / ((m : ℝ) + 1) < (iterLiftZ N q p_ref pf.1 pf.2 N).1} := by
    ext ⟨z, f⟩
    simp only [StripHitEventFrom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hz0, T, hT0, Z, hZc, hZ0, hZE, hZU, hZT⟩
      refine ⟨hz0, ⌈T⌉₊, fun m => ?_⟩
      -- Pick rational `q ∈ (0, T)` with `(Z q).1 > l - 1/2 - 1/(m+1)`
      have hnhds : (Prod.fst ∘ Z) ⁻¹' Set.Ioi (l - 1 / 2 - 1 / ((m : ℝ) + 1)) ∈ 𝓝[Set.Icc 0 T] T :=
        (continuous_fst.comp_continuousOn hZc) T ⟨hT0.le, le_rfl⟩
          (isOpen_Ioi.mem_nhds (by
            show l - 1 / 2 - 1 / ((m : ℝ) + 1) < (Z T).1
            rw [hZT]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hbδ⟩ := hnhds
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hT0 (sub_lt_self T hδ))
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
      have hq_ltT : (q : ℝ) < T := hq2
      have hq_leK : (q : ℝ) ≤ (⌈T⌉₊ : ℝ) := hq_ltT.le.trans (Nat.le_ceil T)
      have hZq_gt : l - 1 / 2 - 1 / ((m : ℝ) + 1) < (Z q).1 := by
        have hq_ball : (q : ℝ) ∈ Metric.ball T δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq_ltT)]
          linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
        exact hbδ ⟨hq_ball, ⟨hq_pos.le, hq_ltT.le⟩⟩
      -- On compact `[0, q]`, `Z t ∈ U`, so `infDist (Z t) Uᶜ` has a positive minimum
      have hcomp_d : IsCompact ((fun t => Metric.infDist (Z t) Uᶜ) '' Set.Icc (0 : ℝ) (q : ℝ)) :=
        isCompact_Icc.image_of_continuousOn
          ((Metric.continuous_infDist_pt Uᶜ).comp_continuousOn (hZc.mono (Set.Icc_subset_Icc_right hq_ltT.le)))
      have hne_d : ((fun t => Metric.infDist (Z t) Uᶜ) '' Set.Icc (0 : ℝ) (q : ℝ)).Nonempty :=
        ⟨_, 0, ⟨le_rfl, hq_pos.le⟩, rfl⟩
      obtain ⟨_, ⟨tm, htm, rfl⟩, hmin⟩ := hcomp_d.exists_isMinOn hne_d continuousOn_id
      have htm_pos : 0 < Metric.infDist (Z tm) Uᶜ := by
        have hUc_ne : Uᶜ.Nonempty := ⟨(0, 0), fun h => by linarith [(hU_sub h).1.1]⟩
        have hmemU : Z tm ∈ U := hZU tm ⟨htm.1, htm.2.trans_lt hq_ltT⟩
        exact (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h hmemU)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt htm_pos
      -- By uniform continuity of `X f` and `Z` on `[0, q]`, pick `N ≥ 1`
      have hucX : UniformContinuousOn (X f) (Set.Icc (0 : ℝ) (q : ℝ)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (continuous_X f).continuousOn
      have hucZ : UniformContinuousOn Z (Set.Icc (0 : ℝ) (q : ℝ)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hZc.mono (Set.Icc_subset_Icc_right hq_ltT.le))
      obtain ⟨δX, hδX, hbX⟩ := Metric.uniformContinuousOn_iff.mp hucX (1 / 4) (by norm_num)
      obtain ⟨δZ, hδZ, hbZ⟩ := Metric.uniformContinuousOn_iff.mp hucZ (Real.pi / 2) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((q : ℝ) / min δX δZ)
      set N : ℕ := max 1 N₀
      have hN1 : 1 ≤ N := le_max_left 1 N₀
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hmesh : (q : ℝ) / (N : ℝ) < min δX δZ := by
        have h1 : (q : ℝ) / min δX δZ < (N : ℝ) :=
          hN₀.trans_le (by exact_mod_cast le_max_right 1 N₀)
        rw [div_lt_iff₀ hNpos]
        rwa [div_lt_iff₀ (lt_min hδX hδZ), mul_comm] at h1
      -- Prove by induction on `j ≤ N` that `iterLiftZ N q p_ref z f j = Z (j * q / N)`
      have hiter_eq : ∀ j ≤ N, iterLiftZ N q p_ref z f j = Z ((j : ℝ) * (q : ℝ) / (N : ℝ)) := by
        intro j hj
        induction j with
        | zero => simp [iterLiftZ, hZ0]
        | succ j ihj =>
          have hjlt : j < N := Nat.lt_of_succ_le hj
          simp only [iterLiftZ, ihj hjlt.le]
          set t1 : ℝ := (j : ℝ) * (q : ℝ) / (N : ℝ)
          set t2 : ℝ := ((j + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ)
          have ht1_mem : t1 ∈ Set.Icc (0 : ℝ) (q : ℝ) :=
            ⟨by dsimp [t1]; positivity, by
              dsimp [t1]; rw [div_le_iff₀ hNpos]; nlinarith [show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hjlt.le]⟩
          have ht2_mem : t2 ∈ Set.Icc (0 : ℝ) (q : ℝ) :=
            ⟨by dsimp [t2]; positivity, by
              dsimp [t2]; rw [div_le_iff₀ hNpos]; nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hj]⟩
          have hdist_t : dist t2 t1 < δZ := by
            rw [Real.dist_eq, show t2 - t1 = (q : ℝ) / (N : ℝ) by dsimp [t1, t2]; push_cast; ring,
              abs_of_pos (div_pos hq_pos hNpos)]
            exact hmesh.trans_le (min_le_right _ _)
          have hdistZ : dist (Z t2) (Z t1) < Real.pi / 2 := hbZ t2 ht2_mem t1 ht1_mem hdist_t
          have hdy : |(Z t2).2 - (Z t1).2| < Real.pi := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdistZ
            linarith [le_max_right |(Z t2).1 - (Z t1).1| |(Z t2).2 - (Z t1).2|, Real.pi_pos]
          rw [← hZE t2 ⟨ht2_mem.1, ht2_mem.2.trans hq_ltT.le⟩]
          exact invE_E hdy
      refine ⟨q, ⟨hq_pos, hq_leK⟩, N, hN1, k, ?_, ?_⟩
      · intro ⟨j, hjlt⟩ r ⟨hr1, hr2⟩
        set t1 : ℝ := (j : ℝ) * (q : ℝ) / (N : ℝ)
        set t2 : ℝ := ((j + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ)
        have ht1_mem : t1 ∈ Set.Icc (0 : ℝ) (q : ℝ) :=
          ⟨by dsimp [t1]; positivity, by
            dsimp [t1]; rw [div_le_iff₀ hNpos]; nlinarith [show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hjlt.le]⟩
        have hr_mem : (r : ℝ) ∈ Set.Icc (0 : ℝ) (q : ℝ) :=
          ⟨ht1_mem.1.trans hr1, hr2.trans (by
            dsimp [t2]; rw [div_le_iff₀ hNpos]; nlinarith [show ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hjlt])⟩
        have hdist_rt : dist (r : ℝ) t1 < min δX δZ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr1)]
          have : (r : ℝ) - t1 ≤ (q : ℝ) / (N : ℝ) := by
            have : t2 - t1 = (q : ℝ) / (N : ℝ) := by dsimp [t1, t2]; push_cast; ring
            linarith
          exact this.trans_lt hmesh
        constructor
        · have hX := hbX r hr_mem t1 ht1_mem (hdist_rt.trans_le (min_le_left _ _))
          rw [dist_eq_norm] at hX; exact hX.le
        · rw [hiter_eq j hjlt.le]
          have hZ := hbZ r hr_mem t1 ht1_mem (hdist_rt.trans_le (min_le_right _ _))
          have hdy : |(Z r).2 - (Z t1).2| < Real.pi := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hZ
            linarith [le_max_right |(Z r).1 - (Z t1).1| |(Z r).2 - (Z t1).2|, Real.pi_pos]
          rw [← hZE r ⟨hr_mem.1, hr_mem.2.trans hq_ltT.le⟩, invE_E hdy]
          have hle_m : Metric.infDist (Z tm) Uᶜ ≤ Metric.infDist (Z r) Uᶜ := hmin ⟨r, hr_mem, rfl⟩
          linarith
      · rw [hiter_eq N le_rfl, show (N : ℝ) * (q : ℝ) / (N : ℝ) = (q : ℝ) by field_simp [hNpos.ne']]
        exact hZq_gt
    · rintro ⟨hz0, K, hm_all⟩
      refine ⟨hz0, ?_⟩
      -- Extract sequence `(q_m, Z_m)` on `[0, q_m]` for each `m`
      have hex_m : ∀ m : ℕ, ∃ q : ℝ, 0 < q ∧ q ≤ (K : ℝ) ∧
          ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc 0 q) ∧ Z 0 = invE p_ref (z + X f 0) ∧
            (∀ t ∈ Set.Icc 0 q, E (Z t) = z + X f t) ∧ (∀ t ∈ Set.Icc 0 q, Z t ∈ U) ∧
            l - 1 / 2 - 1 / ((m : ℝ) + 1) < (Z q).1 := fun m => by
        obtain ⟨q, ⟨hq0, hqK⟩, N, hN1, k, hgood, hgt⟩ := hm_all m
        obtain ⟨Z, hZc, hZ0, hZN, hZE, hZU⟩ := lift_of_goodStepZ hU_open hU_sub hR_le hz0 hq0 hN1 hgood
        exact ⟨(q : ℝ), hq0, hqK, Z, hZc, hZ0, hZE, hZU, hZN ▸ hgt⟩
      choose qm hqm_pos hqm_le Zm hZm_c hZm_0 hZm_E hZm_U hZm_gt using hex_m
      -- Any two `Zm m1`, `Zm m2` agree on their common domain by `unique_lift_E`
      have hagree : ∀ m₁ m₂ : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ qm m₁ → t ≤ qm m₂ → Zm m₁ t = Zm m₂ t := by
        intro m₁ m₂ t ht0 ht1 ht2
        exact unique_lift_E (le_min (hqm_pos m₁).le (hqm_pos m₂).le)
          ((hZm_c m₁).mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
          ((hZm_c m₂).mono (Set.Icc_subset_Icc_right (min_le_right _ _)))
          (by rw [hZm_0 m₁, hZm_0 m₂])
          (fun s hs => by
            change E (Zm m₁ s) = E (Zm m₂ s)
            rw [hZm_E m₁ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
              hZm_E m₂ s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩])
          t ⟨ht0, le_min ht1 ht2⟩
      set T : ℝ := ⨆ m : ℕ, qm m
      have hbdd : BddAbove (Set.range qm) := ⟨(K : ℝ), by rintro _ ⟨m, rfl⟩; exact hqm_le m⟩
      have hT_pos : 0 < T := lt_of_lt_of_le (hqm_pos 0) (le_ciSup hbdd 0)
      have hqm_le_T : ∀ m, qm m ≤ T := fun m => le_ciSup hbdd m
      -- Prove `Tendsto qm atTop (𝓝 T)` (otherwise a subsequence converges to `T_* < T`, contradiction!)
      have hqm_tend : Tendsto qm atTop (𝓝 T) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        -- Since `T = ⨆ m, qm m`, pick `m₀` with `T - ε < qm m₀`
        have hex_m0 : ∃ m₀ : ℕ, T - ε < qm m₀ := by
          by_contra hall; push Not at hall
          have : T ≤ T - ε := ciSup_le hall
          linarith
        obtain ⟨m₀, hm₀⟩ := hex_m0
        -- On compact `[0, qm m₀]`, `(Zm m₀ t).1 < l - 1 / 2`, so its max is `< l - 1 / 2`!
        have hcomp : IsCompact ((fun t => (Zm m₀ t).1) '' Set.Icc 0 (qm m₀)) :=
          isCompact_Icc.image_of_continuousOn (continuous_fst.comp_continuousOn (hZm_c m₀))
        have hne : ((fun t => (Zm m₀ t).1) '' Set.Icc 0 (qm m₀)).Nonempty :=
          ⟨_, 0, ⟨le_rfl, (hqm_pos m₀).le⟩, rfl⟩
        obtain ⟨_, ⟨tm, htm, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        have hmax_lt : (Zm m₀ tm).1 < l - 1 / 2 := (hU_sub (hZm_U m₀ tm htm)).1.2
        obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hmax_lt)
        refine ⟨M₀, fun m hm => ?_⟩
        have hqm_gt : qm m₀ < qm m := by
          by_contra hle; push Not at hle
          have heq_Z := hagree m m₀ (qm m) (hqm_pos m).le le_rfl hle
          have hle_max : (Zm m₀ (qm m)).1 ≤ (Zm m₀ tm).1 := hmax ⟨qm m, ⟨(hqm_pos m).le, hle⟩, rfl⟩
          have h1div : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) := by gcongr
          have hgt_m := hZm_gt m
          rw [heq_Z] at hgt_m
          linarith
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hqm_le_T m))]
        linarith
      -- Therefore `‖z + X f T‖ = Real.exp (l - 1 / 2)`!
      have hnorm_T : ‖z + X f T‖ = Real.exp (l - 1 / 2) := by
        have htend1 : Tendsto (fun m => ‖z + X f (qm m)‖) atTop (𝓝 ‖z + X f T‖) :=
          ((continuous_const.add (continuous_X f)).norm.continuousAt.tendsto).comp hqm_tend
        have htend2 : Tendsto (fun m => Real.exp (Zm m (qm m)).1) atTop (𝓝 (Real.exp (l - 1 / 2))) := by
          have hx_tend : Tendsto (fun m => (Zm m (qm m)).1) atTop (𝓝 (l - 1 / 2)) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using (tendsto_const_nhds (x := l - 1 / 2)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
              tendsto_const_nhds (fun m => (hZm_gt m).le)
              (fun m => (hU_sub (hZm_U m (qm m) ⟨(hqm_pos m).le, le_rfl⟩)).1.2.le)
          exact (Real.continuous_exp.continuousAt.tendsto).comp hx_tend
        have heq_seq : (fun m => ‖z + X f (qm m)‖) = (fun m => Real.exp (Zm m (qm m)).1) := by
          ext m; rw [← hZm_E m (qm m) ⟨(hqm_pos m).le, le_rfl⟩, norm_E]
        rw [heq_seq] at htend1
        exact tendsto_nhds_unique htend1 htend2
      -- Extend the glued lift to `t = T` via `invE` on a small neighborhood `[t₀, T]`!
      have hexp_pos : 0 < Real.exp (l - 1 / 2) := Real.exp_pos _
      have hopen_T : IsOpen ((fun t => dist (z + X f t) (z + X f T)) ⁻¹' Set.Iio (Real.exp (l - 1 / 2) / 8)) :=
        isOpen_Iio.preimage ((continuous_const.add (continuous_X f)).dist continuous_const)
      obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen_T T (by simp [Real.exp_pos])
      obtain ⟨m_end, hm_end⟩ := (Metric.tendsto_atTop.mp hqm_tend (min δ (T / 2)) (lt_min hδ (by positivity)))
      set t₀ : ℝ := qm m_end
      have ht₀_pos : 0 < t₀ := hqm_pos m_end
      have ht₀_lt : t₀ < T := by
        by_contra hge; push Not at hge
        have heqT : t₀ = T := le_antisymm (hqm_le_T m_end) hge
        have h1 : ‖z + X f t₀‖ = Real.exp (Zm m_end t₀).1 := by
          rw [← hZm_E m_end t₀ ⟨ht₀_pos.le, le_rfl⟩, norm_E]
        have h2 : (Zm m_end t₀).1 < l - 1 / 2 := (hU_sub (hZm_U m_end t₀ ⟨ht₀_pos.le, le_rfl⟩)).1.2
        have h3 : Real.exp (Zm m_end t₀).1 < Real.exp (l - 1 / 2) := Real.exp_lt_exp.mpr h2
        rw [heqT] at h1 h3; rw [hnorm_T] at h1; linarith
      have ht₀_dist : dist t₀ T < δ := (hm_end m_end le_rfl).trans_le (min_le_left _ _)
      set p_end : ℝ × ℝ := Zm m_end t₀
      have hp_end_E : E p_end = z + X f t₀ := hZm_E m_end t₀ ⟨ht₀_pos.le, le_rfl⟩
      have hdist_end_all : ∀ t ∈ Set.Icc t₀ T, dist (z + X f t) (E p_end) < Real.exp p_end.1 / 2 := by
        intro t ht
        have hdt : dist t T < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₀_lt.le)] at ht₀_dist
          linarith [ht.1]
        have h1 : dist (z + X f t) (z + X f T) < Real.exp (l - 1 / 2) / 8 := hbδ hdt
        have h2 : dist (z + X f t₀) (z + X f T) < Real.exp (l - 1 / 2) / 8 := hbδ ht₀_dist
        have h3 : dist (z + X f t) (E p_end) < Real.exp (l - 1 / 2) / 4 := by
          rw [hp_end_E]
          calc dist (z + X f t) (z + X f t₀)
              ≤ dist (z + X f t) (z + X f T) + dist (z + X f T) (z + X f t₀) := dist_triangle _ _ _
            _ = dist (z + X f t) (z + X f T) + dist (z + X f t₀) (z + X f T) := by rw [dist_comm (z + X f T)]
            _ < Real.exp (l - 1 / 2) / 8 + Real.exp (l - 1 / 2) / 8 := add_lt_add h1 h2
            _ = Real.exp (l - 1 / 2) / 4 := by ring
        have h4 : Real.exp (l - 1 / 2) / 2 < Real.exp p_end.1 := by
          rw [← norm_E p_end]
          change Real.exp (l - 1 / 2) / 2 < ‖E p_end‖
          rw [hp_end_E]
          have htri : ‖z + X f T‖ ≤ ‖z + X f t₀‖ + dist (z + X f t₀) (z + X f T) := by
            rw [dist_eq_norm]
            calc ‖z + X f T‖ = ‖(z + X f t₀) - (z + X f t₀ - (z + X f T))‖ := by ring_nf
              _ ≤ _ := norm_sub_le _ _
          linarith [hnorm_T]
        linarith
      let Z : ℝ → ℝ × ℝ := fun t => if t ≤ t₀ then Zm m_end t else invE p_end (z + X f t)
      have hZc : ContinuousOn Z (Set.Icc 0 T) := by
        have hcov : Set.Icc (0 : ℝ) T = Set.Icc 0 t₀ ∪ Set.Icc t₀ T :=
          (Set.Icc_union_Icc_eq_Icc ht₀_pos.le ht₀_lt.le).symm
        rw [hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (hZm_c m_end).congr fun t ht => by dsimp only [Z]; simp [t₀, ht.2]
        · refine ((continuousOn_invE p_end).comp (continuous_const.add (continuous_X f)).continuousOn
            fun t ht => Metric.mem_ball.mpr (hdist_end_all t ht)).congr fun t ht => ?_
          by_cases hle : t ≤ t₀
          · have heq : t = t₀ := le_antisymm hle ht.1
            subst heq
            dsimp only [Z, Function.comp_apply]
            simp only [le_rfl, ↓reduceIte]
            have hinv : invE p_end (AvoidanceHarmonicMVP.E p_end) = p_end := invE_self p_end
            change p_end = invE p_end (z + X f t₀)
            have hp_end_E' : AvoidanceHarmonicMVP.E p_end = z + X f t₀ := hp_end_E
            rw [← hp_end_E', hinv]
          · dsimp only [Z, Function.comp_apply]; simp [hle]
      refine ⟨T, hT_pos, Z, hZc, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
      · dsimp only [Z]; simp [ht₀_pos.le, hZm_0 m_end]
      · by_cases hle : t ≤ t₀
        · dsimp only [Z]; simp only [hle, ↓reduceIte]; exact hZm_E m_end t ⟨ht.1, hle⟩
        · dsimp only [Z]; simp only [hle, ↓reduceIte]
          exact E_invE (hdist_end_all t ⟨(not_le.mp hle).le, ht.2⟩)
      · -- For `t ∈ Ico 0 T`, pick `m` with `t ≤ qm m`; by `unique_lift_E`, `Z t = Zm m t ∈ U`!
        obtain ⟨m, hm⟩ : ∃ m : ℕ, t < qm m := by
          by_contra hall; push Not at hall
          exact not_le_of_gt ht.2 (ciSup_le hall)
        have heq_Zm : Z t = Zm m t :=
          unique_lift_E (hqm_pos m).le
            (hZc.mono (Set.Icc_subset_Icc_right (hqm_le_T m)))
            (hZm_c m)
            (by dsimp only [Z]; simp [ht₀_pos.le, hZm_0 m_end, hZm_0 m])
            (fun s hs => by
              change E (Z s) = E (Zm m s)
              rw [hZm_E m s hs]
              by_cases hle : s ≤ t₀
              · dsimp only [Z]; simp only [hle, ↓reduceIte]; exact hZm_E m_end s ⟨hs.1, hle⟩
              · dsimp only [Z]; simp only [hle, ↓reduceIte]
                exact E_invE (hdist_end_all s ⟨(not_le.mp hle).le, hs.2.trans (hqm_le_T m)⟩))
            t ⟨ht.1, hm.le⟩
        rw [heq_Zm]; exact hZm_U m t ⟨ht.1, hm.le⟩
      · have hET : E (Z T) = z + X f T := by
          dsimp only [Z]; simp only [not_le_of_gt ht₀_lt, ↓reduceIte]
          exact E_invE (hdist_end_all T ⟨ht₀_lt.le, le_rfl⟩)
        have hnorm : Real.exp (Z T).1 = Real.exp (l - 1 / 2) := by
          rw [← norm_E]; change ‖E (Z T)‖ = Real.exp (l - 1 / 2); rw [hET, hnorm_T]
        exact Real.exp_injective hnorm
  rw [heq]
  have hm_dist0 : Measurable (fun pf : ℂ × Ω => dist (pf.1 + X pf.2 0) (E p_ref)) :=
    (measurable_fst.add ((measurable_X_eval 0).comp measurable_snd)).dist measurable_const
  refine (measurableSet_lt hm_dist0 measurable_const).inter ?_
  refine MeasurableSet.iUnion fun K => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun k => ?_
  have hm_good : MeasurableSet {pf : ℂ × Ω | GoodStepZ U p_ref pf.1 pf.2 q N k} := by
    have hrew : {pf : ℂ × Ω | GoodStepZ U p_ref pf.1 pf.2 q N k} =
        ⋂ j : Fin N, ⋂ r : ℚ,
          ⋂ (_ : (j.val : ℝ) * (q : ℝ) / (N : ℝ) ≤ (r : ℝ) ∧
            (r : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (q : ℝ) / (N : ℝ)),
          ({pf : ℂ × Ω | ‖X pf.2 (r : ℝ) - X pf.2 ((j.val : ℝ) * (q : ℝ) / (N : ℝ))‖ ≤ 1 / 4} ∩
           {pf : ℂ × Ω | 1 / ((k : ℝ) + 1) ≤
             Metric.infDist (invE (iterLiftZ N q p_ref pf.1 pf.2 j.val) (pf.1 + X pf.2 (r : ℝ))) Uᶜ}) := by
      ext pf; simp [GoodStepZ]
    rw [hrew]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
    have hm1 : Measurable (fun pf : ℂ × Ω =>
        ‖X pf.2 (r : ℝ) - X pf.2 ((j.val : ℝ) * (q : ℝ) / (N : ℝ))‖) :=
      (((measurable_X_eval (r : ℝ)).comp measurable_snd).sub
        ((measurable_X_eval _).comp measurable_snd)).norm
    have hm2 : Measurable (fun pf : ℂ × Ω =>
        Metric.infDist (invE (iterLiftZ N q p_ref pf.1 pf.2 j.val) (pf.1 + X pf.2 (r : ℝ))) Uᶜ) :=
      (Metric.continuous_infDist_pt Uᶜ).measurable.comp
        (measurable_invE_comp (measurable_iterLiftZ N q p_ref j.val)
          (measurable_fst.add ((measurable_X_eval (r : ℝ)).comp measurable_snd)))
    exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le measurable_const hm2)
  have hm_end : MeasurableSet {pf : ℂ × Ω |
      l - 1 / 2 - 1 / ((m : ℝ) + 1) < (iterLiftZ N q p_ref pf.1 pf.2 N).1} :=
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_iterLiftZ N q p_ref N))
  exact hm_good.inter hm_end

lemma stripHitEventFrom_local {U : Set (ℝ × ℝ)} {l : ℝ}
    {p_ref : ℝ × ℝ} {R_ref : ℝ} (hR_le : R_ref ≤ Real.exp p_ref.1 / 2)
    (hmap_U : ∀ w ∈ Metric.ball (E p_ref) R_ref, invE p_ref w ∈ U)
    {z : ℂ} {t₀ : ℝ≥0} {f : Ω}
    (hstay : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball (E p_ref) R_ref)
    (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) :
    f ∈ StripHitEventFrom U l p_ref R_ref z ↔
      shiftMap2 t₀ f ∈ StripHitEventFrom U l p_ref R_ref (z + X f (t₀ : ℝ)) := by
  have hz0 : dist (z + X f 0) (E p_ref) < R_ref := Metric.mem_ball.mp (hstay 0 ⟨le_rfl, t₀.coe_nonneg⟩)
  have hzt₀ : dist ((z + X f (t₀ : ℝ)) + X (shiftMap2 t₀ f) 0) (E p_ref) < R_ref := by
    rw [X_shiftMap2 t₀ f le_rfl, add_zero, sub_self, add_zero]
    exact Metric.mem_ball.mp (hstay (t₀ : ℝ) ⟨t₀.coe_nonneg, le_rfl⟩)
  have hXsh : ∀ u : ℝ, 0 ≤ u → (z + X f (t₀ : ℝ)) + X (shiftMap2 t₀ f) u = z + X f ((t₀ : ℝ) + u) := fun u hu => by
    rw [X_shiftMap2 t₀ f hu]; ring
  constructor
  · rintro ⟨_, T, hT0, Z, hZc, hZ0, hZE, hZU, hZT⟩
    -- On `[0, min T t₀]`, `Z` agrees with `invE p_ref (z + X f s) ∈ U`, so `t₀ < T`!
    have hZ_eq_inv : ∀ s ∈ Set.Icc (0 : ℝ) (min T (t₀ : ℝ)), Z s = invE p_ref (z + X f s) := by
      refine unique_lift_E (le_min hT0.le t₀.coe_nonneg)
        (hZc.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
        ((continuousOn_invE p_ref).comp (continuous_const.add (continuous_X f)).continuousOn
          fun s hs => Metric.mem_ball.mpr ((Metric.mem_ball.mp (hstay s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)).trans_le hR_le))
        hZ0
        (fun s hs => by
          change E (Z s) = E (invE p_ref (z + X f s))
          rw [hZE s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩]
          exact (E_invE ((Metric.mem_ball.mp (hstay s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)).trans_le hR_le)).symm)
    have ht₀_lt : (t₀ : ℝ) < T := by
      by_contra hle; push Not at hle
      have hmin : min T (t₀ : ℝ) = T := min_eq_left hle
      have hZT_inv : Z T = invE p_ref (z + X f T) := hZ_eq_inv T ⟨hT0.le, le_min le_rfl hle⟩
      have hZT_U : Z T ∈ U := hZT_inv ▸ hmap_U _ (hstay T ⟨hT0.le, hle⟩)
      linarith [(hU_sub hZT_U).1.2, hZT]
    refine ⟨hzt₀, T - (t₀ : ℝ), sub_pos.mpr ht₀_lt, fun u => Z ((t₀ : ℝ) + u), ?_, ?_, ?_, ?_, ?_⟩
    · exact hZc.comp (continuous_const.add continuous_id).continuousOn
        fun u hu => ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
    · dsimp only
      rw [add_zero, hXsh 0 le_rfl, add_zero]
      exact hZ_eq_inv (t₀ : ℝ) ⟨t₀.coe_nonneg, le_min ht₀_lt.le le_rfl⟩
    · intro u hu
      dsimp only
      rw [hXsh u hu.1]
      exact hZE ((t₀ : ℝ) + u) ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
    · intro u hu
      exact hZU ((t₀ : ℝ) + u) ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
    · dsimp only; rw [add_sub_cancel]; exact hZT
  · rintro ⟨_, T', hT'0, Z', hZ'c, hZ'0, hZ'E, hZ'U, hZ'T⟩
    let Z : ℝ → ℝ × ℝ := fun t => if t ≤ (t₀ : ℝ) then invE p_ref (z + X f t) else Z' (t - (t₀ : ℝ))
    have hZ'0_eq : Z' 0 = invE p_ref (z + X f (t₀ : ℝ)) := by
      rw [hZ'0, hXsh 0 le_rfl, add_zero]
    have hZc : ContinuousOn Z (Set.Icc 0 ((t₀ : ℝ) + T')) := by
      have hcov : Set.Icc (0 : ℝ) ((t₀ : ℝ) + T') = Set.Icc 0 (t₀ : ℝ) ∪ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T') :=
        (Set.Icc_union_Icc_eq_Icc t₀.coe_nonneg (by linarith [hT'0])).symm
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact ((continuousOn_invE p_ref).comp (continuous_const.add (continuous_X f)).continuousOn
          fun s hs => Metric.mem_ball.mpr ((Metric.mem_ball.mp (hstay s hs)).trans_le hR_le)).congr
          fun s hs => by dsimp only [Z, Function.comp_apply]; simp [hs.2]
      · have hmaps : Set.MapsTo (fun t : ℝ => t - (t₀ : ℝ)) (Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T')) (Set.Icc 0 T') :=
          fun t ht => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
        refine (hZ'c.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr fun t ht => ?_
        by_cases hle : t ≤ (t₀ : ℝ)
        · have heq : t = (t₀ : ℝ) := le_antisymm hle ht.1
          subst heq; dsimp only [Z, Function.comp_apply]; simp [hZ'0_eq]
        · dsimp only [Z, Function.comp_apply]; simp [hle]
    refine ⟨hz0, (t₀ : ℝ) + T', by linarith [t₀.coe_nonneg, hT'0], Z, hZc, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · dsimp only [Z]; simp [t₀.coe_nonneg]
    · by_cases hle : t ≤ (t₀ : ℝ)
      · dsimp only [Z]; simp only [hle, ↓reduceIte]
        exact E_invE ((Metric.mem_ball.mp (hstay t ⟨ht.1, hle⟩)).trans_le hR_le)
      · dsimp only [Z]; simp only [hle, ↓reduceIte]
        rw [hZ'E (t - (t₀ : ℝ)) ⟨sub_nonneg.mpr (not_le.mp hle).le, by linarith [ht.2]⟩,
          hXsh (t - (t₀ : ℝ)) (sub_nonneg.mpr (not_le.mp hle).le), add_sub_cancel]
    · by_cases hle : t ≤ (t₀ : ℝ)
      · dsimp only [Z]; simp only [hle, ↓reduceIte]; exact hmap_U _ (hstay t ⟨ht.1, hle⟩)
      · dsimp only [Z]; simp only [hle, ↓reduceIte]
        exact hZ'U (t - (t₀ : ℝ)) ⟨sub_nonneg.mpr (not_le.mp hle).le, by linarith [ht.2]⟩
    · dsimp only [Z]; simp [not_le_of_gt (lt_add_of_pos_right (t₀ : ℝ) hT'0), hZ'T]

lemma stripExitProb_eq_from {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {U : Set (ℝ × ℝ)} {l : ℝ} {p_ref : ℝ × ℝ} {R_ref : ℝ}
    (_hR_le : R_ref ≤ Real.exp p_ref.1 / 2)
    {p : ℝ × ℝ} (hp : dist (E p) (E p_ref) < R_ref) (hpy : |p.2 - p_ref.2| < Real.pi) :
    stripExitProb (P.prod P) U l p =
      (P.prod P).real (StripHitEventFrom U l p_ref R_ref (E p)) := by
  have hae : StripHitEvent U l p =ᵐ[P.prod P] StripHitEventFrom U l p_ref R_ref (E p) := by
    filter_upwards [ae_X_zero hB] with f hX0
    simp only [StripHitEvent, StripHitEventFrom, Set.mem_ofPred_eq, hX0, add_zero, invE_E hpy]
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  rw [stripExitProb, Measure.real, Measure.real, measure_congr hae]

/-! ### Theorem 2: `C^2` regularity and harmonicity of `stripExitProb` on `U` -/

lemma stripExitProb_contDiff_harmonic_open {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) :
    let u : ℝ × ℝ → ℝ := stripExitProb (P.prod P) U l
    (∀ p, 0 ≤ u p ∧ u p ≤ 1) ∧
    (∀ p ∈ U, ContDiffAt ℝ 2 u p ∧
      deriv (fun x => deriv (fun x' => u (x', p.2)) x) p.1 +
      deriv (fun y => deriv (fun y' => u (p.1, y')) y) p.2 = 0) := by
  intro u
  refine ⟨fun p => ⟨measureReal_nonneg, probReal_le_one⟩, fun p₀ hp₀ => ?_⟩
  obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀
  set R_ref : ℝ := min (Real.exp p₀.1 / 2) (min r 1 * Real.exp p₀.1 / 2)
  have hR_pos : 0 < R_ref :=
    lt_min (by positivity) (div_pos (mul_pos (lt_min hr zero_lt_one) (Real.exp_pos _)) (by norm_num))
  have hR_le : R_ref ≤ Real.exp p₀.1 / 2 := min_le_left _ _
  have hmap_U : ∀ w ∈ Metric.ball (E p₀) R_ref, invE p₀ w ∈ U := fun w hw => by
    apply hball_U
    rw [Metric.mem_ball]
    have hd1 : dist w (E p₀) < R_ref := Metric.mem_ball.mp hw
    have hd2 : dist (invE p₀ w) p₀ ≤ (3 / 2) * dist w (E p₀) / Real.exp p₀.1 :=
      dist_invE_le (hd1.le.trans hR_le)
    have hR2 : R_ref ≤ min r 1 * Real.exp p₀.1 / 2 := min_le_right _ _
    have hexp : 0 < Real.exp p₀.1 := Real.exp_pos p₀.1
    have hlt : (3 / 2) * dist w (E p₀) / Real.exp p₀.1 < min r 1 := by
      rw [div_lt_iff₀ hexp]; nlinarith [lt_min hr zero_lt_one]
    exact (hd2.trans_lt hlt).trans_le (min_le_left r 1)
  set V : Set ℂ := Metric.ball (E p₀) R_ref
  let Ev : ℂ → Set Ω := StripHitEventFrom U l p₀ R_ref
  have hEv_meas : MeasurableSet {pf : ℂ × Ω | pf.1 ∈ V ∧ pf.2 ∈ Ev pf.1} :=
    (Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter
      (measurableSet_stripHitEventFrom hU_open hU_sub p₀ hR_le)
  have hloc : ∀ z ∈ V, ∀ r' > 0, Metric.ball z r' ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z r') →
      (f ∈ Ev z ↔ shiftMap2 t₀ f ∈ Ev (z + X f (t₀ : ℝ))) :=
    fun z _ r' _ hsub t₀ f hstay => stripHitEventFrom_local hR_le hmap_U (fun s hs => hsub (hstay s hs)) hU_sub
  have hv_harm := exitProb_contDiff_harmonic_of_local hB Metric.isOpen_ball Ev hEv_meas hloc
    (Metric.mem_ball_self hR_pos)
  let v : ℝ × ℝ → ℝ := fun q => (P.prod P).real (Ev ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
  have hpull := contDiff_harmonic_pullback_E (p₀ := p₀) hv_harm.1 hv_harm.2
  -- Show `u` agrees with `p ↦ v ((E p).re, (E p).im)` on a neighborhood of `p₀`!
  have hev_u : (fun p : ℝ × ℝ => v ((AvoidanceHarmonicMVP.E p).re, (AvoidanceHarmonicMVP.E p).im)) =ᶠ[𝓝 p₀] u := by
    have hcontE : ContinuousAt E p₀ := continuous_E.continuousAt
    have hnhds1 : E ⁻¹' Metric.ball (E p₀) R_ref ∈ 𝓝 p₀ :=
      hcontE.preimage_mem_nhds (Metric.ball_mem_nhds (E p₀) hR_pos)
    have hnhds2 : Metric.ball p₀ 1 ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ zero_lt_one
    filter_upwards [Filter.inter_mem hnhds1 hnhds2] with p ⟨hp1, hp2⟩
    have hpy : |p.2 - p₀.2| < Real.pi := by
      have h1 : |p.2 - p₀.2| < 1 := by
        have := Metric.mem_ball.mp hp2
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
        exact (le_max_right _ _).trans_lt this
      linarith [Real.two_le_pi]
    dsimp only [v, u]
    have hre_im : ((AvoidanceHarmonicMVP.E p).re : ℂ) + ((AvoidanceHarmonicMVP.E p).im : ℂ) * Complex.I = E p :=
      Complex.re_add_im (E p)
    rw [hre_im]
    exact (stripExitProb_eq_from hB.toIsPreBrownianReal hR_le (Metric.mem_ball.mp hp1) hpy).symm
  refine ⟨hpull.1.congr_of_eventuallyEq hev_u.symm, ?_⟩
  -- Transfer the second coordinate derivatives at `p₀` from `hev_u`
  obtain ⟨ε, hε, hbε⟩ := Metric.eventually_nhds_iff.mp hev_u
  have hxx : deriv (fun x => deriv (fun x' => u (x', p₀.2)) x) p₀.1 =
      deriv (fun x => deriv (fun x' => v ((AvoidanceHarmonicMVP.E (x', p₀.2)).re,
        (AvoidanceHarmonicMVP.E (x', p₀.2)).im)) x) p₀.1 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds p₀.1 (by positivity : 0 < ε / 2)] with x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ε / 2)] with x' hx'
    symm; apply hbε
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simp [hε])
    calc dist x' p₀.1 ≤ dist x' x + dist x p₀.1 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hx') (Metric.mem_ball.mp hx)
      _ = ε := add_halves ε
  have hyy : deriv (fun y => deriv (fun y' => u (p₀.1, y')) y) p₀.2 =
      deriv (fun y => deriv (fun y' => v ((AvoidanceHarmonicMVP.E (p₀.1, y')).re,
        (AvoidanceHarmonicMVP.E (p₀.1, y')).im)) y) p₀.2 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds p₀.2 (by positivity : 0 < ε / 2)] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds y (by positivity : 0 < ε / 2)] with y' hy'
    symm; apply hbε
    rw [Prod.dist_eq]
    refine max_lt (by simp [hε]) ?_
    calc dist y' p₀.2 ≤ dist y' y + dist y p₀.2 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hy') (Metric.mem_ball.mp hy)
      _ = ε := add_halves ε
  rw [hxx, hyy]; exact hpull.2

/-- Theorem 2: `stripExitProb` on a grid-cell domain is in `[0, 1]`, `C^2`, and harmonic on `U`. -/
theorem stripExitProb_contDiff_harmonic {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {h l : ℝ} (hh : 0 < h) (hl : 10 ≤ l) (S : Finset (ℤ × ℤ)) :
    let U : Set (ℝ × ℝ) := gridDomain h S ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    let u : ℝ × ℝ → ℝ := stripExitProb (P.prod P) U l
    (∀ p, 0 ≤ u p ∧ u p ≤ 1) ∧
    (∀ p ∈ U, ContDiffAt ℝ 2 u p ∧
      deriv (fun x => deriv (fun x' => u (x', p.2)) x) p.1 +
      deriv (fun y => deriv (fun y' => u (p.1, y')) y) p.2 = 0) := by
  let _ := hh; let _ := hl
  exact stripExitProb_contDiff_harmonic_open hB (isOpen_interior.inter (isOpen_Ioo.prod isOpen_univ))
    Set.inter_subset_right

/-! ### Theorem 3: Uniform boundary vanishing of `stripExitProb` -/

private lemma exists_exterior_gridCell {h : ℝ} (hh : 0 < h) (S : Finset (ℤ × ℤ))
    {q : ℝ × ℝ} (hq : q ∉ gridDomain h S) :
    ∃ c : ℤ × ℤ, c ∉ S ∧ q ∈ gridCell h c := by
  by_contra hall
  push Not at hall
  -- Helper: for any `x : ℝ`, there exists `δ > 0` such that every `x'` with `|x' - x| < δ`
  -- shares a closed interval `[m * h, (m + 1) * h]` with `x`!
  have h1d : ∀ x : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x' : ℝ, |x' - x| < δ →
      ∃ m : ℤ, x ∈ Set.Icc ((m : ℝ) * h) (((m : ℝ) + 1) * h) ∧
        x' ∈ Set.Icc ((m : ℝ) * h) (((m : ℝ) + 1) * h) := fun x => by
    set a : ℤ := ⌊x / h⌋
    have ha1 : (a : ℝ) * h ≤ x := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
    have ha2 : x < ((a : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    by_cases heq : (a : ℝ) * h = x
    · refine ⟨h, hh, fun x' hx' => ?_⟩
      by_cases hle : x' ≤ x
      · refine ⟨a - 1, ?_, ?_⟩
        · simp only [Int.cast_sub, Int.cast_one, sub_add_cancel, heq]
          exact ⟨by nlinarith, le_rfl⟩
        · simp only [Int.cast_sub, Int.cast_one, sub_add_cancel, heq]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hx'
          exact ⟨by linarith, hle⟩
      · push Not at hle
        refine ⟨a, ⟨ha1, ha2.le⟩, ?_⟩
        rw [abs_of_pos (sub_pos.mpr hle)] at hx'
        exact ⟨by linarith, by linarith⟩
    · have ha1' : (a : ℝ) * h < x := lt_of_le_of_ne ha1 heq
      refine ⟨min (x - (a : ℝ) * h) (((a : ℝ) + 1) * h - x), lt_min (sub_pos.mpr ha1') (sub_pos.mpr ha2), fun x' hx' => ?_⟩
      refine ⟨a, ⟨ha1, ha2.le⟩, ?_⟩
      have h1 : |x' - x| < x - (a : ℝ) * h := hx'.trans_le (min_le_left _ _)
      have h2 : |x' - x| < ((a : ℝ) + 1) * h - x := hx'.trans_le (min_le_right _ _)
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
  obtain ⟨δ1, hδ1, hb1⟩ := h1d q.1
  obtain ⟨δ2, hδ2, hb2⟩ := h1d q.2
  have hsub : Metric.ball q (min δ1 δ2) ⊆ ⋃ c ∈ S, gridCell h c := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
    have h1 : |p.1 - q.1| < δ1 := ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
    have h2 : |p.2 - q.2| < δ2 := ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
    obtain ⟨m1, hq1, hp1⟩ := hb1 p.1 h1
    obtain ⟨m2, hq2, hp2⟩ := hb2 p.2 h2
    have hmemS : (m1, m2) ∈ S := by
      by_contra hnot; exact hall (m1, m2) hnot ⟨hq1, hq2⟩
    exact Set.mem_biUnion hmemS ⟨hp1, hp2⟩
  have hmem : q ∈ gridDomain h S :=
    mem_interior.mpr ⟨Metric.ball q (min δ1 δ2), hsub, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hδ1 hδ2)⟩
  exact hq hmem

private lemma openCell_disjoint_gridDomain {h : ℝ} (hh : 0 < h) (S : Finset (ℤ × ℤ))
    {c₀ : ℤ × ℤ} (hc₀ : c₀ ∉ S) :
    Disjoint (Set.Ioo ((c₀.1 : ℝ) * h) (((c₀.1 : ℝ) + 1) * h) ×ˢ
              Set.Ioo ((c₀.2 : ℝ) * h) (((c₀.2 : ℝ) + 1) * h))
      (gridDomain h S) := by
  rw [Set.disjoint_left]
  rintro p ⟨hp1, hp2⟩ hpG
  have hmem := interior_subset hpG
  rcases Set.mem_iUnion₂.mp hmem with ⟨c, hcS, ⟨hc1, hc2⟩⟩
  have h1 : c.1 = c₀.1 := by
    have hlt1 : (c.1 : ℝ) * h < ((c₀.1 : ℝ) + 1) * h := hc1.1.trans_lt hp1.2
    have hlt2 : (c₀.1 : ℝ) * h < ((c.1 : ℝ) + 1) * h := hp1.1.trans_le hc1.2
    have h1' : (c.1 : ℝ) < (c₀.1 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp hlt1
    have h2' : (c₀.1 : ℝ) < (c.1 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp hlt2
    have h1i : c.1 < c₀.1 + 1 := by exact_mod_cast h1'
    have h2i : c₀.1 < c.1 + 1 := by exact_mod_cast h2'
    omega
  have h2 : c.2 = c₀.2 := by
    have hlt1 : (c.2 : ℝ) * h < ((c₀.2 : ℝ) + 1) * h := hc2.1.trans_lt hp2.2
    have hlt2 : (c₀.2 : ℝ) * h < ((c.2 : ℝ) + 1) * h := hp2.1.trans_le hc2.2
    have h1' : (c.2 : ℝ) < (c₀.2 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp hlt1
    have h2' : (c₀.2 : ℝ) < (c.2 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh).mp hlt2
    have h1i : c.2 < c₀.2 + 1 := by exact_mod_cast h1'
    have h2i : c₀.2 < c.2 + 1 := by exact_mod_cast h2'
    omega
  have : c = c₀ := Prod.ext h1 h2
  exact hc₀ (this ▸ hcS)

set_option maxHeartbeats 1200000 in
/-- Theorem 3: Uniform vanishing of `stripExitProb` near `∂U ∩ {x ≤ l - 1}`. -/
theorem stripExitProb_vanish_bdry {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {h l : ℝ} (hh : 0 < h) (hl : 10 ≤ l) (S : Finset (ℤ × ℤ))
    {δ : ℝ} (hδ : 0 < δ) :
    let U : Set (ℝ × ℝ) := gridDomain h S ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ U, p.1 ≤ l - 1 → Metric.infDist p Uᶜ < η →
      stripExitProb (P.prod P) U l p ≤ δ := by
  intro U
  let μ := P.prod P
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_Ioo.prod isOpen_univ)
  have hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ := Set.inter_subset_right
  have hUc_ne : Uᶜ.Nonempty := ⟨(0, 0), fun hp => by linarith [(hU_sub hp).1.1]⟩
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hdecay⟩ := exitProb_scale_decay hB
  have htend0 : Tendsto (fun M : ℕ => (1 - c₀) ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (tendsto_order.mp htend0).2 δ hδ |>.exists
  set D : ℝ := 64 * (8 : ℝ) ^ M * Real.exp l
  have hD_pos : 0 < D := by positivity
  set η : ℝ := min δ (min (1 / 4) (min (h / D) (1 / D)))
  have hη_pos : 0 < η := lt_min hδ (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨η, hη_pos, fun p hpU hpx hinf => ?_⟩
  obtain ⟨q, hqUc, hpq⟩ := (Metric.infDist_lt_iff hUc_ne).mp hinf
  have hη_le_14 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_hD : η ≤ h / D := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_1D : η ≤ 1 / D := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdx : |p.1 - q.1| < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hpq
    exact (le_max_left _ _).trans_lt hpq
  have hq_lt : q.1 < l - 3 / 4 := by linarith [(abs_lt.mp hdx).1]
  by_cases hq0 : q.1 ≤ 0
  · -- Case A: near `{x = 0}` — compare directly to `AnnulusHitOuter 1 (exp (l - 1/2)) (E p)`
    have hp1_lt : p.1 < η := by linarith [(abs_lt.mp hdx).2]
    have hsub_ann : StripHitEvent U l p ⊆ AnnulusHitOuter 1 (Real.exp (l - 1 / 2)) (E p) := by
      rintro f ⟨T, hT0, Z, _, _, hZE, hZU, hZT⟩
      refine ⟨T, hT0, fun t ht => ?_, ?_⟩
      · rw [← hZE t ⟨ht.1, ht.2.le⟩, norm_E]
        have h1 := (hU_sub (hZU t ht)).1
        exact ⟨Real.one_lt_exp_iff.mpr h1.1, Real.exp_lt_exp.mpr h1.2⟩
      · rw [← hZE T ⟨hT0.le, le_rfl⟩, norm_E, hZT]
    have hp1_gt : 0 < p.1 := (hU_sub hpU).1.1
    have hprob := annulusExitProb_one_exp hB (by linarith : 0 < l - 1 / 2)
      (by rw [norm_E]; exact Real.one_lt_exp_iff.mpr hp1_gt)
      (by rw [norm_E]; exact Real.exp_lt_exp.mpr (hU_sub hpU).1.2)
    rw [norm_E, Real.log_exp] at hprob
    have hle1 : stripExitProb μ U l p ≤ p.1 / (l - 1 / 2) := by
      calc stripExitProb μ U l p
          ≤ μ.real (AnnulusHitOuter 1 (Real.exp (l - 1 / 2)) (E p)) := measureReal_mono hsub_ann
        _ = p.1 / (l - 1 / 2) := hprob
    have hle2 : p.1 / (l - 1 / 2) ≤ η := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact hle1.trans (hle2.trans hη_le_δ)
  · -- Case B: `0 < q.1 < l - 3/4`, so `q ∉ gridDomain h S`; apply `exitProb_scale_decay`!
    push Not at hq0
    have hq_not_grid : q ∉ gridDomain h S := fun hgrid =>
      hqUc ⟨hgrid, ⟨hq0, by linarith⟩, trivial⟩
    obtain ⟨c₀_cell, hc₀_notS, hq_cell⟩ := exists_exterior_gridCell hh S hq_not_grid
    have hexp_ge1 : 1 ≤ Real.exp q.1 := Real.one_le_exp hq0.le
    have hexp_le : Real.exp q.1 ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
    set r₀ : ℝ := 4 * Real.exp q.1 * η
    have hr₀_pos : 0 < r₀ := by positivity
    have h8Mr₀_le : (8 : ℝ) ^ M * r₀ ≤ min (h / 16) (1 / 16) := by
      have h1 : (8 : ℝ) ^ M * r₀ ≤ (1 / 16) * (D * η) := by
        dsimp only [r₀, D]
        have : 0 ≤ (8 : ℝ) ^ M * η := by positivity
        nlinarith [hexp_le]
      have hDh : D * η ≤ h := by
        have := (le_div_iff₀ hD_pos).mp hη_hD; linarith
      have hD1 : D * η ≤ 1 := by
        have := (le_div_iff₀ hD_pos).mp hη_1D; linarith
      exact le_min (by linarith) (by linarith)
    set R_ref : ℝ := (8 : ℝ) ^ M * r₀
    have hR_le_half : R_ref ≤ Real.exp q.1 / 2 := by
      have : R_ref ≤ 1 / 16 := h8Mr₀_le.trans (min_le_right _ _)
      linarith
    -- Target points `u_k` inside open exterior cell `c₀_cell`
    set m_c : ℝ × ℝ := (((c₀_cell.1 : ℝ) + 1 / 2) * h, ((c₀_cell.2 : ℝ) + 1 / 2) * h)
    let s_k : ℕ → ℝ := fun k => (3 / 2) * ((8 : ℝ) ^ k * r₀) / (Real.exp q.1 * h)
    let u_k : ℕ → ℝ × ℝ := fun k => ((1 - s_k k) * q.1 + s_k k * m_c.1, (1 - s_k k) * q.2 + s_k k * m_c.2)
    have hs_bounds : ∀ k < M, 0 < s_k k ∧ s_k k ≤ 1 := fun k hk => by
      have hpos : 0 < s_k k := by dsimp [s_k]; positivity
      refine ⟨hpos, ?_⟩
      dsimp only [s_k]
      rw [div_le_one (by positivity)]
      have hpow : (8 : ℝ) ^ k * r₀ ≤ R_ref :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le
      have hR_h : R_ref ≤ h / 16 := h8Mr₀_le.trans (min_le_left _ _)
      nlinarith [hexp_ge1]
    have hu_dist : ∀ k < M, dist (u_k k) q ≤ (3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1 := fun k hk => by
      have hmq1 : |m_c.1 - q.1| ≤ h / 2 := by
        dsimp only [m_c]; rw [abs_le]; constructor <;> linarith [hq_cell.1.1, hq_cell.1.2]
      have hmq2 : |m_c.2 - q.2| ≤ h / 2 := by
        dsimp only [m_c]; rw [abs_le]; constructor <;> linarith [hq_cell.2.1, hq_cell.2.2]
      have hs0 := (hs_bounds k hk).1
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |(u_k k).1 - q.1| = s_k k * |m_c.1 - q.1| := by
        dsimp only [u_k]
        rw [show (1 - s_k k) * q.1 + s_k k * m_c.1 - q.1 = s_k k * (m_c.1 - q.1) by ring,
          abs_mul, abs_of_pos hs0]
      have h2 : |(u_k k).2 - q.2| = s_k k * |m_c.2 - q.2| := by
        dsimp only [u_k]
        rw [show (1 - s_k k) * q.2 + s_k k * m_c.2 - q.2 = s_k k * (m_c.2 - q.2) by ring,
          abs_mul, abs_of_pos hs0]
      have hsh : s_k k * (h / 2) = (3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1 := by
        dsimp only [s_k]; field_simp [hh.ne', (Real.exp_pos q.1).ne']; ring
      refine max_le ?_ ?_
      · rw [h1, ← hsh]
        exact mul_le_mul_of_nonneg_left hmq1 hs0.le
      · rw [h2, ← hsh]
        exact mul_le_mul_of_nonneg_left hmq2 hs0.le
    have hu_ball_out : ∀ k < M, ∀ x : ℝ × ℝ,
        dist x (u_k k) < (3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1 → x ∉ U := by
      intro k hk x hx hxU
      have hs0 := (hs_bounds k hk).1
      have hs1 := (hs_bounds k hk).2
      have hsh : s_k k * (h / 2) = (3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1 := by
        dsimp only [s_k]; field_simp [hh.ne', (Real.exp_pos q.1).ne']; ring
      rw [← hsh, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx
      have hx1 : |x.1 - (u_k k).1| < s_k k * (h / 2) := (le_max_left _ _).trans_lt hx
      have hx2 : |x.2 - (u_k k).2| < s_k k * (h / 2) := (le_max_right _ _).trans_lt hx
      rw [abs_lt] at hx1 hx2
      have hmem_open : x ∈ Set.Ioo ((c₀_cell.1 : ℝ) * h) (((c₀_cell.1 : ℝ) + 1) * h) ×ˢ
          Set.Ioo ((c₀_cell.2 : ℝ) * h) (((c₀_cell.2 : ℝ) + 1) * h) := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have : (u_k k).1 - (c₀_cell.1 : ℝ) * h =
              (1 - s_k k) * (q.1 - (c₀_cell.1 : ℝ) * h) + s_k k * (h / 2) := by dsimp [u_k, m_c]; ring
          have : 0 ≤ (1 - s_k k) * (q.1 - (c₀_cell.1 : ℝ) * h) :=
            mul_nonneg (by linarith) (by linarith [hq_cell.1.1])
          linarith
        · have : ((c₀_cell.1 : ℝ) + 1) * h - (u_k k).1 =
              (1 - s_k k) * (((c₀_cell.1 : ℝ) + 1) * h - q.1) + s_k k * (h / 2) := by dsimp [u_k, m_c]; ring
          have : 0 ≤ (1 - s_k k) * (((c₀_cell.1 : ℝ) + 1) * h - q.1) :=
            mul_nonneg (by linarith) (by linarith [hq_cell.1.2])
          linarith
        · have : (u_k k).2 - (c₀_cell.2 : ℝ) * h =
              (1 - s_k k) * (q.2 - (c₀_cell.2 : ℝ) * h) + s_k k * (h / 2) := by dsimp [u_k, m_c]; ring
          have : 0 ≤ (1 - s_k k) * (q.2 - (c₀_cell.2 : ℝ) * h) :=
            mul_nonneg (by linarith) (by linarith [hq_cell.2.1])
          linarith
        · have : ((c₀_cell.2 : ℝ) + 1) * h - (u_k k).2 =
              (1 - s_k k) * (((c₀_cell.2 : ℝ) + 1) * h - q.2) + s_k k * (h / 2) := by dsimp [u_k, m_c]; ring
          have : 0 ≤ (1 - s_k k) * (((c₀_cell.2 : ℝ) + 1) * h - q.2) :=
            mul_nonneg (by linarith) (by linarith [hq_cell.2.2])
          linarith
      exact Set.disjoint_left.mp (openCell_disjoint_gridDomain hh S hc₀_notS) hmem_open hxU.1
    -- Apply `exitProb_scale_decay` to `Ev := StripHitEventFrom U l q R_ref`!
    let Ev : ℂ → Set Ω := StripHitEventFrom U l q R_ref
    have hEp_ball : E p ∈ Metric.ball (E q) r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := norm_E_sub_le (p₀ := q) (p := p) (hpq.le.trans (by linarith))
      dsimp only [r₀]; nlinarith [Real.exp_pos q.1]
    have hpy : |p.2 - q.2| < Real.pi := by
      have h1 : |p.2 - q.2| < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hpq
        exact (le_max_right _ _).trans_lt hpq
      linarith [Real.two_le_pi]
    rw [stripExitProb_eq_from hB.toIsPreBrownianReal hR_le_half
      ((Metric.mem_ball.mp hEp_ball).trans_le (by
        dsimp only [R_ref]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 8 by norm_num) (n := M)])) hpy]
    refine (hdecay M (E q) r₀ hr₀_pos (fun k => E (u_k k)) ?_ Ev ?_ ?_ ?_ (E p) hEp_ball).trans hM.le
    · intro k hk
      rw [dist_eq_norm]
      have hd := hu_dist k hk
      have hle12 : dist (u_k k) q ≤ 1 / 2 := by
        have hpow : (8 : ℝ) ^ k * r₀ ≤ R_ref :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le
        have hR16 : R_ref ≤ 1 / 16 := h8Mr₀_le.trans (min_le_right _ _)
        have hdiv : (3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1 ≤ 1 / 2 := by
          rw [div_le_iff₀ (Real.exp_pos q.1)]; nlinarith [hexp_ge1]
        exact hd.trans hdiv
      have h1 := norm_E_sub_le hle12
      have h2 : 3 * Real.exp q.1 * dist (u_k k) q ≤ (9 / 4) * ((8 : ℝ) ^ k * r₀) := by
        have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3 * Real.exp q.1)
        have hcancel : 3 * Real.exp q.1 * ((3 / 4) * ((8 : ℝ) ^ k * r₀) / Real.exp q.1) =
            (9 / 4) * ((8 : ℝ) ^ k * r₀) := by field_simp [(Real.exp_pos q.1).ne']; ring
        linarith
      linarith [show (0 : ℝ) < (8 : ℝ) ^ k * r₀ by positivity]
    · exact (Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter
        (measurableSet_stripHitEventFrom hU_open hU_sub q hR_le_half)
    · -- Killing condition at scale `k < M`
      intro k hk z _ f hf1 hf2 hfEv
      rcases hfEv with ⟨_, T, hT0, Z, hZc, hZ0, hZE, hZU, hZT⟩
      set ρ := (8 : ℝ) ^ k * r₀
      have h7ρ_le : 7 * ρ ≤ R_ref := by
        have hpow : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
        have : 8 * ρ = (8 : ℝ) ^ (k + 1) * r₀ := by dsimp [ρ]; ring
        nlinarith [show (0 : ℝ) < ρ by positivity]
      have hZ_inv : ∀ s ∈ Set.Icc (0 : ℝ) (min T (ρ ^ 2)), Z s = invE q (z + X f s) := by
        refine unique_lift_E (le_min hT0.le (sq_nonneg ρ))
          (hZc.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
          ((continuousOn_invE q).comp (continuous_const.add (continuous_X f)).continuousOn
            fun s hs => Metric.mem_ball.mpr ((hf2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).trans_le (h7ρ_le.trans hR_le_half)))
          hZ0
          (fun s hs => by
            change E (Z s) = E (invE q (z + X f s))
            rw [hZE s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩]
            exact (E_invE ((hf2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).trans_le (h7ρ_le.trans hR_le_half))).symm)
      have hρ2_lt_T : ρ ^ 2 < T := by
        by_contra hle; push Not at hle
        have hZT_eq := hZ_inv T ⟨hT0.le, le_min le_rfl hle⟩
        have hd_T := dist_invE_le ((hf2 T ⟨hT0.le, hle⟩).le.trans (h7ρ_le.trans hR_le_half))
        have hR16 : R_ref ≤ 1 / 16 := h8Mr₀_le.trans (min_le_right _ _)
        have hsmall : dist (Z T) q ≤ 1 / 4 := by
          rw [hZT_eq]
          have : (3 / 2) * dist (z + X f T) (E q) / Real.exp q.1 ≤ 1 / 4 := by
            rw [div_le_iff₀ (Real.exp_pos q.1)]
            nlinarith [hf2 T ⟨hT0.le, hle⟩, h7ρ_le, hR16, hexp_ge1]
          exact hd_T.trans this
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hsmall
        have h1 : |(Z T).1 - q.1| ≤ 1 / 4 := (le_max_left _ _).trans hsmall
        linarith [(abs_le.mp h1).2, hZT, hq_lt]
      -- At `s = ρ^2 < T`, `Z (ρ^2) ∈ U`, yet `Z (ρ^2) = invE (u_k k) (z + X f (ρ^2)) ∉ U`!
      have hZ_end_U : Z (ρ ^ 2) ∈ U := hZU (ρ ^ 2) ⟨sq_nonneg ρ, hρ2_lt_T⟩
      have hZ_end_eq : Z (ρ ^ 2) = invE q (z + X f (ρ ^ 2)) := hZ_inv (ρ ^ 2) ⟨sq_nonneg ρ, le_min hρ2_lt_T.le le_rfl⟩
      have hd_u := hu_dist k hk
      have hR16 : R_ref ≤ 1 / 16 := h8Mr₀_le.trans (min_le_right _ _)
      have hρ_le_16 : ρ ≤ 1 / 16 := by nlinarith [h7ρ_le, hR16, show (0 : ℝ) < ρ by positivity]
      have hu1_ge : q.1 - 1 / 8 ≤ (u_k k).1 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd_u
        have h1 : |(u_k k).1 - q.1| ≤ (3 / 4) * ρ / Real.exp q.1 := (le_max_left _ _).trans hd_u
        have h2 : (3 / 4) * ρ / Real.exp q.1 ≤ 1 / 8 := by
          rw [div_le_iff₀ (Real.exp_pos q.1)]; nlinarith [hexp_ge1]
        linarith [(abs_le.mp h1).1]
      have hexp_u_ge : (7 / 8) * Real.exp q.1 ≤ Real.exp (u_k k).1 := by
        have h1 : Real.exp (q.1 - 1 / 8) ≤ Real.exp (u_k k).1 := Real.exp_le_exp.mpr hu1_ge
        rw [sub_eq_add_neg, Real.exp_add] at h1
        have h2 : 7 / 8 ≤ Real.exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8)]
        nlinarith [Real.exp_pos q.1]
      have hdist_w : dist (z + X f (ρ ^ 2)) (E (u_k k)) < Real.exp (u_k k).1 / 2 := by
        rw [dist_eq_norm]
        have : ρ / 4 < Real.exp (u_k k).1 / 2 := by nlinarith [hexp_u_ge, hexp_ge1]
        exact hf1.trans this
      have hZ_eq_inv_u : Z (ρ ^ 2) = invE (u_k k) (z + X f (ρ ^ 2)) := by
        have hEZ : E (Z (ρ ^ 2)) = z + X f (ρ ^ 2) := hZE (ρ ^ 2) ⟨sq_nonneg ρ, hρ2_lt_T.le⟩
        have hdy : |(Z (ρ ^ 2)).2 - (u_k k).2| < Real.pi := by
          have hdZ : dist (Z (ρ ^ 2)) q ≤ 1 / 4 := by
            rw [hZ_end_eq]
            have h1 := dist_invE_le ((hf2 (ρ ^ 2) ⟨sq_nonneg ρ, le_rfl⟩).le.trans (h7ρ_le.trans hR_le_half))
            have h2 : (3 / 2) * dist (z + X f (ρ ^ 2)) (E q) / Real.exp q.1 ≤ 1 / 4 := by
              rw [div_le_iff₀ (Real.exp_pos q.1)]
              nlinarith [hf2 (ρ ^ 2) ⟨sq_nonneg ρ, le_rfl⟩, h7ρ_le, hR16, hexp_ge1]
            exact h1.trans h2
          have hd_u2 : dist (u_k k) q ≤ 1 / 4 := by
            have h2 : (3 / 4) * ρ / Real.exp q.1 ≤ 1 / 4 := by
              rw [div_le_iff₀ (Real.exp_pos q.1)]; nlinarith [hexp_ge1]
            exact hd_u.trans h2
          have htri : dist (Z (ρ ^ 2)) (u_k k) ≤ 1 / 2 := by
            calc dist (Z (ρ ^ 2)) (u_k k) ≤ dist (Z (ρ ^ 2)) q + dist q (u_k k) := dist_triangle _ _ _
              _ = dist (Z (ρ ^ 2)) q + dist (u_k k) q := by rw [dist_comm q]
              _ ≤ 1 / 4 + 1 / 4 := add_le_add hdZ hd_u2
              _ = 1 / 2 := by ring
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at htri
          linarith [(le_max_right _ _).trans htri, Real.two_le_pi]
        rw [← hEZ, invE_E hdy]
      have hd_end : dist (Z (ρ ^ 2)) (u_k k) < (3 / 4) * ρ / Real.exp q.1 := by
        rw [hZ_eq_inv_u]
        have h1 := dist_invE_le hdist_w.le
        have h2 : (3 / 2) * dist (z + X f (ρ ^ 2)) (E (u_k k)) / Real.exp (u_k k).1 <
            (3 / 4) * ρ / Real.exp q.1 := by
          rw [dist_eq_norm]
          rw [div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
          nlinarith [hf1, hexp_u_ge, Real.exp_pos q.1, show (0 : ℝ) < ρ by positivity]
        exact h1.trans_lt h2
      exact hu_ball_out k hk (Z (ρ ^ 2)) hd_end hZ_end_U
    · -- Exit-renewal condition on `Metric.ball (E q) R_ref`
      intro z _ t₀ f hstay hfEv
      rcases hfEv with ⟨_, T, hT0, Z, hZc, hZ0, hZE, hZU, hZT⟩
      have hZ_inv : ∀ s ∈ Set.Icc (0 : ℝ) (min T (t₀ : ℝ)), Z s = invE q (z + X f s) := by
        refine unique_lift_E (le_min hT0.le t₀.coe_nonneg)
          (hZc.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
          ((continuousOn_invE q).comp (continuous_const.add (continuous_X f)).continuousOn
            fun s hs => Metric.mem_ball.mpr ((hstay s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).trans_le hR_le_half))
          hZ0
          (fun s hs => by
            change E (Z s) = E (invE q (z + X f s))
            rw [hZE s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩]
            exact (E_invE ((hstay s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).trans_le hR_le_half)).symm)
      have ht₀_lt : (t₀ : ℝ) < T := by
        by_contra hle; push Not at hle
        have hZT_eq := hZ_inv T ⟨hT0.le, le_min le_rfl hle⟩
        have hd_T := dist_invE_le ((hstay T ⟨hT0.le, hle⟩).le.trans hR_le_half)
        have hR16 : R_ref ≤ 1 / 16 := h8Mr₀_le.trans (min_le_right _ _)
        have hsmall : dist (Z T) q ≤ 1 / 4 := by
          rw [hZT_eq]
          have hdist_le : dist (z + X f T) (E q) ≤ 1 / 16 := (hstay T ⟨hT0.le, hle⟩).le.trans hR16
          have hdiv : (3 / 2) * dist (z + X f T) (E q) / Real.exp q.1 ≤ 1 / 4 := by
            rw [div_le_iff₀ (Real.exp_pos q.1)]
            linarith [hexp_ge1]
          exact hd_T.trans hdiv
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hsmall
        have h1 : |(Z T).1 - q.1| ≤ 1 / 4 := (le_max_left _ _).trans hsmall
        linarith [(abs_le.mp h1).2, hZT, hq_lt]
      have hXsh : ∀ u : ℝ, 0 ≤ u → (z + X f (t₀ : ℝ)) + X (shiftMap2 t₀ f) u = z + X f ((t₀ : ℝ) + u) := fun u hu => by
        rw [X_shiftMap2 t₀ f hu]; ring
      refine ⟨?_, T - (t₀ : ℝ), sub_pos.mpr ht₀_lt, fun u => Z ((t₀ : ℝ) + u), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hXsh 0 le_rfl, add_zero]; exact hstay (t₀ : ℝ) ⟨t₀.coe_nonneg, le_rfl⟩
      · exact hZc.comp (continuous_const.add continuous_id).continuousOn
          fun u hu => ⟨add_nonneg t₀.coe_nonneg hu.1, le_sub_iff_add_le'.mp hu.2⟩
      · dsimp only; rw [add_zero, hXsh 0 le_rfl, add_zero]
        exact hZ_inv (t₀ : ℝ) ⟨t₀.coe_nonneg, le_min ht₀_lt.le le_rfl⟩
      · intro u hu; dsimp only; rw [hXsh u hu.1]
        exact hZE ((t₀ : ℝ) + u) ⟨add_nonneg t₀.coe_nonneg hu.1, le_sub_iff_add_le'.mp hu.2⟩
      · intro u hu
        exact hZU ((t₀ : ℝ) + u) ⟨add_nonneg t₀.coe_nonneg hu.1, lt_sub_iff_add_lt'.mp hu.2⟩
      · dsimp only; rw [add_sub_cancel]; exact hZT

end

end Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov
