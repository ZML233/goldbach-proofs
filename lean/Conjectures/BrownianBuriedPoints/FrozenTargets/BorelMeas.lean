import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Rat.Denumerable

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped ENNReal NNReal

noncomputable section

/-! ### Part 1: Joint continuity of `X`, openness helpers, and `traceRadius` -/

lemma continuous_X_uncurry : Continuous (fun p : Ω × ℝ => X p.1 p.2) := by
  unfold X
  have hnn : Continuous (fun p : Ω × ℝ => p.2.toNNReal) := by fun_prop
  have h1 : Continuous (fun p : Ω × ℝ => p.1.1 p.2.toNNReal) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hnn)
  have h2 : Continuous (fun p : Ω × ℝ => p.1.2 p.2.toNNReal) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk hnn)
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- Joint measurability of `X f t` on `Ω × ℝ`. -/
theorem measurable_X_uncurry : Measurable (fun p : Ω × ℝ => X p.1 p.2) :=
  continuous_X_uncurry.measurable

/-- Maximum norm of the trace of `f` up to time `w`. -/
def traceRadius (w : ℝ) (f : Ω) : ℝ :=
  sSup ((fun t => ‖X f t‖) '' Set.Icc (0 : ℝ) w)

theorem norm_le_traceRadius {w : ℝ} (f : Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) w) :
    ‖X f t‖ ≤ traceRadius w f := by
  unfold traceRadius
  have hbdd : BddAbove ((fun s => ‖X f s‖) '' Set.Icc (0 : ℝ) w) :=
    (isCompact_Icc.image (continuous_norm.comp (continuous_X f))).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

private lemma isOpen_forall_mem_compact {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) {U : Set (P × T)} (hU : IsOpen U) :
    IsOpen {p : P | ∀ t ∈ K, (p, t) ∈ U} := by
  rw [isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  have hsub : ({p₀} : Set P) ×ˢ K ⊆ U := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hp' : p = p₀ := Set.mem_singleton_iff.mp hp
    rw [hp']
    exact hp₀ t ht
  rcases generalized_tube_lemma isCompact_singleton hK hU hsub with
    ⟨W, V, hW, _, hp₀W, hKV, hWV⟩
  refine ⟨W, ?_, hW, hp₀W rfl⟩
  intro p hp t ht
  exact hWV ⟨hp, hKV ht⟩

private lemma isClosed_exists_mem_compact {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) {F : Set (P × T)} (hF : IsClosed F) :
    IsClosed {p : P | ∃ t ∈ K, (p, t) ∈ F} := by
  rw [← isOpen_compl_iff]
  have heq : {p : P | ∃ t ∈ K, (p, t) ∈ F}ᶜ = {p : P | ∀ t ∈ K, (p, t) ∈ Fᶜ} := by
    ext p
    simp
  rw [heq]
  exact isOpen_forall_mem_compact hK hF.isOpen_compl

theorem measurable_traceRadius {w : ℝ} (hw : 0 ≤ w) :
    Measurable (traceRadius w) := by
  refine measurable_of_Iio fun c => ?_
  have heq : traceRadius w ⁻¹' Set.Iio c = {f : Ω | ∀ t ∈ Set.Icc (0 : ℝ) w, ‖X f t‖ < c} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, traceRadius]
    have hcomp : IsCompact ((fun t => ‖X f t‖) '' Set.Icc (0 : ℝ) w) :=
      isCompact_Icc.image (continuous_norm.comp (continuous_X f))
    have hne : ((fun t => ‖X f t‖) '' Set.Icc (0 : ℝ) w).Nonempty :=
      ⟨‖X f 0‖, 0, ⟨le_rfl, hw⟩, rfl⟩
    constructor
    · intro hlt t ht
      exact lt_of_le_of_lt (le_csSup hcomp.bddAbove ⟨t, ht, rfl⟩) hlt
    · intro hall
      rcases hcomp.isClosed.csSup_mem hne hcomp.bddAbove with ⟨t, ht, hteq⟩
      rw [← hteq]
      exact hall t ht
  rw [heq]
  have hU : IsOpen {p : Ω × ℝ | ‖X p.1 p.2‖ < c} :=
    isOpen_lt (continuous_norm.comp continuous_X_uncurry) continuous_const
  exact (isOpen_forall_mem_compact isCompact_Icc hU).measurableSet

/-! ### Part 2: Rational points and rational open balls in `ℂ` -/

private abbrev RatBall := (ℚ × ℚ) × ℚ

private def ratToC (q : ℚ × ℚ) : ℂ :=
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private def ratBall (b : RatBall) : Set ℂ :=
  Metric.ball (ratToC b.1) (b.2 : ℝ)

private def ratClosedBall (b : RatBall) : Set ℂ :=
  Metric.closedBall (ratToC b.1) (b.2 : ℝ)

private def ratBallUnion (B : Finset RatBall) : Set ℂ :=
  ⋃ b ∈ B, ratBall b

private lemma isOpen_ratBallUnion (B : Finset RatBall) : IsOpen (ratBallUnion B) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

private lemma exists_ratToC_dist_lt (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, dist (ratToC q) z < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_rat_btwn (sub_lt_self z.re hε2) with ⟨q₁, hq₁1, hq₁2⟩
  rcases exists_rat_btwn (sub_lt_self z.im hε2) with ⟨q₂, hq₂1, hq₂2⟩
  refine ⟨(q₁, q₂), ?_⟩
  rw [Complex.dist_eq]
  have hdecomp : ratToC (q₁, q₂) - z =
      (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ratToC]
  rw [hdecomp]
  calc ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := by
        have h1 : |(q₁ : ℝ) - z.re| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have h2 : |(q₂ : ℝ) - z.im| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
    _ = ε := add_halves ε

private lemma exists_ratBall_in_open {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ b : RatBall, 0 < (b.2 : ℝ) ∧ z ∈ ratBall b ∧ ratClosedBall b ⊆ O := by
  rcases Metric.isOpen_iff.mp hO z hz with ⟨ε, hε, hball⟩
  rcases exists_rat_btwn (show (0 : ℝ) < ε / 3 by linarith) with ⟨r, hr0, hrε⟩
  rcases exists_ratToC_dist_lt z hr0 with ⟨q, hq⟩
  refine ⟨(q, r), hr0, ?_, ?_⟩
  · simpa [ratBall, Metric.mem_ball, dist_comm] using hq
  · intro w hw
    apply hball
    rw [Metric.mem_ball]
    have hw' : dist w (ratToC q) ≤ (r : ℝ) := by simpa [ratClosedBall, Metric.mem_closedBall] using hw
    calc dist w z ≤ dist w (ratToC q) + dist (ratToC q) z := dist_triangle _ _ _
      _ < (r : ℝ) + (r : ℝ) := add_lt_add_of_le_of_lt hw' hq
      _ < ε := by linarith

private lemma exists_ratBallUnion_cover {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ B : Finset RatBall, K ⊆ ratBallUnion B ∧ ratBallUnion B ⊆ O := by
  have hcov : K ⊆ ⋃ b : {b : RatBall // ratBall b ⊆ O}, ratBall b.1 := by
    intro z hz
    rcases exists_ratBall_in_open hO (hKO hz) with ⟨b, _, hzb, hbO⟩
    exact Set.mem_iUnion.mpr ⟨⟨b, Metric.ball_subset_closedBall.trans hbO⟩, hzb⟩
  rcases hK.elim_finite_subcover (fun b : {b : RatBall // ratBall b ⊆ O} => ratBall b.1)
    (fun _ => Metric.isOpen_ball) hcov with ⟨t, ht⟩
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro z hz
    rcases Set.mem_iUnion₂.mp (ht hz) with ⟨b, hbt, hzb⟩
    exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image_of_mem Subtype.val hbt, hzb⟩
  · intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨b, hb, hzb⟩
    rcases Finset.mem_image.mp hb with ⟨b', _, rfl⟩
    exact b'.2 hzb

private lemma ball_inter_ball_nonempty {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdist : dist z₁ z₂ < r₁ + r₂) :
    (Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂).Nonempty := by
  set t : ℝ := r₁ / (r₁ + r₂)
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have ht0 : 0 < t := div_pos hr₁ hsum
  have h1t : 1 - t = r₂ / (r₁ + r₂) := by
    dsimp only [t]
    field_simp [hsum.ne']
    ring
  have h1t0 : 0 < 1 - t := by rw [h1t]; exact div_pos hr₂ hsum
  refine ⟨((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂, ?_, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ - z₁ = (t : ℂ) * (z₂ - z₁) := by
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      ← Complex.dist_eq, dist_comm]
    calc t * dist z₁ z₂ < t * (r₁ + r₂) := mul_lt_mul_of_pos_left hdist ht0
      _ = r₁ := div_mul_cancel₀ r₁ hsum.ne'
  · rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ - z₂ = ((1 - t : ℝ) : ℂ) * (z₁ - z₂) := by
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1t0, ← Complex.dist_eq]
    calc (1 - t) * dist z₁ z₂ < (1 - t) * (r₁ + r₂) := mul_lt_mul_of_pos_left hdist h1t0
      _ = r₂ := by rw [h1t, div_mul_cancel₀ r₂ hsum.ne']

/-! ### Part 3: Ball-chain characterization of `connectedComponentIn` and Borel `KSet` -/

private def IsBallChain : List RatBall → Prop
  | [] => False
  | [c] => 0 < (c.2 : ℝ)
  | c₁ :: c₂ :: rest =>
      0 < (c₁.2 : ℝ) ∧
      dist (ratToC c₁.1) (ratToC c₂.1) < (c₁.2 : ℝ) + (c₂.2 : ℝ) ∧
      IsBallChain (c₂ :: rest)

private lemma isBallChain_pos {L : List RatBall} (hL : IsBallChain L) :
    ∀ c ∈ L, 0 < (c.2 : ℝ) := by
  induction L with
  | nil => exact hL.elim
  | cons c₁ tail ih =>
    cases tail with
    | nil =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hL
    | cons c₂ rest =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hL.1
      · exact ih hL.2.2 c hmem

private lemma isBallChain_append_singleton {L : List RatBall} (hL : IsBallChain L)
    {c_last b : RatBall} (hlast : L.getLast? = some c_last)
    (hb : 0 < (b.2 : ℝ))
    (hdist : dist (ratToC c_last.1) (ratToC b.1) < (c_last.2 : ℝ) + (b.2 : ℝ)) :
    IsBallChain (L ++ [b]) := by
  induction L with
  | nil => exact hL.elim
  | cons c₁ tail ih =>
    cases tail with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨hL, hdist, hb⟩
    | cons c₂ rest =>
      have hlast' : (c₂ :: rest).getLast? = some c_last := by
        simpa [List.getLast?_cons_cons] using hlast
      exact ⟨hL.1, hL.2.1, ih hL.2.2 hlast'⟩

private lemma isPreconnected_ballChain {L : List RatBall} (hL : IsBallChain L) :
    IsPreconnected (⋃ c ∈ L, ratBall c) := by
  induction L with
  | nil => exact hL.elim
  | cons c₁ tail ih =>
    cases tail with
    | nil =>
      have heq : (⋃ c ∈ [c₁], ratBall c) = ratBall c₁ := by ext z; simp
      rw [heq]
      exact (convex_ball (ratToC c₁.1) (c₁.2 : ℝ)).isPreconnected
    | cons c₂ rest =>
      have heq : (⋃ c ∈ c₁ :: c₂ :: rest, ratBall c) =
          ratBall c₁ ∪ (⋃ c ∈ c₂ :: rest, ratBall c) := by
        ext z
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨c, rfl | hc, hzc⟩
          · exact Or.inl hzc
          · exact Or.inr ⟨c, hc, hzc⟩
        · rintro (hz | ⟨c, hc, hzc⟩)
          · exact ⟨c₁, Or.inl rfl, hz⟩
          · exact ⟨c, Or.inr hc, hzc⟩
      rw [heq]
      have hpc1 : IsPreconnected (ratBall c₁) := (convex_ball _ _).isPreconnected
      have hpc2 : IsPreconnected (⋃ c ∈ c₂ :: rest, ratBall c) := ih hL.2.2
      have hr₂ : 0 < (c₂.2 : ℝ) := isBallChain_pos hL.2.2 c₂ List.mem_cons_self
      rcases ball_inter_ball_nonempty hL.1 hr₂ hL.2.1 with ⟨p, hp1, hp2⟩
      exact hpc1.union p hp1 (Set.mem_iUnion₂.mpr ⟨c₂, List.mem_cons_self, hp2⟩) hpc2

private def ChainReach (O : Set ℂ) (y z : ℂ) : Prop :=
  ∃ L : List RatBall,
    IsBallChain L ∧
    (∀ c ∈ L, ratClosedBall c ⊆ O) ∧
    (match L.head? with | some c => y ∈ ratBall c | none => False) ∧
    (match L.getLast? with | some c => z ∈ ratBall c | none => False)

private lemma connectedComponentIn_eq_chainReach {O : Set ℂ} (hO : IsOpen O) {y : ℂ} (hy : y ∈ O) :
    connectedComponentIn O y = {z ∈ O | ChainReach O y z} := by
  set W : Set ℂ := {z ∈ O | ChainReach O y z}
  have hyW : y ∈ W := by
    refine ⟨hy, ?_⟩
    rcases exists_ratBall_in_open hO hy with ⟨b, hb0, hyb, hbO⟩
    refine ⟨[b], hb0, ?_, ?_, ?_⟩
    · intro c hc; rw [List.mem_singleton.mp hc]; exact hbO
    · simpa using hyb
    · simpa using hyb
  have hball_dichot : ∀ z₀ ∈ O, ∃ b : RatBall,
      z₀ ∈ ratBall b ∧ ratBall b ⊆ O ∧ (ratBall b ⊆ W ∨ ratBall b ⊆ O \ W) := by
    intro z₀ hz₀
    rcases exists_ratBall_in_open hO hz₀ with ⟨b, hb0, hz₀b, hbO⟩
    have hbO' : ratBall b ⊆ O := Metric.ball_subset_closedBall.trans hbO
    refine ⟨b, hz₀b, hbO', ?_⟩
    by_cases hhit : (ratBall b ∩ W).Nonempty
    · left
      rcases hhit with ⟨z₁, hz₁b, _, L, hL, hLO, hhead, hlast⟩
      cases hgl : L.getLast? with
      | none => rw [hgl] at hlast; exact hlast.elim
      | some c_last =>
        rw [hgl] at hlast
        have hdist : dist (ratToC c_last.1) (ratToC b.1) < (c_last.2 : ℝ) + (b.2 : ℝ) := by
          have h1 : dist z₁ (ratToC c_last.1) < (c_last.2 : ℝ) := by
            simpa [ratBall, Metric.mem_ball] using hlast
          have h2 : dist z₁ (ratToC b.1) < (b.2 : ℝ) := by
            simpa [ratBall, Metric.mem_ball] using hz₁b
          calc dist (ratToC c_last.1) (ratToC b.1)
              ≤ dist (ratToC c_last.1) z₁ + dist z₁ (ratToC b.1) := dist_triangle _ _ _
            _ = dist z₁ (ratToC c_last.1) + dist z₁ (ratToC b.1) := by rw [dist_comm]
            _ < (c_last.2 : ℝ) + (b.2 : ℝ) := add_lt_add h1 h2
        have hL' : IsBallChain (L ++ [b]) := isBallChain_append_singleton hL hgl hb0 hdist
        have hneL : L ≠ [] := by intro h; rw [h] at hL; exact hL
        intro z hz
        refine ⟨hbO' hz, L ++ [b], hL', ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with hcL | hcb
          · exact hLO c hcL
          · rw [List.mem_singleton.mp hcb]; exact hbO
        · rw [List.head?_append_of_ne_nil _ hneL]
          exact hhead
        · simp [hz]
    · right
      intro z hz
      exact ⟨hbO' hz, fun hzW => hhit ⟨z, hz, hzW⟩⟩
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro z₀ hz₀
    rcases hball_dichot z₀ hz₀.1 with ⟨b, hz₀b, _, hsub | hsub⟩
    · exact ⟨ratBall b, hsub, Metric.isOpen_ball, hz₀b⟩
    · exact ((hsub hz₀b).2 hz₀).elim
  have hOW_open : IsOpen (O \ W) := by
    rw [isOpen_iff_forall_mem_open]
    intro z₀ hz₀
    rcases hball_dichot z₀ hz₀.1 with ⟨b, hz₀b, _, hsub | hsub⟩
    · exact (hz₀.2 (hsub hz₀b)).elim
    · exact ⟨ratBall b, hsub, Metric.isOpen_ball, hz₀b⟩
  apply Set.Subset.antisymm
  · intro z hz
    have hcc_conn : IsPreconnected (connectedComponentIn O y) :=
      (isConnected_connectedComponentIn_iff.mpr hy).isPreconnected
    have hcc_sub : connectedComponentIn O y ⊆ W ∪ (O \ W) := by
      intro p hp
      have hpO : p ∈ O := connectedComponentIn_subset O y hp
      by_cases hpW : p ∈ W
      · exact Or.inl hpW
      · exact Or.inr ⟨hpO, hpW⟩
    by_contra hzW
    have hzOW : z ∈ O \ W := ⟨connectedComponentIn_subset O y hz, hzW⟩
    rcases hcc_conn W (O \ W) hW_open hOW_open hcc_sub
      ⟨y, mem_connectedComponentIn hy, hyW⟩ ⟨z, hz, hzOW⟩ with ⟨p, _, hpW, _, hpNW⟩
    exact hpNW hpW
  · rintro z ⟨_, L, hL, hLO, hhead, hlast⟩
    cases hhd : L.head? with
    | none => rw [hhd] at hhead; exact hhead.elim
    | some c_hd =>
      cases hgl : L.getLast? with
      | none => rw [hgl] at hlast; exact hlast.elim
      | some c_gl =>
        rw [hhd] at hhead
        rw [hgl] at hlast
        have hsubO : (⋃ c ∈ L, ratBall c) ⊆ O := by
          intro p hp
          rcases Set.mem_iUnion₂.mp hp with ⟨c, hcL, hpc⟩
          exact hLO c hcL (Metric.ball_subset_closedBall hpc)
        have hyU : y ∈ ⋃ c ∈ L, ratBall c :=
          Set.mem_iUnion₂.mpr ⟨c_hd, List.mem_of_head? hhd, hhead⟩
        have hzU : z ∈ ⋃ c ∈ L, ratBall c :=
          Set.mem_iUnion₂.mpr ⟨c_gl, List.mem_of_getLast? hgl, hlast⟩
        exact (isPreconnected_ballChain hL).subset_connectedComponentIn hyU hsubO hzU

private lemma isOpen_connectedComponentIn_complex {O : Set ℂ} (hO : IsOpen O) (y : ℂ) :
    IsOpen (connectedComponentIn O y) := by
  by_cases hy : y ∈ O
  · rw [connectedComponentIn_eq_chainReach hO hy]
    rw [isOpen_iff_forall_mem_open]
    rintro z₀ ⟨hz₀O, L, hL, hLO, hhead, hlast⟩
    cases hgl : L.getLast? with
    | none => rw [hgl] at hlast; exact hlast.elim
    | some c_last =>
      rw [hgl] at hlast
      refine ⟨ratBall c_last, ?_, Metric.isOpen_ball, hlast⟩
      intro z hz
      refine ⟨hLO c_last (List.mem_of_getLast? hgl) (Metric.ball_subset_closedBall hz),
        L, hL, hLO, hhead, ?_⟩
      simpa [hgl] using hz
  · rw [connectedComponentIn_eq_empty hy]
    exact isOpen_empty

private def NotBuriedRat (S : Set ℂ) (x : ℂ) : Prop :=
  ∃ q₀ : ℚ × ℚ, ratToC q₀ ∉ S ∧
    ∀ k : ℕ, ∃ L : List RatBall,
      IsBallChain L ∧
      (∀ c ∈ L, ratClosedBall c ⊆ Sᶜ) ∧
      (match L.head? with | some c => ratToC q₀ ∈ ratBall c | none => False) ∧
      (match L.getLast? with
        | some c => dist (ratToC c.1) x < (c.2 : ℝ) + 1 / (k + 1 : ℝ)
        | none => False)

private lemma mem_KSet_iff_not_notBuriedRat {S : Set ℂ} (hS : IsClosed S) {x : ℂ} (hx : x ∈ S) :
    x ∈ KSet S ↔ ¬ NotBuriedRat S x := by
  have hO : IsOpen Sᶜ := hS.isOpen_compl
  simp only [KSet, Set.mem_sdiff, Set.mem_ofPred_eq, hx, true_and]
  apply not_congr
  constructor
  · rintro ⟨y, hy, hxf⟩
    have hyO : y ∈ Sᶜ := hy
    have hU_open : IsOpen (connectedComponentIn Sᶜ y) := isOpen_connectedComponentIn_complex hO y
    rcases Metric.isOpen_iff.mp hU_open y (mem_connectedComponentIn hyO) with ⟨ε, hε, hball⟩
    rcases exists_ratToC_dist_lt y hε with ⟨q₀, hq₀⟩
    have hq₀U : ratToC q₀ ∈ connectedComponentIn Sᶜ y := hball (by simpa [Metric.mem_ball] using hq₀)
    have hq₀O : ratToC q₀ ∈ Sᶜ := connectedComponentIn_subset Sᶜ y hq₀U
    have hcc_eq : connectedComponentIn Sᶜ (ratToC q₀) = connectedComponentIn Sᶜ y :=
      (connectedComponentIn_eq hq₀U).symm
    refine ⟨q₀, hq₀O, fun k => ?_⟩
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hxcl : x ∈ closure (connectedComponentIn Sᶜ (ratToC q₀)) := by
      rw [hcc_eq]; exact hxf.1
    rcases Metric.mem_closure_iff.mp hxcl (1 / (k + 1 : ℝ)) hpos with ⟨z, hzU, hzx⟩
    rw [connectedComponentIn_eq_chainReach hO hq₀O] at hzU
    rcases hzU.2 with ⟨L, hL, hLO, hhead, hlast⟩
    refine ⟨L, hL, hLO, hhead, ?_⟩
    cases hgl : L.getLast? with
    | none => rw [hgl] at hlast; exact hlast.elim
    | some c_last =>
      rw [hgl] at hlast
      have hzc : dist z (ratToC c_last.1) < (c_last.2 : ℝ) := by
        simpa [ratBall, Metric.mem_ball] using hlast
      calc dist (ratToC c_last.1) x
          ≤ dist (ratToC c_last.1) z + dist z x := dist_triangle _ _ _
        _ = dist z (ratToC c_last.1) + dist x z := by rw [dist_comm (ratToC c_last.1) z, dist_comm z x]
        _ < (c_last.2 : ℝ) + 1 / (k + 1 : ℝ) := add_lt_add hzc hzx
  · rintro ⟨q₀, hq₀, hchain⟩
    refine ⟨ratToC q₀, hq₀, ?_⟩
    have hU_open : IsOpen (connectedComponentIn Sᶜ (ratToC q₀)) :=
      isOpen_connectedComponentIn_complex hO (ratToC q₀)
    have hx_not_in : x ∉ interior (connectedComponentIn Sᶜ (ratToC q₀)) := by
      rw [hU_open.interior_eq]
      intro hxU
      exact connectedComponentIn_subset Sᶜ (ratToC q₀) hxU hx
    refine ⟨?_, hx_not_in⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
    rcases hchain k with ⟨L, hL, hLO, hhead, hlast⟩
    cases hgl : L.getLast? with
    | none => rw [hgl] at hlast; exact hlast.elim
    | some c_last =>
      rw [hgl] at hlast
      have hrc : 0 < (c_last.2 : ℝ) := isBallChain_pos hL c_last (List.mem_of_getLast? hgl)
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      rcases ball_inter_ball_nonempty hrc hpos hlast with ⟨z, hzc, hzx⟩
      refine ⟨z, ?_, lt_trans (by simpa [Metric.mem_ball, dist_comm] using hzx) hk⟩
      rw [connectedComponentIn_eq_chainReach hO hq₀]
      refine ⟨hLO c_last (List.mem_of_getLast? hgl) (Metric.ball_subset_closedBall hzc),
        L, hL, hLO, hhead, ?_⟩
      rw [hgl]
      exact hzc

private lemma measurableSet_notBuriedRat {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ} {f : P → Ω} (hf : Continuous f)
    {u : P → ℝ} (hu : Continuous u) :
    MeasurableSet {p : P | NotBuriedRat (T (f p) w) (X (f p) (u p))} := by
  have heq : {p : P | NotBuriedRat (T (f p) w) (X (f p) (u p))} =
      ⋃ q₀ : ℚ × ℚ, {p : P | ratToC q₀ ∉ T (f p) w} ∩
        ⋂ k : ℕ, ⋃ L : List RatBall,
          {p : P | IsBallChain L} ∩
          {p : P | ∀ c ∈ L, ratClosedBall c ⊆ (T (f p) w)ᶜ} ∩
          {p : P | match L.head? with | some c => ratToC q₀ ∈ ratBall c | none => False} ∩
          {p : P | match L.getLast? with
            | some c => dist (ratToC c.1) (X (f p) (u p)) < (c.2 : ℝ) + 1 / (k + 1 : ℝ)
            | none => False} := by
    ext p
    simp only [NotBuriedRat, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨q₀, hq₀, hk⟩
      refine ⟨q₀, hq₀, fun k => ?_⟩
      rcases hk k with ⟨L, h1, h2, h3, h4⟩
      exact ⟨L, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    · rintro ⟨q₀, hq₀, hk⟩
      refine ⟨q₀, hq₀, fun k => ?_⟩
      rcases hk k with ⟨L, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      exact ⟨L, h1, h2, h3, h4⟩
  rw [heq]
  have hX_cont : Continuous (fun q : P × ℝ => X (f q.1) q.2) :=
    continuous_X_uncurry.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have hXu_cont : Continuous (fun p : P => X (f p) (u p)) :=
    continuous_X_uncurry.comp (hf.prodMk hu)
  refine MeasurableSet.iUnion fun q₀ => MeasurableSet.inter ?_ (MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun L => ?_)
  · have hopen : IsOpen {p : P | ratToC q₀ ∉ T (f p) w} := by
      have hset : {p : P | ratToC q₀ ∉ T (f p) w} =
          {p : P | ∀ t ∈ Set.Icc (0 : ℝ) w, X (f p) t ≠ ratToC q₀} := by
        ext p
        simp [T]
      rw [hset]
      exact isOpen_forall_mem_compact isCompact_Icc (isOpen_ne_fun hX_cont continuous_const)
    exact hopen.measurableSet
  · refine (((MeasurableSet.const _).inter ?_).inter (MeasurableSet.const _)).inter ?_
    · have hset : {p : P | ∀ c ∈ L, ratClosedBall c ⊆ (T (f p) w)ᶜ} =
          ⋂ c ∈ L, {p : P | ∀ t ∈ Set.Icc (0 : ℝ) w, X (f p) t ∈ (ratClosedBall c)ᶜ} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, T]
        constructor
        · intro h c hc t ht hmem
          exact h c hc hmem ⟨t, ht, rfl⟩
        · rintro h c hc z hz ⟨t, ht, rfl⟩
          exact h c hc t ht hz
      rw [hset]
      refine MeasurableSet.biInter (Set.to_countable _) fun c _ => ?_
      have hU : IsOpen {q : P × ℝ | X (f q.1) q.2 ∈ (ratClosedBall c)ᶜ} :=
        Metric.isClosed_closedBall.isOpen_compl.preimage hX_cont
      exact (isOpen_forall_mem_compact isCompact_Icc hU).measurableSet
    · cases hgl : L.getLast? with
      | none => exact MeasurableSet.const False
      | some c =>
        exact (isOpen_lt (continuous_const.dist hXu_cont) continuous_const).measurableSet

/-! ### Part 4: Rational finite separation and Compact Intersection Equivalence -/

private def thickC (C : Set ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | Metric.infDist z C ≤ ε}

private def RatFinSep (S A B : Set ℂ) (n : ℕ) : Prop :=
  ∀ M : ℕ, ∃ (Q : Finset (ℚ × ℚ)) (U_rat V_rat : Finset RatBall),
    Q.card < n ∧
    Disjoint (ratBallUnion U_rat) (ratBallUnion V_rat) ∧
    S \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))) ⊆
      ratBallUnion U_rat ∪ ratBallUnion V_rat ∧
    A ∩ (S \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ)))) ⊆ ratBallUnion U_rat ∧
    B ∩ (S \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ)))) ⊆ ratBallUnion V_rat

private def RatHit (S : Set ℂ) (x : ℂ) (C : Set ℂ) : Prop :=
  x ∈ C ∨ ∀ k n : ℕ,
    ¬ RatFinSep S (Metric.closedBall x (1 / (k + 1 : ℝ))) (thickC C (1 / (k + 1 : ℝ))) n

private lemma local_path_connected_image_Icc {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℝ}
    {F_lim : Finset ℂ} {z : ℂ} (hz : z ∈ γ '' Set.Icc (0 : ℝ) w \ (F_lim : Set ℂ)) :
    ∃ δ > 0, ∀ w₁ ∈ Metric.ball z δ ∩ (γ '' Set.Icc (0 : ℝ) w \ (F_lim : Set ℂ)),
      JoinedIn (γ '' Set.Icc (0 : ℝ) w \ (F_lim : Set ℂ)) z w₁ := by
  set I : Set ℝ := Set.Icc (0 : ℝ) w
  set X₀ : Set ℂ := γ '' I \ (F_lim : Set ℂ)
  have hF_closed : IsClosed (F_lim : Set ℂ) := F_lim.finite_toSet.isClosed
  rcases Metric.isOpen_iff.mp hF_closed.isOpen_compl z hz.2 with ⟨ρ, hρ, hball_ρ⟩
  have huc : UniformContinuousOn γ I :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc ρ hρ with ⟨η, hη, hη_dist⟩
  set A : Set ℝ := {t ∈ I | ∀ s ∈ I, γ s = z → η ≤ dist t s}
  have hA_closed : IsClosed A := by
    have heq : A = I ∩ ⋂ s ∈ {s ∈ I | γ s = z}, {t : ℝ | η ≤ dist t s} := by
      ext t; simp [A]
    rw [heq]
    refine isClosed_Icc.inter (isClosed_biInter fun s _ => ?_)
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hA_comp : IsCompact A := isCompact_Icc.of_isClosed_subset hA_closed (fun t ht => ht.1)
  have hγA_closed : IsClosed (γ '' A) := (hA_comp.image hγ).isClosed
  have hz_not_γA : z ∉ γ '' A := by
    rintro ⟨t, htA, htz⟩
    have := htA.2 t htA.1 htz
    rw [dist_self] at this
    linarith
  rcases Metric.isOpen_iff.mp hγA_closed.isOpen_compl z hz_not_γA with ⟨δ, hδ, hball_δ⟩
  refine ⟨δ, hδ, ?_⟩
  rintro w₁ ⟨hw₁_ball, ⟨t, htI, rfl⟩, _⟩
  have ht_not_A : t ∉ A := fun htA => hball_δ hw₁_ball ⟨t, htA, rfl⟩
  have hex : ∃ s ∈ I, γ s = z ∧ dist t s < η := by
    by_contra hall
    push Not at hall
    exact ht_not_A ⟨htI, hall⟩
  rcases hex with ⟨s, hsI, hsz, hts⟩
  let α : Path z (γ t) :=
    { toFun := fun u => γ ((1 - (u : ℝ)) * s + (u : ℝ) * t)
      continuous_toFun := by
        refine hγ.comp ?_
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      source' := by simp [hsz]
      target' := by simp }
  refine ⟨α, fun u => ?_⟩
  set τ : ℝ := (1 - (u : ℝ)) * s + (u : ℝ) * t
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hτI : τ ∈ I := by
    constructor
    · nlinarith [hsI.1, htI.1]
    · nlinarith [hsI.2, htI.2]
  have hτs : dist τ s < η := by
    rw [Real.dist_eq]
    have hdiff : τ - s = (u : ℝ) * (t - s) := by dsimp only [τ]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hu0]
    calc (u : ℝ) * |t - s| ≤ 1 * |t - s| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
      _ = dist t s := by rw [one_mul, Real.dist_eq]
      _ < η := hts
  have hγτ_ball : γ τ ∈ Metric.ball z ρ := by
    rw [Metric.mem_ball, ← hsz]
    exact hη_dist τ hτI s hsI hτs
  exact ⟨⟨τ, hτI, rfl⟩, hball_ρ hγτ_ball⟩

private lemma finSep_of_ratFinSep_image_Icc {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℝ}
    {x y : ℂ} {C : Set ℂ} {ε : ℝ} (hyC : y ∈ C) {n : ℕ}
    (hrat : RatFinSep (γ '' Set.Icc (0 : ℝ) w) (Metric.closedBall x ε) (thickC C ε) n) :
    FinSep (γ '' Set.Icc (0 : ℝ) w) (Metric.ball x ε) (Metric.ball y ε) n := by
  set S : Set ℂ := γ '' Set.Icc (0 : ℝ) w
  have hS_comp : IsCompact S := isCompact_Icc.image hγ
  rcases hS_comp.isBounded.subset_closedBall (0 : ℂ) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hSR : S ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  cases n with
  | zero =>
    rcases hrat 0 with ⟨Q, _, _, hcard, _⟩
    omega
  | succ m =>
    choose Q U_rat V_rat hcard hdisj hcov hA hB using hrat
    let Qf : ℕ → Finset (ℚ × ℚ) := fun M => (Q M).filter (fun q => ‖ratToC q‖ ≤ R + 2)
    have hQf_card : ∀ M, (Qf M).card ≤ m := fun M =>
      Nat.lt_succ_iff.mp ((Finset.card_filter_le _ _).trans_lt (hcard M))
    have hQf_sdiff : ∀ M,
        S \ (⋃ q ∈ Qf M, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))) =
        S \ (⋃ q ∈ Q M, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))) := by
      intro M
      ext z
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Qf, Finset.mem_filter]
      refine and_congr_right fun hzS => ⟨fun h q hq hzb => ?_, fun h q hq => h q hq.1⟩
      by_cases hnorm : ‖ratToC q‖ ≤ R + 2
      · exact h q ⟨hq, hnorm⟩ hzb
      · push Not at hnorm
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hSR hzS
        have hdz : dist z (ratToC q) < 1 / (M + 1 : ℝ) := by simpa [Metric.mem_ball] using hzb
        have hle1 : (1 : ℝ) / (M + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have htri : ‖ratToC q‖ ≤ ‖z‖ + dist z (ratToC q) := by
          rw [dist_comm, Complex.dist_eq]
          calc ‖ratToC q‖ = ‖z + (ratToC q - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖ratToC q - z‖ := norm_add_le _ _
        linarith
    let z_out : ℂ := ((R + 3 : ℝ) : ℂ)
    have hz_out_mem : z_out ∈ Metric.closedBall (0 : ℂ) (R + 3) := by
      simp only [z_out, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
    let pSeq : ℕ → Fin m → ℂ := fun M i =>
      if h : i.1 < (Qf M).toList.length then ratToC ((Qf M).toList[i.1]'h) else z_out
    have hpSeq_mem : ∀ M, pSeq M ∈ Set.univ.pi (fun _ : Fin m => Metric.closedBall (0 : ℂ) (R + 3)) := by
      intro M i _
      dsimp only [pSeq]
      split_ifs with h
      · have hmem : ((Qf M).toList[i.1]'h) ∈ Qf M :=
          Finset.mem_toList.mp (List.getElem_mem h)
        have hnorm : ‖ratToC ((Qf M).toList[i.1]'h)‖ ≤ R + 2 := (Finset.mem_filter.mp hmem).2
        simp only [Metric.mem_closedBall, dist_zero_right]
        linarith
      · exact hz_out_mem
    have hpSeq_cover : ∀ M, ∀ q ∈ Qf M, ∃ i : Fin m, ratToC q = pSeq M i := by
      intro M q hq
      have hmemL : q ∈ (Qf M).toList := Finset.mem_toList.mpr hq
      rcases List.mem_iff_getElem.mp hmemL with ⟨k, hk, hqk⟩
      have hkm : k < m := by
        have hlen : (Qf M).toList.length = (Qf M).card := Finset.length_toList _
        have hcm : (Qf M).card ≤ m := hQf_card M
        omega
      refine ⟨⟨k, hkm⟩, ?_⟩
      dsimp only [pSeq]
      split_ifs
      rw [hqk]
    have hKpi : IsCompact (Set.univ.pi (fun _ : Fin m => Metric.closedBall (0 : ℂ) (R + 3))) :=
      isCompact_univ_pi fun _ => isCompact_closedBall _ _
    rcases hKpi.tendsto_subseq hpSeq_mem with ⟨p_lim, _, φ, hφ_mono, hφ_tendsto⟩
    set F_lim : Finset ℂ := Finset.univ.image p_lim
    have hF_card : F_lim.card < m + 1 := by
      calc F_lim.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
        _ < m + 1 := Nat.lt_succ_self m
    set X₀ : Set ℂ := S \ (F_lim : Set ℂ)
    have hno_join : ∀ a ∈ Metric.ball x ε ∩ X₀, ∀ b ∈ Metric.ball y ε ∩ X₀, ¬ JoinedIn X₀ a b := by
      rintro a ⟨ha_ball, _⟩ b ⟨hb_ball, _⟩ ⟨α, hα⟩
      set K : Set ℂ := Set.range α
      have hK_comp : IsCompact K := isCompact_range α.continuous
      have hK_conn : IsPreconnected K := isPreconnected_range α.continuous
      have hK_sub : K ⊆ X₀ := by
        rintro z ⟨u, rfl⟩
        exact hα u
      have hK_ne : K.Nonempty := ⟨a, 0, α.source⟩
      have hpos_i : ∀ i : Fin m, ∃ δ > 0, ∀ z ∈ K, δ ≤ dist z (p_lim i) := by
        intro i
        have hp_not : p_lim i ∉ K := fun hpK =>
          (hK_sub hpK).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem p_lim (Finset.mem_univ i)))
        rcases hK_comp.exists_infDist_eq_dist hK_ne (p_lim i) with ⟨z₀, hz₀K, hinf⟩
        have hpos : 0 < dist (p_lim i) z₀ := dist_pos.mpr fun heq => hp_not (heq ▸ hz₀K)
        refine ⟨dist (p_lim i) z₀, hpos, fun z hz => ?_⟩
        rw [dist_comm z (p_lim i), ← hinf]
        exact Metric.infDist_le_dist_of_mem hz
      choose δ_i hδ_pos hδ_le using hpos_i
      have hex_δ : ∃ δ > 0, ∀ i : Fin m, ∀ z ∈ K, δ ≤ dist z (p_lim i) := by
        by_cases hm0 : m = 0
        · refine ⟨1, zero_lt_one, fun i => ?_⟩
          exact (Nat.not_lt_zero i.1 (hm0 ▸ i.2)).elim
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
          set δ := Finset.inf' Finset.univ hne δ_i
          have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hδ_pos i
          refine ⟨δ, hδ, fun i z hz => (Finset.inf'_le δ_i (Finset.mem_univ i)).trans (hδ_le i z hz)⟩
      rcases hex_δ with ⟨δ, hδ, hδ_all⟩
      have hcoord : ∀ i : Fin m, Filter.Tendsto (fun r => pSeq (φ r) i) Filter.atTop (𝓝 (p_lim i)) :=
        fun i => (continuous_apply i).continuousAt.tendsto.comp hφ_tendsto
      have hev_i : ∀ i : Fin m, ∀ᶠ r in Filter.atTop, dist (pSeq (φ r) i) (p_lim i) < δ / 2 := by
        intro i
        exact (hcoord i).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
      have hev_all : ∀ᶠ r in Filter.atTop, ∀ i : Fin m, dist (pSeq (φ r) i) (p_lim i) < δ / 2 :=
        Filter.eventually_all.mpr hev_i
      rcases exists_nat_one_div_lt (half_pos hδ) with ⟨N₀, hN₀⟩
      have hev_N : ∀ᶠ r in Filter.atTop, N₀ ≤ φ r :=
        Filter.eventually_atTop.mpr ⟨N₀, fun r hr => hr.trans (hφ_mono.id_le r)⟩
      rcases (hev_all.and hev_N).exists with ⟨r, hr_dist, hr_N⟩
      set M := φ r
      have hK_miss : K ⊆ S \ (⋃ q ∈ Q M, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))) := by
        rw [← hQf_sdiff M]
        intro z hz
        refine ⟨(hK_sub hz).1, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        intro q hq hzb
        rcases hpSeq_cover M q hq with ⟨i, hqi⟩
        have h1 : δ ≤ dist z (p_lim i) := hδ_all i z hz
        have h2 : dist (pSeq M i) (p_lim i) < δ / 2 := hr_dist i
        have h3 : dist z (pSeq M i) < 1 / (M + 1 : ℝ) := by
          rw [← hqi]; simpa [Metric.mem_ball] using hzb
        have h4 : (1 : ℝ) / (M + 1 : ℝ) ≤ 1 / (N₀ + 1 : ℝ) := by
          gcongr
        have htri : dist z (p_lim i) ≤ dist z (pSeq M i) + dist (pSeq M i) (p_lim i) :=
          dist_triangle _ _ _
        linarith
      have hK_cov : K ⊆ ratBallUnion (U_rat M) ∪ ratBallUnion (V_rat M) :=
        hK_miss.trans (hcov M)
      have haU : a ∈ ratBallUnion (U_rat M) :=
        hA M ⟨Metric.ball_subset_closedBall ha_ball, hK_miss ⟨0, α.source⟩⟩
      have hbV : b ∈ ratBallUnion (V_rat M) := by
        have hb_thick : b ∈ thickC C ε := by
          change Metric.infDist b C ≤ ε
          exact (Metric.infDist_le_dist_of_mem hyC).trans (Metric.mem_ball.mp hb_ball).le
        exact hB M ⟨hb_thick, hK_miss ⟨1, α.target⟩⟩
      rcases hK_conn (ratBallUnion (U_rat M)) (ratBallUnion (V_rat M))
        (isOpen_ratBallUnion _) (isOpen_ratBallUnion _) hK_cov
        ⟨a, ⟨0, α.source⟩, haU⟩ ⟨b, ⟨1, α.target⟩, hbV⟩ with ⟨p, _, hpU, hpV⟩
      exact Set.disjoint_left.mp (hdisj M) hpU hpV
    set U₀ : Set ℂ := {z ∈ X₀ | ∃ a ∈ Metric.ball x ε ∩ X₀, JoinedIn X₀ a z}
    set V₀ : Set ℂ := X₀ \ U₀
    have hU₀_loc : ∀ z ∈ U₀, ∃ δ > 0, Metric.ball z δ ∩ V₀ = ∅ := by
      rintro z ⟨hzX, a, ha, haz⟩
      rcases local_path_connected_image_Icc hγ hzX with ⟨δ, hδ, hjoin⟩
      refine ⟨δ, hδ, Set.eq_empty_iff_forall_notMem.mpr fun w₁ ⟨hw₁b, hw₁X, hw₁nU⟩ => ?_⟩
      exact hw₁nU ⟨hw₁X, a, ha, haz.trans (hjoin w₁ ⟨hw₁b, hw₁X⟩)⟩
    have hV₀_loc : ∀ z ∈ V₀, ∃ ρ > 0, Metric.ball z ρ ∩ U₀ = ∅ := by
      rintro z ⟨hzX, hznU⟩
      rcases local_path_connected_image_Icc hγ hzX with ⟨ρ, hρ, hjoin⟩
      refine ⟨ρ, hρ, Set.eq_empty_iff_forall_notMem.mpr fun w₁ ⟨hw₁b, hw₁X, a, ha, haw₁⟩ => ?_⟩
      exact hznU ⟨hzX, a, ha, haw₁.trans (hjoin w₁ ⟨hw₁b, hw₁X⟩).symm⟩
    choose δU hδU_pos hδU_disj using hU₀_loc
    choose ρV hρV_pos hρV_disj using hV₀_loc
    set U : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ U₀), Metric.ball z (δU z hz / 2)
    set V : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ V₀), Metric.ball z (ρV z hz / 2)
    have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hV_open : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hUV_disj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro p hpU hpV
      rcases Set.mem_iUnion₂.mp hpU with ⟨z, hzU, hpz⟩
      rcases Set.mem_iUnion₂.mp hpV with ⟨w₁, hw₁V, hpw₁⟩
      have hdz : dist p z < δU z hzU / 2 := Metric.mem_ball.mp hpz
      have hdw : dist p w₁ < ρV w₁ hw₁V / 2 := Metric.mem_ball.mp hpw₁
      have hzw : dist z w₁ < δU z hzU / 2 + ρV w₁ hw₁V / 2 := by
        calc dist z w₁ ≤ dist z p + dist p w₁ := dist_triangle _ _ _
          _ = dist p z + dist p w₁ := by rw [dist_comm]
          _ < δU z hzU / 2 + ρV w₁ hw₁V / 2 := add_lt_add hdz hdw
      rcases le_total (ρV w₁ hw₁V) (δU z hzU) with hle | hle
      · have hmem : w₁ ∈ Metric.ball z (δU z hzU) ∩ V₀ :=
          ⟨by rw [Metric.mem_ball, dist_comm]; linarith, hw₁V⟩
        rw [hδU_disj z hzU] at hmem
        exact hmem
      · have hmem : z ∈ Metric.ball w₁ (ρV w₁ hw₁V) ∩ U₀ :=
          ⟨by rw [Metric.mem_ball]; linarith, hzU⟩
        rw [hρV_disj w₁ hw₁V] at hmem
        exact hmem
    have hU₀U : U₀ ⊆ U := fun z hz =>
      Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos (hδU_pos z hz))⟩
    have hV₀V : V₀ ⊆ V := fun z hz =>
      Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos (hρV_pos z hz))⟩
    refine ⟨F_lim, hF_card, U, V, hU_open, hV_open, hUV_disj, ?_, ?_, ?_⟩
    · intro z hzX
      by_cases hzU : z ∈ U₀
      · exact Or.inl (hU₀U hzU)
      · exact Or.inr (hV₀V ⟨hzX, hzU⟩)
    · rintro z ⟨hz_ball, hzX⟩
      exact hU₀U ⟨hzX, z, ⟨hz_ball, hzX⟩, JoinedIn.refl hzX⟩
    · rintro z ⟨hz_ball, hzX⟩
      refine hV₀V ⟨hzX, ?_⟩
      rintro ⟨_, a, ha, haz⟩
      exact hno_join a ha z ⟨hz_ball, hzX⟩ haz

private lemma ratFinSep_of_finSepSet {S A B : Set ℂ} (hS : IsCompact S) {F_tot : Finset ℂ}
    (hsep : FinSepSet S A B F_tot) :
    RatFinSep S A B (F_tot.card + 1) := by
  rcases hsep with ⟨U, V, hU, hV, hUV, hcov, hA, hB⟩
  intro M
  have hpos : (0 : ℝ) < 1 / (M + 1 : ℝ) := by positivity
  have hex_q : ∀ p : ℂ, ∃ q : ℚ × ℚ, dist (ratToC q) p < 1 / (M + 1 : ℝ) :=
    fun p => exists_ratToC_dist_lt p hpos
  choose q_of hq_of using hex_q
  let Q : Finset (ℚ × ℚ) := F_tot.image q_of
  have hQ_card : Q.card < F_tot.card + 1 :=
    Nat.lt_succ_of_le Finset.card_image_le
  set OQ : Set ℂ := ⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))
  have hOQ_open : IsOpen OQ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hF_sub_OQ : (F_tot : Set ℂ) ⊆ OQ := by
    intro p hp
    refine Set.mem_iUnion₂.mpr ⟨q_of p, Finset.mem_image_of_mem q_of (Finset.mem_coe.mp hp), ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact hq_of p
  set KM : Set ℂ := S \ OQ
  have hKM_comp : IsCompact KM := hS.diff hOQ_open
  have hKM_sub : KM ⊆ S \ (F_tot : Set ℂ) := fun z ⟨hzS, hzOQ⟩ => ⟨hzS, fun hzF => hzOQ (hF_sub_OQ hzF)⟩
  set KU : Set ℂ := KM ∩ U
  set KV : Set ℂ := KM ∩ V
  have hKU_eq : KU = KM \ V := by
    ext z
    simp only [KU, Set.mem_inter_iff, Set.mem_sdiff]
    refine and_congr_right fun hzKM => ⟨fun hzU hzV => Set.disjoint_left.mp hUV hzU hzV, fun hzV => ?_⟩
    exact (hcov (hKM_sub hzKM)).resolve_right hzV
  have hKV_eq : KV = KM \ U := by
    ext z
    simp only [KV, Set.mem_inter_iff, Set.mem_sdiff]
    refine and_congr_right fun hzKM => ⟨fun hzV hzU => Set.disjoint_left.mp hUV hzU hzV, fun hzU => ?_⟩
    exact (hcov (hKM_sub hzKM)).resolve_left hzU
  have hKU_comp : IsCompact KU := hKU_eq ▸ hKM_comp.diff hV
  have hKV_comp : IsCompact KV := hKV_eq ▸ hKM_comp.diff hU
  rcases exists_ratBallUnion_cover hKU_comp hU Set.inter_subset_right with ⟨U_rat, hU_cov, hU_sub⟩
  rcases exists_ratBallUnion_cover hKV_comp hV Set.inter_subset_right with ⟨V_rat, hV_cov, hV_sub⟩
  refine ⟨Q, U_rat, V_rat, hQ_card, hUV.mono hU_sub hV_sub, ?_, ?_, ?_⟩
  · intro z hzKM
    rcases hcov (hKM_sub hzKM) with hzU | hzV
    · exact Or.inl (hU_cov ⟨hzKM, hzU⟩)
    · exact Or.inr (hV_cov ⟨hzKM, hzV⟩)
  · rintro z ⟨hzA, hzKM⟩
    exact hU_cov ⟨hzKM, hA ⟨hzA, hKM_sub hzKM⟩⟩
  · rintro z ⟨hzB, hzKM⟩
    exact hV_cov ⟨hzKM, hB ⟨hzB, hKM_sub hzKM⟩⟩

private lemma finSepSet_of_disjoint_RSep {S C : Set ℂ} (hS : IsCompact S) (hC : IsCompact C)
    (hC_ne : C.Nonempty) {x : ℂ} (hx : x ∈ S) (hdisj : ¬ (RSep S x ∩ C).Nonempty) :
    ∃ k : ℕ, ∃ F_tot : Finset ℂ,
      FinSepSet S (Metric.closedBall x (1 / (k + 1 : ℝ))) (thickC C (1 / (k + 1 : ℝ))) F_tot := by
  have hx_notC : x ∉ C := fun hxC => hdisj ⟨x, ⟨hx, hx, Or.inl rfl⟩, hxC⟩
  set CS : Set ℂ := C ∩ S
  have hCS_comp : IsCompact CS := hC.inter hS
  have hsep_y : ∀ y ∈ CS, ∃ r > 0, ∃ F : Finset ℂ,
      FinSepSet S (Metric.ball x r) (Metric.ball y r) F := by
    intro y ⟨hyC, hyS⟩
    have hy_not : y ∉ RSep S x := fun hyR => hdisj ⟨y, hyR, hyC⟩
    have hxy : x ≠ y := fun heq => hx_notC (heq ▸ hyC)
    have hnot : ¬ ∀ r : ℝ, 0 < r → ∀ n : ℕ, ¬ FinSep S (Metric.ball x r) (Metric.ball y r) n := by
      intro hall
      exact hy_not ⟨hx, hyS, Or.inr hall⟩
    push Not at hnot
    rcases hnot with ⟨r, hr, _, F, _, hsep⟩
    exact ⟨r, hr, F, hsep⟩
  choose r_of hr_pos F_of hF_sep using fun y : CS => hsep_y y.1 y.2
  have hcov : CS ⊆ ⋃ y : CS, Metric.ball y.1 (r_of y) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  rcases hCS_comp.elim_finite_subcover (fun y : CS => Metric.ball y.1 (r_of y))
    (fun _ => Metric.isOpen_ball) hcov with ⟨I, hI⟩
  set WC : Set ℂ := ⋃ y ∈ I, Metric.ball y.1 (r_of y)
  have hWC_open : IsOpen WC := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hSW_comp : IsCompact (S \ WC) := hS.diff hWC_open
  have hex_δC : ∃ δC > 0, ∀ z ∈ S \ WC, δC ≤ Metric.infDist z C := by
    by_cases hne : (S \ WC).Nonempty
    · have hcont : ContinuousOn (fun z => Metric.infDist z C) (S \ WC) :=
        Metric.continuous_infDist_pt C |>.continuousOn
      rcases hSW_comp.exists_isMinOn hne hcont with ⟨z₀, hz₀, hmin⟩
      have hz₀_notC : z₀ ∉ C := fun hz₀C => hz₀.2 (hI ⟨hz₀C, hz₀.1⟩)
      have hpos : 0 < Metric.infDist z₀ C := by
        rw [lt_iff_le_and_ne]
        refine ⟨Metric.infDist_nonneg, fun h0 => ?_⟩
        exact hz₀_notC ((hC.isClosed.mem_iff_infDist_zero hC_ne).mpr h0.symm)
      exact ⟨Metric.infDist z₀ C, hpos, fun z hz => hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun z hz => by rw [hne] at hz; exact hz.elim⟩
  rcases hex_δC with ⟨δC, hδC, hδC_le⟩
  have hex_δ : ∃ δ > 0, δ ≤ δC ∧ ∀ y ∈ I, δ ≤ r_of y := by
    by_cases hIne : I.Nonempty
    · set δI := I.inf' hIne r_of
      have hδI : 0 < δI := (Finset.lt_inf'_iff hIne).mpr fun y _ => hr_pos y
      refine ⟨min δC δI, lt_min hδC hδI, min_le_left _ _, fun y hy =>
        (min_le_right _ _).trans (Finset.inf'_le r_of hy)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hIne
      exact ⟨δC, hδC, le_rfl, fun y hy => by rw [hIne] at hy; exact (Finset.notMem_empty _ hy).elim⟩
  rcases hex_δ with ⟨δ, hδ, hδ_C, hδ_I⟩
  rcases exists_nat_one_div_lt hδ with ⟨k, hk⟩
  set ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_lt_δ : ε < δ := hk
  choose U_of V_of hU_open hV_open hUV_disj hUV_cov hU_A hV_B using hF_sep
  let F_tot : Finset ℂ := I.biUnion F_of
  set U_tot : Set ℂ := ⋂ y ∈ I, U_of y
  set V_tot : Set ℂ := ⋃ y ∈ I, V_of y
  refine ⟨k, F_tot, U_tot, V_tot, isOpen_biInter_finset fun y _ => hU_open y,
    isOpen_biUnion fun y _ => hV_open y, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hzU hzV
    rcases Set.mem_iUnion₂.mp hzV with ⟨y, hyI, hzVy⟩
    exact Set.disjoint_left.mp (hUV_disj y) (Set.mem_iInter₂.mp hzU y hyI) hzVy
  · intro z ⟨hzS, hzF⟩
    by_cases hzV : z ∈ V_tot
    · exact Or.inr hzV
    · left
      refine Set.mem_iInter₂.mpr fun y hyI => ?_
      have hzFy : z ∉ (F_of y : Set ℂ) := fun h =>
        hzF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hyI, Finset.mem_coe.mp h⟩))
      exact (hUV_cov y ⟨hzS, hzFy⟩).resolve_right fun h =>
        hzV (Set.mem_iUnion₂.mpr ⟨y, hyI, h⟩)
  · rintro z ⟨hz_cb, hzS, hzF⟩
    refine Set.mem_iInter₂.mpr fun y hyI => ?_
    have hzFy : z ∉ (F_of y : Set ℂ) := fun h =>
      hzF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hyI, Finset.mem_coe.mp h⟩))
    have hz_ball : z ∈ Metric.ball x (r_of y) :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz_cb) (lt_of_lt_of_le hε_lt_δ (hδ_I y hyI))
    exact hU_A y ⟨hz_ball, hzS, hzFy⟩
  · rintro z ⟨hz_thick, hzS, hzF⟩
    have hzWC : z ∈ WC := by
      by_contra hnot
      have h1 : δC ≤ Metric.infDist z C := hδC_le z ⟨hzS, hnot⟩
      have h2 : Metric.infDist z C ≤ ε := hz_thick
      linarith
    rcases Set.mem_iUnion₂.mp hzWC with ⟨y, hyI, hzy⟩
    have hzFy : z ∉ (F_of y : Set ℂ) := fun h =>
      hzF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hyI, Finset.mem_coe.mp h⟩))
    exact Set.mem_iUnion₂.mpr ⟨y, hyI, hV_B y ⟨hzy, hzS, hzFy⟩⟩

private lemma RSep_inter_nonempty_iff_ratHit {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℝ}
    {x : ℂ} (hx : x ∈ γ '' Set.Icc (0 : ℝ) w) {C : Set ℂ} (hC : IsCompact C) (hC_ne : C.Nonempty) :
    (RSep (γ '' Set.Icc (0 : ℝ) w) x ∩ C).Nonempty ↔ RatHit (γ '' Set.Icc (0 : ℝ) w) x C := by
  set S : Set ℂ := γ '' Set.Icc (0 : ℝ) w
  have hS_comp : IsCompact S := isCompact_Icc.image hγ
  constructor
  · rintro ⟨y, hyR, hyC⟩
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · right
      intro k n hrat
      have hxy : x ≠ y := fun heq => hxC (heq ▸ hyC)
      have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hsep := finSep_of_ratFinSep_image_Icc hγ hyC hrat
      rcases hyR.2.2 with rfl | hall
      · exact hxy rfl
      · exact hall _ hε n hsep
  · intro hrat
    by_contra hdisj
    rcases hrat with hxC | hall
    · exact hdisj ⟨x, ⟨hx, hx, Or.inl rfl⟩, hxC⟩
    · rcases finSepSet_of_disjoint_RSep hS_comp hC hC_ne hx hdisj with ⟨k, F_tot, hsep⟩
      exact hall k (F_tot.card + 1) (ratFinSep_of_finSepSet hS_comp hsep)

/-! ### Part 5: Borel measurability of `RatHit`, `diam`, and `HSep` predicates -/

private lemma measurableSet_ratHit {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ} {f : P → Ω} (hf : Continuous f)
    {u : P → ℝ} (hu : Continuous u) {C : P → Set ℂ}
    (hC_mem : MeasurableSet {p : P | X (f p) (u p) ∈ C p})
    (hC_inf : ∀ ε : ℝ, 0 < ε → IsOpen {q : P × ℝ | ε < Metric.infDist (X (f q.1) q.2) (C q.1)}) :
    MeasurableSet {p : P | RatHit (T (f p) w) (X (f p) (u p)) (C p)} := by
  have hX_cont : Continuous (fun q : P × ℝ => X (f q.1) q.2) :=
    continuous_X_uncurry.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have hXu_cont : Continuous (fun q : P × ℝ => X (f q.1) (u q.1)) :=
    continuous_X_uncurry.comp ((hf.comp continuous_fst).prodMk (hu.comp continuous_fst))
  have heq : {p : P | RatHit (T (f p) w) (X (f p) (u p)) (C p)} =
      {p : P | X (f p) (u p) ∈ C p} ∪
      ⋂ k : ℕ, ⋂ n : ℕ,
        {p : P | RatFinSep (T (f p) w)
          (Metric.closedBall (X (f p) (u p)) (1 / (k + 1 : ℝ)))
          (thickC (C p) (1 / (k + 1 : ℝ))) n}ᶜ := by
    ext p
    simp [RatHit]
  rw [heq]
  refine hC_mem.union (MeasurableSet.iInter fun k => MeasurableSet.iInter fun n => ?_)
  refine MeasurableSet.compl ?_
  set ε : ℝ := 1 / (k + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hrat_eq : {p : P | RatFinSep (T (f p) w)
        (Metric.closedBall (X (f p) (u p)) ε) (thickC (C p) ε) n} =
      ⋂ M : ℕ, ⋃ Q : Finset (ℚ × ℚ), ⋃ U_rat : Finset RatBall, ⋃ V_rat : Finset RatBall,
        {p : P | Q.card < n} ∩
        {p : P | Disjoint (ratBallUnion U_rat) (ratBallUnion V_rat)} ∩
        {p : P | T (f p) w \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))) ⊆
          ratBallUnion U_rat ∪ ratBallUnion V_rat} ∩
        {p : P | Metric.closedBall (X (f p) (u p)) ε ∩
          (T (f p) w \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ)))) ⊆
          ratBallUnion U_rat} ∩
        {p : P | thickC (C p) ε ∩
          (T (f p) w \ (⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ)))) ⊆
          ratBallUnion V_rat} := by
    ext p
    simp only [RatFinSep, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h M
      rcases h M with ⟨Q, U_rat, V_rat, h1, h2, h3, h4, h5⟩
      exact ⟨Q, U_rat, V_rat, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
    · intro h M
      rcases h M with ⟨Q, U_rat, V_rat, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
      exact ⟨Q, U_rat, V_rat, h1, h2, h3, h4, h5⟩
  rw [hrat_eq]
  refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun Q =>
    MeasurableSet.iUnion fun U_rat => MeasurableSet.iUnion fun V_rat => ?_
  set OQ : Set ℂ := ⋃ q ∈ Q, Metric.ball (ratToC q) (1 / (M + 1 : ℝ))
  have hOQ_open : IsOpen OQ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hOU_open : IsOpen (ratBallUnion U_rat) := isOpen_ratBallUnion U_rat
  have hOV_open : IsOpen (ratBallUnion V_rat) := isOpen_ratBallUnion V_rat
  refine ((((MeasurableSet.const _).inter (MeasurableSet.const _)).inter ?_).inter ?_).inter ?_
  · have hset : {p : P | T (f p) w \ OQ ⊆ ratBallUnion U_rat ∪ ratBallUnion V_rat} =
        {p : P | ∀ t ∈ Set.Icc (0 : ℝ) w,
          X (f p) t ∈ OQ ∪ (ratBallUnion U_rat ∪ ratBallUnion V_rat)} := by
      ext p
      simp only [Set.mem_ofPred_eq, T]
      constructor
      · intro h t ht
        by_cases hq : X (f p) t ∈ OQ
        · exact Or.inl hq
        · exact Or.inr (h ⟨⟨t, ht, rfl⟩, hq⟩)
      · rintro h z ⟨⟨t, ht, rfl⟩, hq⟩
        exact (h t ht).resolve_left hq
    rw [hset]
    exact (isOpen_forall_mem_compact isCompact_Icc
      ((hOQ_open.union (hOU_open.union hOV_open)).preimage hX_cont)).measurableSet
  · have hset : {p : P | Metric.closedBall (X (f p) (u p)) ε ∩ (T (f p) w \ OQ) ⊆
          ratBallUnion U_rat} =
        {p : P | ∀ t ∈ Set.Icc (0 : ℝ) w,
          X (f p) t ∈ OQ ∪ ratBallUnion U_rat ∨ ε < dist (X (f p) t) (X (f p) (u p))} := by
      ext p
      simp only [Set.mem_ofPred_eq, T]
      constructor
      · intro h t ht
        by_cases hq : X (f p) t ∈ OQ
        · exact Or.inl (Or.inl hq)
        · by_cases hd : dist (X (f p) t) (X (f p) (u p)) ≤ ε
          · exact Or.inl (Or.inr (h ⟨hd, ⟨t, ht, rfl⟩, hq⟩))
          · exact Or.inr (lt_of_not_ge hd)
      · rintro h z ⟨hcb, ⟨t, ht, rfl⟩, hq⟩
        rcases h t ht with (hOQ | hU) | hgt
        · exact (hq hOQ).elim
        · exact hU
        · exact (not_lt_of_ge (Metric.mem_closedBall.mp hcb) hgt).elim
    rw [hset]
    have hlt_open : IsOpen {q : P × ℝ | ε < dist (X (f q.1) q.2) (X (f q.1) (u q.1))} :=
      isOpen_lt continuous_const (hX_cont.dist hXu_cont)
    have hU : IsOpen {q : P × ℝ |
        X (f q.1) q.2 ∈ OQ ∪ ratBallUnion U_rat ∨ ε < dist (X (f q.1) q.2) (X (f q.1) (u q.1))} :=
      ((hOQ_open.union hOU_open).preimage hX_cont).union hlt_open
    exact (isOpen_forall_mem_compact isCompact_Icc hU).measurableSet
  · have hset : {p : P | thickC (C p) ε ∩ (T (f p) w \ OQ) ⊆ ratBallUnion V_rat} =
        {p : P | ∀ t ∈ Set.Icc (0 : ℝ) w,
          X (f p) t ∈ OQ ∪ ratBallUnion V_rat ∨ ε < Metric.infDist (X (f p) t) (C p)} := by
      ext p
      simp only [Set.mem_ofPred_eq, T, thickC]
      constructor
      · intro h t ht
        by_cases hq : X (f p) t ∈ OQ
        · exact Or.inl (Or.inl hq)
        · by_cases hd : Metric.infDist (X (f p) t) (C p) ≤ ε
          · exact Or.inl (Or.inr (h ⟨hd, ⟨t, ht, rfl⟩, hq⟩))
          · exact Or.inr (lt_of_not_ge hd)
      · rintro h z ⟨hthk, ⟨t, ht, rfl⟩, hq⟩
        rcases h t ht with (hOQ | hV) | hgt
        · exact (hq hOQ).elim
        · exact hV
        · exact (not_lt_of_ge hthk hgt).elim
    rw [hset]
    have hU : IsOpen {q : P × ℝ |
        X (f q.1) q.2 ∈ OQ ∪ ratBallUnion V_rat ∨ ε < Metric.infDist (X (f q.1) q.2) (C q.1)} :=
      ((hOQ_open.union hOV_open).preimage hX_cont).union (hC_inf ε hε)
    exact (isOpen_forall_mem_compact isCompact_Icc hU).measurableSet

private lemma measurableSet_ratHit_closedBall {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ} {f : P → Ω} (hf : Continuous f)
    {u : P → ℝ} (hu : Continuous u) {z : P → ℂ} (hz : Continuous z) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet {p : P | RatHit (T (f p) w) (X (f p) (u p)) (Metric.closedBall (z p) r)} := by
  have hX_cont : Continuous (fun q : P × ℝ => X (f q.1) q.2) :=
    continuous_X_uncurry.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have hXu_cont : Continuous (fun p : P => X (f p) (u p)) :=
    continuous_X_uncurry.comp (hf.prodMk hu)
  refine measurableSet_ratHit hf hu ?_ ?_
  · have hclosed : IsClosed {p : P | dist (X (f p) (u p)) (z p) ≤ r} :=
      isClosed_le (hXu_cont.dist hz) continuous_const
    exact hclosed.measurableSet
  · intro ε _
    have heq : {q : P × ℝ | ε < Metric.infDist (X (f q.1) q.2) (Metric.closedBall (z q.1) r)} =
        {q : P × ℝ | ∀ y ∈ Metric.closedBall (0 : ℂ) r, ε < dist (X (f q.1) q.2) (z q.1 + y)} := by
      ext ⟨p, t⟩
      simp only [Set.mem_ofPred_eq]
      have hne : (Metric.closedBall (z p) r).Nonempty := ⟨z p, Metric.mem_closedBall_self hr⟩
      constructor
      · intro hlt y hy
        have hmem : z p + y ∈ Metric.closedBall (z p) r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        exact lt_of_lt_of_le hlt (Metric.infDist_le_dist_of_mem hmem)
      · intro hall
        rcases (isCompact_closedBall (z p) r).exists_infDist_eq_dist hne (X (f p) t) with
          ⟨c, hc, hce⟩
        rw [hce]
        have hy : c - z p ∈ Metric.closedBall (0 : ℂ) r := by
          simpa [Metric.mem_closedBall, Complex.dist_eq] using Metric.mem_closedBall.mp hc
        have := hall (c - z p) hy
        simpa [add_sub_cancel] using this
    rw [heq]
    have hU : IsOpen {q : (P × ℝ) × ℂ | ε < dist (X (f q.1.1) q.1.2) (z q.1.1 + q.2)} :=
      isOpen_lt continuous_const
        ((hX_cont.comp continuous_fst).dist
          ((hz.comp (continuous_fst.comp continuous_fst)).add continuous_snd))
    exact isOpen_forall_mem_compact (isCompact_closedBall (0 : ℂ) r) hU

private lemma measurableSet_ratHit_tail {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ} (hw1 : w ≤ 1)
    {f : P → Ω} (hf : Continuous f) {u : P → ℝ} (hu : Continuous u)
    {g : P → Ω} (hg : Continuous g) :
    MeasurableSet {p : P | RatHit (T (f p) w) (X (f p) (u p))
      ((fun s => X (f p) w + X (g p) s) '' Set.Icc (0 : ℝ) (1 - w))} := by
  have hX_cont : Continuous (fun q : P × ℝ => X (f q.1) q.2) :=
    continuous_X_uncurry.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have hXw_cont : Continuous (fun p : P => X (f p) w) :=
    continuous_X_uncurry.comp (hf.prodMk continuous_const)
  have hXu_cont : Continuous (fun p : P => X (f p) (u p)) :=
    continuous_X_uncurry.comp (hf.prodMk hu)
  have hXg_cont : Continuous (fun q : P × ℝ => X (g q.1) q.2) :=
    continuous_X_uncurry.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  refine measurableSet_ratHit hf hu ?_ ?_
  · have heq : {p : P | X (f p) (u p) ∈
          (fun s => X (f p) w + X (g p) s) '' Set.Icc (0 : ℝ) (1 - w)} =
        {p : P | ∃ s ∈ Set.Icc (0 : ℝ) (1 - w), X (f p) w + X (g p) s = X (f p) (u p)} := by
      ext p; simp
    rw [heq]
    have hF : IsClosed {q : P × ℝ | X (f q.1) w + X (g q.1) q.2 = X (f q.1) (u q.1)} :=
      isClosed_eq ((hXw_cont.comp continuous_fst).add hXg_cont) (hXu_cont.comp continuous_fst)
    exact (isClosed_exists_mem_compact isCompact_Icc hF).measurableSet
  · intro ε _
    have heq : {q : P × ℝ | ε < Metric.infDist (X (f q.1) q.2)
          ((fun s => X (f q.1) w + X (g q.1) s) '' Set.Icc (0 : ℝ) (1 - w))} =
        {q : P × ℝ | ∀ s ∈ Set.Icc (0 : ℝ) (1 - w),
          ε < dist (X (f q.1) q.2) (X (f q.1) w + X (g q.1) s)} := by
      ext ⟨p, t⟩
      simp only [Set.mem_ofPred_eq]
      have htail_cont : Continuous (fun s => X (f p) w + X (g p) s) :=
        continuous_const.add (continuous_X (g p))
      have htail_comp : IsCompact ((fun s => X (f p) w + X (g p) s) '' Set.Icc (0 : ℝ) (1 - w)) :=
        isCompact_Icc.image htail_cont
      have htail_ne : ((fun s => X (f p) w + X (g p) s) '' Set.Icc (0 : ℝ) (1 - w)).Nonempty :=
        ⟨X (f p) w + X (g p) 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩
      constructor
      · intro hlt s hs
        exact lt_of_lt_of_le hlt (Metric.infDist_le_dist_of_mem ⟨s, hs, rfl⟩)
      · intro hall
        rcases htail_comp.exists_infDist_eq_dist htail_ne (X (f p) t) with ⟨_, ⟨s, hs, rfl⟩, hse⟩
        rw [hse]
        exact hall s hs
    rw [heq]
    have hU : IsOpen {q : (P × ℝ) × ℝ |
        ε < dist (X (f q.1.1) q.1.2) (X (f q.1.1) w + X (g q.1.1) q.2)} :=
      isOpen_lt continuous_const
        ((hX_cont.comp continuous_fst).dist
          ((hXw_cont.comp (continuous_fst.comp continuous_fst)).add
            (continuous_X_uncurry.comp
              ((hg.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))))
    exact isOpen_forall_mem_compact isCompact_Icc hU

private lemma finSep_mono {S A' A B' B : Set ℂ} {n : ℕ}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : FinSep S A B n) : FinSep S A' B' n := by
  rcases h with ⟨F, hcard, U, V, hU, hV, hUV, hcov, hAU, hBV⟩
  exact ⟨F, hcard, U, V, hU, hV, hUV, hcov,
    fun z ⟨hzA', hzS⟩ => hAU ⟨hA hzA', hzS⟩,
    fun z ⟨hzB', hzS⟩ => hBV ⟨hB hzB', hzS⟩⟩

private lemma isClosed_RSep {S : Set ℂ} (hS : IsClosed S) (x : ℂ) : IsClosed (RSep S x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq y hseq hy
  have hxS : x ∈ S := (hseq 0).1
  have hyS : y ∈ S := hS.isSeqClosed (fun n => (hseq n).2.1) hy
  refine ⟨hxS, hyS, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    intro r hr n hsep
    have hev1 : ∀ᶠ m in Filter.atTop, dist (seq m) y < r / 2 :=
      hy.eventually (Metric.ball_mem_nhds y (half_pos hr))
    have hev2 : ∀ᶠ m in Filter.atTop, seq m ≠ x :=
      hy.eventually (isOpen_ne.mem_nhds (Ne.symm hxy))
    rcases (hev1.and hev2).exists with ⟨m, hm1, hm2⟩
    have hsub_x : Metric.ball x (r / 2) ⊆ Metric.ball x r :=
      Metric.ball_subset_ball (by linarith)
    have hsub_y : Metric.ball (seq m) (r / 2) ⊆ Metric.ball y r := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      calc dist z y ≤ dist z (seq m) + dist (seq m) y := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hz hm1
        _ = r := add_halves r
    have hsep' := finSep_mono hsub_x hsub_y hsep
    rcases (hseq m).2.2 with heq | hall
    · exact hm2 heq.symm
    · exact hall (r / 2) (half_pos hr) n hsep'

private lemma le_diam_iff_rat {K : Set ℂ} (hK_bdd : Bornology.IsBounded K) (hK_ne : K.Nonempty)
    (d : ℝ) :
    d ≤ Metric.diam K ↔
      ∀ m : ℕ, ∃ q₁ q₂ : ℚ × ℚ,
        d - 2 / (m + 1 : ℝ) ≤ dist (ratToC q₁) (ratToC q₂) ∧
        (K ∩ Metric.closedBall (ratToC q₁) (1 / (m + 1 : ℝ))).Nonempty ∧
        (K ∩ Metric.closedBall (ratToC q₂) (1 / (m + 1 : ℝ))).Nonempty := by
  constructor
  · intro hd m
    have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hhalf : (0 : ℝ) < 1 / (2 * (m + 1 : ℝ)) := by positivity
    have hex_ab : ∃ a ∈ K, ∃ b ∈ K, d - 1 / (m + 1 : ℝ) ≤ dist a b := by
      by_cases hle : d - 1 / (m + 1 : ℝ) ≤ 0
      · rcases hK_ne with ⟨a, ha⟩
        exact ⟨a, ha, a, ha, by rw [dist_self]; exact hle⟩
      · push Not at hle
        by_contra hno
        push Not at hno
        have hdiam : Metric.diam K ≤ d - 1 / (m + 1 : ℝ) :=
          Metric.diam_le_of_forall_dist_le hle.le fun a ha b hb => (hno a ha b hb).le
        linarith
    rcases hex_ab with ⟨a, ha, b, hb, hab⟩
    rcases exists_ratToC_dist_lt a hhalf with ⟨q₁, hq₁⟩
    rcases exists_ratToC_dist_lt b hhalf with ⟨q₂, hq₂⟩
    refine ⟨q₁, q₂, ?_, ?_, ?_⟩
    · have htri : dist a b ≤
          dist (ratToC q₁) a + dist (ratToC q₁) (ratToC q₂) + dist (ratToC q₂) b := by
        have h1 := dist_triangle a (ratToC q₁) (ratToC q₂)
        have h2 := dist_triangle a (ratToC q₂) b
        rw [dist_comm a (ratToC q₁)] at h1
        linarith
      have h2eq : (1 : ℝ) / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) = 1 / (m + 1 : ℝ) := by
        field_simp
        ring
      have hsub_eq : (2 : ℝ) / (m + 1 : ℝ) = 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := by ring
      linarith
    · refine ⟨a, ha, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      have h12 : (1 : ℝ) / (2 * (m + 1 : ℝ)) ≤ 1 / (m + 1 : ℝ) := by
        gcongr; linarith
      exact hq₁.le.trans h12
    · refine ⟨b, hb, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      have h12 : (1 : ℝ) / (2 * (m + 1 : ℝ)) ≤ 1 / (m + 1 : ℝ) := by
        gcongr; linarith
      exact hq₂.le.trans h12
  · intro hall
    by_contra hlt
    push Not at hlt
    have hgap : 0 < (d - Metric.diam K) / 4 := by linarith
    rcases exists_nat_one_div_lt hgap with ⟨m, hm⟩
    rcases hall m with ⟨q₁, q₂, hqdist, ⟨a, haK, ha1⟩, ⟨b, hbK, hb2⟩⟩
    have hab : dist a b ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK_bdd haK hbK
    have htri : dist (ratToC q₁) (ratToC q₂) ≤
        dist a (ratToC q₁) + dist a b + dist b (ratToC q₂) := by
      have h1 := dist_triangle (ratToC q₁) a b
      have h2 := dist_triangle (ratToC q₁) b (ratToC q₂)
      rw [dist_comm (ratToC q₁) a] at h1
      linarith
    have ha1' : dist a (ratToC q₁) ≤ 1 / (m + 1 : ℝ) := Metric.mem_closedBall.mp ha1
    have hb2' : dist b (ratToC q₂) ≤ 1 / (m + 1 : ℝ) := Metric.mem_closedBall.mp hb2
    have h4 : (2 : ℝ) / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith

private lemma ne_iff_rat_of_isClosed {K₁ K₂ : Set ℂ} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) :
    K₁ ≠ K₂ ↔
      ∃ q : ℚ × ℚ, ∃ k : ℕ,
        ((K₁ ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty ∧
          ¬ (K₂ ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty) ∨
        ((K₂ ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty ∧
          ¬ (K₁ ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty) := by
  constructor
  · intro hne
    have hsep : (∃ z ∈ K₁, z ∉ K₂) ∨ (∃ z ∈ K₂, z ∉ K₁) := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm hall.1 hall.2)
    have hdir : ∀ {A B : Set ℂ}, IsClosed B → (∃ z ∈ A, z ∉ B) →
        ∃ q : ℚ × ℚ, ∃ k : ℕ,
          (A ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty ∧
          ¬ (B ∩ Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))).Nonempty := by
      intro A B hB ⟨z, hzA, hzB⟩
      rcases Metric.isOpen_iff.mp hB.isOpen_compl z hzB with ⟨δ, hδ, hball⟩
      rcases exists_nat_one_div_lt (show 0 < δ / 3 by linarith) with ⟨k, hk⟩
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      rcases exists_ratToC_dist_lt z hpos with ⟨q, hq⟩
      refine ⟨q, k, ⟨z, hzA, by rw [Metric.mem_closedBall, dist_comm]; exact hq.le⟩, ?_⟩
      rintro ⟨w, hwB, hwcb⟩
      have hwz : dist w z < δ := by
        calc dist w z ≤ dist w (ratToC q) + dist (ratToC q) z := dist_triangle _ _ _
          _ < 1 / (k + 1 : ℝ) + 1 / (k + 1 : ℝ) := add_lt_add_of_le_of_lt hwcb hq
          _ < δ := by linarith
      exact hball (Metric.mem_ball.mpr hwz) hwB
    rcases hsep with h12 | h21
    · rcases hdir h₂ h12 with ⟨q, k, hqk⟩
      exact ⟨q, k, Or.inl hqk⟩
    · rcases hdir h₁ h21 with ⟨q, k, hqk⟩
      exact ⟨q, k, Or.inr hqk⟩
  · rintro ⟨q, k, ⟨⟨z, hz1, hzb⟩, hnot⟩ | ⟨⟨z, hz2, hzb⟩, hnot⟩⟩ heq
    · exact hnot ⟨z, heq ▸ hz1, hzb⟩
    · exact hnot ⟨z, heq.symm ▸ hz2, hzb⟩

private def RatDiamGe (f : Ω) (w u d : ℝ) : Prop :=
  ∀ m : ℕ, ∃ q₁ q₂ : ℚ × ℚ,
    d - 2 / (m + 1 : ℝ) ≤ dist (ratToC q₁) (ratToC q₂) ∧
    RatHit (T f w) (X f u) (Metric.closedBall (ratToC q₁) (1 / (m + 1 : ℝ))) ∧
    RatHit (T f w) (X f u) (Metric.closedBall (ratToC q₂) (1 / (m + 1 : ℝ)))

private def RatHSepNe (f : Ω) (w u₁ u₂ : ℝ) : Prop :=
  ∃ q : ℚ × ℚ, ∃ k : ℕ,
    (RatHit (T f w) (X f u₁) (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))) ∧
      ¬ RatHit (T f w) (X f u₂) (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ)))) ∨
    (RatHit (T f w) (X f u₂) (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))) ∧
      ¬ RatHit (T f w) (X f u₁) (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ))))

private lemma measurableSet_ratDiamGe {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ} (d : ℝ)
    {f : P → Ω} (hf : Continuous f) {u : P → ℝ} (hu : Continuous u) :
    MeasurableSet {p : P | RatDiamGe (f p) w (u p) d} := by
  have heq : {p : P | RatDiamGe (f p) w (u p) d} =
      ⋂ m : ℕ, ⋃ q₁ : ℚ × ℚ, ⋃ q₂ : ℚ × ℚ,
        {p : P | d - 2 / (m + 1 : ℝ) ≤ dist (ratToC q₁) (ratToC q₂)} ∩
        {p : P | RatHit (T (f p) w) (X (f p) (u p))
          (Metric.closedBall (ratToC q₁) (1 / (m + 1 : ℝ)))} ∩
        {p : P | RatHit (T (f p) w) (X (f p) (u p))
          (Metric.closedBall (ratToC q₂) (1 / (m + 1 : ℝ)))} := by
    ext p
    simp only [RatDiamGe, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h m
      rcases h m with ⟨q₁, q₂, h1, h2, h3⟩
      exact ⟨q₁, q₂, ⟨h1, h2⟩, h3⟩
    · intro h m
      rcases h m with ⟨q₁, q₂, ⟨h1, h2⟩, h3⟩
      exact ⟨q₁, q₂, h1, h2, h3⟩
  rw [heq]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q₁ =>
    MeasurableSet.iUnion fun q₂ => ?_
  have hpos : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
  exact ((MeasurableSet.const _).inter
    (measurableSet_ratHit_closedBall hf hu continuous_const hpos)).inter
    (measurableSet_ratHit_closedBall hf hu continuous_const hpos)

private lemma measurableSet_ratHSepNe {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {w : ℝ}
    {f : P → Ω} (hf : Continuous f) {u₁ u₂ : P → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) :
    MeasurableSet {p : P | RatHSepNe (f p) w (u₁ p) (u₂ p)} := by
  have heq : {p : P | RatHSepNe (f p) w (u₁ p) (u₂ p)} =
      ⋃ q : ℚ × ℚ, ⋃ k : ℕ,
        ({p : P | RatHit (T (f p) w) (X (f p) (u₁ p))
            (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ)))} ∩
          {p : P | RatHit (T (f p) w) (X (f p) (u₂ p))
            (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ)))}ᶜ) ∪
        ({p : P | RatHit (T (f p) w) (X (f p) (u₂ p))
            (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ)))} ∩
          {p : P | RatHit (T (f p) w) (X (f p) (u₁ p))
            (Metric.closedBall (ratToC q) (1 / (k + 1 : ℝ)))}ᶜ) := by
    ext p
    simp [RatHSepNe]
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun k => ?_
  have hpos : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
  have hm₁ := measurableSet_ratHit_closedBall hf hu₁ continuous_const hpos (w := w) (z := fun _ => ratToC q)
  have hm₂ := measurableSet_ratHit_closedBall hf hu₂ continuous_const hpos (w := w) (z := fun _ => ratToC q)
  exact (hm₁.inter hm₂.compl).union (hm₂.inter hm₁.compl)

/-! ### Part 6: Envelopes `envSingle`, `envDouble` and joint Borel measurability -/

/-- Single-cold Borel envelope for `k = 1`, parameterized by stopped path `f_w`,
    mark time `u ∈ [0, v]`, and shifted suffix `g`. -/
def envSingle (v w d r : ℝ) (f_w : Ω) (u : ℝ) (g : Ω) : Prop :=
  u ∈ Set.Icc (0 : ℝ) v ∧
  d ≤ Metric.diam (HSep f_w w u) ∧
  Disjoint (HSep f_w w u) ((fun t => X f_w w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ∧
  (HSep f_w w u ∩ Metric.closedBall (X f_w w + X g (1 - w)) r).Nonempty

/-- Double-cold Borel envelope for `k = 2`, parameterized by stopped path `f_w`,
    pair of mark times `(u₁, u₂) ∈ [0, v]²`, and shifted suffix `g`. -/
def envDouble (v w d r : ℝ) (f_w : Ω) (u₁ u₂ : ℝ) (g : Ω) : Prop :=
  u₁ ∈ Set.Icc (0 : ℝ) v ∧ u₂ ∈ Set.Icc (0 : ℝ) v ∧
  X f_w u₁ ∈ KSet (T f_w w) ∧ X f_w u₂ ∈ KSet (T f_w w) ∧
  d ≤ Metric.diam (HSep f_w w u₁) ∧ d ≤ Metric.diam (HSep f_w w u₂) ∧
  HSep f_w w u₁ ≠ HSep f_w w u₂ ∧
  Disjoint (HSep f_w w u₁) ((fun t => X f_w w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ∧
  Disjoint (HSep f_w w u₂) ((fun t => X f_w w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ∧
  (HSep f_w w u₁ ∩ Metric.closedBall (X f_w w + X g (1 - w)) r).Nonempty ∧
  (HSep f_w w u₂ ∩ Metric.closedBall (X f_w w + X g (1 - w)) r).Nonempty

private lemma HSep_le_diam_iff_ratDiamGe {f : Ω} {w u d : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) w) :
    d ≤ Metric.diam (HSep f w u) ↔ RatDiamGe f w u d := by
  have hx : X f u ∈ T f w := ⟨u, hu, rfl⟩
  have hT_comp : IsCompact (T f w) := isCompact_Icc.image (continuous_X f)
  have hK_bdd : Bornology.IsBounded (HSep f w u) :=
    hT_comp.isBounded.subset fun _ hy => hy.2.1
  have hK_ne : (HSep f w u).Nonempty := ⟨X f u, hx, hx, Or.inl rfl⟩
  rw [le_diam_iff_rat hK_bdd hK_ne d]
  refine forall_congr' fun m => exists_congr fun q₁ => exists_congr fun q₂ =>
    and_congr_right fun _ => and_congr ?_ ?_
  · have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    exact RSep_inter_nonempty_iff_ratHit (continuous_X f) hx
      (isCompact_closedBall _ _) ⟨ratToC q₁, Metric.mem_closedBall_self hpos.le⟩
  · have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    exact RSep_inter_nonempty_iff_ratHit (continuous_X f) hx
      (isCompact_closedBall _ _) ⟨ratToC q₂, Metric.mem_closedBall_self hpos.le⟩

private lemma HSep_disjoint_tail_iff {f g : Ω} {w u : ℝ} (hw1 : w ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) w) :
    Disjoint (HSep f w u) ((fun t => X f w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ↔
      ¬ RatHit (T f w) (X f u) ((fun t => X f w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) := by
  have hx : X f u ∈ T f w := ⟨u, hu, rfl⟩
  have hC_comp : IsCompact ((fun t => X f w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) :=
    isCompact_Icc.image (continuous_const.add (continuous_X g))
  have hC_ne : ((fun t => X f w + X g t) '' Set.Icc (0 : ℝ) (1 - w)).Nonempty :=
    ⟨X f w + X g 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (RSep_inter_nonempty_iff_ratHit (continuous_X f) hx hC_comp hC_ne)

private lemma HSep_inter_closedBall_iff {f : Ω} {w u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) w) {c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    (HSep f w u ∩ Metric.closedBall c r).Nonempty ↔
      RatHit (T f w) (X f u) (Metric.closedBall c r) := by
  have hx : X f u ∈ T f w := ⟨u, hu, rfl⟩
  exact RSep_inter_nonempty_iff_ratHit (continuous_X f) hx
    (isCompact_closedBall c r) ⟨c, Metric.mem_closedBall_self hr⟩

private lemma HSep_ne_iff_ratHSepNe {f : Ω} {w u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) w) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) w) :
    HSep f w u₁ ≠ HSep f w u₂ ↔ RatHSepNe f w u₁ u₂ := by
  have hT_closed : IsClosed (T f w) := (isCompact_Icc.image (continuous_X f)).isClosed
  dsimp only [HSep]
  rw [ne_iff_rat_of_isClosed (isClosed_RSep hT_closed _) (isClosed_RSep hT_closed _)]
  refine exists_congr fun q => exists_congr fun k => ?_
  have hpos : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
  have h1 := HSep_inter_closedBall_iff (f := f) hu₁ (c := ratToC q) hpos
  have h2 := HSep_inter_closedBall_iff (f := f) hu₂ (c := ratToC q) hpos
  simp only [HSep] at h1 h2
  simp only [h1, h2]

/-- Joint Borel measurability of `envSingle` on `(Ω × ℝ) × Ω`. -/
theorem measurableSet_envSingle (v w d r : ℝ)
    (hv : 0 < v) (hvw : v < w) (hw : w < 1) (hd : 0 < d) (hr : 0 < r) :
    MeasurableSet {p : (Ω × ℝ) × Ω | envSingle v w d r p.1.1 p.1.2 p.2} := by
  have _ := hv
  have _ := hd
  have hw1 : w ≤ 1 := hw.le
  let fP : (Ω × ℝ) × Ω → Ω := fun p => p.1.1
  let uP : (Ω × ℝ) × Ω → ℝ := fun p => p.1.2
  let gP : (Ω × ℝ) × Ω → Ω := fun p => p.2
  let zP : (Ω × ℝ) × Ω → ℂ := fun p => X (fP p) w + X (gP p) (1 - w)
  have hfP : Continuous fP := continuous_fst.comp continuous_fst
  have huP : Continuous uP := continuous_snd.comp continuous_fst
  have hgP : Continuous gP := continuous_snd
  have hzP : Continuous zP :=
    (continuous_X_uncurry.comp (hfP.prodMk continuous_const)).add
      (continuous_X_uncurry.comp (hgP.prodMk continuous_const))
  have heq : {p : (Ω × ℝ) × Ω | envSingle v w d r p.1.1 p.1.2 p.2} =
      {p : (Ω × ℝ) × Ω | uP p ∈ Set.Icc (0 : ℝ) v} ∩
      {p : (Ω × ℝ) × Ω | RatDiamGe (fP p) w (uP p) d} ∩
      {p : (Ω × ℝ) × Ω | RatHit (T (fP p) w) (X (fP p) (uP p))
        ((fun t => X (fP p) w + X (gP p) t) '' Set.Icc (0 : ℝ) (1 - w))}ᶜ ∩
      {p : (Ω × ℝ) × Ω | RatHit (T (fP p) w) (X (fP p) (uP p))
        (Metric.closedBall (zP p) r)} := by
    ext p
    simp only [envSingle, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, fP, uP, gP, zP]
    constructor
    · rintro ⟨hu, hdiam, hdisj, hball⟩
      have huw : p.1.2 ∈ Set.Icc (0 : ℝ) w := ⟨hu.1, hu.2.trans hvw.le⟩
      exact ⟨⟨⟨hu, (HSep_le_diam_iff_ratDiamGe huw).mp hdiam⟩,
        (HSep_disjoint_tail_iff hw1 huw).mp hdisj⟩,
        (HSep_inter_closedBall_iff huw hr.le).mp hball⟩
    · rintro ⟨⟨⟨hu, hdiam⟩, hdisj⟩, hball⟩
      have huw : p.1.2 ∈ Set.Icc (0 : ℝ) w := ⟨hu.1, hu.2.trans hvw.le⟩
      exact ⟨hu, (HSep_le_diam_iff_ratDiamGe huw).mpr hdiam,
        (HSep_disjoint_tail_iff hw1 huw).mpr hdisj,
        (HSep_inter_closedBall_iff huw hr.le).mpr hball⟩
  rw [heq]
  exact (((isClosed_Icc.preimage huP).measurableSet.inter
    (measurableSet_ratDiamGe d hfP huP)).inter
    (measurableSet_ratHit_tail hw1 hfP huP hgP).compl).inter
    (measurableSet_ratHit_closedBall hfP huP hzP hr.le)

/-- Joint Borel measurability of `envDouble` on `(Ω × (ℝ × ℝ)) × Ω`. -/
theorem measurableSet_envDouble (v w d r : ℝ)
    (hv : 0 < v) (hvw : v < w) (hw : w < 1) (hd : 0 < d) (hr : 0 < r) :
    MeasurableSet {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2} := by
  have _ := hv
  have _ := hd
  have hw1 : w ≤ 1 := hw.le
  let fP : (Ω × (ℝ × ℝ)) × Ω → Ω := fun p => p.1.1
  let u₁P : (Ω × (ℝ × ℝ)) × Ω → ℝ := fun p => p.1.2.1
  let u₂P : (Ω × (ℝ × ℝ)) × Ω → ℝ := fun p => p.1.2.2
  let gP : (Ω × (ℝ × ℝ)) × Ω → Ω := fun p => p.2
  let zP : (Ω × (ℝ × ℝ)) × Ω → ℂ := fun p => X (fP p) w + X (gP p) (1 - w)
  have hfP : Continuous fP := continuous_fst.comp continuous_fst
  have hu₁P : Continuous u₁P := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hu₂P : Continuous u₂P := continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hgP : Continuous gP := continuous_snd
  have hzP : Continuous zP :=
    (continuous_X_uncurry.comp (hfP.prodMk continuous_const)).add
      (continuous_X_uncurry.comp (hgP.prodMk continuous_const))
  have heq : {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2} =
      {p | u₁P p ∈ Set.Icc (0 : ℝ) v} ∩
      {p | u₂P p ∈ Set.Icc (0 : ℝ) v} ∩
      {p | NotBuriedRat (T (fP p) w) (X (fP p) (u₁P p))}ᶜ ∩
      {p | NotBuriedRat (T (fP p) w) (X (fP p) (u₂P p))}ᶜ ∩
      {p | RatDiamGe (fP p) w (u₁P p) d} ∩
      {p | RatDiamGe (fP p) w (u₂P p) d} ∩
      {p | RatHSepNe (fP p) w (u₁P p) (u₂P p)} ∩
      {p | RatHit (T (fP p) w) (X (fP p) (u₁P p))
        ((fun t => X (fP p) w + X (gP p) t) '' Set.Icc (0 : ℝ) (1 - w))}ᶜ ∩
      {p | RatHit (T (fP p) w) (X (fP p) (u₂P p))
        ((fun t => X (fP p) w + X (gP p) t) '' Set.Icc (0 : ℝ) (1 - w))}ᶜ ∩
      {p | RatHit (T (fP p) w) (X (fP p) (u₁P p)) (Metric.closedBall (zP p) r)} ∩
      {p | RatHit (T (fP p) w) (X (fP p) (u₂P p)) (Metric.closedBall (zP p) r)} := by
    ext p
    simp only [envDouble, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      fP, u₁P, u₂P, gP, zP]
    constructor
    · rintro ⟨hu₁, hu₂, hK₁, hK₂, hd₁, hd₂, hne, hdisj₁, hdisj₂, hb₁, hb₂⟩
      have hu₁w : p.1.2.1 ∈ Set.Icc (0 : ℝ) w := ⟨hu₁.1, hu₁.2.trans hvw.le⟩
      have hu₂w : p.1.2.2 ∈ Set.Icc (0 : ℝ) w := ⟨hu₂.1, hu₂.2.trans hvw.le⟩
      have hT_closed : IsClosed (T p.1.1 w) := (isCompact_Icc.image (continuous_X p.1.1)).isClosed
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu₁, hu₂⟩,
        (mem_KSet_iff_not_notBuriedRat hT_closed ⟨p.1.2.1, hu₁w, rfl⟩).mp hK₁⟩,
        (mem_KSet_iff_not_notBuriedRat hT_closed ⟨p.1.2.2, hu₂w, rfl⟩).mp hK₂⟩,
        (HSep_le_diam_iff_ratDiamGe hu₁w).mp hd₁⟩,
        (HSep_le_diam_iff_ratDiamGe hu₂w).mp hd₂⟩,
        (HSep_ne_iff_ratHSepNe hu₁w hu₂w).mp hne⟩,
        (HSep_disjoint_tail_iff hw1 hu₁w).mp hdisj₁⟩,
        (HSep_disjoint_tail_iff hw1 hu₂w).mp hdisj₂⟩,
        (HSep_inter_closedBall_iff hu₁w hr.le).mp hb₁⟩,
        (HSep_inter_closedBall_iff hu₂w hr.le).mp hb₂⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu₁, hu₂⟩, hK₁⟩, hK₂⟩, hd₁⟩, hd₂⟩, hne⟩, hdisj₁⟩, hdisj₂⟩, hb₁⟩, hb₂⟩
      have hu₁w : p.1.2.1 ∈ Set.Icc (0 : ℝ) w := ⟨hu₁.1, hu₁.2.trans hvw.le⟩
      have hu₂w : p.1.2.2 ∈ Set.Icc (0 : ℝ) w := ⟨hu₂.1, hu₂.2.trans hvw.le⟩
      have hT_closed : IsClosed (T p.1.1 w) := (isCompact_Icc.image (continuous_X p.1.1)).isClosed
      exact ⟨hu₁, hu₂,
        (mem_KSet_iff_not_notBuriedRat hT_closed ⟨p.1.2.1, hu₁w, rfl⟩).mpr hK₁,
        (mem_KSet_iff_not_notBuriedRat hT_closed ⟨p.1.2.2, hu₂w, rfl⟩).mpr hK₂,
        (HSep_le_diam_iff_ratDiamGe hu₁w).mpr hd₁,
        (HSep_le_diam_iff_ratDiamGe hu₂w).mpr hd₂,
        (HSep_ne_iff_ratHSepNe hu₁w hu₂w).mpr hne,
        (HSep_disjoint_tail_iff hw1 hu₁w).mpr hdisj₁,
        (HSep_disjoint_tail_iff hw1 hu₂w).mpr hdisj₂,
        (HSep_inter_closedBall_iff hu₁w hr.le).mpr hb₁,
        (HSep_inter_closedBall_iff hu₂w hr.le).mpr hb₂⟩
  rw [heq]
  exact (((((((((((isClosed_Icc.preimage hu₁P).measurableSet.inter
    (isClosed_Icc.preimage hu₂P).measurableSet).inter
    (measurableSet_notBuriedRat hfP hu₁P).compl).inter
    (measurableSet_notBuriedRat hfP hu₂P).compl).inter
    (measurableSet_ratDiamGe d hfP hu₁P)).inter
    (measurableSet_ratDiamGe d hfP hu₂P)).inter
    (measurableSet_ratHSepNe hfP hu₁P hu₂P)).inter
    (measurableSet_ratHit_tail hw1 hfP hu₁P hgP).compl).inter
    (measurableSet_ratHit_tail hw1 hfP hu₂P hgP).compl).inter
    (measurableSet_ratHit_closedBall hfP hu₁P hzP hr.le)).inter
    (measurableSet_ratHit_closedBall hfP hu₂P hzP hr.le))

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
