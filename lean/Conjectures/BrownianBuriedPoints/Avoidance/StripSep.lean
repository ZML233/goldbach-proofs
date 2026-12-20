import Mathlib
import Conjectures.BrownianBuriedPoints.Excursions.GridParity

namespace Conjectures.BrownianBuriedPoints.AvoidanceStrip

open Set Topology Metric MeasureTheory Real
open Conjectures.BrownianBuriedPoints.ExcursionsGridParity
open scoped Real

noncomputable section

/-! ### 1. Logarithmic covering map `expMap` and continuous path lifting -/

/-- Logarithmic covering map `(x, y) ↦ exp(x + i y)` from `ℝ × ℝ` onto `ℂ \ {0}`. -/
def expMap (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Vertical shift by `s` in the logarithmic strip `ℝ × ℝ`. -/
def shiftY (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + s)

lemma continuous_expMap : Continuous expMap := by
  unfold expMap
  fun_prop

lemma expMap_ne_zero (p : ℝ × ℝ) : expMap p ≠ 0 :=
  Complex.exp_ne_zero _

lemma norm_expMap (p : ℝ × ℝ) : ‖expMap p‖ = Real.exp p.1 := by
  unfold expMap
  rw [Complex.norm_exp]
  simp

lemma exists_thickening_disjoint_closed {X : Type*} [PseudoMetricSpace X]
    {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint (Metric.thickening δ K) F := by
  obtain ⟨δ, hδ, hth⟩ := hdisj.exists_thickenings hK hF
  exact ⟨δ, hδ, hth.mono_right (Metric.self_subset_thickening hδ F)⟩

lemma expMap_shiftY_two_pi (p : ℝ × ℝ) (q : ℤ) :
    expMap (shiftY (2 * Real.pi * (q : ℝ)) p) = expMap p := by
  unfold expMap shiftY
  dsimp only
  have h : ((p.1 : ℂ) + ((p.2 + 2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  have hq : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I q
  rw [hq, mul_one]

lemma expMap_eq_iff (p p' : ℝ × ℝ) :
    expMap p = expMap p' ↔ p.1 = p'.1 ∧ ∃ q : ℤ, p.2 = p'.2 + 2 * Real.pi * (q : ℝ) := by
  unfold expMap
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨q, hq⟩
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_im, Complex.mul_im, zero_add] at hre him
    exact ⟨by linarith, q, by linarith⟩
  · rintro ⟨h1, q, h2⟩
    refine ⟨q, ?_⟩
    rw [h1, h2]
    push_cast
    ring

lemma exists_expMap_eq {z : ℂ} (hz : z ≠ 0) : ∃ p : ℝ × ℝ, expMap p = z := by
  refine ⟨(Real.log ‖z‖, Complex.arg z), ?_⟩
  unfold expMap
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Local continuous inverse of `expMap` on `Metric.ball (expMap p₀) (‖expMap p₀‖ / 2)`. -/
def localLift (p₀ : ℝ × ℝ) (z : ℂ) : ℝ × ℝ :=
  (p₀.1 + (Complex.log (z / expMap p₀)).re, p₀.2 + (Complex.log (z / expMap p₀)).im)

lemma localLift_self (p₀ : ℝ × ℝ) : localLift p₀ (expMap p₀) = p₀ := by
  unfold localLift
  rw [div_self (expMap_ne_zero p₀), Complex.log_one]
  simp

lemma div_expMap_mem_slitPlane {p₀ : ℝ × ℝ} {z : ℂ}
    (hz : dist z (expMap p₀) < ‖expMap p₀‖ / 2) :
    z / expMap p₀ ∈ Complex.slitPlane := by
  have hne : expMap p₀ ≠ 0 := expMap_ne_zero p₀
  have hnorm_pos : 0 < ‖expMap p₀‖ := norm_pos_iff.mpr hne
  have hsub : ‖z / expMap p₀ - 1‖ < 1 / 2 := by
    rw [show z / expMap p₀ - 1 = (z - expMap p₀) / expMap p₀ by field_simp [hne]]
    rw [norm_div, div_lt_iff₀ hnorm_pos]
    rw [dist_eq_norm] at hz
    linarith
  have hre : 1 / 2 < (z / expMap p₀).re := by
    have h1 : |(z / expMap p₀ - 1).re| ≤ ‖z / expMap p₀ - 1‖ := Complex.abs_re_le_norm _
    have h2 : (z / expMap p₀ - 1).re = (z / expMap p₀).re - 1 := by simp
    rw [h2] at h1
    linarith [(abs_lt.mp (h1.trans_lt hsub)).1]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

lemma expMap_localLift {p₀ : ℝ × ℝ} {z : ℂ}
    (hz : dist z (expMap p₀) < ‖expMap p₀‖ / 2) :
    expMap (localLift p₀ z) = z := by
  have hne : expMap p₀ ≠ 0 := expMap_ne_zero p₀
  have hne_div : z / expMap p₀ ≠ 0 :=
    Complex.slitPlane_ne_zero (div_expMap_mem_slitPlane hz)
  unfold expMap localLift
  have hsum : ((p₀.1 + (Complex.log (z / expMap p₀)).re : ℝ) : ℂ) +
      ((p₀.2 + (Complex.log (z / expMap p₀)).im : ℝ) : ℂ) * Complex.I =
      ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) + Complex.log (z / expMap p₀) := by
    push_cast
    have hreim := Complex.re_add_im (Complex.log (z / expMap p₀))
    linear_combination hreim
  rw [hsum, Complex.exp_add, Complex.exp_log hne_div]
  change expMap p₀ * (z / expMap p₀) = z
  field_simp [hne]

lemma continuousOn_localLift (p₀ : ℝ × ℝ) :
    ContinuousOn (localLift p₀) (Metric.ball (expMap p₀) (‖expMap p₀‖ / 2)) := by
  have hdiv : ContinuousOn (fun z : ℂ => z / expMap p₀)
      (Metric.ball (expMap p₀) (‖expMap p₀‖ / 2)) :=
    (continuous_id.div_const (expMap p₀)).continuousOn
  have hlog : ContinuousOn (fun z : ℂ => Complex.log (z / expMap p₀))
      (Metric.ball (expMap p₀) (‖expMap p₀‖ / 2)) := by
    intro z hz
    have hmem : z / expMap p₀ ∈ Complex.slitPlane := div_expMap_mem_slitPlane hz
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun w : ℂ => w / expMap p₀)
      (continuousAt_clog hmem) (hdiv z hz)
  unfold localLift
  exact (continuousOn_const.add (Complex.continuous_re.comp_continuousOn hlog)).prodMk
    (continuousOn_const.add (Complex.continuous_im.comp_continuousOn hlog))

lemma continuousAt_localLift {p₀ : ℝ × ℝ} {z : ℂ}
    (hz : dist z (expMap p₀) < ‖expMap p₀‖ / 2) :
    ContinuousAt (localLift p₀) z :=
  (continuousOn_localLift p₀).continuousAt (Metric.isOpen_ball.mem_nhds hz)

/-- Uniqueness of continuous lifts on a connected set. -/
lemma lift_unique_on_connected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsConnected S) {Γ₁ Γ₂ : X → ℝ × ℝ}
    (h₁ : ContinuousOn Γ₁ S) (h₂ : ContinuousOn Γ₂ S)
    (heq : ∀ x ∈ S, expMap (Γ₁ x) = expMap (Γ₂ x))
    {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : Γ₁ x₀ = Γ₂ x₀) :
    ∀ x ∈ S, Γ₁ x = Γ₂ x := by
  have hcont : ContinuousOn (fun x => (Γ₁ x).2 - (Γ₂ x).2) S :=
    (continuous_snd.comp_continuousOn h₁).sub (continuous_snd.comp_continuousOn h₂)
  let U0 : Set X := {x | (Γ₁ x).2 - (Γ₂ x).2 = 0}
  let U1 : Set X := {x | |(Γ₁ x).2 - (Γ₂ x).2| ≥ 2 * Real.pi}
  have hdisj : Disjoint (S ∩ U0) (S ∩ U1) := by
    rw [Set.disjoint_left]
    intro x ⟨_, h0x⟩ ⟨_, h1x⟩
    simp only [U0, U1, Set.mem_setOf_eq] at h0x h1x
    rw [h0x, abs_zero] at h1x
    linarith [Real.pi_pos]
  have hcov : S ⊆ (S ∩ U0) ∪ (S ∩ U1) := by
    intro x hx
    obtain ⟨_, q, hq⟩ := (expMap_eq_iff (Γ₁ x) (Γ₂ x)).mp (heq x hx)
    have hdiff : (Γ₁ x).2 - (Γ₂ x).2 = 2 * Real.pi * (q : ℝ) := by linarith
    by_cases hq0 : q = 0
    · left; refine ⟨hx, ?_⟩; simp [U0, hdiff, hq0]
    · right; refine ⟨hx, ?_⟩
      simp only [U1, Set.mem_setOf_eq, hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by
        have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
        exact_mod_cast this
      nlinarith [Real.pi_pos]
  -- Both `S ∩ U0` and `S ∩ U1` are relatively open in `S` via `(-π, π)` and `{|v| > π}`
  have hsub_open0 : ∃ V : Set X, IsOpen V ∧ S ∩ V = S ∩ U0 := by
    have hopen : IsOpen ((fun x : S => (Γ₁ x).2 - (Γ₂ x).2) ⁻¹' Set.Ioo (-Real.pi) Real.pi) :=
      isOpen_Ioo.preimage hcont.restrict
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hVo, hVeq⟩ := hopen
    refine ⟨V, hVo, ?_⟩
    ext x
    constructor
    · rintro ⟨hxS, hxV⟩
      have hmem : (⟨x, hxS⟩ : S) ∈ ((↑) : S → X) ⁻¹' V := hxV
      rw [hVeq] at hmem
      simp only [Set.mem_preimage, Set.mem_Ioo] at hmem
      obtain ⟨_, q, hq⟩ := (expMap_eq_iff (Γ₁ x) (Γ₂ x)).mp (heq x hxS)
      have hdiff : (Γ₁ x).2 - (Γ₂ x).2 = 2 * Real.pi * (q : ℝ) := by linarith
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by
          have : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
          exact_mod_cast this
        have habs : |(Γ₁ x).2 - (Γ₂ x).2| < Real.pi := abs_lt.mpr hmem
        rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
        nlinarith [Real.pi_pos]
      exact ⟨hxS, by simp [U0, hdiff, hq0]⟩
    · rintro ⟨hxS, hx0⟩
      refine ⟨hxS, ?_⟩
      have hmem : (⟨x, hxS⟩ : S) ∈ (fun y : S => (Γ₁ y).2 - (Γ₂ y).2) ⁻¹' Set.Ioo (-Real.pi) Real.pi := by
        simp only [Set.mem_preimage, Set.mem_Ioo, U0, Set.mem_setOf_eq] at hx0 ⊢
        rw [hx0]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      rw [← hVeq] at hmem
      exact hmem
  have hsub_open1 : ∃ V : Set X, IsOpen V ∧ S ∩ V = S ∩ U1 := by
    have hopen : IsOpen ((fun x : S => |(Γ₁ x).2 - (Γ₂ x).2|) ⁻¹' Set.Ioi Real.pi) :=
      isOpen_Ioi.preimage (continuous_abs.comp hcont.restrict)
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hVo, hVeq⟩ := hopen
    refine ⟨V, hVo, ?_⟩
    ext x
    constructor
    · rintro ⟨hxS, hxV⟩
      have hmem : (⟨x, hxS⟩ : S) ∈ ((↑) : S → X) ⁻¹' V := hxV
      rw [hVeq] at hmem
      simp only [Set.mem_preimage, Set.mem_Ioi] at hmem
      obtain ⟨_, q, hq⟩ := (expMap_eq_iff (Γ₁ x) (Γ₂ x)).mp (heq x hxS)
      have hdiff : (Γ₁ x).2 - (Γ₂ x).2 = 2 * Real.pi * (q : ℝ) := by linarith
      have hqne : q ≠ 0 := by
        rintro rfl
        simp [hdiff] at hmem
        linarith [Real.pi_pos]
      have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by
        have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        exact_mod_cast this
      refine ⟨hxS, ?_⟩
      simp only [U1, Set.mem_setOf_eq, hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    · rintro ⟨hxS, hx1⟩
      refine ⟨hxS, ?_⟩
      have hmem : (⟨x, hxS⟩ : S) ∈ (fun y : S => |(Γ₁ y).2 - (Γ₂ y).2|) ⁻¹' Set.Ioi Real.pi := by
        simp only [Set.mem_preimage, Set.mem_Ioi, U1, Set.mem_setOf_eq] at hx1 ⊢
        linarith [Real.pi_pos]
      rw [← hVeq] at hmem
      exact hmem
  obtain ⟨V0, hV0o, hV0eq⟩ := hsub_open0
  obtain ⟨V1, hV1o, hV1eq⟩ := hsub_open1
  have hSsub : S ⊆ V0 ∪ V1 := by
    intro x hx
    rcases hcov hx with h | h
    · left; rw [← hV0eq] at h; exact h.2
    · right; rw [← hV1eq] at h; exact h.2
  have hSdisj : S ∩ (V0 ∩ V1) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxS hx0 hx1
    have h0' : x ∈ S ∩ U0 := by rw [← hV0eq]; exact ⟨hxS, hx0⟩
    have h1' : x ∈ S ∩ U1 := by rw [← hV1eq]; exact ⟨hxS, hx1⟩
    exact Set.disjoint_left.mp hdisj h0' h1'
  have hne0 : (S ∩ V0).Nonempty := by
    rw [hV0eq]
    exact ⟨x₀, hx₀, by simp [U0, h0]⟩
  have hsub0 : S ⊆ V0 := by
    have hpre := hS.isPreconnected V0 V1 hV0o hV1o hSsub
    by_contra hnot
    obtain ⟨x₁, hx₁S, hx₁not0⟩ := Set.not_subset.mp hnot
    have hx₁1 : x₁ ∈ V1 := (hSsub hx₁S).resolve_left hx₁not0
    have hne1 : (S ∩ V1).Nonempty := ⟨x₁, hx₁S, hx₁1⟩
    obtain ⟨z, hz⟩ := hpre hne0 hne1
    rw [hSdisj] at hz
    exact hz
  intro x hx
  have hxU0 : x ∈ S ∩ U0 := by rw [← hV0eq]; exact ⟨hx, hsub0 hx⟩
  have h2eq : (Γ₁ x).2 = (Γ₂ x).2 := sub_eq_zero.mp hxU0.2
  have h1eq : (Γ₁ x).1 = (Γ₂ x).1 := ((expMap_eq_iff (Γ₁ x) (Γ₂ x)).mp (heq x hx)).1
  exact Prod.ext h1eq h2eq

/-- Every continuous nonvanishing path on `[a, b]` lifts continuously through `expMap`. -/
lemma lift_continuous_path {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0)
    {p₀ : ℝ × ℝ} (hp₀ : expMap p₀ = γ a) :
    ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Set.Icc a b) ∧ Γ a = p₀ ∧
      ∀ t ∈ Set.Icc a b, expMap (Γ t) = γ t := by
  by_cases heq : a = b
  · subst heq
    refine ⟨fun _ => p₀, continuousOn_const, rfl, ?_⟩
    intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, hp₀]
  have hab' : a < b := lt_of_le_of_ne hab heq
  -- Lower bound `m > 0` on `‖γ t‖` over compact `[a, b]`
  obtain ⟨t_min, ht_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩
      (continuous_norm.comp_continuousOn hγ)
  set m : ℝ := ‖γ t_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne t_min ht_min)
  have hm_le : ∀ t ∈ Set.Icc a b, m ≤ ‖γ t‖ := fun t ht => hmin ht
  -- Uniform continuity of `γ` on `[a, b]`
  have hunif : UniformContinuousOn γ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (m / 2) (half_pos hm_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < (b - a) / δ := div_pos (by linarith) hδ_pos
    linarith
  let pt (n : ℕ) : ℝ := a + (n : ℝ) * (b - a) / (N : ℝ)
  have hpt_0 : pt 0 = a := by simp [pt]
  have hpt_N : pt N = b := by
    dsimp [pt]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp [hNne]
    ring
  have hpt_mono : ∀ n, pt n ≤ pt (n + 1) := by
    intro n; dsimp [pt]
    have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (by linarith) (by positivity)
    have hsplit : ((n + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ) =
        (n : ℝ) * (b - a) / (N : ℝ) + (b - a) / (N : ℝ) := by push_cast; ring
    linarith
  have hpt_mem : ∀ n ≤ N, pt n ∈ Set.Icc a b := by
    intro n hn
    have h1 : 0 ≤ (n : ℝ) * (b - a) / (N : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
    have h2 : (n : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]
      have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      nlinarith
    exact ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
  have hstep_small : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Construct continuous lifts on `[a, pt n]` by induction on `n ≤ N`
  have hrec : ∀ n ≤ N, ∃ Γ : ℝ → ℝ × ℝ, ContinuousOn Γ (Set.Icc a (pt n)) ∧
      Γ a = p₀ ∧ ∀ t ∈ Set.Icc a (pt n), expMap (Γ t) = γ t := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [hpt_0]
      refine ⟨fun _ => p₀, continuousOn_const, rfl, ?_⟩
      intro t ht
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta, hp₀]
    | succ n ih =>
      intro hn
      obtain ⟨Γ₁, hΓ₁_cont, hΓ₁_0, hΓ₁_exp⟩ := ih (Nat.le_of_succ_le hn)
      set tn := pt n
      set tn1 := pt (n + 1)
      have htn_mem : tn ∈ Set.Icc a b := hpt_mem n (Nat.le_of_succ_le hn)
      have htn1_mem : tn1 ∈ Set.Icc a b := hpt_mem (n + 1) hn
      have htn_le : tn ≤ tn1 := hpt_mono n
      have ha_tn : a ≤ tn := htn_mem.1
      set p_n := Γ₁ tn
      have hp_n : expMap p_n = γ tn := hΓ₁_exp tn ⟨ha_tn, le_rfl⟩
      let Γ₂ : ℝ → ℝ × ℝ := fun t => if t ≤ tn then Γ₁ t else localLift p_n (γ t)
      have hclose : ∀ t ∈ Set.Icc tn tn1, dist (γ t) (expMap p_n) < ‖expMap p_n‖ / 2 := by
        intro t ht
        rw [hp_n]
        have ht_ab : t ∈ Set.Icc a b := ⟨ha_tn.trans ht.1, ht.2.trans htn1_mem.2⟩
        have hdt : dist t tn < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : tn1 - tn = (b - a) / (N : ℝ) := by
            dsimp [tn, tn1, pt]; push_cast; ring
          linarith [ht.2]
        have hdγ := hδ t ht_ab tn htn_mem hdt
        have hmtn : m ≤ ‖γ tn‖ := hm_le tn htn_mem
        linarith
      have hΓ₂_eq_right : Set.EqOn Γ₂ (fun t => localLift p_n (γ t)) (Set.Icc tn tn1) := by
        intro t ht
        dsimp [Γ₂]
        by_cases hle : t ≤ tn
        · have hteq : t = tn := le_antisymm hle ht.1
          rw [ite_eq_left hle, hteq, ← hp_n, localLift_self]
        · rw [ite_eq_right hle]
      have hΓ₂_cont_left : ContinuousOn Γ₂ (Set.Icc a tn) :=
        hΓ₁_cont.congr fun t ht => by dsimp [Γ₂]; exact ite_eq_left ht.2
      have hΓ₂_cont_right : ContinuousOn Γ₂ (Set.Icc tn tn1) := by
        have hsub_ab : Set.Icc tn tn1 ⊆ Set.Icc a b :=
          fun t ht => ⟨ha_tn.trans ht.1, ht.2.trans htn1_mem.2⟩
        refine ((continuousOn_localLift p_n).comp (hγ.mono hsub_ab)
          (fun t ht => hclose t ht)).congr hΓ₂_eq_right
      have hunion : Set.Icc a tn1 = Set.Icc a tn ∪ Set.Icc tn tn1 :=
        (Set.Icc_union_Icc_eq_Icc ha_tn htn_le).symm
      have hΓ₂_cont : ContinuousOn Γ₂ (Set.Icc a tn1) := by
        rw [hunion]
        exact hΓ₂_cont_left.union_of_isClosed hΓ₂_cont_right isClosed_Icc isClosed_Icc
      refine ⟨Γ₂, hΓ₂_cont, ?_, ?_⟩
      · dsimp [Γ₂]; rw [ite_eq_left ha_tn]; exact hΓ₁_0
      · intro t ht
        by_cases hle : t ≤ tn
        · dsimp [Γ₂]; rw [ite_eq_left hle]; exact hΓ₁_exp t ⟨ht.1, hle⟩
        · dsimp [Γ₂]; rw [ite_eq_right hle]
          exact expMap_localLift (hclose t ⟨le_of_not_ge hle, ht.2⟩)
  obtain ⟨Γ, hΓ_cont, hΓ_0, hΓ_exp⟩ := hrec N le_rfl
  rw [hpt_N] at hΓ_cont hΓ_exp
  exact ⟨Γ, hΓ_cont, hΓ_0, hΓ_exp⟩

/-! ### 2. Grid-parity horizontal path separation in `[0, l] × ℝ` -/

private def toC (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((N : ℝ) * p.1 : ℝ) + ((N : ℝ) * p.2 : ℝ) * Complex.I

private lemma toC_re (N : ℕ) (p : ℝ × ℝ) : (toC N p).re = (N : ℝ) * p.1 := by
  simp [toC]

private lemma toC_im (N : ℕ) (p : ℝ × ℝ) : (toC N p).im = (N : ℝ) * p.2 := by
  simp [toC]

private lemma continuous_toC (N : ℕ) : Continuous (toC N) := by
  unfold toC; fun_prop

private lemma dist_toC_ge (N : ℕ) (p q : ℝ × ℝ) :
    (N : ℝ) * dist p q ≤ dist (toC N p) (toC N q) := by
  rw [Prod.dist_eq, Complex.dist_eq]
  have hre : (toC N p - toC N q).re = (N : ℝ) * (p.1 - q.1) := by
    simp [toC]; ring
  have him : (toC N p - toC N q).im = (N : ℝ) * (p.2 - q.2) := by
    simp [toC]; ring
  have h1 : |(N : ℝ) * (p.1 - q.1)| ≤ ‖toC N p - toC N q‖ := by
    rw [← hre]; exact Complex.abs_re_le_norm _
  have h2 : |(N : ℝ) * (p.2 - q.2)| ≤ ‖toC N p - toC N q‖ := by
    rw [← him]; exact Complex.abs_im_le_norm _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h1 h2
  rw [Real.dist_eq, Real.dist_eq, mul_max_of_nonneg _ _ (Nat.cast_nonneg N)]
  exact max_le h1 h2

private lemma gridPt_dist_hSeg {e : ℤ × ℤ} {z : ℂ} (hz : z ∈ hSeg e) :
    dist z (gridPt e) ≤ 1 := by
  rcases hz with ⟨h1, h2, h3⟩
  rw [Complex.dist_eq]
  have hre : (z - gridPt e).re = z.re - (e.1 : ℝ) := by simp [gridPt]
  have him : (z - gridPt e).im = 0 := by simp [gridPt, h3]
  have hsq : ‖z - gridPt e‖ = |z.re - (e.1 : ℝ)| := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    simp [Real.sqrt_mul_self_eq_abs]
  rw [hsq, abs_of_nonneg (by linarith)]
  linarith

private lemma gridPt_dist_vSeg {e : ℤ × ℤ} {z : ℂ} (hz : z ∈ vSeg e) :
    dist z (gridPt e) ≤ 1 := by
  rcases hz with ⟨h1, h2, h3⟩
  rw [Complex.dist_eq]
  have hre : (z - gridPt e).re = 0 := by simp [gridPt, h1]
  have him : (z - gridPt e).im = z.im - (e.2 : ℝ) := by simp [gridPt]
  have hsq : ‖z - gridPt e‖ = |z.im - (e.2 : ℝ)| := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    simp [Real.sqrt_mul_self_eq_abs]
  rw [hsq, abs_of_nonneg (by linarith)]
  linarith

/-- Any continuous path crossing `[0, l] × ℝ` horizontally from `x = 0` to `x = l` separates
`y ≤ yLo` from `y ≥ yHi` for any connected set `K ⊆ [0, l] × ℝ` at positive distance from the path. -/
theorem strip_path_separates {l yLo yHi δ : ℝ} (hl : 0 < l) (hδ : 0 < δ)
    {Γ : ℝ → ℝ × ℝ} (hΓ_cont : ContinuousOn Γ (Set.Icc 0 1))
    (hΓ_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (Γ t).1 ∧ (Γ t).1 ≤ l)
    (hΓ_0 : (Γ 0).1 = 0) (hΓ_1 : (Γ 1).1 = l)
    (hΓ_y : ∀ t ∈ Set.Icc (0 : ℝ) 1, yLo < (Γ t).2 ∧ (Γ t).2 < yHi)
    {K : Set (ℝ × ℝ)} (hK_conn : IsConnected K)
    (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_dist : ∀ p ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ dist p (Γ t))
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ K) (hp₁y : p₁.2 ≤ yLo)
    (hp₂ : p₂ ∈ K) (hp₂y : yHi ≤ p₂.2) : False := by
  have hyLo_lt_yHi : yLo < yHi :=
    (hΓ_y 0 ⟨le_rfl, zero_le_one⟩).1.trans (hΓ_y 0 ⟨le_rfl, zero_le_one⟩).2
  -- Clamp `K` vertically into `[yLo - 2, yHi + 2]` so it becomes bounded while staying connected and separated
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, max (yLo - 2) (min (yHi + 2) p.2))
  have hclamp_cont : Continuous clamp := by unfold clamp; fun_prop
  let Kc : Set (ℝ × ℝ) := clamp '' K
  have hKc_conn : IsConnected Kc := hK_conn.image clamp hclamp_cont.continuousOn
  have hKc_box : ∀ q ∈ Kc, 0 ≤ q.1 ∧ q.1 ≤ l ∧ yLo - 2 ≤ q.2 ∧ q.2 ≤ yHi + 2 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(hK_x p hp).1, (hK_x p hp).2, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hKc_dist : ∀ q ∈ Kc, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ' ≤ dist q (Γ t) := by
    rintro _ ⟨p, hp, rfl⟩ t ht
    by_cases h1 : p.2 < yLo - 2
    · have hcy : (clamp p).2 = yLo - 2 := by
        dsimp [clamp]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hdy : 2 ≤ dist (clamp p).2 (Γ t).2 := by
        rw [Real.dist_eq, hcy]
        have := (hΓ_y t ht).1
        rw [abs_of_neg (by linarith)]; linarith
      exact (min_le_right δ 1).trans ((by linarith : (1 : ℝ) ≤ 2).trans
        (hdy.trans (le_max_right _ _)))
    · by_cases h2 : yHi + 2 < p.2
      · have hcy : (clamp p).2 = yHi + 2 := by
          dsimp [clamp]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hdy : 2 ≤ dist (clamp p).2 (Γ t).2 := by
          rw [Real.dist_eq, hcy]
          have := (hΓ_y t ht).2
          rw [abs_of_nonneg (by linarith)]; linarith
        exact (min_le_right δ 1).trans ((by linarith : (1 : ℝ) ≤ 2).trans
          (hdy.trans (le_max_right _ _)))
      · have hceq : clamp p = p := by
          ext
          · rfl
          · dsimp [clamp]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hceq]
        exact (min_le_left δ 1).trans (hK_dist p hp t ht)
  -- Vertical gap between `Γ([0,1])` and `{yLo, yHi}`
  obtain ⟨t_lo, ht_lo, hmin_y⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp_continuousOn hΓ_cont)
  obtain ⟨t_hi, ht_hi, hmax_y⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp_continuousOn hΓ_cont)
  set η : ℝ := min (min δ' ((Γ t_lo).2 - yLo)) (min (yHi - (Γ t_hi).2) (min 1 l))
  have hη_pos : 0 < η := by
    refine lt_min (lt_min hδ'_pos ?_) (lt_min ?_ (lt_min zero_lt_one hl))
    · linarith [(hΓ_y t_lo ht_lo).1]
    · linarith [(hΓ_y t_hi ht_hi).2]
  -- Choose grid scale `N`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (30 / η)
  set N : ℕ := max N₀ 100
  have hN_ge : 30 / η < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 100)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 100
    linarith
  have hNη : 30 < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN_ge
  have hNδ' : 30 < (N : ℝ) * δ' := by
    have : η ≤ δ' := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith
  have hNlo : 30 < (N : ℝ) * ((Γ t_lo).2 - yLo) := by
    have : η ≤ (Γ t_lo).2 - yLo := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  have hNhi : 30 < (N : ℝ) * (yHi - (Γ t_hi).2) := by
    have : η ≤ yHi - (Γ t_hi).2 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have hNl : 30 < (N : ℝ) * l := by
    have : η ≤ l := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  -- Extend `Γ` continuously to `ℝ` and discretize `toC N ∘ Γ_ext` on `[0, 1]`
  let Γ_ext : ℝ → ℝ × ℝ := fun t => Γ (max 0 (min 1 t))
  have hΓ_ext_cont : Continuous (fun t => toC N (Γ_ext t)) := by
    refine (continuous_toC N).comp (hΓ_cont.comp_continuous (by fun_prop) ?_)
    intro t
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  obtain ⟨P, hP_ne, hPw, hPh, hPl, hP_close⟩ :=
    discretize_path_on_Icc hΓ_ext_cont zero_le_one
  have hΓ_ext_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ_ext t = Γ t := by
    intro t ht
    dsimp [Γ_ext]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hp0_eq : P.head hP_ne = (0, ⌊(N : ℝ) * (Γ 0).2⌋) := by
    rw [hPh, hΓ_ext_eq 0 ⟨le_rfl, zero_le_one⟩, toC_re, toC_im, hΓ_0, mul_zero, Int.floor_zero]
  have hp1_eq : P.getLast hP_ne = (⌊(N : ℝ) * l⌋, ⌊(N : ℝ) * (Γ 1).2⌋) := by
    rw [hPl, hΓ_ext_eq 1 ⟨zero_le_one, le_rfl⟩, toC_re, toC_im, hΓ_1]
  set y0 : ℤ := ⌊(N : ℝ) * (Γ 0).2⌋
  set y1 : ℤ := ⌊(N : ℝ) * (Γ 1).2⌋
  set xN : ℤ := ⌊(N : ℝ) * l⌋
  set xL : ℤ := -10
  set xR : ℤ := xN + 10
  set yBot : ℤ := ⌊(N : ℝ) * (yLo - 5)⌋
  have hxN_pos : 29 ≤ xN := by
    have : ((29 : ℤ) : ℝ) ≤ (N : ℝ) * l := by norm_num; linarith
    exact Int.le_floor.mpr this
  have hyP_bounds : ∀ w ∈ P, (N : ℝ) * yLo + 20 < (w.2 : ℝ) ∧ (w.2 : ℝ) < (N : ℝ) * yHi - 20 ∧
      -5 < (w.1 : ℝ) ∧ (w.1 : ℝ) < (N : ℝ) * l + 5 := by
    intro w hw
    obtain ⟨t, ht, hdist⟩ := hP_close w hw
    rw [hΓ_ext_eq t ht] at hdist
    have hre_d : |(w.1 : ℝ) - (N : ℝ) * (Γ t).1| < 3 := by
      have := Complex.abs_re_le_norm (gridPt w - toC N (Γ t))
      rw [← Complex.dist_eq] at this
      have hre : (gridPt w - toC N (Γ t)).re = (w.1 : ℝ) - (N : ℝ) * (Γ t).1 := by
        simp [gridPt, toC]
      rw [hre] at this; exact this.trans_lt hdist
    have him_d : |(w.2 : ℝ) - (N : ℝ) * (Γ t).2| < 3 := by
      have := Complex.abs_im_le_norm (gridPt w - toC N (Γ t))
      rw [← Complex.dist_eq] at this
      have him : (gridPt w - toC N (Γ t)).im = (w.2 : ℝ) - (N : ℝ) * (Γ t).2 := by
        simp [gridPt, toC]
      rw [him] at this; exact this.trans_lt hdist
    have hlo : (Γ t_lo).2 ≤ (Γ t).2 := hmin_y ht
    have hhi : (Γ t).2 ≤ (Γ t_hi).2 := hmax_y ht
    have hx := hΓ_x t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (abs_lt.mp him_d).1; nlinarith
    · have := (abs_lt.mp him_d).2; nlinarith
    · have := (abs_lt.mp hre_d).1; nlinarith
    · have := (abs_lt.mp hre_d).2; nlinarith
  have hy0_hi : (N : ℝ) * yLo + 20 < (y0 : ℝ) ∧ (y0 : ℝ) < (N : ℝ) * yHi - 20 := by
    have hw := hyP_bounds (P.head hP_ne) (List.head_mem hP_ne)
    rw [hp0_eq] at hw; exact ⟨hw.1, hw.2.1⟩
  have hy1_hi : (N : ℝ) * yLo + 20 < (y1 : ℝ) ∧ (y1 : ℝ) < (N : ℝ) * yHi - 20 := by
    have hw := hyP_bounds (P.getLast hP_ne) (List.getLast_mem hP_ne)
    rw [hp1_eq] at hw; exact ⟨hw.1, hw.2.1⟩
  have hyBot_lt : (yBot : ℝ) ≤ (N : ℝ) * (yLo - 5) := Int.floor_le _
  have hyBot_lt_y0 : yBot < y0 := by
    have : (yBot : ℝ) < (y0 : ℝ) := by linarith
    exact_mod_cast this
  have hyBot_lt_y1 : yBot < y1 := by
    have : (yBot : ℝ) < (y1 : ℝ) := by linarith
    exact_mod_cast this
  -- Close `P` into a 0-boundary cycle on the bottom via `A1..A5` (orient `A2` UPWARD!)
  let A1 := hLineWalk xN xR y1
  let A2 := vLineWalk xR yBot y1
  let A3 := hLineWalk xL xR yBot
  let A4 := vLineWalk xL yBot y0
  let A5 := hLineWalk xL 0 y0
  obtain ⟨hA1, hA1w, hA1h, hA1l, hA1m⟩ := hLineWalk_spec xN xR y1
  obtain ⟨hA2, hA2w, hA2h, hA2l, hA2m⟩ := vLineWalk_spec xR yBot y1
  obtain ⟨hA3, hA3w, hA3h, hA3l, hA3m⟩ := hLineWalk_spec xL xR yBot
  obtain ⟨hA4, hA4w, hA4h, hA4l, hA4m⟩ := vLineWalk_spec xL yBot y0
  obtain ⟨hA5, hA5w, hA5h, hA5l, hA5m⟩ := hLineWalk_spec xL 0 y0
  let hE : ℤ × ℤ → ZMod 2 := walkH P + walkH A1 + walkH A2 + walkH A3 + walkH A4 + walkH A5
  let vE : ℤ × ℤ → ZMod 2 := walkV P + walkV A1 + walkV A2 + walkV A3 + walkV A4 + walkV A5
  set B : ℤ := max (|xR| + 5) (max (|yBot| + 5) (|⌊(N : ℝ) * (yHi + 5)⌋| + 5))
  have hB_xR : xR < B := by
    have h1 : |xR| + 5 ≤ B := le_max_left _ _
    have h2 : xR ≤ |xR| := le_abs_self xR
    omega
  have hB_xL : -B < xL := by
    have h1 : |xR| + 5 ≤ B := le_max_left _ _
    omega
  have hE_bdry : ∀ p, bdry hE vE p = 0 := by
    intro p; dsimp only [hE, vE]
    rw [bdry_add, bdry_add, bdry_add, bdry_add, bdry_add,
      bdry_walk P hP_ne hPw, bdry_walk A1 hA1 hA1w, bdry_walk A2 hA2 hA2w,
      bdry_walk A3 hA3 hA3w, bdry_walk A4 hA4 hA4w, bdry_walk A5 hA5 hA5w,
      hp0_eq, hp1_eq, hA1h, hA1l, hA2h, hA2l, hA3h, hA3l, hA4h, hA4l, hA5h, hA5l]
    set a := (if p = (0, y0) then (1 : ZMod 2) else 0)
    set b := (if p = (xN, y1) then (1 : ZMod 2) else 0)
    set c := (if p = (xR, y1) then (1 : ZMod 2) else 0)
    set d := (if p = (xR, yBot) then (1 : ZMod 2) else 0)
    set e := (if p = (xL, yBot) then (1 : ZMod 2) else 0)
    set f := (if p = (xL, y0) then (1 : ZMod 2) else 0)
    have hring : a + b + (b + c) + (d + c) + (e + d) + (e + f) + (f + a) =
        (a + a) + (b + b) + (c + c) + (d + d) + (e + e) + (f + f) := by ring
    rw [hring, zmod2_add_self a, zmod2_add_self b, zmod2_add_self c,
      zmod2_add_self d, zmod2_add_self e, zmod2_add_self f]
    simp
  have hP_x_lt_B : ∀ w ∈ P, w.1 < B := by
    intro w hw
    have h1 := (hyP_bounds w hw).2.2.2
    have h2 : (N : ℝ) * l < (xN : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : w.1 ≤ xN + 5 := by
      have : (w.1 : ℝ) < ((xN + 6 : ℤ) : ℝ) := by push_cast; linarith
      have : w.1 < xN + 6 := by exact_mod_cast this
      omega
    omega
  have hE_suppH : ∀ k y, B ≤ k → hE (k, y) = 0 := by
    intro k y hk
    have h0 : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, w.1 < B) → walkH Q (k, y) = 0 := fun Q hQ => by
      by_contra hne; have := hQ _ (walkH_ne_zero_mem hne).1; dsimp at this; omega
    dsimp only [hE, Pi.add_apply]
    rw [h0 P hP_x_lt_B,
      h0 A1 (fun w hw => by have := hA1m w hw; omega),
      h0 A2 (fun w hw => by have := hA2m w hw; omega),
      h0 A3 (fun w hw => by have := hA3m w hw; omega),
      h0 A4 (fun w hw => by have := hA4m w hw; omega),
      h0 A5 (fun w hw => by have := hA5m w hw; omega)]; simp
  have hE_suppV : ∀ k y, B < k → vE (k, y) = 0 := by
    intro k y hk
    have h0 : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, w.1 ≤ B) → walkV Q (k, y) = 0 := fun Q hQ => by
      by_contra hne; have := hQ _ (walkV_ne_zero_mem hne).1; dsimp at this; omega
    dsimp only [vE, Pi.add_apply]
    rw [h0 P (fun w hw => (hP_x_lt_B w hw).le),
      h0 A1 (fun w hw => by have := hA1m w hw; omega),
      h0 A2 (fun w hw => by have := hA2m w hw; omega),
      h0 A3 (fun w hw => by have := hA3m w hw; omega),
      h0 A4 (fun w hw => by have := hA4m w hw; omega),
      h0 A5 (fun w hw => by have := hA5m w hw; omega)]; simp
  -- Scaled clamped connected set `KC := toC N '' Kc`
  let KC : Set ℂ := toC N '' Kc
  have hKC_conn : IsConnected KC := hKc_conn.image (toC N) (continuous_toC N).continuousOn
  have hKC_bdd : ∀ z ∈ KC, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ) := by
    rintro _ ⟨q, hq, rfl⟩
    have hb := hKc_box q hq
    rw [toC_re, toC_im]
    have hB1 : (|xR| : ℝ) + 5 ≤ (B : ℝ) := by
      have : |xR| + 5 ≤ B := le_max_left _ _
      exact_mod_cast this
    have hB2 : (|yBot| : ℝ) + 5 ≤ (B : ℝ) := by
      have : |yBot| + 5 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      exact_mod_cast this
    have hB3 : (|⌊(N : ℝ) * (yHi + 5)⌋| : ℝ) + 5 ≤ (B : ℝ) := by
      have : |⌊(N : ℝ) * (yHi + 5)⌋| + 5 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast this
    have hxN_lt : (N : ℝ) * l < (xN : ℝ) + 1 := Int.lt_floor_add_one _
    have hxR_eq : (xR : ℝ) = (xN : ℝ) + 10 := by push_cast [xR]; ring
    have hxR_abs : (xR : ℝ) ≤ (|xR| : ℝ) := by exact_mod_cast le_abs_self xR
    have hyBot_abs : -(yBot : ℝ) ≤ (|yBot| : ℝ) := by exact_mod_cast neg_le_abs yBot
    have hyBot_le' : (yBot : ℝ) ≤ (N : ℝ) * (yLo - 5) := Int.floor_le _
    have hyTop_abs : (⌊(N : ℝ) * (yHi + 5)⌋ : ℝ) ≤ (|⌊(N : ℝ) * (yHi + 5)⌋| : ℝ) := by
      exact_mod_cast le_abs_self _
    have hyTop_lt : (N : ℝ) * (yHi + 5) < (⌊(N : ℝ) * (yHi + 5)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN_pos
    have hq1_lo : 0 ≤ (N : ℝ) * q.1 := mul_nonneg hN_nonneg hb.1
    have hq1_hi : (N : ℝ) * q.1 ≤ (N : ℝ) * l := mul_le_mul_of_nonneg_left hb.2.1 hN_nonneg
    have hq2_lo : (N : ℝ) * (yLo - 2) ≤ (N : ℝ) * q.2 := mul_le_mul_of_nonneg_left hb.2.2.1 hN_nonneg
    have hq2_hi : (N : ℝ) * q.2 ≤ (N : ℝ) * (yHi + 2) := mul_le_mul_of_nonneg_left hb.2.2.2 hN_nonneg
    have hNy_lo : (N : ℝ) * (yLo - 5) ≤ (N : ℝ) * (yLo - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hN_nonneg
    have hNy_hi : (N : ℝ) * (yHi + 2) ≤ (N : ℝ) * (yHi + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hN_nonneg
    have hB_pos : 0 ≤ (B : ℝ) := by
      have : (0 : ℝ) ≤ (|xR| : ℝ) := by exact_mod_cast abs_nonneg xR
      linarith
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Disjointness of `KC` from every nonzero horizontal/vertical edge of `hE, vE`
  have hKC_far_Γ : ∀ z ∈ KC, ∀ t ∈ Set.Icc (0 : ℝ) 1, 30 < dist z (toC N (Γ t)) := by
    rintro _ ⟨q, hq, rfl⟩ t ht
    have h1 := hKc_dist q hq t ht
    have h2 := dist_toC_ge N q (Γ t)
    nlinarith
  have hKH : ∀ e, hE e ≠ 0 → Disjoint KC (hSeg e) := by
    intro e he
    have hcases : walkH P e ≠ 0 ∨ walkH A1 e ≠ 0 ∨ walkH A2 e ≠ 0 ∨
        walkH A3 e ≠ 0 ∨ walkH A4 e ≠ 0 ∨ walkH A5 e ≠ 0 := by
      by_contra hall; push_neg at hall
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      apply he; dsimp only [hE, Pi.add_apply]; rw [h1, h2, h3, h4, h5, h6]; simp
    rw [Set.disjoint_left]
    rintro z hzKC hze
    rcases hzKC with ⟨q, hq, rfl⟩
    have hqb := hKc_box q hq
    rcases hcases with h | h | h | h | h | h
    · have hm := (walkH_ne_zero_mem h).1
      obtain ⟨t, ht, hdt⟩ := hP_close e hm
      rw [hΓ_ext_eq t ht] at hdt
      have hd1 : dist (toC N q) (gridPt e) ≤ 1 := gridPt_dist_hSeg hze
      have hfar := hKC_far_Γ (toC N q) ⟨q, hq, rfl⟩ t ht
      have htri := dist_triangle (toC N q) (gridPt e) (toC N (Γ t))
      linarith
    · -- A1: y = y1, x ∈ [xN, xR]. If `z.re ≤ N*l`, then `xN ≤ z.re ≤ N*l < xN + 1` so dist to `toC N (Γ 1)` ≤ 3!
      have hm := hA1m e (walkH_ne_zero_mem h).1
      have hre := hze.1; have him := hze.2.2
      rw [toC_re] at hre; rw [toC_im] at him
      have he1 : (xN : ℝ) ≤ (e.1 : ℝ) := by exact_mod_cast (by omega : xN ≤ e.1)
      have hxN_lt : (N : ℝ) * l < (xN : ℝ) + 1 := Int.lt_floor_add_one _
      have hy1_le : (y1 : ℝ) ≤ (N : ℝ) * (Γ 1).2 := Int.floor_le _
      have hy1_lt : (N : ℝ) * (Γ 1).2 < (y1 : ℝ) + 1 := Int.lt_floor_add_one _
      have hdist_re : |(N : ℝ) * q.1 - (N : ℝ) * (Γ 1).1| ≤ 1 := by
        have hq_le : (N : ℝ) * q.1 ≤ (N : ℝ) * l := mul_le_mul_of_nonneg_left hqb.2.1 hN_pos.le
        rw [hΓ_1, abs_le]; constructor <;> linarith
      have hdist_im : |(N : ℝ) * q.2 - (N : ℝ) * (Γ 1).2| ≤ 1 := by
        rw [him, hm.1, abs_le]; constructor <;> linarith
      have hnorm : dist (toC N q) (toC N (Γ 1)) ≤ 2 := by
        rw [Complex.dist_eq]
        have h1 : ‖toC N q - toC N (Γ 1)‖ ≤ |(toC N q - toC N (Γ 1)).re| + |(toC N q - toC N (Γ 1)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        have hr : (toC N q - toC N (Γ 1)).re = (N : ℝ) * q.1 - (N : ℝ) * (Γ 1).1 := by simp [toC]
        have hi : (toC N q - toC N (Γ 1)).im = (N : ℝ) * q.2 - (N : ℝ) * (Γ 1).2 := by simp [toC]
        rw [hr, hi] at h1; linarith
      have hfar := hKC_far_Γ (toC N q) ⟨q, hq, rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
      linarith
    · -- A2 is vertical, so walkH A2 = 0 (actually `w.1 = xR` for both endpoints of `e`!)
      have hm1 := (hA2m e (walkH_ne_zero_mem h).1).1
      have hm2 := (hA2m (e.1 + 1, e.2) (walkH_ne_zero_mem h).2).1
      dsimp at hm2; omega
    · -- A3: y = yBot ≤ N*(yLo - 5), whereas `q.2 ≥ yLo - 2`
      have hm := (hA3m e (walkH_ne_zero_mem h).1).1
      have him := hze.2.2; rw [toC_im, hm] at him
      have hq_lo : (N : ℝ) * (yLo - 2) ≤ (N : ℝ) * q.2 := mul_le_mul_of_nonneg_left hqb.2.2.1 hN_pos.le
      have hgap : (N : ℝ) * (yLo - 5) + 3 * (N : ℝ) = (N : ℝ) * (yLo - 2) := by ring
      linarith [hyBot_lt]
    · -- A4 is vertical
      have hm1 := (hA4m e (walkH_ne_zero_mem h).1).1
      have hm2 := (hA4m (e.1 + 1, e.2) (walkH_ne_zero_mem h).2).1
      dsimp at hm2; omega
    · -- A5: y = y0, x ∈ [xL, 0]. Since `e.1 + 1 ≤ 0`, `z.re ≤ (e.1 : ℝ) + 1 ≤ 0`, so `z.re = 0`!
      have hm1 := hA5m e (walkH_ne_zero_mem h).1
      have hm2 := hA5m (e.1 + 1, e.2) (walkH_ne_zero_mem h).2
      have hre2 := hze.2.1; have him := hze.2.2
      rw [toC_re] at hre2; rw [toC_im] at him
      have he2 : (e.1 : ℝ) + 1 ≤ 0 := by
        have : e.1 + 1 ≤ 0 := by have := hm2.2.2; dsimp at this; omega
        exact_mod_cast this
      have hq1_0 : (N : ℝ) * q.1 = 0 := by
        have hnn : 0 ≤ (N : ℝ) * q.1 := mul_nonneg hN_pos.le hqb.1
        linarith
      have hy0_le : (y0 : ℝ) ≤ (N : ℝ) * (Γ 0).2 := Int.floor_le _
      have hy0_lt : (N : ℝ) * (Γ 0).2 < (y0 : ℝ) + 1 := Int.lt_floor_add_one _
      have hdist_im : |(N : ℝ) * q.2 - (N : ℝ) * (Γ 0).2| ≤ 1 := by
        rw [him, hm1.1, abs_le]; constructor <;> linarith
      have hnorm : dist (toC N q) (toC N (Γ 0)) ≤ 2 := by
        rw [Complex.dist_eq]
        have h1 : ‖toC N q - toC N (Γ 0)‖ ≤ |(toC N q - toC N (Γ 0)).re| + |(toC N q - toC N (Γ 0)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        have hr : (toC N q - toC N (Γ 0)).re = 0 := by simp [toC, hq1_0, hΓ_0]
        have hi : (toC N q - toC N (Γ 0)).im = (N : ℝ) * q.2 - (N : ℝ) * (Γ 0).2 := by simp [toC]
        rw [hr, hi, abs_zero, zero_add] at h1; linarith
      have hfar := hKC_far_Γ (toC N q) ⟨q, hq, rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
      linarith
  have hKV : ∀ e, vE e ≠ 0 → Disjoint KC (vSeg e) := by
    intro e he
    have hcases : walkV P e ≠ 0 ∨ walkV A1 e ≠ 0 ∨ walkV A2 e ≠ 0 ∨
        walkV A3 e ≠ 0 ∨ walkV A4 e ≠ 0 ∨ walkV A5 e ≠ 0 := by
      by_contra hall; push_neg at hall
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      apply he; dsimp only [vE, Pi.add_apply]; rw [h1, h2, h3, h4, h5, h6]; simp
    rw [Set.disjoint_left]
    rintro z hzKC hze
    rcases hzKC with ⟨q, hq, rfl⟩
    have hqb := hKc_box q hq
    rcases hcases with h | h | h | h | h | h
    · have hm := (walkV_ne_zero_mem h).1
      obtain ⟨t, ht, hdt⟩ := hP_close e hm
      rw [hΓ_ext_eq t ht] at hdt
      have hd1 : dist (toC N q) (gridPt e) ≤ 1 := gridPt_dist_vSeg hze
      have hfar := hKC_far_Γ (toC N q) ⟨q, hq, rfl⟩ t ht
      have htri := dist_triangle (toC N q) (gridPt e) (toC N (Γ t))
      linarith
    · have hm1 := (hA1m e (walkV_ne_zero_mem h).1).1
      have hm2 := (hA1m (e.1, e.2 + 1) (walkV_ne_zero_mem h).2).1
      dsimp at hm2; omega
    · -- A2: x = xR > N*l
      have hm := (hA2m e (walkV_ne_zero_mem h).1).1
      have hre := hze.1; rw [toC_re, hm] at hre
      have hxN_lt : (N : ℝ) * l < (xN : ℝ) + 1 := Int.lt_floor_add_one _
      have hxR_eq : (xR : ℝ) = (xN : ℝ) + 10 := by push_cast [xR]; ring
      have hq_hi : (N : ℝ) * q.1 ≤ (N : ℝ) * l := mul_le_mul_of_nonneg_left hqb.2.1 hN_pos.le
      linarith
    · have hm1 := (hA3m e (walkV_ne_zero_mem h).1).1
      have hm2 := (hA3m (e.1, e.2 + 1) (walkV_ne_zero_mem h).2).1
      dsimp at hm2; omega
    · -- A4: x = xL = -10 < 0
      have hm := (hA4m e (walkV_ne_zero_mem h).1).1
      have hre := hze.1; rw [toC_re, hm] at hre
      have hxL_eq : (xL : ℝ) = -10 := by norm_num [xL]
      have hq_lo : 0 ≤ (N : ℝ) * q.1 := mul_nonneg hN_pos.le hqb.1
      linarith
    · have hm1 := (hA5m e (walkV_ne_zero_mem h).1).1
      have hm2 := (hA5m (e.1, e.2 + 1) (walkV_ne_zero_mem h).2).1
      dsimp at hm2; omega
  -- Evaluate parity at `z₁ = toC N (clamp p₁)` (`y ∈ [yLo - 2, yLo]`) and `z₂ = toC N (clamp p₂)` (`y ∈ [yHi, yHi + 2]`)
  have hcp1_y : yLo - 2 ≤ (clamp p₁).2 ∧ (clamp p₁).2 ≤ yLo := by
    dsimp [clamp]
    refine ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans hp₁y)⟩
  have hcp2_y : yHi ≤ (clamp p₂).2 := by
    dsimp [clamp]
    exact le_trans (le_min (by linarith) hp₂y) (le_max_right _ _)
  set z₁ : ℂ := toC N (clamp p₁)
  set z₂ : ℂ := toC N (clamp p₂)
  set c₁ : ℤ × ℤ := (⌊z₁.re⌋, ⌊z₁.im⌋)
  set c₂ : ℤ × ℤ := (⌊z₂.re⌋, ⌊z₂.im⌋)
  have hz₁c : z₁ ∈ cellSq c₁ :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hz₂c : z₂ ∈ cellSq c₂ :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hc₂_high : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, (w.2 : ℝ) < (N : ℝ) * yHi - 10) →
      ∀ k : ℤ, walkV Q (k, c₂.2) = 0 := by
    intro Q hQ k
    by_contra hne
    have hw := hQ _ (walkV_ne_zero_mem hne).1
    dsimp at hw
    have hc2_ge : (N : ℝ) * yHi - 1 < (c₂.2 : ℝ) := by
      have h1 : (N : ℝ) * yHi ≤ z₂.im := by
        rw [toC_im]; exact mul_le_mul_of_nonneg_left hcp2_y (le_of_lt hN_pos)
      have h2 : z₂.im < (c₂.2 : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    linarith
  have hpar2 : parity vE B c₂ = 0 := by
    unfold parity
    refine Finset.sum_eq_zero fun k _ => ?_
    dsimp only [vE, Pi.add_apply]
    have hA2_hi : ∀ w ∈ A2, (w.2 : ℝ) < (N : ℝ) * yHi - 10 := by
      intro w hw
      have hle : w.2 ≤ y1 := by have := (hA2m w hw).2.2; rw [max_eq_right hyBot_lt_y1.le] at this; exact this
      have h1 : (w.2 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast hle
      linarith [hy1_hi.2]
    have hA3_hi : ∀ w ∈ A3, (w.2 : ℝ) < (N : ℝ) * yHi - 10 := by
      intro w hw
      have h1 : w.2 = yBot := (hA3m w hw).1
      have h2 : (N : ℝ) * yLo < (N : ℝ) * yHi := mul_lt_mul_of_pos_left hyLo_lt_yHi hN_pos
      have h3 : (N : ℝ) * (yLo - 5) + 5 * (N : ℝ) = (N : ℝ) * yLo := by ring
      have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 100
      rw [h1]; linarith [hyBot_lt]
    have hA4_hi : ∀ w ∈ A4, (w.2 : ℝ) < (N : ℝ) * yHi - 10 := by
      intro w hw
      have hle : w.2 ≤ y0 := by have := (hA4m w hw).2.2; rw [max_eq_right hyBot_lt_y0.le] at this; exact this
      have h1 : (w.2 : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hle
      linarith [hy0_hi.2]
    rw [hc₂_high P (fun w hw => by linarith [(hyP_bounds w hw).2.1]) k,
      hc₂_high A1 (fun w hw => by rw [(hA1m w hw).1]; linarith [hy1_hi.2]) k,
      hc₂_high A2 hA2_hi k, hc₂_high A3 hA3_hi k, hc₂_high A4 hA4_hi k,
      hc₂_high A5 (fun w hw => by rw [(hA5m w hw).1]; linarith [hy0_hi.2]) k]
    simp
  have hc₁_im : (N : ℝ) * (yLo - 2) - 1 < (c₁.2 : ℝ) ∧ (c₁.2 : ℝ) ≤ (N : ℝ) * yLo := by
    have hlo : (N : ℝ) * (yLo - 2) ≤ z₁.im := by
      rw [toC_im]; exact mul_le_mul_of_nonneg_left hcp1_y.1 (le_of_lt hN_pos)
    have hhi : z₁.im ≤ (N : ℝ) * yLo := by
      rw [toC_im]; exact mul_le_mul_of_nonneg_left hcp1_y.2 (le_of_lt hN_pos)
    exact ⟨by have := Int.lt_floor_add_one z₁.im; linarith, (Int.floor_le z₁.im).trans hhi⟩
  have hc₁_re : 0 ≤ c₁.1 ∧ c₁.1 ≤ xN := by
    have h1 : z₁.re = (N : ℝ) * p₁.1 := by rw [toC_re]
    have hlo : 0 ≤ z₁.re := by rw [h1]; exact mul_nonneg (le_of_lt hN_pos) (hK_x p₁ hp₁).1
    have hhi : z₁.re ≤ (N : ℝ) * l := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (hK_x p₁ hp₁).2 (le_of_lt hN_pos)
    exact ⟨Int.floor_nonneg.mpr hlo, Int.floor_mono hhi⟩
  have hpar1 : parity vE B c₁ = 1 := by
    have hsum_add : parity vE B c₁ =
        parity (walkV P) B c₁ + parity (walkV A1) B c₁ +
        parity (walkV A2) B c₁ + parity (walkV A3) B c₁ +
        parity (walkV A4) B c₁ + parity (walkV A5) B c₁ := by
      unfold parity; simp only [vE, Pi.add_apply, Finset.sum_add_distrib]
    have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 100
    have hgap_lo : (N : ℝ) * (yLo - 5) + 3 * (N : ℝ) = (N : ℝ) * (yLo - 2) := by ring
    have hzero : ∀ Q : List (ℤ × ℤ),
        (∀ w ∈ Q, w.1 ≤ c₁.1 ∨ (N : ℝ) * yLo < (w.2 : ℝ) ∨ (w.2 : ℝ) ≤ (N : ℝ) * (yLo - 5)) →
        parity (walkV Q) B c₁ = 0 := by
      intro Q hQ; unfold parity; refine Finset.sum_eq_zero fun k hk => ?_
      have hkd := (Finset.mem_Ioc.mp hk).1
      by_contra hne
      have hw := hQ _ (walkV_ne_zero_mem hne).1
      dsimp at hw
      rcases hw with h1 | h2 | h3
      · omega
      · linarith [hc₁_im.2]
      · linarith [hc₁_im.1]
    have hA2_one : parity (walkV A2) B c₁ = 1 := by
      have hA2_eq : A2 = vLineFrom 1 xR yBot (y1 - yBot).toNat := by
        dsimp only [A2, vLineWalk]; exact ite_eq_left hyBot_lt_y1.le
      have hyBot_le_c1 : yBot ≤ c₁.2 := by
        have : (yBot : ℝ) < (c₁.2 : ℝ) := by linarith [hyBot_lt, hc₁_im.1]
        have : yBot < c₁.2 := by exact_mod_cast this
        omega
      have hc1_lt_y1 : c₁.2 < y1 := by
        have : (c₁.2 : ℝ) < (y1 : ℝ) := by linarith [hc₁_im.2, hy1_hi.1]
        exact_mod_cast this
      have hval : ∀ k ∈ Finset.Ioc c₁.1 B,
          walkV A2 (k, c₁.2) = if k = xR then 1 else 0 := by
        intro k _; rw [hA2_eq, walkV_vLineFrom_up]
        have hrng : yBot ≤ c₁.2 ∧ c₁.2 < yBot + ((y1 - yBot).toNat : ℤ) := by omega
        simp only [hrng.1, hrng.2, and_true]
      unfold parity; rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq']
      have hmem : xR ∈ Finset.Ioc c₁.1 B := Finset.mem_Ioc.mpr ⟨by omega, hB_xR.le⟩
      simp [hmem]
    rw [hsum_add,
      hzero P (fun w hw => Or.inr (Or.inl (by linarith [(hyP_bounds w hw).1]))),
      hzero A1 (fun w hw => Or.inr (Or.inl (by have := (hA1m w hw).1; rw [this]; linarith [hy1_hi.1]))),
      hA2_one,
      hzero A3 (fun w hw => Or.inr (Or.inr (by have := (hA3m w hw).1; rw [this]; exact hyBot_lt))),
      hzero A4 (fun w hw => Or.inl (by have := (hA4m w hw).1; omega)),
      hzero A5 (fun w hw => Or.inr (Or.inl (by have := (hA5m w hw).1; rw [this]; linarith [hy0_hi.1])))]
    simp
  have hpeq := parity_const_on_connected hE_bdry hE_suppH hE_suppV
    hKC_conn hKC_bdd hKH hKV
    ⟨clamp p₁, ⟨p₁, hp₁, rfl⟩, rfl⟩ hz₁c
    ⟨clamp p₂, ⟨p₂, hp₂, rfl⟩, rfl⟩ hz₂c
  rw [hpar1, hpar2] at hpeq
  exact absurd hpeq (by decide)

/-! ### 3. Open strip regions `BelowStrip`, `AboveStrip`, and general compact separation -/

/-- Open vertical strip `(0, l) × ℝ`. -/
def StripOpen (l : ℝ) : Set (ℝ × ℝ) := Set.Ioo 0 l ×ˢ Set.univ

/-- Points in `(0, l) × ℝ` connected in `(0, l) × ℝ \ K` to arbitrarily low heights below `K`. -/
def BelowStrip (l : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p ∈ StripOpen l | ∃ y₀ : ℝ, (∀ q ∈ K, y₀ < q.2) ∧ JoinedIn (StripOpen l \ K) p (l / 2, y₀)}

/-- Points in `(0, l) × ℝ` connected in `(0, l) × ℝ \ K` to arbitrarily high heights above `K`. -/
def AboveStrip (l : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p ∈ StripOpen l | ∃ y₁ : ℝ, (∀ q ∈ K, q.2 < y₁) ∧ JoinedIn (StripOpen l \ K) p (l / 2, y₁)}

lemma isOpen_stripOpen (l : ℝ) : IsOpen (StripOpen l) :=
  isOpen_Ioo.prod isOpen_univ

lemma isOpen_belowStrip {l : ℝ} {K : Set (ℝ × ℝ)} (hK : IsClosed K) :
    IsOpen (BelowStrip l K) := by
  rw [Metric.isOpen_iff]
  intro p ⟨hpS, y₀, hy₀, hjoin⟩
  have hopen : IsOpen (StripOpen l \ K) := (isOpen_stripOpen l).sdiff hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hjoin.source_mem
  refine ⟨r, hr, fun q hq => ?_⟩
  have hball_sub : Metric.ball p r ⊆ StripOpen l \ K := hball
  have hqp : JoinedIn (StripOpen l \ K) q p :=
    ((convex_ball p r).isPathConnected ⟨p, Metric.mem_ball_self hr⟩).joinedIn q hq p
      (Metric.mem_ball_self hr) |>.mono hball_sub
  exact ⟨(hball hq).1, y₀, hy₀, hqp.trans hjoin⟩

lemma isOpen_aboveStrip {l : ℝ} {K : Set (ℝ × ℝ)} (hK : IsClosed K) :
    IsOpen (AboveStrip l K) := by
  rw [Metric.isOpen_iff]
  intro p ⟨hpS, y₁, hy₁, hjoin⟩
  have hopen : IsOpen (StripOpen l \ K) := (isOpen_stripOpen l).sdiff hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hjoin.source_mem
  refine ⟨r, hr, fun q hq => ?_⟩
  have hball_sub : Metric.ball p r ⊆ StripOpen l \ K := hball
  have hqp : JoinedIn (StripOpen l \ K) q p :=
    ((convex_ball p r).isPathConnected ⟨p, Metric.mem_ball_self hr⟩).joinedIn q hq p
      (Metric.mem_ball_self hr) |>.mono hball_sub
  exact ⟨(hball hq).1, y₁, hy₁, hqp.trans hjoin⟩

lemma mem_belowStrip_of_lt {l : ℝ} (hl : 0 < l) {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hpS : p ∈ StripOpen l) (hlt : ∀ q ∈ K, p.2 < q.2) :
    p ∈ BelowStrip l K := by
  refine ⟨hpS, p.2, hlt, ?_⟩
  have hconv : Convex ℝ (Set.Ioo 0 l ×ˢ {p.2}) := (convex_Ioo 0 l).prod (convex_singleton p.2)
  have hsub : Set.Ioo 0 l ×ˢ {p.2} ⊆ StripOpen l \ K := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨hx, trivial⟩, fun hmem => lt_irrefl p.2 (hlt (x, p.2) hmem)⟩
  exact (hconv.isPathConnected ⟨p, hpS.1, rfl⟩).joinedIn p ⟨hpS.1, rfl⟩ (l / 2, p.2)
    ⟨⟨by linarith, by linarith⟩, rfl⟩ |>.mono hsub

lemma mem_aboveStrip_of_gt {l : ℝ} (hl : 0 < l) {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hpS : p ∈ StripOpen l) (hgt : ∀ q ∈ K, q.2 < p.2) :
    p ∈ AboveStrip l K := by
  refine ⟨hpS, p.2, hgt, ?_⟩
  have hconv : Convex ℝ (Set.Ioo 0 l ×ˢ {p.2}) := (convex_Ioo 0 l).prod (convex_singleton p.2)
  have hsub : Set.Ioo 0 l ×ˢ {p.2} ⊆ StripOpen l \ K := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨hx, trivial⟩, fun hmem => lt_irrefl p.2 (hgt (x, p.2) hmem)⟩
  exact (hconv.isPathConnected ⟨p, hpS.1, rfl⟩).joinedIn p ⟨hpS.1, rfl⟩ (l / 2, p.2)
    ⟨⟨by linarith, by linarith⟩, rfl⟩ |>.mono hsub

lemma belowStrip_shiftY (l s : ℝ) (K : Set (ℝ × ℝ)) :
    BelowStrip l (shiftY s '' K) = shiftY s '' BelowStrip l K := by
  ext ⟨x, y⟩
  have hcont_pos : Continuous (shiftY s) := by unfold shiftY; fun_prop
  have hcont_neg : Continuous (shiftY (-s)) := by unfold shiftY; fun_prop
  constructor
  · rintro ⟨hpS, y₀, hy₀, hjoin⟩
    refine ⟨(x, y - s), ⟨⟨hpS.1, trivial⟩, y₀ - s, ?_, ?_⟩, by simp [shiftY]⟩
    · intro q hq
      have := hy₀ (shiftY s q) ⟨q, hq, rfl⟩
      dsimp [shiftY] at this; linarith
    · obtain ⟨γ, hγ⟩ := hjoin
      refine ⟨(γ.map hcont_neg).cast (by simp [shiftY, sub_eq_add_neg]) (by simp [shiftY, sub_eq_add_neg]), fun t => ?_⟩
      have ht := hγ t
      refine ⟨⟨ht.1.1, trivial⟩, fun hmem => ht.2 ⟨shiftY (-s) (γ t), hmem, ?_⟩⟩
      ext <;> simp [shiftY]
  · rintro ⟨⟨x', y'⟩, ⟨hpS, y₀, hy₀, hjoin⟩, heq⟩
    simp only [shiftY, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨⟨hpS.1, trivial⟩, y₀ + s, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      dsimp [shiftY]; linarith [hy₀ q hq]
    · obtain ⟨γ, hγ⟩ := hjoin
      refine ⟨(γ.map hcont_pos).cast (by simp [shiftY]) (by simp [shiftY]), fun t => ?_⟩
      have ht := hγ t
      refine ⟨⟨ht.1.1, trivial⟩, ?_⟩
      rintro ⟨q, hqK, hqeq⟩
      have hq' : γ t = q := by
        have h1 : shiftY s q = shiftY s (γ t) := hqeq
        have h2 := congrArg (shiftY (-s)) h1
        simpa [shiftY] using h2.symm
      exact ht.2 (hq' ▸ hqK)

lemma aboveStrip_shiftY (l s : ℝ) (K : Set (ℝ × ℝ)) :
    AboveStrip l (shiftY s '' K) = shiftY s '' AboveStrip l K := by
  ext ⟨x, y⟩
  have hcont_pos : Continuous (shiftY s) := by unfold shiftY; fun_prop
  have hcont_neg : Continuous (shiftY (-s)) := by unfold shiftY; fun_prop
  constructor
  · rintro ⟨hpS, y₁, hy₁, hjoin⟩
    refine ⟨(x, y - s), ⟨⟨hpS.1, trivial⟩, y₁ - s, ?_, ?_⟩, by simp [shiftY]⟩
    · intro q hq
      have := hy₁ (shiftY s q) ⟨q, hq, rfl⟩
      dsimp [shiftY] at this; linarith
    · obtain ⟨γ, hγ⟩ := hjoin
      refine ⟨(γ.map hcont_neg).cast (by simp [shiftY, sub_eq_add_neg]) (by simp [shiftY, sub_eq_add_neg]), fun t => ?_⟩
      have ht := hγ t
      refine ⟨⟨ht.1.1, trivial⟩, fun hmem => ht.2 ⟨shiftY (-s) (γ t), hmem, ?_⟩⟩
      ext <;> simp [shiftY]
  · rintro ⟨⟨x', y'⟩, ⟨hpS, y₁, hy₁, hjoin⟩, heq⟩
    simp only [shiftY, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨⟨hpS.1, trivial⟩, y₁ + s, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      dsimp [shiftY]; linarith [hy₁ q hq]
    · obtain ⟨γ, hγ⟩ := hjoin
      refine ⟨(γ.map hcont_pos).cast (by simp [shiftY]) (by simp [shiftY]), fun t => ?_⟩
      have ht := hγ t
      refine ⟨⟨ht.1.1, trivial⟩, ?_⟩
      rintro ⟨q, hqK, hqeq⟩
      have hq' : γ t = q := by
        have h1 : shiftY s q = shiftY s (γ t) := hqeq
        have h2 := congrArg (shiftY (-s)) h1
        simpa [shiftY] using h2.symm
      exact ht.2 (hq' ▸ hqK)

/-- A compact connected crossing `K ⊆ [0, l] × ℝ` separates `BelowStrip l K` from `AboveStrip l K`. -/
theorem disjoint_belowStrip_aboveStrip {l : ℝ} (hl : 0 < l)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K) (hK_R : ∃ y, (l, y) ∈ K) :
    Disjoint (BelowStrip l K) (AboveStrip l K) := by
  rw [Set.disjoint_left]
  intro p ⟨_, y₀, hy₀, hjoin0⟩ ⟨_, y₁, hy₁, hjoin1⟩
  obtain ⟨γ, hγ_mem⟩ := hjoin0.symm.trans hjoin1
  -- Extend `γ` on `Icc 0 1` by vertical segments to `mY` (below `K` and `γ`) and `MY` (above `K` and `γ`)
  let g0 : ℝ → ℝ × ℝ := fun t => γ ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg0_cont : Continuous g0 :=
    γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  obtain ⟨t_lo, _, ht_lo⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp hg0_cont).continuousOn
  obtain ⟨t_hi, _, ht_hi⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp hg0_cont).continuousOn
  obtain ⟨q_lo, hq_lo, hq_lo_min⟩ :=
    hK_comp.exists_isMinOn hK_conn.nonempty continuous_snd.continuousOn
  obtain ⟨q_hi, hq_hi, hq_hi_max⟩ :=
    hK_comp.exists_isMaxOn hK_conn.nonempty continuous_snd.continuousOn
  set mY : ℝ := min (g0 t_lo).2 (min y₀ q_lo.2) - 1
  set MY : ℝ := max (g0 t_hi).2 (max y₁ q_hi.2) + 1
  have hmY_lt_MY : mY < MY := by
    have h1 : mY < y₀ := by
      have : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h2 : y₀ < q_lo.2 := hy₀ q_lo hq_lo
    have h3 : q_lo.2 < y₁ := hy₁ q_lo hq_lo
    have h4 : y₁ < MY := by
      have : y₁ ≤ max (g0 t_hi).2 (max y₁ q_hi.2) := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    linarith
  -- Reparametrize `γ` with vertical end-segments: `[0, 1/3]` from `(l/2, mY)` to `(l/2, y₀)`,
  -- `[1/3, 2/3]` along `γ`, `[2/3, 1]` from `(l/2, y₁)` to `(l/2, MY)`
  let η : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 3 then (l / 2, mY + 3 * t * (y₀ - mY))
    else if t ≤ 2 / 3 then g0 (3 * t - 1)
    else (l / 2, y₁ + (3 * t - 2) * (MY - y₁))
  have hg0_0 : g0 0 = (l / 2, y₀) := by
    dsimp [g0]; convert γ.source using 2; ext; simp
  have hg0_1 : g0 1 = (l / 2, y₁) := by
    dsimp [g0]; convert γ.target using 2; ext; simp
  have hη_cont : Continuous η := by
    have hc1 : ContinuousOn η (Set.Iic (1 / 3 : ℝ)) := by
      refine (by fun_prop : Continuous fun t : ℝ => (l / 2, mY + 3 * t * (y₀ - mY))).continuousOn.congr ?_
      intro t ht; dsimp [η]; exact ite_eq_left ht
    have hc2 : ContinuousOn η (Set.Icc (1 / 3 : ℝ) (2 / 3)) := by
      refine (hg0_cont.comp (by fun_prop : Continuous fun t : ℝ => 3 * t - 1)).continuousOn.congr ?_
      intro t ht
      dsimp [η]
      by_cases h1 : t ≤ 1 / 3
      · have ht1 : t = 1 / 3 := le_antisymm h1 ht.1
        rw [ite_eq_left h1, ht1]; norm_num [hg0_0]
      · rw [ite_eq_right h1, ite_eq_left ht.2]
    have hc3 : ContinuousOn η (Set.Ici (2 / 3 : ℝ)) := by
      refine (by fun_prop : Continuous fun t : ℝ => (l / 2, y₁ + (3 * t - 2) * (MY - y₁))).continuousOn.congr ?_
      intro t ht
      dsimp [η]
      have ht' : (2 / 3 : ℝ) ≤ t := ht
      have h1 : ¬ t ≤ 1 / 3 := by linarith
      by_cases h2 : t ≤ 2 / 3
      · have ht2 : t = 2 / 3 := le_antisymm h2 ht
        rw [ite_eq_right h1, ite_eq_left h2, ht2]; norm_num [hg0_1]
      · rw [ite_eq_right h1, ite_eq_right h2]
    have hc12 : ContinuousOn η (Set.Iic (2 / 3 : ℝ)) := by
      rw [show Set.Iic (2 / 3 : ℝ) = Set.Iic (1 / 3) ∪ Set.Icc (1 / 3) (2 / 3) by
        ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
        constructor
        · intro h; rcases le_total t (1 / 3 : ℝ) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h⟩
        · rintro (h | ⟨_, h⟩) <;> linarith]
      exact hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
    have hall : ContinuousOn η Set.univ := by
      rw [show (Set.univ : Set ℝ) = Set.Iic (2 / 3 : ℝ) ∪ Set.Ici (2 / 3 : ℝ) by
        ext t; simp [le_total]]
      exact hc12.union_of_isClosed hc3 isClosed_Iic isClosed_Ici
    exact continuousOn_univ.mp hall
  have hη_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ StripOpen l \ K ∧ mY ≤ (η t).2 ∧ (η t).2 ≤ MY := by
    intro t ht
    dsimp [η]
    split_ifs with h1 h2
    · have hy_le_y0 : mY + 3 * t * (y₀ - mY) ≤ y₀ := by
        have hmy : mY ≤ y₀ := by
          have : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        nlinarith [ht.1]
      have hmY_le : mY ≤ mY + 3 * t * (y₀ - mY) := by
        have hmy : mY ≤ y₀ := by
          have : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        nlinarith [ht.1]
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, trivial⟩, fun hmem => ?_⟩, hmY_le, by linarith [hy_le_y0, hy₀ q_lo hq_lo, hy₁ q_lo hq_lo, (le_max_left y₁ q_hi.2).trans (le_max_right (g0 t_hi).2 _)]⟩
      exact absurd (hy₀ _ hmem) (not_lt.mpr hy_le_y0)
    · have hs : 3 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmem := hγ_mem ⟨3 * t - 1, hs⟩
      have hg_eq : g0 (3 * t - 1) = γ ⟨3 * t - 1, hs⟩ := by
        dsimp [g0]; congr 1; ext; dsimp; rw [min_eq_right hs.2, max_eq_right hs.1]
      rw [hg_eq]
      refine ⟨hmem, ?_, ?_⟩
      · have hlo' : (g0 t_lo).2 ≤ (g0 (3 * t - 1)).2 := ht_lo hs
        have hle : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ (g0 t_lo).2 := min_le_left _ _
        rw [hg_eq] at hlo'; linarith
      · have hhi' : (g0 (3 * t - 1)).2 ≤ (g0 t_hi).2 := ht_hi hs
        have hge : (g0 t_hi).2 ≤ max (g0 t_hi).2 (max y₁ q_hi.2) := le_max_left _ _
        rw [hg_eq] at hhi'; linarith
    · have hy1_le : y₁ ≤ y₁ + (3 * t - 2) * (MY - y₁) := by
        have hMy : y₁ ≤ MY := by
          have : y₁ ≤ max (g0 t_hi).2 (max y₁ q_hi.2) := (le_max_left _ _).trans (le_max_right _ _)
          linarith
        nlinarith [ht.2]
      have hle_MY : y₁ + (3 * t - 2) * (MY - y₁) ≤ MY := by
        have hMy : y₁ ≤ MY := by
          have : y₁ ≤ max (g0 t_hi).2 (max y₁ q_hi.2) := (le_max_left _ _).trans (le_max_right _ _)
          linarith
        nlinarith [ht.2]
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, trivial⟩, fun hmem => ?_⟩, ?_, hle_MY⟩
      · exact absurd (hy₁ _ hmem) (not_lt.mpr hy1_le)
      · have hmy : mY ≤ y₁ := by
          have : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hy₀ q_lo hq_lo, hy₁ q_lo hq_lo]
        linarith
  -- Apply `strip_path_separates` in swapped coordinates `(x, y) ↦ (y - mY, x)`!
  let sw : ℝ × ℝ → ℝ × ℝ := fun q => (q.2 - mY, q.1)
  have hsw_cont : Continuous sw := by unfold sw; fun_prop
  have hη_comp : IsCompact (η '' Set.Icc 0 1) := isCompact_Icc.image hη_cont
  have hdisj_K : Disjoint K (η '' Set.Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro q hq ⟨t, ht, rfl⟩
    exact (hη_mem t ht).1.2 hq
  obtain ⟨δ, hδ_pos, hδ_thick⟩ := exists_thickening_disjoint_closed hK_comp hη_comp.isClosed hdisj_K
  obtain ⟨yL, hyL⟩ := hK_L
  obtain ⟨yR, hyR⟩ := hK_R
  refine strip_path_separates (l := MY - mY) (yLo := 0) (yHi := l) (δ := δ)
    (by linarith) hδ_pos (Γ := fun t => sw (η t))
    (hsw_cont.comp hη_cont).continuousOn
    (fun t ht => ⟨by dsimp [sw]; linarith [(hη_mem t ht).2.1],
      by dsimp [sw]; linarith [(hη_mem t ht).2.2]⟩)
    (by dsimp [sw, η]; simp)
    (by dsimp [sw, η]; norm_num)
    (fun t ht => (hη_mem t ht).1.1.1)
    (K := sw '' K) (hK_conn.image sw hsw_cont.continuousOn)
    (by
      rintro _ ⟨q, hq, rfl⟩
      have hlo : q_lo.2 ≤ q.2 := hq_lo_min hq
      have hhi : q.2 ≤ q_hi.2 := hq_hi_max hq
      have h1 : mY ≤ q_lo.2 := by
        have : min (g0 t_lo).2 (min y₀ q_lo.2) ≤ q_lo.2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have h2 : q_hi.2 ≤ MY := by
        have : q_hi.2 ≤ max (g0 t_hi).2 (max y₁ q_hi.2) := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      exact ⟨by dsimp [sw]; linarith, by dsimp [sw]; linarith⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩ t ht
      have hdist_eq : dist (sw q) (sw (η t)) = dist q (η t) := by
        simp only [Prod.dist_eq, Real.dist_eq, sw, sub_sub_sub_cancel_right]
        exact max_comm _ _
      rw [hdist_eq]
      by_contra hlt
      push_neg at hlt
      have hmem_th : η t ∈ Metric.thickening δ K :=
        Metric.mem_thickening_iff.mpr ⟨q, hq, by rwa [dist_comm]⟩
      exact Set.disjoint_left.mp hδ_thick hmem_th ⟨t, ht, rfl⟩)
    ⟨(0, yL), hyL, rfl⟩ (by dsimp [sw]; exact le_rfl)
    ⟨(l, yR), hyR, rfl⟩ (by dsimp [sw]; exact le_rfl)

/-- Half-ball thickening inside `(0, l) × ℝ` of any connected `S ⊆ [0, l] × ℝ` is open and connected. -/
lemma halfBallThickening_isConnected {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hδl : δ < l / 4)
    {S : Set (ℝ × ℝ)} (hS_conn : IsConnected S) (hS_x : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ l) :
    let V : Set (ℝ × ℝ) := ⋃ p ∈ S, StripOpen l ∩ Metric.ball p δ
    IsOpen V ∧ IsConnected V := by
  intro V
  have hB_open : ∀ p ∈ S, IsOpen (StripOpen l ∩ Metric.ball p δ) := fun p _ =>
    (isOpen_stripOpen l).inter Metric.isOpen_ball
  have hB_nonempty : ∀ p ∈ S, (StripOpen l ∩ Metric.ball p δ).Nonempty := by
    intro p hp
    have hpx := hS_x p hp
    by_cases h1 : p.1 ≤ l / 2
    · refine ⟨(p.1 + δ / 2, p.2), ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ), hδ]
    · refine ⟨(p.1 - δ / 2, p.2), ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ), hδ]
  have hB_conn : ∀ p ∈ S, IsConnected (StripOpen l ∩ Metric.ball p δ) := by
    intro p hp
    have hconv : Convex ℝ (StripOpen l ∩ Metric.ball p δ) :=
      ((convex_Ioo 0 l).prod convex_univ).inter (convex_ball p δ)
    exact ⟨hB_nonempty p hp, hconv.isPreconnected⟩
  have hV_open : IsOpen V := isOpen_biUnion hB_open
  refine ⟨hV_open, ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hS_conn.nonempty
    obtain ⟨q₀, hq₀⟩ := hB_nonempty p₀ hp₀
    exact ⟨q₀, Set.mem_biUnion hp₀ hq₀⟩
  · -- Preconnectedness directly via definition: pull open cover `(U₁, U₂)` of `V` back to `S`
    intro U₁ U₂ hU₁ hU₂ hVsub hne₁ hne₂
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    -- Define open sets `O₁, O₂` in `ℝ × ℝ`: `p ∈ Oᵢ` iff `B_p` intersects `Uᵢ`
    let B : ℝ × ℝ → Set (ℝ × ℝ) := fun p => StripOpen l ∩ Metric.ball p δ
    let O₁ : Set (ℝ × ℝ) := {p | (B p ∩ U₁).Nonempty}
    let O₂ : Set (ℝ × ℝ) := {p | (B p ∩ U₂).Nonempty}
    have hO_open : ∀ U : Set (ℝ × ℝ), IsOpen {p : ℝ × ℝ | (B p ∩ U).Nonempty} := by
      intro U
      rw [Metric.isOpen_iff]
      rintro p ⟨q, ⟨hqS, hqball⟩, hqU⟩
      rw [Metric.mem_ball] at hqball
      refine ⟨δ - dist q p, by linarith, fun p' hp' => ?_⟩
      rw [Metric.mem_ball] at hp'
      refine ⟨q, ⟨hqS, ?_⟩, hqU⟩
      rw [Metric.mem_ball]
      exact (dist_triangle q p p').trans_lt (by rw [dist_comm p p']; linarith)
    have hO₁_open : IsOpen O₁ := hO_open U₁
    have hO₂_open : IsOpen O₂ := hO_open U₂
    have hS_sub : S ⊆ O₁ ∪ O₂ := by
      intro p hp
      obtain ⟨q, hqB⟩ := hB_nonempty p hp
      have hqV : q ∈ V := Set.mem_biUnion hp hqB
      rcases hVsub hqV with hq1 | hq2
      · exact Or.inl ⟨q, hqB, hq1⟩
      · exact Or.inr ⟨q, hqB, hq2⟩
    have hSne₁ : (S ∩ O₁).Nonempty := by
      obtain ⟨q, hqV, hq1⟩ := hne₁
      rcases Set.mem_iUnion₂.mp hqV with ⟨p, hpS, hqB⟩
      exact ⟨p, hpS, q, hqB, hq1⟩
    have hSne₂ : (S ∩ O₂).Nonempty := by
      obtain ⟨q, hqV, hq2⟩ := hne₂
      rcases Set.mem_iUnion₂.mp hqV with ⟨p, hpS, hqB⟩
      exact ⟨p, hpS, q, hqB, hq2⟩
    obtain ⟨p, hpS, hp1, hp2⟩ := hS_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hS_sub hSne₁ hSne₂
    have hBp_sub : B p ⊆ U₁ ∪ U₂ := fun q hq => hVsub (Set.mem_biUnion hpS hq)
    obtain ⟨q, hqB, hq1, hq2⟩ := (hB_conn p hpS).isPreconnected U₁ U₂ hU₁ hU₂ hBp_sub hp1 hp2
    have hqV : q ∈ V := Set.mem_biUnion hpS hqB
    have : q ∈ V ∩ (U₁ ∩ U₂) := ⟨hqV, hq1, hq2⟩
    rw [hnot] at this
    exact this

/-- General compact crossing separation: a compact connected set `S ⊆ [0, l] × ℝ` disjoint from a
compact connected crossing `K ⊆ [0, l] × ℝ` cannot contain points both strictly below `K` and strictly above `K`. -/
theorem disjoint_below_above_general {l : ℝ} (hl : 0 < l)
    {K S : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_x : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hK_L : ∃ y, (0, y) ∈ K) (hK_R : ∃ y, (l, y) ∈ K)
    (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    (hS_x : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ l)
    (hdisj : Disjoint S K)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ S) (hp₁_lo : ∀ q ∈ K, p₁.2 < q.2)
    (hp₂ : p₂ ∈ S) (hp₂_hi : ∀ q ∈ K, q.2 < p₂.2) : False := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_thick⟩ :=
    exists_thickening_disjoint_closed hS_comp hK_comp.isClosed hdisj
  obtain ⟨q_lo, hq_lo, hq_lo_min⟩ :=
    hK_comp.exists_isMinOn hK_conn.nonempty continuous_snd.continuousOn
  obtain ⟨q_hi, hq_hi, hq_hi_max⟩ :=
    hK_comp.exists_isMaxOn hK_conn.nonempty continuous_snd.continuousOn
  set δ : ℝ := min (min (δ₀ / 2) (l / 8)) (min ((q_lo.2 - p₁.2) / 2) ((p₂.2 - q_hi.2) / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (half_pos hδ₀_pos) (by linarith)) (lt_min ?_ ?_)
    · linarith [hp₁_lo q_lo hq_lo]
    · linarith [hp₂_hi q_hi hq_hi]
  have hδ_l : δ < l / 4 := by
    have : δ ≤ l / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_δ₀ : δ < δ₀ := by
    have : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hV_props := halfBallThickening_isConnected hl hδ_pos hδ_l hS_conn hS_x
  set V : Set (ℝ × ℝ) := ⋃ p ∈ S, StripOpen l ∩ Metric.ball p δ
  have hV_open : IsOpen V := hV_props.1
  have hV_conn : IsConnected V := hV_props.2
  have hV_path : IsPathConnected V := hV_open.isConnected_iff_isPathConnected.mp hV_conn
  have hV_sub : V ⊆ StripOpen l \ K := by
    rintro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨p, hpS, hqS, hqball⟩
    refine ⟨hqS, fun hqK => ?_⟩
    have hmem_th : q ∈ Metric.thickening δ₀ S :=
      Metric.mem_thickening_iff.mpr ⟨p, hpS, (Metric.mem_ball.mp hqball).trans hδ_δ₀⟩
    exact Set.disjoint_left.mp hδ₀_thick hmem_th hqK
  -- Pick points `q₁ ∈ V ∩ BelowStrip l K` (near `p₁`) and `q₂ ∈ V ∩ AboveStrip l K` (near `p₂`)
  have hpick : ∀ p ∈ S, ∃ q ∈ V, q.2 = p.2 := by
    intro p hp
    have hpx := hS_x p hp
    by_cases h1 : p.1 ≤ l / 2
    · refine ⟨(p.1 + δ / 2, p.2), Set.mem_biUnion hp ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩, rfl⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ_pos), hδ_pos]
    · refine ⟨(p.1 - δ / 2, p.2), Set.mem_biUnion hp ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩, rfl⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ_pos), hδ_pos]
  obtain ⟨q₁, hq₁V, hq₁y⟩ := hpick p₁ hp₁
  obtain ⟨q₂, hq₂V, hq₂y⟩ := hpick p₂ hp₂
  have hq₁_below : q₁ ∈ BelowStrip l K :=
    mem_belowStrip_of_lt hl (hV_sub hq₁V).1 (fun q hq => by rw [hq₁y]; exact hp₁_lo q hq)
  have hq₂_above : q₂ ∈ AboveStrip l K :=
    mem_aboveStrip_of_gt hl (hV_sub hq₂V).1 (fun q hq => by rw [hq₂y]; exact hp₂_hi q hq)
  -- Since `q₁` and `q₂` are joined in `V ⊆ StripOpen l \ K`, `q₁ ∈ AboveStrip l K` too!
  obtain ⟨_, y₁, hy₁, hjoin2⟩ := hq₂_above
  have hjoin12 : JoinedIn (StripOpen l \ K) q₁ q₂ := (hV_path.joinedIn q₁ hq₁V q₂ hq₂V).mono hV_sub
  have hq₁_above : q₁ ∈ AboveStrip l K := ⟨(hV_sub hq₁V).1, y₁, hy₁, hjoin12.trans hjoin2⟩
  exact Set.disjoint_left.mp (disjoint_belowStrip_aboveStrip hl hK_comp hK_conn hK_x hK_L hK_R)
    hq₁_below hq₁_above

/-! ### 4. Compact lifting of avoidable compact connected crossings -/

/-- If a compact connected crossing `U ⊆ {1 ≤ ‖z‖ ≤ e^l}` is avoided by a continuous crossing `γ`
of `{1 ≤ ‖z‖ ≤ e^l}`, then `expMap ⁻¹' U` splits into pairwise disjoint `2π ℤ`-shifts of a single
compact connected crossing `K ⊆ [0, l] × ℝ` with `expMap '' K = U`. -/
theorem exists_compact_lift_of_avoidable {l : ℝ} (hl : 0 < l)
    {U : Set ℂ} (hU_comp : IsCompact U) (hU_conn : IsConnected U)
    (hU_ann : ∀ z ∈ U, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp l)
    (hU_avoid : ∃ (γ : ℝ → ℂ), ContinuousOn γ (Set.Icc 0 1) ∧
      ‖γ 0‖ = 1 ∧ ‖γ 1‖ = Real.exp l ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ Real.exp l) ∧
      Disjoint U (γ '' Set.Icc 0 1)) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, 0 ≤ p.1 ∧ p.1 ≤ l) ∧
      expMap '' K = U ∧
      (∀ q : ℤ, q ≠ 0 → Disjoint K (shiftY (2 * Real.pi * (q : ℝ)) '' K)) ∧
      expMap ⁻¹' U = ⋃ q : ℤ, shiftY (2 * Real.pi * (q : ℝ)) '' K := by
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_ann, hU_disj⟩ := hU_avoid
  have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht => by
    have := (hγ_ann t ht).1
    intro h0; rw [h0, norm_zero] at this; linarith
  obtain ⟨p_γ0, hp_γ0⟩ := exists_expMap_eq (hγ_ne 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨Γ, hΓ_cont, hΓ0, hΓ_exp⟩ := lift_continuous_path zero_le_one hγ_cont hγ_ne hp_γ0
  have hΓ_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (Γ t).1 ∧ (Γ t).1 ≤ l := by
    intro t ht
    have hnorm : Real.exp (Γ t).1 = ‖γ t‖ := by rw [← norm_expMap, hΓ_exp t ht]
    have hann := hγ_ann t ht
    exact ⟨by rw [← Real.exp_le_exp, Real.exp_zero, hnorm]; exact hann.1,
      by rw [← Real.exp_le_exp, hnorm]; exact hann.2⟩
  have hΓ_x0 : (Γ 0).1 = 0 := by
    have : Real.exp (Γ 0).1 = Real.exp 0 := by
      rw [Real.exp_zero, ← norm_expMap, hΓ_exp 0 ⟨le_rfl, zero_le_one⟩, hγ0]
    exact Real.exp_injective this
  have hΓ_x1 : (Γ 1).1 = l := by
    have : Real.exp (Γ 1).1 = Real.exp l := by rw [← norm_expMap, hΓ_exp 1 ⟨zero_le_one, le_rfl⟩, hγ1]
    exact Real.exp_injective this
  let F : Set (ℝ × ℝ) := expMap ⁻¹' U
  have hF_closed : IsClosed F := hU_comp.isClosed.preimage continuous_expMap
  have hF_x : ∀ p ∈ F, 0 ≤ p.1 ∧ p.1 ≤ l := by
    intro p hp
    have hann := hU_ann (expMap p) hp
    rw [norm_expMap] at hann
    exact ⟨by rw [← Real.exp_le_exp, Real.exp_zero]; exact hann.1,
      by rw [← Real.exp_le_exp]; exact hann.2⟩
  have hF_shift : ∀ (q : ℤ) (p : ℝ × ℝ), shiftY (2 * Real.pi * (q : ℝ)) p ∈ F ↔ p ∈ F := by
    intro q p; simp only [F, Set.mem_preimage, expMap_shiftY_two_pi]
  have hF_disj_Γ : ∀ q : ℤ, Disjoint F ((fun t => shiftY (2 * Real.pi * (q : ℝ)) (Γ t)) '' Set.Icc 0 1) := by
    intro q
    rw [Set.disjoint_left]
    rintro p hp ⟨t, ht, rfl⟩
    have h1 : expMap (shiftY (2 * Real.pi * (q : ℝ)) (Γ t)) ∈ U := hp
    rw [expMap_shiftY_two_pi, hΓ_exp t ht] at h1
    exact Set.disjoint_left.mp hU_disj h1 ⟨t, ht, rfl⟩
  -- Compact vertical bounds of `Γ([0, 1])`
  obtain ⟨t_lo, _, ht_lo⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp_continuousOn hΓ_cont)
  obtain ⟨t_hi, _, ht_hi⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_snd.comp_continuousOn hΓ_cont)
  set yA : ℝ := (Γ t_lo).2
  set yB : ℝ := (Γ t_hi).2
  have hΓ_y : ∀ t ∈ Set.Icc (0 : ℝ) 1, yA ≤ (Γ t).2 ∧ (Γ t).2 ≤ yB :=
    fun t ht => ⟨ht_lo ht, ht_hi ht⟩
  -- Distance `δ > 0` between `F` and `Γ([0, 1])` (same for every `2π q` shift!)
  have hΓ_comp : IsCompact (Γ '' Set.Icc 0 1) := isCompact_Icc.image_of_continuousOn hΓ_cont
  have hΓ_disj0 : Disjoint (Γ '' Set.Icc 0 1) F := by
    have := hF_disj_Γ 0
    have heq : (fun t => shiftY (2 * Real.pi * ((0 : ℤ) : ℝ)) (Γ t)) '' Set.Icc 0 1 = Γ '' Set.Icc 0 1 := by
      ext p; simp [shiftY]
    rw [heq] at this
    exact this.symm
  obtain ⟨δ, hδ_pos, hδ_thick⟩ := exists_thickening_disjoint_closed hΓ_comp hF_closed hΓ_disj0
  have hF_dist_shift : ∀ (q : ℤ) (p : ℝ × ℝ), p ∈ F → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ dist p (shiftY (2 * Real.pi * (q : ℝ)) (Γ t)) := by
    intro q p hp t ht
    have hdist : dist p (shiftY (2 * Real.pi * (q : ℝ)) (Γ t)) =
        dist (shiftY (2 * Real.pi * ((-q : ℤ) : ℝ)) p) (Γ t) := by
      simp only [shiftY, Prod.dist_eq, Real.dist_eq]
      congr 1; push_cast; congr 1; ring
    rw [hdist]
    by_contra hlt; push_neg at hlt
    have hp' : shiftY (2 * Real.pi * ((-q : ℤ) : ℝ)) p ∈ F := (hF_shift (-q) p).mpr hp
    have hmem : shiftY (2 * Real.pi * ((-q : ℤ) : ℝ)) p ∈ Metric.thickening δ (Γ '' Set.Icc 0 1) :=
      Metric.mem_thickening_iff.mpr ⟨Γ t, ⟨t, ht, rfl⟩, hlt⟩
    exact Set.disjoint_left.mp hδ_thick hmem hp'
  -- Pick a basepoint `p₀ ∈ F` and define `K := connectedComponentIn F p₀`
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  have hz₀_ne : z₀ ≠ 0 := by
    have := (hU_ann z₀ hz₀).1; intro h0; rw [h0, norm_zero] at this; linarith
  obtain ⟨p₀, hp₀_exp⟩ := exists_expMap_eq hz₀_ne
  have hp₀F : p₀ ∈ F := by simp only [F, Set.mem_preimage, hp₀_exp, hz₀]
  let K : Set (ℝ × ℝ) := connectedComponentIn F p₀
  have hK_sub : K ⊆ F := connectedComponentIn_subset F p₀
  have hK_conn : IsConnected K := ⟨⟨p₀, mem_connectedComponentIn hp₀F⟩, isPreconnected_connectedComponentIn⟩
  -- Choose integer shifts `qHi` above `p₀` and `qLo` below `p₀` to trap `K` in a compact box!
  obtain ⟨qHi_nat, hqHi_nat⟩ := exists_nat_gt ((p₀.2 - yA + 2) / (2 * Real.pi))
  obtain ⟨qLo_nat, hqLo_nat⟩ := exists_nat_gt ((yB - p₀.2 + 2) / (2 * Real.pi))
  set qHi : ℤ := (qHi_nat : ℤ)
  set qLo : ℤ := -(qLo_nat : ℤ)
  have hp0_below_qHi : p₀.2 < yA + 2 * Real.pi * (qHi : ℝ) - 1 := by
    have h1 : p₀.2 - yA + 2 < (qHi_nat : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hqHi_nat
    have hqeq : (qHi : ℝ) = (qHi_nat : ℝ) := by simp [qHi]
    rw [hqeq]; linarith
  have hp0_above_qLo : yB + 2 * Real.pi * (qLo : ℝ) + 1 < p₀.2 := by
    have h1 : yB - p₀.2 + 2 < (qLo_nat : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hqLo_nat
    have hqeq : (qLo : ℝ) = -(qLo_nat : ℝ) := by simp [qLo]
    rw [hqeq]; linarith
  set YLo : ℝ := yA + 2 * Real.pi * (qLo : ℝ) - 1
  set YHi : ℝ := yB + 2 * Real.pi * (qHi : ℝ) + 1
  have hK_y_bound : ∀ p ∈ K, YLo < p.2 ∧ p.2 < YHi := by
    intro p hp
    constructor
    · by_contra hle; push_neg at hle
      exact strip_path_separates hl hδ_pos
        (yLo := YLo) (yHi := yB + 2 * Real.pi * (qLo : ℝ) + 1)
        (Γ := fun t => shiftY (2 * Real.pi * (qLo : ℝ)) (Γ t))
        ((continuous_fst.prodMk (continuous_snd.add continuous_const)).comp_continuousOn hΓ_cont)
        (fun t ht => hΓ_x t ht) hΓ_x0 hΓ_x1
        (fun t ht => ⟨by dsimp [shiftY, YLo]; linarith [(hΓ_y t ht).1],
          by dsimp [shiftY]; linarith [(hΓ_y t ht).2]⟩)
        hK_conn (fun q hq => hF_x q (hK_sub hq))
        (fun q hq t ht => hF_dist_shift qLo q (hK_sub hq) t ht)
        hp hle (mem_connectedComponentIn hp₀F) hp0_above_qLo.le
    · by_contra hge; push_neg at hge
      exact strip_path_separates hl hδ_pos
        (yLo := yA + 2 * Real.pi * (qHi : ℝ) - 1) (yHi := YHi)
        (Γ := fun t => shiftY (2 * Real.pi * (qHi : ℝ)) (Γ t))
        ((continuous_fst.prodMk (continuous_snd.add continuous_const)).comp_continuousOn hΓ_cont)
        (fun t ht => hΓ_x t ht) hΓ_x0 hΓ_x1
        (fun t ht => ⟨by dsimp [shiftY]; linarith [(hΓ_y t ht).1],
          by dsimp [shiftY, YHi]; linarith [(hΓ_y t ht).2]⟩)
        hK_conn (fun q hq => hF_x q (hK_sub hq))
        (fun q hq t ht => hF_dist_shift qHi q (hK_sub hq) t ht)
        (mem_connectedComponentIn hp₀F) hp0_below_qHi.le hp hge
  -- `K` is closed in `F` (hence closed in `ℝ × ℝ`) and bounded in `[0, l] × [YLo, YHi]`, hence compact!
  have hK_closed : IsClosed K := by
    have hcl_sub : closure K ⊆ F := hF_closed.closure_subset_iff.mpr hK_sub
    have hcl_conn : IsPreconnected (closure K) := hK_conn.isPreconnected.closure
    have hcl_eq : closure K ⊆ K :=
      hcl_conn.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hp₀F)) hcl_sub
    exact closure_subset_iff_isClosed.mp hcl_eq
  have hK_box_sub : K ⊆ Set.Icc 0 l ×ˢ Set.Icc YLo YHi := fun p hp =>
    ⟨hF_x p (hK_sub hp), (hK_y_bound p hp).1.le, (hK_y_bound p hp).2.le⟩
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_box_sub
  -- Prove `expMap '' K = U` via compact Hausdorff clopen sets in `X := F ∩ ([0, l] × [YLo - 1, YHi + 1])`!
  let box : Set (ℝ × ℝ) := Set.Icc 0 l ×ˢ Set.Icc (YLo - 1) (YHi + 1)
  let Xset : Set (ℝ × ℝ) := F ∩ box
  have hX_comp : IsCompact Xset := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hF_closed.inter (isClosed_Icc.prod isClosed_Icc)) Set.inter_subset_right
  have hp0_X : p₀ ∈ Xset := by
    have hb := hK_y_bound p₀ (mem_connectedComponentIn hp₀F)
    exact ⟨hp₀F, hF_x p₀ hp₀F, by linarith, by linarith⟩
  have hK_in_X : K ⊆ Xset := fun p hp => by
    have hb := hK_y_bound p hp
    exact ⟨hK_sub hp, hF_x p (hK_sub hp), by linarith, by linarith⟩
  -- `K` is ALSO the connected component of `p₀` inside `Xset`
  have hK_eq_compX : K = connectedComponentIn Xset p₀ := by
    apply Set.Subset.antisymm
    · exact hK_conn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hp₀F) hK_in_X
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hp0_X) (connectedComponentIn_subset Xset p₀ |>.trans Set.inter_subset_left)
  -- `expMap '' V = U` for every compact subset `V ⊆ F` that is clopen in `F` and contains `p₀`
  have hexp_clopen_eq : ∀ V : Set (ℝ × ℝ), p₀ ∈ V → V ⊆ F → IsCompact V →
      (∃ O : Set (ℝ × ℝ), IsOpen O ∧ F ∩ O = V) → expMap '' V = U := by
    intro V hp₀V hVF hVcomp ⟨O, hO_open, hOV⟩
    have hsubU : expMap '' V ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hVF hp
    have hcl_U : IsClosed (expMap '' V) := (hVcomp.image continuous_expMap).isClosed
    -- `expMap '' V` is open in `U` because `expMap` is a local homeomorphism via `localLift`!
    have hopen_U : ∃ W : Set ℂ, IsOpen W ∧ U ∩ W = expMap '' V := by
      let W : Set ℂ := ⋃ p ∈ V,
        Metric.ball (expMap p) (‖expMap p‖ / 2) ∩ localLift p ⁻¹' O
      have hW_open : IsOpen W := isOpen_biUnion fun p _ => by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzball, hzO⟩
        have h1 : Metric.ball (expMap p) (‖expMap p‖ / 2) ∈ 𝓝 z :=
          Metric.isOpen_ball.mem_nhds hzball
        have h2 : localLift p ⁻¹' O ∈ 𝓝 z :=
          (continuousAt_localLift (Metric.mem_ball.mp hzball)).preimage_mem_nhds (hO_open.mem_nhds hzO)
        exact Filter.inter_mem h1 h2
      refine ⟨W, hW_open, ?_⟩
      ext z
      constructor
      · rintro ⟨hzU, hzW⟩
        rcases Set.mem_iUnion₂.mp hzW with ⟨p, _, hzball, hzO⟩
        have hdist : dist z (expMap p) < ‖expMap p‖ / 2 := Metric.mem_ball.mp hzball
        have hexp_l : expMap (localLift p z) = z := expMap_localLift hdist
        have hlF : localLift p z ∈ F := by simp only [F, Set.mem_preimage, hexp_l, hzU]
        have hlV : localLift p z ∈ V := by rw [← hOV]; exact ⟨hlF, hzO⟩
        exact ⟨localLift p z, hlV, hexp_l⟩
      · rintro ⟨p, hpV, rfl⟩
        have hpFO : p ∈ F ∩ O := by rwa [hOV]
        refine ⟨hpFO.1, Set.mem_biUnion hpV ⟨?_, ?_⟩⟩
        · rw [Metric.mem_ball, dist_self]
          exact half_pos (norm_pos_iff.mpr (expMap_ne_zero p))
        · simp only [Set.mem_preimage, localLift_self]
          exact hpFO.2
    obtain ⟨W, hW_open, hUW⟩ := hopen_U
    apply Set.Subset.antisymm hsubU
    by_contra hnot
    obtain ⟨z₁, hz₁U, hz₁not⟩ := Set.not_subset.mp hnot
    have hcov : U ⊆ W ∪ (expMap '' V)ᶜ := by
      intro z hz
      by_cases hmem : z ∈ expMap '' V
      · left; rw [← hUW] at hmem; exact hmem.2
      · right; exact hmem
    have hne1 : (U ∩ W).Nonempty := by rw [hUW]; exact ⟨expMap p₀, p₀, hp₀V, rfl⟩
    have hne2 : (U ∩ (expMap '' V)ᶜ).Nonempty := ⟨z₁, hz₁U, hz₁not⟩
    obtain ⟨z, hzU, hzW, hznot⟩ := hU_conn.isPreconnected W (expMap '' V)ᶜ hW_open
      hcl_U.isOpen_compl hcov hne1 hne2
    have hzin : z ∈ expMap '' V := by rw [← hUW]; exact ⟨hzU, hzW⟩
    exact hznot hzin
  -- Apply `connectedComponent_eq_iInter_isClopen` in compact Hausdorff space `↥Xset`
  haveI : CompactSpace ↥Xset := isCompact_iff_compactSpace.mp hX_comp
  let x₀ : ↥Xset := ⟨p₀, hp0_X⟩
  have hcomp_img : ((↑) : ↥Xset → ℝ × ℝ) '' connectedComponent x₀ = K := by
    rw [hK_eq_compX, connectedComponentIn_eq_image]
  let Bdry : Set ↥Xset := {x : ↥Xset | x.1.2 ≤ YLo ∨ YHi ≤ x.1.2}
  have hBdry_closed : IsClosed Bdry :=
    (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val))
  have hC_disj_Bdry : Disjoint (connectedComponent x₀) Bdry := by
    rw [Set.disjoint_left]
    intro x hxC hxB
    have hxK : x.1 ∈ K := by rw [← hcomp_img]; exact ⟨x, hxC, rfl⟩
    have hb := hK_y_bound x.1 hxK
    rcases hxB with h1 | h2 <;> linarith
  -- Find a single clopen `V₀` of `↥Xset` containing `x₀` and disjoint from `Bdry`
  have hexists_V0 : ∃ V₀ : Set ↥Xset, IsClopen V₀ ∧ x₀ ∈ V₀ ∧ Disjoint V₀ Bdry := by
    by_contra hall
    push_neg at hall
    let Clop := {Z : Set ↥Xset // IsClopen Z ∧ x₀ ∈ Z}
    have : Nonempty Clop := ⟨⟨Set.univ, isClopen_univ, trivial⟩⟩
    have hdir : Directed (· ⊇ ·) (fun Z : Clop => Z.1 ∩ Bdry) := by
      intro Z₁ Z₂
      refine ⟨⟨Z₁.1 ∩ Z₂.1, Z₁.2.1.inter Z₂.2.1, Z₁.2.2, Z₂.2.2⟩, ?_, ?_⟩
      · intro x ⟨⟨hx1, _⟩, hxB⟩; exact ⟨hx1, hxB⟩
      · intro x ⟨⟨_, hx2⟩, hxB⟩; exact ⟨hx2, hxB⟩
    have hne : ∀ Z : Clop, (Z.1 ∩ Bdry).Nonempty := by
      intro Z
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      exact hall Z.1 Z.2.1 Z.2.2 (Set.disjoint_iff_inter_eq_empty.mpr hnot)
    have hne_inter := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun Z : Clop => Z.1 ∩ Bdry) hdir hne
      (fun Z => (Z.2.1.isClosed.inter hBdry_closed).isCompact)
      (fun Z => Z.2.1.isClosed.inter hBdry_closed)
    obtain ⟨x, hx⟩ := hne_inter
    rw [Set.mem_iInter] at hx
    have hxC : x ∈ connectedComponent x₀ := by
      rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]
      intro Z; exact (hx Z).1
    have hxB : x ∈ Bdry := (hx ⟨Set.univ, isClopen_univ, trivial⟩).2
    exact Set.disjoint_left.mp hC_disj_Bdry hxC hxB
  obtain ⟨V₀, hV₀_clop, hx₀_V₀, hV₀_disj⟩ := hexists_V0
  -- Directed family of clopen neighborhoods of `x₀` inside `V₀`
  let Clop0 := {Z : Set ↥Xset // IsClopen Z ∧ x₀ ∈ Z ∧ Z ⊆ V₀}
  haveI : Nonempty Clop0 := ⟨⟨V₀, hV₀_clop, hx₀_V₀, Set.Subset.rfl⟩⟩
  have hexp_Z : ∀ Z : Clop0, expMap '' (((↑) : ↥Xset → ℝ × ℝ) '' Z.1) = U := by
    intro Z
    set VZ : Set (ℝ × ℝ) := ((↑) : ↥Xset → ℝ × ℝ) '' Z.1
    have hp0VZ : p₀ ∈ VZ := ⟨x₀, Z.2.2.1, rfl⟩
    have hVZF : VZ ⊆ F := by rintro _ ⟨x, _, rfl⟩; exact x.2.1
    have hVZcomp : IsCompact VZ := Z.2.1.isClosed.isCompact.image continuous_subtype_val
    have hopenZ : IsOpen Z.1 := Z.2.1.isOpen
    rw [isOpen_induced_iff] at hopenZ
    obtain ⟨O', hO'_open, hO'_eq⟩ := hopenZ
    let O : Set (ℝ × ℝ) := O' ∩ (Set.univ ×ˢ Set.Ioo YLo YHi)
    have hO_open : IsOpen O := hO'_open.inter (isOpen_univ.prod isOpen_Ioo)
    have hFO : F ∩ O = VZ := by
      ext p
      constructor
      · rintro ⟨hpF, hpO', _, hpY⟩
        have hpX : p ∈ Xset := ⟨hpF, hF_x p hpF, by linarith [hpY.1], by linarith [hpY.2]⟩
        have hxZ : (⟨p, hpX⟩ : ↥Xset) ∈ Z.1 := by rw [← hO'_eq]; exact hpO'
        exact ⟨⟨p, hpX⟩, hxZ, rfl⟩
      · rintro ⟨x, hxZ, rfl⟩
        have hxV0 : x ∈ V₀ := Z.2.2.2 hxZ
        have hxnotB : x ∉ Bdry := Set.disjoint_left.mp hV₀_disj hxV0
        simp only [Bdry, Set.mem_setOf_eq, not_or, not_le] at hxnotB
        have hxO' : x.1 ∈ O' := by
          have : x ∈ ((↑) : ↥Xset → ℝ × ℝ) ⁻¹' O' := by rw [hO'_eq]; exact hxZ
          exact this
        exact ⟨x.2.1, hxO', trivial, hxnotB⟩
    exact hexp_clopen_eq VZ hp0VZ hVZF hVZcomp ⟨O, hO_open, hFO⟩
  -- Cantor intersection theorem gives `expMap '' K = U`!
  have hexp_K : expMap '' K = U := by
    apply Set.Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hK_sub hp)
    intro z hzU
    let T (Z : Clop0) : Set ↥Xset := Z.1 ∩ (fun x : ↥Xset => expMap x.1) ⁻¹' {z}
    have hT_closed : ∀ Z : Clop0, IsClosed (T Z) := fun Z =>
      Z.2.1.isClosed.inter (isClosed_singleton.preimage (continuous_expMap.comp continuous_subtype_val))
    have hT_ne : ∀ Z : Clop0, (T Z).Nonempty := by
      intro Z
      have hz_img : z ∈ expMap '' (((↑) : ↥Xset → ℝ × ℝ) '' Z.1) := by rw [hexp_Z Z]; exact hzU
      rcases hz_img with ⟨p, ⟨x, hxZ, rfl⟩, hxp⟩
      exact ⟨x, hxZ, hxp⟩
    have hT_dir : Directed (· ⊇ ·) T := by
      intro Z₁ Z₂
      refine ⟨⟨Z₁.1 ∩ Z₂.1, Z₁.2.1.inter Z₂.2.1, ⟨Z₁.2.2.1, Z₂.2.2.1⟩,
        Set.inter_subset_left.trans Z₁.2.2.2⟩, ?_, ?_⟩
      · intro x ⟨⟨hx1, _⟩, hxz⟩; exact ⟨hx1, hxz⟩
      · intro x ⟨⟨_, hx2⟩, hxz⟩; exact ⟨hx2, hxz⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T hT_dir hT_ne (fun Z => (hT_closed Z).isCompact) hT_closed
    rw [Set.mem_iInter] at hx
    have hxC : x ∈ connectedComponent x₀ := by
      rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]
      intro W
      let Z : Clop0 := ⟨W.1 ∩ V₀, W.2.1.inter hV₀_clop, ⟨W.2.2, hx₀_V₀⟩, Set.inter_subset_right⟩
      exact (hx Z).1.1
    have hxK : x.1 ∈ K := by rw [← hcomp_img]; exact ⟨x, hxC, rfl⟩
    have hxz : expMap x.1 = z := (hx ⟨V₀, hV₀_clop, hx₀_V₀, Set.Subset.rfl⟩).2
    exact ⟨x.1, hxK, hxz⟩
  -- Disjointness of nonzero `2π q` shifts of `K` (otherwise `K` would be unbounded in `y`)
  have hK_disj_shift : ∀ q : ℤ, q ≠ 0 → Disjoint K (shiftY (2 * Real.pi * (q : ℝ)) '' K) := by
    intro q hq
    rw [Set.disjoint_left]
    rintro p hpK ⟨p', hp'K, hp_eq⟩
    have hshift_sub : ∀ S : Set (ℝ × ℝ), S ⊆ K → shiftY (2 * Real.pi * (q : ℝ)) '' S ⊆ K := by
      intro S hSK
      have hshiftK_subF : shiftY (2 * Real.pi * (q : ℝ)) '' K ⊆ F := by
        rintro _ ⟨w, hwK, rfl⟩; exact (hF_shift q w).mpr (hK_sub hwK)
      have hshiftK_conn : IsConnected (shiftY (2 * Real.pi * (q : ℝ)) '' K) :=
        hK_conn.image (shiftY (2 * Real.pi * (q : ℝ))) (by unfold shiftY; fun_prop : Continuous _).continuousOn
      have hmem_inter : p ∈ K ∩ (shiftY (2 * Real.pi * (q : ℝ)) '' K) := ⟨hpK, p', hp'K, hp_eq⟩
      have hunion_conn : IsPreconnected (K ∪ shiftY (2 * Real.pi * (q : ℝ)) '' K) :=
        hK_conn.isPreconnected.union' ⟨p, hmem_inter⟩ hshiftK_conn.isPreconnected
      have hunion_subK : K ∪ shiftY (2 * Real.pi * (q : ℝ)) '' K ⊆ K :=
        hunion_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hp₀F))
          (Set.union_subset hK_sub hshiftK_subF)
      exact (Set.image_mono hSK).trans (Set.subset_union_right.trans hunion_subK)
    have hiter : ∀ n : ℕ, shiftY (2 * Real.pi * (q : ℝ) * (n : ℝ)) p ∈ K := by
      intro n
      induction n with
      | zero => simpa [shiftY] using hpK
      | succ n ih =>
        have hstep := hshift_sub K Set.Subset.rfl ⟨_, ih, rfl⟩
        convert hstep using 1
        ext <;> simp [shiftY]; ring
    obtain ⟨n, hn⟩ := exists_nat_gt ((YHi - YLo + 1) / (2 * Real.pi))
    have hq_abs : (1 : ℝ) ≤ |(q : ℝ)| := by
      have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
      exact_mod_cast this
    have hmem_n := hiter n
    have hb_n := hK_y_bound _ hmem_n
    have hb_p := hK_y_bound p hpK
    have hdiff : |(shiftY (2 * Real.pi * (q : ℝ) * (n : ℝ)) p).2 - p.2| =
        2 * Real.pi * |(q : ℝ)| * (n : ℝ) := by
      dsimp [shiftY]
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hsmall : |(shiftY (2 * Real.pi * (q : ℝ) * (n : ℝ)) p).2 - p.2| < YHi - YLo := by
      rw [abs_lt]; constructor <;> linarith [hb_n.1, hb_n.2, hb_p.1, hb_p.2]
    have hbig : YHi - YLo + 1 < 2 * Real.pi * (n : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
      linarith
    have hbig2 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * |(q : ℝ)| * (n : ℝ) := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hpre_eq : expMap ⁻¹' U = ⋃ q : ℤ, shiftY (2 * Real.pi * (q : ℝ)) '' K := by
    ext p
    constructor
    · intro hp
      have hex : expMap p ∈ expMap '' K := by rw [hexp_K]; exact hp
      rcases hex with ⟨p', hp'K, hp'eq⟩
      obtain ⟨h1, q, h2⟩ := (expMap_eq_iff p p').mp hp'eq.symm
      refine Set.mem_iUnion.mpr ⟨q, p', hp'K, ?_⟩
      exact Prod.ext h1.symm h2.symm
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨q, p', hp'K, rfl⟩
      exact (hF_shift q p').mpr (hK_sub hp'K)
  exact ⟨K, hK_comp, hK_conn, fun p hp => hF_x p (hK_sub hp), hexp_K, hK_disj_shift, hpre_eq⟩

end

end Conjectures.BrownianBuriedPoints.AvoidanceStrip

