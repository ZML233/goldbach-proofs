import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingCauchyHomology

open Complex Set Topology Filter Metric MeasureTheory intervalIntegral
open scoped Real

noncomputable section

/-! ### 1. Polygonal paths and contour integrals -/

/-- Parametrization of the oriented line segment from `a` to `b` on `[0, 1]`. -/
def segPath (a b : ℂ) (t : ℝ) : ℂ :=
  a + (t : ℂ) * (b - a)

/-- Trace of the closed segment `[a, b]`. -/
def segTrace (a b : ℂ) : Set ℂ :=
  segPath a b '' Set.Icc (0 : ℝ) 1

/-- Contour integral of `f` along the oriented segment `a → b`. -/
def segIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f (segPath a b t) * (b - a)

/-- Contour integral of `f` along a polygonal chain represented by its vertex list. -/
def polyIntegral (f : ℂ → ℂ) : List ℂ → ℂ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => segIntegral f a b + polyIntegral f (b :: rest)

/-- Trace of a polygonal chain. -/
def polyTrace : List ℂ → Set ℂ
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => segTrace a b ∪ polyTrace (b :: rest)

/-- A polygonal chain is closed if it is nonempty and its first and last vertices coincide. -/
def IsClosedPoly (γ : List ℂ) : Prop :=
  ∃ a : ℂ, γ.head? = some a ∧ γ.getLast? = some a

lemma continuous_segPath (a b : ℂ) : Continuous (segPath a b) := by
  unfold segPath; fun_prop

lemma hasDerivAt_segPath (a b : ℂ) (t : ℝ) :
    HasDerivAt (segPath a b) (b - a) t := by
  unfold segPath
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa using (h1.mul_const (b - a)).const_add a

lemma segPath_zero (a b : ℂ) : segPath a b 0 = a := by simp [segPath]
lemma segPath_one (a b : ℂ) : segPath a b 1 = b := by simp [segPath]

lemma left_mem_segTrace (a b : ℂ) : a ∈ segTrace a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, segPath_zero a b⟩

lemma right_mem_segTrace (a b : ℂ) : b ∈ segTrace a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, segPath_one a b⟩

lemma isCompact_segTrace (a b : ℂ) : IsCompact (segTrace a b) :=
  isCompact_Icc.image (continuous_segPath a b)

lemma isCompact_polyTrace (γ : List ℂ) : IsCompact (polyTrace γ) := by
  induction γ with
  | nil => exact isCompact_empty
  | cons a rest ih =>
    cases rest with
    | nil => exact isCompact_empty
    | cons b tail => exact (isCompact_segTrace a b).union ih

lemma segTrace_subset_ball {c a b : ℂ} {r : ℝ}
    (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r) :
    segTrace a b ⊆ Metric.ball c r := by
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha hb ⊢
  have hrew : segPath a b t - c = ((1 - t : ℝ) : ℂ) * (a - c) + (t : ℂ) * (b - c) := by
    simp only [segPath]; push_cast; ring
  rw [hrew]
  calc ‖((1 - t : ℝ) : ℂ) * (a - c) + (t : ℂ) * (b - c)‖
      ≤ ‖((1 - t : ℝ) : ℂ) * (a - c)‖ + ‖(t : ℂ) * (b - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - c‖ + t * ‖b - c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
    _ < (1 - t) * r + t * r := by
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · by_cases ht1 : t = 1
          · subst ht1; linarith
          · have h1 : (1 - t) * ‖a - c‖ < (1 - t) * r :=
              mul_lt_mul_of_pos_left ha (by linarith [ht.2, lt_of_le_of_ne ht.2 ht1])
            have h2 : t * ‖b - c‖ < t * r :=
              mul_lt_mul_of_pos_left hb (lt_of_le_of_ne ht.1 (Ne.symm ht0))
            linarith
    _ = r := by ring

lemma segTrace_comm (a b : ℂ) : segTrace a b = segTrace b a := by
  ext w; simp only [segTrace, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [segPath]; push_cast; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [segPath]; push_cast; ring

lemma segIntegral_reverse (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral f b a = -segIntegral f a b := by
  unfold segIntegral
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => f (segPath b a t) * (a - b)) (1 : ℝ)
  have h01 : (1 : ℝ) - 1 = 0 := sub_self 1
  have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
  rw [h01, h10] at hsub
  rw [← hsub]
  have heq : (fun t : ℝ => f (segPath b a (1 - t)) * (a - b)) =
      fun t : ℝ => -(f (segPath a b t) * (b - a)) := by
    ext t
    have hp : segPath b a (1 - t) = segPath a b t := by
      simp only [segPath]; push_cast; ring
    rw [hp]; ring
  rw [heq, intervalIntegral.integral_neg]

lemma intervalIntegrable_seg {f : ℂ → ℂ} {a b : ℂ} (hf : ContinuousOn f (segTrace a b)) :
    IntervalIntegrable (fun t : ℝ => f (segPath a b t) * (b - a)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact (hf.comp (continuous_segPath a b).continuousOn (fun t ht => ⟨t, ht, rfl⟩)).mul continuousOn_const

lemma segIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
    (hf : ContinuousOn f (segTrace a b)) (hg : ContinuousOn g (segTrace a b)) :
    segIntegral (fun w => f w + g w) a b = segIntegral f a b + segIntegral g a b := by
  unfold segIntegral
  have hfn : (fun t : ℝ => (f (segPath a b t) + g (segPath a b t)) * (b - a)) =
      fun t : ℝ => f (segPath a b t) * (b - a) + g (segPath a b t) * (b - a) := by
    ext t; ring
  rw [hfn, intervalIntegral.integral_add (intervalIntegrable_seg hf) (intervalIntegrable_seg hg)]

lemma segIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
    (hf : ContinuousOn f (segTrace a b)) (hg : ContinuousOn g (segTrace a b)) :
    segIntegral (fun w => f w - g w) a b = segIntegral f a b - segIntegral g a b := by
  unfold segIntegral
  have hfn : (fun t : ℝ => (f (segPath a b t) - g (segPath a b t)) * (b - a)) =
      fun t : ℝ => f (segPath a b t) * (b - a) - g (segPath a b t) * (b - a) := by
    ext t; ring
  rw [hfn, intervalIntegral.integral_sub (intervalIntegrable_seg hf) (intervalIntegrable_seg hg)]

lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral (fun w => c * f w) a b = c * segIntegral f a b := by
  unfold segIntegral
  have hfn : (fun t : ℝ => c * f (segPath a b t) * (b - a)) =
      fun t : ℝ => c * (f (segPath a b t) * (b - a)) := by ext t; ring
  rw [hfn, intervalIntegral.integral_const_mul]

lemma segIntegral_congr {f g : ℂ → ℂ} {a b : ℂ}
    (h : ∀ w ∈ segTrace a b, f w = g w) :
    segIntegral f a b = segIntegral g a b := by
  unfold segIntegral
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [h _ ⟨t, ht, rfl⟩]

lemma polyIntegral_add {f g : ℂ → ℂ} {γ : List ℂ}
    (hf : ContinuousOn f (polyTrace γ)) (hg : ContinuousOn g (polyTrace γ)) :
    polyIntegral (fun w => f w + g w) γ = polyIntegral f γ + polyIntegral g γ := by
  induction γ with
  | nil => simp [polyIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral]
    | cons b tail =>
      simp only [polyIntegral, polyTrace] at hf hg ⊢
      rw [segIntegral_add (hf.mono Set.subset_union_left) (hg.mono Set.subset_union_left),
        ih (hf.mono Set.subset_union_right) (hg.mono Set.subset_union_right)]
      ring

lemma polyIntegral_sub {f g : ℂ → ℂ} {γ : List ℂ}
    (hf : ContinuousOn f (polyTrace γ)) (hg : ContinuousOn g (polyTrace γ)) :
    polyIntegral (fun w => f w - g w) γ = polyIntegral f γ - polyIntegral g γ := by
  induction γ with
  | nil => simp [polyIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral]
    | cons b tail =>
      simp only [polyIntegral, polyTrace] at hf hg ⊢
      rw [segIntegral_sub (hf.mono Set.subset_union_left) (hg.mono Set.subset_union_left),
        ih (hf.mono Set.subset_union_right) (hg.mono Set.subset_union_right)]
      ring

lemma polyIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (γ : List ℂ) :
    polyIntegral (fun w => c * f w) γ = c * polyIntegral f γ := by
  induction γ with
  | nil => simp [polyIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral]
    | cons b tail =>
      simp only [polyIntegral]
      rw [segIntegral_const_mul, ih]; ring

lemma polyIntegral_congr {f g : ℂ → ℂ} {γ : List ℂ}
    (h : ∀ w ∈ polyTrace γ, f w = g w) :
    polyIntegral f γ = polyIntegral g γ := by
  induction γ with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [polyIntegral]
      rw [segIntegral_congr fun w hw => h w (Set.mem_union_left _ hw),
        ih fun w hw => h w (Set.mem_union_right _ hw)]

/-- Concatenating two polygonal chains that share the junction vertex `b`: `(γ₁ ++ [b])` and `b :: γ₂`. -/
lemma polyIntegral_append_cons (f : ℂ → ℂ) (γ₁ : List ℂ) (b : ℂ) (γ₂ : List ℂ) :
    polyIntegral f (γ₁ ++ b :: γ₂) = polyIntegral f (γ₁ ++ [b]) + polyIntegral f (b :: γ₂) := by
  induction γ₁ with
  | nil => simp [polyIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral]
    | cons c tail =>
      simp only [List.cons_append, polyIntegral] at ih ⊢
      rw [ih]; ring

lemma polyTrace_append_cons (γ₁ : List ℂ) (b : ℂ) (γ₂ : List ℂ) :
    polyTrace (γ₁ ++ b :: γ₂) = polyTrace (γ₁ ++ [b]) ∪ polyTrace (b :: γ₂) := by
  induction γ₁ with
  | nil => simp [polyTrace]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyTrace]
    | cons c tail =>
      simp only [List.cons_append, polyTrace] at ih ⊢
      rw [ih, Set.union_assoc]

lemma polyIntegral_reverse (f : ℂ → ℂ) (γ : List ℂ) :
    polyIntegral f γ.reverse = -polyIntegral f γ := by
  induction γ with
  | nil => simp [polyIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral]
    | cons b tail =>
      have hrev : (a :: b :: tail).reverse = (b :: tail).reverse ++ [a] := by simp
      rw [hrev]
      have hsplit : (b :: tail).reverse = tail.reverse ++ [b] := by simp
      rw [hsplit]
      have hassoc : tail.reverse ++ [b] ++ [a] = tail.reverse ++ b :: [a] := by simp
      rw [hassoc, polyIntegral_append_cons]
      have h1 : polyIntegral f (tail.reverse ++ [b]) = polyIntegral f (b :: tail).reverse := by
        rw [hsplit]
      rw [h1, ih]
      simp only [polyIntegral, segIntegral_reverse f a b]
      ring

lemma polyTrace_reverse (γ : List ℂ) : polyTrace γ.reverse = polyTrace γ := by
  induction γ with
  | nil => simp [polyTrace]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyTrace]
    | cons b tail =>
      have hrev : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
      rw [hrev, polyTrace_append_cons]
      have h1 : tail.reverse ++ [b] = (b :: tail).reverse := by simp
      rw [h1, ih]
      simp only [polyTrace, segTrace_comm b a]
      rw [Set.union_empty, Set.union_comm]

lemma norm_segIntegral_le {f : ℂ → ℂ} {a b : ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ w ∈ segTrace a b, ‖f w‖ ≤ M) :
    ‖segIntegral f a b‖ ≤ M * ‖b - a‖ := by
  unfold segIntegral
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖b - a‖) (f := fun t : ℝ => f (segPath a b t) * (b - a)) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩) (norm_nonneg _)
  simpa using h1

/-- Total Euclidean length of a polygonal chain. -/
def polyLength : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => ‖b - a‖ + polyLength (b :: rest)

lemma polyLength_nonneg (γ : List ℂ) : 0 ≤ polyLength γ := by
  induction γ with
  | nil => exact le_rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact le_rfl
    | cons b tail => exact add_nonneg (norm_nonneg _) ih

lemma norm_polyIntegral_le {f : ℂ → ℂ} {γ : List ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ w ∈ polyTrace γ, ‖f w‖ ≤ M) :
    ‖polyIntegral f γ‖ ≤ M * polyLength γ := by
  induction γ with
  | nil => simp [polyIntegral, polyLength]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polyIntegral, polyLength]
    | cons b tail =>
      simp only [polyIntegral, polyLength]
      calc ‖segIntegral f a b + polyIntegral f (b :: tail)‖
          ≤ ‖segIntegral f a b‖ + ‖polyIntegral f (b :: tail)‖ := norm_add_le _ _
        _ ≤ M * ‖b - a‖ + M * polyLength (b :: tail) := by
            exact add_le_add (norm_segIntegral_le hM fun w hw => hf w (Set.mem_union_left _ hw))
              (ih fun w hw => hf w (Set.mem_union_right _ hw))
        _ = M * (‖b - a‖ + polyLength (b :: tail)) := by ring

/-! ### 2. Winding number and integrality -/

/-- Winding number of a polygonal chain `γ` around `z`. -/
def windNum (γ : List ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * polyIntegral (fun w => (w - z)⁻¹) γ

lemma exp_segIntegral_inv_sub {a b z : ℂ} (hz : z ∉ segTrace a b) :
    Complex.exp (segIntegral (fun w => (w - z)⁻¹) a b) = (b - z) / (a - z) := by
  let g : ℝ → ℂ := fun t => (segPath a b t - z)⁻¹ * (b - a)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, segPath a b t - z ≠ 0 := fun t ht h0 =>
    hz ⟨t, ht, sub_eq_zero.mp h0⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    exact ((continuous_segPath a b).continuousOn.sub continuousOn_const).inv₀ hne
  let F : ℝ → ℂ := fun t => (segPath a b t - z) * Complex.exp (-∫ s in (0 : ℝ)..t, g s)
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have hI : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) (g t) t := by
      have hint : ∀ u ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable g volume 0 u := fun u hu =>
        (hg_cont.mono (by rw [Set.uIcc_of_le hu.1]; exact Set.Icc_subset_Icc_right hu.2)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
        have hm : Measurable g :=
          ((((continuous_segPath a b).measurable.sub measurable_const).inv).mul measurable_const)
        exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
      have hcont_at : ContinuousAt g t := by
        have h1 : ContinuousAt (fun s : ℝ => segPath a b s - z) t :=
          ((continuous_segPath a b).continuousAt).sub continuousAt_const
        exact (h1.inv₀ (hne t ht)).mul continuousAt_const
      exact intervalIntegral.integral_hasDerivAt_right (hint t ht) hsm hcont_at
    have h1 : HasDerivAt (fun u : ℝ => segPath a b u - z) (b - a) t :=
      (hasDerivAt_segPath a b t).sub_const z
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (-∫ s in (0 : ℝ)..u, g s))
        (Complex.exp (-∫ s in (0 : ℝ)..t, g s) * (-g t)) t :=
      (hI.neg).cexp
    have hprod := h1.mul h2
    have hzero : (b - a) * Complex.exp (-∫ s in (0 : ℝ)..t, g s) +
        (segPath a b t - z) * (Complex.exp (-∫ s in (0 : ℝ)..t, g s) * (-g t)) = 0 := by
      dsimp only [g]
      have hne_t : segPath a b t - z ≠ 0 := hne t ht
      field_simp [hne_t]
      ring
    rwa [hzero] at hprod
  have hF_eq : F 1 = F 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun _ => (0 : ℂ)) (a := (0 : ℝ)) (b := 1)
      (fun t ht => hF_deriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    exact (sub_eq_zero.mp h0.symm)
  simp only [F, segPath_zero, segPath_one, intervalIntegral.integral_same, neg_zero,
    Complex.exp_zero, mul_one] at hF_eq
  have hne_a : a - z ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩ |> fun h => by simpa [segPath_zero] using h
  have hexp_eq : Complex.exp (∫ s in (0 : ℝ)..1, g s) = (b - z) / (a - z) := by
    have hmul := congrArg (fun w => w * Complex.exp (∫ s in (0 : ℝ)..1, g s)) hF_eq
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at hmul
    rw [eq_div_iff hne_a, mul_comm]
    exact hmul.symm
  exact hexp_eq

/-- The winding number of any closed polygonal chain around `z ∉ polyTrace γ` is an integer. -/
theorem windNum_isInt {γ : List ℂ} (hclosed : IsClosedPoly γ) {z : ℂ} (hz : z ∉ polyTrace γ) :
    ∃ n : ℤ, windNum γ z = (n : ℂ) := by
  rcases hclosed with ⟨a, hhead, hlast⟩
  cases γ with
  | nil => simp at hhead
  | cons x rest =>
    cases rest with
    | nil =>
      exact ⟨0, by simp [windNum, polyIntegral]⟩
    | cons y tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hexp : Complex.exp (polyIntegral (fun w => (w - z)⁻¹) (x :: y :: tail)) = 1 := by
        -- Prove by induction on `tail` using `exp_segIntegral_inv_sub` directly so `[a]` never appears!
        have hstep : ∀ (l : List ℂ) (u v c : ℂ),
            (u :: v :: l).getLast? = some c → z ∉ polyTrace (u :: v :: l) →
            Complex.exp (polyIntegral (fun w => (w - z)⁻¹) (u :: v :: l)) = (c - z) / (u - z) := by
          intro l
          induction l with
          | nil =>
            intro u v c hl hz'
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
            subst hl
            simp only [polyIntegral, add_zero]
            exact exp_segIntegral_inv_sub (fun h => hz' (Set.mem_union_left _ h))
          | cons d ds ihd =>
            intro u v c hl hz'
            rw [polyTrace, Set.mem_union, not_or] at hz'
            rw [polyIntegral]
            have hl' : (v :: d :: ds).getLast? = some c := by
              simpa [List.getLast?_cons_cons] using hl
            rw [Complex.exp_add, exp_segIntegral_inv_sub hz'.1, ihd v d c hl' hz'.2]
            have hnv : v - z ≠ 0 := fun h0 => hz'.1 (sub_eq_zero.mp h0 ▸ right_mem_segTrace u v)
            have hnu : u - z ≠ 0 := fun h0 => hz'.1 (sub_eq_zero.mp h0 ▸ left_mem_segTrace u v)
            field_simp [hnu, hnv]
        rw [hstep tail x y x hlast hz]
        have hnx : x - z ≠ 0 := fun h0 => hz (Set.mem_union_left _ (sub_eq_zero.mp h0 ▸ left_mem_segTrace x y))
        exact div_self hnx
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
      refine ⟨n, ?_⟩
      unfold windNum
      rw [hn]
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2pi]

lemma continuousOn_windNum (γ : List ℂ) : ContinuousOn (windNum γ) (polyTrace γ)ᶜ := by
  unfold windNum
  refine continuousOn_const.mul ?_
  intro z₀ hz₀
  have hcomp : IsCompact (polyTrace γ) := isCompact_polyTrace γ
  have hopen : IsOpen (polyTrace γ)ᶜ := hcomp.isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  have hdist : ∀ w ∈ polyTrace γ, r ≤ ‖w - z₀‖ := fun w hw => by
    by_contra hlt; push Not at hlt
    exact hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hlt)) hw
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L := polyLength γ
  have hL : 0 ≤ L := polyLength_nonneg γ
  refine ⟨min (r / 2) (ε * r ^ 2 / (2 * (L + 1))), by positivity, fun z _ hz => ?_⟩
  have hz_r2 : ‖z - z₀‖ < r / 2 := by
    have := hz.trans_le (min_le_left _ _); rwa [dist_eq_norm] at this
  have hdiff : polyIntegral (fun w => (w - z)⁻¹) γ - polyIntegral (fun w => (w - z₀)⁻¹) γ =
      polyIntegral (fun w => (w - z)⁻¹ - (w - z₀)⁻¹) γ := by
    refine (polyIntegral_sub ?_ ?_).symm
    · exact (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
        change w - z = 0 at h0
        have h1 := hdist w hw
        have h2 : w - z₀ = z - z₀ := by linear_combination h0
        linarith [norm_nonneg (z - z₀), h2 ▸ h1]
    · exact (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
        change w - z₀ = 0 at h0
        have hnz : ‖w - z₀‖ = 0 := by rw [h0, norm_zero]
        linarith [hdist w hw]
  rw [dist_eq_norm, hdiff]
  have hM : ∀ w ∈ polyTrace γ, ‖(w - z)⁻¹ - (w - z₀)⁻¹‖ ≤ 2 * ‖z - z₀‖ / r ^ 2 := by
    intro w hw
    have hw0 : r ≤ ‖w - z₀‖ := hdist w hw
    have hwz : r / 2 ≤ ‖w - z‖ := by
      have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - z₀)
      linarith
    have hne1 : w - z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hwz; linarith
    have hne2 : w - z₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw0; linarith
    have halg : (w - z)⁻¹ - (w - z₀)⁻¹ = (z - z₀) / ((w - z) * (w - z₀)) := by
      field_simp [hne1, hne2]; ring
    rw [halg, norm_div, norm_mul]
    have hden : r ^ 2 / 2 ≤ ‖w - z‖ * ‖w - z₀‖ := by nlinarith
    have hdiv : ‖z - z₀‖ / (‖w - z‖ * ‖w - z₀‖) ≤ ‖z - z₀‖ / (r ^ 2 / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    linarith [show ‖z - z₀‖ / (r ^ 2 / 2) = 2 * ‖z - z₀‖ / r ^ 2 by ring]
  have hle := norm_polyIntegral_le (by positivity : 0 ≤ 2 * ‖z - z₀‖ / r ^ 2) hM
  have hz_eps : ‖z - z₀‖ < ε * r ^ 2 / (2 * (L + 1)) := by
    have := hz.trans_le (min_le_right _ _); rwa [dist_eq_norm] at this
  have hlt1 : 2 * ‖z - z₀‖ / r ^ 2 * L < ε := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp hz_eps
    have h2 : 2 * ‖z - z₀‖ * (L + 1) < ε * r ^ 2 := by linarith
    have h3 : 2 * ‖z - z₀‖ * L < ε * r ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
    calc 2 * ‖z - z₀‖ / r ^ 2 * L = 2 * ‖z - z₀‖ * L / r ^ 2 := by ring
      _ < ε * r ^ 2 / r ^ 2 := div_lt_div_of_pos_right h3 (by positivity)
      _ = ε := mul_div_cancel_right₀ ε (by positivity)
  exact hle.trans_lt hlt1

lemma exists_radius_polyTrace (γ : List ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ polyTrace γ, ‖w‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_polyTrace γ).isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max R 1, by positivity, fun w hw => ?_⟩
  have := Metric.mem_closedBall.mp (hR hw)
  rw [dist_zero_right] at this
  exact this.trans (le_max_left R 1)

lemma norm_windNum_le_of_large (γ : List ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → ‖windNum γ z‖ ≤ polyLength γ / (2 * Real.pi * (‖z‖ - R)) := by
  obtain ⟨R, hR, hbd⟩ := exists_radius_polyTrace γ
  refine ⟨R, hR, fun z hz => ?_⟩
  unfold windNum
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hle : ‖polyIntegral (fun w => (w - z)⁻¹) γ‖ ≤ (‖z‖ - R)⁻¹ * polyLength γ := by
    refine norm_polyIntegral_le (by positivity) fun w hw => ?_
    rw [norm_inv]
    have htri : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le z w
    exact inv_anti₀ (by linarith) (by linarith [hbd w hw])
  calc (2 * Real.pi)⁻¹ * ‖polyIntegral (fun w => (w - z)⁻¹) γ‖
      ≤ (2 * Real.pi)⁻¹ * ((‖z‖ - R)⁻¹ * polyLength γ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = polyLength γ / (2 * Real.pi * (‖z‖ - R)) := by
        field_simp [Real.pi_pos.ne', (sub_pos.mpr hz).ne']

/-- If every connected component of `Uᶜ` is unbounded, then every closed polygonal chain in `U`
has winding number `0` around every point of `Uᶜ`. -/
theorem windNum_eq_zero_of_unbounded_compl {U : Set ℂ}
    (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {γ : List ℂ} (hclosed : IsClosedPoly γ) (hsub : polyTrace γ ⊆ U) :
    ∀ z ∈ Uᶜ, windNum γ z = 0 := by
  intro z hz
  set C := connectedComponentIn Uᶜ z
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hz
  have hC_sub : C ⊆ (polyTrace γ)ᶜ :=
    (connectedComponentIn_subset Uᶜ z).trans (Set.compl_subset_compl.mpr hsub)
  have hcont : ContinuousOn (windNum γ) C := (continuousOn_windNum γ).mono hC_sub
  -- On `C`, `windNum γ` is continuous and takes integer values, hence is constant!
  have hconst : ∀ w ∈ C, windNum γ w = windNum γ z := by
    set S₁ : Set ℂ := windNum γ ⁻¹' Metric.ball (windNum γ z) (1 / 2)
    set S₂ : Set ℂ := windNum γ ⁻¹' (Metric.closedBall (windNum γ z) (1 / 2))ᶜ
    have h_cover : C ⊆ S₁ ∪ S₂ := by
      intro w hw
      obtain ⟨n, hn⟩ := windNum_isInt hclosed (hC_sub hw)
      obtain ⟨m, hm⟩ := windNum_isInt hclosed (hC_sub (mem_connectedComponentIn hz))
      by_cases hnm : n = m
      · left; simp only [S₁, Set.mem_preimage, Metric.mem_ball, hn, hm, hnm, dist_self]; norm_num
      · right; simp only [S₂, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, not_le,
          hn, hm, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast]
        have h1 : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hnm)
        have h2 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast h1
        linarith
    have h_disj : Disjoint (C ∩ S₁) (C ∩ S₂) := by
      rw [Set.disjoint_left]; rintro w ⟨_, h1⟩ ⟨_, h2⟩
      exact h2 (Metric.ball_subset_closedBall h1)
    -- `C ∩ S₁` and `C ∩ S₂` are relatively open in `C`
    have hsub_left : C ⊆ S₁ := by
      by_contra hnot
      have hne2 : (C ∩ S₂).Nonempty := by
        rcases Set.not_subset.mp hnot with ⟨w, hwC, hw1⟩
        exact ⟨w, hwC, (h_cover hwC).resolve_left hw1⟩
      have hne1 : (C ∩ S₁).Nonempty :=
        ⟨z, mem_connectedComponentIn hz, by simp [S₁]⟩
      -- Use `isPreconnected_iff_subset_of_fully_disjoint_closed`? Better: push forward `C` to `ℂ`!
      have himg_conn : IsPreconnected (windNum γ '' C) :=
        hC_conn.isPreconnected.image (windNum γ) hcont
      have hcov_img : windNum γ '' C ⊆ Metric.ball (windNum γ z) (1 / 2) ∪
          (Metric.closedBall (windNum γ z) (1 / 2))ᶜ := by
        rintro _ ⟨w, hwC, rfl⟩; exact h_cover hwC
      have hdisj_img : windNum γ '' C ∩ (Metric.ball (windNum γ z) (1 / 2) ∩
          (Metric.closedBall (windNum γ z) (1 / 2))ᶜ) = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩; exact h2 (Metric.ball_subset_closedBall h1)
      rcases himg_conn (Metric.ball (windNum γ z) (1 / 2))
          (Metric.closedBall (windNum γ z) (1 / 2))ᶜ
          Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hcov_img
          ⟨windNum γ z, ⟨z, mem_connectedComponentIn hz, rfl⟩, by simp⟩
          (let ⟨w, hwC, hw2⟩ := hne2; ⟨windNum γ w, ⟨w, hwC, rfl⟩, hw2⟩) with ⟨u, _, h1, h2⟩
      exact h2 (Metric.ball_subset_closedBall h1)
    intro w hw
    have hball := hsub_left hw
    obtain ⟨n, hn⟩ := windNum_isInt hclosed (hC_sub hw)
    obtain ⟨m, hm⟩ := windNum_isInt hclosed (hC_sub (mem_connectedComponentIn hz))
    by_contra hne
    have hnm : n ≠ m := fun h => hne (by rw [hn, hm, h])
    simp only [S₁, Set.mem_preimage, Metric.mem_ball, hn, hm, dist_eq_norm,
      ← Int.cast_sub, Complex.norm_intCast] at hball
    have h1 : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hnm)
    have h2 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast h1
    linarith
  obtain ⟨R, hR, hlarge⟩ := norm_windNum_le_of_large γ
  set R₁ : ℝ := R + polyLength γ / Real.pi + 1
  have hnot_sub : ¬ C ⊆ Metric.closedBall (0 : ℂ) R₁ := fun hsub_b =>
    hunb z hz (Metric.isBounded_closedBall.subset hsub_b)
  rcases Set.not_subset.mp hnot_sub with ⟨w, hwC, hw_far⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_far
  have hw_gt_R : R < ‖w‖ := by
    have : 0 ≤ polyLength γ / Real.pi := div_nonneg (polyLength_nonneg γ) Real.pi_pos.le
    linarith
  have hnorm_lt : ‖windNum γ w‖ < 1 / 2 := by
    have hle := hlarge w hw_gt_R
    have h1 : polyLength γ / Real.pi < ‖w‖ - R := by linarith
    have h2 : polyLength γ / (2 * Real.pi * (‖w‖ - R)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have h3 := (div_lt_iff₀ Real.pi_pos).mp h1
      linarith
    exact hle.trans_lt h2
  obtain ⟨n, hn⟩ := windNum_isInt hclosed (hC_sub hwC)
  have hn0 : n = 0 := by
    by_contra hne
    rw [hn, Complex.norm_intCast] at hnorm_lt
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
    linarith
  rw [← hconst w hwC, hn, hn0, Int.cast_zero]

/-! ### 3. Dixon's proof of the Homological Cauchy Theorem -/

lemma dslope_symm (f : ℂ → ℂ) (z w : ℂ) : dslope f z w = dslope f w z := by
  by_cases h : w = z
  · subst h; rfl
  · rw [dslope_of_ne _ h, dslope_of_ne _ (Ne.symm h), slope_def_field, slope_def_field]
    have h1 : w - z ≠ 0 := sub_ne_zero.mpr h
    have h2 : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]; ring

/-- Differentiability of `z ↦ segIntegral (fun w => f w / (w - z)) a b` off `segTrace a b`. -/
lemma differentiableAt_segIntegral_cauchy {f : ℂ → ℂ} {a b z₀ : ℂ}
    (hf : ContinuousOn f (segTrace a b)) (hz₀ : z₀ ∉ segTrace a b) :
    DifferentiableAt ℂ (fun z => segIntegral (fun w => f w / (w - z)) a b) z₀ := by
  have hopen : IsOpen (segTrace a b)ᶜ := (isCompact_segTrace a b).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  have hdist : ∀ w ∈ segTrace a b, r ≤ ‖w - z₀‖ := fun w hw => by
    by_contra hlt; push Not at hlt
    exact hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hlt)) hw
  obtain ⟨M, hM⟩ := (isCompact_segTrace a b).exists_bound_of_continuousOn hf
  have hM' : 0 ≤ max M 0 := le_max_right M 0
  let F : ℂ → ℝ → ℂ := fun z t => f (segPath a b t) / (segPath a b t - z) * (b - a)
  let F' : ℂ → ℝ → ℂ := fun z t => f (segPath a b t) / (segPath a b t - z) ^ 2 * (b - a)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ (r / 2))
    (bound := fun _ => max M 0 / (r / 2) ^ 2 * ‖b - a‖)
    (Metric.ball_mem_nhds z₀ (half_pos hr)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact h.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr)] with z hz
    have hcont : ContinuousOn (F z) (Set.Icc 0 1) := by
      refine (ContinuousOn.div (hf.comp (continuous_segPath a b).continuousOn
        (fun t ht => ⟨t, ht, rfl⟩)) ((continuous_segPath a b).continuousOn.sub continuousOn_const)
        fun t ht h0 => ?_).mul continuousOn_const
      change segPath a b t - z = 0 at h0
      have h1 := hdist _ ⟨t, ht, rfl⟩
      have h2 : ‖z - z₀‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h3 : segPath a b t - z₀ = z - z₀ := by linear_combination h0
      linarith [h3 ▸ h1]
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · refine (ContinuousOn.div (hf.comp (continuous_segPath a b).continuousOn
      (fun t ht => ⟨t, ht, rfl⟩)) ((continuous_segPath a b).continuousOn.sub continuousOn_const)
      fun t ht h0 => ?_).mul continuousOn_const |>.intervalIntegrable_of_Icc zero_le_one
    change segPath a b t - z₀ = 0 at h0
    have hnz : ‖segPath a b t - z₀‖ = 0 := by rw [h0, norm_zero]
    linarith [hdist _ ⟨t, ht, rfl⟩]
  · have hcont : ContinuousOn (F' z₀) (Set.Icc 0 1) := by
      refine (ContinuousOn.div (hf.comp (continuous_segPath a b).continuousOn
        (fun t ht => ⟨t, ht, rfl⟩))
        (((continuous_segPath a b).continuousOn.sub continuousOn_const).pow 2)
        fun t ht h0 => ?_).mul continuousOn_const
      change (segPath a b t - z₀) ^ 2 = 0 at h0
      have h0' : segPath a b t - z₀ = 0 := sq_eq_zero_iff.mp h0
      have hnz : ‖segPath a b t - z₀‖ = 0 := by rw [h0', norm_zero]
      linarith [hdist _ ⟨t, ht, rfl⟩]
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hw_mem : segPath a b t ∈ segTrace a b := ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    have h1 := hdist _ hw_mem
    have h2 : ‖z - z₀‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hlb : r / 2 ≤ ‖segPath a b t - z‖ := by
      have htri : ‖segPath a b t - z₀‖ ≤ ‖segPath a b t - z‖ + ‖z - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (segPath a b t - z) (z - z₀)
      linarith
    dsimp only [F']
    rw [norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖f (segPath a b t)‖ / ‖segPath a b t - z‖ ^ 2
        ≤ max M 0 / ‖segPath a b t - z‖ ^ 2 :=
          div_le_div_of_nonneg_right ((hM _ hw_mem).trans (le_max_left M 0)) (sq_nonneg _)
      _ ≤ max M 0 / (r / 2) ^ 2 :=
          div_le_div_of_nonneg_left hM' (by positivity) (by nlinarith)
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hw_mem : segPath a b t ∈ segTrace a b := ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    have h1 := hdist _ hw_mem
    have h2 : ‖z - z₀‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hne : segPath a b t - z ≠ 0 := fun h0 => by
      have h3 : segPath a b t - z₀ = z - z₀ := by linear_combination h0
      linarith [h3 ▸ h1]
    have hd1 : HasDerivAt (fun x : ℂ => segPath a b t - x) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (segPath a b t)
    have hd2 : HasDerivAt (fun x : ℂ => (segPath a b t - x)⁻¹) (1 / (segPath a b t - z) ^ 2) z := by
      simpa [Pi.inv_def, neg_neg, one_div] using hd1.inv hne
    have hd3 := (hd2.const_mul (f (segPath a b t))).mul_const (b - a)
    convert hd3 using 1
    · ext x; dsimp only [F]; ring
    · dsimp only [F']; ring

/-- Differentiability of `z ↦ segIntegral (dslope f z) a b` on `U` when `f` is holomorphic on open `U`. -/
lemma differentiableAt_segIntegral_dslope {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b z₀ : ℂ} (hseg : segTrace a b ⊆ U) (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ (fun z => segIntegral (dslope f z) a b) z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  -- Shrink `r` so `closedBall z₀ (5 * r / 4) ⊆ ball z₀ (2 * r) ⊆ U`
  set r₁ : ℝ := r / 2
  have hr₁ : 0 < r₁ := half_pos hr
  have hcb_sub : Metric.closedBall z₀ (5 * r₁ / 4) ⊆ Metric.ball z₀ (2 * r₁) :=
    Metric.closedBall_subset_ball (by linarith)
  have hball2_sub : Metric.ball z₀ (2 * r₁) ⊆ U := by
    have : 2 * r₁ = r := by dsimp [r₁]; ring
    rw [this]; exact hball
  -- Uniform bound `M_f` for `f` on compact `segTrace a b ∪ closedBall z₀ r₁`
  have hcomp_K : IsCompact (segTrace a b ∪ Metric.closedBall z₀ r₁) :=
    (isCompact_segTrace a b).union (isCompact_closedBall z₀ r₁)
  have hK_sub : segTrace a b ∪ Metric.closedBall z₀ r₁ ⊆ U :=
    Set.union_subset hseg ((Metric.closedBall_subset_closedBall (by linarith)).trans (hcb_sub.trans hball2_sub))
  obtain ⟨M₀, hM₀⟩ := hcomp_K.exists_bound_of_continuousOn (hf.continuousOn.mono hK_sub)
  set M_f : ℝ := max M₀ 0
  have hMf_nn : 0 ≤ M_f := le_max_right M₀ 0
  -- Uniform bound `M_d` for `deriv f` on compact `closedBall z₀ (5 * r₁ / 4)`
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball z₀ (2 * r₁)) :=
    (hf.mono hball2_sub).deriv Metric.isOpen_ball
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z₀ (5 * r₁ / 4)).exists_bound_of_continuousOn
    (hdf_diff.continuousOn.mono hcb_sub)
  set M_d : ℝ := max M₁ 0
  have hMd_nn : 0 ≤ M_d := le_max_right M₁ 0
  set B : ℝ := max (8 * M_f / r₁) M_d
  have hB_nn : 0 ≤ B := hMd_nn.trans (le_max_right _ _)
  -- Step 1: Uniform bound `‖dslope f w ζ‖ ≤ B` for all `w ∈ segTrace a b` and `ζ ∈ closedBall z₀ r₁`
  have hdslope_bd : ∀ w ∈ segTrace a b, ∀ ζ ∈ Metric.closedBall z₀ r₁, ‖dslope f w ζ‖ ≤ B := by
    intro w hw ζ hζ
    by_cases hfar : r₁ / 4 ≤ ‖ζ - w‖
    · have hne : ζ ≠ w := fun heq => by rw [heq, sub_self, norm_zero] at hfar; linarith
      rw [dslope_of_ne _ hne, slope_def_field, norm_div]
      have hnum : ‖f ζ - f w‖ ≤ 2 * M_f := by
        calc ‖f ζ - f w‖ ≤ ‖f ζ‖ + ‖f w‖ := norm_sub_le _ _
          _ ≤ M_f + M_f := add_le_add ((hM₀ ζ (Set.mem_union_right _ hζ)).trans (le_max_left _ _))
              ((hM₀ w (Set.mem_union_left _ hw)).trans (le_max_left _ _))
          _ = 2 * M_f := by ring
      calc ‖f ζ - f w‖ / ‖ζ - w‖
          ≤ (2 * M_f) / (r₁ / 4) := by
            exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hfar)
        _ = 8 * M_f / r₁ := by ring
        _ ≤ B := le_max_left _ _
    · push Not at hfar
      have hw_cb : w ∈ Metric.closedBall z₀ (5 * r₁ / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
        have htri : ‖w - z₀‖ ≤ ‖ζ - w‖ + ‖ζ - z₀‖ := by
          rw [norm_sub_rev ζ w]
          simpa [sub_add_sub_cancel] using norm_add_le (w - ζ) (ζ - z₀)
        linarith
      have hζ_cb : ζ ∈ Metric.closedBall z₀ (5 * r₁ / 4) :=
        Metric.closedBall_subset_closedBall (by linarith) hζ
      by_cases heq : ζ = w
      · subst heq
        rw [dslope_same]
        exact ((hM₁ ζ hw_cb).trans (le_max_left _ _)).trans (le_max_right _ _)
      · rw [dslope_of_ne _ heq, slope_def_field, norm_div]
        have hlip : ‖f ζ - f w‖ ≤ M_d * ‖ζ - w‖ := by
          refine Convex.norm_image_sub_le_of_norm_deriv_le
            (fun u hu => (hf.differentiableAt (hU.mem_nhds (hball2_sub (hcb_sub hu)))))
            (fun u hu => (hM₁ u hu).trans (le_max_left _ _))
            (convex_closedBall z₀ (5 * r₁ / 4)) hw_cb hζ_cb
        have hpos : 0 < ‖ζ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        exact ((div_le_iff₀ hpos).mpr hlip).trans (le_max_right _ _)
  -- Step 2: Uniform bound `‖deriv (dslope f w) z‖ ≤ B / (r₁ / 2)` for `w ∈ segTrace a b`, `z ∈ ball z₀ (r₁ / 2)`
  have hderiv_bd : ∀ w ∈ segTrace a b, ∀ z ∈ Metric.ball z₀ (r₁ / 2),
      ‖deriv (dslope f w) z‖ ≤ B / (r₁ / 2) := by
    intro w hw z hz
    have hball_sub : Metric.closedBall z (r₁ / 2) ⊆ Metric.closedBall z₀ r₁ := by
      intro ζ hζ
      rw [Metric.mem_closedBall] at hζ ⊢
      have := Metric.mem_ball.mp hz
      linarith [dist_triangle ζ z z₀]
    have hdiff_w : DifferentiableOn ℂ (dslope f w) U :=
      (differentiableOn_dslope (hU.mem_nhds (hseg hw))).mpr hf
    have hdc : DiffContOnCl ℂ (dslope f w) (Metric.ball z (r₁ / 2)) := by
      have hsubU : Metric.closedBall z (r₁ / 2) ⊆ U := hball_sub.trans (Set.subset_union_right.trans hK_sub)
      exact (hdiff_w.mono hsubU).diffContOnCl_ball subset_rfl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr₁) hdc fun ζ hζ =>
      hdslope_bd w hw ζ (hball_sub (Metric.sphere_subset_closedBall hζ))
  -- Step 3: Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  let F : ℂ → ℝ → ℂ := fun z t => dslope f (segPath a b t) z * (b - a)
  let F' : ℂ → ℝ → ℂ := fun z t => deriv (dslope f (segPath a b t)) z * (b - a)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ (r₁ / 2))
    (bound := fun _ => B / (r₁ / 2) * ‖b - a‖)
    (Metric.ball_mem_nhds z₀ (half_pos hr₁)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · have hfn : (fun z => segIntegral (dslope f z) a b) = fun z => ∫ t in (0 : ℝ)..1, F z t := by
      ext z; unfold segIntegral; congr 1; ext t; dsimp only [F]; rw [dslope_symm]
    rw [hfn]
    exact h.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr₁)] with z hz
    have hzU : z ∈ U := hball2_sub (Metric.ball_subset_ball (by linarith) hz)
    have hdz : ContinuousOn (dslope f z) U :=
      ((differentiableOn_dslope (hU.mem_nhds hzU)).mpr hf).continuousOn
    have hcont : ContinuousOn (F z) (Set.Icc 0 1) := by
      have heq : F z = fun t => dslope f z (segPath a b t) * (b - a) := by
        ext t; dsimp only [F]; rw [dslope_symm]
      rw [heq]
      exact (hdz.comp (continuous_segPath a b).continuousOn (fun t ht => hseg ⟨t, ht, rfl⟩)).mul continuousOn_const
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · have hdz₀ : ContinuousOn (dslope f z₀) U :=
      ((differentiableOn_dslope (hU.mem_nhds hz₀)).mpr hf).continuousOn
    have hcont : ContinuousOn (F z₀) (Set.Icc 0 1) := by
      have heq : F z₀ = fun t => dslope f z₀ (segPath a b t) * (b - a) := by
        ext t; dsimp only [F]; rw [dslope_symm]
      rw [heq]
      exact (hdz₀.comp (continuous_segPath a b).continuousOn (fun t ht => hseg ⟨t, ht, rfl⟩)).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  · -- `AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 1))`
    by_cases hab : a = b
    · have hconst : F' z₀ = fun _ => 0 := by ext t; simp [F', hab]
      rw [hconst]; exact aestronglyMeasurable_const
    · -- For `w ≠ z₀`, `deriv (dslope f w) z₀ = (deriv f z₀ * (z₀ - w) - (f z₀ - f w)) / (z₀ - w)^2`
      let g : ℝ → ℂ := fun t =>
        ((deriv f z₀ * (z₀ - segPath a b t) - (f z₀ - f (segPath a b t))) / (z₀ - segPath a b t) ^ 2) * (b - a)
      let bad : Set ℝ := {t : ℝ | segPath a b t = z₀}
      have hbad_sub : bad.Subsingleton := by
        intro t₁ ht₁ t₂ ht₂
        have h1 : (t₁ : ℂ) * (b - a) = (t₂ : ℂ) * (b - a) := by
          have : a + (t₁ : ℂ) * (b - a) = a + (t₂ : ℂ) * (b - a) := ht₁.trans ht₂.symm
          exact add_left_cancel this
        have h2 : (t₁ : ℂ) = (t₂ : ℂ) := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hab)) h1
        exact Complex.ofReal_injective h2
      have hbad_null : volume bad = 0 := hbad_sub.countable.measure_zero volume
      have hg_cont : ContinuousOn g (Set.Icc 0 1 \ bad) := by
        have hpath : ContinuousOn (fun t => segPath a b t) (Set.Icc 0 1 \ bad) :=
          (continuous_segPath a b).continuousOn
        have hf_comp : ContinuousOn (fun t => f (segPath a b t)) (Set.Icc 0 1 \ bad) :=
          hf.continuousOn.comp hpath (fun t ht => hseg ⟨t, ht.1, rfl⟩)
        refine (ContinuousOn.div
          ((continuousOn_const.mul (continuousOn_const.sub hpath)).sub (continuousOn_const.sub hf_comp))
          ((continuousOn_const.sub hpath).pow 2) fun t ht h0 => ?_).mul continuousOn_const
        change (z₀ - segPath a b t) ^ 2 = 0 at h0
        exact ht.2 (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
      have hae_eq : F' z₀ =ᵐ[volume.restrict (Set.uIoc 0 1)] g := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        have hae_not_bad : ∀ᵐ t ∂volume, t ∉ bad := by
          rw [ae_iff]; simpa using hbad_null
        filter_upwards [hae_not_bad] with t ht_nb ht_Ioc
        rw [Set.uIoc_of_le zero_le_one] at ht_Ioc
        have hne : z₀ ≠ segPath a b t := Ne.symm ht_nb
        have hloc : dslope f (segPath a b t) =ᶠ[𝓝 z₀] fun z => (f z - f (segPath a b t)) / (z - segPath a b t) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hne] with z hz
          rw [dslope_of_ne _ hz, slope_def_field]
        have hder_f : HasDerivAt f (deriv f z₀) z₀ := (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
        have hder_q : HasDerivAt (fun z => (f z - f (segPath a b t)) / (z - segPath a b t))
            ((deriv f z₀ * (z₀ - segPath a b t) - (f z₀ - f (segPath a b t)) * 1) / (z₀ - segPath a b t) ^ 2) z₀ :=
          (hder_f.sub_const _).div ((hasDerivAt_id z₀).sub_const _) (sub_ne_zero.mpr hne)
        have hd_eq : deriv (dslope f (segPath a b t)) z₀ =
            (deriv f z₀ * (z₀ - segPath a b t) - (f z₀ - f (segPath a b t))) / (z₀ - segPath a b t) ^ 2 := by
          rw [hloc.deriv_eq, hder_q.deriv, mul_one]
        simp only [F', g, hd_eq]
      have hmeas_g : AEStronglyMeasurable g (volume.restrict (Set.uIoc 0 1)) := by
        have hmeas_diff : AEStronglyMeasurable g (volume.restrict (Set.uIoc 0 1 \ bad)) :=
          (hg_cont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.sdiff_subset_sdiff_left Set.Ioc_subset_Icc_self)).aestronglyMeasurable
            (measurableSet_uIoc.diff (hbad_sub.countable.measurableSet))
        have hrestr_eq : volume.restrict (Set.uIoc 0 1 \ bad) = volume.restrict (Set.uIoc 0 1) := by
          refine Measure.restrict_congr_set ?_
          rw [ae_eq_set]
          refine ⟨by simp, measure_mono_null (fun t ht => ?_) hbad_null⟩
          simp only [Set.mem_sdiff, not_and, not_not] at ht
          exact ht.2 ht.1
        rwa [hrestr_eq] at hmeas_diff
      exact hmeas_g.congr hae_eq.symm
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hderiv_bd _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ z hz) (norm_nonneg _)
  · filter_upwards with t ht z hz
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hw_mem : segPath a b t ∈ U := hseg ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    have hzU : z ∈ U := hball2_sub (Metric.ball_subset_ball (by linarith) hz)
    have hdiff_w : DifferentiableOn ℂ (dslope f (segPath a b t)) U :=
      (differentiableOn_dslope (hU.mem_nhds hw_mem)).mpr hf
    exact ((hdiff_w.differentiableAt (hU.mem_nhds hzU)).hasDerivAt).mul_const (b - a)

/-- **Dixon's Homological Cauchy Theorem:** If `f` is holomorphic on an open set `U ⊆ ℂ` and `γ` is a
closed polygonal chain in `U` with `windNum γ z = 0` for all `z ∉ U`, then `polyIntegral f γ = 0`. -/
theorem polyIntegral_eq_zero_of_windNum_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {γ : List ℂ} (hclosed : IsClosedPoly γ)
    (hsub : polyTrace γ ⊆ U) (hwind : ∀ z ∈ Uᶜ, windNum γ z = 0) :
    polyIntegral f γ = 0 := by
  let h₁ : ℂ → ℂ := fun z => polyIntegral (dslope f z) γ
  let h₂ : ℂ → ℂ := fun z => polyIntegral (fun w => f w / (w - z)) γ
  let V : Set ℂ := {z : ℂ | z ∉ polyTrace γ ∧ windNum γ z = 0}
  have hV_open : IsOpen V := by
    have heq : V = (polyTrace γ)ᶜ ∩ (windNum γ) ⁻¹' Metric.ball 0 (1 / 2) := by
      ext z; simp only [V, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨hz, hw⟩; exact ⟨hz, by rw [hw, norm_zero]; norm_num⟩
      · rintro ⟨hz, hlt⟩
        refine ⟨hz, ?_⟩
        obtain ⟨n, hn⟩ := windNum_isInt hclosed hz
        rw [hn, Complex.norm_intCast] at hlt
        have hn0 : n = 0 := by
          by_contra hne
          have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
          have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
          linarith
        rw [hn, hn0, Int.cast_zero]
    rw [heq]
    have hcomp_open : IsOpen (polyTrace γ)ᶜ := (isCompact_polyTrace γ).isClosed.isOpen_compl
    exact (continuousOn_windNum γ).isOpen_inter_preimage hcomp_open Metric.isOpen_ball
  have hUV : U ∪ V = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hz : z ∈ U
    · exact Or.inl hz
    · exact Or.inr ⟨fun hm => hz (hsub hm), hwind z hz⟩
  have h_agree : ∀ z ∈ U ∩ V, h₁ z = h₂ z := by
    rintro z ⟨hzU, hz_nt, hzw⟩
    dsimp only [h₁, h₂]
    have hcongr : polyIntegral (dslope f z) γ =
        polyIntegral (fun w => f w / (w - z) - f z * (w - z)⁻¹) γ := by
      refine polyIntegral_congr fun w hw => ?_
      have hne : w ≠ z := fun heq => hz_nt (heq ▸ hw)
      rw [dslope_of_ne _ hne, slope_def_field]
      have hsub_ne : w - z ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub_ne]
    rw [hcongr]
    have hcont_f : ContinuousOn f (polyTrace γ) := hf.continuousOn.mono hsub
    have hcont_inv : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (polyTrace γ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
        change w - z = 0 at h0; exact hz_nt (sub_eq_zero.mp h0 ▸ hw)
    have hcont_div : ContinuousOn (fun w : ℂ => f w / (w - z)) (polyTrace γ) :=
      hcont_f.div (continuousOn_id.sub continuousOn_const) fun w hw h0 => by
        change w - z = 0 at h0; exact hz_nt (sub_eq_zero.mp h0 ▸ hw)
    have hcont_mul : ContinuousOn (fun w : ℂ => f z * (w - z)⁻¹) (polyTrace γ) :=
      continuousOn_const.mul hcont_inv
    rw [polyIntegral_sub hcont_div hcont_mul, polyIntegral_const_mul]
    have hpoly0 : polyIntegral (fun w => (w - z)⁻¹) γ = 0 := by
      unfold windNum at hzw
      have h2pi : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
      exact (mul_eq_zero.mp hzw).resolve_left h2pi
    rw [hpoly0, mul_zero, sub_zero]
  classical
  let h : ℂ → ℂ := fun z => if z ∈ U then h₁ z else h₂ z
  have hh_U : ∀ z ∈ U, h z = h₁ z := fun z hz => by simp only [h, hz, ↓reduceIte]
  have hh_V : ∀ z ∈ V, h z = h₂ z := fun z hz => by
    dsimp only [h]; split_ifs with hzU
    · exact h_agree z ⟨hzU, hz⟩
    · rfl
  -- Differentiability of `h₁` on `U` and `h₂` on `V`
  have hh₁_diff : ∀ z ∈ U, DifferentiableAt ℂ h₁ z := by
    intro z hz
    have hgen : ∀ l : List ℂ, polyTrace l ⊆ U → DifferentiableAt ℂ (fun x => polyIntegral (dslope f x) l) z := by
      intro l
      induction l with
      | nil => intro _; simp only [polyIntegral]; exact differentiableAt_const 0
      | cons a rest ih =>
        cases rest with
        | nil => intro _; simp only [polyIntegral]; exact differentiableAt_const 0
        | cons b tail =>
          intro hsub_l
          simp only [polyTrace, Set.union_subset_iff] at hsub_l
          exact (differentiableAt_segIntegral_dslope hU hf hsub_l.1 hz).add (ih hsub_l.2)
    exact hgen γ hsub
  have hh₂_diff : ∀ z ∈ V, DifferentiableAt ℂ h₂ z := by
    intro z hz
    have hgen : ∀ l : List ℂ, polyTrace l ⊆ U → z ∉ polyTrace l →
        DifferentiableAt ℂ (fun x => polyIntegral (fun w => f w / (w - x)) l) z := by
      intro l
      induction l with
      | nil => intro _ _; simp only [polyIntegral]; exact differentiableAt_const 0
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _; simp only [polyIntegral]; exact differentiableAt_const 0
        | cons b tail =>
          intro hsub_l hnt
          simp only [polyTrace, Set.union_subset_iff, Set.mem_union, not_or] at hsub_l hnt
          exact (differentiableAt_segIntegral_cauchy (hf.continuousOn.mono hsub_l.1) hnt.1).add
            (ih hsub_l.2 hnt.2)
    exact hgen γ hsub hz.1
  -- `h` is entire!
  have hh_entire : Differentiable ℂ h := by
    intro z
    by_cases hzU : z ∈ U
    · exact (hh₁_diff z hzU).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hzU) hh_U)
    · have hzV : z ∈ V := ⟨fun hm => hzU (hsub hm), hwind z hzU⟩
      exact (hh₂_diff z hzV).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV_open.mem_nhds hzV) hh_V)
  -- `h(z) → 0` as `‖z‖ → ∞`
  obtain ⟨R, hR, hbd_R⟩ := exists_radius_polyTrace γ
  obtain ⟨M, hM⟩ := (isCompact_polyTrace γ).exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  set M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hlarge_V : ∃ R₁ : ℝ, R + 1 ≤ R₁ ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → z ∈ V := by
    obtain ⟨Rw, hRw, hwn⟩ := norm_windNum_le_of_large γ
    refine ⟨max (R + 1) (Rw + polyLength γ / Real.pi + 1), le_max_left _ _, fun z hz => ?_⟩
    have hzR : R + 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hnt : z ∉ polyTrace γ := fun hm => by linarith [hbd_R z hm]
    refine ⟨hnt, ?_⟩
    have hzRw : Rw < ‖z‖ := by
      have : Rw + polyLength γ / Real.pi + 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hnn : 0 ≤ polyLength γ / Real.pi := div_nonneg (polyLength_nonneg γ) Real.pi_pos.le
      linarith
    have hlt : ‖windNum γ z‖ < 1 / 2 := by
      have h1 := hwn z hzRw
      have h2 : polyLength γ / Real.pi < ‖z‖ - Rw := by
        have := (le_max_right (R + 1) (Rw + polyLength γ / Real.pi + 1)).trans hz
        linarith
      have h3 : polyLength γ / (2 * Real.pi * (‖z‖ - Rw)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have h4 := (div_lt_iff₀ Real.pi_pos).mp h2
        linarith
      exact h1.trans_lt h3
    obtain ⟨n, hn⟩ := windNum_isInt hclosed hnt
    have hn0 : n = 0 := by
      by_contra hne
      rw [hn, Complex.norm_intCast] at hlt
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
      linarith
    rw [hn, hn0, Int.cast_zero]
  obtain ⟨R₁, hR₁_ge, hV_of_large⟩ := hlarge_V
  have hh_decay : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖h z‖ ≤ M' * polyLength γ / (‖z‖ - R) := by
    intro z hz
    rw [hh_V z (hV_of_large z hz)]
    dsimp only [h₂]
    have hzR_pos : 0 < ‖z‖ - R := by linarith
    have hle := norm_polyIntegral_le (div_nonneg hM'_nn hzR_pos.le) fun w hw => by
      rw [norm_div]
      have htri : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z w
      have hlb : ‖z‖ - R ≤ ‖w - z‖ := by linarith [hbd_R w hw]
      exact (div_le_div_of_nonneg_right ((hM w hw).trans (le_max_left M 0)) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left hM'_nn hzR_pos hlb)
    linarith [show M' / (‖z‖ - R) * polyLength γ = M' * polyLength γ / (‖z‖ - R) by ring]
  -- `h` is bounded on `ℂ`, hence constant by Liouville, hence `0`!
  have hh_bdd : Bornology.IsBounded (Set.range h) := by
    obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      hh_entire.continuous.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max C₀ (M' * polyLength γ), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ R₁
    · exact (hC₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
    · push Not at hz
      have h1 := hh_decay z hz.le
      have h2 : 1 ≤ ‖z‖ - R := by linarith
      have h3 : M' * polyLength γ / (‖z‖ - R) ≤ M' * polyLength γ :=
        div_le_self (mul_nonneg hM'_nn (polyLength_nonneg γ)) h2
      exact (h1.trans h3).trans (le_max_right _ _)
  have hh_zero : ∀ z : ℂ, h z = 0 := by
    intro z
    by_contra hne
    have hpos : 0 < ‖h z‖ := norm_pos_iff.mpr hne
    set t : ℝ := max R₁ (R + M' * polyLength γ / ‖h z‖ + 1)
    have htR : 0 < t - R := by linarith [le_max_left R₁ (R + M' * polyLength γ / ‖h z‖ + 1)]
    have ht_ge : R₁ ≤ ‖(t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_left R₁ (R + M' * polyLength γ / ‖h z‖ + 1)])]
      exact le_max_left _ _
    have heq := hh_entire.apply_eq_apply_of_bounded hh_bdd z (t : ℂ)
    have hle := hh_decay (t : ℂ) ht_ge
    rw [← heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [le_max_left R₁ (R + M' * polyLength γ / ‖h z‖ + 1)])] at hle
    have hgt : R + M' * polyLength γ / ‖h z‖ < t := by
      linarith [le_max_right R₁ (R + M' * polyLength γ / ‖h z‖ + 1)]
    have hlt2 : M' * polyLength γ / (t - R) < ‖h z‖ := by
      rw [div_lt_iff₀ htR]
      have := (div_lt_iff₀ hpos).mp (by linarith : M' * polyLength γ / ‖h z‖ < t - R)
      linarith
    linarith
  -- Deduce `polyIntegral f γ = 0` from `0 = (-z) * h₂ z = polyIntegral f γ - polyIntegral (w ↦ w f(w) / (w - z)) γ`
  by_contra hne
  have hpos : 0 < ‖polyIntegral f γ‖ := norm_pos_iff.mpr hne
  set t : ℝ := max R₁ (R + R * M' * polyLength γ / ‖polyIntegral f γ‖ + 1)
  have htR : 0 < t - R := by linarith [le_max_left R₁ (R + R * M' * polyLength γ / ‖polyIntegral f γ‖ + 1)]
  have ht_pos : 0 < t := by linarith
  have ht_ge : R₁ ≤ ‖(t : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact le_max_left _ _
  have h2z : h₂ (t : ℂ) = 0 := by
    rw [← hh_V (t : ℂ) (hV_of_large (t : ℂ) ht_ge), hh_zero (t : ℂ)]
  have hnt : (t : ℂ) ∉ polyTrace γ := (hV_of_large (t : ℂ) ht_ge).1
  have hcont_f : ContinuousOn f (polyTrace γ) := hf.continuousOn.mono hsub
  have hcont_wf : ContinuousOn (fun w : ℂ => w * f w / (w - (t : ℂ))) (polyTrace γ) :=
    (continuousOn_id.mul hcont_f).div (continuousOn_id.sub continuousOn_const)
      fun w hw h0 => by change w - (t : ℂ) = 0 at h0; exact hnt (sub_eq_zero.mp h0 ▸ hw)
  have hsplit : (-(t : ℂ)) * h₂ (t : ℂ) =
      polyIntegral f γ - polyIntegral (fun w => w * f w / (w - (t : ℂ))) γ := by
    dsimp only [h₂]
    rw [← polyIntegral_const_mul, ← polyIntegral_sub hcont_f hcont_wf]
    refine polyIntegral_congr fun w hw => ?_
    have hsub_ne : w - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq => hnt (heq ▸ hw))
    field_simp [hsub_ne]; ring
  rw [h2z, mul_zero] at hsplit
  have hpi_eq : polyIntegral f γ = polyIntegral (fun w => w * f w / (w - (t : ℂ))) γ :=
    (sub_eq_zero.mp hsplit.symm)
  have hle : ‖polyIntegral f γ‖ ≤ R * M' * polyLength γ / (t - R) := by
    rw [hpi_eq]
    have h1 := norm_polyIntegral_le (f := fun w => w * f w / (w - (t : ℂ)))
      (div_nonneg (mul_nonneg hR.le hM'_nn) htR.le) fun w hw => by
      rw [norm_div, norm_mul]
      have htri : ‖(t : ℂ)‖ - ‖w‖ ≤ ‖w - (t : ℂ)‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
      have hlb : t - R ≤ ‖w - (t : ℂ)‖ := by linarith [hbd_R w hw]
      have hnum : ‖w‖ * ‖f w‖ ≤ R * M' :=
        mul_le_mul (hbd_R w hw) ((hM w hw).trans (le_max_left M 0)) (norm_nonneg _) hR.le
      exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hR.le hM'_nn) htR hlb)
    linarith [show R * M' / (t - R) * polyLength γ = R * M' * polyLength γ / (t - R) by ring]
  have hgt : R + R * M' * polyLength γ / ‖polyIntegral f γ‖ < t := by
    linarith [le_max_right R₁ (R + R * M' * polyLength γ / ‖polyIntegral f γ‖ + 1)]
  have hlt2 : R * M' * polyLength γ / (t - R) < ‖polyIntegral f γ‖ := by
    rw [div_lt_iff₀ htR]
    have := (div_lt_iff₀ hpos).mp (by linarith : R * M' * polyLength γ / ‖polyIntegral f γ‖ < t - R)
    linarith
  linarith

/-! ### 4. Polygonal connectedness, holomorphic primitives, logs, and square roots -/

/-- Any open connected set `U ⊆ ℂ` is polygonally connected. -/
lemma exists_poly_in_open_connected {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {x₀ z : ℂ} (hx₀ : x₀ ∈ U) (hz : z ∈ U) :
    ∃ γ : List ℂ, γ.head? = some x₀ ∧ γ.getLast? = some z ∧ polyTrace γ ⊆ U := by
  let P : Set ℂ := {w ∈ U | ∃ γ : List ℂ, γ.head? = some x₀ ∧ γ.getLast? = some w ∧ polyTrace γ ⊆ U}
  have hP_open : IsOpen P := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwU, γ, hhead, hlast, hsub⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
    refine ⟨r, hr, fun y hy => ⟨hball hy, ?_⟩⟩
    cases hγ : γ.reverse with
    | nil =>
      have : γ = [] := List.reverse_eq_nil_iff.mp hγ
      simp [this] at hhead
    | cons u rev_tail =>
      have hlast_eq : γ = rev_tail.reverse ++ [u] := by
        have := congrArg List.reverse hγ; simpa using this
      have huw : u = w := by
        rw [hlast_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        simpa using hlast
      subst huw
      refine ⟨rev_tail.reverse ++ u :: [y], ?_, ?_, ?_⟩
      · cases hr_eq : rev_tail.reverse with
        | nil =>
          rw [hr_eq, List.nil_append] at hlast_eq
          rw [hlast_eq] at hhead
          simpa using hhead
        | cons a as =>
          rw [hr_eq] at hlast_eq
          rw [hlast_eq] at hhead
          simpa using hhead
      · simp
      · rw [polyTrace_append_cons, ← hlast_eq]
        refine Set.union_subset hsub ?_
        simp only [polyTrace, Set.union_empty]
        exact (segTrace_subset_ball (Metric.mem_ball_self hr) hy).trans hball
  have hQ_open : IsOpen (U \ P) := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwU, hwP⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
    refine ⟨r, hr, fun y hy => ⟨hball hy, fun hyP => hwP ⟨hwU, ?_⟩⟩⟩
    rcases hyP with ⟨_, γ, hhead, hlast, hsub⟩
    cases hγ : γ.reverse with
    | nil =>
      have : γ = [] := List.reverse_eq_nil_iff.mp hγ
      simp [this] at hhead
    | cons u rev_tail =>
      have hlast_eq : γ = rev_tail.reverse ++ [u] := by
        have := congrArg List.reverse hγ; simpa using this
      have huy : u = y := by
        rw [hlast_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        simpa using hlast
      subst huy
      refine ⟨rev_tail.reverse ++ u :: [w], ?_, ?_, ?_⟩
      · cases hr_eq : rev_tail.reverse with
        | nil =>
          rw [hr_eq, List.nil_append] at hlast_eq
          rw [hlast_eq] at hhead
          simpa using hhead
        | cons a as =>
          rw [hr_eq] at hlast_eq
          rw [hlast_eq] at hhead
          simpa using hhead
      · simp
      · rw [polyTrace_append_cons, ← hlast_eq]
        refine Set.union_subset hsub ?_
        simp only [polyTrace, Set.union_empty]
        exact (segTrace_subset_ball hy (Metric.mem_ball_self hr)).trans hball
  have hx₀P : x₀ ∈ P := ⟨hx₀, [x₀], rfl, rfl, by simp [polyTrace]⟩
  have hU_sub_P : U ⊆ P := by
    by_contra hnot
    rcases Set.not_subset.mp hnot with ⟨w, hwU, hwP⟩
    rcases hU_conn.isPreconnected P (U \ P) hP_open hQ_open
      (fun u hu => by by_cases h : u ∈ P; exact Or.inl h; exact Or.inr ⟨hu, h⟩)
      ⟨x₀, hx₀, hx₀P⟩ ⟨w, hwU, hwU, hwP⟩ with ⟨u, _, huP, _, hnotP⟩
    exact hnotP huP
  exact (hU_sub_P hz).2

/-- Every holomorphic function on an open connected domain `U ⊆ ℂ` whose complement has only
unbounded components admits a holomorphic primitive on `U`. -/
theorem exists_holo_primitive {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  classical
  let pick : ℂ → List ℂ := fun z =>
    if hz : z ∈ U then (exists_poly_in_open_connected hU_open hU_conn hx₀ hz).choose else [x₀]
  have hpick_spec : ∀ z ∈ U, (pick z).head? = some x₀ ∧ (pick z).getLast? = some z ∧ polyTrace (pick z) ⊆ U := by
    intro z hz
    simpa [pick, hz] using (exists_poly_in_open_connected hU_open hU_conn hx₀ hz).choose_spec
  let F : ℂ → ℂ := fun z => polyIntegral f (pick z)
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
  -- For any `w ∈ ball z r`, `F w - F z = segIntegral f z w`
  have hdiff_eq : ∀ w ∈ Metric.ball z r, F w - F z = segIntegral f z w := by
    intro w hw
    have hwU : w ∈ U := hball hw
    have hpz := hpick_spec z hz
    have hpw := hpick_spec w hwU
    -- Form closed polygon `pick z` (x₀ → z), followed by `[z, w]`, followed by `(pick w).reverse` (w → x₀)
    cases hrev_z : (pick z).reverse with
    | nil =>
      have : pick z = [] := List.reverse_eq_nil_iff.mp hrev_z
      simp [this] at hpz
    | cons uz tz =>
      have hzp_eq : pick z = tz.reverse ++ [uz] := by
        have := congrArg List.reverse hrev_z; simpa using this
      have huz : uz = z := by
        have h := hpz.2.1
        rw [hzp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
        simpa using h
      rw [huz] at hzp_eq hrev_z
      cases hpw_rev : (pick w).reverse with
      | nil =>
        have : pick w = [] := List.reverse_eq_nil_iff.mp hpw_rev
        simp [this] at hpw
      | cons uw tw =>
        have hwp_eq : pick w = tw.reverse ++ [uw] := by
          have := congrArg List.reverse hpw_rev; simpa using this
        have huw : uw = w := by
          have h := hpw.2.1
          rw [hwp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
          simpa using h
        rw [huw] at hwp_eq hpw_rev
        let loop : List ℂ := tz.reverse ++ z :: (w :: tw)
        have hloop_head : loop.head? = some x₀ := by
          dsimp only [loop]
          cases htz : tz.reverse with
          | nil =>
            rw [htz, List.nil_append] at hzp_eq
            have h := hpz.1; rw [hzp_eq] at h; simpa using h
          | cons a as =>
            rw [htz] at hzp_eq
            have h := hpz.1; rw [hzp_eq] at h; simpa using h
        have hloop_last : loop.getLast? = some x₀ := by
          dsimp only [loop]
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          have htw_last : (w :: tw).getLast? = some x₀ := by
            have h : (pick w).reverse.getLast? = (pick w).head? := List.getLast?_reverse
            rw [hpw_rev, hpw.1] at h
            exact h
          simpa [List.getLast?_cons_cons] using htw_last
        have hloop_trace : polyTrace loop ⊆ U := by
          dsimp only [loop]
          rw [polyTrace_append_cons, ← hzp_eq]
          refine Set.union_subset hpz.2.2 ?_
          simp only [polyTrace]
          refine Set.union_subset ((segTrace_subset_ball (Metric.mem_ball_self hr) hw).trans hball) ?_
          rw [← hpw_rev, polyTrace_reverse]
          exact hpw.2.2
        have hzero := polyIntegral_eq_zero_of_windNum_zero hU_open hf
          ⟨x₀, hloop_head, hloop_last⟩ hloop_trace
          (windNum_eq_zero_of_unbounded_compl hunb ⟨x₀, hloop_head, hloop_last⟩ hloop_trace)
        have hcalc : polyIntegral f loop = F z + segIntegral f z w - F w := by
          dsimp only [loop, F]
          rw [polyIntegral_append_cons, ← hzp_eq]
          simp only [polyIntegral]
          rw [← hpw_rev, polyIntegral_reverse]
          ring
        linear_combination hcalc - hzero
  -- Check `HasDerivAt F (f z) z` from `F w - F z = segIntegral f z w`
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf_cont := (hf.continuousOn.continuousAt (hU_open.mem_nhds hz))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨min r δ, lt_min hr hδ, fun t ht ht0 => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
  simp only [dist_zero_right] at ht
  have htr : ‖t‖ < r := ht.trans_le (min_le_left r δ)
  have htδ : ‖t‖ < δ := ht.trans_le (min_le_right r δ)
  have hmem : z + t ∈ Metric.ball z r := by simpa [Metric.mem_ball, dist_eq_norm] using htr
  rw [hdiff_eq (z + t) hmem]
  have hseg_const : segIntegral (fun _ => f z) z (z + t) = f z * t := by
    unfold segIntegral
    simp only [add_sub_cancel_left, intervalIntegral.integral_const, sub_zero, one_smul]
  have hsub_seg : segIntegral f z (z + t) - f z * t = segIntegral (fun w => f w - f z) z (z + t) := by
    rw [← hseg_const, ← segIntegral_sub (hf.continuousOn.mono ((segTrace_subset_ball (Metric.mem_ball_self hr) hmem).trans hball))
      continuousOn_const]
  have hbd : ‖segIntegral (fun w => f w - f z) z (z + t)‖ ≤ (ε / 2) * ‖t‖ := by
    have h1 := norm_segIntegral_le (half_pos hε).le (a := z) (b := z + t)
      (f := fun w => f w - f z) fun w ⟨s, hs, hsw⟩ => by
        rw [← hsw]
        have hdist_s : dist (segPath z (z + t) s) z < δ := by
          rw [dist_eq_norm, segPath, add_sub_cancel_left, add_sub_cancel_left, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          calc s * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg t)
            _ = ‖t‖ := one_mul _
            _ < δ := htδ
        have := hδ_spec hdist_s
        rw [dist_eq_norm] at this
        exact this.le
    simpa [add_sub_cancel_left] using h1
  rw [dist_eq_norm, smul_eq_mul]
  have hrew : t⁻¹ * segIntegral f z (z + t) - f z = t⁻¹ * (segIntegral f z (z + t) - f z * t) := by
    field_simp [ht0]
  rw [hrew, hsub_seg, norm_mul, norm_inv]
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  calc ‖t‖⁻¹ * ‖segIntegral (fun w => f w - f z) z (z + t)‖
      ≤ ‖t‖⁻¹ * ((ε / 2) * ‖t‖) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht_pos.le)
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-- Every nonvanishing holomorphic function on an open connected domain `U ⊆ ℂ` whose complement
has only unbounded components admits a holomorphic logarithm on `U`. -/
theorem exists_holo_log {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf_ne : ∀ z ∈ U, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, Complex.exp (L z) = f z := by
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) U :=
    (hf.deriv hU_open).div hf hf_ne
  obtain ⟨L₀, hL₀⟩ := exists_holo_primitive hU_open hU_conn hunb hquot
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  let g : ℂ → ℂ := fun z => f z * Complex.exp (-L₀ z)
  have hg_deriv : ∀ z ∈ U, HasDerivAt g 0 z := by
    intro z hz
    have hd_f : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hd_e : HasDerivAt (fun w => Complex.exp (-L₀ w))
        (Complex.exp (-L₀ z) * -(deriv f z / f z)) z := (hL₀ z hz).neg.cexp
    have hprod := hd_f.mul hd_e
    have hzero : deriv f z * Complex.exp (-L₀ z) +
        f z * (Complex.exp (-L₀ z) * -(deriv f z / f z)) = 0 := by
      have hne := hf_ne z hz
      field_simp [hne]; ring
    rwa [hzero] at hprod
  -- `g` has derivative `0` on open connected `U`, hence `g` is constant on `U`!
  have hg_const : ∀ z ∈ U, g z = g x₀ := by
    intro z hz
    obtain ⟨γ, hhead, hlast, hsub⟩ := exists_poly_in_open_connected hU_open hU_conn hx₀ hz
    have hseg_eq : ∀ a b, segTrace a b ⊆ U → g b = g a := by
      intro a b hab
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => g (segPath a b t)) (f' := fun _ => (0 : ℂ)) (a := (0 : ℝ)) (b := 1)
        (fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht
          simpa [Function.comp_def] using (hg_deriv _ (hab ⟨t, ht, rfl⟩)).scomp t (hasDerivAt_segPath a b t))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, segPath_zero, segPath_one] at h0
      exact sub_eq_zero.mp h0.symm
    have hwalk : ∀ l : List ℂ, ∀ u v : ℂ, l.head? = some u → l.getLast? = some v → polyTrace l ⊆ U → g v = g u := by
      intro l
      induction l with
      | nil => intro u v hu; simp at hu
      | cons a rest ih =>
        intro u v hu hv hsub_l
        simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hv; subst hv; rfl
        | cons b tail =>
          simp only [polyTrace, Set.union_subset_iff] at hsub_l
          have hv' : (b :: tail).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
          exact (ih b v rfl hv' hsub_l.2).trans (hseg_eq a b hsub_l.1)
    exact hwalk γ x₀ z hhead hlast hsub
  let c : ℂ := Complex.log (f x₀) - L₀ x₀
  let L : ℂ → ℂ := fun z => L₀ z + c
  refine ⟨L, fun z hz => ((hL₀ z hz).add_const c).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hgz := hg_const z hz
  dsimp only [g] at hgz
  have hexp_L : Complex.exp (L z) = Complex.exp (L₀ z) * (f x₀ * Complex.exp (-L₀ x₀)) := by
    dsimp only [L, c]
    rw [show L₀ z + (Complex.log (f x₀) - L₀ x₀) = L₀ z + Complex.log (f x₀) + (-L₀ x₀) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_log (hf_ne x₀ hx₀)]
    ring
  rw [hexp_L, ← hgz]
  rw [← mul_assoc, mul_comm (Complex.exp (L₀ z)) (f z), mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- Every nonvanishing holomorphic function on an open connected domain `U ⊆ ℂ` whose complement
has only unbounded components admits a holomorphic square root on `U`. -/
theorem exists_holo_sqrt {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hunb : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf_ne : ∀ z ∈ U, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
  obtain ⟨L, hL_diff, hL_exp⟩ := exists_holo_log hU_open hU_conn hunb hf hf_ne
  refine ⟨fun z => Complex.exp (L z / 2), fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hL_diff z hz).div_const 2).cexp
  · rw [sq, ← Complex.exp_add, add_halves, hL_exp z hz]

end

end Conjectures.BrownianBuriedPoints.LandingCauchyHomology
