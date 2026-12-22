import Mathlib

namespace Conjectures.Bsd.ClosureBsdConesCellIntegralLeAux

private lemma exists_corner {m y : ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : Continuous g) (hy : y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ × ℝ × ℝ) (t : ℝ),
      0 < t ∧
      c ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m ∧
      ∀ z ∈ Metric.ball y t, (0 : ℝ × ℝ × ℝ) ≤ z → c ≤ z ∧ g z ≤ g c + ε := by
  have hcont : ContinuousAt g y := hg.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (half_pos hε)
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  let c : ℝ × ℝ × ℝ := (max 0 (y.1 - t), max 0 (y.2.1 - t), max 0 (y.2.2 - t))
  refine ⟨c, t, ht, ?_, ?_⟩
  · rcases hy with ⟨hy0, hym⟩
    rcases hy0 with ⟨hy01, hy02, hy03⟩
    rcases hym with ⟨hym1, hym2, hym3⟩
    refine ⟨⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩, ?_⟩
    exact ⟨max_le (le_trans hy01 hym1) (by linarith),
      max_le (le_trans hy02 hym2) (by linarith),
      max_le (le_trans hy03 hym3) (by linarith)⟩
  · have hdist_cy : dist c y < δ := by
      have hy01 : (0 : ℝ) ≤ y.1 := hy.1.1
      have hy02 : (0 : ℝ) ≤ y.2.1 := hy.1.2.1
      have hy03 : (0 : ℝ) ≤ y.2.2 := hy.1.2.2
      have h1 : dist c.1 y.1 < δ := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [c, t]
        constructor <;> linarith [le_max_right (0 : ℝ) (y.1 - δ / 2), max_le hy01 (show y.1 - δ / 2 ≤ y.1 by linarith)]
      have h2 : dist c.2.1 y.2.1 < δ := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [c, t]
        constructor <;> linarith [le_max_right (0 : ℝ) (y.2.1 - δ / 2), max_le hy02 (show y.2.1 - δ / 2 ≤ y.2.1 by linarith)]
      have h3 : dist c.2.2 y.2.2 < δ := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [c, t]
        constructor <;> linarith [le_max_right (0 : ℝ) (y.2.2 - δ / 2), max_le hy03 (show y.2.2 - δ / 2 ≤ y.2.2 by linarith)]
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      exact ⟨h1, h2, h3⟩
    have hgc : dist (g c) (g y) < ε / 2 := hball hdist_cy
    intro z hz hz0
    have hdz : dist z y < t := Metric.mem_ball.mp hz
    have hdz_coords : dist z.1 y.1 < t ∧ dist z.2.1 y.2.1 < t ∧ dist z.2.2 y.2.2 < t := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdz
      exact hdz
    rcases hz0 with ⟨hz01, hz02, hz03⟩
    have hcz : c ≤ z := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := (abs_lt.mp (Real.dist_eq z.1 y.1 ▸ hdz_coords.1)).1
        exact max_le hz01 (by linarith)
      · have h2 := (abs_lt.mp (Real.dist_eq z.2.1 y.2.1 ▸ hdz_coords.2.1)).1
        exact max_le hz02 (by linarith)
      · have h3 := (abs_lt.mp (Real.dist_eq z.2.2 y.2.2 ▸ hdz_coords.2.2)).1
        exact max_le hz03 (by linarith)
    have hgz : dist (g z) (g y) < ε / 2 := hball (lt_trans hdz (by dsimp only [t]; linarith))
    have hgc_abs : |g c - g y| < ε / 2 := by rwa [Real.dist_eq] at hgc
    have hgz_abs : |g z - g y| < ε / 2 := by rwa [Real.dist_eq] at hgz
    have hle : g z ≤ g c + ε := by
      linarith [(abs_lt.mp hgc_abs).1, (abs_lt.mp hgz_abs).2]
    exact ⟨hcz, hle⟩

private lemma patch_list {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {s : Set X} {f : X → ℝ × ℝ × ℝ} (hf : Measurable f)
    {m : ℝ × ℝ × ℝ} (h : ∀ x, f x ∈ Set.Icc 0 m)
    {g : ℝ × ℝ × ℝ → ℝ} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hi : MeasureTheory.IntegrableOn w s μ)
    (hi_wg : MeasureTheory.IntegrableOn (fun x => w x * g (f x)) s μ)
    {v : Set X → ℝ} (emp : 0 ≤ v ∅)
    (add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → v s + v t ≤ v (s ∪ t))
    (rect : ∀ u, MeasurableSet u → u ⊆ s → ∀ c ∈ Set.Icc 0 m,
      (∀ x ∈ u, c ≤ f x) → (∫ x in u, w x ∂μ) * g c ≤ v u)
    {ε : ℝ}
    (ys : List (ℝ × ℝ × ℝ))
    (c : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (t : (ℝ × ℝ × ℝ) → ℝ)
    (hc : ∀ y ∈ ys, c y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m ∧
      ∀ z ∈ Metric.ball y (t y), (0 : ℝ × ℝ × ℝ) ≤ z → c y ≤ z ∧ g z ≤ g (c y) + ε) :
    ∀ u : Set X, MeasurableSet u → u ⊆ s →
      (∀ x ∈ u, ∃ y ∈ ys, f x ∈ Metric.ball y (t y)) →
      ∫ x in u, w x * g (f x) ∂μ ≤ v u + (∫ x in u, w x ∂μ) * ε := by
  induction ys with
  | nil =>
    intro u _ _ hcov
    have hu_empty : u = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rcases hcov x hx with ⟨y, hy, _⟩
      simp at hy
    subst hu_empty
    simp [emp]
  | cons y ys ih =>
    intro u hu hus hcov
    have hy_prop := hc y (List.mem_cons_self ..)
    have hys_prop : ∀ y' ∈ ys, c y' ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m ∧
        ∀ z ∈ Metric.ball y' (t y'), (0 : ℝ × ℝ × ℝ) ≤ z → c y' ≤ z ∧ g z ≤ g (c y') + ε :=
      fun y' hy' => hc y' (List.mem_cons_of_mem y hy')
    let A : Set X := f ⁻¹' Metric.ball y (t y)
    have hA : MeasurableSet A := hf Metric.isOpen_ball.measurableSet
    let u₁ : Set X := u ∩ A
    let u₂ : Set X := u \ A
    have hu₁ : MeasurableSet u₁ := hu.inter hA
    have hu₂ : MeasurableSet u₂ := hu.diff hA
    have hu₁s : u₁ ⊆ s := Set.inter_subset_left.trans hus
    have hu₂s : u₂ ⊆ s := Set.sdiff_subset.trans hus
    have hdisj : Disjoint u₁ u₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ => hx₂.2 hx₁.2
    have hunion : u₁ ∪ u₂ = u := Set.inter_union_sdiff u A
    have h1 : ∫ x in u₁, w x * g (f x) ∂μ ≤ v u₁ + (∫ x in u₁, w x ∂μ) * ε := by
      have hpw : ∀ x ∈ u₁, w x * g (f x) ≤ w x * g (c y) + w x * ε := by
        intro x hx
        have hfx_ball : f x ∈ Metric.ball y (t y) := hx.2
        have hgz := (hy_prop.2 (f x) hfx_ball (h x).1).2
        have hmul := mul_le_mul_of_nonneg_left hgz (hw x)
        linarith
      have hcf : ∀ x ∈ u₁, c y ≤ f x := by
        intro x hx
        exact (hy_prop.2 (f x) hx.2 (h x).1).1
      have hi1 : MeasureTheory.IntegrableOn w u₁ μ := hi.mono_set hu₁s
      have hi_wg1 : MeasureTheory.IntegrableOn (fun x => w x * g (f x)) u₁ μ := hi_wg.mono_set hu₁s
      have hi_rhs : MeasureTheory.IntegrableOn (fun x => w x * g (c y) + w x * ε) u₁ μ :=
        (hi1.mul_const (g (c y))).add (hi1.mul_const ε)
      have hmono := MeasureTheory.setIntegral_mono_on hi_wg1 hi_rhs hu₁ hpw
      have hrhs_eq :
          (∫ x in u₁, (w x * g (c y) + w x * ε) ∂μ) =
            (∫ x in u₁, w x ∂μ) * g (c y) + (∫ x in u₁, w x ∂μ) * ε := by
        rw [MeasureTheory.integral_add (hi1.mul_const (g (c y))) (hi1.mul_const ε),
          MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
      have hrect := rect u₁ hu₁ hu₁s (c y) hy_prop.1 hcf
      linarith
    have h2 : ∫ x in u₂, w x * g (f x) ∂μ ≤ v u₂ + (∫ x in u₂, w x ∂μ) * ε := by
      refine ih hys_prop u₂ hu₂ hu₂s ?_
      intro x hx
      rcases hcov x hx.1 with ⟨y', hy', hfx⟩
      rcases List.mem_cons.mp hy' with rfl | hy'ys
      · exact (hx.2 hfx).elim
      · exact ⟨y', hy'ys, hfx⟩
    have hint_wg :
        (∫ x in u, w x * g (f x) ∂μ) =
          (∫ x in u₁, w x * g (f x) ∂μ) + ∫ x in u₂, w x * g (f x) ∂μ := by
      rw [← hunion]
      exact MeasureTheory.setIntegral_union hdisj hu₂ (hi_wg.mono_set hu₁s) (hi_wg.mono_set hu₂s)
    have hint_w :
        (∫ x in u, w x ∂μ) = (∫ x in u₁, w x ∂μ) + ∫ x in u₂, w x ∂μ := by
      rw [← hunion]
      exact MeasureTheory.setIntegral_union hdisj hu₂ (hi.mono_set hu₁s) (hi.mono_set hu₂s)
    have hv_add : v u₁ + v u₂ ≤ v u := by
      rw [← hunion]
      exact add u₁ u₂ hu₁ hu₂ hdisj
    rw [hint_wg, hint_w, add_mul]
    linarith

end Conjectures.Bsd.ClosureBsdConesCellIntegralLeAux

open Conjectures.Bsd.ClosureBsdConesCellIntegralLeAux in
theorem Conjectures.Bsd.ClosureBsdConesCellIntegralLe : (by classical exact ∀ {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} {s : Set X} (hs : MeasurableSet s) {f : X → ℝ × ℝ × ℝ} (hf : Measurable f) {m : ℝ × ℝ × ℝ} (h : ∀ x, f x ∈ Set.Icc 0 m) {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hi : MeasureTheory.IntegrableOn w s μ) {v : Set X → ℝ} (emp : 0 ≤ v ∅) (add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → v s + v t ≤ v (s ∪ t)) (rect : ∀ u, MeasurableSet u → u ⊆ s → ∀ c ∈ Set.Icc 0 m, (∀ x ∈ u, c ≤ f x) → (∫ x in u, w x ∂μ) * g c ≤ v u), ∫ x in s, w x * g (f x) ∂μ ≤ v s) := by
  classical
  intro X _ μ s hs f hf m h g hg w hw hi v emp add rect
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn : ContinuousOn g (Set.Icc (0 : ℝ × ℝ × ℝ) m))
  have hi_wg : MeasureTheory.IntegrableOn (fun x => w x * g (f x)) s μ := by
    have hmul : MeasureTheory.IntegrableOn (fun x => g (f x) * w x) s μ :=
      hi.bdd_mul (hg.measurable.comp hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hM (f x) (h x))
    simpa [mul_comm] using hmul
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ x in s, w x * g (f x) ∂μ ≤ v s + (∫ x in s, w x ∂μ) * ε := by
    intro ε hε
    have hex : ∀ y : ℝ × ℝ × ℝ, ∃ ct : (ℝ × ℝ × ℝ) × ℝ,
        y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m →
          0 < ct.2 ∧ ct.1 ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m ∧
            ∀ z ∈ Metric.ball y ct.2, (0 : ℝ × ℝ × ℝ) ≤ z → ct.1 ≤ z ∧ g z ≤ g ct.1 + ε := by
      intro y
      by_cases hy : y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m
      · obtain ⟨c, t, ht, hc, hprop⟩ := exists_corner hg hy hε
        exact ⟨(c, t), fun _ => ⟨ht, hc, hprop⟩⟩
      · exact ⟨(0, 1), fun h' => (hy h').elim⟩
    choose ct hct using hex
    let c : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun y => (ct y).1
    let t : (ℝ × ℝ × ℝ) → ℝ := fun y => (ct y).2
    have hcov_box : Set.Icc (0 : ℝ × ℝ × ℝ) m ⊆ ⋃ y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m, Metric.ball y (t y) := by
      intro y hy
      exact Set.mem_biUnion hy (Metric.mem_ball_self (hct y hy).1)
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball) hcov_box
    refine patch_list hf h hw hi hi_wg emp add rect hF_fin.toFinset.toList c t ?_ s hs
      (Set.Subset.refl s) ?_
    · intro y hy
      have hyF : y ∈ F := hF_fin.mem_toFinset.mp (Finset.mem_toList.mp hy)
      have hy_box : y ∈ Set.Icc (0 : ℝ × ℝ × ℝ) m := hF_sub hyF
      exact ⟨(hct y hy_box).2.1, (hct y hy_box).2.2⟩
    · intro x _
      have hmem := hF_cov (h x)
      rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyF, hfx⟩
      exact ⟨y, Finset.mem_toList.mpr (hF_fin.mem_toFinset.mpr hyF), hfx⟩
  have hw_int_nn : 0 ≤ ∫ x in s, w x ∂μ :=
    MeasureTheory.setIntegral_nonneg hs fun x _ => hw x
  rcases eq_or_lt_of_le hw_int_nn with hw0 | hwpos
  · have h1 := hstep 1 zero_lt_one
    linarith
  · refine le_of_forall_pos_le_add ?_
    intro δ hδ
    have h1 := hstep (δ / ∫ x in s, w x ∂μ) (div_pos hδ hwpos)
    have hmul : (∫ x in s, w x ∂μ) * (δ / ∫ x in s, w x ∂μ) = δ :=
      mul_div_cancel₀ δ hwpos.ne'
    linarith
