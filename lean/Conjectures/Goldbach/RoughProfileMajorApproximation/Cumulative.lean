import Mathlib

/-! # One-dimensional discrepancy and its extension to finite products -/

section RPCdfLayerPart

/- One-dimensional discrepancy on lower sets and the layer-cake estimate.
   The argument uses Mathlib's Integrable.integral_eq_integral_Ioc_meas_le. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace RPM.Cdf

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {δ M : ℝ} {g : ℝ → ℝ}

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ} {s : Set ℝ}
    (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hm : Tendsto (fun i => μ (Iic (u i))) l (𝓝 (μ s)))
    (hn : Tendsto (fun i => ν (Iic (u i))) l (𝓝 (ν s))) :
    |μ.real s - ν.real s| ≤ δ := by
  have hm' : Tendsto (fun i => μ.real (Iic (u i))) l (𝓝 (μ.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ s)).comp hm
  have hn' : Tendsto (fun i => ν.real (Iic (u i))) l (𝓝 (ν.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν s)).comp hn
  exact le_of_tendsto (hm'.sub hn').abs (Eventually.of_forall fun i => hcdf (u i))

lemma lower {s : Set ℝ} (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hs : IsLowerSet s) : |μ.real s - ν.real s| ≤ δ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using (abs_nonneg _).trans (hcdf 0)
  by_cases hb : BddAbove s
  · by_cases hm : sSup s ∈ s
    · have eq : s = Iic (sSup s) :=
        Set.ext fun _ => ⟨fun h => le_csSup hb h, fun h => hs h hm⟩
      rw [eq]
      exact hcdf _
    · have eq : s = Iio (sSup s) := by
        ext x
        constructor
        · intro hx
          exact (le_csSup hb hx).lt_of_ne (ne_of_mem_of_not_mem hx hm)
        · intro hx
          obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne (show x < sSup s from hx)
          exact hs hxy.le hy
      obtain ⟨u,hu,hl,ht⟩ := exists_seq_strictMono_tendsto (sSup s)
      have heq := eq.trans (iUnion_Iic_eq_Iio_of_lt_of_tendsto hl ht).symm
      rw [heq]
      have hinc : Monotone (fun n => Iic (u n)) := monotone_Iic.comp hu.monotone
      exact limit (u := u) (l := atTop) hcdf (tendsto_measure_iUnion_atTop hinc)
        (tendsto_measure_iUnion_atTop hinc)
  · have eq : s = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hb x
      exact hs hxy.le hy
    rw [eq]
    exact limit (u := id) (l := atTop) hcdf (tendsto_measure_Iic_atTop μ)
      (tendsto_measure_Iic_atTop ν)

lemma integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Antitone g)
    (hb : ∀ x, g x ∈ Icc 0 M) : Integrable g μ := by
  refine (integrable_const M).mono' hg.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

lemma layer_int (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (M : ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ g x}) (Ioc 0 M) := by
  have ha : Antitone (fun t => μ.real {x | t ≤ g x}) :=
    fun _ _ h => measureReal_mono fun _ hx => le_trans h hx
  refine (integrable_const (μ.real univ)).mono' ha.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

lemma antitone_bound (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hg : Antitone g) (hb : ∀ x, g x ∈ Icc 0 M) :
    |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤ M * δ := by
  have eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (∫ x, g x ∂ρ) = ∫ t in Ioc 0 M, ρ.real {x | t ≤ g x} :=
    (integrable ρ hg hb).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun x => (hb x).1) (Eventually.of_forall fun x => (hb x).2)
  rw [eq μ, eq ν, ← integral_sub (layer_int μ g M) (layer_int ν g M), ← Real.norm_eq_abs]
  have hn : 0 ≤ M := (hb 0).1.trans (hb 0).2
  refine le_trans (norm_setIntegral_le_of_norm_le_const (C := δ) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ?_) ?_
  · intro t _
    rw [Real.norm_eq_abs]
    exact lower hcdf (fun _ _ hxy hx => le_trans hx (hg hxy))
  · rw [Real.volume_real_Ioc, sub_zero, max_eq_left hn, mul_comm]

end RPM.Cdf
end

end RPCdfLayerPart

section RPCdfPart

/- A bounded variation function is the difference of two nonnegative
   decreasing functions, using its variation from the current point to h.
   Clamping the argument preserves every value on the support. -/
open MeasureTheory Filter Set
noncomputable section
namespace RPM

namespace Cdf

variable {l h B V : ℝ} {f : ℝ → ℝ}

def tail (f : ℝ → ℝ) (l h x : ℝ) : ℝ :=
  (eVariationOn f (Icc l h ∩ Icc x h)).toReal

lemma tail_gap (hv : BoundedVariationOn f (Icc l h))
    {x y : ℝ} (hx : x ∈ Icc l h) (hy : y ∈ Icc l h) (hxy : x ≤ y) :
    |f x - f y| + tail f l h y ≤ tail f l h x := by
  have ha : BoundedVariationOn f (Icc l h ∩ Icc x y) := hv.mono inter_subset_left
  have hb : BoundedVariationOn f (Icc l h ∩ Icc y h) := hv.mono inter_subset_left
  have hd := ha.dist_le (show x ∈ _ from ⟨hx, le_rfl, hxy⟩)
    (show y ∈ _ from ⟨hy, hxy, le_rfl⟩)
  rw [Real.dist_eq] at hd
  unfold tail
  rw [← eVariationOn.Icc_add_Icc f hxy hy.2 hy, ENNReal.toReal_add ha hb]
  exact add_le_add_left hd _

lemma decompose (hlh : l ≤ h) (hb : ∀ x ∈ Icc l h, |f x| ≤ B)
    (hv : BoundedVariationOn f (Icc l h)) (hV : (eVariationOn f (Icc l h)).toReal ≤ V) :
    ∃ g k : ℝ → ℝ, Antitone g ∧ Antitone k ∧
      (∀ x, g x ∈ Icc 0 (2*B + V)) ∧ (∀ x, k x ∈ Icc 0 (B + V)) ∧
      ∀ x ∈ Icc l h, f x = g x - k x := by
  let w (x : ℝ) := min h (max l x)
  have wm : Monotone w := fun _ _ hxy => min_le_min le_rfl (max_le_max le_rfl hxy)
  have hw (x : ℝ) : w x ∈ Icc l h :=
    ⟨le_min hlh (le_max_left ..), min_le_left ..⟩
  let v (x : ℝ) := tail f l h (w x)
  have v0 (x) : 0 ≤ v x := ENNReal.toReal_nonneg
  have v1 (x) : v x ≤ V := (ENNReal.toReal_mono hv
    (eVariationOn.mono f (inter_subset_left (s := Icc l h) (t := Icc (w x) h)))).trans hV
  have gap {x y} (hxy : x ≤ y) : |f (w x) - f (w y)| + v y ≤ v x :=
    tail_gap hv (hw x) (hw y) (wm hxy)
  have b0 : 0 ≤ B := (abs_nonneg _).trans (hb l ⟨le_rfl,hlh⟩)
  refine ⟨fun x => B + f (w x) + v x, fun x => B + v x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    linarith only [gap hxy, neg_le_abs (f (w x) - f (w y))]
  · intro x y hxy
    linarith only [gap hxy, abs_nonneg (f (w x) - f (w y))]
  · intro x
    obtain ⟨h1,h2⟩ := abs_le.mp (hb _ (hw x))
    exact ⟨by linarith only [h1,v0 x], by linarith only [h2,v1 x]⟩
  · intro x
    exact ⟨add_nonneg b0 (v0 x), add_le_add_right (v1 x) B⟩
  · intro x hx
    have he : w x = x := by rw [show w x = min h (max l x) from rfl,
      max_eq_right hx.1, min_eq_right hx.2]
    change f x = B + f (w x) + v x - (B + v x)
    rw [he]
    ring

end Cdf

/-- A uniform bound on closed lower rays controls integration of any real
function of bounded variation on a common compact support. -/
theorem cdf_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l h δ B V : ℝ} {f : ℝ → ℝ} (hlh : l ≤ h)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc l h) (hν : ∀ᵐ x ∂ν, x ∈ Icc l h)
    (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hb : ∀ x ∈ Icc l h, |f x| ≤ B) (hv : BoundedVariationOn f (Icc l h))
    (hV : (eVariationOn f (Icc l h)).toReal ≤ V) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ 3 * (B + V) * δ := by
  obtain ⟨g,k,hg,hk,bg,bk,he⟩ := Cdf.decompose hlh hb hv hV
  have int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc l h) :
      (∫ x, f x ∂ρ) = (∫ x, g x ∂ρ) - ∫ x, k x ∂ρ := by
    rw [← integral_sub (Cdf.integrable ρ hg bg) (Cdf.integrable ρ hk bk)]
    exact integral_congr_ae (hρ.mono fun x hx => he x hx)
  have hv0 : 0 ≤ V := ENNReal.toReal_nonneg.trans hV
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hcdf 0)
  rw [int μ hμ,int ν hν,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (Cdf.antitone_bound hcdf hg bg)
    (Cdf.antitone_bound hcdf hk bk)).trans ?_)
  linarith only [mul_nonneg hv0 hd]

end RPM
end

end RPCdfPart

section RPTensorPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open scoped ENNReal

abbrev Box {n : ℕ} (l h : ℝ) (u : Fin n → ℝ) : Prop := ∀ j, u j ∈ Set.Icc l h

lemma box_pi {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {l h : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) :
    ∀ᵐ u ∂Measure.pi μ, Box l h u := by
  rw [show Box (n:=n) l h = (fun u => ∀ j, u j ∈ Set.Icc l h) from rfl, ae_all_iff]
  exact fun j => (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (hs j)

lemma box_int {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {l h B : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B) :
    Integrable f (Measure.pi μ) := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [box_pi μ hs] with u hu
  rw [Real.norm_eq_abs]
  exact hb u hu

lemma box_tot {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {M : ℝ}
    (hs : ∀ j, (μ j).real Set.univ ≤ M) :
    (Measure.pi μ).real Set.univ ≤ M^n := by
  rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  exact (Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun i => (μ i).real Set.univ) (g:=fun _ => M) (fun _ _ => ENNReal.toReal_nonneg)
    (fun j _ => hs j)).trans (by simp)

def put {n : ℕ} (j : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ :=
  j.insertNth (α := fun _ => ℝ) x y

lemma box_put {n : ℕ} (j : Fin (n+1)) {y : Fin n → ℝ} {l h x : ℝ}
    (hy : Box l h y) (hx : x ∈ Set.Icc l h) : Box l h (put j y x) := by
  unfold Box put
  rw [j.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨hx,hy⟩

lemma slice_int {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (j : Fin (n+1)) {f : (Fin (n+1) → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    (∫ u, f u ∂Measure.pi μ) =
      ∫ y, ∫ x, f (put j y x) ∂(μ j) ∂Measure.pi (fun i => μ (j.succAbove i)) ∧
    Integrable (fun y => ∫ x, f (put j y x) ∂(μ j)) (Measure.pi (fun i => μ (j.succAbove i))) := by
  have hp := (measurePreserving_piFinSuccAbove μ j).symm
  have hi := hp.integrable_comp_of_integrable hf
  constructor
  · rw [← hp.integral_comp' f]
    exact integral_prod_symm _ hi
  · exact hi.integral_prod_right

lemma step_tensor {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {l h B D M : ℝ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Set.Icc l h)
    (hm : ∀ j, (μ j).real Set.univ ≤ M) (hd : 0 ≤ D)
    (j : Fin (n+1)) (same : ∀ t, t ≠ j → ν t = μ t)
    (hs : ∀ y, Box l h y →
      |(∫ x, f (put j y x) ∂(μ j)) - (∫ x, f (put j y x) ∂(ν j))| ≤ D) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤ M^n * D := by
  have e : (fun i => ν (j.succAbove i)) = fun i => μ (j.succAbove i) :=
    funext fun i => same _ (j.succAbove_ne i)
  obtain ⟨a,ai⟩ := slice_int μ j (box_int μ hμ hf hb)
  obtain ⟨b,bi⟩ := slice_int ν j (box_int ν hν hf hb)
  rw [e] at b bi
  rw [a,b,← integral_sub ai bi]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (ai.sub bi).abs
    (integrable_const D) ?_).trans ?_)
  · filter_upwards [box_pi (fun i => μ (j.succAbove i)) (fun i => hμ _)] with y hy
    exact hs y hy
  · rw [integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (box_tot _ (fun i => hm _)) hd

lemma tensor {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {l h B D M : ℝ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Set.Icc l h)
    (hm : ∀ j, (μ j).real Set.univ ≤ M) (hm' : ∀ j, (ν j).real Set.univ ≤ M)
    (hd : 0 ≤ D)
    (hs : ∀ j y, Box l h y →
      |(∫ x, f (put j y x) ∂(μ j)) - (∫ x, f (put j y x) ∂(ν j))| ≤ D) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤ (n+1:ℝ) * (M^n * D) := by
  let mix := fun (s : Finset (Fin (n+1))) j => if j ∈ s then ν j else μ j
  have fin (s : Finset (Fin (n+1))) (j) : IsFiniteMeasure (mix s j) := by
    simp only [mix]; split <;> infer_instance
  have bs (s : Finset (Fin (n+1))) (j) : ∀ᵐ x ∂(mix s j), x ∈ Set.Icc l h := by
    simp only [mix]; split
    · apply hν
    · apply hμ
  have bm (s : Finset (Fin (n+1))) (j) : (mix s j).real Set.univ ≤ M := by
    simp only [mix]; split
    · apply hm'
    · apply hm
  have aux (s : Finset (Fin (n+1))) :
      |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi (mix s))| ≤ s.card * (M^n * D) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine (abs_sub_le _ (∫ u, f u ∂Measure.pi (mix s)) _).trans (add_le_add ih ?_)
      apply step_tensor hf hb (bs _) (bs _) (bm s) hd j
      · intro t ht
        simp [mix,ht]
      · simpa [mix,hj] using hs j
  simpa [mix] using aux Finset.univ

lemma product_cdf {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {l h B V δ M : ℝ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hl : l ≤ h) (hB : 0 ≤ B) (hV : 0 ≤ V) (hd : 0 ≤ δ)
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Set.Icc l h)
    (hm : ∀ j, (μ j).real Set.univ ≤ M) (hm' : ∀ j, (ν j).real Set.univ ≤ M)
    (hc : ∀ j v, |(μ j).real (Set.Iic v) - (ν j).real (Set.Iic v)| ≤ δ)
    (hv : ∀ j u, Box l h u →
      BoundedVariationOn (fun x => f (Function.update u j x)) (Set.Icc l h) ∧
      (eVariationOn (fun x => f (Function.update u j x)) (Set.Icc l h)).toReal ≤ V) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤
      (n+1:ℝ) * (M^n * (3 * (B + V) * δ)) := by
  apply tensor hf hb hμ hν hm hm' (by positivity)
  intro j y hy
  have hvar := hv j _ (box_put j hy (Set.left_mem_Icc.mpr hl))
  simp only [put,Fin.update_insertNth] at hvar
  exact cdf_bound hl (hμ j) (hν j) (hc j) (fun x hx => hb _ (box_put j hy hx)) hvar.1 hvar.2

end RPM
end

end RPTensorPart
