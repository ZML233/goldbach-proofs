import Conjectures.Erdos.P114.M0463
import Conjectures.Erdos.P114.M1427
import Conjectures.Erdos.P114.M0478
import Conjectures.Erdos.P114.M0961
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP.Certificates.QuinticQuarter
open QuinticPaired (Band bandUnits)
private theorem height_mono : Monotone height := by
  intro i j h; unfold height; gcongr
private theorem height_add (a b : ℕ) : height (a+b) = height a + height b := by
  simp only [height,Nat.cast_add,add_div]
private theorem height_sub (a b : ℕ) (h : b ≤ a) : height (a-b) = height a-height b := by
  simp only [height,Nat.cast_sub h,sub_div]
private theorem bands_lower {sr sy sx : IntSpan} {r y x : ℝ} (pos : Bool)
    (hr : sr.Contains (65536*r)) (hy : sy.Contains (65536*y)) (hx : sx.Contains (65536*x))
    (hr₀ : 0≤sr.lo) (hy₀ : 0≤sy.lo) (hx₀ : 0≤sx.lo)
    (ws : List Band) (prev : ℕ) (hc : bandsCheck sr sy sx pos prev ws = true) :
    ENNReal.ofReal (height (bandUnits ws)) ≤ ∫⁻ h in Ioi (height prev),
      if 0 < quinticQuarterTest r y (if pos then x else -x) h then (1:ℝ≥0∞) else 0 := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w tail ih =>
    have ok : (prev ≤ w.lo ∧ w.lo < w.hi ∧ 0 < score sr sy sx pos true w ∧
        0 < score sr sy sx pos false w) ∧ bandsCheck sr sy sx pos w.hi tail = true := by
      simpa only [bandsCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
    obtain ⟨⟨hprev,hw,h₁,h₂⟩,ht⟩ := ok
    let F := fun h : ℝ => if 0 < quinticQuarterTest r y (if pos then x else -x) h then (1:ℝ≥0∞) else 0
    have hwidth : ENNReal.ofReal (height w.hi - height w.lo) ≤ ∫⁻ h in Ioc (height w.lo) (height w.hi), F h := by
      rw [←Real.volume_Ioc]
      calc
        _ = ∫⁻ h in Ioc (height w.lo) (height w.hi), (1 : ℝ≥0∞) := by simp
        _ ≤ _ := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro h hh
          simp only [F,ite_eq_left (band_positive sr sy sx pos w h₁ h₂ r y x h hr hy hx
            (Ioc_subset_Icc_self hh) hr₀ hy₀ hx₀),le_refl]
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits tail)) ≤ ∫⁻ h in Ioi (height prev), F h
    rw [height_add,ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),
      height_sub w.hi w.lo hw.le]
    have hh := add_le_add hwidth (ih w.hi ht)
    change _ ≤ (∫⁻ h in Ioc (height w.lo) (height w.hi), F h) + (∫⁻ h in Ioi (height w.hi), F h) at hh
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,Ioc_union_Ioi_eq_Ioi (height_mono hw.le)] at hh
    exact hh.trans (lintegral_mono_set (fun h hh => (height_mono hprev).trans_lt hh))
private theorem one_channel {i j k : ℕ} {r y x : ℝ} (pos : Bool) (ws : List Band)
    (hr : (cell i).Contains (65536*r)) (hy : (cell j).Contains (65536*y)) (hx : (cell k).Contains (65536*x))
    (hw : bandsCheck (cell i) (cell j) (cell k) pos 0 ws=true) :
    ENNReal.ofReal (height (bandUnits ws)) ≤ quinticQuarterHeight r y (if pos then x else -x) := by
  have g (i : ℕ) : 0 ≤ (cell i).lo := le_max_left _ _
  simpa only [quinticQuarterHeight,show height 0=0 by norm_num [height]] using
    bands_lower pos hr hy hx (g i) (g j) (g k) ws 0 hw
private theorem column_lower {i j q : ℕ} (c : Column) (hc : columnCheck i j q c=true)
    (r y x : ℝ) (hr : (cell i).Contains (65536*r)) (hy : (cell j).Contains (65536*y))
    (hx : (cell (63-j)).Contains (65536*x)) :
    ENNReal.ofReal (height q) ≤ quinticOppositeHeights r y x + quinticOppositeHeights r x y := by
  have ok : bandsCheck (cell i) (cell j) (cell (63-j)) true 0 c.sinPos = true ∧
      bandsCheck (cell i) (cell j) (cell (63-j)) false 0 c.sinNeg = true ∧
      bandsCheck (cell i) (cell (63-j)) (cell j) true 0 c.cosPos = true ∧
      bandsCheck (cell i) (cell (63-j)) (cell j) false 0 c.cosNeg = true ∧ q ≤ columnUnits c := by
    simpa only [columnCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  obtain ⟨hs,ht,hu,hv,hq⟩ := ok
  have H := add_le_add
    (add_le_add (one_channel true _ hr hy hx hs) (one_channel false _ hr hy hx ht))
    (add_le_add (one_channel true _ hr hx hy hu) (one_channel false _ hr hx hy hv))
  apply (ENNReal.ofReal_le_ofReal (height_mono hq)).trans
  have hadd (a b : ℕ) : ENNReal.ofReal (height (a+b)) =
      ENNReal.ofReal (height a) + ENNReal.ofReal (height b) := by
    rw [height_add,ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)]
  simpa only [columnUnits,hadd,quinticOppositeHeights,ite_true,Bool.false_eq_true,ite_false] using H
theorem Row.height_lower {i q : ℕ} (row : Row i q) (hi : i < 64) (r ψ : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q) ≤
      quinticOppositeHeights r |Real.sin ψ| |Real.cos ψ| +
      quinticOppositeHeights r |Real.cos ψ| |Real.sin ψ| := by
  have hcell := cell_contains i hi r hr hr'
  obtain ⟨j,hj,hp⟩ := phase_cells ψ
  obtain ⟨c,hc⟩ := row.exists_column j hj
  rcases hp with ⟨hy,hx⟩|⟨hy,hx⟩
  · exact column_lower c hc r _ _ hcell hy hx
  · rw [add_comm]
    exact column_lower c hc r _ _ hcell hy hx
end EHP.Certificates.QuinticQuarter
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP.Certificates.QuinticQuarter
private def weight (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal (height (units i))
private def hit (i : ℕ) (δ t : ℝ) : ℝ≥0∞ :=
  if |Real.sin (2*t+δ)| ∈ sineBin i then 1 else 0
private theorem hit_measurable (i : ℕ) (δ : ℝ) : Measurable (hit i δ) := by
  have h : Continuous (fun t : ℝ => |Real.sin (2*t+δ)|) := by fun_prop
  exact Measurable.ite (measurableSet_Ioc.preimage h.measurable) measurable_const measurable_const
private theorem sum_heights_lower (α β t : ℝ) :
    (∑ i ∈ Finset.range 64, weight i * hit i (α+β) t) ≤
    quinticOppositeHeights |Real.sin (2*t+α+β)| |Real.sin (5*t+α)| |Real.cos (5*t+α)| +
    quinticOppositeHeights |Real.sin (2*t+α+β)| |Real.cos (5*t+α)| |Real.sin (5*t+α)| := by
  let r := |Real.sin (2*t+(α+β))|
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  by_cases he : ∃ i ∈ Finset.range 64, r ∈ sineBin i
  · obtain ⟨i,hi,hp⟩ := he
    have hi' := Finset.mem_range.mp hi
    have H := (all_rows i hi').height_lower hi' r (5*t+α) hr (Ioc_subset_Icc_self hp)
    have hon : hit i (α+β) t = 1 := ite_eq_left hp
    rw [Finset.sum_eq_single i, hon, mul_one]
    · simpa only [r,weight,add_assoc] using H
    · intro j hj hji
      have hoff : r ∉ sineBin j := fun h => Set.disjoint_left.mp
        (bin_disjoint (Finset.mem_range.mp hj) hi' hji) h hp
      rw [show hit j (α+β) t = 0 from ite_eq_right hoff, mul_zero]
    · exact fun h => (h hi).elim
  · have zero (i : ℕ) (hi : i ∈ Finset.range 64) : weight i * hit i (α+β) t = 0 := by
      rw [show hit i (α+β) t = 0 from ite_eq_right (fun h => he ⟨i,hi,h⟩),mul_zero]
    rw [Finset.sum_eq_zero zero]
    exact bot_le
theorem area_small_quarter (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/4)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) (Real.pi/2))
  have hsum : (∫⁻ t, ∑ i ∈ Finset.range 64, weight i * hit i (α+β) t ∂μ) ≤
      quinticPhaseArea α β f 1 :=
    (lintegral_mono (μ:=μ) (sum_heights_lower α β)).trans (quintic_quarter_four_heights α β f hf)
  have he (i : ℕ) (hi : i ∈ Finset.range 64) :
      (∫⁻ t, weight i * hit i (α+β) t ∂μ) = weight i * ENNReal.ofReal (Real.pi/128) := by
    rw [lintegral_const_mul _ (hit_measurable i (α+β))]
    exact congrArg (weight i * ·) (bin_lintegral i (Finset.mem_range.mp hi) (α+β))
  rw [lintegral_finsetSum (μ:=μ) (f:=fun i t => weight i * hit i (α+β) t)
    (Finset.range 64) (fun i _ => measurable_const.mul (hit_measurable i (α+β))),
    Finset.sum_congr rfl he,←Finset.sum_mul] at hsum
  have htot : (∑ i ∈ Finset.range 64, (units i:ℝ)) = 52538 := by exact_mod_cast total_units
  have hw : (∑ i ∈ Finset.range 64, weight i) = ENNReal.ofReal (52538/512) := by
    simp only [weight,height]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←Finset.sum_div,htot]
  rw [hw,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤52538/512)] at hsum
  apply lt_of_lt_of_le _ hsum
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [Real.pi_gt_d2]
end EHP.Certificates.QuinticQuarter
end
end
