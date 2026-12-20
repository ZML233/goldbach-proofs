import Conjectures.Erdos.P114.M1720
import Conjectures.Erdos.P114.M0463
import Conjectures.Erdos.P114.M1029
section
noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height edge edge_zero edge_quadrant endpoint_approx)
def coord (i : ℕ) : ℝ := (grid i:ℝ)/65536
def Box.Contains (b : Box) (t s k : ℝ) : Prop :=
  t ∈ Icc (edge b.yl) (edge b.yu) ∧ s ∈ Icc (coord b.sl) (coord b.su) ∧
  k ∈ Icc (coord b.kl) (coord b.ku)
private theorem coord_contains {l u : ℕ} {s : ℝ} (h : s ∈ Icc (coord l) (coord u)) :
    (coordSpan l u).Contains (65536*s) := by
  obtain ⟨h₀,h₁⟩ := h
  dsimp only [coord] at h₀ h₁
  exact ⟨by dsimp [coordSpan]; linarith only [h₀],by dsimp [coordSpan]; linarith only [h₁]⟩
private theorem arc_contains (l u : ℕ) (hlu : l≤u) (hu : u≤64) (t : ℝ)
    (ht : t∈Icc (edge l) (edge u)) : (arcSpan l u).Contains (65536*Real.sin t) := by
  have h0 := (edge_quadrant l (hlu.trans hu)).1
  have h1 := (edge_quadrant u hu).2
  have ht0 := h0.trans ht.1
  have ht1 := ht.2.trans h1
  have hb₀ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,Real.pi_pos]) ht1 ht.1
  have hb₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0,Real.pi_pos]) h1 ht.2
  have hsin := Real.sin_nonneg_of_mem_Icc ⟨ht0,by linarith only [ht1,Real.pi_pos]⟩
  have hl := (abs_le.mp (endpoint_approx l (hlu.trans hu))).1
  have hh := (abs_le.mp (endpoint_approx u hu)).2
  simp only [arcSpan,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hsin],by linarith only [hl,hb₀]⟩,
    ⟨by linarith only [Real.sin_le_one t],by linarith only [hh,hb₁]⟩⟩
private theorem edge_complement (i : ℕ) (hi : i≤64) : edge (64-i)=Real.pi/2-edge i := by
  simp only [edge,Nat.cast_sub hi,Nat.cast_ofNat]
  ring
theorem Tree.width_lower {i q : ℕ} (tree : Tree) {b : Box} (ok : tree.check i q b=true)
    {t s k r : ℝ} (point : b.Contains t s k) (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q) ≤ quinticCartesianWidth (Real.sin t) (Real.cos t) s k r +
      quinticCartesianWidth (Real.cos t) (Real.sin t) s (-k) r := by
  induction tree generalizing b with
  | leaf v =>
    change leafCheck i q b v=true at ok
    have bounds := ok
    simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at bounds
    have hlo : b.yl≤b.yu := bounds.1
    have hup : b.yu≤64 := by have := bounds.2.1; omega
    obtain ⟨ht,hs,hk⟩ := point
    apply leaf_lower ok (arc_contains _ _ hlo hup t ht) _ (coord_contains hs) (coord_contains hk) hr
    rw [←Real.sin_pi_div_two_sub t]
    apply arc_contains _ _ (by omega) (by omega)
    rw [edge_complement _ hup,edge_complement _ (hlo.trans hup)]
    exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  | angle m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total t (edge m) with hm|hm
    · exact ih₀ ok.1 ⟨⟨ht.1,hm⟩,hs,hk⟩
    · exact ih₁ ok.2 ⟨⟨hm,ht.2⟩,hs,hk⟩
  | imagPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total s (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,⟨hs.1,hm⟩,hk⟩
    · exact ih₁ ok.2 ⟨ht,⟨hm,hs.2⟩,hk⟩
  | realPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total k (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,hs,⟨hk.1,hm⟩⟩
    · exact ih₁ ok.2 ⟨ht,hs,⟨hm,hk.2⟩⟩
private theorem root_contains {t s k : ℝ} (ht : t ∈ Icc (0:ℝ) (Real.pi/4))
    (hs : |s|≤1/2) (hk : |k|≤1/2) : root.Contains t s k := by
  have e : edge 32=Real.pi/4 := by unfold edge; norm_num; ring
  simpa only [root,Box.Contains,Set.mem_Icc,edge_zero,e,show coord 0 = -(1/2:ℝ) by norm_num [coord,grid],
    show coord 32 = (1/2:ℝ) by norm_num [coord,grid]] using
    And.intro ht (And.intro (abs_le.mp hs) (abs_le.mp hk))
theorem Covered.paired_width {i q : ℕ} (row : Covered i q root) (hi : i<64)
    (α θ f r : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q) ≤ quinticPairedWidth α f θ r := by
  obtain ⟨tree,ok⟩ := row
  obtain ⟨s,k,H,he⟩ := quintic_paired_width_disk α f θ r
  obtain ⟨t,ht,ht'⟩ := QuinticQuarter.phase_octant (5*θ+α)
  have hs : |s|≤1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg s) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg k])) hf.2)
  have hk : |k|≤1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg k) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg s])) hf.2)
  have rad := QuinticQuarter.cell_contains i hi r hr hb
  rw [he]
  rcases ht' with ⟨hy,hx⟩ | ⟨hy,hx⟩
  · simpa only [hy,hx] using tree.width_lower ok (root_contains ht hs hk) rad
  · have hnk : |-k|≤1/2 := by simpa only [abs_neg] using hk
    rw [add_comm]
    simpa only [hy,hx,neg_neg] using tree.width_lower ok (root_contains ht hs hnk) rad
end EHP.Certificates.QuinticHalf
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height)
theorem area_from_rows (v : ℕ → ℕ) (rows : ∀ i < 64, Covered i (v i) root)
    (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512 * (Real.pi/128)) ≤
      quinticPhaseArea α β f 1 := by
  let mass (i : ℕ) := ENNReal.ofReal (height (v i))
  have H := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t _ i hi r hr hb
    simpa only [zero_add,add_zero,mass] using (rows i hi).paired_width hi α t f r hf hr hb)
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at H
  have he : (∑ i ∈ Finset.range 64, mass i) =
      ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512) := by
    simp only [mass,height,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.sum_div]
  rw [he,←ENNReal.ofReal_mul (by positivity)] at H
  exact H
end EHP.Certificates.QuinticHalf
end
end
section
noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
theorem area_small_half_lower (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal ((52789/512 : ℝ) * (Real.pi/128)) ≤ quinticPhaseArea α β f 1 := by
  simpa only [total_units, Nat.cast_ofNat] using area_from_rows units all_rows α β f hf
theorem area_small_half (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  apply lt_of_lt_of_le _ (area_small_half_lower α β f hf)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [Real.pi_gt_d2]
end EHP.Certificates.QuinticHalf
end
end
