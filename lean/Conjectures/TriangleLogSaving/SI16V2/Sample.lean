import Conjectures.TriangleLogSaving.SI16V2.Geometry

/- A one-sided quadrature estimate. Charge the sample at each stationary point
to an interval of length 2π/U, using the upper bound U on the scan speed. -/
namespace Sixteen
open Finset MeasureTheory Real
noncomputable section

def band (u H : ℝ) (B : ℝ → ℝ) (K : ℕ) :=
  (Icc 1 K).filter fun k : ℕ => Y B u ≤ k ∧ (k:ℝ) ≤ Y B (u+H)

def wt (w : ℝ → ℝ) (u H : ℝ) (B : ℝ → ℝ) (k : ℕ) :=
  W w u H (invY u H B k)

variable {w B : ℝ → ℝ} {D : ℕ → ℝ} {u H X U d M : ℝ} {j k K : ℕ}

lemma mem_band : k ∈ band u H B K ↔ k ∈ Icc 1 K ∧ (k:ℝ) ∈ spanY u H B :=
  mem_filter

lemma Window.lip (hw : Window w) : ∃ M : ℝ, 0 < M ∧
    ∀ x y : ℝ, |w x-w y| ≤ M * |x-y| := by
  obtain ⟨M,hM,h⟩ := SixteenModel.w_deriv_bound hw.smooth hw.out 1
  have hb (x : ℝ) (_ : x ∈ Set.univ) : ‖deriv w x‖ ≤ M := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using h x
  refine ⟨M,hM,fun x y => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hw.smooth 1).differentiable (by norm_num) t) hb (Set.mem_univ y) (Set.mem_univ x)

lemma Slice.spacing (h : Slice D X u H B) (hU : 1/2 ≤ U)
    (hs : ∀ y ∈ J u H, speed B y ≤ U)
    (hj : j ∈ band u H B K) (hk : k ∈ band u H B K) (hjk : j < k) :
    invY u H B j + 2*π/U ≤ invY u H B k := by
  obtain ⟨hy,hy'⟩ := h.inverse (mem_band.mp hj).2
  obtain ⟨hz,hz'⟩ := h.inverse (mem_band.mp hk).2
  have hgap : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have hyz : invY u H B j ≤ invY u H B k := by
    by_contra! hh
    have hv := h.ymono hz hy hh
    linarith
  have hi := (h.slope (fun y hy => ⟨(h.bounds y hy).1,hs y hy⟩) hy hz hyz).2
  rw [hz',hy'] at hi
  rw [add_comm (invY u H B j),← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < U)]
  linarith only [hi,mul_le_mul_of_nonneg_left hgap pi_pos.le]

lemma Window.cell (hw : Window w) (hM : 0 < M)
    (hL : ∀ x y, |w x-w y| ≤ M*|x-y|) (u y : ℝ) (hH : 0 < H) (hU : 1/2 ≤ U) :
    2*π*W w u H y ≤ U * (∫ z in Set.Ico y (y+2*π/U), W w u H z) + 128*M/H := by
  have hu : 0 < U := by linarith
  have hpp : 0 < 2*π/U := by positivity
  have hp : 2*π/U ≤ 16 := (div_le_iff₀ hu).mpr (by linarith [pi_le_four])
  have hbd (z) (hz : z ∈ Set.Ico y (y+2*π/U)) : W w u H y - 16*M/H ≤ W w u H z := by
    have hd := hL ((y-u)/H) ((z-u)/H)
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hH,abs_of_nonpos
      (sub_nonpos.mpr hz.1),← mul_div_assoc] at hd
    have hh := (le_abs_self _).trans hd
    have hs : M * -(y-z) ≤ 16*M := by
      nlinarith only [mul_le_mul_of_nonneg_left (show -(y-z) ≤ 16 by linarith [hz.2]) hM.le]
    unfold W
    linarith only [hh,div_le_div_of_nonneg_right hs hH.le]
  have h₁ := setIntegral_mono_on (integrableOn_const (by simp : volume (Set.Ico y (y+2*π/U)) ≠ ⊤))
    (hw.int u hH).integrableOn measurableSet_Ico hbd
  rw [setIntegral_const,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hpp.le,smul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hu.le
  rw [← mul_assoc,mul_div_cancel₀ _ hu.ne'] at h₂
  have hh : 2*π*(16*M/H) ≤ 128*M/H := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right pi_le_four hM.le]) hH.le
  linarith

lemma Window.quadrature (hw : Window w) (h : Slice D X u H B)
    (hk : (K:ℝ) = 4*X) (hd : 0 < d) (hl : d*X ≤ H)
    (hU : 1/2 ≤ U) (hs : ∀ y ∈ J u H, speed B y ≤ U)
    (hM : 0 < M) (hL : ∀ x y, |w x-w y| ≤ M*|x-y|) :
    (∑ k ∈ band u H B K, 2*π*wt w u H B k) ≤ U*(H*mass w) + 512*M/d := by
  let R := band u H B K
  let I := fun k : ℕ => Set.Ico (invY u H B k) (invY u H B k+2*π/U)
  have hdis (j : ℕ) (hj : j ∈ R) (k : ℕ) (hk' : k ∈ R) (hl' : j < k) :
      Disjoint (I j) (I k) := by
    exact Set.Ico_disjoint_Ico.mpr
      ((min_le_left _ _).trans ((h.spacing hU hs hj hk' hl').trans (le_max_right _ _)))
  have hp : (R : Set ℕ).PairwiseDisjoint I := by
    intro j hj k hk' hne
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact hdis _ hj _ hk' h'
    · exact (hdis _ hk' _ hj h').symm
  have hi := hw.int u h.hp
  have hb : ∑ k ∈ R, (∫ z in I k, W w u H z) ≤ H*mass w := by
    rw [← integral_biUnion_finset R (fun _ _ => measurableSet_Ico) hp
      (fun _ _ => hi.integrableOn), ← scaled w u h.hp]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall (hw.nn _ _))
  have hcard : (R.card:ℝ) ≤ 4*X := by
    rw [← hk]
    exact_mod_cast (show R.card ≤ K from (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))
  have hx := h.xp
  have hH := h.hp
  have he : (R.card:ℝ)*(128*M/H) ≤ 512*M/d := by
    rw [← mul_div_assoc,div_le_div_iff₀ hH hd]
    linarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ M*d by positivity),
      mul_le_mul_of_nonneg_right hl hM.le]
  refine (sum_le_sum (s := R) (fun k _ => hw.cell hM hL u (invY u H B k) hH hU)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by linarith)) he

end
end Sixteen
