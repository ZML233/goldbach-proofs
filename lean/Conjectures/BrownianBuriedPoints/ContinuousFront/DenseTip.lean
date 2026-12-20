import Conjectures.BrownianBuriedPoints.ContinuousFront.Scales

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω}
  {k n : ℕ} {b a ε m R N t : ℝ} {z : ℂ}

lemma sound.later (h : sound f b) (ht : t < N) (ha : a < front f b t) :
    ∃ s : ℚ, t < (s:ℝ) ∧ (s:ℝ) < N ∧ a < front f b s := by
  have hc := h.right t
  have ho : disp f b t < b-a := sub_lt_sub_left ha b
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc _
    (sub_pos.mpr ho)
  obtain ⟨s,hs,hss⟩ := exists_rat_btwn (lt_min ht (show t < t+δ by linarith))
  obtain ⟨hN,hs'⟩ := lt_min_iff.mp hss
  have hl := hd (show (s:ℝ) ∈ Ici t from hs.le)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hl
  unfold disp at hl
  exact ⟨s,hs,hN,by linarith⟩

def filled (f : Ω) (t R ε : ℝ) :=
  ∀ r : ℝ, 0 < r → r < 2*R → ∃ w ∈ T f t, dist w (X f t - r) ≤ ε/2 * r

lemma filled.probe_le (h : filled f t R ε) (hN : 0 ≤ N) (hε : 0 < ε)
    (hd : dist (X f t) z ≤ ε/2*m) {ι : Type} {d : ι → ℝ}
    (hm : 0 < m) (hb : ∀ i, m ≤ d i ∧ d i < 2*R) (i : ι) :
    probe z ε N d i f ≤ t := by
  obtain ⟨_,⟨s,hs,rfl⟩,hw⟩ := h _ (hm.trans_le (hb i).1) (hb i).2
  refine (ContinuousFrontAux.probe_le hN hs.1 ?_).trans hs.2
  have hle := dist_triangle (X f s) (X f t - (d i:ℂ)) (z - d i)
  rw [dist_sub_right] at hle
  linarith [mul_le_mul_of_nonneg_left (hb i).1 hε.le]

def denseTip (b ε R N A : ℝ) := {f | sound f b ∧ ∃ t ∈ Ico (0:ℝ) N,
    X f t ∈ closedBall 0 A ∧ (X f t).re + R < b ∧
    (X f t).re = front f b t ∧ X f t ∈ reach (T f t) (bank b) ∧ filled f t R ε}

def nearTest (z : ℂ) (b m ε N : ℝ) (d : Fin n × Fin k → ℝ) :=
  {f | z.re < b ∧ f ∈ probeEnd z b m ε N d}

lemma nearTest_mem (hs : sound f b) (ht : t ∈ Ico (0:ℝ) N)
    (hx : (X f t).re + R < b) (he : (X f t).re = front f b t)
    (hr : X f t ∈ reach (T f t) (bank b)) (hf : filled f t R ε)
    (hm : 0 < m) (hR : m ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1/32)
    (hd : dist (X f t) z ≤ ε/2*m) {d : Fin n × Fin k → ℝ}
    (hb : ∀ i, m ≤ d i ∧ d i < 2*R) : f ∈ nearTest z b m ε N d := by
  rw [dist_comm] at hd
  have hlt : dist z (X f t) < m/8 := by
    linarith [mul_le_mul_of_nonneg_right hε' hm.le]
  have hle : z.re - (X f t).re < m/8 := by
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt
      (by rw [← dist_eq_norm]; exact hlt))
  obtain ⟨s,hts,hsN,hle'⟩ := hs.later ht.2
    (show z.re - m/8 < front f b t by linarith)
  refine ⟨by linarith,s,ht.1.trans hts.le,hsN,fun i =>
    (hf.probe_le (ht.1.trans ht.2.le) hε ((dist_comm _ _).trans_le hd) hm hb i).trans hts.le,
    ?_,hle'⟩
  exact (infDist_le_dist_of_mem (increasing (image_mono (Icc_subset_Icc_right hts.le)) hr)).trans_lt hlt

lemma denseTip_cover {A : ℝ} (hk : net k) (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1/32)
    (s : Finset ℂ) (hc : closedBall (0:ℂ) A ⊆ ⋃ x ∈ s, closedBall x (ε/2*R))
    (b N : ℝ) (n l : ℕ) :
    ∃ v : Finset ℂ, v.card ≤ s.card*k^n ∧
      denseTip b ε R N A ⊆ ⋃ z ∈ v, nearTest z b (R/5000^n) ε N
        (sizeAt (n := n) (k := l) R) := by
  obtain ⟨v,hv,hv'⟩ := hk.cover s _ (by positivity : 0 < ε/2*R) n
  refine ⟨v,hv,?_⟩
  rintro f ⟨hs,t,ht,hx,hx',he,hr,hf⟩
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hv' (hc hx))
  refine mem_iUnion₂.mpr ⟨z,hz,nearTest_mem hs ht hx' he hr hf (by positivity)
    (div_le_self hR.le (one_le_pow₀ (by norm_num))) hε hε' ?_ (size_bounds hR)⟩
  exact (mem_closedBall.mp hz').trans_eq (by ring)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
