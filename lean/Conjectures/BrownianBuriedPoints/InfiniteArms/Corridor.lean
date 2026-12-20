import Conjectures.BrownianBuriedPoints.InfiniteArms.Join
import Conjectures.BrownianBuriedPoints.Excursions.PosLoop

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

open ExcursionsGridLoop ExcursionsPosLoop

/- Discard the approach to the corridor so the separating trace lies strictly
inside a fixed annulus. -/
set_option maxHeartbeats 1000000 in
private lemma separate {γ : ℝ → ℂ} (hc : Continuous γ) (h : IsCorridorCurve γ 1) :
    ∃ C ⊆ γ '' I_unit, barrier 1 15 C ∧ ∀ z ∈ C, 1 < ‖z‖ ∧ ‖z‖ < 20 := by
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,h01,h12,h23,h34,h45,h56,h6,h1,h2,g1,g2,h3,h3',g3,h4,g4,h5,h5',g5,h6'⟩ := h
  let η := fun t => γ (min t₆ (max t₁ t))
  have he (t : ℝ) (ha : t₁ ≤ t) (hb : t ≤ t₆) : η t = γ t := by
    simp [η,max_eq_right ha,min_eq_right hb]
  have hc' : Continuous η := hc.comp (by fun_prop)
  have hη : IsCorridorCurve η 1 := by
    refine ⟨t₁,t₂,t₃,t₄,t₅,t₆,h01,h12,h23,h34,h45,h56,h6,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [he _ le_rfl (by linarith)]; exact h1
    · rw [he _ h12 (by linarith)]; exact h2
    · intro t ht; rw [he _ ht.1 (by linarith [ht.2])]; exact g1 t ht
    · intro t ht; rw [he _ (by linarith [ht.1]) (by linarith [ht.2])]; exact g2 t ht
    · rw [he _ (by linarith) (by linarith)]; exact h3
    · rw [he _ (by linarith) (by linarith)]; exact h3'
    · intro t ht; rw [he _ (by linarith [ht.1]) (by linarith [ht.2])]; exact g3 t ht
    · rw [he _ (by linarith) (by linarith)]; exact h4
    · intro t ht; rw [he _ (by linarith [ht.1]) (by linarith [ht.2])]; exact g4 t ht
    · rw [he _ (by linarith) h56]; exact h5
    · rw [he _ (by linarith) h56]; exact h5'
    · intro t ht; rw [he _ (by linarith [ht.1]) ht.2]; exact g5 t ht
    · rw [he _ (by linarith) le_rfl]; exact h6'
  have hb (u : ℝ) (hu : t₁ ≤ u) (hu' : u ≤ t₆) :
      1 < ‖γ u‖ ∧ ‖γ u‖ < 20 := by
    have hr := Complex.abs_re_le_norm (γ u)
    have hi := Complex.abs_im_le_norm (γ u)
    have hle := complex_norm_le_abs_re_add_abs_im (γ u)
    have aux (h : 1 < max |(γ u).re| |(γ u).im|)
        (h' : max |(γ u).re| |(γ u).im| < 10) : 1 < ‖γ u‖ ∧ ‖γ u‖ < 20 :=
      ⟨h.trans_le (max_le hr hi),by linarith [(max_lt_iff.mp h').1,(max_lt_iff.mp h').2]⟩
    rcases le_total u t₂ with h|h
    · obtain ⟨a,b,c⟩ := g1 u ⟨hu,h⟩
      exact aux (lt_max_of_lt_left (by linarith [neg_le_abs (γ u).re]))
        (max_lt (abs_lt.mpr ⟨a,by linarith⟩) (by linarith))
    rcases le_total u t₃ with e|e
    · exact aux (g2 u ⟨h,e⟩).2.1 (g2 u ⟨h,e⟩).2.2
    rcases le_total u t₄ with l|l
    · obtain ⟨a,b,c⟩ := g3 u ⟨e,l⟩
      exact aux (lt_max_of_lt_left (by linarith [le_abs_self (γ u).re]))
        (max_lt (abs_lt.mpr ⟨by linarith,b⟩) c)
    rcases le_total u t₅ with j|j
    · obtain ⟨a,b,c⟩ := g4 u ⟨l,j⟩
      exact aux (lt_max_of_lt_right (by linarith [le_abs_self (γ u).im]))
        (max_lt c (abs_lt.mpr ⟨by linarith,b⟩))
    obtain ⟨a,b,c,d⟩ := g5 u ⟨j,hu'⟩
    exact aux (lt_max_of_lt_left (by linarith [neg_le_abs (γ u).re]))
      (max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,d⟩))
  have hn (z) (hz : z ∈ η '' I_unit) : 1 < ‖z‖ ∧ ‖z‖ < 20 := by
    obtain ⟨t,_,rfl⟩ := hz
    exact hb _ (le_min (by linarith) (le_max_left _ _)) (min_le_left _ _)
  refine ⟨η '' I_unit,?_,⟨isPreconnected_Icc.image _ hc'.continuousOn,?_⟩,hn⟩
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨_,⟨le_min (by linarith) (h01.trans (le_max_left _ _)),
      (min_le_left _ _).trans h6⟩,rfl⟩
  intro D hd x hx hx' y hy hy'
  let B := Metric.closedBall (0:ℂ) 1
  have hxB : x ∈ B := by simpa [B,Metric.mem_closedBall] using hx'
  have h0B : (0:ℂ) ∈ B := Metric.mem_closedBall_self zero_le_one
  have hu : IsConnected (D ∪ B) :=
    ⟨⟨_,Or.inl hx⟩,hd.union' ⟨_,hx,hxB⟩ (convex_closedBall _ _).isPreconnected⟩
  obtain ⟨z,hz,_,hz'⟩ := corridor_curve_separates hc' hη hu (Or.inr h0B) (Or.inl hy) hy'
  exact ⟨z,hz.resolve_right (fun h' => (hn z hz').1.not_ge
    (by simpa [B,Metric.mem_closedBall] using h')),hz'⟩

lemma barrier_scale {a : ℝ} (ha : 0 < a) {C : Set ℂ} (h : barrier 1 15 C) :
    barrier a (5000*a) ((fun w => ((10*a:ℝ):ℂ)*w) '' C) := by
  let k : ℂ := (10*a:ℝ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hkn : ‖k‖ = 10*a := by rw [show k = ((10*a:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine ⟨h.1.image _ (by fun_prop),?_⟩
  intro D hd x hx hx' y hy hy'
  obtain ⟨_,⟨z,hz,rfl⟩,hc⟩ := h.2 _ (hd.image (fun z => z/k) (by fun_prop))
    _ (mem_image_of_mem _ hx) (by
      rw [norm_div,hkn,div_le_iff₀ (by positivity)]; linarith)
    _ (mem_image_of_mem _ hy) (by
      rw [norm_div,hkn,le_div_iff₀ (by positivity)]; linarith)
  exact ⟨z,hz,z/k,hc,mul_div_cancel₀ _ hk⟩

lemma one_trial {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : ‖z‖ = a) :
    (P.prod P).real GoodLoop ≤ (P.prod P).real
      (test z (5000*a) (containsBand a (5000*a))) := by
  let k : ℂ := (10*a:ℝ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hkn : ‖k‖ = 10*a := by
    rw [show k = ((10*a:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal hk
  apply le_trans (image_probability hφ (mapsTo_image φ GoodLoop))
  refine outer_mono ?_
  filter_upwards [reach hB (show ‖z‖ < 5000*a by linarith)] with g hg
  rintro ⟨f,hf,rfl⟩
  let γ := fun t => z/k + X f t
  have hc : Continuous γ := continuous_const.add (continuous_X f)
  have hclose (u : ℝ) (hu : u ∈ I_unit) : ‖γ u - targetLoop u‖ < 1/2 := by
    unfold γ
    rw [add_sub_assoc]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_div,hkn,hz]
    have hdiv : a/(10*a) = 1/10 := by field_simp
    linarith [show ‖X f u - targetLoop u‖ ≤ 1/4 from hf u hu]
  have eq (u : ℝ) (hu : 0 ≤ u) : z + X (φ f) (τ*u) = k*γ u := by
    unfold γ; rw [hx f u hu,mul_add,mul_div_cancel₀ _ hk]
  let v := first (rim (5000*a)) z (φ f)
  have hv : ‖z + X (φ f) v‖ = 5000*a := (first_mem (rim_closed _) hg).2
  have hle : (τ:ℝ) ≤ v := by
    by_contra! hl
    let u := (v:ℝ)/τ
    have hu : u ∈ I_unit := ⟨div_nonneg v.2 ht.le,(div_le_one ht).mpr hl.le⟩
    have hnorm := targetLoop_lipschitz u 0
    rw [targetLoop_zero,sub_zero,sub_zero,abs_of_nonneg hu.1] at hnorm
    have hlt : ‖γ u‖ < 433 := by
      linarith [hclose u hu,norm_le_norm_sub_add (γ u) (targetLoop u),hu.2]
    have he := eq u hu.1
    rw [show (τ:ℝ)*u = v from mul_div_cancel₀ _ ht.ne'] at he
    rw [he,norm_mul,hkn] at hv
    linarith [mul_lt_mul_of_pos_left hlt ha]
  obtain ⟨C,hc',hb,hn⟩ := separate hc (isCorridorCurve_of_close_targetLoop hclose)
  refine ⟨_,?_,barrier_scale ha hb,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hc' hw
    exact ⟨τ*u,⟨mul_nonneg ht.le hu.1,(mul_le_of_le_one_right ht.le hu.2).trans hle⟩,eq u hu.1⟩
  rintro _ ⟨w,hw,rfl⟩
  change a < ‖k*w‖ ∧ ‖k*w‖ < 5000*a
  rw [norm_mul,hkn]
  constructor <;> linarith [mul_lt_mul_of_pos_left (hn w hw).1 ha,
    mul_lt_mul_of_pos_left (hn w hw).2 ha]

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
