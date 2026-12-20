import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Ring

/-
SPDX-License-Identifier: Apache-2.0
Scaling and iteration adapted from InfiniteArms.Symmetry and InfiniteArms.Loops.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

def fence (r : ℝ) := present (barrier (r/2) (2*r))
def guarded (h : ℝ) (S : Set ℂ) := ∃ r : ℝ, h < r/2 ∧ fence r S

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {h r a b : ℝ} {S U : Set ℂ} {z : ℂ}

lemma present_mono (Q : Set ℂ → Prop) : Monotone (present Q) := by
  intro S U hs h F
  obtain ⟨C,hc,h'⟩ := h F
  exact ⟨C,hc.trans (sdiff_subset_sdiff hs Subset.rfl),h'⟩

lemma fence_mono (r : ℝ) : Monotone (fence r) := present_mono _

lemma guarded_mono (h : ℝ) : Monotone (guarded h) := by
  rintro S U hs ⟨r,hr,h'⟩
  exact ⟨r,hr,fence_mono r hs h'⟩

lemma fence_scale (hr : 0 < r) (hs : MapsTo (fun z => (r:ℂ)*z) S U)
    (hf : present (barrier (1/2) 2) S) : fence r U := by
  have hk := Complex.ofReal_ne_zero.mpr hr.ne'
  intro F
  obtain ⟨E,he⟩ := pull_finite F (mul_right_injective₀ hk)
  obtain ⟨C,hc,hb⟩ := hf E
  refine ⟨(fun z => (r:ℂ)*z) '' C,?_,hb.1.image _ (by fun_prop),?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨hs (hc hw).1,fun h' => (hc hw).2 (he w h')⟩
  intro D hd x hx hx' y hy hy'
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := hb.2 _ (hd.image (fun z => z/(r:ℂ)) (by fun_prop))
    _ (mem_image_of_mem _ hx) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]; linarith)
    _ (mem_image_of_mem _ hy) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,le_div_iff₀ hr]; linarith)
  exact ⟨w,hw,_,hw',mul_div_cancel₀ _ hk⟩

def chance (μ : Measure Ω) (p : ℝ) := ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ = r →
  p ≤ μ.real (test z (2*r) (fence r))

lemma trial_chance (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ chance (P.prod P) p := by
  have hs : sphere (0:ℂ) 1 ⊆ band := by
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    change 1/2 < ‖z‖ ∧ ‖z‖ < 2
    rw [hz]; norm_num
  obtain ⟨p,hp,hp'⟩ := uniform_compact (perform hB _ (frame_plan L))
    (isCompact_sphere _ _) hs
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro r hr z hz
  let w := z / (r:ℂ)
  have hk := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw : w ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right]
    simp [w,hz,Real.norm_of_nonneg hr.le,hr.ne']
  obtain ⟨τ,hτ,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal hk
  refine (min_le_left _ _).trans ((hp' w hw).trans (le_trans ?_
    (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))))
  refine outer_mono ?_
  have hzr : ‖z‖ < 2*r := by linarith
  filter_upwards [hφ.quasiMeasurePreserving.ae (FiniteContactAux.reach hB hzr)] with f hf h
  let u := first (rim (2*r)) z (φ f)
  have hu : ‖z + X (φ f) u‖ = 2*r := (first_mem (rim_closed _) hf).2
  obtain ⟨_,v,hv,hstay,hmark,_⟩ := h
  have hle : (τ:ℝ)*v ≤ u := by
    by_contra! hgt
    have h₀ := div_nonneg u.2 hτ.le
    have hv' : (u:ℝ)/τ < v := (div_lt_iff₀ hτ).mpr (by rw [mul_comm]; exact hgt)
    have he := hx f _ h₀
    rw [mul_div_cancel₀ _ hτ.ne'] at he
    have hw' : z = (r:ℂ) * w := (mul_div_cancel₀ _ hk).symm
    erw [he,hw',← mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le] at hu
    linarith [mul_lt_mul_of_pos_left (hstay _ ⟨h₀,hv'.le⟩).2 hr]
  refine fence_scale hr ?_ hmark
  rintro _ ⟨s,hs',rfl⟩
  refine ⟨τ*s,⟨mul_nonneg hτ.le hs'.1,(mul_le_mul_of_nonneg_left hs'.2 hτ.le).trans hle⟩,?_⟩
  dsimp only
  rw [hx f s hs'.1,mul_add,show (r:ℂ) * w = z from mul_div_cancel₀ _ hk]

lemma repeat_chance (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {p : ℝ} (hp : p ≤ 1) (hc : chance (P.prod P) p) (n : ℕ) :
    ∀ r : ℝ, 0 < r → h < r/2 → ∀ z : ℂ, ‖z‖ = r →
      1 - (1-p)^(n+1) ≤ (P.prod P).real (test z (2^(n+1)*r) (guarded h)) := by
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp
  induction n with
  | zero =>
    intro r hr hhr z hz
    simp only [zero_add,pow_one,sub_sub_cancel]
    exact (hc r hr z hz).trans (measureReal_mono fun _ hf => ⟨r,hhr,hf⟩)
  | succ n ih =>
    intro r hr hhr z hz
    let b := 2*r
    let R := 2^(n+1)*b
    have hab : r < b := by unfold b; linarith
    have hb := hr.trans hab
    have hbr : b < R := lt_mul_of_one_lt_left hb (one_lt_pow₀ (by norm_num) (by omega))
    have hzb := hz.trans_lt hab
    let q := 1-(1-p)^(n+1)
    have hq : q ≤ 1 := sub_le_self _ (pow_nonneg hp' _)
    rw [show (2:ℝ)^(n+1+1)*r = R by unfold R b; rw [pow_succ _ (n+1),mul_assoc]]
    rw [show 1-(1-p)^(n+1+1) = q + p*(1-q) by unfold q; rw [pow_succ]; ring]
    refine mixed_section (law hB hzb) _ _ hq (hc r hr z hz) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hzb] with f hf hh
    let t := first (rim b) z f
    have he : ‖z + X f t‖ = b := (first_mem (rim_closed b) hh).2
    have hs := fun s h' => (before_rim hf hzb s h').trans hbr
    constructor
    · refine after_hit hB hs (he.trans_lt hbr)
        ((ih b hb (by linarith) _ he).trans (measureReal_mono ?_))
      exact fun _ hg => guarded_mono h subset_union_right hg
    intro h'
    refine after_hit hB hs (he.trans_lt hbr) ?_
    rw [← probReal_univ (μ := P.prod P)]
    exact measureReal_mono fun _ _ => ⟨r,hhr,fence_mono _ subset_union_left h'⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
