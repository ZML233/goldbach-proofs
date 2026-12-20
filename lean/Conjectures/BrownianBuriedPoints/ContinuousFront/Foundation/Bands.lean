import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Sensor

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ExcursionsPosLoop

variable {P : Measure F} [IsProbabilityMeasure P] {a b r R : ℝ} {z x : ℂ}
    {f g : Ω} {B : Set Ω} {σ : Ω → ℝ}

/-- The explicit scale in the InfiniteArms.Loops proof of repeated trials. -/
lemma repeated_at (hB : IsBrownianReal (fun t (x : F) => x t) P) (n : ℕ) :
    ∀ a : ℝ, 0 < a → ∀ z : ℂ, ‖z‖ = a →
      1 - (1-(P.prod P).real GoodLoop)^(n+1) ≤
        (P.prod P).real (test z (5000^(n+1)*a) (containsBand a (5000^(n+1)*a))) := by
  let μ := P.prod P
  let p := μ.real GoodLoop
  have hp : 0 ≤ 1-p := sub_nonneg.mpr measureReal_le_one
  induction n with
  | zero =>
    intro a ha z hz
    simpa only [zero_add,pow_one,sub_sub_cancel] using one_trial hB ha hz
  | succ n ih =>
    let L := (5000:ℝ)^(n+1)
    have hL : 1 < L := one_lt_pow₀ (by norm_num) (by omega)
    have h := ih
    intro a ha z hz
    let b := 5000*a
    let R := L*b
    have hab : a < b := by unfold b; linarith
    have hb := ha.trans hab
    have hbr : b < R := lt_mul_of_one_lt_left hb hL
    have hzb := hz.trans_lt hab
    let q := 1-(1-p)^(n+1)
    have hq : q ≤ 1 := sub_le_self _ (pow_nonneg hp _)
    rw [pow_succ (5000:ℝ) (n+1), mul_assoc]
    change 1-(1-p)^(n+1+1) ≤ μ.real (test z R (containsBand a R))
    rw [show 1-(1-p)^(n+1+1) = q + p*(1-q) by unfold q; rw [pow_succ]; ring]
    refine mixed_section (law hB hzb) _ _ hq (one_trial hB ha hz) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hzb] with f hf hh
    let t := first (rim b) z f
    have he : ‖z + X f t‖ = b := (first_mem (rim_closed b) hh).2
    have hs := fun s h' => (before_rim hf hzb s h').trans hbr
    constructor
    · refine after_hit hB hs (he.trans_lt hbr) ((h b hb _ he).trans (measureReal_mono ?_))
      exact fun g hg => containsBand.mono hg subset_union_right hab.le le_rfl
    intro h'
    refine after_hit hB hs (he.trans_lt hbr) ?_
    rw [← probReal_univ (μ := P.prod P)]
    exact measureReal_mono fun _ _ => containsBand.mono h' subset_union_left le_rfl hbr.le

def miss (μ : Measure Ω) := 1 - μ.real GoodLoop
lemma miss_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] : 0 ≤ miss μ :=
  sub_nonneg.mpr measureReal_le_one

lemma miss_lt (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    miss (P.prod P) < 1 :=
  sub_lt_self _ (ENNReal.toReal_pos (pos_prob_goodLoop hB.toIsPreBrownianReal).ne'
    (measure_ne_top _ _))

lemma repeat_inside (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : 0 < r) (hz : ‖z‖ < r) (n : ℕ) (he : R = 5000^(n+1)*r) :
    1 - miss (P.prod P)^(n+1) ≤ (P.prod P).real (test z R (containsBand r R)) := by
  have hl : r < R := he.symm ▸ lt_mul_of_one_lt_left hr
    (one_lt_pow₀ (by norm_num) (by omega))
  refine uniform_section (law hB hz) _ (sub_nonneg.mpr
    (pow_le_one₀ (miss_nonneg _) (sub_le_self _ measureReal_nonneg))) ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hz] with f hf hh
  let t := first (rim r) z f
  have hw : ‖z + X f t‖ = r := (first_mem (rim_closed _) hh).2
  apply after_hit hB (fun u hu => (before_rim hf hz u hu).trans hl) (hw.trans_lt hl)
  rw [he]
  exact (repeated_at hB n _ hr _ hw).trans (measureReal_mono fun _ h =>
    containsBand.mono h subset_union_right le_rfl le_rfl)

/-- An open test for access from inside a ball to its exterior in the complement. -/
def accessible (x : ℂ) (r R t : ℝ) := {f : Ω | ∃ C : Set ℂ, IsCompact C ∧
  IsPreconnected C ∧ (∃ u ∈ C, dist u x ≤ r) ∧ (∃ v ∈ C, R ≤ dist v x) ∧ T f t ⊆ Cᶜ}

lemma accessible_open (x : ℂ) (r R t : ℝ) : IsOpen (accessible x r R t) := by
  rw [isOpen_iff_forall_mem_open]
  rintro f ⟨C,hc,hp,hu,hv,hs⟩
  exact ⟨_,fun _ h => ⟨C,hc,hp,hu,hv,h⟩,open_trace hc.isClosed.isOpen_compl t,hs⟩

lemma blocked (h : Past σ B) (hg : X g 0 = 0) (hσ : σ f ≤ b)
    (he : z = tip σ f - x) (hz : ‖z‖ < R)
    (hb : g ∈ test z R (containsBand r R))
    (hfar : R ≤ dist (X (spliceAt σ f g) b) x) :
    spliceAt σ f g ∉ accessible x r R b := by
  let t := first (rim R) z g
  have hd := sub_nonneg.mpr hσ
  have hle : (t:ℝ) ≤ b - σ f := by
    have hend := h.after f hg hd
    rw [add_sub_cancel] at hend
    rw [hend,dist_eq_norm,add_sub_right_comm,← he] at hfar
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hd
      ((continuous_const.add (continuous_X g)).norm.continuousOn)
        (show R ∈ Icc ‖z + X g 0‖ ‖z + X g (b-σ f)‖ from
          ⟨by rw [hg,add_zero]; exact hz.le,hfar⟩)
    exact (first_le (show u ∈ times (rim R) z g from ⟨hu.1,hu'⟩)).trans hu.2
  obtain ⟨C,hc,hs,_⟩ := hb
  rintro ⟨U,_,hu,⟨w,hw,hw'⟩,⟨v,hv,hv'⟩,ht⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := hs.2 _ (hu.image (fun u => u-x) (by fun_prop))
    _ (mem_image_of_mem _ hw) (by rwa [← dist_eq_norm])
    _ (mem_image_of_mem _ hv) (by rwa [← dist_eq_norm])
  obtain ⟨s,hss,es⟩ := hc hy'
  apply ht _ hy
  refine ⟨σ f + s,⟨add_nonneg (h.1 f) hss.1,by linarith [show s ≤ t from hss.2]⟩,?_⟩
  change z + X g s = y-x at es
  rw [he,sub_add_eq_add_sub] at es
  exact (h.after f hg hss.1).trans (sub_left_inj.mp es)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
