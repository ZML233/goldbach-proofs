import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Windows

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

def net (k : ℕ) := ∀ x : ℂ, ∀ r : ℝ, 0 < r → ∃ s : Finset ℂ, s.card ≤ k ∧
  closedBall x r ⊆ ⋃ z ∈ s, closedBall z (r/5000)

lemma exists_net : ∃ k, net k := by
  classical
  obtain ⟨s,_,hs,hc⟩ := (isCompact_closedBall (0:ℂ) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/5000)
  refine ⟨hs.toFinset.card,fun x r hr => ?_⟩
  let F (z : ℂ) := x + (r:ℂ)*z
  refine ⟨hs.toFinset.image F,Finset.card_image_le,?_⟩
  intro y hy
  let w := (y-x)/(r:ℂ)
  have hw : w ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_le_one hr,← dist_eq_norm]
    exact hy
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hc hw)
  refine mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem F (hs.mem_toFinset.mpr hz),?_⟩
  have he : y - F z = (r:ℂ)*(w-z) := by
    unfold F w
    rw [mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    abel
  rw [mem_closedBall,dist_eq_norm,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (mem_ball.mp hz').le hr.le).trans_eq (by ring)

variable {k : ℕ} {P : Measure F} [IsProbabilityMeasure P]
  {l : List ℚ} {R : ℝ} {U : Set Ω}

lemma net.cover (hk : net k) (s : Finset ℂ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ t : Finset ℂ, t.card ≤ s.card * k^n ∧
      (⋃ x ∈ s, closedBall x r) ⊆ ⋃ z ∈ t, closedBall z (r/5000^n) := by
  classical
  induction n with
  | zero => exact ⟨s,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hc⟩ := ih
    have hp : 0 < r / 5000^n := by positivity
    choose A ha ha' using fun x => hk x _ hp
    refine ⟨t.biUnion A,?_,hc.trans ?_⟩
    · rw [pow_succ,← mul_assoc]
      refine Finset.card_biUnion_le.trans (le_trans
        (Finset.sum_le_sum fun i (_ : i ∈ t) => ha i) ?_)
      simpa using Nat.mul_le_mul_right k ht
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (ha' x hxy)
    refine mem_iUnion₂.mpr ⟨z,Finset.mem_biUnion.mpr ⟨x,hx,hz⟩,?_⟩
    rw [pow_succ,show r / (5000^n * 5000) = r / 5000^n / 5000 by ring]
    exact hzy

/-- The same path returns to the same point in each prescribed time window. -/
def recurring (R A : ℝ) (l : List ℚ) :=
  {f | ∃ y ∈ closedBall (0:ℂ) A, ∀ r : ℝ, 0 < r → r ≤ R →
    ∀ x : ℂ, dist y x ≤ r/2 → f ∈ passes x r R l}

lemma recurring_null (hk : net k) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hl : ordered l) (hcost : k * miss (P.prod P)^l.length < 1)
    (A : ℝ) (hR : 0 < R) : (P.prod P) (recurring R A l) = 0 := by
  classical
  obtain ⟨s,_,hs,hc⟩ := (isCompact_closedBall (0:ℂ) A).finite_cover_balls (half_pos hR)
  let I := hs.toFinset
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (miss_nonneg _) _)) hcost).comp
      (tendsto_add_atTop_nat 1)
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  rw [← mul_zero (I.card:ℝ)]
  refine ge_of_tendsto' ((tendsto_const_nhds (x := (I.card:ℝ))).mul ht) ?_
  intro n
  let r := R / (5000:ℝ)^(n+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  obtain ⟨t,hcount,hsub⟩ := hk.cover I _ (half_pos hR) (n+1)
  have hsub' : recurring R A l ⊆ ⋃ z ∈ t, passes z r R l := by
    rintro f ⟨y,hy,hh⟩
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hc hy)
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hsub
      (mem_iUnion₂.mpr ⟨x,hs.mem_toFinset.mpr hx,ball_subset_closedBall hx'⟩))
    refine mem_iUnion₂.mpr ⟨z,hz,hh r hr hr' z ?_⟩
    rw [mem_closedBall] at hz'
    exact hz'.trans_eq (by unfold r; ring)
  refine (measureReal_mono hsub' (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le t _).trans ?_)
  have hbound (z : ℂ) (_ : z ∈ t) := hl.bound hB z hr n
    (show R = 5000^(n+1)*r by unfold r; rw [mul_div_cancel₀ _ (by positivity)])
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  change (t.card:ℝ) * _ ≤ (I.card:ℝ) * ((k:ℝ)*miss (P.prod P)^l.length)^(n+1)
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg
    (pow_nonneg (miss_nonneg _) _) _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
