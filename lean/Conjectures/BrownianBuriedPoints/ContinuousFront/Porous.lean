import Conjectures.BrownianBuriedPoints.ContinuousFront.DenseTip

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
  {k l n : ℕ} {b ε p R N t : ℝ} {z : ℂ}

lemma nearTest_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hR : 0 < R) (hn : 0 < n) (hN : 0 ≤ N) (hε : ε ≤ 1/32)
    (hc : diskChance (P.prod P) p ε (sizeAt (n := n) (k := l+1) R))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (b : ℝ) (z : ℂ) :
    (P.prod P).real (nearTest z b (R/5000^n) ε N (sizeAt (n := n) (k := l+1) R)) ≤
      ((1-p)^l)^n := by
  rw [← pow_mul,mul_comm l n]
  by_cases hz : z.re < b
  swap
  · simp only [nearTest,hz,false_and,ofPred_false,measureReal_empty]
    exact pow_nonneg (sub_nonneg.mpr hp') _
  have hcard : n*l < Fintype.card (Fin n × Fin (l+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hn
  exact (measureReal_mono (fun f (hf : f ∈ nearTest z b (R/5000^n) ε N (sizeAt (n := n) (k := l+1) R)) => hf.2) (measure_ne_top _ _)).trans
    (disk_bound hB hN (by linarith) (by positivity) (fun i => (size_bounds hR i).1)
      hz hc hp hp' hcard)

lemma denseTip_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hk : net k) (hR : 0 < R) (hN : 0 ≤ N) (hε : 0 < ε) (hε' : ε ≤ 1/32)
    (hc : ∀ n, diskChance (P.prod P) p ε (sizeAt (n := n) (k := l+1) R))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hcost : k * (1-p)^l < 1) (b A : ℝ) :
    (P.prod P) (denseTip b ε R N A) = 0 := by
  classical
  obtain ⟨s,_,hs,hs'⟩ := (isCompact_closedBall (0:ℂ) A).finite_cover_balls
    (by positivity : 0 < ε/2*R)
  let I := hs.toFinset
  have hcov : closedBall (0:ℂ) A ⊆ ⋃ x ∈ I, closedBall x (ε/2*R) := by
    intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hs' hz)
    exact mem_iUnion₂.mpr ⟨x,hs.mem_toFinset.mpr hx,ball_subset_closedBall hx'⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp') _)) hcost).comp
    (tendsto_add_atTop_nat 1)
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  rw [← mul_zero (I.card:ℝ)]
  refine ge_of_tendsto' ((tendsto_const_nhds (x := (I.card:ℝ))).mul ht) ?_
  intro n
  obtain ⟨v,hv,hv'⟩ := denseTip_cover hk hR hε hε' I hcov b N (n+1) (l+1)
  refine (measureReal_mono hv' (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le v _).trans ?_)
  refine (Finset.sum_le_sum (fun z (_ : z ∈ v) => nearTest_bound hB hR
    (Nat.succ_pos n) hN hε' (hc _) hp hp' b z)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  change (v.card:ℝ) * _ ≤ (I.card:ℝ) * ((k:ℝ)*(1-p)^l)^(n+1)
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)

/-- On arbitrarily small scales there is an empty disk directly to the left. -/
def holes (f : Ω) (t η : ℝ) := ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
  ∀ w ∈ T f t, η*r < dist w (X f t - r)

theorem left_holes (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) (b : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/64 ∧ ∀ᵐ f ∂P.prod P, ∀ t : ℝ,
      0 ≤ t → (X f t).re < b → (X f t).re = front f b t →
      X f t ∈ reach (T f t) (bank b) → holes f t η := by
  obtain ⟨k,hk⟩ := exists_net
  let p := (P.prod P).real framed / 2
  have hp : 0 < p := half_pos (framed_pos hB L)
  have hp' : p ≤ 1 := (half_lt_self (framed_pos hB L)).le.trans measureReal_le_one
  have hlim : Tendsto (fun l : ℕ => (k:ℝ) * (1-p)^l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp')
      (sub_lt_self _ hp)).const_mul (k:ℝ)
  obtain ⟨l,hl⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨ε,hε,hε',hc⟩ := size_chance hB (half_lt_self (framed_pos hB L)) (l+1)
  have hn : ∀ᵐ f ∂P.prod P, ∀ R : ℚ, 0 < (R:ℝ) → ∀ N A : ℕ, f ∉ denseTip b ε R N A := by
    refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun hR =>
      ae_all_iff.mpr fun N => ae_all_iff.mpr fun A => ?_
    rw [ae_iff]
    simp only [not_not]
    exact denseTip_null hB hk hR (Nat.cast_nonneg N) hε hε' (fun n => hc n R hR) hp.le hp' hl b A
  refine ⟨ε/2,half_pos hε,by linarith,?_⟩
  filter_upwards [hn,ae_sound hB b] with f hf hs t ht hb he hr δ hδ
  by_contra! h
  obtain ⟨R,hR,hR'⟩ := exists_rat_btwn (lt_min (sub_pos.mpr hb) (half_pos hδ))
  obtain ⟨N,hN⟩ := exists_nat_gt t
  obtain ⟨A,hA⟩ := exists_nat_gt (dist (X f t) 0)
  refine hf R hR N A ⟨hs,t,⟨ht,hN⟩,mem_closedBall.mpr hA.le,
    by linarith [(lt_min_iff.mp hR').1],he,hr,?_⟩
  exact fun r hr₀ hr' => h r hr₀ (by linarith [(lt_min_iff.mp hR').2])

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
