import Conjectures.BrownianBuriedPoints.FiniteArms.Scales

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {i j : ℕ} {z : ℂ} {a b : ℝ} {f g : Ω}

lemma prefix_escape (hf : X f 0 = 0) (hz : ‖z‖ < a)
    (hh : f ∈ hits (rim a) z) (ha : a < 1)
    (h : paste (first (rim a) z f) f g ∈ AnnulusHitOuter b 1 z) :
    f ∈ AnnulusHitOuter b a z := by
  let t := first (rim a) z f
  have he : ‖z + X f t‖ = a := (first_mem (rim_closed _) hh).2
  obtain ⟨u,hu0,hs,hu⟩ := h
  have ht : 0 < (t:ℝ) := by
    by_contra! hn
    rw [le_antisymm hn t.2,hf,add_zero] at he
    exact hz.ne he
  have htu : (t:ℝ) ≤ u := by
    by_contra! hn
    rw [X_paste_before hn.le] at hu
    exact ((before_rim hf hz u ⟨hu0.le,hn⟩).trans ha).ne hu
  refine ⟨t,ht,?_,he⟩
  intro s hst
  have hlo := (hs s ⟨hst.1,hst.2.trans_le htu⟩).1
  rw [X_paste_before hst.2.le] at hlo
  exact ⟨hlo,before_rim hf hz _ hst⟩

lemma paste_drop (hf : X f 0 = 0) (hz : ‖z‖ < ρ i)
    (hh : f ∈ hits (rim (ρ i)) z) (hg : X g 0 = 0)
    (hh' : g ∈ hits (rim 1) (z + X f (first (rim (ρ i)) z f)))
    (h : paste (first (rim (ρ i)) z f) f g ∈ dropAt z i) :
    g ∈ dropAt (z + X f (first (rim (ρ i)) z f)) i := by
  refine ⟨?_,fun h' => h.2 ((paste_goal hf hz hh le_rfl (rho_lt i) hg hh').mpr h')⟩
  cases i with
  | zero => exact mem_univ _
  | succ i => exact (paste_goal hf hz hh (rho_anti.antitone (Nat.le_succ i))
      (rho_lt i) hg hh').mp h.1

/-- To fail for the first time at i and also escape at j, the initial segment from j
to i must already escape. No restriction on the subsequent overshoot is needed. -/
lemma charge (hB : IsBrownianReal (fun t (x : F) => x t) P) (hij : i ≤ j) :
    (P.prod P).real (clean j ∩ dropAt (ρ j) i) ≤
      1/(((j-i:ℕ):ℝ)+1) * cost (P.prod P) i := by
  rcases hij.eq_or_lt with h|h
  · subst j
    rw [Nat.sub_self,Nat.cast_zero,zero_add,div_one,one_mul]
    exact (measureReal_mono inter_subset_right).trans_eq (drop_value hB (rho_abs i).le)
  let z : ℂ := ρ j
  have hz : ‖z‖ < ρ i := (rho_abs j).trans_lt (rho_anti h)
  have hm : NullMeasurableSet (clean j ∩ dropAt z i) (P.prod P) :=
    (upperMeas (rho_one (j+1)) z).nullMeasurableSet.inter
      ((check_meas _ _ _).diff (check_meas _ _ _))
  rw [← portion_value hB h]
  refine upper_section (law hB hz) hm (upperMeas (rho_anti (show i < j+1 by omega)) z)
    (cost_nn _ _) ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh
  let w := z + X f (first (rim (ρ i)) z f)
  have hw : ‖w‖ = ρ i := (first_mem (rim_closed _) hh).2
  refine ⟨le_trans (outer_mono ?_) (drop_value hB hw.le).le,fun hn =>
    Eventually.of_forall fun _ hg => hn (prefix_escape hf hz hh (rho_one _) hg.1)⟩
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB (hw.trans_lt (rho_one _))] with g hg hh'
  exact fun he => paste_drop hf hz hh hg hh' he.2

lemma split_checks (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (z : ℂ) (N : ℕ) :
    μ.real E ≤ μ.real (E ∩ check z N) + ∑ i ∈ Finset.range N, μ.real (E ∩ dropAt z i) := by
  induction N with
  | zero => simp [check]
  | succ N ih =>
    have hsub : E ∩ check z N ⊆ (E ∩ check z (N+1)) ∪ (E ∩ dropAt z N) := by
      intro f hf
      by_cases h : f ∈ check z (N+1)
      · exact .inl ⟨hf.1,h⟩
      exact .inr ⟨hf.1,hf.2,h⟩
    have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [Finset.sum_range_succ]
    linarith only [ih,h]

theorem first_failure (hB : IsBrownianReal (fun t (x : F) => x t) P) (j : ℕ) :
    1/((j:ℝ)+3) ≤ joint (P.prod P) j +
      ∑ i ∈ Finset.range (j+1), 1/(((j-i:ℕ):ℝ)+1) * cost (P.prod P) i := by
  rw [← clean_value hB]
  exact (split_checks _ _ _ _).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun _ hi => charge hB (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))))

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
