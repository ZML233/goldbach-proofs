import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Visits
import Conjectures.BrownianBuriedPoints.FrozenTargets.BuriedNoSep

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

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω}

def finiteBoundary (f : Ω) := ∀ t : ℝ, 0 ≤ t → ∀ x ∈ T f t, x ∉ KSet (T f t) →
  {s ∈ Icc (0:ℝ) t | X f s = x}.Finite

/-- A single full-measure set works for all positive horizons and all exposed points. -/
theorem ae_finiteBoundary (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, finiteBoundary f := by
  obtain ⟨k,hk⟩ := exists_net
  have hlim : Tendsto (fun n : ℕ => (k:ℝ) * miss (P.prod P)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (miss_nonneg _)
      (miss_lt hB)).const_mul (k:ℝ)
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hn : ∀ᵐ f ∂P.prod P, ∀ l : List ℚ, ordered l → l.length = m →
      ∀ R : ℚ, 0 < (R:ℝ) → ∀ A : ℕ, f ∉ recurring R A l := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun hl => ae_all_iff.mpr fun he =>
      ae_all_iff.mpr fun R => ae_all_iff.mpr fun hR => ae_all_iff.mpr fun A => ?_
    rw [ae_iff]
    simp only [not_not]
    exact recurring_null hk hB hl (by rw [he]; exact hm) A hR
  filter_upwards [ae_moving hB,hn] with f hf h t _ht x hx hx'
  have h₁ : {s ∈ Ico (0:ℝ) t | X f s = x}.Finite := by
    by_contra hi
    have hi' : {s ∈ Ico (0:ℝ) t | X f s = x}.Infinite := hi
    obtain ⟨u,hu,_⟩ := hi'.nonempty
    obtain ⟨D,hD,hcard⟩ := hi'.exists_subset_card_eq m
    obtain ⟨l,hl,hl',hlen⟩ := extract_visits hf D (hu.1.trans_lt hu.2)
      (x := x) (fun _ ha => hD ha)
    obtain ⟨y,hy⟩ := Classical.byContradiction
      (show ¬¬∃ y, exposedAt f t x y from fun hn => hx' ⟨hx,hn⟩)
    obtain ⟨δ,hδ,hh⟩ := visit_scale hy hl hl'.le hx
    obtain ⟨R,hR,hR'⟩ := exists_rat_btwn hδ
    obtain ⟨A,hA⟩ := exists_nat_gt (dist x 0)
    exact h l (visits_ordered hl) (hlen.trans hcard) R hR A
      ⟨x,mem_closedBall.mpr hA.le,hh R hR hR'.le⟩
  refine (h₁.insert t).subset ?_
  rintro u ⟨hu,he⟩
  exact hu.2.eq_or_lt.imp_right (fun h' => ⟨⟨hu.1,h'⟩,he⟩)

-- Adapted from the fleet's ContinuousFront.Shared argument.
variable {q : ℝ} {d : ℂ} {U V : Set ℂ}
lemma two_sides_exposed (hq : 0 ≤ q) {D : Finset ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcov : T f q \ (D : Set ℂ) ⊆ U ∪ V)
    (h₁ : d ∈ closure (T f q ∩ U)) (h₂ : d ∈ closure (T f q ∩ V)) :
    d ∉ KSet (T f q) := by
  classical
  intro hk
  have dn {A B : Set ℂ} (ha : IsOpen A) (hab : Disjoint A B)
      (hb : d ∈ closure (T f q ∩ B)) : d ∉ A := by
    intro h
    obtain ⟨x,hx,_,hx'⟩ := mem_closure_iff.mp hb _ ha h
    exact disjoint_left.mp hab hx hx'
  have hh : FinSepSet (T f q) U V D := ⟨U,V,hU,hV,hd,hcov,inter_subset_left,inter_subset_left⟩
  obtain ⟨A,B,hA,hB,hAB,hc,ha,hb⟩ := finSepSet_erase_of_mem_KSet (continuous_X f) hq hk
    (dn hU hd h₂) (dn hV hd.symm h₁) hh
  let O := ((D.erase d : Finset ℂ) : Set ℂ)ᶜ
  have ho : IsOpen O := (D.erase d).finite_toSet.isClosed.isOpen_compl
  have hm : d ∈ O := by simp [O]
  rcases hc ⟨hk.1,hm⟩ with h | h
  · obtain ⟨x,⟨hx,hxo⟩,hx',hxv⟩ := mem_closure_iff.mp h₂ _ (hA.inter ho) ⟨h,hm⟩
    exact disjoint_left.mp hAB hx (hb ⟨hxv,hx',hxo⟩)
  obtain ⟨x,⟨hx,hxo⟩,hx',hxu⟩ := mem_closure_iff.mp h₁ _ (hB.inter ho) ⟨h,hm⟩
  exact disjoint_left.mp hAB (ha ⟨hxu,hx',hxo⟩) hx


end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
