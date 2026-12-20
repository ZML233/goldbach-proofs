import Conjectures.BrownianBuriedPoints.InfiniteArms.Cut
import Conjectures.BrownianBuriedPoints.FiniteArms.Marks

/-
SPDX-License-Identifier: Apache-2.0
Adapts FiniteContact.Rescale and FiniteContact.Links to deletion of
fewer than a fixed number of points.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

private lemma finite_chain {m : ℕ} {L : Links} {S : Set ℂ} {n : ℕ}
    (h : ∀ k < n, mark m L (rad n k) S)
    (F : Finset ℂ) (hF : F.card < m) (j : ℕ) (hj : j < n) :
    ∃ C ⊆ S \ (F : Set ℂ), IsPreconnected C ∧
      (∃ x ∈ C, ‖x‖ ≤ rad n 0) ∧ ∃ D ⊆ C, L.witness (rad n j) D := by
  induction j with
  | zero =>
    obtain ⟨C,hc,hw⟩ := h 0 hj F hF
    exact ⟨C,hc,L.connected _ _ hw,L.inner _ _ hw,C,Subset.rfl,hw⟩
  | succ j ih =>
    obtain ⟨C,hc,hpc,⟨x,hx,hx'⟩,D,hd,hw⟩ := ih (by omega)
    obtain ⟨E,he,hew⟩ := h (j+1) hj F hF
    have hev := hew
    rw [rad_succ] at hev
    obtain ⟨u,hu,hu'⟩ := L.meet _ _ _ hw hev
    exact ⟨C ∪ E,union_subset hc he,hpc.union' ⟨u,hd hu,hu'⟩ (L.connected _ _ hew),
      ⟨x,Or.inl hx,hx'⟩,E,subset_union_right,hew⟩

theorem finite_arms {m : ℕ} {L : Links} {n : ℕ} (hn : 2 ≤ n) {f : Ω}
    (hf : f ∈ hits (rim 1) 0)
    (h : f ∈ ticket (fun i => mark m L (rad n i)) (Finset.range n) 0) :
    f ∈ arms ((1/2:ℝ)^n) m := by
  have h0 : 0 ≤ stop f := (InfiniteArmsAux.first_stop f) ▸ (first (rim 1) 0 f).2
  have he : rad n (n-1) = 1/2 := by
    have he' := rad_succ n (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),rad_top] at he'
    linarith
  have hr : (1/2:ℝ)^n < 1/2 := by
    rw [← rad_zero, ← he]
    exact rad_mono _ (by omega)
  have hd : Disjoint (Metric.sphere (0:ℂ) ((1/2:ℝ)^n)) (Metric.sphere 0 (1/2)) :=
    disjoint_left.mpr fun _ h1 h2 => hr.ne ((Metric.mem_sphere.mp h1).symm.trans
      (Metric.mem_sphere.mp h2))
  change arc (X f '' Icc 0 (stop f)) _ _ m
  by_contra hn'
  obtain ⟨F,hF,U,V,hu,hv,hd',hcov,hA,hB⟩ :=
    (peano_menger_closed (continuous_X f) h0 Metric.isClosed_sphere Metric.isClosed_sphere hd m).mp hn'
  have hall := ticket_at_stop (M := fun i => mark m L (rad n i)) (fun i => survives_mono _ _) hf h
  obtain ⟨C,hc,hpc,⟨x,hx,hx'⟩,D,hD,hw⟩ := finite_chain (m := m) (L := L) (n := n) (S := T f (stop f))
    (fun i hi => hall i (Finset.mem_range.mpr hi)) F hF (n-1) (by omega)
  obtain ⟨y,hy,hy'⟩ := L.outer _ _ hw
  rw [he] at hy'
  rw [rad_zero] at hx'
  have iv := hpc.intermediate_value hx (hD hy) continuous_norm.continuousOn
  obtain ⟨a,ha,ha'⟩ := iv (show (1/2:ℝ)^n ∈ Icc ‖x‖ ‖y‖ from ⟨hx',hr.le.trans hy'⟩)
  obtain ⟨b,hb,hb'⟩ := iv (show (1/2:ℝ) ∈ Icc ‖x‖ ‖y‖ from ⟨hx'.trans hr.le,hy'⟩)
  have hcu := hpc.subset_left_of_subset_union hu hv hd' (hc.trans hcov)
    ⟨a,ha,hA ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact ha',hc ha⟩⟩
  exact disjoint_left.mp hd' (hcu hb) (hB ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact hb',hc hb⟩)

theorem compare_marks {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {m : ℕ} {L : Links} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : frequent m L (P.prod P) p)
    (n : ℕ) (hn : 2 ≤ n) :
    Walk.success p n 1 ≤ (P.prod P).real (arms ((1/2:ℝ)^n) m) := by
  have ht : ∀ k < n, ∀ w : ℂ, ‖w‖ = rad n k →
      p/2 ≤ (P.prod P).real (trial (mark m L (rad n k)) (rad n k) w) := by
    intro k hk
    have h := rad_le (show k+1 ≤ n from hk)
    rw [rad_succ] at h
    exact hu _ (rad_pos _ _) (by linarith)
  refine (marked_probability hB (M := fun i => mark m L (rad n i)) (fun i => survives_mono _ _)
    (show 0 < n by omega) hp hp' ht).trans (outer_mono ?_)
  filter_upwards [reach hB (show ‖(0:ℂ)‖ < 1 by simp)] with f hf
  exact fun h => finite_arms (m := m) (L := L) hn hf h


theorem walk_lower {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ n : ℕ, 2 ≤ n →
      Walk.success p n 1 ≤ (P.prod P).real (arms ((1/2:ℝ)^n) m) := by
  obtain ⟨p,hp,hp',hu⟩ := marks_exist hB m
  exact ⟨p,hp,hp',compare_marks hB hp hp' hu⟩

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
