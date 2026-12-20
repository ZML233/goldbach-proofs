import Conjectures.BrownianBuriedPoints.FiniteContact.Amplify
import Conjectures.BrownianBuriedPoints.FiniteContact.Topology

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance, FrozenTargets,
Splice and Intersection, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube FrozenTargets
noncomputable section

/-- At one radius a link specifies the possible connected witnesses.
The overlap condition makes consecutive links concatenate. -/
structure Links where
  witness : ℝ → Set ℂ → Prop
  connected : ∀ r C, witness r C → IsPreconnected C
  inner : ∀ r C, witness r C → ∃ x ∈ C, ‖x‖ ≤ r
  outer : ∀ r C, witness r C → ∃ x ∈ C, r ≤ ‖x‖
  meet : ∀ r C D, witness r C → witness (2*r) D → (C ∩ D).Nonempty

def Links.mark (L : Links) (r : ℝ) (S : Set ℂ) : Prop :=
  ∀ F : Finset ℂ, ∃ C ⊆ S \ (F : Set ℂ), L.witness r C

lemma Links.mono (L : Links) (r : ℝ) : Monotone (L.mark r) := by
  intro S S' hsub h F
  obtain ⟨C,hs,hc⟩ := h F
  exact ⟨C,hs.trans (sdiff_subset_sdiff hsub Subset.rfl),hc⟩

def Links.uniform (L : Links) (μ : Measure Ω) (p : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∀ z : ℂ, ‖z‖ = r →
    p/2 ≤ μ.real (trial (L.mark r) r z)

def stop (f : Ω) := sInf {t : ℝ | 0 ≤ t ∧ ‖X f t‖ = 1}
def arms (r : ℝ) (m : ℕ) : Set Ω :=
  {f | arc (T f (stop f)) (Metric.sphere 0 r) (Metric.sphere 0 (1/2)) m}

private lemma first_eq_stop {f : Ω} (hf : f ∈ hits (rim 1) 0) :
    (first (rim 1) 0 f : ℝ) = stop f := by
  have h := first_mem (rim_closed 1) hf
  have h0 : 0 ≤ sInf (times (rim 1) 0 f) := le_csInf hf (fun _ h' => h'.1)
  rw [first,Real.coe_toNNReal _ h0]
  simp [times,rim,stop]

lemma ticket_at_stop {M : Marks} (hm : ∀ i, Monotone (M i))
    {f : Ω} (hf : f ∈ hits (rim 1) 0) {D : Finset ℕ} (h : f ∈ ticket M D 0) :
    ∀ i ∈ D, M i (T f (stop f)) := by
  obtain ⟨t,_,hs,ht⟩ := h
  have he := first_mem (rim_closed 1) hf
  rw [first_eq_stop hf] at he
  have hle : t ≤ stop f := le_of_not_gt fun hl =>
    (hs _ ⟨he.1,hl⟩).ne he.2
  intro i hi
  apply hm i _ (ht i hi)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,⟨hu.1,hu.2.trans hle⟩,by simp⟩

private lemma link_chain {L : Links} {S : Set ℂ} {n : ℕ}
    (h : ∀ k < n, L.mark (rad n k) S)
    (F : Finset ℂ) (j : ℕ) (hj : j < n) :
    ∃ C ⊆ S \ (F : Set ℂ), IsPreconnected C ∧
      (∃ x ∈ C, ‖x‖ ≤ rad n 0) ∧ ∃ D ⊆ C, L.witness (rad n j) D := by
  induction j with
  | zero =>
    obtain ⟨C,hc,hw⟩ := h 0 hj F
    exact ⟨C,hc,L.connected _ _ hw,L.inner _ _ hw,C,Subset.rfl,hw⟩
  | succ j ih =>
    obtain ⟨C,hc,hpc,⟨x,hx,hx'⟩,D,hd,hw⟩ := ih (by omega)
    obtain ⟨E,he,hew⟩ := h (j+1) hj F
    have hev := hew
    rw [rad_succ] at hev
    obtain ⟨u,hu,hu'⟩ := L.meet _ _ _ hw hev
    exact ⟨C ∪ E,union_subset hc he,hpc.union' ⟨u,hd hu,hu'⟩ (L.connected _ _ hew),
      ⟨x,Or.inl hx,hx'⟩,E,subset_union_right,hew⟩

theorem links_give_arms {L : Links} {n : ℕ} (hn : 2 ≤ n) {f : Ω}
    (hf : f ∈ hits (rim 1) 0)
    (h : f ∈ ticket (fun i => L.mark (rad n i)) (Finset.range n) 0) (m : ℕ) :
    f ∈ arms ((1/2:ℝ)^n) m := by
  have h0 : 0 ≤ stop f := (first_eq_stop hf) ▸ (first (rim 1) 0 f).2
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
  obtain ⟨F,_,U,V,hu,hv,hd',hcov,hA,hB⟩ :=
    (peano_menger_closed (continuous_X f) h0 Metric.isClosed_sphere Metric.isClosed_sphere hd m).mp hn'
  have hall := ticket_at_stop (fun i => L.mono (rad n i)) hf h
  obtain ⟨C,hc,hpc,⟨x,hx,hx'⟩,D,hD,hw⟩ := link_chain (L := L) (n := n) (S := T f (stop f))
    (fun i hi => hall i (Finset.mem_range.mpr hi)) F (n-1) (by omega)
  obtain ⟨y,hy,hy'⟩ := L.outer _ _ hw
  rw [he] at hy'
  rw [rad_zero] at hx'
  have iv := hpc.intermediate_value hx (hD hy) continuous_norm.continuousOn
  obtain ⟨a,ha,ha'⟩ := iv (show (1/2:ℝ)^n ∈ Icc ‖x‖ ‖y‖ from ⟨hx',hr.le.trans hy'⟩)
  obtain ⟨b,hb,hb'⟩ := iv (show (1/2:ℝ) ∈ Icc ‖x‖ ‖y‖ from ⟨hx'.trans hr.le,hy'⟩)
  have hcu := hpc.subset_left_of_subset_union hu hv hd' (hc.trans hcov)
    ⟨a,ha,hA ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact ha',hc ha⟩⟩
  exact disjoint_left.mp hd' (hcu hb) (hB ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact hb',hc hb⟩)

theorem amplify {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {L : Links} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : L.uniform (P.prod P) p)
    (n : ℕ) (hn : 2 ≤ n) :
    Walk.success p n 1 ≤ (P.prod P).real {f | ∀ m, f ∈ arms ((1/2:ℝ)^n) m} := by
  have ht : ∀ k < n, ∀ w : ℂ, ‖w‖ = rad n k →
      p/2 ≤ (P.prod P).real (trial (L.mark (rad n k)) (rad n k) w) := by
    intro k hk
    have h := rad_le (show k+1 ≤ n from hk)
    rw [rad_succ] at h
    exact hu _ (rad_pos _ _) (by linarith)
  refine (marked_probability hB (M := fun i => L.mark (rad n i)) (fun i => L.mono _)
    (show 0 < n by omega) hp hp' ht).trans (outer_mono ?_)
  filter_upwards [reach hB (show ‖(0:ℂ)‖ < 1 by simp)] with f hf
  exact fun h => links_give_arms (L := L) hn hf h

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
