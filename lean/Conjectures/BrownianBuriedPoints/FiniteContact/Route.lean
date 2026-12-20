import Conjectures.BrownianBuriedPoints.FiniteContact.Layout

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase
noncomputable section

def present (Q : Set ℂ → Prop) (S : Set ℂ) :=
  ∀ F : Finset ℂ, ∃ C ⊆ S \ (F : Set ℂ), Q C

inductive Plan (μ : Measure Ω) : (Set ℂ → Prop) → Prop
  | one (A : Tile μ) (s : ℝ) (hs : s ∈ Icc (1:ℝ) 2) : Plan μ (present (A.piece s))
  | combine {Q R H : Set ℂ → Prop} (q : Plan μ Q) (r : Plan μ R)
      (h : ∀ S, Q S → R S → H S) : Plan μ H

variable {μ : Measure Ω}

lemma Tile.info {A : Tile μ} {s : ℝ} {C : Set ℂ} (h : A.piece s C) (hs : 0 < s) :
    IsPreconnected C ∧ ∃ z ∈ C, s/2 < ‖z‖ ∧ ‖z‖ < s := by
  obtain ⟨x,hx,D,_,hd,hbd,rfl⟩ := h
  obtain ⟨z,hz⟩ := hd.1
  refine ⟨hd.2.image _ (by fun_prop),_,mem_image_of_mem _ hz,?_⟩
  have hm := A.safe _ hx z (hbd hz)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  constructor
  · linarith [mul_lt_mul_of_pos_left hm.1 hs]
  · exact mul_lt_of_lt_one_right hs hm.2

def Layout.route (L : Layout μ) (s t : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ (∃ D ⊆ C, L.A.piece s D) ∧ ∃ E ⊆ C, L.B.piece t E

lemma Layout.touch (L : Layout μ) (s : ℝ) (C D : Set ℂ)
    (h : L.A.piece s C) (h' : L.B.piece s D) : (C ∩ D).Nonempty :=
  L.meet.self_of_nhds s C D h (by rwa [one_mul])

lemma Layout.short (L : Layout μ) {s t : ℝ} (hs : s ∈ Icc (1:ℝ) 2)
    (ht : t ∈ Icc (1:ℝ) 2)
    (hm : ∀ C D, L.A.piece s C → L.B.piece t D → (C ∩ D).Nonempty) :
    Plan μ (present (L.route s t)) := by
  refine .combine (.one L.A s hs) (.one L.B t ht) ?_
  intro S h h' F
  obtain ⟨C,hc,hpc⟩ := h F
  obtain ⟨D,hd,hpd⟩ := h' F
  exact ⟨C ∪ D,union_subset hc hd,
    (Tile.info hpc (by linarith [hs.1])).1.union' (hm C D hpc hpd)
      (Tile.info hpd (by linarith [ht.1])).1,
    ⟨C,subset_union_left,hpc⟩,D,subset_union_right,hpd⟩

lemma Layout.join (L : Layout μ) (s t u : ℝ)
    (h : Plan μ (present (L.route s t))) (h' : Plan μ (present (L.route t u))) :
    Plan μ (present (L.route s u)) := by
  refine .combine h h' ?_
  intro S hs hu F
  obtain ⟨C,hc,hpc,⟨A,ha,ha'⟩,B,hb,hb'⟩ := hs F
  obtain ⟨D,hd,hpd,⟨E,he,he'⟩,G,hg,hg'⟩ := hu F
  obtain ⟨z,hz,hz'⟩ := L.touch _ _ _ he' hb'
  exact ⟨C ∪ D,union_subset hc hd,hpc.union' ⟨z,hb hz',he hz⟩ hpd,
    ⟨A,ha.trans subset_union_left,ha'⟩,G,hg.trans subset_union_right,hg'⟩

lemma Layout.chain (L : Layout μ) : Plan μ (present (L.route 1 2)) := by
  refine (isPreconnected_Icc (a := (1:ℝ)) (b := 2)).induction₂'
    (fun s t => Plan μ (present (L.route s t))) ?_
    (fun s t u _ _ _ => L.join s t u) (by simp) (by simp)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have h1 : Tendsto (fun t : ℝ => t/x) (𝓝 x) (𝓝 1) := by
    simpa [ContinuousAt,Pi.div_def,div_self hx0.ne'] using (continuousAt_id (x := x)).div_const x
  have h2 : Tendsto (fun t : ℝ => x/t) (𝓝 x) (𝓝 1) := by
    simpa [ContinuousAt,Pi.div_def,div_self hx0.ne'] using
      (continuousAt_const (y := x)).div (continuousAt_id (x := x)) hx0.ne'
  filter_upwards [self_mem_nhdsWithin,(h1.eventually L.meet).filter_mono nhdsWithin_le_nhds,
    (h2.eventually L.meet).filter_mono nhdsWithin_le_nhds] with t ht h h'
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  exact ⟨L.short hx ht (by simpa only [div_mul_cancel₀ _ hx0.ne'] using h x),
    L.short ht hx (by simpa only [div_mul_cancel₀ _ ht0.ne'] using h' t)⟩

def Layout.links (L : Layout μ) : Links where
  witness r C := 0 < r ∧ L.route r (2*r) C
  connected _ _ h := h.2.1
  inner _ _ h := by
    obtain ⟨D,hd,hp⟩ := h.2.2.1
    obtain ⟨z,hz,_,hz'⟩ := (Tile.info hp h.1).2
    exact ⟨z,hd hz,hz'.le⟩
  outer _ _ h := by
    obtain ⟨D,hd,hp⟩ := h.2.2.2
    obtain ⟨z,hz,hz',_⟩ := (Tile.info hp (by linarith [h.1])).2
    exact ⟨z,hd hz,by linarith⟩
  meet _ _ _ h h' := by
    obtain ⟨C,hc,hpc⟩ := h.2.2.2
    obtain ⟨D,hd,hpd⟩ := h'.2.2.1
    obtain ⟨z,hz,hz'⟩ := L.touch _ _ _ hpd hpc
    exact ⟨z,hc hz',hd hz⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
