import Conjectures.BrownianBuriedPoints.FiniteContact.Limit
import Conjectures.BrownianBuriedPoints.Intersection.Tests

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
The point-counting proof follows FrozenTargets.Defs.not_arc_of_finSep.
-/

open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux
noncomputable section

lemma sample_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    (hA : 0 < μ A) {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) : ∃ x ∈ A, p x := by
  by_contra! hn
  exact hA.ne' (measure_mono_null (fun x hx => hn x hx) (ae_iff.mp h))

lemma typical_event (μ : Measure Ω) (A : Set Ω) :
    ∀ᵐ f ∂μ, f ∈ A → 0 < μ A := by
  by_cases h : μ A = 0
  · filter_upwards [show ∀ᵐ f ∂μ, f ∉ A by simpa [ae_iff] using h] with f hf
    exact fun ha => (hf ha).elim
  exact Eventually.of_forall fun _ _ => pos_of_ne_zero h

def Robust (S : Set ℂ) (Q : Set ℂ → Prop) : Prop :=
  ∀ F : Finset ℂ, ∃ C ⊆ S \ (F : Set ℂ), IsCompact C ∧ IsConnected C ∧ Q C

lemma Robust.mono {S : Set ℂ} {Q Q' : Set ℂ → Prop} (h : Robust S Q)
    (he : ∀ C, C ⊆ S → IsCompact C → IsConnected C → Q C → Q' C) : Robust S Q' := by
  intro F
  obtain ⟨C,hs,hc,hk,hq⟩ := h F
  exact ⟨C,hs,hc,hk,he C (hs.trans sdiff_subset) hc hk hq⟩

lemma Robust.split {S : Set ℂ} {Q Q' : Set ℂ → Prop}
    (h : Robust S fun C => Q C ∨ Q' C) : Robust S Q ∨ Robust S Q' := by
  classical
  by_cases ha : Robust S Q
  · exact .inl ha
  right
  unfold Robust at ha
  push Not at ha
  obtain ⟨G,hG⟩ := ha
  intro F
  obtain ⟨C,hs,hc,hk,hq⟩ := h (F ∪ G)
  simp only [Finset.coe_union] at hs
  have hs' : C ⊆ S \ (G : Set ℂ) := fun x hx => ⟨(hs hx).1,fun h => (hs hx).2 (.inr h)⟩
  exact ⟨C,fun x hx => ⟨(hs hx).1,fun h => (hs hx).2 (.inl h)⟩,hc,hk,hq.resolve_left (hG C hs' hc hk)⟩

def PairIn (U : Set (ℂ × ℂ)) (C : Set ℂ) := ∃ x ∈ C, ∃ y ∈ C, (x,y) ∈ U

lemma robust_of_order {S : Set ℂ} {x y : ℂ} (hy : y ∈ RClass S x) (hne : x ≠ y)
    {U : Set (ℂ × ℂ)} (hu : IsOpen U) (hxy : (x,y) ∈ U) : Robust S (PairIn U) := by
  classical
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hu _ hxy
  intro F
  obtain ⟨γ,hγ,hd⟩ := hy.2.2.resolve_left hne r hr (F.card+1)
  have hex : ∃ i, ∀ p ∈ F, p ∉ γ i '' I_unit := by
    by_contra! hhit
    choose g hg hgm using hhit
    have hi : Function.Injective g := by
      intro i j hij
      by_contra hn
      exact disjoint_left.mp (hd i j hn) (hgm i) (hij ▸ hgm j)
    have hle : (Finset.univ.image g).card ≤ F.card :=
      Finset.card_le_card fun _ h => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hg i
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hle
    omega
  obtain ⟨i,hi⟩ := hex
  have hm0 : γ i 0 ∈ γ i '' I_unit := ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
  have hm1 : γ i 1 ∈ γ i '' I_unit := ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
  refine ⟨_,?_,isCompact_Icc.image_of_continuousOn (hγ i).1,
    ⟨⟨_,hm0⟩,isPreconnected_Icc.image _ (hγ i).1⟩,_,hm0,_,hm1,hsub ?_⟩
  · exact fun z hz => ⟨(hγ i).2.2.1.image_subset hz,fun hf => hi z hf hz⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact (hγ i).2.2.2

def runs (N : ℝ) (Q : Set ℂ → Prop) : Set Ω :=
  {f | T f 1 ⊆ closedBall 0 N ∧ Robust (T f 1) Q}

lemma support_pair {μ : Measure Ω} (h : 0 < μ {f | ¬BoundedOrder (T f 1)}) :
    ∃ (N : ℝ) (x y : ℂ), 0 < N ∧ x ≠ y ∧
      ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (runs N (PairIn U)) := by
  have ht : ∀ᵐ f ∂μ, ∀ n : ℕ, ∀ U ∈ countableBasis (ℂ × ℂ),
      f ∈ runs n (PairIn U) → 0 < μ (runs n (PairIn U)) :=
    ae_all_iff.mpr fun _ => (ae_ball_iff (countable_countableBasis _)).mpr fun _ _ =>
      typical_event _ _
  obtain ⟨f,hf,hf'⟩ := sample_pos h ht
  change ¬BoundedOrder (T f 1) at hf
  unfold BoundedOrder at hf
  push Not at hf
  obtain ⟨x,y,hy,hne⟩ := hf
  have hb : IsCompact (T f 1) := isCompact_Icc.image (continuous_X f)
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall 0).mp hb.isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt (max r 0)
  refine ⟨n,x,y,(lt_of_le_of_lt (le_max_right r 0) hn),hne,?_⟩
  intro U hu hxy
  obtain ⟨V,hv,hxy',hvu⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hxy hu
  apply lt_of_lt_of_le (hf' n V hv ⟨hr.trans (closedBall_subset_closedBall
    ((le_max_left _ _).trans hn.le)),robust_of_order hy hne ((isBasis_countableBasis _).isOpen hv) hxy'⟩)
  apply measure_mono
  exact fun _ h' => ⟨h'.1,h'.2.mono fun _ _ _ _ ⟨u,hu',v,hv',h⟩ =>
    ⟨u,hu',v,hv',hvu h⟩⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
