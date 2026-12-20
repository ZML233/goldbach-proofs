import Conjectures.BrownianBuriedPoints.FiniteArms.Passage

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

/-- The requested local event can precede any feasible continuation. -/
def Can (μ : Measure Ω) (Q : Set ℂ → Prop) :=
  ∀ R : Set ℂ → Prop, Monotone R → Feasible μ R → Feasible μ (fun S => Q S ∧ R S)

def containsPiece (Q : Set ℂ → Prop) (S : Set ℂ) := ∃ C ⊆ S, Q C

def survives (m : ℕ) (Q : Set ℂ → Prop) (S : Set ℂ) :=
  ∀ F : Finset ℂ, F.card < m → ∃ C ⊆ S \ (F : Set ℂ), Q C

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q H G : Set ℂ → Prop} {U A B : Set ℂ} {m : ℕ}

lemma survives_mono (m : ℕ) (Q : Set ℂ → Prop) : Monotone (survives m Q) := by
  intro S T hs h F hf
  obtain ⟨C,hc,hq⟩ := h F hf
  exact ⟨C,hc.trans (sdiff_subset_sdiff hs Subset.rfl),hq⟩

lemma Can.combine (hq : Can μ Q) (hh : Can μ H) (hm : Monotone H)
    (he : ∀ S, Q S → H S → G S) : Can μ G := by
  intro R hr hf
  have hm' : Monotone (fun S => H S ∧ R S) := fun _ _ hs h => ⟨hm hs h.1,hr hs h.2⟩
  exact (hq _ hm' (hh _ hr hf)).mono fun S h => ⟨he S h.1 h.2.1,h.2.2⟩

lemma can_piece (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : U ⊆ band) (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : IsOpen A) (hb : IsOpen B) (hx : (U ∩ A).Nonempty) (hy : (U ∩ B).Nonempty)
    (he : ∀ C ⊆ U, IsCompact C → IsPreconnected C → (C ∩ A).Nonempty →
      (C ∩ B).Nonempty → Q C) : Can (P.prod P) (containsPiece Q) := by
  intro R hm hf
  obtain ⟨x,hx,hax⟩ := hx
  obtain ⟨y,hy,hby⟩ := hy
  have hstart : along (P.prod P) U B R y := by
    obtain ⟨p,hp,hp'⟩ := hf y (hu hy)
    refine ⟨p,hp,?_⟩
    filter_upwards [hp',ho.mem_nhds hy,hb.mem_nhds hby] with w hw hwu hwb
    refine hw.trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB] with f h0
    rintro ⟨hup,t,ht,hs,hr,hend⟩
    refine ⟨hup,t,ht,hs,⟨⟨{w},?_,isCompact_singleton,isPreconnected_singleton,
      singleton_subset_iff.mpr hwu,rfl,w,rfl,hwb⟩,hr⟩,hend⟩
    exact singleton_subset_iff.mpr ⟨0,⟨le_rfl,ht⟩,by simp [h0]⟩
  obtain ⟨p,hp,hp'⟩ := move_along hB hu hm ho hc hy hstart x hx
  refine propagate hB ?_ (hu hx) ⟨p,hp,?_⟩
  · rintro S T hst ⟨⟨C,hc',hq⟩,hr⟩
    exact ⟨⟨C,hc'.trans hst,hq⟩,hm hst hr⟩
  filter_upwards [hp',ha.mem_nhds hax] with w hw hwa
  refine hw.trans (measureReal_mono ?_)
  rintro f ⟨hup,t,ht,hs,⟨⟨C,hc',hk,hp'',hs',hw',hb'⟩,hr⟩,hend⟩
  exact ⟨hup,t,ht,hs,⟨⟨C,hc',he C hs' hk hp'' ⟨w,hw',hwa⟩ hb'⟩,hr⟩,hend⟩

/-- Use alternate halves of a strip for successive pieces. If one is hit
by the deleted set, discard one point and apply induction in the other half. -/
lemma can_many (Q : Set ℂ → Prop) (v : ℂ → ℝ) (d : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ d →
      Can μ (containsPiece (fun C => Q C ∧ ∀ x ∈ C, t/2 < v x ∧ v x < t)))
    (m : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ d) :
    Can μ (survives m (fun C => Q C ∧ ∀ x ∈ C, v x < t)) := by
  classical
  induction m generalizing t with
  | zero =>
    intro R _ hf
    exact hf.mono fun _ hr => ⟨fun F hF => (Nat.not_lt_zero _ hF).elim,hr⟩
  | succ m ih =>
    apply (h t ht ht').combine (ih (t/2) (half_pos ht) ((half_lt_self ht).le.trans ht'))
      (survives_mono _ _)
    rintro S ⟨C,hC,hq,hv⟩ h' F hF
    by_cases hhit : ∃ x ∈ C, x ∈ F
    · obtain ⟨x,hx,hx'⟩ := hhit
      obtain ⟨D,hD,hq',hw⟩ := h' (F.erase x) (by
        rw [Finset.card_erase_of_mem hx']; have := Finset.card_pos.mpr ⟨x,hx'⟩; omega)
      refine ⟨D,?_,hq',fun y hy => (hw y hy).trans (half_lt_self ht)⟩
      intro y hy
      have hne : y ≠ x := fun he => (hw y hy).not_ge (he.symm ▸ (hv x hx).1.le)
      exact ⟨(hD hy).1,fun hy' => (hD hy).2 (Finset.mem_erase.mpr ⟨hne,hy'⟩)⟩
    exact ⟨C,fun x hx => ⟨hC hx,fun h' => hhit ⟨x,hx,h'⟩⟩,hq,fun x hx => (hv x hx).2⟩

theorem can_survive (Q : Set ℂ → Prop) (v : ℂ → ℝ) {d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → t ≤ d →
      Can μ (containsPiece (fun C => Q C ∧ ∀ x ∈ C, t/2 < v x ∧ v x < t)))
    (m : ℕ) : Can μ (survives m Q) := by
  intro R hm hf
  apply (can_many Q v d h m d hd le_rfl R hm hf).mono
  rintro S ⟨hs,hr⟩
  refine ⟨?_,hr⟩
  intro F hF
  obtain ⟨C,hc,hq,_⟩ := hs F hF
  exact ⟨C,hc,hq⟩

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
