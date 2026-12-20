import Conjectures.BrownianBuriedPoints.Clock.Projection
import Conjectures.BrownianBuriedPoints.Clock.Delete

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

lemma exists_closed {K : Set β} (hk : IsCompact K) {R : α → β → Prop}
    (hr : IsClosed {p : α × β | R p.1 p.2}) :
    IsClosed {x | ∃ t ∈ K, R x t} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hs : ({x} : Set α) ×ˢ K ⊆ {p : α × β | R p.1 p.2}ᶜ := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change y = x at hy
    subst y
    exact fun h => hx ⟨t,ht,h⟩
  obtain ⟨U,V,hu,_,hu',hv',hsub⟩ := generalized_tube_lemma
    isCompact_singleton hk hr.isOpen_compl hs
  refine ⟨U,?_,hu,hu' rfl⟩
  rintro y hy ⟨t,ht,h⟩
  exact hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,hv' ht⟩) h

def rest (a b : ℝ) := Icc (0:ℝ) a ∪ Icc b 1
def exterior (f : Ω) (a b : ℝ) := X f '' rest a b
def segment (f : Ω) (a b : ℝ) := X f '' Icc a b

variable {f g : Ω} {a b t : ℝ} {x y : ℂ}

lemma compact_rest (a b : ℝ) : IsCompact (rest a b) := isCompact_Icc.union isCompact_Icc
lemma compact_exterior (f : Ω) (a b : ℝ) : IsCompact (exterior f a b) :=
  (compact_rest a b).image (continuous_X _)
lemma compact_segment (f : Ω) (a b : ℝ) : IsCompact (segment f a b) :=
  isCompact_Icc.image (continuous_X _)

lemma segment_closed {F₀ : α → Ω} {Y : α → ℂ} {K : Set ℝ}
    (hf : Continuous F₀) (hy : Continuous Y) (hk : IsCompact K) :
    IsClosed {p | Y p ∈ X (F₀ p) '' K} := by
  apply exists_closed (R := fun p t => X (F₀ p) t = Y p) hk
  exact isClosed_eq (path_joint.comp ((hf.comp continuous_fst).prodMk continuous_snd))
    (hy.comp continuous_fst)

lemma joined (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : Ω) :
    T f 1 = exterior f a b ∪ segment f a b := by
  unfold exterior segment T
  rw [← image_union]
  congr 1
  ext t
  simp only [rest,mem_union,mem_Icc]
  constructor
  · intro h
    rcases le_total t a with h'|h'
    · exact .inl (.inl ⟨h.1,h'⟩)
    rcases le_total b t with h''|h''
    · exact .inl (.inr ⟨h'',h.2⟩)
    exact .inr ⟨h',h''⟩
  rintro ((h|h)|h)
  · exact ⟨h.1,h.2.trans (hab.trans hb)⟩
  · exact ⟨(ha.trans hab).trans h.1,h.2⟩
  exact ⟨ha.trans h.1,h.2.trans hb⟩

lemma enters (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : x ∉ segment f a b) (hy : y ∈ RClass (T f 1) x) (hw : y ∈ segment f a b) :
    ∃ t ∈ Icc a b, X f t ∈ RClass (exterior f a b) x := by
  rw [joined ha hab hb] at hy
  rcases cut_window (compact_exterior _ _ _).isClosed (compact_segment _ _ _) hx hy with
    ⟨_,h,⟨t,ht,rfl⟩⟩|h
  · exact ⟨t,ht,h⟩
  obtain ⟨t,ht,rfl⟩ := hw
  exact ⟨t,ht,h⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
