import Conjectures.BookProblems.BookProblem428.Base

open Set
namespace Squares428
variable {X : Type} [TopologicalSpace X]

theorem rectangles (s : O → Step X) (h : FiberSequence s)
    (hf : ∀ a, IsCompact (s a).K ∧ (s a).K.Nonempty ∧
      ∀ V : Set X, IsOpen V → (s a).K ⊆ V → Limit a → ∃ b < a, ∃ G ∈ Boxes s b,
      (s a).x ∈ G ∧ G ∩ (s a).H ⊆ V)
    (hd : ∃ D : Set (X × X), IsOpen D ∧ Cloud s ⊆ D ∧ ∀ x y, (x,y) ∈ D → (y,x) ∉ D) :
    ∃ U V W, Rects s U V W := by
  obtain ⟨D, od, cd, sd⟩ := hd
  have rect (a : O) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      {(s a).x} ⊆ U ∧ (s a).K ⊆ V ∧ U ×ˢ V ⊆ D := by
    apply generalized_tube_lemma isCompact_singleton (hf a).1 od
    intro p hp
    exact cd ⟨a,hp.1,hp.2⟩
  choose U V _ ov ux vk inc using rect
  choose W ow kw wt using fun a => h.refines a (V a) (ov a) (vk a)
  have xu (a : O) : (s a).x ∈ U a := ux a (mem_singleton _)
  refine ⟨U,V,W,ow,xu,kw,?_,?_,fun a => (hf a).2.2 _ (ov a) (vk a)⟩
  · intro a b h1 h2
    exact sd _ _ (inc a (show ((s a).x,(s b).x) ∈ U a ×ˢ V a from ⟨xu a,h1⟩))
      (inc b ⟨xu b,h2⟩)
  · intro a b hb y hy hyw
    rw [h.fiber a] at hy
    apply wt b (s a).x y _ hyw
    exact fun T hT => hy.2 T (mem_iUnion₂.mpr ⟨b,hb,hT⟩)

end Squares428
