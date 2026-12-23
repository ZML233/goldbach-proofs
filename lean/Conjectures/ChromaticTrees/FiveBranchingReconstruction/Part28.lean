import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part27

/- WeaveView -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Weave
open Jet Multiset

structure View (X Y : Family) : Prop where
  cx : card X=3
  cy : card Y=3
  sx : Sized X
  sy : Sized Y
  gx : ∀ L ∈ X, TwigTree.good L
  gy : ∀ L ∈ Y, TwigTree.good L
  merged : X.sum=Y.sum
  ranges : ∀ g : ℕ → ℤ, (X.map (fun L => g L.sum)).sum=(Y.map (fun L => g L.sum)).sum
  rate : (X.map Dial.base).sum=(Y.map Dial.base).sum

variable {X Y : Family}

lemma common (h : View X Y) (L : Block) (x : L ∈ X) (y : L ∈ Y) : X=Y := by
  obtain ⟨A,rfl⟩ := exists_cons_of_mem x
  obtain ⟨B,rfl⟩ := exists_cons_of_mem y
  have u := h.cx
  have v := h.cy
  rw [card_cons] at u v
  obtain ⟨a,b,ea⟩ := card_eq_two.mp (show card A=2 by omega)
  obtain ⟨c,d,eb⟩ := card_eq_two.mp (show card B=2 by omega)
  change A=a ::ₘ b ::ₘ 0 at ea
  change B=c ::ₘ d ::ₘ 0 at eb
  subst A B
  have p := h.merged
  have q := h.rate
  simp only [map_cons,map_zero,sum_cons,sum_zero,add_zero,add_right_inj] at p q
  have w := congrArg Dial.base p
  simp only [Dial.base_add] at w
  have ga := h.gx a (by simp)
  have gb := h.gx b (by simp)
  have gc := h.gy c (by simp)
  have gd := h.gy d (by simp)
  rcases Probe.roots q w with ⟨r,s⟩|⟨r,s⟩
  · rw [Dial.base_unique ga gc r,Dial.base_unique gb gd s]
  rw [Dial.base_unique ga gd r,Dial.base_unique gb gc s,cons_swap d c]

end Weave

end LeafSplit.Atlas.Gleam
end
