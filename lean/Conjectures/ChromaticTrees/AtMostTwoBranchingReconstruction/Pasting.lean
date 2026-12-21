import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Join

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

variable {P Q : Finset (Fin m)} {u r : Fin m}

def Fits (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m))
    (A : Finset (Fin n)) (P : Finset (Fin m)) (x : Fin n) (u : Fin m) :=
  ∃ f : Fin n → Fin m, f x = u ∧
    (∀ a ∈ A, f a ∈ P) ∧ Set.InjOn f A ∧ (∀ b ∈ P, ∃ a ∈ A, f a = b) ∧
    (∀ a ∈ A, ∀ b ∈ A, G.Adj a b ↔ J.Adj (f a) (f b))

theorem point (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (x : Fin n) (u : Fin m) :
    Fits G J {x} {u} x u := by
  refine ⟨fun _ => u,rfl,fun _ _ => mem_singleton_self _,?_,?_,?_⟩
  · intro a ha b hb _
    exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
  · intro b hb
    exact ⟨x,mem_singleton_self _,(mem_singleton.mp hb).symm⟩
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  simp

theorem Fits.iso (h : Fits G J univ univ x u) : Nonempty (G ≃g J) := by
  obtain ⟨f,_,_,hi,hs,hg⟩ := h
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ e => hi (mem_univ _) (mem_univ _) e,?_⟩
    intro b
    obtain ⟨a,_,h⟩ := hs b (mem_univ _)
    exact ⟨a,h⟩
  exact ⟨⟨Equiv.ofBijective f hb,fun {a b} => (hg a (mem_univ _) b (mem_univ _)).symm⟩⟩

theorem Fits.glue (ht : G.IsTree) (hu : J.IsTree) (ha : Fits G J A P x u)
    (hb : Fits G J B Q y r) (h : Join G A B x y) (e : Join J P Q u r) :
    Fits G J (A ∪ B) (P ∪ Q) x u := by
  obtain ⟨f,hx,hf,hfi,hfs,hfa⟩ := ha
  obtain ⟨g,hy,hg,hgi,hgs,hga⟩ := hb
  let a := fun v => if v ∈ A then f v else g v
  have hf' (z) (hz : z ∈ A) : a z = f z := ite_eq_left hz
  have hg' (z) (hz : z ∈ B) : a z = g z :=
    ite_eq_right (Finset.disjoint_left.mp h.dj.symm hz)
  have hfg (v) (hv : v ∈ A) (w) (hw : w ∈ B) : a v ≠ a w := by
    rw [hf' _ hv,hg' _ hw]
    exact fun hh => Finset.disjoint_left.mp e.dj (hf v hv) (hh.symm ▸ hg w hw)
  have hh (v) (hv : v ∈ A) (w) (hw : w ∈ B) :
      G.Adj v w ↔ J.Adj (a v) (a w) := by
    rw [h.cross ht hv hw,hf' _ hv,hg' _ hw,e.cross hu (hf _ hv) (hg _ hw),← hx,← hy]
    exact and_congr ⟨congrArg f,hfi hv h.fst⟩ ⟨congrArg g,hgi hw h.snd⟩
  refine ⟨a,(hf' _ h.fst).trans hx,?_,?_,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · rw [hf' _ hv];exact mem_union_left _ (hf _ hv)
    rw [hg' _ hv];exact mem_union_right _ (hg _ hv)
  · intro v hv w hw ha
    rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw
    · rw [hf' _ hv,hf' _ hw] at ha;exact hfi hv hw ha
    · exact (hfg v hv w hw ha).elim
    · exact (hfg w hw v hv ha.symm).elim
    rw [hg' _ hv,hg' _ hw] at ha;exact hgi hv hw ha
  · intro b hB
    rcases mem_union.mp hB with h1|h2
    · obtain ⟨v,hv,hv'⟩ := hfs b h1
      exact ⟨v,mem_union_left _ hv,(hf' _ hv).trans hv'⟩
    obtain ⟨v,hv,hv'⟩ := hgs b h2
    exact ⟨v,mem_union_right _ hv,(hg' _ hv).trans hv'⟩
  intro v hv w hw
  rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw
  · rw [hf' _ hv,hf' _ hw];exact hfa _ hv _ hw
  · exact hh v hv w hw
  · exact ⟨fun h => ((hh w hw v hv).mp h.symm).symm,fun h => ((hh w hw v hv).mpr h.symm).symm⟩
  rw [hg' _ hv,hg' _ hw];exact hga _ hv _ hw

end
end TwigTree
