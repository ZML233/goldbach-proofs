import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Basics

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

theorem even_order (hg : Loop g) (hr : Reg g S k) (hc : Plain g S k) (hn : S.Nonempty) :
    Even (Act g S).card := by
  obtain ⟨c,pc,hc⟩ := hc
  obtain ⟨a,ha⟩ := hn
  let M := S.filter fun e => c e = c a
  have hM : PM g S M := by
    refine ⟨filter_subset _ _,?_,?_⟩
    · intro e he f hf h
      obtain ⟨he,he'⟩ := mem_filter.mp he
      obtain ⟨hf,hf'⟩ := mem_filter.mp hf
      exact pc _ he _ hf h (he'.trans hf'.symm)
    intro v hv
    have hin : Set.InjOn c ↑(Star g S v) := by
      intro e he f hf h
      obtain ⟨he,hve⟩ := atStar.mp he
      obtain ⟨hf,hvf⟩ := atStar.mp hf
      by_contra hne
      exact pc e he f hf ⟨hne,v,hve,hvf⟩ h
    have hEq : (Star g S v).image c = S.image c :=
      eq_of_subset_of_card_le (image_mono c (filter_subset _ _))
        (by rw [card_image_of_injOn hin,degree hr hv];exact hc)
    obtain ⟨e,he,he'⟩ := mem_image.mp (hEq.symm ▸ mem_image_of_mem c ha :
      c a ∈ (Star g S v).image c)
    exact ⟨_,mem_filter.mpr ⟨(atStar.mp he).1,he'⟩,(atStar.mp he).2⟩
  obtain ⟨o,ho⟩ := order_exists (rfl : (Act g S).card = (Act g S).card)
  exact ⟨M.card,by rw [← pm_card hg ho hM,Nat.mul_two]⟩

end
end LECDense
