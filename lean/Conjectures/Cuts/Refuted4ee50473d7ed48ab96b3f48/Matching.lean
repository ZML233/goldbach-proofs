import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingHall
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingEdges
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingSize

namespace Drift.Matching

open Finset Filter GN06.Translate.Bounded
open scoped Classical

/-- Sparsify the directed graph on S before matching the active vertices.
One coordinate has m=t^64 equiprobable values, of which only zero is active.
The exceptional fraction for all rows and columns together is below 1/m. -/
theorem match_of_large {t : ℕ} (ht : 1024 ≤ t) : Supply t := by
  intro S z C T F hz hS hC he hl hr
  let m := t^64
  let d := scale t
  let r := t^2
  let u := 3*t^2
  have hm : 0 < m := Nat.pow_pos (by omega)
  have hd : 0 < d := scale_pos ht
  have hready : Ready S m (r+1+u) d := scale_ready ht hS
  obtain ⟨ns, np⟩ := scale_unions ht hS (C := C) (fun y hy => (hC y hy).2)
  have rows : Likely S (levels m) (fun _ => 0)
      (fun v => ∀ y ∈ S, goodLeft C T F S m d y v) (r+1) := by
    apply Likely.all (u := u) (E := goodLeft C T F S m d) ns
    intro y hy
    apply left_edge hd hm hready (scale_left ht (hC y hy).1) _ (hl y hy)
    intro p hp
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := he y hy p hp
    exact ⟨h₁,h₂,(Nat.mul_le_mul_left 2 h₃).trans (double_five ht),
      h₄.mono_left (subset_insert _ _)⟩
  have cols : Likely S (levels m) (fun _ => 0)
      (fun v => ∀ p ∈ S.biUnion C, goodRight C T F S m d p v) (r+1) := by
    apply Likely.all (u := u) (E := goodRight C T F S m d) np
    intro p _
    apply right_edge F hd hm hready (scale_right ht hS) _ (hr p)
    intro y hy hp
    obtain ⟨h₁,h₂,h₃,_⟩ := he y hy p hp
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨v,hz₀,hrow,hcol⟩ :=
    choose_zero hz hm (level_small ht) (rows.both cols)
  let A := active S v
  let E := edgeSet C T F A
  have hA : A ⊆ S := filter_subset _ _
  have hE : A.biUnion E ⊆ S.biUnion C := by
    intro p hp
    obtain ⟨y,hy,hyp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨y,hA hy,(mem_filter.mp hyp).1⟩
  obtain ⟨f,hf,good⟩ := weighted_hall (S := A) (E := E) (w := weight m T)
    (by linarith : 0 < 2*d) (fun y hy => hrow y (hA hy)) (fun p hp => hcol p (hE hp))
  refine ⟨A,f,hA,mem_filter.mpr ⟨hz,hz₀⟩,hf,?_⟩
  intro y hy
  exact mem_filter.mp (good y hy)

theorem eventual_match : ∀ᶠ t : ℕ in atTop, Supply t :=
  (eventually_ge_atTop 1024).mono fun _ ht => match_of_large ht

end Drift.Matching
