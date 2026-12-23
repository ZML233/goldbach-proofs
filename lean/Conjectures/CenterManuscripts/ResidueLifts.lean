import Mathlib

theorem Conjectures.CenterManuscripts.ResidueLifts : (
by
  classical
  exact ∀ (D F : Type) [CommRing D] [CommRing F] [Finite F] (π : D →+* F) (A : Subring D), ∃ P : Finset D, (∀ r ∈ P, r ∈ A) ∧ Set.InjOn π ↑P ∧ ∀ x ∈ A, ∃ r ∈ P, π r = π x) := by
  classical
  intro D F _ _ _ π A
  letI : Fintype F := Fintype.ofFinite F
  let img : Finset F := Finset.univ.filter (fun y => ∃ a : A, π a.1 = y)
  let rep : F → D := fun y =>
    if hy : ∃ a : A, π a.1 = y then (Classical.choose hy).1 else 0
  let P : Finset D := img.image rep
  refine ⟨P, ?_, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨y, hyimg, rfl⟩ := hr
    rw [Finset.mem_filter] at hyimg
    have hy : ∃ a : A, π a.1 = y := hyimg.2
    simp only [rep, dif_pos hy]
    exact (Classical.choose hy).property
  · intro r hr s hs hrs
    rw [Finset.mem_coe, Finset.mem_image] at hr hs
    obtain ⟨y, hyimg, rfl⟩ := hr
    obtain ⟨z, hzimg, rfl⟩ := hs
    rw [Finset.mem_filter] at hyimg hzimg
    have hy : ∃ a : A, π a.1 = y := hyimg.2
    have hz : ∃ a : A, π a.1 = z := hzimg.2
    have hpy : π (rep y) = y := by
      simp only [rep, dif_pos hy]
      exact Classical.choose_spec hy
    have hpz : π (rep z) = z := by
      simp only [rep, dif_pos hz]
      exact Classical.choose_spec hz
    have hyz : y = z := by
      rw [← hpy, ← hpz]
      exact hrs
    rw [hyz]
  · intro x hx
    let y : F := π x
    have hy_img : y ∈ img := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨⟨x, hx⟩, rfl⟩⟩
    have hy_ex : ∃ a : A, π a.1 = y := ⟨⟨x, hx⟩, rfl⟩
    refine ⟨rep y, ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨y, hy_img, rfl⟩
    · simp only [rep, dif_pos hy_ex]
      exact Classical.choose_spec hy_ex
