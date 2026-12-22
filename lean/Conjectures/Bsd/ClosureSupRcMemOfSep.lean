import Mathlib

theorem Conjectures.Bsd.ClosureSupRcMemOfSep : (by classical exact ∀ {K α : Type*} [Field K] [Finite α] (M : Subalgebra K (α → K)) (f : α → K), (∀ a b, f a ≠ f b → ∃ g ∈ M, g a ≠ g b) → f ∈ M) := by
  intro R α _ _ M f hs
  let B := M.toSubring
  have hc (r : R) : (fun _ => r) ∈ B := M.algebraMap_mem r
  have sep (i j : α) (hh : f i ≠ f j) : ∃ g ∈ B, IsUnit (g i - g j) := by
    obtain ⟨g,hg,h⟩ := hs i j hh
    exact ⟨g,hg,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)⟩
  change f ∈ B
  classical
  let := Fintype.ofFinite α
  have mask (i : α) (s : Finset α) :
      ∃ g ∈ B, g i = 1 ∧ ∀ j ∈ s, f i ≠ f j → g j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, hc 1, rfl, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨g,hg,hi,hs⟩ := ih
      by_cases h : f i = f j
      · exact ⟨g,hg,hi,fun x hx h' => hs x ((Finset.mem_insert.mp hx).resolve_left
          (by rintro rfl; contradiction)) h'⟩
      obtain ⟨u,hu,hunit⟩ := sep i j h
      obtain ⟨v,hv⟩ := hunit.exists_right_inv
      refine ⟨g * (u - fun _ => u j) * (fun _ => v), B.mul_mem
        (B.mul_mem hg (B.sub_mem hu (hc _))) (hc _), ?_, ?_⟩
      · simp [hi,hv]
      intro x hx h'
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp
      · simp [hs x hx h']
  have patch (s : Finset α) : ∃ g ∈ B, ∀ i ∈ s, g i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,hc 0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,hs⟩ := ih
      obtain ⟨p,hp,hi,hh⟩ := mask i s
      refine ⟨g + p * ((fun _ => f i) - g), B.add_mem hg (B.mul_mem hp (B.sub_mem (hc _) hg)),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [hi]
      by_cases h : f i = f j
      · simp [h,hs j hj]
      · simp [hh j hj h, hs j hj]
  obtain ⟨g,hg,he⟩ := patch Finset.univ
  rw [← show g = f from funext fun i => he i (Finset.mem_univ i)]
  exact hg
