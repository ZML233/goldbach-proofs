import Mathlib

theorem Conjectures.CenterManuscripts.FieldDescentGeneration : (by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (H : G → ℝ) (M : ℝ) (R : Finset G), (∀ x, 0 ≤ H x) → (∀ x y, H (x+y) + H (x-y) = 2 * H x + 2 * H y) → (∀ x, H (2 • x) = 4 * H x) → (∀ r ∈ R, H r ≤ M) → (∀ x, ∃ r ∈ R, ∃ y, x = r + 2 • y) → AddSubgroup.closure ((↑R : Set G) ∪ {x | H x ≤ M + 1}) = ⊤) := by
  classical
  intro G _ H M R h0 hpar hd hb hr
  let S := (↑R : Set G) ∪ {x | H x ≤ M + 1}
  have aux (n : ℕ) (x : G) (hx : H x ≤ M + 1 + (n : ℝ)/2) :
      x ∈ AddSubgroup.closure S := by
    induction n generalizing x with
    | zero =>
      exact AddSubgroup.subset_closure (show x ∈ S from Or.inr (by simpa using hx))
    | succ n ih =>
      by_cases he : H x ≤ M+1
      · exact AddSubgroup.subset_closure (show x ∈ S from Or.inr he)
      obtain ⟨r,hR,y,e⟩ := hr x
      have ey : x-r = 2 • y := by rw [e,add_sub_cancel_left]
      have hy := hpar x r
      rw [ey,hd] at hy
      push_cast at hx
      have ym := ih y (by linarith [h0 (x+r),hb r hR])
      have rm : r ∈ AddSubgroup.closure S := AddSubgroup.subset_closure
        (show r ∈ S from Or.inl hR)
      rw [e,two_nsmul]
      exact (AddSubgroup.closure S).add_mem rm ((AddSubgroup.closure S).add_mem ym ym)
  apply top_unique
  intro x _
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (H x - M))
  exact aux n x (by linarith)
