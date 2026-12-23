import Mathlib

theorem Conjectures.CenterManuscripts.ChenStrictLiminf : (by
  classical
  exact ∀ (f : ℕ → ℝ) (a c : ℝ), (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, Even n → a-ε ≤ f n) → c < a → (c : EReal) < Filter.liminf (fun n => (f n : EReal)) (Filter.atTop ⊓ Filter.principal {n : ℕ | Even n})) := by
  classical
  intro f a c h hc
  obtain ⟨M,hm⟩ := h ((a-c)/2) (by linarith)
  refine lt_of_lt_of_le (b := ((a-(a-c)/2 : ℝ) : EReal)) (by exact_mod_cast (show c < a-(a-c)/2 by linarith)) ?_
  apply Filter.le_liminf_of_le
  · exact ⟨⊤, fun _ _ => le_top⟩
  · rw [Filter.eventually_inf_principal]
    exact Filter.eventually_atTop.2 ⟨M,fun n hn he => EReal.coe_le_coe_iff.mpr (hm n hn he)⟩
