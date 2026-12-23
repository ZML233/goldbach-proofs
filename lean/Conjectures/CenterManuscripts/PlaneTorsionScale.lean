import Mathlib

theorem Conjectures.CenterManuscripts.PlaneTorsionScale : (by
  classical
  exact ∀ {G : Type} [AddCommGroup G] (d : ℕ), 0 < d → ∀ x : G, (d • x ∈ AddCommGroup.torsion G ↔ x ∈ AddCommGroup.torsion G)) := by
  intro G _ d hd x
  constructor
  · intro h
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at h ⊢
    rcases h with ⟨n, hn, hnx⟩
    refine ⟨d * n, Nat.mul_pos hd hn, ?_⟩
    rw [mul_nsmul]
    exact hnx
  · intro h
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at h ⊢
    rcases h with ⟨n, hn, hnx⟩
    refine ⟨n, hn, ?_⟩
    rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, hnx, smul_zero]
