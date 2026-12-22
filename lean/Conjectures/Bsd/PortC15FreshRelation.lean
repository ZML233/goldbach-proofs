import Mathlib

theorem Conjectures.Bsd.PortC15FreshRelation : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G], ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ (P : Fin k → G) (v : Fin k → ℤ), v ≠ 0 → (∑ i, v i • P i) = 0 →
    ∀ B : ℕ, ∃ w : Fin k → ℤ, (∑ i, w i • P i) = 0 ∧ B ≤ S w) := by
  intro G _ k hk S P v hv h B
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨fun j => ((B+1:ℕ):ℤ) * v j, ?_, ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum,h,smul_zero]
  · unfold S
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    apply le_trans _ (Finset.single_le_sum (f := fun j => (((B+1:ℕ):ℤ) * v j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have t := Int.natAbs_pos.mpr hi
    exact le_trans ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ t)) (Nat.le_self_pow (by decide) _)
