import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
open Finset
theorem Conjectures.Bsd.ClosureExteriorLogLevelSlope : (by classical exact ∀ (Q : ℕ), 0 < Q → ∀ {d c : ℝ}, |c| < d * Real.log Q → ∃ b : ℕ, b + 2 ≤ Q ∧ d * (Real.log (Q.choose (b + 2) : ℝ) - Real.log (Q.choose (b + 1) : ℝ)) ≤ c ∧ d * (Real.log (Q.choose b : ℝ) - Real.log (Q.choose (b + 1) : ℝ)) ≤ -c) := by
  intro Q hQ d c h
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  let v := fun i => d * Real.log (Q.choose i : ℝ) - c * (i:ℝ)
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (Q+1)) v ⟨0,mem_range.mpr (by omega)⟩
  have hil := mem_range.mp hi
  have hn : i ≠ 0 := by
    intro h0
    have ht := hm 1 (mem_range.mpr (by omega))
    simp [v,h0] at ht
    linarith
  have hn' : i ≠ Q := by
    intro he
    have ht := hm (Q-1) (mem_range.mpr (by omega))
    have q : Q.choose (Q-1) = Q := by rw [Nat.choose_symm hQ, Nat.choose_one_right]
    simp only [v,he,q,Nat.choose_self,Nat.cast_one,Real.log_one,Nat.cast_sub hQ] at ht
    linarith
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hl := hm b (mem_range.mpr (by omega))
  have hr := hm (b+2) (mem_range.mpr (by omega))
  dsimp [v] at hl hr
  push_cast at hl hr
  refine ⟨b,by omega,?_,?_⟩ <;> linarith
