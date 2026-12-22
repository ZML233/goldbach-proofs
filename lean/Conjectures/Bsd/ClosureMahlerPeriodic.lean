import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Dvd
open Finset
theorem Conjectures.Bsd.ClosureMahlerPeriodic : (by classical exact ∀ {A : Type*} [AddCommGroup A] {p e : ℕ} {f : ℤ → A}, Nat.Prime p → (∀ x : ℤ, f (x + p) = f x) → p ^ e • f = 0 → ((fwdDiff (1 : ℤ))^[p * e]) f = 0) := by
  intro A _ p e f hp hf ht
  have step (g : ℤ → A) (hg : ∀ x : ℤ, g (x+p) = g x) (hz : p • g = 0) :
      ((fwdDiff (1:ℤ))^[p]) g = 0 := by
    funext x
    have hx := shift_eq_sum_fwdDiff_iter (1:ℤ) g p x
    rw [nsmul_one, hg, sum_range_succ, Nat.choose_self, one_smul,
      sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)] at hx
    · simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply] at hx
      exact add_left_cancel (hx.symm.trans (add_zero (g x)).symm)
    · intro i hi hi0
      obtain ⟨m, hm⟩ := hp.dvd_choose_self hi0 (mem_range.mp hi)
      have ht' : p • ((fwdDiff (1:ℤ))^[i] g) = 0 := by
        rw [← fwdDiff_iter_const_smul, hz]
        clear hi hi0 hm
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih]
          funext y
          simp [fwdDiff]
      have hh : p • ((fwdDiff (1:ℤ))^[i] g x) = 0 := congrFun ht' x
      rw [hm, mul_comm, mul_smul, hh]
      simp
  induction e generalizing f with
  | zero => simpa using ht
  | succ e ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
    apply step
    · intro x
      rw [← fwdDiff_iter_comp_add, show (fun r => f (r + (p:ℤ))) = f from funext hf]
    · rw [← fwdDiff_iter_const_smul]
      apply ih
      · intro x
        simp only [Pi.smul_apply, hf]
      · rw [← mul_smul, ← pow_succ]
        exact ht
