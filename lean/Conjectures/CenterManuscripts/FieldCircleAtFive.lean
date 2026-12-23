import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.CenterManuscripts.FieldCircleAtFive : (by
  classical
  exact let A := fun x : ℚ => ∃ n : ℕ, ∃ z : ℤ, x = (z:ℚ)/5^n; {p : ℚ × ℚ | A p.1 ∧ A p.2 ∧ p.1^2+p.2^2=1}.Infinite) := by
  let f : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (3,4)
    (fun _ z => (3*z.1 - 4*z.2, 4*z.1 + 3*z.2))
  have step (n : ℕ) : f (n+1) =
      (3*(f n).1 - 4*(f n).2, 4*(f n).1 + 3*(f n).2) := rfl
  have rem5 (n : ℕ) : (f n).1 % 5 = 3 ∧ (f n).2 % 5 = 4 := by
    induction n with
    | zero => change (3 : ℤ) % 5 = 3 ∧ (4 : ℤ) % 5 = 4; decide
    | succ n ih =>
      rw [step]
      dsimp only
      omega
  have norm (n : ℕ) : (f n).1 ^ 2 + (f n).2 ^ 2 = ((5 : ℤ) ^ (n+1)) ^ 2 := by
    induction n with
    | zero => change (3 : ℤ)^2 + 4^2 = (5^1)^2; norm_num
    | succ n ih =>
      rw [step, pow_succ (5 : ℤ) (n+1)]
      dsimp only
      calc
        _ = 25 * ((f n).1^2 + (f n).2^2) := by ring
        _ = _ := by rw [ih]; ring
  let g : ℕ → ℚ × ℚ := fun n =>
    ((↑(f n).1 : ℚ) / 5^(n+1), (↑(f n).2 : ℚ) / 5^(n+1))
  have nz (n : ℕ) : (5 : ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have diff (m n : ℕ) (h : m < n) (e : g m = g n) : False := by
    have hc := (div_eq_div_iff (nz (m+1)) (nz (n+1))).mp
      (show (↑(f m).1 : ℚ) / 5^(m+1) = (↑(f n).1 : ℚ) / 5^(n+1) from congrArg Prod.fst e)
    have hi : (f m).1 * 5^(n+1) = (f n).1 * 5^(m+1) := by exact_mod_cast hc
    let k := n - m - 1
    have hk : n+1 = (k+1)+(m+1) := by dsimp [k]; omega
    rw [hk, pow_add, ← mul_assoc] at hi
    have ha := mul_right_cancel₀ (pow_ne_zero (m+1) (by norm_num : (5:ℤ) ≠ 0)) hi
    rw [pow_succ, ← mul_assoc] at ha
    have hr := (rem5 n).1
    omega
  have inj : Function.Injective g := by
    intro m n e
    rcases lt_trichotomy m n with h | h | h
    · exact (diff m n h e).elim
    · exact h
    · exact (diff n m h e.symm).elim
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨n+1, (f n).1, rfl⟩, ⟨n+1, (f n).2, rfl⟩, ?_⟩
  dsimp only [g]
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ (nz (n+1))), one_mul]
  exact_mod_cast norm n
