import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Phase

namespace Winding
open Real Finset
noncomputable section

def Fits (D : ℕ → ℝ) (X L ω : ℝ) := ∀ j : ℕ, 2 ≤ j → ∀ y ∈ domain X ω,
    |iteratedDeriv j (B X L ω) y| ≤ D j * X^((1:ℤ)-(j:ℤ))

lemma scale_high {X L ω r y A C : ℝ} (s : Size X L ω r) {j : ℕ} (hj : 2 ≤ j)
    (hA : |iteratedDeriv j baseWave (loc X ω y)| ≤ A)
    (hC : |iteratedDeriv j (stairs L ω) (loc X ω y)| ≤ C*X) :
    |iteratedDeriv j (B X L ω) y| ≤ (A+C)*X^((1:ℤ)-(j:ℤ)) := by
  have xp := s.xp
  rw [B_diff _ _ _ _ _ (by omega),ite_eq_right (by omega : j ≠ 1),mul_zero,sub_zero,
    abs_mul,abs_of_pos (by positivity : 0 < (X⁻¹)^j)]
  have h := abs_sub (X*iteratedDeriv j baseWave (loc X ω y))
    (iteratedDeriv j (stairs L ω) (loc X ω y))
  rw [abs_mul, abs_of_pos xp] at h
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left hA xp.le) hC)) (by positivity))
  rw [zpow_sub₀ xp.ne',zpow_one,zpow_natCast,inv_pow]
  exact le_of_eq (by ring)

lemma diagonal {N : ℕ → ℕ} {L ω r : ℕ → ℝ}
    (s : ∀ n, Size (N n) (L n) (ω n) (r n))
    (cap : ∀ n, L n ^ (n+20) ≤ N n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, |iteratedDeriv j (stairs (L n) (ω n)) x| ≤ C * N n := by
  obtain ⟨A,hA,ha⟩ := stairs_bound j
  let q := 3*j+1
  let b := ∑ m ∈ range q, L m ^ q
  have hn (m : ℕ) : 0 ≤ L m ^ q := pow_nonneg (s m).lp.le _
  have hb : 0 ≤ b := sum_nonneg fun m _ => hn m
  refine ⟨A*(1+b),by positivity,?_⟩
  intro n x
  apply (ha _ _ (s n).wl (s n).wu x).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  change L n ^ q ≤ _
  rcases le_or_gt q n with h|h
  · exact ((pow_le_pow_right₀ (s n).l1 (by omega : q ≤ n+20)).trans (cap n)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  have hle : L n ^ q ≤ b := single_le_sum (f := fun m => L m ^ q) (fun m _ => hn m)
    (mem_range.mpr h)
  exact (hle.trans (by linarith : b ≤ 1+b)).trans (le_mul_of_one_le_right (by linarith) (s n).x1)

/- D is chosen once for the entire sequence, before any putative constants
in the assertion. For each derivative order only finitely many early
stages need an additional bound. -/
theorem family : ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧ ∀ H : ℝ,
    ∃ (N : ℕ) (L ω r : ℝ), Size N L ω r ∧ Slow N L ω ∧ Fits D N L ω ∧
      H ≤ L ∧ H*r ≤ 1 := by
  choose N L ω r s cap size rate using make_size
  choose A hA ha using wave_bound
  choose C hC hc using diagonal s cap
  obtain ⟨R,hR⟩ := slow_threshold
  refine ⟨fun j => A j + C j, fun j => add_pos (hA j) (hC j), ?_⟩
  intro H
  obtain ⟨n,hn⟩ := exists_nat_gt (max H R)
  obtain ⟨hh,hr⟩ := max_lt_iff.mp hn
  refine ⟨N n,L n,ω n,r n,s n,hR (s n) (hr.le.trans (size n)),?_,hh.le.trans (size n),?_⟩
  · intro j hj y hy
    exact scale_high (s n) hj (ha j _ (loc_mem (s n).xp hy)) (hc j n _)
  · rw [← rate n,mul_comm H]
    exact mul_le_mul_of_nonneg_left (by linarith) (s n).rp.le

end
end Winding
