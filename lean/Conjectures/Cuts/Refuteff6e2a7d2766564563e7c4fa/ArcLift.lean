import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcRange

/-! Put both sums on the same integer interval by selecting one class.
The contribution of the left endpoint is a common unit phase. -/
namespace GN06.Arc
open Finset GN06.Segments GN06.ColumnGraph

noncomputable section

variable {M d J r q : ℕ} {a : ℤ} {β : ℝ}

def select (M d r : ℕ) (a : ℤ) (n : ℕ) : ℂ :=
  if n % M = r % M then phase ((n:ℝ)*a / ((M:ℝ)*d)) else 0

theorem select_periodic (hM : 0 < M) (hd : 0 < d) (r : ℕ) (a : ℤ) :
    Function.Periodic (select M d r a) (M*d) := by
  intro n
  have he : ((n:ℝ)+(M:ℝ)*d)*a / ((M:ℝ)*d) = (n:ℝ)*a / ((M:ℝ)*d) + a := by
    field_simp
  simp only [select,Nat.add_mul_mod_self_left,Nat.cast_add,Nat.cast_mul,
    he,phase_add,phase_int,mul_one]

theorem select_bound (M d r : ℕ) (a : ℤ) (n : ℕ) : ‖select M d r a n‖ ≤ 1 := by
  unfold select
  split <;> simp

theorem unit_periodic (q : ℕ) : Function.Periodic (unitWeight q) q := by
  intro n
  simp only [unitWeight,Nat.coprime_add_self_left]

theorem select_shift (hM : 0 < M) (hd : 0 < d) (r t : ℕ) (a : ℤ) (β : ℝ) :
    select M d r a (r+M*t) * phase (↑(r+M*t)*(β/M)) =
      phase ((r:ℝ)*(a/(d:ℝ)+β)/M) * phase ((t:ℝ)*(a/(d:ℝ)+β)) := by
  rw [select,ite_eq_left (Nat.add_mul_mod_self_left ..),← phase_add,← phase_add]
  congr 1
  push_cast
  field_simp

theorem selected_sum (hM : 0 < M) (hd : 0 < d) (hJ : 0 < J)
    (a : ℤ) (β : ℝ) (c : ℝ) (f : ℕ → ℝ) (F : ℤ → ℝ)
    (hf : ∀ t : ℕ, c * f (r+M*t) = F ((r:ℤ)+(M:ℤ)*t)) :
    (c:ℂ) * (∑ n ∈ Icc r (r+M*(J-1)), (f n:ℂ) * select M d r a n * phase (n*(β/M))) =
      phase ((r:ℝ)*(a/(d:ℝ)+β)/M) * series J M r F (a/(d:ℝ)+β) := by
  let T := Icc r (r+M*(J-1))
  let A := T.filter (fun n => n % M = r % M)
  have hs : A ⊆ T := filter_subset _ _
  rw [series,mul_sum,mul_sum]
  symm
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_bij (fun t _ => r+M*t) ?_ ?_ ?_ ?_
    · intro t ht
      have := mem_range.mp ht
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right ..,
        Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega)) _⟩,Nat.add_mul_mod_self_left ..⟩
    · intro t _ u _ he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
    · intro n hn
      obtain ⟨hn,hm⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hl).mp (show r ≡ n [MOD M] from hm.symm)
      have he : r+M*t = n := by rw [← ht,Nat.add_sub_of_le hl]
      rw [← he] at hu
      have := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hu) hM
      exact ⟨t,mem_range.mpr (by omega),he⟩
    · intro t _
      rw [← hf t,Complex.ofReal_mul,mul_assoc (f (r+M*t):ℂ),
        select_shift hM hd]
      ring
  · intro n hn hne
    have h : n % M ≠ r % M := fun he => hne (mem_filter.mpr ⟨hn,he⟩)
    simp only [select,ite_eq_right h,mul_zero,zero_mul]

def factor (M : ℕ) : ℝ := (M.totient:ℝ) / M

theorem factor_le (hM : 0 < M) : factor M ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast Nat.totient_le M)

theorem factor_nonneg (M : ℕ) : 0 ≤ factor M := by unfold factor; positivity

theorem factor_log (M r t : ℕ) :
    factor M * logPrime (r+M*t) = PrimeWeights.F M ((r:ℤ)+(M:ℤ)*t) := by
  have he : ((r:ℤ)+(M:ℤ)*t).toNat = r+M*t := by
    rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
  simp only [factor,logPrime,PrimeWeights.F,he,mul_ite,mul_zero]

end
end GN06.Arc
