import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset ArithmeticFunction
open scoped Classical

private def ppFun (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => (wt q)^2 * clockSum q n, by simp [wt, mu]⟩

private theorem pp_mul
    (hm : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → ∀ n : ℕ,
       clockSum (a*b) n = clockSum a n * clockSum b n)
    (n : ℕ) : (ppFun n).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · change (wt 1)^2 * clockSum 1 n = 1
    simp [wt, mu, clockSum, units, PF.phase]
  · intro a b ha hb hc
    change (wt (a*b))^2 * clockSum (a*b) n =
      ((wt a)^2 * clockSum a n) * ((wt b)^2 * clockSum b n)
    rw [hm (Nat.one_le_iff_ne_zero.mpr ha) (Nat.one_le_iff_ne_zero.mpr hb) hc]
    unfold wt mu
    rw [Nat.totient_mul hc, isMultiplicative_moebius.map_mul_of_coprime hc,
      Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm, mul_pow]
    ring

private def ppFactor (n p : ℕ) : ℝ :=
  1 + (if p ∣ n then (p:ℝ) - 1 else -1) / ((p:ℝ) - 1)^2

private theorem pp_prime
    (hp : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, clockSum p n = if p ∣ n then (p:ℂ) - 1 else -1)
    {p : ℕ} (h : p.Prime) (n : ℕ) : 1 + ppFun n p = (ppFactor n p : ℂ) := by
  change 1 + (wt p)^2 * clockSum p n = _
  unfold wt mu ppFactor
  rw [hp h n, Nat.totient_prime h, moebius_apply_prime h, Nat.cast_sub h.one_le, div_pow]
  split <;> push_cast <;> ring

private theorem pp_expand
    (hp : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, clockSum p n = if p ∣ n then (p:ℂ) - 1 else -1)
    (hm : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → ∀ n : ℕ,
       clockSum (a*b) n = clockSum a n * clockSum b n)
    (U n : ℕ) :
    (∑ q ∈ (∏ p ∈ Nat.primesLE U, p).divisors, (wt q)^2 * clockSum q n).re =
      ∏ p ∈ Nat.primesLE U, ppFactor n p := by
  have ht := (pp_mul hm n).prodPrimeFactors_one_add_of_squarefree (squarefree_primorial U)
  rw [primeFactors_primorial] at ht
  have he : (∑ q ∈ (primorial U).divisors, ppFun n q) =
      ((∏ p ∈ Nat.primesLE U, ppFactor n p : ℝ) : ℂ) := by
    rw [← ht, Complex.ofReal_prod]
    exact prod_congr rfl fun p h => pp_prime hp (Nat.mem_primesLE.mp h).2 n
  exact (congrArg Complex.re he).trans (Complex.ofReal_re _)

private def ppLower (p : ℕ) : ℝ := 1 - 1 / ((p:ℝ) - 1)^2

private theorem pp_lower_nonneg {p : ℕ} (hp : 2 < p) : 0 ≤ ppLower p := by
  have h : 2 < (p:ℝ) := by exact_mod_cast hp
  have h' : 1 ≤ ((p:ℝ) - 1)^2 := one_le_pow₀ (by linarith)
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < ((p:ℝ) - 1)^2)).mpr (by simpa only [one_mul] using h'))

private theorem pp_lower_le (n p : ℕ) : ppLower p ≤ ppFactor n p := by
  unfold ppLower ppFactor
  rw [sub_eq_add_neg, ← neg_div]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  split
  · linarith only [Nat.cast_nonneg (α := ℝ) p]
  · exact le_rfl

/- Including every integer above two gives an explicit telescoping product. -/
private theorem pp_telescope {U : ℕ} (hU : 2 ≤ U) :
    (∏ p ∈ Ioc 2 U, ppLower p) = (U:ℝ) / (2*(U-1:ℝ)) := by
  induction U, hU using Nat.le_induction with
  | base => norm_num
  | succ U hu ih =>
    have h : (2:ℝ) ≤ U := by exact_mod_cast hu
    have h₁ : (0:ℝ) < U := by linarith
    have h₂ : (0:ℝ) < U-1 := by linarith
    rw [prod_Ioc_succ_top hu, ih]
    unfold ppLower
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring

private theorem pp_odd (U : ℕ) (hU : 2 ≤ U) (n : ℕ) :
    1/2 ≤ ∏ p ∈ (Nat.primesLE U).erase 2, ppFactor n p := by
  have hs : (Nat.primesLE U).erase 2 ⊆ Ioc 2 U := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ioc.mpr ⟨lt_of_le_of_ne hp.two_le (Ne.symm hne), hle⟩
  have h₀ : ∀ p ∈ Ioc 2 U, 0 ≤ ppLower p := fun _ hp => pp_lower_nonneg (mem_Ioc.mp hp).1
  calc
    1/2 ≤ (U:ℝ) / (2*(U-1:ℝ)) := by
      have h : (2:ℝ) ≤ U := by exact_mod_cast hU
      rw [le_div_iff₀ (by linarith : 0 < 2*(U-1:ℝ))]
      linarith
    _ = ∏ p ∈ Ioc 2 U, ppLower p := (pp_telescope hU).symm
    _ ≤ ∏ p ∈ (Nat.primesLE U).erase 2, ppLower p := by
      apply prod_le_prod_of_subset_of_le_one₀ hs h₀
      intro p _ _
      exact sub_le_self _ (by positivity : 0 ≤ 1 / ((p:ℝ)-1)^2)
    _ ≤ _ := prod_le_prod₀ (fun p hp => h₀ p (hs hp)) (fun p _ => pp_lower_le n p)

theorem prime_product
    (hp : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, clockSum p n = if p ∣ n then (p:ℂ) - 1 else -1)
    (hm : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → ∀ n : ℕ,
       clockSum (a*b) n = clockSum a n * clockSum b n)
    (U : ℕ) (hU : 2 ≤ U) (n : ℕ) (hn : Even n) :
    1 ≤ (∑ q ∈ (∏ p ∈ Nat.primesLE U, p).divisors, (wt q)^2 * clockSum q n).re := by
  have h₂ : 2 ∈ Nat.primesLE U := Nat.mem_primesLE.mpr ⟨hU, Nat.prime_two⟩
  have ht : ppFactor n 2 = 2 := by norm_num [ppFactor, even_iff_two_dvd.mp hn]
  rw [pp_expand hp hm, ← mul_prod_erase _ _ h₂, ht]
  linarith only [pp_odd U hU n]

end FB
end
