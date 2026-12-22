import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Defs

noncomputable section
open Finset
open scoped Classical
namespace Vmult

private lemma stepF (f : ℝ → ℝ) {p s : ℕ} (hp : p.Prime) (hps : p.Coprime s)
    {x : ℝ} (hx : 0 < x) :
    F f (p*s) x = F f s x + (p:ℝ)⁻¹ * F f (p*s) (x/p) := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
  let S := fun (y : ℝ) => (Icc 1 ⌊y⌋₊).filter (fun n => n.Coprime s)
  let w := fun (y : ℝ) (n : ℕ) => M n * f (Real.log y - Real.log n)
  have good (y : ℝ) : F f (p*s) y =
      ∑ n ∈ (S y).filter (fun n => n.Coprime p), w y n := by
    simp only [F, S, w, filter_filter, Nat.coprime_mul_iff_right, and_comm]
  have mem (m : ℕ) : p*m ∈ S x ↔ m ∈ S (x/p) := by
    simp only [S, mem_filter, mem_Icc, Nat.coprime_mul_iff_left,
      Nat.le_floor_iff hx.le, Nat.le_floor_iff (div_pos hx hpr).le, Nat.cast_mul,
      le_div_iff₀ hpr, mul_comm (m:ℝ)]
    have h : 1 ≤ p*m ↔ 1 ≤ m := by
      change 0 < p*m ↔ 0 < m
      rw [Nat.mul_pos_iff_of_pos_left hp.pos]
    rw [h, and_iff_right hps]
  have bad : (∑ n ∈ (S x).filter (fun n => ¬n.Coprime p), w x n) =
      -(p:ℝ)⁻¹ * F f (p*s) (x/p) := by
    rw [good]
    conv_rhs => rw [sum_filter, mul_sum]
    symm
    refine sum_bij (fun m _ => p*m) ?_ ?_ ?_ ?_
    · intro m hm
      exact mem_filter.mpr ⟨(mem m).mpr hm, fun h =>
        (hp.coprime_iff_not_dvd.mp h.symm) (dvd_mul_right p m)⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      obtain ⟨hs, h⟩ := mem_filter.mp hn
      obtain ⟨m, rfl⟩ : p ∣ n := by
        by_contra ht
        exact h (hp.coprime_iff_not_dvd.mpr ht).symm
      exact ⟨m, (mem m).mp hs, rfl⟩
    · intro m hm
      have hm' : (0:ℝ) < m := by
        exact_mod_cast (show 0 < m from (mem_Icc.mp (mem_filter.mp hm).1).1)
      by_cases h : m.Coprime p
      · rw [ite_eq_left h]
        unfold w M
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,
          ArithmeticFunction.moebius_apply_prime hp, Nat.cast_mul,
          Real.log_mul hpr.ne' hm'.ne', Real.log_div hx.ne' hpr.ne',
          show Real.log x - (Real.log p + Real.log m) =
            Real.log x - Real.log p - Real.log m by ring]
        push_cast
        ring
      · have hd : p ∣ m := by
          by_contra ht
          exact h (hp.coprime_iff_not_dvd.mpr ht).symm
        have hn : ¬Squarefree (p*m) := fun hsq =>
          Nat.squarefree_iff_prime_squarefree.mp hsq p hp (mul_dvd_mul_left p hd)
        simp [h, w, M, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
  have he := sum_filter_add_sum_filter_not (S x) (fun n => n.Coprime p) (w x)
  rw [bad, ← good] at he
  change F f (p*s) x + _ = F f s x at he
  linear_combination he

private lemma contraction {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) :
    p⁻¹ * (x/p)^(-α) ≤ 3/4 * x^(-α) := by
  have h : 0 < p := by linarith
  have hu : p ^ α ≤ 3/4 * p := by
    calc
      _ ≤ p ^ (1/(2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α])
      _ ≤ _ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
        constructor
        · positivity
        · nlinarith
  rw [Real.div_rpow hx.le h.le, Real.rpow_neg h.le, div_inv_eq_mul]
  calc
    _ ≤ p⁻¹ * (x^(-α) * (3/4 * p)) := by gcongr
    _ = _ := by field_simp

private lemma smallF (f : ℝ → ℝ) (s : ℕ) {x : ℝ} (hx : 0 < x) (hl : x < 1) :
    F f s x = 0 := by
  have he : Icc 1 ⌊x⌋₊ = ∅ := Icc_eq_empty_of_lt ((Nat.floor_lt_one hx.le).mpr hl)
  simp [F, he]

private lemma ratio (L : ℝ) {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hps : p.Coprime s) :
    L * (((p*s:ℕ):ℝ)/((p*s).totient:ℝ)) =
    L * ((s:ℝ)/(s.totient:ℝ)) + (p:ℝ)⁻¹ * (L * (((p*s:ℕ):ℝ)/((p*s).totient:ℝ))) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  rw [Nat.totient_mul hps, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have h2 : 0 < (p:ℝ) - 1 := by linarith
  field_simp
  ring

private lemma step_bound (f : ℝ → ℝ) (L C : ℝ) (hc : 1 ≤ C)
    {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hps : p.Coprime s)
    (ih : ∀ x : ℝ, 0 < x → |F f s x - L * ((s:ℝ)/(s.totient:ℝ))| ≤ C*(τ s)^2*x^(-α)) :
    ∀ x : ℝ, 0 < x →
    |F f (p*s) x - L * (((p*s:ℕ):ℝ)/((p*s).totient:ℝ))| ≤ C*(τ (p*s))^2*x^(-α) := by
  let E := fun (x : ℝ) => |F f (p*s) x - L * (((p*s:ℕ):ℝ)/((p*s).totient:ℝ))|
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpr : (0:ℝ) < p := by linarith
  have ht : τ (p*s) = 2 * τ s := by
    unfold τ
    rw [hps.card_divisors_mul, hp.divisors, card_pair (Ne.symm hp.ne_one)]
    push_cast
    rfl
  have hh (x : ℝ) (hx : 0 < x) : E x ≤ C*(τ s)^2*x^(-α) + (p:ℝ)⁻¹ * E (x/p) := by
    have h := abs_add_le (F f s x - L * ((s:ℝ)/(s.totient:ℝ)))
      ((p:ℝ)⁻¹ * (F f (p*s) (x/p) - L * (((p*s:ℕ):ℝ)/((p*s).totient:ℝ))))
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpr)] at h
    apply le_trans _ (add_le_add_left (ih x hx) ((p:ℝ)⁻¹ * E (x/p)))
    refine le_trans (le_of_eq ?_) h
    unfold E
    congr 1
    rw [stepF f hp hps hx]
    linear_combination -(ratio L hp hs hps)
  suffices H : ∀ k : ℕ, ∀ x : ℝ, 0 < x → x < k → E x ≤ C*(τ (p*s))^2*x^(-α) by
    intro x hx
    exact H _ x hx (Nat.lt_succ_floor x)
  intro k
  induction k with
  | zero =>
    intro x hx h
    simp at h
    exact (not_lt_of_ge hx.le h).elim
  | succ k hk =>
    intro x hx h
    have hx' := div_pos hx hpr
    have he := hh x hx
    have hC : 0 < C := by linarith
    rw [ht]
    by_cases hl : x < 1
    · have heq : E (x/p) = E x := by
        unfold E
        rw [smallF f _ hx hl, smallF f _ hx' ((div_lt_one hpr).mpr (by linarith))]
      rw [heq] at he
      have hi : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
      have hen : 0 ≤ E x := abs_nonneg _
      linarith [mul_le_mul_of_nonneg_right hi hen]
    · push_cast at h
      have hk1 : (1:ℝ) ≤ k := by
        have hk0 : 0 < (k:ℝ) := by linarith
        exact_mod_cast (show 1 ≤ k from (by exact_mod_cast hk0 : 0 < k))
      have hl' : x / p < k := by
        rw [div_lt_iff₀ hpr]
        nlinarith
      have hi := hk _ hx' hl'
      rw [ht] at hi
      have hb := mul_le_mul_of_nonneg_left hi (inv_pos.mpr hpr).le
      have ha := mul_le_mul_of_nonneg_left (contraction hp2 hx)
        (show 0 ≤ C*(2*τ s)^2 by positivity)
      linarith only [he, hb, ha]

theorem lift_bound (f:ℝ→ℝ) (L C:ℝ) (hc:1 ≤ C) (hL:|L|≤1)
    (base:∀ x:ℝ, 1 ≤ x → |F f 1 x - L| ≤ C*x^(-α)) :
    ∀ t:ℕ, 0 < t → Squarefree t → ∀ x:ℝ, 1 ≤ x →
    |F f t x - L * ((t:ℝ)/(t.totient:ℝ))| ≤ C*(τ t)^2*x^(-α) := by
  suffices H : ∀ t:ℕ, 0 < t → Squarefree t → ∀ x:ℝ, 0 < x →
      |F f t x - L * ((t:ℝ)/(t.totient:ℝ))| ≤ C*(τ t)^2*x^(-α) by
    exact fun t ht hsf x hx => H t ht hsf x (lt_of_lt_of_le zero_lt_one hx)
  refine induction_on_primes ?_ ?_ ?_
  · intro h
    exact (lt_irrefl _ h).elim
  · intro _ _ x hx
    simp [τ]
    by_cases hl : 1 ≤ x
    · exact base x hl
    · rw [smallF f 1 hx (lt_of_not_ge hl), zero_sub, abs_neg]
      exact hL.trans (one_le_mul_of_one_le_of_one_le hc
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (le_of_not_ge hl) (by norm_num [α])))
  · intro p s hp ih h hsf
    have hs := Nat.pos_of_mul_pos_left h
    have hps := Nat.coprime_of_squarefree_mul hsf
    exact step_bound f L C hc hp hs hps (ih hs ((Nat.squarefree_mul hps).mp hsf).2)

end Vmult
