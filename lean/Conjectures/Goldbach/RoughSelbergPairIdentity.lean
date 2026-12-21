import Mathlib

open ArithmeticFunction Finset
open scoped Pointwise

namespace RoughSelbergProof

noncomputable def L : ArithmeticFunction ℝ :=
  ⟨fun d => (moebius d : ℝ)*Real.log d, by simp⟩

lemma first : L * (zeta : ArithmeticFunction ℝ) = -vonMangoldt := by
  ext n
  rw [coe_mul_zeta_apply]
  exact sum_moebius_mul_log_eq

lemma second (n : ℕ) :
    (∑ d ∈ n.divisors, L d * Real.log d) =
      (vonMangoldt * vonMangoldt) n - vonMangoldt n * Real.log n := by
  have hl : L * ArithmeticFunction.log = -(vonMangoldt*vonMangoldt) := by
    rw [← zeta_mul_vonMangoldt,← mul_assoc,first]
    ext k
    simp [ArithmeticFunction.mul_apply,Finset.sum_neg_distrib]
  have h : (∑ d ∈ n.divisors, L d * Real.log d) + (L * ArithmeticFunction.log) n =
      (L * (zeta : ArithmeticFunction ℝ)) n * Real.log n := by
    rw [coe_mul_zeta_apply,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => L i * ArithmeticFunction.log j),
      sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
    have hp : (i:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn))
    rw [log_apply,Nat.cast_div hd hp,Real.log_div (by exact_mod_cast hn) hp]
    ring
  rw [first,hl] at h
  change _ + -((vonMangoldt*vonMangoldt) n) = -vonMangoldt n * Real.log n at h
  linarith

lemma divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  rw [Nat.divisors_mul,hp.divisors,hq.divisors]
  ext i
  simp [Finset.mem_mul]
  tauto

end RoughSelbergProof
open RoughSelbergProof

theorem Conjectures.Goldbach.RoughSelbergPairIdentity : (by
  classical
  exact
    let u := fun N d : ℕ => Real.log (d : ℝ) / Real.log (N : ℝ)
    let g := fun t : ℝ => -2*t*(1-t)
    let S := fun N n : ℕ => ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * g (u N d)
    let v := ArithmeticFunction.vonMangoldt
    let localLaw : Prop := ∀ N n : ℕ, 2 ≤ n → n < N →
      S N n = 2 * ((v*v) n + v n * (Real.log (N:ℝ) - Real.log (n:ℝ))) /
        (Real.log (N:ℝ))^2 ∧
      0 ≤ S N n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → n = p*q →
        S N n = if p = q then 2*u N p*(1-u N p) else 4*u N p*u N q)
    localLaw) := by
  classical
  dsimp only
  intro N n hn hN
  have hp : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have aux := second n
  have aux' := sum_moebius_mul_log_eq (n:=n)
  have he : (∑ d ∈ n.divisors, (moebius d:ℝ) *
      (-2*(Real.log d/Real.log N)*(1-Real.log d/Real.log N))) =
      2*((vonMangoldt*vonMangoldt) n + vonMangoldt n*(Real.log N-Real.log n))/(Real.log N)^2 := by
    rw [eq_div_iff (by positivity),sum_mul]
    calc
      _ = ∑ d ∈ n.divisors, (2*(L d*Real.log d) -
          2*Real.log N*((moebius d:ℝ)*ArithmeticFunction.log d)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show L i = (moebius i:ℝ)*Real.log i from rfl,log_apply]
        field_simp
        ring
      _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,aux,aux'];ring
  refine ⟨he,?_,?_⟩
  · rw [he]
    have h₁ : 0 ≤ (vonMangoldt*vonMangoldt) n := by
      rw [ArithmeticFunction.mul_apply]
      exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have h₂ : 0 ≤ Real.log N-Real.log n := sub_nonneg.mpr
      (Real.log_le_log (by positivity) (by exact_mod_cast hN.le))
    have h₃ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    positivity
  intro p q h₁ h₂ h
  subst n
  have h₃ : p < p*q := by simpa using (Nat.mul_lt_mul_of_pos_left h₂.one_lt h₁.pos)
  have h₄ : q < p*q := by simpa using (Nat.mul_lt_mul_of_pos_right h₁.one_lt h₂.pos)
  have h₅ : 1 < p*q := h₁.one_lt.trans h₃
  rw [RoughSelbergProof.divisors h₁ h₂,sum_insert (by simp [Ne.symm h₁.ne_one,
    Ne.symm h₂.ne_one,h₅.ne])]
  by_cases h : p = q
  · subst q
    have hμ : moebius (p*p) = 0 := by
      rw [← sq,moebius_apply_prime_pow h₁ (by decide : 2 ≠ 0)]
      norm_num
    simp [hμ,h₃.ne,moebius_apply_prime h₁]
  have hμ := isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes h₁ h₂).mpr h)
  rw [sum_insert (by simp [h,h₃.ne]),sum_insert (by simp [h₄.ne]),sum_singleton]
  simp [h,hμ,moebius_apply_prime h₁,moebius_apply_prime h₂,
    Real.log_mul (by exact_mod_cast h₁.ne_zero : (p:ℝ) ≠ 0)
      (by exact_mod_cast h₂.ne_zero : (q:ℝ) ≠ 0)]
  ring
