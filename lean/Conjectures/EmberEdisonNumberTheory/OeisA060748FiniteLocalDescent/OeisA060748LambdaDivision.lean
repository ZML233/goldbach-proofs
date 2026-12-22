import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

open scoped NumberField

namespace OEIS.A060748

def divideLambda (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if (p.1 + p.2) % 3 = 0 then some ((2 * p.1 - p.2) / 3, (p.1 + p.2) / 3)
  else none

theorem divideLambda_eq_some_iff {a b c d : ℤ} :
    divideLambda (a, b) = some (c, d) ↔ a = c + d ∧ b = 2 * d - c := by
  unfold divideLambda
  change (if (a + b) % 3 = 0 then some ((2 * a - b) / 3, (a + b) / 3) else none) =
    some (c, d) ↔ _
  split
  · simp only [Option.some.injEq, Prod.mk.injEq]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem divideLambda_sound {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ω : K} (hω : IsPrimitiveRoot ω 3)
    {a b c d : ℤ} (h : divideLambda (a, b) = some (c, d)) :
    (a : 𝓞 K) + b * hω.toInteger = (1 - hω.toInteger) * ((c : 𝓞 K) + d * hω.toInteger) := by
  obtain ⟨rfl, rfl⟩ := divideLambda_eq_some_iff.mp h
  have hω₂ : hω.toInteger ^ 2 + hω.toInteger + 1 = 0 := by
    simpa only [IsCyclotomicExtension.Rat.Three.coe_eta] using
      IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hω
  push_cast
  linear_combination (d : 𝓞 K) * hω₂

private def eisensteinNorm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2

private theorem eisensteinNorm_pos {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : 0 < eisensteinNorm p := by
  obtain ⟨a, b⟩ := p
  change 0 < a ^ 2 - a * b + b ^ 2
  rcases not_and_or.mp (fun h : a = 0 ∧ b = 0 => hp (Prod.ext h.1 h.2)) with ha | hb
  · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg (a - b)]
  · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a, sq_nonneg (a - b)]

private theorem eisensteinNorm_divide {p q : ℤ × ℤ} (h : divideLambda p = some q) :
    eisensteinNorm p = 3 * eisensteinNorm q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨rfl, rfl⟩ := divideLambda_eq_some_iff.mp h
  unfold eisensteinNorm
  ring

private theorem divideLambda_norm_decreases {p q : ℤ × ℤ} (hp : p ≠ (0, 0))
    (h : divideLambda p = some q) : (eisensteinNorm q).toNat < (eisensteinNorm p).toNat := by
  have hpos := eisensteinNorm_pos hp
  have hmul := eisensteinNorm_divide h
  omega

def factorLambda (p : ℤ × ℤ) : Option (ℕ × (ℤ × ℤ)) :=
  if _hp : p = (0, 0) then none else
    match _hd : divideLambda p with
    | none => some (0, p)
    | some q => (factorLambda q).map (fun (e, u) => (e + 1, u))
termination_by (eisensteinNorm p).toNat
decreasing_by exact divideLambda_norm_decreases _hp _hd

theorem factorLambda_spec {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ω : K} (hω : IsPrimitiveRoot ω 3)
    (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    ∃ (e : ℕ) (u : ℤ × ℤ), factorLambda p = some (e, u) ∧ divideLambda u = none ∧
      (p.1 : 𝓞 K) + p.2 * hω.toInteger =
        (1 - hω.toInteger) ^ e * ((u.1 : 𝓞 K) + u.2 * hω.toInteger) := by
  cases hd : divideLambda p with
  | none =>
    refine ⟨0, p, ?_, hd, by rw [pow_zero, one_mul]⟩
    rw [factorLambda, dite_eq_right hp, hd]
  | some q =>
    have hq : q ≠ (0, 0) := by
      intro hz
      have hpos := eisensteinNorm_pos hp
      rw [eisensteinNorm_divide hd, hz] at hpos
      norm_num [eisensteinNorm] at hpos
    obtain ⟨e, u, hf, hu, he⟩ := factorLambda_spec hω q hq
    refine ⟨e + 1, u, ?_, hu, ?_⟩
    · rw [factorLambda, dite_eq_right hp, hd]
      exact congrArg (Option.map (fun (e, u) => (e + 1, u))) hf
    · have hdiv : (p.1 : 𝓞 K) + p.2 * hω.toInteger =
          (1 - hω.toInteger) * ((q.1 : 𝓞 K) + q.2 * hω.toInteger) := divideLambda_sound hω hd
      rw [hdiv, he, pow_succ', mul_assoc]
termination_by (eisensteinNorm p).toNat
decreasing_by exact divideLambda_norm_decreases hp hd

end OEIS.A060748
