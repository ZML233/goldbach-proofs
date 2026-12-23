import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S19Legendre

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/LocalIntersection.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Finset
open scoped MatrixGroups CongruenceSubgroup Manifold Classical

namespace Modular

open modularFunctions (holo)

variable {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] {P Q R : ℍ} {m μ : ℕ}

theorem IsCongruent.jInvariant_mem (hQ : IsCongruent O N (1, Q) (1, P)) (hP : jInvariant P ∈ O) :
    jInvariant Q ∈ O := by
  simpa using add_mem
    (O.mem_of_valuation_le_one _ (hQ _ jFunction_mem_arithmeticForms).le) hP

theorem exists_eq_zero_of_not_isCongruent (hP : jInvariant P ∈ O) (hQ : jInvariant Q ∈ O) :
    ∃ G : modularFunctions N O, O.valuation (G.1 P) = 1 ∧
      ∀ γ : SL(2, ℤ), ¬IsCongruent O N (1, γ • Q) (1, P) → G.1 (γ • Q) = 0 := by

  have separate (Y : {Y // ¬IsCongruent O N (Y, Q) (1, P)}) :
      ∃ f ∈ arithmeticForms N 0, 1 ≤ O.valuation (f Y Q - f 1 P) := by
    simpa [IsCongruent] using Y.2
  choose f hf separates using separate
  let G (Y) : modularFunctions N O :=
    algebraMap O _ ⟨f Y Y Q, (hf Y).apply_mem Y hQ⟩ - ⟨f Y 1, (hf Y).mem_modularFunctions⟩
  have unit (Y) : O.valuation ((G Y).1 P) = 1 := (separates Y).antisymm'
    ((O.valuation_le_one_iff _).2 (apply_mem_of_mem_modularFunctions (G Y).2 hP))
  refine ⟨∏ Y, G Y, by simp [unit], fun γ outside => ?_⟩
  obtain ⟨Y, hY : 1 = reduce N γ * Y⟩ := (isUnit_reduce N γ).dvd
  have far : ¬IsCongruent O N (Y, Q) (1, P) := fun near =>
    outside (by simpa only [← hY] using near.smul γ)
  have zero : (G ⟨Y, far⟩).1 (γ • Q) = 0 :=
    sub_eq_zero.2 (by simpa only [← hY] using! ((hf _).apply_smul Y γ Q).symm)
  simpa [Finset.prod_eq_zero_iff] using ⟨Y, far, zero⟩

variable (even : 2 ∣ N) (hN : O.valuation (6 * N) = 1)
include even hN

theorem IsCongruent.exists_smul_eq_of_modularLambda_eq (congruent : IsCongruent O N (1, R) (1, Q))
    (j_mem : jInvariant Q ∈ O) (eq : modularLambda R = modularLambda Q) :
    ∃ γ ∈ Γ(N), γ • R = Q := by

  obtain ⟨γ, level_two, rfl⟩ := modularLambda_eq_iff.1 eq
  have near : IsCongruent O N (reduce N γ * reduce N 1, γ • R) (reduce N 1, γ • R) := by
    simpa using congruent.smul γ
  have fixed (a) : (reduce 2 γ).mulVec a = a := by
    rw [mem_Gamma_iff_reduce.1 level_two, Matrix.one_mulVec]
  obtain one | neg_one : reduce N γ = 1 ∨ reduce N γ = -1 := by
    simpa using levelStructure_rigidity hN j_mem even near (by simp)
      (by decide) (by decide) (by decide) (fixed ![1, 0]) (fixed ![0, 1])
  · exact ⟨γ, mem_Gamma_iff_reduce.2 one, rfl⟩
  · exact ⟨-γ, mem_Gamma_iff_reduce.2 (by simp [neg_one]), by simp⟩

noncomputable def modularLambdaSub (hQ : jInvariant Q ∈ O) : modularFunctions N O :=
  have mem := modularLambda_mem_modularFunctions even hN
  ⟨modularLambda, mem⟩ - algebraMap O _ ⟨modularLambda Q, apply_mem_of_mem_modularFunctions mem hQ⟩

variable {f : modularFunctions N O} (hQ : jInvariant Q ∈ O)

open Polynomial in

theorem exists_modularLambdaSub_mul_eq :
    ∃ k, (modularLambdaSub even hN hQ * k).1 = fun τ => jInvariant τ - jInvariant Q := by

  let u := modularLambda Q * (modularLambda Q - 1)
  have twelve : O.valuation 12 = 1 := mod_cast valuation_six_mul_of_dvd hN even
  let w : O :=
    ⟨u⁻¹ ^ 2, O.mem_of_valuation_le_one _ (by simp [u, valuation_modularLambda twelve hQ])⟩
  let j : modularFunctions N O :=
    ⟨jInvariant, by simpa using (jFunction_mem_arithmeticForms (N := N)).mem_modularFunctions⟩
  let l : modularFunctions N O := ⟨modularLambda, modularLambda_mem_modularFunctions even hN⟩
  let c := algebraMap O (modularFunctions N O) ⟨_, apply_mem_of_mem_modularFunctions l.2 hQ⟩
  let Φ := w • (256 * (X ^ 2 - X + 1) ^ 3 - C j * (X * (X - 1)) ^ 2)
  have difference (τ : ℍ) : (Φ.eval l - Φ.eval c).1 τ = jInvariant τ - jInvariant Q := by
    have cast : (256 : modularFunctions N O).1 τ = 256 := rfl
    simp [Φ, w, j, l, c, u, cast, Algebra.smul_def, ← legendreJ_modularLambda, legendreJ]
    field [modularLambda_ne_zero]
  obtain ⟨k, factor⟩ : l - c ∣ Φ.eval l - Φ.eval c := Φ.sub_dvd_eval_sub l c
  exact ⟨k, funext fun τ => congr(($factor).1 τ).symm.trans (difference τ)⟩

theorem modularLambdaSub_pow_dvd (nonCM : NonCM Q)
    (vanishes : ∀ R, modularLambda R = modularLambda Q → m ≤ orderAt f.1 R) :
    modularLambdaSub even hN hQ ^ m ∣ f := by

  obtain ⟨k, factor⟩ := exists_modularLambdaSub_mul_eq even hN hQ
  set t := modularLambdaSub even hN hQ
  have order_le (R : ℍ) : orderAt (t.1 ^ m) R ≤ orderAt f.1 R := by
    rw [orderAt_pow (holo t)]
    by_cases! eq : modularLambda R ≠ modularLambda Q
    · simp [orderAt_of_ne_zero (f := t.1) (sub_ne_zero.2 eq)]
    have simple : orderAt t.1 R + orderAt k.1 R ≤ 1 := by
      rw [← orderAt_mul (holo t) (holo k), ← MulMemClass.coe_mul, factor,
        nonCM.orderAt_jInvariant_sub]
      split_ifs <;> simp
    grw [le_self_add.trans simple, mul_one, vanishes R eq]
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le (holo f) (holo (t ^ m)) order_le
  have cleared : K * (fun τ => jInvariant τ - jInvariant Q) ^ m ∈ modularFunctions N O := by
    simpa [← factor, eq, mul_pow, mul_left_comm, mul_assoc] using (f * k ^ m).2
  exact ⟨⟨K, mem_modularFunctions_of_mul_pow_mem hQ hK cleared⟩, Subtype.ext eq⟩

variable (hP : jInvariant P ∈ O)
include hP

theorem exists_modularLambdaSub_pow_dvd_mul (nonCM : NonCM Q)
    (congruent : IsCongruent O N (1, Q) (1, P)) (le_order : m ≤ orderAt f.1 Q) :
    ∃ G : modularFunctions N O, O.valuation (G.1 P) = 1 ∧
      modularLambdaSub even hN hQ ^ m ∣ G * f := by

  obtain ⟨G, unit, vanishes⟩ := exists_eq_zero_of_not_isCongruent (N := N) hP hQ
  refine ⟨G ^ m, by simp [unit], modularLambdaSub_pow_dvd even hN hQ nonCM fun R eq => ?_⟩
  push_cast
  rw [orderAt_mul ((holo G).pow m) (holo f), orderAt_pow (holo G)]
  by_cases inside : IsCongruent O N (1, R) (1, P)
  ·
    have near : IsCongruent O N (1, R) (1, Q) := inside.trans congruent.symm
    obtain ⟨δ, hδ, rfl⟩ := near.exists_smul_eq_of_modularLambda_eq even hN hQ eq
    simp only [← orderAt_comp_smul f.1, apply_smul_of_mem_modularFunctions f.2 hδ] at le_order
    exact le_add_left le_order
  ·
    obtain ⟨γ, -, rfl⟩ := modularLambda_eq_iff.1 eq.symm
    have one_le : 1 ≤ orderAt G.1 (γ • Q) := Order.one_le_iff_ne_zero.2 <|
      (orderAt_eq_zero_iff (holo G) _).not_left.2 (vanishes γ inside)
    grw [← le_self_add, ← one_le, mul_one]

theorem valuation_taylorCoeff_le_one (nonCM : NonCM P) (hμ : μ ≤ orderAt f.1 P) :
    O.valuation (taylorCoeff μ f P) ≤ 1 := by

  let t := modularLambdaSub even hN hP
  obtain ⟨G, unit, K, eq : G * f = t ^ μ * K⟩ :=
    exists_modularLambdaSub_pow_dvd_mul even hN hP hP nonCM (by simp [IsCongruent]) hμ
  have level : O.valuation N = 1 :=
    O.valuation.map_natCast_eq_one_of_dvd (dvd_mul_left N 6) (mod_cast hN)
  have deriv_mem : invariantDeriv t ∈ modularFunctions N O :=
    invariantDeriv_mem_modularFunctions t.2 (O.mem_of_valuation_le_one _ (by simp [level]))
  calc _ = O.valuation (taylorCoeff μ (G * f).1 P) := by
        simp [taylorCoeff_mul (holo G) (holo f) hμ, unit]
    _ = O.valuation (invariantDeriv t P ^ μ * K.1 P) := by
        simp [eq, taylorCoeff_pow_mul (holo t) (holo K) (sub_self _)]
    _ ≤ 1 := (O.valuation_le_one_iff _).2 <|
        apply_mem_of_mem_modularFunctions (mul_mem (pow_mem deriv_mem μ) K.2) hP

theorem valuation_taylorCoeff_le {f} (hf : f ∈ modularFunctions N O) (nonCM : NonCM P)
    (hμ : μ ≤ orderAt f P) {s : Finset ℂ}
    (zeros : ↑s ⊆ (modularLambda P - modularLambda ·) '' {Q | NonCM Q ∧
      IsCongruent O N (1, Q) (1, P) ∧ modularLambda Q ≠ modularLambda P ∧ m ≤ orderAt f Q}) :
    O.valuation (taylorCoeff μ f P) ≤ (∏ y ∈ s, O.valuation y) ^ m := by

  lift f to modularFunctions N O using hf
  induction s using cons_induction generalizing f with
  | empty => simpa using valuation_taylorCoeff_le_one even hN hP nonCM hμ
  | cons y s hy ih =>
    obtain ⟨⟨Q, ⟨nonCM_Q, congruent, ne, le_order⟩, rfl⟩, others⟩ := (forall_mem_cons ..).1 zeros
    let t := modularLambdaSub even hN (congruent.jInvariant_mem hP) ^ m
    obtain ⟨G, unit, K, eq⟩ :=
      exists_modularLambdaSub_pow_dvd_mul even hN _ hP nonCM_Q congruent le_order
    replace eq : G.1 * f = t * K := congr(($eq).1)

    have keeps {R} (ne : modularLambda R ≠ modularLambda Q) : orderAt f.1 R ≤ orderAt K.1 R := by
      rw [← orderAt_mul_of_ne_zero (holo t) (holo K) (pow_ne_zero m (sub_ne_zero.2 ne)), ← eq,
        orderAt_mul (holo G) (holo f)]
      exact le_add_self
    have hμK : μ ≤ orderAt K.1 P := hμ.trans (keeps ne.symm)
    calc _ = O.valuation (taylorCoeff μ (G * f) P) := by
          simp [taylorCoeff_mul (holo G) (holo f) hμ, unit]
      _ = O.valuation ((modularLambda P - modularLambda Q) ^ m * taylorCoeff μ K P) := by
          rw [eq, taylorCoeff_mul (holo t) (holo K) hμK]
          rfl
      _ ≤ _ := by
          grw [map_mul, map_pow, ih K hμK fun y mem => by grind [others y mem], prod_cons, mul_pow]

end Modular
