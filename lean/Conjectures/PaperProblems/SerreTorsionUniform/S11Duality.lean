import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Forms/Duality.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Derivative Matrix Finset LaurentSeries SetLike
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} [NeZero N] {k : ℤ}

variable (N) in

def IsExactSeries (φ : ℂ⸨X⸩) : Prop := ∀ n, n = 0 ∨ ¬(N : ℤ) ∣ n → φ.coeff n = 0

variable (N) in

theorem isExactSeries_j_pow_mul (m : ℕ) :
    IsExactSeries N ((jFunction N).series ^ m * (levelOneMonomial N 2 1 (-1)).series) := by
  intro n hn
  set j := jFunction N
  have exact : (j ^ (m + 1)).deriv = -(m + 1 : ℂ) • (j ^ m * levelOneMonomial N 2 1 (-1)) := by
    apply QSeriesFunction.ext
    intro τ
    simp [j, normalizedDerivOfComplex_pow _ _ mdifferentiable_jInvariant,
      normalizedDeriv_jInvariant]
    ring

  have zero : n / N * (j.series ^ (m + 1)).coeff n = 0 := by
    obtain rfl | not_dvd := hn
    · simp
    · exact mul_eq_zero_of_right _ <| (j ^ (m + 1)).hasQExpansion
        |>.coeff_eq_zero_of_not_dvd (by simp [j, jInvariant_smul, -ModularGroup.sl_moeb]) not_dvd
  simpa [zero, Nat.cast_add_one_ne_zero, -neg_add_rev] using congr(($exact).series.coeff n)

open Polynomial in

theorem exists_eq_aeval_j_mul_of_coeff_eq_zero {χ : ℂ⸨X⸩}
    (vanishes : ∀ m : ℕ, IsExactSeries N ((jFunction N).series ^ m * χ)) :
    ∃ P : ℂ[X], χ = (P.aeval (jFunction N) * levelOneMonomial N 2 1 (-1)).series := by

  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop χ
  induction A using Nat.strong_induction_on generalizing χ with | _ A ih
  obtain rfl | ne := eq_or_ne χ 0
  · exact ⟨0, by simp⟩
  have start := startsWith_order χ
  set c := χ.coeff χ.order
  have c_ne : c ≠ 0 := by simpa [c]
  obtain ⟨m | a, order_eq⟩ : (N : ℤ) ∣ χ.order := by
    by_contra not_dvd
    exact ne (by simpa using vanishes 0 _ (.inr not_dvd))
  ·
    have constant : StartsWith ((jFunction N).series ^ m * χ) 0 c := by
      simpa [order_eq, mul_comm] using ((startsWith_jFunction N).pow m).mul start
    exact absurd (constant.coeff_eq.symm.trans (vanishes m 0 (.inl rfl))) c_ne

  let ψ := c • ((jFunction N).series ^ a * (levelOneMonomial N 2 1 (-1)).series)
  have leading : StartsWith ψ χ.order c := by
    simpa [ψ, order_eq, Int.negSucc_eq, mul_add, mul_comm, add_comm] using
      (((startsWith_jFunction N).pow a).mul (startsWith_levelOneMonomial N 2 1 (-1))).smul c
  have rest (m : ℕ) : IsExactSeries N ((jFunction N).series ^ m * (χ - ψ)) := fun n hn => by
    simp [ψ, mul_sub, mul_smul_comm, ← mul_assoc, ← pow_add, vanishes m n hn,
      isExactSeries_j_pow_mul N _ n hn]
  have le : -A ≤ χ.order := le_of_le_orderTop pole_le c_ne
  have neg : χ.order < 0 := order_eq ▸ mul_neg_of_pos_of_neg (mod_cast NeZero.pos N) (by simp)
  obtain ⟨P, eq⟩ := ih (A - 1) (by omega) rest (start.le_orderTop_sub leading)
  exact ⟨P + c • X ^ a, by simp [add_mul, ← eq, ψ]⟩

variable (N) in

theorem exists_levelOneMonomial_eq_mul (hk : Even k) :
    ∃ μ ν, (fun _ => μ) ∈ arithmeticForms N (-k) ∧ (fun _ => ν) ∈ arithmeticForms N (k + 2) ∧
      levelOneMonomial N 2 1 (-1) = μ * ν := by

  obtain ⟨a, b, ha, hb, n, dvd⟩ : ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 1 ∧ 12 ∣ k + 2 - 4 * a - 6 * b :=
    ⟨((k + 2) % 3).toNat, ((k + 2) % 4 / 2).toNat, by grind⟩
  have weight : 4 * a + 6 * b + 12 * n = k + 2 := by omega
  have weight' : 4 * (2 - a : ℕ) + 6 * (1 - b : ℕ) + 12 * (-1 - n) = -k := by omega
  refine ⟨_, _, weight' ▸ levelOneMonomial_mem_arithmeticForms ..,
    weight ▸ levelOneMonomial_mem_arithmeticForms .., ?_⟩
  apply QSeriesFunction.ext
  intro τ
  simp only [map_mul, Pi.mul_apply, levelOneMonomial_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (E₄ τ ^ (2 - a)), pow_sub_mul_pow _ ha,
    pow_sub_mul_pow _ hb, ← zpow_add₀ (discriminant_ne_zero τ), sub_add_cancel]

theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommGroup M] [Module (QSeriesFunction N) M]
    {I : Submodule (QSeriesFunction N) M} {x : MatMod N → M} (even : ∀ W, x (-W) = x W)
    (pairing_mem : ∀ k, Even k → ∀ f ∈ arithmeticForms N k, ∑ W, f W • x W ∈ I)
    (Y : MatMod N) : x Y ∈ I := by

  obtain ⟨s, vanishes⟩ : ∃ s : Finset (MatMod N), ∀ W ∉ s, W ≠ Y → W ≠ -Y → x W = 0 :=
    ⟨univ, by simp⟩
  induction s using Finset.induction generalizing x with
  | empty =>

    have sum_eq : ∑ W, x W = (#{Y, -Y} : QSeriesFunction N) • x Y := by
      rw [← sum_subset (subset_univ {Y, -Y}) (by grind), Nat.cast_smul_eq_nsmul]
      exact sum_eq_card_nsmul (by simp [even])
    have unit : IsUnit (#{Y, -Y} : QSeriesFunction N) := QSeriesFunction.isUnit_of_ne_zero (by simp)
    simpa [sum_eq, I.smul_mem_iff_of_isUnit unit] using pairing_mem 0 .zero 1 (one_mem_graded _)
  | insert Z s _ ih =>
    by_cases ne : Z = Y ∨ Z = -Y
    · exact ih even pairing_mem (by grind)

    obtain ⟨k, θ, hθ, separates⟩ := exists_mem_arithmeticForms_ne ne
    have hk := even_two_mul (k : ℤ)
    have unit : IsUnit (θ Y - θ Z) := QSeriesFunction.isUnit_of_ne_zero (by simpa [sub_eq_zero])
    refine (I.smul_mem_iff_of_isUnit unit).1 <| ih (x := fun W => (θ W - θ Z) • x W)
      (by simp [even, apply_neg_of_mem_forms hθ.mem_forms hk]) (fun l hl f hf => ?_)
      fun W => by by_cases h : W = Z <;> simp +contextual [h, vanishes]
    simpa [sub_smul, smul_sub, smul_sum, mul_smul, smul_comm (θ Z)] using
      sub_mem (pairing_mem _ (hl.add hk) _ (mul_mem_graded hf hθ))
        (I.smul_mem (θ Z) (pairing_mem l hl f hf))

section Duality

variable {γ : MatMod N → ℂ⸨X⸩}
  (vanishes : ∀ f ∈ arithmeticForms N 0, IsExactSeries N (∑ Y, (f Y).series * γ Y))
include vanishes

theorem exists_levelOne_series_eq_sum_mul (hk : Even k) {f} (hf : f ∈ arithmeticForms N k) :
    ∃ T, (fun _ => T) ∈ forms N (MatMod N) (k + 2) ∧ T.series = ∑ Y, (f Y).series * γ Y := by

  set χ := ∑ Y, (f Y).series * γ Y
  obtain ⟨μ, ν, hμ, hν, split⟩ := exists_levelOneMonomial_eq_mul N hk
  have orthogonal (m : ℕ) : IsExactSeries N ((jFunction N).series ^ m * (μ.series * χ)) := by
    have function : (fun Y => jFunction N ^ m * (μ * f Y)) ∈ arithmeticForms N 0 := by
      simpa using! mul_mem_graded (pow_mem_graded m jFunction_mem_arithmeticForms)
        (mul_mem_graded hμ hf)
    simpa only [χ, mul_sum, map_mul, map_pow, mul_assoc] using vanishes _ function
  obtain ⟨P, eq⟩ : ∃ P : Polynomial ℂ, μ.series * χ = (μ * (P.aeval (jFunction N) * ν)).series := by
    simpa only [split, mul_left_comm μ] using exists_eq_aeval_j_mul_of_coeff_eq_zero orthogonal
  have ne : μ.series ≠ 0 := fun zero => by
    simpa [split, zero] using (startsWith_levelOneMonomial N 2 1 (-1)).coeff_eq
  refine ⟨P.aeval (jFunction N) * ν, fun g Y τ => ?_, mul_left_cancel₀ ne eq.symm⟩
  simp [hν.mem_forms g Y τ, jInvariant_smul, mul_left_comm, -ModularGroup.sl_moeb]

theorem exists_weight_two_series_eq_of_even (even : ∀ Y, γ (-Y) = γ Y) :
    ∃ u ∈ forms N (MatMod N) 2, ∀ Y, (u Y).series = γ Y := by

  have converges (Y) : ∃ u : QSeriesFunction N, u.series = γ Y := by
    let := (QSeriesFunction.series (N := N)).toAlgebra
    refine Submodule.mem_one.1 (mem_of_forall_sum_smul_mem even (fun k hk f hf => ?_) Y)
    obtain ⟨T, -, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hk hf
    exact Submodule.mem_one.2 ⟨T, T_eq⟩
  choose u hu using converges
  have u_neg (Y) : u (-Y) = u Y := QSeriesFunction.series_injective (by rw [hu, hu, even])
  refine ⟨u, fun g Y τ => ?_, hu⟩

  set c := denom g τ
  have c_ne : c ≠ 0 := denom_ne_zero g τ
  have pairing (k) (hk : Even k) (f) (hf : f ∈ arithmeticForms N k) :
      ∑ W, f W τ * u (reduce N g * W) (g • τ) = ∑ W, f W τ * (c ^ 2 * u W τ) := by
    obtain ⟨T, hT, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hk hf
    replace T_eq : T = ∑ W, f W * u W :=
      QSeriesFunction.series_injective (by simpa [hu] using T_eq)
    apply mul_left_cancel₀ (zpow_ne_zero k c_ne)
    calc _ = ∑ W, f W (g • τ) * u W (g • τ) := (sum_apply_smul_mul hf.mem_forms ..).symm
      _ = T (g • τ) := by simp [T_eq]
      _ = c ^ (k + 2) * T τ := hT g Y τ
      _ = _ := by simp [T_eq, zpow_add₀ c_ne, mul_left_comm _ (c ^ 2), ← mul_sum, mul_assoc]

  let := (QSeriesFunction.value (N := N) τ).toModule
  have difference :
      u (reduce N g * Y) (g • τ) - c ^ 2 * u Y τ ∈ (⊥ : Submodule (QSeriesFunction N) ℂ) :=
    mem_of_forall_sum_smul_mem (x := fun W => u (reduce N g * W) (g • τ) - c ^ 2 * u W τ)
      (by simp [u_neg])
      (by simpa only [smul_sub, sum_sub_distrib, Submodule.mem_bot, sub_eq_zero] using! pairing) Y
  simpa [sub_eq_zero] using! difference

end Duality

open Function.Periodic in

theorem exists_hasSum_dual {l : ℕ → Module.Dual ℂ (MatMod N → ℂ)}
    (kills : ∀ f ∈ arithmeticForms N 0, ∀ n : ℤ, n = 0 ∨ ¬(N : ℤ) ∣ n →
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (n - m)) 0) :
    ∃ u ∈ forms N (MatMod N) 2, ∀ c : MatMod N → ℂ, (∀ Y, c (-Y) = c Y) → ∀ τ : ℍ,
      HasSum (fun m : ℕ => qParam N τ ^ m * l m c) (∑ Y, c Y * u Y τ) := by

  let e (Y : MatMod N) : MatMod N → ℂ := (2⁻¹ : ℂ) • (Pi.single Y 1 + Pi.single (-Y) 1)
  let γ (Y : MatMod N) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ (.mk (l · (e Y)))
  have expand {c : MatMod N → ℂ} (even : ∀ Y, c (-Y) = c Y) (m : ℕ) :
      ∑ Y, c Y * l m (e Y) = l m c := by
    have sum_e : ∑ Y, c Y • e Y = c := funext fun W => by
      simp [e, Pi.single_apply, sum_add_distrib, ← neg_eq_iff_eq_neg, even, ← mul_add]
      ring
    simpa using congr(l m $sum_e)

  obtain ⟨u, hu, series_eq⟩ : ∃ u ∈ forms N (MatMod N) 2, ∀ Y, (u Y).series = γ Y := by
    refine exists_weight_two_series_eq_of_even (fun f hf n hn => ?_)
      fun Y => by simp only [γ, e, neg_neg, add_comm]
    have pairing : HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (n - m))
        ((∑ Y, (f Y).series * γ Y).coeff n) := by
      simpa [expand, apply_neg_of_mem_forms hf.mem_forms, HahnSeries.coeff_sum] using hasSum_sum
        fun Y (_ : Y ∈ univ) => hasSum_coeff_mul_ofPowerSeries (f Y).series (l · (e Y)) n
    exact pairing.unique (kills f hf n hn)

  refine ⟨u, hu, fun c even τ => ?_⟩
  have sum_eq : (∑ Y, c Y • u Y).series = HahnSeries.ofPowerSeries ℤ ℂ (.mk (l · c)) := by
    ext n
    simp [series_eq, γ, HahnSeries.coeff_sum, PowerSeries.coeff_coe, expand even]
  simpa [mul_comm] using
    hasQExpansion_ofPowerSeries_iff.1 (sum_eq ▸ (∑ Y, c Y • u Y).hasQExpansion :) τ

end Modular
