import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S06Translation
import Conjectures.PaperProblems.SerreTorsionUniform.S08JInvariant
import Conjectures.PaperProblems.SerreTorsionUniform.S31IntegerMatrix

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/Basic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Polynomial Finset LaurentSeries
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups

namespace Modular

variable {N a : ℕ} {ι : Type*} [MulAction SL(2, ZMod N) ι] {k : ℤ} {f : ι → QSeriesFunction N}
  {τ τ' : ℍ} {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

variable (N ι) in

def forms (k : ℤ) : Submodule ℂ (ι → QSeriesFunction N) where
  carrier := {f
    | ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = denom γ τ ^ k * f i τ}; add_mem' hf hf' γ i τ := (congrArg₂ (· + ·) (hf γ i τ) (hf' γ i τ)).trans (mul_add ..).symm
  zero_mem' _ _ _ := (mul_zero _).symm
  smul_mem' c _ hf γ i τ := (congrArg (c * ·) (hf γ i τ)).trans (mul_left_comm ..)

instance : SetLike.GradedMonoid (forms N ι) where
  one_mem _ _ _ := (one_mul _).symm
  mul_mem _ _ _ _ hf hf' γ i τ := (congrArg₂ (· * ·) (hf γ i τ) (hf' γ i τ)).trans <| by
    simp [zpow_add₀, denom_ne_zero, mul_mul_mul_comm]

theorem mem_forms_zero : f ∈ forms N ι 0 ↔
    ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = f i τ :=
  forall₃_congr fun _ _ _ => by rw [zpow_zero, one_mul]

theorem sum_prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (l : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) (γ • τ) =
      (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) τ := by

  simpa [← mem_forms_zero.1 hf γ _ τ] using
    (sum_equiv (MulAction.toPerm (γ : SL(2, ZMod N))).finsetCongr (by simp) (by simp)).symm

theorem prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∏ i, f i) (γ • τ) = (∏ i, f i) τ := by
  simpa only [powersetCard_self, sum_singleton] using sum_prod_apply_smul hf #(univ : Finset ι) γ τ

section

variable [NeZero N]

theorem levelOneMonomial_mem_forms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ forms N ι (4 * a + 6 * b + 12 * n) := fun g _ τ => by
  simp only [levelOneMonomial_apply, levelOne_smul, discriminant_smul, mul_zpow, zpow_mul,
    zpow_natCast, zpow_add₀ (denom_ne_zero g τ), zpow_ofNat]
  ring

theorem coeff_series_eq_stdAddChar_mul (hf : f ∈ forms N ι k) (b : ZMod N) (i : ι) (m : ℤ) :
    (f i).series.coeff m =
      ZMod.stdAddChar (b * m : ZMod N) * (f (translation b • i)).series.coeff m := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have power : translation (b : ZMod N) = (ModularGroup.T ^ b : SL(2, ℤ)) :=
    Subtype.ext (by simp [ModularGroup.coe_T_zpow, ← Matrix.ext_iff, -map_zpow])
  refine (f _).hasQExpansion.coeff_eq_of_T_zpow_smul (f i).hasQExpansion (fun τ => ?_) m
  simpa [power, ModularGroup.coe_T_zpow, ModularGroup.denom_apply, -map_zpow] using
    hf (ModularGroup.T ^ b) i τ

variable [Fintype ι] (hf : f ∈ forms N ι 0) (mem : ∀ i, (f i).series ∈ coeffSubring O.toSubring)
  (pole_le : ∀ i, (-(a * N) : ℤ) ≤ (f i).series.orderTop)
include hf mem pole_le

theorem valuation_apply_le_max_jInvariant_pow (i : ι) (τ : ℍ) :
    O.valuation (f i τ) ≤ max 1 (O.valuation (jInvariant τ)) ^ a := by

  refine (O.valuation.forall_le_iff_map_esymm_le (s := univ.val.map (f · τ))).2 (fun l => ?_) _
    (by simp)
  let e := ∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i
  have e_pole : (-(l * a * N : ℕ) : ℤ) ≤ e.series.orderTop := by
    simp only [e, map_sum, map_prod]
    exact (HahnSeries.addVal ℤ ℂ).map_le_sum fun t ht =>
      le_orderTop_prod (fun i _ => pole_le i) (by simp [(mem_powersetCard.1 ht).2, mul_assoc])
  have e_mem : e ∈ (coeffSubring O.toSubring).comap QSeriesFunction.series :=
    sum_mem fun t _ => prod_mem fun i _ => mem i
  obtain ⟨P, degree_le, P_mem, e_eq : e = _⟩ :=
    exists_eq_aeval_jFunction (S := O.toAddSubgroup) (sum_prod_apply_smul hf l) e_pole
      fun n _ => e_mem n
  calc _ = O.valuation (e τ) := by simp [e, esymm_map_val]
    _ = O.valuation (P.eval (jInvariant τ)) := by simp [e_eq]
    _ ≤ max 1 (O.valuation (jInvariant τ)) ^ (l * a) :=
      O.valuation.map_eval_le_pow (fun i => (O.valuation_le_one_iff _).2 (P_mem i))
        (by simpa [NeZero.pos] using degree_le) _
    _ = _ := pow_mul' ..

theorem pow_mul_apply_mem_valuationSubring {s : ℂ} (hs : s ∈ O) (hsj : s * jInvariant τ ∈ O)
    (i : ι) : s ^ a * f i τ ∈ O := by
  rw [← O.valuation_le_one_iff] at hs hsj ⊢
  grw [map_mul, map_pow, valuation_apply_le_max_jInvariant_pow hf mem pole_le, ← mul_pow, mul_max,
    mul_one, ← map_mul]
  exact pow_le_one₀ zero_le (max_le hs hsj)

omit pole_le in

theorem apply_mem_of_mem_forms (hj : jInvariant τ ∈ O) (i : ι) : f i τ ∈ O := by
  obtain ⟨a, pole_le⟩ := exists_neg_le_orderTop_of_finite fun i => (f i).series
  simpa using pow_mul_apply_mem_valuationSubring (a := a) hf mem
    (fun i => le_orderTop_mono (pole_le i) (by nlinarith [NeZero.pos N])) O.one_mem (by simpa) i

end

def QSeriesFunction.IsConjugate (F : QSeriesFunction N) (σ : ℂ ≃+* ℂ) (F' : QSeriesFunction N) :
    Prop :=
  mapRingHom (σ : ℂ →+* ℂ) F.series = F'.series

section

variable {F F' G G' : QSeriesFunction N} (hF : F.IsConjugate σ F') (hG : G.IsConjugate σ G')
include hF

theorem QSeriesFunction.IsConjugate.map_coeff (n : ℤ) :
    σ (F.series.coeff n) = F'.series.coeff n := congr(($hF).coeff n)

include hG

theorem QSeriesFunction.IsConjugate.add :
    (F + G).IsConjugate σ (F' + G') := (map_add ..).trans congr($hF + $hG)

theorem QSeriesFunction.IsConjugate.mul :
    (F * G).IsConjugate σ (F' * G') := (map_mul ..).trans congr($hF * $hG)

end

theorem QSeriesFunction.IsConjugate.map_apply [NeZero N] {F F' : QSeriesFunction N}
    (conj : F.IsConjugate σ F') (invariant : ∀ (γ : SL(2, ℤ)) τ, F (γ • τ) = F τ)
    (hj : σ (jInvariant τ) = jInvariant τ') : σ (F τ) = F' τ' := by

  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop F.series
  obtain ⟨Q, -, -, rfl⟩ := exists_eq_aeval_jFunction (S := ⊤) invariant pole_le fun _ _ => trivial

  obtain rfl : (Q.map (σ : ℂ →+* ℂ)).aeval (jFunction N) = F' := by
    refine QSeriesFunction.series_injective (.trans ?_ conj)
    simp [aeval_eq_sum_range, smul_eq_algebraMap_mul, mapRingHom_algebraMap, jFunction,
      mapRingHom_levelOneMonomial]
  simp [eval_eq_sum_range, hj]

theorem MonoidHom.exists_eq_of_sum_eq {A ι : Type*} [Monoid A] {s : Finset ι}
    {χ ψ : ι → A →* ℂ}
    (sum_eq : ∀ a, ∑ i ∈ s, χ i a = ∑ i ∈ s, ψ i a) {i : ι} (hi : i ∈ s) : ∃ j ∈ s, ψ j = χ i := by
  classical
  have count : ∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ) = ∑ k ∈ s, Finsupp.single (ψ k) 1 :=
    linearIndependent_monoidHom A ℂ (funext fun a => by simpa using sum_eq a)
  have occurs : (∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ)) (χ i) ≠ 0 := by
    simpa [Finsupp.single_apply] using ⟨i, hi, rfl⟩
  simpa [count, Finsupp.single_apply] using occurs

theorem exists_sheet_map_apply_eq_of_isConjugate [NeZero N] [Fintype ι]
    (hj : σ (jInvariant τ) = jInvariant τ') (i : ι) : ∃ i' : ι, ∀ f ∈ forms N ι 0,
      ∀ f' : ι → QSeriesFunction N, (∀ i, (f i).IsConjugate σ (f' i)) → σ (f i τ) = f' i' τ' := by

  let pairs : Submonoid ((ι → QSeriesFunction N) × (ι → QSeriesFunction N)) :=
    { carrier :=
        {x | x.1 ∈ SetLike.GradeZero.submonoid (forms N ι) ∧ ∀ i, (x.1 i).IsConjugate σ (x.2 i)}
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun i => (hx.2 i).mul (hy.2 i)⟩
      one_mem' := ⟨one_mem _, fun _ => map_one _⟩ }
  let χ (i) : pairs →* ℂ := ⟨⟨fun x => σ (x.1.1 i τ), map_one σ⟩, fun _ _ => map_mul σ _ _⟩
  let ψ (i) : pairs →* ℂ := ⟨⟨fun x => x.1.2 i τ', rfl⟩, fun _ _ => rfl⟩
  have trace (x : pairs) : σ ((∑ i, x.1.1 i) τ) = (∑ i, x.1.2 i) τ' := by
    have conj : (∑ i, x.1.1 i).IsConjugate σ (∑ i, x.1.2 i) := by
      simpa only [QSeriesFunction.IsConjugate, map_sum] using sum_congr rfl fun i _ => x.2.2 i
    exact conj.map_apply (by simpa [powersetCard_one] using sum_prod_apply_smul x.2.1 1) hj
  obtain ⟨i', -, eq⟩ : ∃ i' ∈ univ, ψ i' = χ i :=
    MonoidHom.exists_eq_of_sum_eq (by simpa using! trace) (mem_univ i)
  exact ⟨i', fun f hf f' conj => congr($eq.symm ⟨(f, f'), hf, conj⟩)⟩

end Modular
