import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Forms/Family.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Finset LaurentSeries
open scoped MatrixGroups Manifold

namespace Modular

variable {N : ℕ} [NeZero N]

variable (N) in

noncomputable def regularFunctions : Subalgebra ℂ (SL(2, ZMod N) → QSeriesFunction N) :=
  Algebra.adjoin ℂ (.range fun (F : arithmeticForms N 0) g => F.1 g.1)

instance : CoeFun (regularFunctions N) fun _ => SL(2, ZMod N) → QSeriesFunction N := ⟨Subtype.val⟩

theorem IsArithmeticForm.mem_regularFunctions {F : MatMod N → QSeriesFunction N}
    (hF : IsArithmeticForm 0 F) : (fun g => F g.1) ∈ regularFunctions N :=
  Algebra.subset_adjoin ⟨⟨F, hF⟩, rfl⟩

namespace regularFunctions

section

variable (f : regularFunctions N)

theorem exists_eq_sum :
    ∃ c : arithmeticForms N 0 →₀ ℂ, ∑ F ∈ c.support, c F • (fun g => F.1 g.1) = ⇑f := by

  let ρ : arithmeticForms N 0 →* _ := ⟨⟨fun F (g : SL(2, ZMod N)) => F.1 g, rfl⟩, fun _ _ => rfl⟩
  have span_eq : (Algebra.adjoin ℂ (.range ρ)).toSubmodule = .span ℂ (.range ρ) :=
    Algebra.adjoin_coe_eq_span ℂ (MonoidHom.mrange ρ)
  exact Finsupp.mem_span_range_iff_exists_finsupp.1 (span_eq.le f.2)

theorem mem_forms : ⇑f ∈ forms N SL(2, ZMod N) 0 := by
  obtain ⟨c, eq⟩ := exists_eq_sum f
  exact eq ▸ Submodule.sum_smul_mem _ _ fun F _ => F.2.coe_mem_forms

theorem apply_smul (γ : SL(2, ℤ)) (g : SL(2, ZMod N)) (τ : ℍ) : f (γ * g) (γ • τ) = f g τ :=
  mem_forms_zero.1 (mem_forms f) γ g τ

theorem apply_ne_zero (ne : f ≠ 0) (g : SL(2, ZMod N)) : f g ≠ 0 := by
  refine fun zero => ne (Subtype.ext (funext fun h => QSeriesFunction.ext fun τ => ?_))
  obtain ⟨γ, hγ⟩ := exists_coe_eq (g * h⁻¹)
  simp [← apply_smul f γ h, hγ, zero]

open SpecialLinearGroup in

theorem exists_isConjugate (σ : ℂ ≃+* ℂ) : ∃ e : Equiv.Perm SL(2, ZMod N),
    ∃ f' : regularFunctions N, ∀ g, (f g).IsConjugate σ (f' (e g)) := by

  obtain ⟨S, S_eq⟩ := isUnit_cyclotomicMatrix N σ
  let e : Equiv.Perm SL(2, ZMod N) := MulAut.congr toGLKerEquiv.symm (MulAut.conjNormal S)
  have sheet (g) : (e g).1 * S = S * g.1 := S.inv_mul_cancel_right _
  have conj (F : arithmeticForms N 0) (g) : (F.1 g.1).IsConjugate σ (F.1 (e g * S)) := by
    simpa only [sheet, ← S_eq] using F.2.isConjugate σ g
  obtain ⟨c, eq⟩ := exists_eq_sum f
  have mem : (∑ F ∈ c.support, σ (c F) • fun g => F.1 (g.1 * S)) ∈ regularFunctions N :=
    sum_mem fun F _ => Subalgebra.smul_mem _ (F.2.comp_mul_right S).mem_regularFunctions _
  refine ⟨e, ⟨_, mem⟩, fun g => ?_⟩

  ext m
  simp [← eq, HahnSeries.coeff_sum, (conj _ g).map_coeff]

def translate (h : SL(2, ZMod N)) : regularFunctions N where
  val g := f (g * h)
  property := by
    have le : regularFunctions N ≤
        (regularFunctions N).comap (AlgHom.pi fun g => Pi.evalAlgHom ℂ _ (g * h)) :=
      Algebra.adjoin_le <| Set.range_subset_iff.2 fun F =>
        (F.2.comp_mul_right h).mem_regularFunctions
    exact le f.2

@[simp] theorem translate_val (h g : SL(2, ZMod N)) : (translate f h).val g = f (g * h) := rfl

end

variable (O : ValuationSubring ℂ) (g : SL(2, ZMod N)) (f : regularFunctions N)

theorem exists_isGreatest_valuation_coeff :
    ∃ a, IsGreatest (.range fun n => O.valuation ((f g).series.coeff n)) a := by

  obtain ⟨c, eq⟩ := exists_eq_sum f
  let R := cyclotomicIntegers N
  have finite : {z : ℂ | z ^ N = 1}.Finite :=
    .ofFinset _ fun _ => Polynomial.mem_nthRootsFinset (NeZero.pos N) 1
  have : IsNoetherianRing R := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, finite, rfl⟩)
  have mem (n) : (f g).series.coeff n ∈ Submodule.span R (.range c) := by
    simpa [← eq, HahnSeries.coeff_sum, mul_comm] using! sum_mem (t := c.support) fun F _ =>
      Submodule.smul_mem _ (⟨_, F.2.mem_coeffSubring g n⟩ : R)
        (Submodule.subset_span (Set.mem_range_self F))
  obtain ⟨n, largest⟩ := O.valuation.exists_forall_le_of_fg (Submodule.fg_span c.finite_range)
    (fun r => O.valuation_le_one ⟨_, cyclotomicIntegers_le O r.2⟩) mem
  exact ⟨_, ⟨n, rfl⟩, Set.forall_mem_range.2 largest⟩

noncomputable def gaussNorm : Valuation (regularFunctions N) O.ValueGroup :=
  have largest (f) := (exists_isGreatest_valuation_coeff O g f).choose_spec
  { toFun f := (exists_isGreatest_valuation_coeff O g f).choose
    map_zero' := (largest 0).unique (by simp)
    map_one' := (largest 1).unique <| by
      simp [IsGreatest, mem_upperBounds, HahnSeries.coeff_one, apply_ite O.valuation, ite_le_one]
    map_mul' f h := (largest (f * h)).unique <| by
      simpa using isGreatest_valuation_coeff_mul (largest f) (largest h)
    map_add_le_max' f h := by
      obtain ⟨n, eq⟩ := (largest (f + h)).1
      exact eq.ge.trans <| (O.valuation.map_add ..).trans <|
        max_le_max ((largest f).2 ⟨n, rfl⟩) ((largest h).2 ⟨n, rfl⟩) }

theorem isGreatest_gaussNorm :
    IsGreatest (.range fun n => O.valuation ((f g).series.coeff n)) (gaussNorm O g f) :=
  Exists.choose_spec _

theorem valuation_coeff_le_gaussNorm (n : ℤ) :
    O.valuation ((f g).series.coeff n) ≤ gaussNorm O g f :=
  (isGreatest_gaussNorm O g f).2 ⟨n, rfl⟩

@[simp] theorem gaussNorm_translate (h : SL(2, ZMod N)) :
    gaussNorm O g (translate f h) = gaussNorm O (g * h) f := rfl

variable {O g f} {γ : O.ValueGroup}

theorem gaussNorm_le_iff : gaussNorm O g f ≤ γ ↔ ∀ n, O.valuation ((f g).series.coeff n) ≤ γ :=
  (isLUB_le_iff (isGreatest_gaussNorm O g f).isLUB).trans Set.forall_mem_range

theorem gaussNorm_le_of_forall_cusp
    (bound : ∀ g, 1 ≤ (f g).series.orderTop ∨ gaussNorm O g f ≤ γ) : gaussNorm O g f ≤ γ := by

  obtain ⟨g₀, largest⟩ := Finite.exists_max fun g => gaussNorm O g f
  set M := gaussNorm O g₀ f
  let χ (l) := ∑ t ∈ powersetCard l univ, ∏ g ∈ t, translate f g
  obtain ⟨l, hl, large⟩ : ∃ l ∈ Icc 1 _, M ^ l ≤ gaussNorm O 1 (χ l) := by
    simpa only [esymm_map_val, gaussNorm_translate, one_mul] using
      (gaussNorm O 1).exists_pow_le_map_esymm (Multiset.mem_map_of_mem (translate f) (mem_univ g₀))

  have small (n) (hn : n ≤ 0) (t) (ht : t ∈ powersetCard l univ) :
      O.valuation ((∏ g ∈ t, (f g).series).coeff n) ≤ γ * M ^ (l - 1) := by
    obtain ⟨-, rfl⟩ := mem_powersetCard.1 ht
    by_cases! vanishes : ∀ d ∈ t, 1 ≤ (f d).series.orderTop
    · simp [le_orderTop_iff.1 (le_orderTop_prod vanishes le_rfl) n (by simp; grind)]
    obtain ⟨d, hd, pole⟩ := vanishes
    calc _ ≤ ∏ g ∈ t, gaussNorm O g f := by
          simpa using valuation_coeff_le_gaussNorm O 1 (∏ g ∈ t, translate f g) n
      _ ≤ _ := by
          grw [← mul_prod_erase t _ hd, (bound d).resolve_left pole.not_ge,
            prod_le_pow_card _ _ M fun g _ => largest g, card_erase_of_mem hd]

  have norm_le : gaussNorm O 1 (χ l) ≤ γ * M ^ (l - 1) := by
    simpa [gaussNorm_le_iff, χ] using coeff_mem_of_forall_nonpos (S := O.valuation.leAddSubgroup _)
      (sum_prod_apply_smul (regularFunctions.mem_forms f) l) fun n hn => by
        simpa [HahnSeries.coeff_sum] using O.valuation.map_sum_le (small n hn)

  refine (largest g).trans (not_lt.1 fun lt => (large.trans norm_le).not_gt ?_)
  rw [← mul_pow_sub_one (n := l) (by grind) M]
  exact mul_lt_mul_of_pos_right lt (pow_pos (zero_le.trans_lt lt) _)

end regularFunctions

open regularFunctions

variable (N) in

noncomputable def riemannRochSpace (A : SL(2, ZMod N) → ℤ) : Submodule ℂ (regularFunctions N) where
  carrier := {f | ∀ g, (-A g : ℤ) ≤ (f g).series.orderTop}; add_mem' hf hf' g := le_orderTop_add (hf g) (hf' g)
  zero_mem' := by simp
  smul_mem' c _ hf g := by simpa using le_orderTop_smul (hf g) c

instance (A : SL(2, ZMod N) → ℤ) : Module.Finite ℂ (riemannRochSpace N A) := by
  let truncate : riemannRochSpace N A →ₗ[ℂ] (Σ g, Icc (-A g) 0) → ℂ :=
    { toFun f t := (f.1 t.1).series.coeff t.2
      map_add' _ _ := rfl
      map_smul' := by simp [funext_iff] }
  refine .of_injective truncate ((injective_iff_map_eq_zero _).2 fun ⟨f, pole_le⟩ zero => ?_)
  have vanishes (g) : 1 ≤ (f g).series.orderTop := le_orderTop_iff.2 fun n hn => by
    obtain below | le := lt_or_ge n (-A g)
    · exact le_orderTop_iff.1 (pole_le g) n below
    · exact congrFun zero ⟨g, n, mem_Icc.2 ⟨le, by omega⟩⟩
  have norm_le (g) : gaussNorm ⊤ g f ≤ 0 := gaussNorm_le_of_forall_cusp fun g => .inl (vanishes g)
  refine Subtype.ext (Subtype.ext (funext fun g => QSeriesFunction.series_injective ?_))
  ext n
  simpa using gaussNorm_le_iff.1 (norm_le g) n

end Modular
