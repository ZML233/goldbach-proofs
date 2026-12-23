import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

section Src_DotTwoCoalgebraFinite

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan

open scoped TensorProduct

universe u v

namespace S17Tb0

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

noncomputable def cR (ψ : Module.Dual k C) : C ⊗[k] C →ₗ[k] C :=
  (TensorProduct.rid k C).toLinearMap ∘ₗ LinearMap.lTensor C ψ

@[local simp] theorem cR_tmul (ψ : Module.Dual k C) (a b : C) : cR ψ (a ⊗ₜ[k] b) = ψ b • a := by
  simp only [cR, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]

noncomputable def cL (φ : Module.Dual k C) : C ⊗[k] C →ₗ[k] C :=
  (TensorProduct.lid k C).toLinearMap ∘ₗ LinearMap.rTensor C φ

@[local simp] theorem cL_tmul (φ : Module.Dual k C) (a b : C) : cL φ (a ⊗ₜ[k] b) = φ a • b := by
  simp only [cL, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

theorem lTensor_cR_assoc (ψ : Module.Dual k C) (z : C ⊗[k] C) (r : C) :
    LinearMap.lTensor C (cR ψ) (TensorProduct.assoc k C C C (z ⊗ₜ[k] r)) = ψ r • z := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, cR_tmul,
      TensorProduct.tmul_smul]
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]

theorem rTensor_cL_assoc_symm (φ : Module.Dual k C) (p : C) (z : C ⊗[k] C) :
    LinearMap.rTensor C (cL φ) ((TensorProduct.assoc k C C C).symm (p ⊗ₜ[k] z)) = φ p • z := by
  induction z using TensorProduct.inductionOn with
  | tmul q r =>
    simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, cL_tmul,
      TensorProduct.smul_tmul']
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]

theorem exists_dual_family {ι : Type*} [DecidableEq ι]
    (e : ι → C) (he : LinearIndependent k e) :
    ∃ ψ : ι → Module.Dual k C, ∀ i j, ψ i (e j) = if i = j then 1 else 0 := by
  classical
  let b := Module.Basis.span he
  have hb : ∀ j, (b j : C) = e j := fun j => congrArg Subtype.val (Module.Basis.span_apply he j)
  have hext : ∀ i, ∃ g : C →ₗ[k] k,
      g ∘ₗ (Submodule.span k (Set.range e)).subtype = b.coord i :=
    fun i => LinearMap.exists_extend (b.coord i)
  choose ψ hψ using hext
  refine ⟨ψ, fun i j => ?_⟩
  have : ψ i (b j : C) = b.coord i (b j) := by
    rw [← hψ i]; rfl
  rw [← hb, this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem eq_sum_cR_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → C) (ψ : ι → Module.Dual k C)
    (hψ : ∀ i j, ψ i (e j) = if i = j then 1 else 0)
    (A : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k
      {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ Submodule.span k (Set.range e), s = a ⊗ₜ[k] b}) :
    t = ∑ l, cR (ψ l) t ⊗ₜ[k] e l := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, -, b, hb, rfl⟩ := hs
      have hbexp : b = ∑ l, ψ l b • e l := by
        induction hb using Submodule.span_induction with
        | mem c hc =>
            obtain ⟨j, rfl⟩ := hc
            rw [Finset.sum_eq_single j]
            · rw [hψ, ite_eq_left rfl, one_smul]
            · intro l _ hlj; rw [hψ, ite_eq_right hlj, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
        | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
        | add c d _ _ hc hd =>
            conv_lhs => rw [hc, hd]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_add, add_smul]
        | smul r c _ hc =>
            conv_lhs => rw [hc]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, smul_eq_mul, mul_smul]
      conv_lhs => rw [hbexp]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [cR_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | zero => simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | add s t _ _ hs ht =>
      conv_lhs => rw [hs, ht]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_add, TensorProduct.add_tmul]
  | smul r s _ hs =>
      conv_lhs => rw [hs]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, TensorProduct.smul_tmul']

theorem eq_sum_tmul_cL {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → C) (φ : ι → Module.Dual k C)
    (hφ : ∀ i j, φ i (u j) = if i = j then 1 else 0)
    (B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k
      {s : C ⊗[k] C | ∃ a ∈ Submodule.span k (Set.range u), ∃ b ∈ B, s = a ⊗ₜ[k] b}) :
    t = ∑ j, u j ⊗ₜ[k] cL (φ j) t := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, ha, b, -, rfl⟩ := hs
      have haexp : a = ∑ j, φ j a • u j := by
        induction ha using Submodule.span_induction with
        | mem c hc =>
            obtain ⟨j, rfl⟩ := hc
            rw [Finset.sum_eq_single j]
            · rw [hφ, ite_eq_left rfl, one_smul]
            · intro l _ hlj; rw [hφ, ite_eq_right hlj, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
        | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
        | add c d _ _ hc hd =>
            conv_lhs => rw [hc, hd]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_add, add_smul]
        | smul r c _ hc =>
            conv_lhs => rw [hc]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, smul_eq_mul, mul_smul]
      conv_lhs => rw [haexp]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cL_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
  | add s t _ _ hs ht =>
      conv_lhs => rw [hs, ht]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_add, TensorProduct.tmul_add]
  | smul r s _ hs =>
      conv_lhs => rw [hs]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, TensorProduct.tmul_smul]

theorem cR_mem (ψ : Module.Dual k C) (A B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}) : cR ψ t ∈ A := by
  induction ht using Submodule.span_induction with
  | mem s hs => obtain ⟨a, ha, b, -, rfl⟩ := hs; rw [cR_tmul]; exact A.smul_mem _ ha
  | zero => rw [map_zero]; exact A.zero_mem
  | add s t _ _ hs ht => rw [map_add]; exact A.add_mem hs ht
  | smul r s _ hs => rw [map_smul]; exact A.smul_mem _ hs

theorem cL_mem (φ : Module.Dual k C) (A B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}) : cL φ t ∈ B := by
  induction ht using Submodule.span_induction with
  | mem s hs => obtain ⟨a, -, b, hb, rfl⟩ := hs; rw [cL_tmul]; exact B.smul_mem _ hb
  | zero => rw [map_zero]; exact B.zero_mem
  | add s t _ _ hs ht => rw [map_add]; exact B.add_mem hs ht
  | smul r s _ hs => rw [map_smul]; exact B.smul_mem _ hs

theorem span_tmul_mono {A A' B B' : Submodule k C} (hA : A ≤ A') (hB : B ≤ B') :
    Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}
      ≤ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A', ∃ b ∈ B', s = a ⊗ₜ[k] b} :=
  Submodule.span_mono fun _ ⟨a, ha, b, hb, hs⟩ => ⟨a, hA ha, b, hB hb, hs⟩

theorem tmul_mem_span {A B : Submodule k C} {a b : C} (ha : a ∈ A) (hb : b ∈ B) :
    a ⊗ₜ[k] b ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b} :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

end S17Tb0

end Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan
open scoped TensorProduct
universe u v
open S17Tb0 in
theorem Coalgebra.exists_finiteDimensional_le_comul_mem_span
    {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (K : Submodule k C)
    (hK : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (x : C) (hx : x ∈ K) :
    ∃ D : Submodule k C, D ≤ K ∧ FiniteDimensional k ↥D ∧ x ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈
        Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b} := by
  classical
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp (hK x hx)
  choose a ha b hb hab using (fun i => (g i).2)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent k (Set.range b)
  have ht_fin : t.Finite := (Set.finite_range b).subset ht_sub
  have : Fintype ↥t := ht_fin.fintype
  let e : ↥t → C := Subtype.val
  obtain ⟨ψ, hψ⟩ := exists_dual_family e ht_li
  have hrange_e : Set.range e = t := Subtype.range_coe
  have hb_mem : ∀ i, b i ∈ Submodule.span k (Set.range e) := fun i => by
    rw [hrange_e, ht_span]; exact Submodule.subset_span ⟨i, rfl⟩
  have he_mem_K : ∀ l, e l ∈ K := fun l => by
    have : e l ∈ Submodule.span k (Set.range b) := by
      rw [← ht_span]; exact Submodule.subset_span (hrange_e ▸ ⟨l, rfl⟩)
    exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)) this
  have hΔx : Coalgebra.comul (R := k) x ∈
      Submodule.span k
        {s : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ Submodule.span k (Set.range e), s = a ⊗ₜ[k] b} := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [hab i]
    exact tmul_mem_span (ha i) (hb_mem i)
  let a' : ↥t → C := fun l => cR (ψ l) (Coalgebra.comul (R := k) x)
  have ha'K : ∀ l, a' l ∈ K := fun l => cR_mem (ψ l) K _ _ hΔx
  have hdag : Coalgebra.comul (R := k) x = ∑ l, a' l ⊗ₜ[k] e l := eq_sum_cR_tmul e ψ hψ K _ hΔx
  have hx_eq : x = ∑ l, Coalgebra.counit (R := k) (e l) • a' l := by
    have h1 : (TensorProduct.rid k C) (LinearMap.lTensor C (Coalgebra.counit (R := k) (A := C))
        (Coalgebra.comul (R := k) x)) = x := by
      rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    rw [hdag, map_sum, map_sum] at h1
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
    exact h1.symm
  have hΔe : ∀ l, Coalgebra.comul (R := k) (e l) ∈
      Submodule.span k {s : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, s = a ⊗ₜ[k] b} :=
    fun l => hK _ (he_mem_K l)
  let w : ↥t → ↥t → C := fun l m => cR (ψ m) (Coalgebra.comul (R := k) (e l))
  have hwK : ∀ l m, w l m ∈ K := fun l m => cR_mem _ K K _ (hΔe l)
  have hΔa' : ∀ m, Coalgebra.comul (R := k) (a' m) = ∑ l, a' l ⊗ₜ[k] w l m := by
    intro m
    have hco := Coalgebra.coassoc_apply (R := k) x
    have h2 := congrArg (LinearMap.lTensor C (cR (ψ m))) hco
    rw [hdag] at h2
    simp only [map_sum] at h2
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, lTensor_cR_assoc, hψ, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h2
    exact h2
  let N : Submodule k C := Submodule.span k (Set.range a')
  have hNK : N ≤ K := Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact ha'K l)
  have hxN : x ∈ N := by
    rw [hx_eq]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hΔN : ∀ y ∈ N, Coalgebra.comul (R := k) y ∈
      Submodule.span k {s : C ⊗[k] C | ∃ a ∈ N, ∃ b ∈ K, s = a ⊗ₜ[k] b} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨m, rfl⟩ := hz
        rw [hΔa' m]
        exact Submodule.sum_mem _ fun l _ =>
          tmul_mem_span (Submodule.subset_span ⟨l, rfl⟩) (hwK l m)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  obtain ⟨t', ht'_sub, ht'_span, ht'_li⟩ := exists_linearIndependent k (Set.range a')
  have : Fintype ↥t' := ((Set.finite_range a').subset ht'_sub).fintype
  let u : ↥t' → C := Subtype.val
  obtain ⟨φ, hφ⟩ := exists_dual_family u ht'_li
  have hspan_u : Submodule.span k (Set.range u) = N := by
    change Submodule.span k (Set.range (Subtype.val : ↥t' → C)) = N
    rw [Subtype.range_coe]; exact ht'_span
  have hu_N : ∀ j, u j ∈ N := fun j => by rw [← hspan_u]; exact Submodule.subset_span ⟨j, rfl⟩
  let v : ↥t' → ↥t' → C := fun j m => cL (φ j) (Coalgebra.comul (R := k) (u m))
  have hvK : ∀ j m, v j m ∈ K := fun j m => cL_mem _ N K _ (hΔN _ (hu_N m))
  have hddag : ∀ m, Coalgebra.comul (R := k) (u m) = ∑ j, u j ⊗ₜ[k] v j m := by
    intro m
    apply eq_sum_tmul_cL u φ hφ K
    rw [hspan_u]
    exact hΔN _ (hu_N m)
  let D : Submodule k C := Submodule.span k (Set.range fun jm : ↥t' × ↥t' => v jm.1 jm.2)
  have hvD : ∀ j m, v j m ∈ D := fun j m => Submodule.subset_span ⟨(j, m), rfl⟩
  have hu_eq : ∀ m, u m = ∑ j, Coalgebra.counit (R := k) (u j) • v j m := by
    intro m
    have h1 : (TensorProduct.lid k C) (LinearMap.rTensor C (Coalgebra.counit (R := k) (A := C))
        (Coalgebra.comul (R := k) (u m))) = u m := by
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    rw [hddag, map_sum, map_sum] at h1
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
    exact h1.symm
  have huD : ∀ m, u m ∈ D := fun m => by
    rw [hu_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvD j m)
  have hND : N ≤ D := by
    rw [← hspan_u]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact huD j)
  have hΔv : ∀ l m, Coalgebra.comul (R := k) (v l m) = ∑ j, v l j ⊗ₜ[k] v j m := by
    intro l m
    have hco := Coalgebra.coassoc_apply (R := k) (u m)
    have h2 : LinearMap.rTensor C (cL (φ l))
        (LinearMap.rTensor C (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) (u m)))
        = ∑ j, v l j ⊗ₜ[k] v j m := by
      rw [hddag, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hddag j, map_sum]
      simp only [cL_tmul, hφ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have h3 : LinearMap.rTensor C (cL (φ l)) ((TensorProduct.assoc k C C C).symm
        (LinearMap.lTensor C (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) (u m))))
        = Coalgebra.comul (R := k) (v l m) := by
      rw [hddag, map_sum, map_sum, map_sum]
      simp only [LinearMap.lTensor_tmul, rTensor_cL_assoc_symm, hφ, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hco, LinearEquiv.symm_apply_apply] at h3
    rw [← h3, h2]
  refine ⟨D, ?_, ?_, hND hxN, ?_⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨⟨j, m⟩, rfl⟩; exact hvK j m)
  · exact FiniteDimensional.span_of_finite k (Set.finite_range _)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨⟨l, m⟩, rfl⟩ := hz
        change Coalgebra.comul (R := k) (v l m) ∈ _
        rw [hΔv l m]
        exact Submodule.sum_mem _ fun j _ => tmul_mem_span (hvD l j) (hvD j m)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
end
end

end Src_DotTwoCoalgebraFinite

section Src_DotTwoNeronPort022

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType

open Polynomial

namespace P2mGenericNoether

universe u v

section Denominators

variable {R : Type u} {C : Type v} [CommRing R] [IsDomain R] [CommRing C] [Algebra R C]
  {L : Type*} [Field L] [Algebra C L] [Algebra R L] [IsScalarTower R C L]
  [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]

lemma exists_mul_eq_of_mem_adjoin (S : Set C) {w : L}
    (hw : w ∈ Algebra.adjoin (FractionRing R) ((algebraMap C L) '' S)) :
    ∃ r : R, r ≠ 0 ∧ ∃ c ∈ Algebra.adjoin R S, algebraMap R L r * w = algebraMap C L c := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨1, one_ne_zero, c, Algebra.subset_adjoin hc, by rw [map_one, one_mul]⟩
  | algebraMap κ =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) κ
    refine ⟨b, nonZeroDivisors.ne_zero hb, algebraMap R C a, Subalgebra.algebraMap_mem _ a, ?_⟩
    have hb' : algebraMap R L b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R (FractionRing R) L]
      exact ((algebraMap (FractionRing R) L).injective.ne_iff' (map_zero _)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
          (nonZeroDivisors.ne_zero hb))
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, mul_div_cancel₀ _ hb']
  | add x y _ _ ihx ihy =>
    obtain ⟨r, hr, c, hc, e⟩ := ihx
    obtain ⟨r', hr', c', hc', e'⟩ := ihy
    refine ⟨r * r', mul_ne_zero hr hr', r' • c + r • c', add_mem (Subalgebra.smul_mem _ hc _) (Subalgebra.smul_mem _ hc' _), ?_⟩
    simp only [map_add, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R C L]
    rw [← e, ← e']
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨r, hr, c, hc, e⟩ := ihx
    obtain ⟨r', hr', c', hc', e'⟩ := ihy
    refine ⟨r * r', mul_ne_zero hr hr', c * c', mul_mem hc hc', ?_⟩
    rw [map_mul, map_mul, ← e, ← e']
    ring

end Denominators

section Scaling

variable {K : Type*} [Field K] {d : ℕ}

noncomputable def scale (u : Fin d → K) : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.aeval fun i => MvPolynomial.C (u i) * MvPolynomial.X i

lemma scale_comp_scale_inv (u : Fin d → K) (hu : ∀ i, u i ≠ 0) :
    (scale u).comp (scale fun i => (u i)⁻¹) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [scale, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_mul,
    MvPolynomial.aeval_C, AlgHom.coe_id, id_eq, MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hu i), map_one, one_mul]

lemma scale_injective (u : Fin d → K) (hu : ∀ i, u i ≠ 0) : Function.Injective (scale u) := by
  have hu' : ∀ i, (u i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hu i)
  have h := scale_comp_scale_inv (fun i => (u i)⁻¹) hu'
  simp only [inv_inv] at h
  intro a b hab
  have := congrArg (scale fun i => (u i)⁻¹) hab
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h] at this
  simpa using this

end Scaling

section Main

variable {R : Type u} {C : Type v} [CommRing R] [IsDomain R] [CommRing C] [IsDomain C]
  [Algebra R C] [FaithfulSMul R C] [Algebra.FiniteType R C]

theorem main :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C), AlgebraicIndependent R z ∧
      ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c) := by
  classical
  let K := FractionRing R
  let L := FractionRing C
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hCL : Function.Injective (algebraMap C L) := IsFractionRing.injective C L
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := C)
  let CK : Subalgebra K L := Algebra.adjoin K ((algebraMap C L) '' (s : Set C))
  have : Algebra.FiniteType K CK := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨(s.image (algebraMap C L)), by simp [CK]⟩
  have hmemCK : ∀ c : C, algebraMap C L c ∈ CK := by
    intro c
    have hc : c ∈ Algebra.adjoin R (s : Set C) := by rw [hs]; exact Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (R := K) ⟨x, hx, rfl⟩
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply R C L,
        IsScalarTower.algebraMap_apply R K L]
      exact CK.algebraMap_mem (algebraMap R K x)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact CK.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact CK.mul_mem hx hy
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K CK
  have hw : ∀ i : Fin d, ∃ r : R, r ≠ 0 ∧ ∃ c ∈ Algebra.adjoin R (s : Set C),
      algebraMap R L r * (g (MvPolynomial.X i) : L) = algebraMap C L c :=
    fun i => exists_mul_eq_of_mem_adjoin (R := R) _ (g (MvPolynomial.X i)).2
  choose ρ hρ0 z _hzmem hz using hw
  have hg_aeval : ∀ p : MvPolynomial (Fin d) K,
      (g p : L) = MvPolynomial.aeval (fun i => (g (MvPolynomial.X i) : L)) p := by
    intro p
    have : (CK.val.comp g) = MvPolynomial.aeval (fun i => (g (MvPolynomial.X i) : L)) := by
      apply MvPolynomial.algHom_ext
      intro i
      change (g (MvPolynomial.X i) : L) =
        MvPolynomial.aeval (fun j => (g (MvPolynomial.X j) : L)) (MvPolynomial.X i)
      exact (MvPolynomial.aeval_X (fun j => (g (MvPolynomial.X j) : L)) i).symm
    exact congrArg (fun φ : MvPolynomial (Fin d) K →ₐ[K] L => φ p) this
  have hzaeval : ∀ p : MvPolynomial (Fin d) K,
      MvPolynomial.aeval (fun i => algebraMap C L (z i)) p =
        (g (scale (fun i => algebraMap R K (ρ i)) p) : L) := by
    intro p
    rw [hg_aeval]
    have : (MvPolynomial.aeval (fun i => algebraMap C L (z i)) : MvPolynomial (Fin d) K →ₐ[K] L)
        = (MvPolynomial.aeval (fun i => (g (MvPolynomial.X i) : L))).comp
          (scale fun i => algebraMap R K (ρ i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [MvPolynomial.aeval_X, AlgHom.coe_comp, Function.comp_apply, scale, map_mul,
        MvPolynomial.aeval_C]
      rw [← hz i, IsScalarTower.algebraMap_apply R K L]
    exact congrArg (fun φ : MvPolynomial (Fin d) K →ₐ[K] L => φ p) this
  have hρK : ∀ i, algebraMap R K (ρ i) ≠ 0 := fun i => (map_ne_zero_iff _ hRK).mpr (hρ0 i)
  have hzind : AlgebraicIndependent R z := by
    rw [AlgebraicIndependent]
    intro p q hpq
    have h1 : MvPolynomial.aeval (fun i => algebraMap C L (z i)) (MvPolynomial.map (algebraMap R K)
      p)
        = MvPolynomial.aeval (fun i => algebraMap C L (z i)) (MvPolynomial.map (algebraMap R K) q)
          := by
      rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
      have e : ∀ t : MvPolynomial (Fin d) R, MvPolynomial.aeval (fun i => algebraMap C L (z i)) t =
          algebraMap C L (MvPolynomial.aeval z t) := by
        intro t
        rw [← MvPolynomial.aeval_algebraMap_apply]
        rfl
      rw [e, e]
      exact congrArg _ hpq
    rw [hzaeval, hzaeval] at h1
    have h2 := hginj (Subtype.ext h1)
    have h3 := scale_injective _ hρK h2
    exact MvPolynomial.map_injective _ hRK h3
  set A : Subalgebra R C := Algebra.adjoin R (Set.range z) with hA
  have hrange : ∀ p : MvPolynomial (Fin d) K,
      (g p : L) ∈ Algebra.adjoin K ((algebraMap C L) '' Set.range z) := by
    intro p
    rw [hg_aeval]
    induction p using MvPolynomial.induction_on with
    | C κ => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ κ
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hp ?_
      have : (g (MvPolynomial.X i) : L) =
          algebraMap K L (algebraMap R K (ρ i))⁻¹ * algebraMap C L (z i) := by
        rw [← hz i, IsScalarTower.algebraMap_apply R K L, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (hρK i), map_one, one_mul]
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨z i, ⟨i, rfl⟩, rfl⟩)
  have hint : ∀ c : C, ∃ τ : R, τ ≠ 0 ∧ IsIntegral A (τ • c) := by
    intro c
    have hgint : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hgfin
    obtain ⟨P, hPm, hP⟩ := hgint ⟨algebraMap C L c, hmemCK c⟩
    let P₂ : L[X] := (P.map g.toRingHom).map (CK.val : CK →+* L)
    have hP₂m : P₂.Monic := (hPm.map _).map _
    have hP₂ : P₂.eval (algebraMap C L c) = 0 := by
      have h2 : (CK.val : CK →+* L) (P.eval₂ g.toRingHom ⟨_, hmemCK c⟩) = 0 := by
        rw [hP, map_zero]
      rw [Polynomial.hom_eval₂] at h2
      simp only [P₂, Polynomial.map_map, Polynomial.eval_map]
      exact h2
    have hcoef : ∀ j : ℕ, ∃ r : R, r ≠ 0 ∧ ∃ a ∈ A, algebraMap R L r * P₂.coeff j =
        algebraMap C L a := by
      intro j
      have hj : P₂.coeff j ∈ Algebra.adjoin K ((algebraMap C L) '' Set.range z) := by
        simp only [P₂, Polynomial.coeff_map]
        exact hrange _
      exact exists_mul_eq_of_mem_adjoin (R := R) _ hj
    choose r hr0 a haA ha using hcoef
    let τ : R := ∏ j ∈ Finset.range P₂.natDegree, r j
    have hτ0 : τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hr0 j
    refine ⟨τ, hτ0, ?_⟩
    let P₃ : L[X] := P₂.scaleRoots (algebraMap R L τ)
    have hP₃m : P₃.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hP₂m
    have hP₃ : P₃.eval₂ (RingHom.id L) (algebraMap R L τ * algebraMap C L c) = 0 := by
      have h := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id L) (r := algebraMap C L c)
        (s := algebraMap R L τ) (by rw [Polynomial.eval₂_id]; exact hP₂)
      simpa using h
    have hlift : P₃ ∈ Polynomial.lifts (algebraMap A L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      simp only [P₃, Polynomial.coeff_scaleRoots]
      by_cases hj : j < P₂.natDegree
      · obtain ⟨k, hk⟩ : ∃ k, P₂.natDegree - j = k + 1 := ⟨P₂.natDegree - j - 1, by omega⟩
        have hdvd : r j ∣ τ := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
        obtain ⟨τ', hτ'⟩ := hdvd
        refine ⟨⟨algebraMap R C (τ' * τ ^ k) * a j,
          mul_mem (Subalgebra.algebraMap_mem _ _) (haA j)⟩, ?_⟩
        change algebraMap C L (algebraMap R C (τ' * τ ^ k) * a j) =
          P₂.coeff j * algebraMap R L τ ^ (P₂.natDegree - j)
        rw [hk, map_mul, ← IsScalarTower.algebraMap_apply, ← ha j, pow_succ, hτ', map_mul,
          map_mul, map_pow, map_mul]
        ring
      · by_cases hj' : j = P₂.natDegree
        · subst hj'
          refine ⟨1, ?_⟩
          rw [hP₂m.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, map_one]
        · refine ⟨0, ?_⟩
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]
    obtain ⟨Q, hQmap, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₃m
    have hτc : IsIntegral A (algebraMap C L (τ • c)) := by
      refine ⟨Q, hQm, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hQmap, Polynomial.eval, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]
      exact hP₃
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A C L) hCL).mp hτc
  choose τ hτ0 hτint using hint
  let r : R := ∏ c ∈ s, τ c
  have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hτ0 c
  refine ⟨r, hr0, d, z, hzind, ?_⟩
  have hAint : ∀ x : R, IsIntegral A (algebraMap R C x) := fun x =>
    (isIntegral_algebraMap (R := A) (A := C) (x := ⟨algebraMap R C x, Subalgebra.algebraMap_mem _
      x⟩))
  let T : Subalgebra R C :=
    { carrier := {c | ∃ n : ℕ, IsIntegral A (r ^ n • c)}, add_mem' := by
        rintro a b ⟨n, ha⟩ ⟨m, hb⟩
        refine ⟨n + m, ?_⟩
        have : r ^ (n + m) • (a + b) =
            algebraMap R C (r ^ m) * (r ^ n • a) + algebraMap R C (r ^ n) * (r ^ m • b) := by
          rw [pow_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
        rw [this]
        exact ((hAint _).mul ha).add ((hAint _).mul hb)
      mul_mem' := by
        rintro a b ⟨n, ha⟩ ⟨m, hb⟩
        refine ⟨n + m, ?_⟩
        have : r ^ (n + m) • (a * b) = (r ^ n • a) * (r ^ m • b) := by
          rw [pow_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
        rw [this]
        exact ha.mul hb
      algebraMap_mem' := by
        intro x
        refine ⟨0, ?_⟩
        rw [pow_zero, one_smul]
        exact hAint x }
  have hsT : (s : Set C) ⊆ T := by
    intro c hc
    refine ⟨1, ?_⟩
    obtain ⟨r', hr'⟩ : τ c ∣ r := Finset.dvd_prod_of_mem _ hc
    have : r ^ 1 • c = algebraMap R C r' * (τ c • c) := by
      rw [pow_one, hr', Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    rw [this]
    exact (hAint r').mul (hτint c)
  have hT : Algebra.adjoin R (s : Set C) ≤ T := Algebra.adjoin_le hsT
  intro c
  have hc : c ∈ T := hT (by rw [hs]; exact Algebra.mem_top)
  exact hc

end Main

end P2mGenericNoether

universe u v

end Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

noncomputable section
namespace AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
open Polynomial
universe u v
theorem s4root_Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
    {R : Type u} {C : Type v} [CommRing R] [IsDomain R] [CommRing C] [IsDomain C]
    [Algebra R C] [FaithfulSMul R C] [Algebra.FiniteType R C] :
    ∃ r : R, r ≠ 0 ∧ ∃ (d : ℕ) (z : Fin d → C), AlgebraicIndependent R z ∧
      ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c) :=
  P2mGenericNoether.main

end AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType

alias Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType := AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType.s4root_Algebra_exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType

end

end Src_DotTwoNeronPort022

section Src_DotTwoNeronPort040

section ProofImplementation

open ValuationSubring

namespace AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_forall_mem_and_sub_mem_nonunits

namespace ValuationSubring
namespace W7XK3A

open IsLocalRing

theorem pow_eq_self_of_orderOf_dvd {M : Type*} [Monoid M] (u : M) {D : ℕ}
    (hD : orderOf u ∣ D) (N : ℕ) : u ^ (1 + N * D) = u := by
  have h1 : u ^ D = 1 := orderOf_dvd_iff_pow_eq_one.mp hD
  rw [pow_add, pow_one, pow_mul', h1, one_pow, mul_one]

theorem eq_of_pow_eq_pow_of_not_isOfFinOrder {κ : Type*} [Field κ] {u : κ} (hu : u ≠ 0)
    (hfin : ¬ IsOfFinOrder u) {a b : ℕ} (h : u ^ a = u ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add] at h
  have hc : u ^ c = 1 := by
    have h' : u ^ a * u ^ c = u ^ a * 1 := by rw [mul_one]; exact h.symm
    exact mul_left_cancel₀ (pow_ne_zero a hu) h'
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · omega
  · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨c, hpos, hc⟩) hfin

theorem exists_exponent {ι : Type*} [Finite ι] (κ : ι → Type*) [∀ j, Field (κ j)]
    (u : ∀ j, κ j) (hu : ∀ j, u j ≠ 0) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ j, 1 - u j + u j ^ m ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let d : ι → ℕ := fun j => if IsOfFinOrder (u j) then orderOf (u j) else 1
  set D : ℕ := ∏ j, d j with hDdef
  have hDpos : 0 < D := Finset.prod_pos fun j _ => by
    simp only [d]
    split_ifs with h
    · exact h.orderOf_pos
    · exact one_pos
  have hdvd : ∀ j, IsOfFinOrder (u j) → orderOf (u j) ∣ D := fun j hj => by
    have h := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    simpa [d, hj] using h
  let m : ℕ → ℕ := fun N => 1 + (N + 1) * D
  have hm2 : ∀ N, 2 ≤ m N := fun N => by
    change 2 ≤ 1 + (N + 1) * D
    nlinarith
  have hminj : ∀ N N', m N = m N' → N = N' := fun N N' h => by
    have h' : (N + 1) * D = (N' + 1) * D := by
      change 1 + (N + 1) * D = 1 + (N' + 1) * D at h; omega
    have := Nat.eq_of_mul_eq_mul_right hDpos h'
    omega
  have htors : ∀ j, IsOfFinOrder (u j) → ∀ N, 1 - u j + u j ^ m N ≠ 0 := fun j hj N => by
    have h : u j ^ m N = u j := pow_eq_self_of_orderOf_dvd (u j) (hdvd j hj) (N + 1)
    rw [h, sub_add_cancel]
    exact one_ne_zero
  have hnt : ∀ j, ¬ IsOfFinOrder (u j) → ∀ N N',
      1 - u j + u j ^ m N = 0 → 1 - u j + u j ^ m N' = 0 → N = N' := by
    intro j hj N N' h1 h2
    apply hminj
    apply eq_of_pow_eq_pow_of_not_isOfFinOrder (hu j) hj
    have e1 : u j ^ m N = u j - 1 := by linear_combination h1
    have e2 : u j ^ m N' = u j - 1 := by linear_combination h2
    rw [e1, e2]
  by_contra hcon
  push Not at hcon
  have hex : ∀ N : Fin (Fintype.card ι + 1), ∃ j, 1 - u j + u j ^ m N = 0 :=
    fun N => hcon (m N) (hm2 N)
  choose f hf using hex
  obtain ⟨N, N', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _)
  by_cases hj : IsOfFinOrder (u (f N))
  · exact htors _ hj N (hf N)
  · have h2 : 1 - u (f N) + u (f N) ^ m N' = 0 := by rw [heq]; exact hf N'
    exact hne (Fin.ext (hnt _ hj N N' (hf N) h2))

variable {K : Type*} [Field K] {ι : Type*}

theorem exists_mul_mem_forall [Finite ι] (R : ι → ValuationSubring K) (x : K) :
    ∃ t : K, (∀ j, t ∈ R j) ∧ (∀ j, t * x ∈ R j) ∧
      (∀ j, x ∈ R j → (R j).valuation t = 1) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let u : ∀ j, ResidueField (R j) := fun j =>
    if h : (R j).valuation x = 1 then
      IsLocalRing.residue (R j) ⟨x, ((R j).valuation_le_one_iff x).mp h.le⟩ else 1
  have hu : ∀ j, u j ≠ 0 := fun j => by
    by_cases h : (R j).valuation x = 1
    · simp only [u, dite_eq_left h]
      rw [ne_eq, residue_eq_zero_iff, valuation_lt_one_iff]
      exact fun hlt => hlt.ne h
    · simp only [u, dite_eq_right h]; exact one_ne_zero
  obtain ⟨m, hm2, hm⟩ := exists_exponent (fun j => ResidueField (R j)) u hu
  set P : K := 1 - x + x ^ m with hP
  have hA : ∀ j, x ∈ R j → (R j).valuation P = 1 := by
    intro j hxj
    rcases lt_or_eq_of_le (((R j).valuation_le_one_iff x).mpr hxj) with hlt | heq
    · have h1 : (R j).valuation (x ^ m - x) < 1 := by
        apply Valuation.map_sub_lt
        · rw [map_pow]; exact pow_lt_one₀ zero_le hlt (by omega)
        · exact hlt
      have : P = 1 + (x ^ m - x) := by rw [hP]; ring
      rw [this]
      exact Valuation.map_one_add_of_lt _ h1
    · set xj : R j := ⟨x, hxj⟩ with hxjdef
      have hPj : P = ((1 - xj + xj ^ m : R j) : K) := by rw [hP]; push_cast; rfl
      rw [hPj]
      apply ((R j).valuation_eq_one_iff _).mp
      rw [← residue_ne_zero_iff_isUnit]
      have hres : IsLocalRing.residue (R j) xj = u j := by
        simp only [u, dite_eq_left heq]
        rfl
      rw [map_add, map_sub, map_one, map_pow, hres]
      exact hm j
  have hB : ∀ j, x ∉ R j → (R j).valuation P⁻¹ < 1 ∧ (R j).valuation (P⁻¹ * x) < 1 := by
    intro j hxj
    have hx0 : x ≠ 0 := by rintro rfl; exact hxj (ValuationSubring.zero_mem (R j))
    have hy : x⁻¹ ∈ R j := ((R j).mem_or_inv_mem x).resolve_left hxj
    have hylt : (R j).valuation x⁻¹ < 1 := by
      rcases lt_or_eq_of_le (((R j).valuation_le_one_iff _).mpr hy) with h | h
      · exact h
      · exfalso; apply hxj
        rw [← (R j).valuation_le_one_iff]
        rw [map_inv₀, inv_eq_one] at h
        exact h.le
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    set Q : K := 1 + (x⁻¹ ^ (n + 2) - x⁻¹ ^ (n + 1)) with hQ
    have hQv : (R j).valuation Q = 1 := by
      apply Valuation.map_one_add_of_lt
      apply Valuation.map_sub_lt
      · rw [map_pow]; exact pow_lt_one₀ zero_le hylt (by omega)
      · rw [map_pow]; exact pow_lt_one₀ zero_le hylt (by omega)
    have h1 : x ^ (n + 2) * x⁻¹ ^ (n + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    have h2 : x ^ (n + 2) * x⁻¹ ^ (n + 1) = x := by
      rw [pow_succ, mul_comm (x ^ (n + 1)) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow,
        mul_one]
    have h3 : x⁻¹ ^ (n + 2) * x = x⁻¹ ^ (n + 1) := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    have hPQ : P = x ^ (n + 2) * Q := by
      rw [hP, hQ]
      linear_combination (-1 : K) * h1 + h2
    have ht : P⁻¹ = x⁻¹ ^ (n + 2) * Q⁻¹ := by
      rw [hPQ, mul_inv, ← inv_pow]
    have htx : P⁻¹ * x = x⁻¹ ^ (n + 1) * Q⁻¹ := by
      rw [ht, mul_right_comm, h3]
    refine ⟨?_, ?_⟩
    · rw [ht, map_mul, map_inv₀, hQv, inv_one, mul_one, map_pow]
      exact pow_lt_one₀ zero_le hylt (by omega)
    · rw [htx, map_mul, map_inv₀, hQv, inv_one, mul_one, map_pow]
      exact pow_lt_one₀ zero_le hylt (by omega)
  refine ⟨P⁻¹, fun j => ?_, fun j => ?_, fun j hxj => ?_⟩
  · by_cases hxj : x ∈ R j
    · rw [← (R j).valuation_le_one_iff, map_inv₀, hA j hxj, inv_one]
    · rw [← (R j).valuation_le_one_iff]; exact (hB j hxj).1.le
  · by_cases hxj : x ∈ R j
    · rw [← (R j).valuation_le_one_iff, map_mul, map_inv₀, hA j hxj, inv_one, one_mul]
      exact ((R j).valuation_le_one_iff x).mpr hxj
    · rw [← (R j).valuation_le_one_iff]; exact (hB j hxj).2.le
  · rw [map_inv₀, hA j hxj, inv_one]

def inter (R : ι → ValuationSubring K) : Subring K := ⨅ j, (R j).toSubring

theorem mem_inter {R : ι → ValuationSubring K} {z : K} : z ∈ inter R ↔ ∀ j, z ∈ R j := by
  simp [inter, Subring.mem_iInf]

def centre (R : ι → ValuationSubring K) (j : ι) : Ideal (inter R) where
  carrier := {b | (R j).valuation (b : K) < 1}; add_mem' {a b} ha hb := by
    change (R j).valuation ((a : K) + b) < 1
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by
    change (R j).valuation (0 : K) < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' c b hb := by
    change (R j).valuation ((c : K) * b) < 1
    rw [map_mul]
    calc (R j).valuation (c : K) * (R j).valuation (b : K)
        ≤ 1 * (R j).valuation (b : K) := by
          gcongr
          exact ((R j).valuation_le_one_iff _).mpr (mem_inter.mp c.2 j)
      _ < 1 := by rwa [one_mul]

theorem mem_centre {R : ι → ValuationSubring K} {j : ι} {b : inter R} :
    b ∈ centre R j ↔ (R j).valuation (b : K) < 1 := Iff.rfl

theorem valuation_eq_one_of_not_mem_centre {R : ι → ValuationSubring K} {j : ι} {b : inter R}
    (hb : b ∉ centre R j) : (R j).valuation (b : K) = 1 :=
  le_antisymm (((R j).valuation_le_one_iff _).mpr (mem_inter.mp b.2 j)) (not_lt.mp hb)

theorem centre_isPrime (R : ι → ValuationSubring K) (j : ι) : (centre R j).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    change ¬ (R j).valuation (1 : K) < 1
    rw [map_one]
    exact lt_irrefl 1
  · intro a b hab
    by_contra h
    push Not at h
    have ha := valuation_eq_one_of_not_mem_centre h.1
    have hb := valuation_eq_one_of_not_mem_centre h.2
    have : (R j).valuation ((a * b : inter R) : K) = 1 := by
      change (R j).valuation ((a : K) * b) = 1
      rw [map_mul, ha, hb, one_mul]
    have hab' : (R j).valuation ((a * b : inter R) : K) < 1 := hab
    rw [this] at hab'
    exact lt_irrefl _ hab'

theorem isUnit_of_forall_not_mem_centre {R : ι → ValuationSubring K} (i : ι) {b : inter R}
    (hb : ∀ j, b ∉ centre R j) : IsUnit b := by
  have hv : ∀ j, (R j).valuation (b : K) = 1 := fun j => valuation_eq_one_of_not_mem_centre (hb j)
  have hb0 : (b : K) ≠ 0 := by
    intro h
    have := hv i
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hinv : (b : K)⁻¹ ∈ inter R := by
    refine mem_inter.mpr fun j => ?_
    rw [← (R j).valuation_le_one_iff, map_inv₀, hv j, inv_one]
  exact IsUnit.of_mul_eq_one ⟨(b : K)⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hb0))

theorem exists_le_centre [Finite ι] {R : ι → ValuationSubring K} (i : ι) {J : Ideal (inter R)}
    (hJ : J ≠ ⊤) : ∃ j, J ≤ centre R j := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsub : (J : Set (inter R)) ⊆ ⋃ j ∈ (↑(Finset.univ : Finset ι) : Set ι), (centre R j : Set
    (inter R)) := by
    intro b hbJ
    by_contra hnot
    have hb : ∀ j, b ∉ centre R j := fun j hj => hnot (by
      simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨j, hj⟩)
    exact hJ (Ideal.eq_top_of_isUnit_mem J hbJ (isUnit_of_forall_not_mem_centre i hb))
  obtain ⟨j, -, hj⟩ := (Ideal.subset_union_prime i i (fun j _ _ _ => centre_isPrime R j)).mp hsub
  exact ⟨j, hj⟩

theorem le_of_centre_le_centre [Finite ι] {R : ι → ValuationSubring K} {i j : ι}
    (h : centre R i ≤ centre R j) : R j ≤ R i := by
  intro x hx
  obtain ⟨t, htB, htxB, htu⟩ := exists_mul_mem_forall R x
  have htj : (R j).valuation t = 1 := htu j hx
  have htni : (⟨t, mem_inter.mpr htB⟩ : inter R) ∉ centre R i := by
    intro hti
    have htj' := h hti
    rw [mem_centre] at htj'
    exact htj'.ne htj
  have hti : (R i).valuation t = 1 := valuation_eq_one_of_not_mem_centre htni
  have ht0 : t ≠ 0 := by intro h0; rw [h0, map_zero] at hti; exact zero_ne_one hti
  have htinv : t⁻¹ ∈ R i := by
    rw [← (R i).valuation_le_one_iff, map_inv₀, hti, inv_one]
  have : x = t⁻¹ * (t * x) := by field_simp
  rw [this]
  exact (R i).mul_mem _ _ htinv (htxB i)

theorem isCoprime_centre [Finite ι] {R : ι → ValuationSubring K}
    (hR : ∀ i j, R i ≤ R j → i = j) {i j : ι} (hij : i ≠ j) :
    IsCoprime (centre R i) (centre R j) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨l, hl⟩ := exists_le_centre i hne
  have hil : R l ≤ R i := le_of_centre_le_centre (le_sup_left.trans hl)
  have hjl : R l ≤ R j := le_of_centre_le_centre (le_sup_right.trans hl)
  exact hij ((hR l i hil).symm.trans (hR l j hjl))

theorem exists_mem_inter_sub_lt [Finite ι] {R : ι → ValuationSubring K}
    (hR : ∀ i j, R i ≤ R j → i = j) (i : ι) {a : K} (ha : a ∈ R i) :
    ∃ c ∈ inter R, (R i).valuation (c - a) < 1 := by
  classical
  obtain ⟨t, htB, htaB, htu⟩ := exists_mul_mem_forall R a
  have hti : (R i).valuation t = 1 := htu i ha
  let tB : inter R := ⟨t, mem_inter.mpr htB⟩
  let taB : inter R := ⟨t * a, mem_inter.mpr htaB⟩
  set J : Ideal (inter R) := centre R i ⊔ Ideal.span {tB} with hJ
  by_cases hJtop : J = ⊤
  · have h1 : (1 : inter R) ∈ J := hJtop ▸ Submodule.mem_top
    rw [hJ, Submodule.mem_sup] at h1
    obtain ⟨q, hq, r, hr, hqr⟩ := h1
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    refine ⟨(s : K) * (t * a), Subring.mul_mem _ s.2 (mem_inter.mpr htaB), ?_⟩
    have hq' : (q : K) + s * t = 1 := by
      have h := congrArg (fun b : inter R => (b : K)) hqr
      exact h
    have : (s : K) * (t * a) - a = -((q : K) * a) := by linear_combination a * hq'
    rw [this, Valuation.map_neg, map_mul]
    calc (R i).valuation (q : K) * (R i).valuation a
        ≤ (R i).valuation (q : K) * 1 := by
          gcongr
          exact ((R i).valuation_le_one_iff a).mpr ha
      _ < 1 := by rw [mul_one]; exact hq
  · obtain ⟨l, hl⟩ := exists_le_centre i hJtop
    have hli : R l ≤ R i := le_of_centre_le_centre (le_sup_left.trans hl)
    have := hR l i hli
    subst this
    have htJ : tB ∈ J := hJ ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self tB)
    have := hl htJ
    rw [mem_centre] at this
    exact absurd hti this.ne

theorem exists_forall_mem_and_sub_mem_nonunits' [Finite ι] (R : ι → ValuationSubring K)
    (hR : ∀ i j, R i ≤ R j → i = j) (a : ι → K) (ha : ∀ i, a i ∈ R i) :
    ∃ z : K, ∀ i, z ∈ R i ∧ z - a i ∈ (R i).nonunits := by
  classical
  cases nonempty_fintype ι
  choose c hcB hc using fun i => exists_mem_inter_sub_lt hR i (ha i)
  have hcop : Pairwise (Function.onFun IsCoprime (centre R)) := fun i j hij => isCoprime_centre hR
    hij
  obtain ⟨z, hz⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun i => (⟨c i, hcB i⟩ : inter R))
  refine ⟨z, fun i => ⟨mem_inter.mp z.2 i, ?_⟩⟩
  rw [ValuationSubring.mem_nonunits_iff (R i)]
  have h1 : (R i).valuation ((z : K) - c i) < 1 := hz i
  have : (z : K) - a i = ((z : K) - c i) + (c i - a i) := by ring
  rw [this]
  exact Valuation.map_add_lt _ h1 (hc i)

end ValuationSubring.W7XK3A

end ValuationSubring_exists_forall_mem_and_sub_mem_nonunits
end Proofs
end Valuations
end AlgebraicCurves
end ProofImplementation

noncomputable section
open ValuationSubring
namespace AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_forall_mem_and_sub_mem_nonunits
open ValuationSubring.W7XK3A in
theorem s4root_ValuationSubring_exists_forall_mem_and_sub_mem_nonunits
    {K : Type*} [Field K] {ι : Type*} [Finite ι] (R : ι → ValuationSubring K)
    (hR : ∀ i j, R i ≤ R j → i = j) (a : ι → K) (ha : ∀ i, a i ∈ R i) :
    ∃ z : K, ∀ i, z ∈ R i ∧ z - a i ∈ (R i).nonunits :=
  exists_forall_mem_and_sub_mem_nonunits' R hR a ha

end AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_forall_mem_and_sub_mem_nonunits

alias ValuationSubring.exists_forall_mem_and_sub_mem_nonunits := AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_forall_mem_and_sub_mem_nonunits.s4root_ValuationSubring_exists_forall_mem_and_sub_mem_nonunits

end

end Src_DotTwoNeronPort040

section Src_DotTwoNeronPort056

universe u v' u'

open CategoryTheory MonoidalCategory Limits Opposite

namespace PresheafOfModules

section general

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F N : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

namespace InternalHom

lemma map_id_apply (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (X : Cᵒᵖ) (x : M.obj X) :
    M.map (𝟙 X) x = x := by
  change (M.presheaf.map (𝟙 X)) x = x
  rw [M.presheaf.map_id]; rfl

abbrev PiFamily (X : Cᵒᵖ) : Type (max u u' v') :=
  ∀ ⦃Y : Cᵒᵖ⦄ (_ : X ⟶ Y), (F.obj Y →ₗ[R.obj Y] N.obj Y)

variable {F N} in

def IsNatural {X : Cᵒᵖ} (φ : PiFamily F N X) : Prop :=
  ∀ ⦃Y Z : Cᵒᵖ⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj Y), N.map g (φ f x) = φ (f ≫ g) (F.map g x)

def naturalFamilies (X : Cᵒᵖ) : AddSubgroup (PiFamily F N X) where
  carrier := {φ | IsNatural φ}; add_mem' := by
    intro φ ψ hφ hψ Y Z f g x
    exact ((N.map g).hom.map_add (φ f x) (ψ f x)).trans
      (congrArg₂ (fun a b : N.obj Z => a + b) (hφ f g x) (hψ f g x))
  zero_mem' := by
    intro Y Z f g x
    simp only [Pi.zero_apply, LinearMap.zero_apply]
    exact (N.map g).hom.map_zero
  neg_mem' := by
    intro φ hφ Y Z f g x
    exact ((N.map g).hom.map_neg (φ f x)).trans
      (congrArg (fun a : N.obj Z => -a) (hφ f g x))

variable {F N}

lemma naturalFamilies_ext {X : Cᵒᵖ} {φ ψ : naturalFamilies F N X}
    (h : ∀ ⦃Y : Cᵒᵖ⦄ (f : X ⟶ Y) (x : F.obj Y), φ.1 f x = ψ.1 f x) : φ = ψ :=
  Subtype.ext (funext fun _ => funext fun f => LinearMap.ext (h f))

lemma naturality {X : Cᵒᵖ} (φ : naturalFamilies F N X) ⦃Y Z : Cᵒᵖ⦄ (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : F.obj Y) : N.map g (φ.1 f x) = φ.1 (f ≫ g) (F.map g x) := φ.2 f g x

lemma congr_app {X : Cᵒᵖ} (φ : naturalFamilies F N X) {Y : Cᵒᵖ} {f g : X ⟶ Y} (h : f = g)
    (x : F.obj Y) : φ.1 f x = φ.1 g x := by subst h; rfl

instance (X : Cᵒᵖ) : SMul (R.obj X) (naturalFamilies F N X) where
  smul r φ := ⟨fun Y f => R.map f r • φ.1 f, by
    intro Y Z f g x
    simp only [LinearMap.smul_apply]
    rw [N.map_smul]
    erw [φ.2 f g x]
    congr 1
    rw [Functor.map_comp]
    rfl⟩

@[simp] lemma smul_app {X : Cᵒᵖ} (r : R.obj X) (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (r • φ).1 f x = R.map f r • φ.1 f x := rfl
@[simp] lemma add_app {X : Cᵒᵖ} (φ ψ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (φ + ψ).1 f x = φ.1 f x + ψ.1 f x := rfl
@[simp] lemma zero_app {X : Cᵒᵖ} {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (0 : naturalFamilies F N X).1 f x = 0 := rfl
@[simp] lemma neg_app {X : Cᵒᵖ} (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (-φ).1 f x = - φ.1 f x := rfl
@[simp] lemma sub_app {X : Cᵒᵖ} (φ ψ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (φ - ψ).1 f x = φ.1 f x - ψ.1 f x := rfl

instance (X : Cᵒᵖ) : Module (R.obj X) (naturalFamilies F N X) where
  one_smul φ := by
    ext Y f x
    simp only [smul_app, map_one, one_smul]
  mul_smul r s φ := by
    ext Y f x
    simp only [smul_app, map_mul, mul_smul]
  smul_zero r := by
    ext Y f x
    simp only [smul_app, zero_app, smul_zero]
  smul_add r φ ψ := (by
    ext Y f x
    simp only [smul_app, add_app, smul_add]); add_smul r s φ := by
    ext Y f x
    simp only [smul_app, add_app, map_add, add_smul]
  zero_smul φ := by
    ext Y f x
    simp only [smul_app, zero_app, map_zero, zero_smul]

variable (F N)

def restrict {X X' : Cᵒᵖ} (h : X ⟶ X') : naturalFamilies F N X →+ naturalFamilies F N X' where
  toFun φ := ⟨fun Y f => φ.1 (h ≫ f), fun Y Z f g x => by
    rw [φ.2 (h ≫ f) g x, Category.assoc]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma restrict_app {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : naturalFamilies F N X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) : (restrict F N h φ).1 f x = φ.1 (h ≫ f) x := rfl

def presheaf : Cᵒᵖ ⥤ Ab.{max u u' v'} where
  obj X := AddCommGrpCat.of (naturalFamilies F N X)
  map h := AddCommGrpCat.ofHom (restrict F N h)
  map_id X := by
    ext φ Y f x
    change φ.1 (𝟙 X ≫ f) x = φ.1 f x
    rw [Category.id_comp]
  map_comp h h' := by
    ext φ Y f x
    change φ.1 ((h ≫ h') ≫ f) x = φ.1 (h ≫ (h' ≫ f)) x
    rw [Category.assoc]

@[simp] lemma presheaf_obj (X : Cᵒᵖ) :
    (presheaf F N).obj X = AddCommGrpCat.of (naturalFamilies F N X) := rfl

@[simp] lemma presheaf_map_apply {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : naturalFamilies F N X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) : ((presheaf F N).map h φ).1 f x = φ.1 (h ≫ f) x := rfl

instance (X : Cᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((presheaf F N).obj X) :=
  inferInstanceAs (Module (R.obj X) (naturalFamilies F N X))

variable {N} in

def postcomp {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') (X : Cᵒᵖ) :
    naturalFamilies F N X →+ naturalFamilies F N' X where
  toFun φ := ⟨fun Y f =>
    { toFun := fun x => ψ.app Y (φ.1 f x)
      map_add' := fun x x' => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [(φ.1 f).map_smul]
        exact (ψ.app Y).hom.map_smul r _ }, by
    intro Y Z f g x
    change N'.map g (ψ.app Y (φ.1 f x)) = ψ.app Z (φ.1 (f ≫ g) (F.map g x))
    rw [← naturality_apply, φ.2 f g x]⟩
  map_zero' := by ext Y f x; exact (ψ.app Y).hom.map_zero
  map_add' φ φ' := by ext Y f x; exact (ψ.app Y).hom.map_add _ _

@[simp] lemma postcomp_app {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') {X : Cᵒᵖ}
    (φ : naturalFamilies F N X) {Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj Y) :
    (postcomp F ψ X φ).1 f x = ψ.app Y (φ.1 f x) := rfl

end InternalHom

open InternalHom

noncomputable def ihomObj : PresheafOfModules.{max u u' v'} (R ⋙ forget₂ _ _) :=
  ofPresheaf (InternalHom.presheaf F N) (by
    intro X X' h r φ
    apply naturalFamilies_ext
    intro Y f x
    change (R.map (h ≫ f) r) • φ.1 (h ≫ f) x = R.map f (R.map h r) • φ.1 (h ≫ f) x
    rw [Functor.map_comp]
    rfl)

@[simp] lemma ihomObj_obj (X : Cᵒᵖ) :
    (ihomObj F N).obj X = ModuleCat.of _ ((InternalHom.presheaf F N).obj X) := rfl

@[simp] lemma ihomObj_map_val {X X' : Cᵒᵖ} (h : X ⟶ X') (φ : (ihomObj F N).obj X) {Y : Cᵒᵖ}
    (f : X' ⟶ Y) (x : F.obj Y) :
    ((ihomObj F N).map h φ).1 f x = φ.1 (h ≫ f) x := rfl

variable {N} in

noncomputable def ihomMap {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N') :
    ihomObj F N ⟶ ihomObj F N' :=
  homMk { app := fun X => AddCommGrpCat.ofHom (postcomp F ψ X)
          naturality := fun {X X'} h => by ext φ; rfl } (by
    intro X r φ
    apply naturalFamilies_ext
    intro Y f x
    exact (ψ.app Y).hom.map_smul _ _)

@[simp] lemma ihomMap_app_val {N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N ⟶ N')
    {X : Cᵒᵖ} (φ : (ihomObj F N).obj X) {Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj Y) :
    ((ihomMap F ψ).app X φ).1 f x = ψ.app Y (φ.1 f x) := rfl

noncomputable def ihomFunctor :
    PresheafOfModules.{u} (R ⋙ forget₂ _ _) ⥤ PresheafOfModules.{max u u' v'} (R ⋙ forget₂ _ _)
      where
  obj N := ihomObj F N
  map ψ := ihomMap F ψ
  map_id N := by
    ext X φ
    apply naturalFamilies_ext
    intro Y f y; rfl
  map_comp ψ ψ' := by
    ext X φ
    apply naturalFamilies_ext
    intro Y f y; rfl

@[simp] lemma ihomFunctor_obj (N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    (ihomFunctor F).obj N' = ihomObj F N' := rfl
@[simp] lemma ihomFunctor_map {N' N'' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (ψ : N' ⟶ N'') :
    (ihomFunctor F).map ψ = ihomMap F ψ := rfl

end general

section closed

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) {G N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)}

local instance commRingAt (X : Cᵒᵖ) : CommRing ((R ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

namespace InternalHom

noncomputable def curryFamily (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) : naturalFamilies F N X :=
  ⟨fun Y f =>
    { toFun := fun x => θ.app Y (x ⊗ₜ[R.obj Y] G.map f y)
      map_add' := fun x x' =>
        (congrArg (θ.app Y) (TensorProduct.add_tmul x x' (show G.obj Y from G.map f y))).trans
          ((θ.app Y).hom.map_add _ _)
      map_smul' := fun r x =>
        (congrArg (θ.app Y) (TensorProduct.smul_tmul' r x (show G.obj Y from G.map f y)).symm).trans
          ((θ.app Y).hom.map_smul r _) }, by
    intro Y Z f g x
    exact (naturality_apply θ g (x ⊗ₜ[R.obj Y] (show G.obj Y from G.map f y))).symm.trans
      ((congrArg (θ.app Z)
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
          (M₁ := F) (M₂ := G) g x (show G.obj Y from G.map f y))).trans
        (congrArg (fun z : G.obj Z => θ.app Z (F.map g x ⊗ₜ[R.obj Z] z))
          (G.map_comp_apply f g y).symm))⟩

@[simp] lemma curryFamily_app (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : (curryFamily F θ y).1 f x = θ.app Y (x ⊗ₜ[R.obj Y] G.map f y) := rfl

end InternalHom

open InternalHom

noncomputable def curry' (θ : F ⊗ G ⟶ N) : G ⟶ ihomObj F N :=
  homMk
    { app := fun X => AddCommGrpCat.ofHom
        { toFun := fun y => curryFamily F θ y
          map_zero' := by
            apply naturalFamilies_ext; intro Y f x
            have h0 : G.map f (0 : G.obj X) = 0 := (G.map f).hom.map_zero
            exact (congrArg (fun z : G.obj Y => θ.app Y (x ⊗ₜ[R.obj Y] z)) h0).trans
              ((congrArg (θ.app Y) (TensorProduct.tmul_zero (G.obj Y) x)).trans ((θ.app
                Y).hom.map_zero))
          map_add' := fun y y' => by
            apply naturalFamilies_ext; intro Y f x
            have h1 : G.map f (y + y') = G.map f y + G.map f y' := (G.map f).hom.map_add _ _
            exact (congrArg (fun z : G.obj Y => θ.app Y (x ⊗ₜ[R.obj Y] z)) h1).trans
              ((congrArg (θ.app Y) (TensorProduct.tmul_add x
                (show G.obj Y from G.map f y) (show G.obj Y from G.map f y'))).trans
                ((θ.app Y).hom.map_add _ _)) }
      naturality := fun {X X'} h => by
        ext y
        apply naturalFamilies_ext; intro Y f x
        exact congrArg (fun z : G.obj Y => θ.app Y (x ⊗ₜ[R.obj Y] z))
          (G.map_comp_apply h f y).symm }
    (by
      intro X r y
      apply naturalFamilies_ext; intro Y f x
      have hg : G.map f (r • y) = R.map f r • (show G.obj Y from G.map f y) := G.map_smul f r y
      exact (congrArg (fun z : G.obj Y => θ.app Y (x ⊗ₜ[R.obj Y] z)) hg).trans
        ((congrArg (θ.app Y) (TensorProduct.tmul_smul (R.map f r) x
          (show G.obj Y from G.map f y))).trans ((θ.app Y).hom.map_smul _ _)))

@[simp] lemma curry'_app_val (θ : F ⊗ G ⟶ N) {X : Cᵒᵖ} (y : G.obj X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) : ((curry' F θ).app X y).1 f x = θ.app Y (x ⊗ₜ[R.obj Y] G.map f y) := rfl

noncomputable def uncurryApp (κ : G ⟶ ihomObj F N) (X : Cᵒᵖ) : (F ⊗ G).obj X ⟶ N.obj X :=
  ModuleCat.MonoidalCategory.tensorLift (R := R.obj X) (fun (x : F.obj X) (y : G.obj X) => (κ.app X
    y).1 (𝟙 X) x)
    (fun x x' y => ((κ.app X y).1 (𝟙 X)).map_add x x')
    (fun r x y => ((κ.app X y).1 (𝟙 X)).map_smul r x)
    (fun x y y' => by
      have h1 : κ.app X (y + y') = κ.app X y + κ.app X y' := (κ.app X).hom.map_add _ _
      simp only [h1]; rfl)
    (fun r x y => by
      have h1 : κ.app X (r • y) = r • κ.app X y := (κ.app X).hom.map_smul _ _
      simp only [h1]
      change R.map (𝟙 X) r • (κ.app X y).1 (𝟙 X) x = _
      rw [R.map_id]
      rfl)

lemma tensorObj_map_tmul' {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : F.obj X) (y : G.obj X) :
    DFunLike.coe (α := (F.obj X ⊗ G.obj X :))
      (β := fun _ => (ModuleCat.restrictScalars (R.map g).hom).obj (F.obj Y ⊗ G.obj Y))
      (ModuleCat.Hom.hom (R := ↑(R.obj X)) ((F ⊗ G).map g)) (x ⊗ₜ[R.obj X] y) =
    F.map g x ⊗ₜ[R.obj Y] G.map g y := rfl

lemma uncurryApp_tmul (κ : G ⟶ ihomObj F N) (X : Cᵒᵖ) (x : F.obj X) (y : G.obj X) :
    DFunLike.coe (α := (F.obj X ⊗ G.obj X :)) (β := fun _ => N.obj X)
      (uncurryApp F κ X).hom (x ⊗ₜ[R.obj X] y) = (κ.app X y).1 (𝟙 X) x := by
  erw [ModuleCat.MonoidalCategory.tensorLift_tmul (R := R.obj X)]

noncomputable def uncurry' (κ : G ⟶ ihomObj F N) : F ⊗ G ⟶ N where
  app X := uncurryApp F κ X
  naturality {X Y} g := ModuleCat.MonoidalCategory.tensor_ext (fun x y => by
    have hκ := naturality_apply κ g y
    have hev := congrArg
      (fun φ : naturalFamilies F N Y => φ.1 (𝟙 Y) (F.map g x)) hκ
    exact (congrArg (uncurryApp F κ Y) (tensorObj_map_tmul' F (G := G) g x y)).trans
      ((uncurryApp_tmul F κ Y (F.map g x) (G.map g y)).trans
        (hev.trans
          ((ihomObj_map_val F N g (κ.app X y) (𝟙 Y) (F.map g x)).trans
            ((congr_app (κ.app X y)
              ((Category.comp_id g).trans (Category.id_comp g).symm) (F.map g x)).trans
              (((κ.app X y).2 (𝟙 X) g x).symm.trans
                (congrArg (N.map g) (uncurryApp_tmul F κ X x y).symm)))))))

lemma uncurry'_app_tmul (κ : G ⟶ ihomObj F N) {X : Cᵒᵖ} (x : F.obj X) (y : G.obj X) :
    DFunLike.coe (α := (F.obj X ⊗ G.obj X :)) (β := fun _ => N.obj X)
      ((uncurry' F κ).app X).hom (x ⊗ₜ[R.obj X] y) = (κ.app X y).1 (𝟙 X) x :=
  uncurryApp_tmul F κ X x y

lemma uncurry'_curry' (θ : F ⊗ G ⟶ N) : uncurry' F (curry' F θ) = θ := by
  ext X : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  erw [uncurry'_app_tmul]
  change θ.app X (x ⊗ₜ[R.obj X] G.map (𝟙 X) y) = θ.app X (x ⊗ₜ[R.obj X] y)
  rw [InternalHom.map_id_apply]

lemma curry'_uncurry' (κ : G ⟶ ihomObj F N) : curry' F (uncurry' F κ) = κ := by
  ext X y
  apply naturalFamilies_ext; intro Y f x
  rw [curry'_app_val]
  erw [uncurry'_app_tmul]
  rw [naturality_apply κ f y, ihomObj_map_val]
  exact congr_app _ (Category.comp_id f) _

noncomputable def tensorIhomAdj : tensorLeft F ⊣ ihomFunctor F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G N =>
        { toFun := curry' F
          invFun := uncurry' F
          left_inv := uncurry'_curry' F
          right_inv := curry'_uncurry' F }
      homEquiv_naturality_left_symm := fun {G G' N} γ κ => by
        ext X : 1
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        change (uncurry' F (γ ≫ κ)).app X (x ⊗ₜ[R.obj X] y) =
          (uncurry' F κ).app X ((F ◁ γ).app X (x ⊗ₜ[R.obj X] y))
        erw [uncurry'_app_tmul, uncurry'_app_tmul]
      homEquiv_naturality_right := fun {G N N'} θ ν => by
        ext X y
        apply naturalFamilies_ext; intro Y f x
        rfl }

noncomputable instance instMonoidalClosed :
    MonoidalClosed (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) where
  closed F := { rightAdj := ihomFunctor F, adj := tensorIhomAdj F }

end closed

end PresheafOfModules

end Src_DotTwoNeronPort056

section Src_DotTwoNeronPort107

section

namespace AbelianVarieties
namespace NOSProofs
namespace LocalBasis

open TensorProduct

universe u

end LocalBasis
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.LocalBasis
open TensorProduct
universe u
theorem
  Module.FinitePresentation.exists_notMem_basis_localizedModule_of_basis_residueField_tensor
    {T : Type u} [CommRing T] {M : Type u} [AddCommGroup M] [Module T M]
    [Module.FinitePresentation T M]
    (p : Ideal T) [hp : p.IsPrime] (hfree : (⟨p, hp⟩ : PrimeSpectrum T) ∈ Module.freeLocus T M)
    {ι : Type} [Finite ι] (m : ι → M)
    (b : Module.Basis ι p.ResidueField (p.ResidueField ⊗[T] M))
    (hb : ∀ i, b i = (1 : p.ResidueField) ⊗ₜ[T] m i) :
    ∃ (t : T) (_ : t ∉ p)
      (b' : Module.Basis ι (Localization.Away t) (LocalizedModule (Submonoid.powers t) M)),
      ∀ i, b' i = LocalizedModule.mkLinearMap (Submonoid.powers t) M (m i) := by
  classical
  set R := Localization.AtPrime p with hR
  set Mp := LocalizedModule p.primeCompl M with hMp
  set fM : M →ₗ[T] Mp := LocalizedModule.mkLinearMap p.primeCompl M with hfM
  have : Module.Free R Mp := Module.mem_freeLocus.mp hfree
  have : Module.FinitePresentation R Mp := inferInstance
  let κ := p.ResidueField
  have hbc : IsBaseChange R fM := IsLocalizedModule.isBaseChange p.primeCompl R fM
  let E : κ ⊗[T] M ≃ₗ[κ] κ ⊗[R] Mp :=
    (AlgebraTensorModule.cancelBaseChange T R κ κ M).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl κ κ) hbc.equiv
  have hE : ∀ x : M, E ((1 : κ) ⊗ₜ[T] x) = (1 : κ) ⊗ₜ[R] fM x := by
    intro x
    simp only [E, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, IsBaseChange.equiv_tmul, one_smul]
  let bp : Module.Basis ι κ (κ ⊗[R] Mp) := b.map E
  have hbp : ∀ i, bp i = (TensorProduct.mk R κ Mp 1 ∘ fun i => fM (m i)) i := by
    intro i
    simp only [bp, Module.Basis.map_apply, hb, hE, Function.comp_apply, TensorProduct.mk_apply]
  have hfun : (⇑bp : ι → κ ⊗[R] Mp) = TensorProduct.mk R κ Mp 1 ∘ fun i => fM (m i) := funext hbp
  obtain ⟨B, hB⟩ := Module.exists_basis_of_basis_baseChange (R := R) (M := Mp) (fun i => fM (m i))
    (by rw [← hfun]; exact bp.linearIndependent) (by rw [← hfun]; exact bp.span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.FinitePresentation T (ι →₀ T) := Module.finitePresentation_of_projective _ _
  have : Module.Finite T (ι →₀ T) := inferInstance
  set L : (ι →₀ T) →ₗ[T] M := Finsupp.linearCombination T m with hL
  set fF : (ι →₀ T) →ₗ[T] (ι →₀ R) :=
    Finsupp.mapRange.linearMap (α := ι) (Algebra.linearMap T R) with hfF
  let ψ : (ι →₀ R) ≃ₗ[R] Mp :=
    (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).equiv B (Equiv.refl ι)
  have hψ : ∀ i, ψ (Finsupp.single i 1) = B i := fun i => by
    have h := Module.Basis.equiv_apply
      (b := (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R))) (b' := B)
      (i := i) (e := Equiv.refl ι)
    simp only [Finsupp.coe_basisSingleOne, Equiv.refl_apply] at h
    exact h
  have hmap : IsLocalizedModule.map p.primeCompl fF fM L = ψ.toLinearMap.restrictScalars T := by
    apply IsLocalizedModule.ext p.primeCompl fF (IsLocalizedModule.map_units fM)
    rw [IsLocalizedModule.map_comp]
    apply Finsupp.lhom_ext
    intro i c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, hL, Finsupp.linearCombination_single, map_smul, hfF,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Algebra.linearMap_apply,
      ← Finsupp.smul_single_one, LinearEquiv.map_smul, hψ, hB, algebraMap_smul]
  have hbij : Function.Bijective (IsLocalizedModule.map p.primeCompl fF fM L) := by
    rw [hmap]; exact ψ.bijective
  obtain ⟨t, ht, hLt⟩ :=
    Module.FinitePresentation.exists_notMem_bijective (M := ι →₀ T) (N := M) L p fF fM hbij
  let et := LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers t) L) hLt
  let bt₀ : Module.Basis ι (Localization.Away t) (LocalizedModule (Submonoid.powers t) (ι →₀ T)) :=
    Module.Basis.ofIsLocalizedModule (Localization.Away t) (Submonoid.powers t)
      (LocalizedModule.mkLinearMap (Submonoid.powers t) (ι →₀ T)) Finsupp.basisSingleOne
  refine ⟨t, ht, bt₀.map et, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.ofIsLocalizedModule_apply,
    Finsupp.coe_basisSingleOne, LinearEquiv.ofBijective_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk, hL,
    Finsupp.linearCombination_single, one_smul]
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_CommutativeAlgebra_IsAdicCompleteOfFiniteOfIsNoetherianRing

open scoped TensorProduct

namespace SolFinComplete
open AdicCompletion

universe u

theorem isAdicComplete_of_finite_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  let e1 : M ≃ₗ[R] R ⊗[R] M := (TensorProduct.lid R M).symm
  let e2 : R ⊗[R] M ≃ₗ[R] AdicCompletion I R ⊗[R] M :=
     LinearEquiv.rTensor M (AdicCompletion.ofLinearEquiv I R)
  let e3 : AdicCompletion I R ⊗[R] M ≃ₗ[R] AdicCompletion I M :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R
  have : (of I M : M → _) = e3 ∘ e2 ∘ e1 := by
    funext x
    simp only [e1, e2, e3, Function.comp_apply, LinearEquiv.restrictScalars_apply,
      ofTensorProductEquivOfFiniteNoetherian_apply, TensorProduct.lid_symm_apply,
      LinearEquiv.rTensor_tmul, ofLinearEquiv_apply, ofTensorProduct_tmul]
    have h1 : (of I R) 1 = 1 := by
      have := (AdicCompletion.algebraMap_apply (S := R) (I := I) (1 : R)).symm
      rw [map_one] at this
      exact this
    rw [h1, one_smul]
  rw [this]; exact e3.bijective.comp (e2.bijective.comp e1.bijective)

theorem isAdicComplete_of_linearEquiv {R : Type*} [CommRing R] (I : Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) [IsAdicComplete I M] : IsAdicComplete I N := by
  rw [← AdicCompletion.of_bijective_iff]
  have h : (of I N : N → _) = (AdicCompletion.congr I e) ∘ (of I M) ∘ e.symm := by
    funext x
    simp only [Function.comp_apply, AdicCompletion.congr_apply, map_of,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [h]
  exact (AdicCompletion.congr I e).bijective.comp
    ((AdicCompletion.of_bijective I M).comp e.symm.bijective)

theorem isAdicComplete_of_finite {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] : IsAdicComplete I M := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  have : IsAdicComplete I ((Fin n → R) ⧸ LinearMap.ker p) := isAdicComplete_of_finite_aux I _
  exact isAdicComplete_of_linearEquiv I (p.quotKerEquivOfSurjective hp)

end SolFinComplete

end Reduction_Support_CommutativeAlgebra_IsAdicCompleteOfFiniteOfIsNoetherianRing
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_CommutativeAlgebra_IsAdicCompleteOfFiniteOfIsNoetherianRing
open scoped TensorProduct
theorem IsAdicComplete.of_finite_of_isNoetherianRing
    {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M :=
  SolFinComplete.isAdicComplete_of_finite I M
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace FiniteLocalQuotients

end FiniteLocalQuotients
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FiniteLocalQuotients
theorem IsLocalRing.moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S))) (k : ℕ) :
    Module.Finite R (S ⧸ IsLocalRing.maximalIdeal S ^ k) := by
  classical
  set 𝔪 : Ideal S := IsLocalRing.maximalIdeal S with h𝔪
  have hlift : ∀ a : S, ∃ r : R, a - algebraMap R S r ∈ 𝔪 := fun a => by
    obtain ⟨ρ, hρ⟩ := hres (IsLocalRing.residue S a)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective ρ
    rw [IsLocalRing.ResidueField.map_residue] at hρ
    exact ⟨r, Ideal.Quotient.eq.mp hρ.symm⟩
  induction k with
  | zero =>
    have : Subsingleton (S ⧸ 𝔪 ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact Module.Finite.of_surjective (Algebra.linearMap R (S ⧸ 𝔪 ^ 0))
      fun q => ⟨0, Subsingleton.elim _ _⟩
  | succ k ih =>
    have hle : 𝔪 ^ (k + 1) ≤ 𝔪 ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let π : (S ⧸ 𝔪 ^ (k + 1)) →ₐ[R] (S ⧸ 𝔪 ^ k) := Ideal.Quotient.factorₐ R hle
    have hπ : ∀ s : S, π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) s) =
        Ideal.Quotient.mk (𝔪 ^ k) s := fun s => rfl
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker π.toLinearMap ?_ ?_
    · have hsurjπ : Function.Surjective π.toLinearMap := fun q => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Ideal.Quotient.mk _ s, hπ s⟩
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurjπ]
      exact Module.finite_def.mp ih
    · rw [top_inf_eq]
      obtain ⟨G, hG⟩ := IsNoetherian.noetherian (𝔪 ^ k)
      have hker : LinearMap.ker π.toLinearMap =
          Submodule.span R ((Ideal.Quotient.mk (𝔪 ^ (k + 1))) '' (G : Set S)) := by
        apply le_antisymm
        · intro q hq
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hs : s ∈ 𝔪 ^ k := by
            rw [LinearMap.mem_ker] at hq
            change π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) s) = 0 at hq
            rw [hπ] at hq
            exact Ideal.Quotient.eq_zero_iff_mem.mp hq
          clear hq
          rw [← hG] at hs
          induction hs using Submodule.span_induction with
          | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
          | smul a x hx ihx =>
            obtain ⟨r, hr⟩ := hlift a
            have hx' : x ∈ 𝔪 ^ k := hG ▸ hx
            have hm : (a - algebraMap R S r) * x ∈ 𝔪 ^ (k + 1) := by
              rw [pow_succ']
              exact Ideal.mul_mem_mul hr hx'
            have hsplit : Ideal.Quotient.mk (𝔪 ^ (k + 1)) (a • x) =
                r • Ideal.Quotient.mk (𝔪 ^ (k + 1)) x := by
              rw [smul_eq_mul,
                show a * x = algebraMap R S r * x + (a - algebraMap R S r) * x by ring, map_add,
                Ideal.Quotient.eq_zero_iff_mem.mpr hm, add_zero, map_mul, Algebra.smul_def,
                ← Ideal.Quotient.mk_algebraMap]
            rw [hsplit]
            exact Submodule.smul_mem _ r ihx
        · rw [Submodule.span_le]
          rintro _ ⟨g, hg, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) g) = 0
          rw [hπ]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hG ▸ Submodule.subset_span hg)
      rw [hker]
      exact Submodule.fg_span ((G.finite_toSet).image _)
end
end

end Src_DotTwoNeronPort107

section Src_DotTwoNeronPort151

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace PresheafOfModules
open PresheafOfModules
open PresheafOfModules

namespace FrameBridge

open Opposite

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

structure TrivializationBelow (X₀ : Cᵒᵖ) where

  gen : ∀ {Y : Cᵒᵖ} (_ : X₀ ⟶ Y), F.obj Y

  compat : ∀ {Y Z : Cᵒᵖ} (f : X₀ ⟶ Y) (g : Y ⟶ Z), F.map g (gen f) = gen (f ≫ g)

  bij : ∀ {Y : Cᵒᵖ} (f : X₀ ⟶ Y), Function.Bijective (fun a : R.obj Y => a • gen f)

end FrameBridge

end PresheafOfModules

namespace AlgebraicGeometry
open AlgebraicGeometry
namespace Scheme
open AlgebraicGeometry.Scheme
namespace Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme
open AlgebraicGeometry

namespace FrameBridge

open TopologicalSpace Opposite PresheafOfModules.FrameBridge

variable {X : Scheme.{u}}

variable (U : X.Opens)

noncomputable def restrictRingCatSheafHom : (U : Scheme.{u}).ringCatSheaf ⟶
    (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (U : Scheme.{u})) (Opens.grothendieckTopology X)).obj
        X.ringCatSheaf :=
  ⟨𝟙 _⟩

noncomputable def restrictFunctor' : X.Modules ⥤ (U : Scheme.{u}).Modules :=
  SheafOfModules.pushforward (restrictRingCatSheafHom U)

lemma restrictFunctor'_eq : restrictFunctor' U = Modules.restrictFunctor U.ι := by
  dsimp only [restrictFunctor', Modules.restrictFunctor, restrictRingCatSheafHom]
  congr 2
  ext V : 2
  change 𝟙 _ = (forget₂ CommRingCat RingCat).map (U.ι.appIso V.unop).inv
  rw [Scheme.Opens.ι_appIso]
  rfl

noncomputable def restrictFunctor'IsoPullback : restrictFunctor' U ≅ Modules.pullback U.ι :=
  eqToIso (restrictFunctor'_eq U) ≪≫ restrictFunctorIsoPullback U.ι

variable {U} (L : X.Modules)

lemma image_preimage_of_le {V : X.Opens} (h : V ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr h

section

variable (e : (restrictFunctor' U).obj L ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)

noncomputable def gen₀ (W : (U : Scheme.{u}).Opens) : L.val.obj (op (U.ι ''ᵁ W)) :=
  (e.inv.val.app (op W)).hom (1 : Γ(U, W))

lemma gen₀_spec (W : (U : Scheme.{u}).Opens) (b : Γ(X, U.ι ''ᵁ W)) :
    (e.inv.val.app (op W)).hom b = b • (show Γ(L, U.ι ''ᵁ W) from gen₀ L e W) := by
  have h := (e.inv.val.app (op W)).hom.map_smul b (1 : Γ(U, W))
  have hunit : (show Γ(U, W) from b) • (1 : Γ(U, W)) = b :=
    (smul_eq_mul (show Γ(U, W) from b) (1 : Γ(U, W))).trans (mul_one _)
  exact (congrArg (e.inv.val.app (op W)).hom hunit).symm.trans h

lemma gen₀_bijective (W : (U : Scheme.{u}).Opens) :
    Function.Bijective (fun b : Γ(X, U.ι ''ᵁ W) => b • (show Γ(L, U.ι ''ᵁ W) from gen₀ L e W)) := by
  have h : Function.Bijective ((e.inv.val.app (op W)).hom) := by
    refine Function.bijective_iff_has_inverse.2 ⟨(e.hom.val.app (op W)).hom, fun b => ?_, fun m =>
        ?_⟩
    · exact (congrArg (fun zq => zq.val.app (op W) |>.hom b) e.inv_hom_id)
    · exact (congrArg (fun zq => zq.val.app (op W) |>.hom m) e.hom_inv_id)
  exact (funext (gen₀_spec L e W) ▸ h :)

lemma gen₀_map {W W' : (U : Scheme.{u}).Opens} (i : W' ⟶ W) :
    L.val.map (U.ι.opensFunctor.map i).op (gen₀ L e W) = gen₀ L e W' := by
  have := PresheafOfModules.naturality_apply e.inv.val i.op (1 : Γ(U, W))
  rw [show ((SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf).val.map i.op) (1 : Γ(U, W)) =
    (1 : Γ(U, W')) from ((U : Scheme.{u}).presheaf.map i.op).hom.map_one] at this
  exact this.symm

omit e in
lemma bijective_smul_map_eqToHom {A B : X.Opens} (q : A = B) (t : L.val.obj (op A))
    (h : Function.Bijective (fun b : Γ(X, A) => b • (show Γ(L, A) from t))) :
    Function.Bijective (fun a : Γ(X, B) =>
      a • (show Γ(L, B) from L.val.map (eqToHom q.symm : B ⟶ A).op t)) := by
  subst q
  have e1 : L.val.map (eqToHom (rfl : A = A) : A ⟶ A).op t = t := by
    rw [eqToHom_refl, op_id]
    change (L.val.presheaf.map (𝟙 (op A))) t = t
    rw [L.val.presheaf.map_id]
    rfl
  simpa only [e1] using h

noncomputable def trivializationBelow : TrivializationBelow L.val (op U) where
  gen {Y} f := L.val.map (eqToHom (image_preimage_of_le (U := U) f.unop.le).symm :
      Y.unop ⟶ U.ι ''ᵁ (U.ι ⁻¹ᵁ Y.unop)).op (gen₀ L e (U.ι ⁻¹ᵁ Y.unop))
  compat {Y Z} f g := by
    have hle : U.ι ⁻¹ᵁ Z.unop ≤ U.ι ⁻¹ᵁ Y.unop := fun x hx => g.unop.le hx
    dsimp only
    rw [← gen₀_map L e (homOfLE hle)]
    erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    exact congrFun (congrArg
      (fun φ : (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ Y.unop)) ⟶ Z) =>
        ((L.val.map φ).hom : L.val.obj (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ Y.unop))) → L.val.obj Z))
      (Subsingleton.elim _ _)) _
  bij {Y} f := bijective_smul_map_eqToHom L (image_preimage_of_le (U := U) f.unop.le) _
    (gen₀_bijective L e _)

end

end FrameBridge

end Modules
end Scheme
end AlgebraicGeometry

end

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace LocalTrivialization

open Opposite

noncomputable section

variable {X : Scheme.{u}} (M : X.Modules)

noncomputable abbrev rM {V W : X.Opens} (h : V ≤ W) : Γ(M, W) → Γ(M, V) := fun y =>
    M.presheaf.map (homOfLE h).op y

noncomputable abbrev rO {V W : X.Opens} (h : V ≤ W) : Γ(X, W) → Γ(X, V) := fun g =>
    X.presheaf.map (homOfLE h).op g

theorem rM_rM {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M, V₁)) :
    rM M h₃₂ (rM M h₂₁ y) = rM M (h₃₂.trans h₂₁) y := by
  change (M.presheaf.map (homOfLE h₂₁).op ≫ M.presheaf.map (homOfLE h₃₂).op) y = _
  rw [← Functor.map_comp]; rfl

omit M in
theorem rO_rO {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (g : Γ(X, V₁)) :
    rO h₃₂ (rO h₂₁ g) = rO (h₃₂.trans h₂₁) g := by
  change (X.presheaf.map (homOfLE h₂₁).op ≫ X.presheaf.map (homOfLE h₃₂).op).hom g = _
  rw [← Functor.map_comp]; rfl

theorem rM_self {V : X.Opens} (h : V ≤ V) (y : Γ(M, V)) : rM M h y = y := by
  change (M.presheaf.map (homOfLE h).op) y = y
  rw [Subsingleton.elim (homOfLE h) (𝟙 V), op_id, M.presheaf.map_id]; rfl

omit M in
theorem rO_self {V : X.Opens} (h : V ≤ V) (g : Γ(X, V)) : rO h g = g := by
  change (X.presheaf.map (homOfLE h).op).hom g = g
  rw [Subsingleton.elim (homOfLE h) (𝟙 V), op_id, X.presheaf.map_id]; rfl

theorem rM_smul {V W : X.Opens} (h : V ≤ W) (g : Γ(X, W)) (y : Γ(M, W)) :
    rM M h (g • y) = rO h g • rM M h y := M.map_smul _ _ _

section Transport

variable (V : X.Opens) (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

theorem hat_eq {W : X.Opens} (hWV : W ≤ V) : V.ι ''ᵁ V.ι ⁻¹ᵁ W = W :=
  FrameBridge.image_preimage_of_le hWV

theorem le_hat {W : X.Opens} (hWV : W ≤ V) : W ≤ V.ι ''ᵁ V.ι ⁻¹ᵁ W := (hat_eq V hWV).ge
theorem hat_le {W : X.Opens} (hWV : W ≤ V) : V.ι ''ᵁ V.ι ⁻¹ᵁ W ≤ W := (hat_eq V hWV).le

noncomputable def eApp (W : X.Opens) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W) :=
  (e.hom.app (V.ι ⁻¹ᵁ W)).hom m

noncomputable def eInv (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W) :=
  (e.inv.app (V.ι ⁻¹ᵁ W)).hom a

theorem eInv_eApp (W : X.Opens) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : eInv M V e W (eApp M V e W m) =
    m := by
  have happ : e.hom.app (V.ι ⁻¹ᵁ W) ≫ e.inv.app (V.ι ⁻¹ᵁ W) = 𝟙 _ :=
    (Modules.Hom.comp_app _ _).symm.trans
      ((congrArg (fun φ : M.restrict V.ι ⟶ M.restrict V.ι => φ.app (V.ι ⁻¹ᵁ W))
        e.hom_inv_id).trans (Modules.Hom.id_app _))
  exact ConcreteCategory.congr_hom happ m

theorem eApp_eInv (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) : eApp M V e W (eInv M V e W a) =
    a := by
  have happ : e.inv.app (V.ι ⁻¹ᵁ W) ≫ e.hom.app (V.ι ⁻¹ᵁ W) = 𝟙 _ :=
    (Modules.Hom.comp_app _ _).symm.trans
      ((congrArg (fun φ : (SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules) ⟶
        (SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules) =>
          Scheme.Modules.Hom.app φ (V.ι ⁻¹ᵁ W))
        e.inv_hom_id).trans (Modules.Hom.id_app _))
  exact ConcreteCategory.congr_hom happ a

theorem eApp_zero (W : X.Opens) : eApp M V e W 0 = 0 := (e.hom.app (V.ι ⁻¹ᵁ W)).hom.map_zero

theorem eApp_injective (W : X.Opens) : Function.Injective (eApp M V e W) :=
  Function.LeftInverse.injective (eInv_eApp M V e W)

theorem restrict_smul_eq (W' : V.toScheme.Opens) (b : Γ(V.toScheme, W')) (m : Γ(M.restrict V.ι,
    W')) :
    (HSMul.hSMul (α := Γ(V.toScheme, W')) (β := Γ(M.restrict V.ι, W')) b m : Γ(M, V.ι ''ᵁ W'))
      = HSMul.hSMul (α := Γ(X, V.ι ''ᵁ W')) (β := Γ(M, V.ι ''ᵁ W')) ((Scheme.Hom.appIso V.ι
        W').inv b) m := rfl

theorem eApp_smul (W : X.Opens) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    eApp M V e W (a • m) = a * eApp M V e W m := by
  have hinv : (Scheme.Hom.appIso V.ι (V.ι ⁻¹ᵁ W)).inv a = a := by
    rw [Scheme.Opens.ι_appIso]; rfl
  have h := Hom.app_smul e.hom (U := V.ι ⁻¹ᵁ W) a m
  have hl := restrict_smul_eq M V (V.ι ⁻¹ᵁ W) a m
  rw [hinv] at hl
  unfold eApp
  rw [← hl]
  exact h.trans rfl

omit M e in
theorem unit_map_eq {W₁' W₂' : V.toScheme.Opens} (i : W₂' ⟶ W₁') (a : Γ(X, V.ι ''ᵁ W₁')) :
    ((Scheme.Modules.presheaf (SheafOfModules.unit V.toScheme.ringCatSheaf)).map i.op) a
      = (X.presheaf.map ((Scheme.Hom.opensFunctor V.ι).map i).op).hom a := rfl

theorem eApp_res {W₁ W₂ : X.Opens} (h : W₂ ≤ W₁) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W₁)) :
    eApp M V e W₂ (rM M (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) m)
      = rO (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) (eApp M V e W₁ m) := by
  have hnat := e.hom.mapPresheaf.naturality (homOfLE (Scheme.Hom.preimage_mono V.ι h)).op
  have hx := ConcreteCategory.congr_hom hnat m
  have e1 : (Scheme.Hom.opensFunctor V.ι).map (homOfLE (Scheme.Hom.preimage_mono V.ι h))
      = homOfLE (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) :=
        Subsingleton.elim _ _
  rw [restrict_map, e1] at hx
  exact hx

end Transport

section StepA

variable (V : X.Opens) (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

noncomputable def ψ {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : Γ(X, W) :=
  rO (le_hat V hWV) (eApp M V e W (rM M (hat_le V hWV) m))

noncomputable def ψinv {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : Γ(M, W) :=
  rM M (le_hat V hWV) (eInv M V e W (rO (hat_le V hWV) a))

theorem rM_roundtrip {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : rM M (le_hat V hWV) (rM M
    (hat_le V hWV) m) = m := by
  rw [rM_rM, rM_self]
theorem rM_roundtrip' {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    rM M (hat_le V hWV) (rM M (le_hat V hWV) m) = m := by
  rw [rM_rM, rM_self]
omit M e in
theorem rO_roundtrip {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : rO (le_hat V hWV) (rO (hat_le V
    hWV) a) = a := by
  rw [rO_rO, rO_self]
omit M e in
theorem rO_roundtrip' {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    rO (hat_le V hWV) (rO (le_hat V hWV) a) = a := by
  rw [rO_rO, rO_self]

theorem ψ_ψinv {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) : ψ M V e hWV (ψinv M V e hWV a) = a := by
  simp only [ψ, ψinv]
  rw [rM_roundtrip' M V hWV, eApp_eInv, rO_roundtrip V hWV]

theorem ψinv_ψ {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) : ψinv M V e hWV (ψ M V e hWV m) = m := by
  simp only [ψ, ψinv]
  rw [rO_roundtrip' V hWV, eInv_eApp, rM_roundtrip M V hWV]

theorem ψ_injective {W : X.Opens} (hWV : W ≤ V) : Function.Injective (ψ M V e hWV) :=
  Function.LeftInverse.injective (ψinv_ψ M V e hWV)

theorem ψ_zero {W : X.Opens} (hWV : W ≤ V) : ψ M V e hWV 0 = 0 := by
  simp only [ψ]
  change rO (le_hat V hWV) (eApp M V e W ((M.presheaf.map _) 0)) = 0
  rw [map_zero, eApp_zero]; exact map_zero _

theorem ψ_smul {W : X.Opens} (hWV : W ≤ V) (a : Γ(X, W)) (m : Γ(M, W)) :
    ψ M V e hWV (a • m) = a * ψ M V e hWV m := by
  simp only [ψ]
  rw [rM_smul, eApp_smul]
  change (X.presheaf.map _).hom (_ * _) = a * _
  rw [map_mul]
  congr 1
  exact rO_roundtrip V hWV a

theorem ψ_res {W₁ W₂ : X.Opens} (h₁ : W₁ ≤ V) (h : W₂ ≤ W₁) (m : Γ(M, W₁)) :
    ψ M V e (h.trans h₁) (rM M h m) = rO h (ψ M V e h₁ m) := by
  simp only [ψ]
  have lhs : rM M (hat_le V (h.trans h₁)) (rM M h m)
      = rM M (Scheme.Hom.image_mono V.ι (Scheme.Hom.preimage_mono V.ι h)) (rM M (hat_le V h₁) m)
        := by
    rw [rM_rM, rM_rM]
  rw [lhs, eApp_res M V e h, rO_rO, rO_rO]

end StepA

end

end LocalTrivialization
end Modules
end Scheme
end AlgebraicGeometry

end Src_DotTwoNeronPort151

section Src_DotTwoNeronPort192

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_EqOfCompEqOfFormallyUnramifiedOfPreconnectedSpace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace P2mUnramifiedRigidity

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

theorem isOpen_range_diagonal [FormallyUnramified g] [LocallyOfFiniteType g] :
    IsOpen (Set.range (pullback.diagonal g).base) :=
  (pullback.diagonal g).isOpenEmbedding.isOpen_range

theorem isClosed_range_diagonal [IsSeparated g] :
    IsClosed (Set.range (pullback.diagonal g).base) := by
  have : IsClosedImmersion (pullback.diagonal g) := IsSeparated.isClosedImmersion_diagonal
  exact (pullback.diagonal g).isClosedEmbedding.isClosed_range

variable {g}

theorem comp_lift_eq_comp_diagonal {T Z : Scheme.{u}} (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) (hp : p ≫ u₁ = p ≫ u₂) :
    p ≫ pullback.lift u₁ u₂ hg = (p ≫ u₁) ≫ pullback.diagonal g := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
      Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
      Category.comp_id, hp]

theorem eq_of_comp_eq {T Z : Scheme.{u}} [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) : u₁ = u₂ := by
  set v : T ⟶ pullback g g := pullback.lift u₁ u₂ hg with hv
  set W : Set T := v.base ⁻¹' Set.range (pullback.diagonal g).base with hW
  have hWclopen : IsClopen W :=
    ⟨(isClosed_range_diagonal g).preimage v.base.hom.continuous,
      (isOpen_range_diagonal g).preimage v.base.hom.continuous⟩
  have hWne : W.Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine ⟨p.base z, ?_⟩
    change v.base (p.base z) ∈ Set.range (pullback.diagonal g).base
    refine ⟨u₁.base (p.base z), ?_⟩
    have h := comp_lift_eq_comp_diagonal u₁ u₂ hg p hp
    have h' := congrArg (fun φ : Z ⟶ pullback g g => φ.base z) h
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h'
    exact h'.symm
  have hWuniv : W = Set.univ := by
    rcases isClopen_iff.mp hWclopen with h | h
    · exact absurd h hWne.ne_empty
    · exact h
  have hrange : Set.range v.base ⊆ Set.range (pullback.diagonal g).base := by
    rintro _ ⟨t, rfl⟩
    have ht : t ∈ W := by rw [hWuniv]; exact Set.mem_univ t
    exact ht
  set l : T ⟶ X := IsOpenImmersion.lift (pullback.diagonal g) v hrange with hl
  have hlv : l ≫ pullback.diagonal g = v := IsOpenImmersion.lift_fac _ _ hrange
  have h1 : u₁ = l := by
    calc u₁ = v ≫ pullback.fst g g := by rw [hv, pullback.lift_fst]
      _ = (l ≫ pullback.diagonal g) ≫ pullback.fst g g := by rw [hlv]
      _ = l := by rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  have h2 : u₂ = l := by
    calc u₂ = v ≫ pullback.snd g g := by rw [hv, pullback.lift_snd]
      _ = (l ≫ pullback.diagonal g) ≫ pullback.snd g g := by rw [hlv]
      _ = l := by rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  rw [h1, h2]

end P2mUnramifiedRigidity

end Reduction_Support_Schemes_EqOfCompEqOfFormallyUnramifiedOfPreconnectedSpace
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_Schemes_EqOfCompEqOfFormallyUnramifiedOfPreconnectedSpace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
theorem AlgebraicGeometry.eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    {X Y T Z : Scheme.{u}} (g : X ⟶ Y) [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) :
    u₁ = u₂ :=
  P2mUnramifiedRigidity.eq_of_comp_eq u₁ u₂ hg p hp
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_SchemeHomEqOfFromSpecStalkGenericPointCompEq

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

end Reduction_Support_Schemes_SchemeHomEqOfFromSpecStalkGenericPointCompEq
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_Schemes_SchemeHomEqOfFromSpecStalkGenericPointCompEq
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
theorem AlgebraicGeometry.Scheme.Hom.eq_of_fromSpecStalk_genericPoint_comp_eq
    {U H S : Scheme.{u}} [IsIntegral U] (sU : U ⟶ S) (sH : H ⟶ S) [IsSeparated sH]
    (f g : U ⟶ H) (hf : f ≫ sH = sU) (hg : g ≫ sH = sU)
    (h : U.fromSpecStalk (genericPoint U) ≫ f = U.fromSpecStalk (genericPoint U) ≫ g) :
    f = g := by
  have : IsDominant (U.fromSpecStalk (genericPoint U)) := by
    constructor
    have hmem : genericPoint U ∈ Set.range (U.fromSpecStalk (genericPoint U)).base :=
      ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
    have hd : Dense ({genericPoint U} : Set U) := by
      rw [dense_iff_closure_eq]
      exact genericPoint_closure U
    exact hd.mono (Set.singleton_subset_iff.mpr hmem)
  exact ext_of_isDominant_of_isSeparated sH (hf.trans hg.symm) (U.fromSpecStalk (genericPoint U)) h
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_EqCompOfForallAppTopEqZeroOfForallSubsingleton

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open Topology TopologicalSpace

universe u

namespace AlgebraicGeometry
namespace ArtinianPointsDetect

section Sections

variable {X Y : Scheme.{u}}

theorem app_res_top (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, ⊤)) :
    (f.app U).hom ((Y.presheaf.map (homOfLE (le_top (a := U))).op).hom s) =
      (X.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U))).op).hom (f.appTop.hom s) := by
  have h := f.naturality (homOfLE (le_top (a := U))).op
  have h' := congrArg (fun φ => φ.hom s) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h'
  rw [h']
  rfl

theorem appTop_eq_zero_of_forall_app (f : X ⟶ Y) (s : Γ(Y, ⊤))
    (h : ∀ U : Y.affineOpens,
      (f.app U.1).hom ((Y.presheaf.map (homOfLE (le_top (a := U.1))).op).hom s) = 0) :
    f.appTop.hom s = 0 := by
  let V : Y.affineOpens → X.Opens := fun U => f ⁻¹ᵁ U.1
  have hcover : (⊤ : X.Opens) ≤ iSup V := by
    intro x _
    obtain ⟨U, hU, hxU⟩ : ∃ U : Y.Opens, IsAffineOpen U ∧ f x ∈ U := by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
      exact ⟨U, hU, hxU⟩
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf V ⊤ (fun U => homOfLE le_top) hcover
  intro U
  have hU := h U
  rw [app_res_top] at hU
  have h0 : (X.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U.1))).op).hom 0 = 0 := map_zero _
  exact hU.trans h0.symm

theorem ofIdealTop_le_ker (f : X ⟶ Y) (S : Set Γ(Y, ⊤)) (hS : ∀ s ∈ S, f.appTop.hom s = 0) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span S) ≤ f.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro s hs
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, app_res_top, hS s hs, map_zero]

theorem subschemeι_appTop_eq_zero (S : Set Γ(Y, ⊤)) (s : Γ(Y, ⊤)) (hs : s ∈ S) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).subschemeι.appTop.hom s = 0 := by
  set I := Scheme.IdealSheafData.ofIdealTop (X := Y) (Ideal.span S) with hI
  apply appTop_eq_zero_of_forall_app
  intro U
  have h1 : (Y.presheaf.map (homOfLE (le_top (a := U.1))).op).hom s ∈ I.ideal U := by
    rw [hI, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hs)
  have h2 : I.ideal U ≤ RingHom.ker (I.subschemeι.app U.1).hom := by
    have h := Scheme.Hom.ideal_ker_le I.subschemeι U
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h
  exact h2 h1

end Sections

section Main

theorem main
    (k : Type u) [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e := by
  set I := Scheme.IdealSheafData.ofIdealTop (X := Z) (Ideal.span S) with hI
  let Z' : Scheme.{u} := I.subscheme
  let ι' : Z' ⟶ Z := I.subschemeι
  let q' : Z' ⟶ Spec (CommRingCat.of k) := ι' ≫ q
  have hι'S : ∀ s ∈ S, ι'.appTop.hom s = 0 := fun s hs => subschemeι_appTop_eq_zero S s hs
  have : JacobsonSpace Z' := LocallyOfFiniteType.jacobsonSpace q'
  have hclosed : ∀ z : Z', IsClosed ({z} : Set Z') → ι' z = e (IsLocalRing.closedPoint k) := by
    intro z hz
    let kz := pointOfClosedPoint q' z hz
    have h1 : (kz ≫ ι') ≫ q = 𝟙 _ := by
      rw [Category.assoc]; exact pointOfClosedPoint_comp q' z hz
    have h2 : ∀ s ∈ S, (kz ≫ ι').appTop.hom s = 0 := by
      intro s hs
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hι'S s hs, map_zero]
    have h3 : kz ≫ ι' = 𝟙 _ ≫ e := hart (𝟙 _) (kz ≫ ι') h1 h2
    rw [Category.id_comp] at h3
    let p : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    have hp : kz p = z := pointOfClosedPoint_apply q' z hz p
    calc
      ι' z = ι' (kz p) := congrArg (fun y : Z' => ι' y) hp.symm
      _ = (kz ≫ ι') p := (Scheme.Hom.comp_apply kz ι' p).symm
      _ = e p := congrArg (fun φ : Spec (CommRingCat.of k) ⟶ Z => φ p) h3
  have : Subsingleton ↥Z' := by
    constructor
    intro z₁ z₂
    have hinj : Function.Injective ι' := ι'.isClosedEmbedding.injective
    have hcp : ∀ c ∈ closedPoints Z', closedPoints Z' = {c} := by
      intro c hc
      ext z
      constructor
      · intro hz
        exact hinj ((hclosed z hz).trans (hclosed c hc).symm)
      · rintro rfl; exact hc
    have hz₁ : z₁ ∈ closure (closedPoints Z') := by rw [closure_closedPoints]; trivial
    have hz₂ : z₂ ∈ closure (closedPoints Z') := by rw [closure_closedPoints]; trivial
    have hne : (closedPoints Z').Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hz₁
      exact hz₁
    obtain ⟨c, hc⟩ := hne
    rw [hcp c hc, (mem_closedPoints_iff.mp hc).closure_eq] at hz₁ hz₂
    rw [Set.mem_singleton_iff] at hz₁ hz₂
    rw [hz₁, hz₂]
  have hι' : ι' = q' ≫ e := hart q' ι' rfl hι'S
  have hker : ι'.ker ≤ x.ker := by
    change I.subschemeι.ker ≤ x.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact ofIdealTop_le_ker x S hs
  let x' : T ⟶ Z' := IsClosedImmersion.lift ι' x hker
  have hx' : x' ≫ ι' = x := IsClosedImmersion.lift_fac _ _ _
  calc x = x' ≫ ι' := hx'.symm
    _ = x' ≫ q' ≫ e := by rw [← hι']
    _ = (x' ≫ ι') ≫ q ≫ e := by simp only [q', Category.assoc]
    _ = t ≫ e := by rw [hx', ← Category.assoc, hx]

end Main

end AlgebraicGeometry.ArtinianPointsDetect

end Reduction_Support_Schemes_EqCompOfForallAppTopEqZeroOfForallSubsingleton
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_Schemes_EqCompOfForallAppTopEqZeroOfForallSubsingleton
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open Topology TopologicalSpace
universe u
theorem AlgebraicGeometry.eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
    (k : Type u) [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e :=
  AlgebraicGeometry.ArtinianPointsDetect.main k q S e hart t x hx hs
end
end

end Src_DotTwoNeronPort192

section Src_DotTwoTamePort054

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_map_mul_add_mul
    {R k : Type*} [CommSemiring R] [CommSemiring k] (φ : R →+* k)
    (a b g h : R[X]) :
    (a * g + b * h).map φ = a.map φ * g.map φ + b.map φ * h.map φ := by
  simp only [Polynomial.map_add, Polynomial.map_mul]

theorem henselFactorization_map_sub_mul
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (f g h : R[X]) :
    (f - g * h).map φ = f.map φ - g.map φ * h.map φ := by
  simp only [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_sub_self
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (P F : R[X]) :
    (P * F - F).map φ = P.map φ * F.map φ - F.map φ := by
  simp only [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_sub
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (g q A : R[X]) :
    (g * q - A).map φ = g.map φ * q.map φ - A.map φ := by
  simp only [Polynomial.map_sub, Polynomial.map_mul]

theorem henselFactorization_map_mul_add_mul_sub
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (g h q p fn : R[X]) :
    (g * q + h * p - fn).map φ =
      g.map φ * q.map φ + h.map φ * p.map φ - fn.map φ := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

theorem henselFactorization_generator_mem_maximalIdeal_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    π ∈ IsLocalRing.maximalIdeal R := by
  rw [hπ]
  exact Ideal.mem_span_singleton_self π

theorem henselFactorization_maximalIdeal_le_span_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R) := by
  simp only [hπ, Std.le_refl]

theorem henselFactorization_principal_maximal_mem_le_of_eq
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R)) :
    π ∈ IsLocalRing.maximalIdeal R ∧
      IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R) := by
  exact ⟨henselFactorization_generator_mem_maximalIdeal_of_eq hπ,
    henselFactorization_maximalIdeal_le_span_of_eq hπ⟩

theorem henselFactorization_exists_polynomial_lift_degree_eq
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (fbar : k[X]) :
    ∃ f : R[X], f.map φ = fbar ∧ f.degree = fbar.degree := by
  have hlifts : fbar ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hφ (fbar.coeff n)
  rcases Polynomial.exists_degree_eq_of_mem_lifts hlifts with
    ⟨f, hmap, hdegree⟩
  exact ⟨f, hmap, hdegree⟩

theorem henselFactorization_exists_polynomial_lift_natDegree_eq
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (fbar : k[X]) :
    ∃ f : R[X], f.map φ = fbar ∧ f.natDegree = fbar.natDegree := by
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ fbar with
    ⟨f, hmap, hdegree⟩
  exact ⟨f, hmap, Polynomial.natDegree_eq_of_degree_eq hdegree⟩

theorem henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]}
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hdegree : g0.natDegree = gbar.natDegree)
    (hlead : gbar.leadingCoeff ≠ 0) :
    IsUnit g0.leadingCoeff := by
  have hcoeff :=
    congrArg (fun P : (IsLocalRing.ResidueField R)[X] =>
      P.coeff gbar.natDegree) hg0
  have hres_lead :
      IsLocalRing.residue R g0.leadingCoeff = gbar.leadingCoeff := by
    change (g0.map (IsLocalRing.residue R)).coeff gbar.natDegree =
      gbar.coeff gbar.natDegree at hcoeff
    rw [Polynomial.coeff_map] at hcoeff
    change IsLocalRing.residue R (g0.coeff g0.natDegree) =
      gbar.coeff gbar.natDegree
    rw [hdegree]
    exact hcoeff
  have hres_ne : IsLocalRing.residue R g0.leadingCoeff ≠ 0 := by
    rw [hres_lead]
    exact hlead
  exact (IsLocalRing.residue_ne_zero_iff_isUnit g0.leadingCoeff).1 hres_ne

theorem henselFactorization_monic_normalization_of_unit_leadingCoeff
    {R : Type*} [CommRing R] {g : R[X]} (hunit : IsUnit g.leadingCoeff) :
    ∃ u : Rˣ,
      (u : R) = g.leadingCoeff ∧
        (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).Monic ∧
          (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).degree = g.degree ∧
            (Polynomial.C ((u⁻¹ : Rˣ) : R) * g).natDegree = g.natDegree := by
  rcases hunit with ⟨u, hu⟩
  have hinvUnit : IsUnit (((u⁻¹ : Rˣ) : R)) := ⟨u⁻¹, rfl⟩
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (p := g) (b := ((u⁻¹ : Rˣ) : R)) (Units.inv_mul_of_eq (u := u) hu)
  · exact Polynomial.degree_C_mul_of_isUnit hinvUnit g
  · exact Polynomial.natDegree_C_mul_of_isUnit hinvUnit g

theorem henselFactorization_exists_bezout_lifts
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    (hφ : Function.Surjective φ)
    {gbar hbar : k[X]} (hcop : IsCoprime gbar hbar)
    {g0 h0 : R[X]} (hg0 : g0.map φ = gbar) (hh0 : h0.map φ = hbar) :
    ∃ a b : R[X], (a * g0 + b * h0).map φ = 1 := by
  rcases hcop with ⟨abar, bbar, hbezout⟩
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ abar with
    ⟨a, ha, _⟩
  rcases henselFactorization_exists_polynomial_lift_degree_eq φ hφ bbar with
    ⟨b, hb, _⟩
  refine ⟨a, b, ?_⟩
  calc
    (a * g0 + b * h0).map φ =
        a.map φ * g0.map φ + b.map φ * h0.map φ := by
      exact henselFactorization_map_mul_add_mul φ a b g0 h0
    _ = abar * gbar + bbar * hbar := by
      rw [ha, hb, hg0, hh0]
    _ = 1 := hbezout

theorem henselFactorization_map_eq_zero_iff_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k) (P : R[X]) :
    P.map φ = 0 ↔ ∀ n : ℕ, P.coeff n ∈ RingHom.ker φ := by
  constructor
  · intro h n
    rw [RingHom.mem_ker]
    have hcoeff := congrArg (fun Q : k[X] => Q.coeff n) h
    simpa [Polynomial.coeff_map] using hcoeff
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (h n)

theorem henselFactorization_map_eq_iff_sub_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k) (P Q : R[X]) :
    P.map φ = Q.map φ ↔ ∀ n : ℕ, (P - Q).coeff n ∈ RingHom.ker φ := by
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  exact henselFactorization_map_eq_zero_iff_coeff_mem_ker φ (P - Q)

theorem henselFactorization_mem_ker_quotient_mk_iff
    {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    x ∈ RingHom.ker (Ideal.Quotient.mk I) ↔ x ∈ I := by
  rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

theorem henselFactorization_map_quotient_eq_zero_iff_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P : R[X]) :
    P.map (Ideal.Quotient.mk I) = 0 ↔ ∀ n : ℕ, P.coeff n ∈ I := by
  rw [henselFactorization_map_eq_zero_iff_coeff_mem_ker]
  constructor
  · intro h n
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker.mp (h n)
  · intro h n
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h n)

theorem henselFactorization_quotient_map_coeff_eq_zero_iff_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P : R[X]) (n : ℕ) :
    (P.map (Ideal.Quotient.mk I)).coeff n = 0 ↔ P.coeff n ∈ I := by
  rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]

theorem henselFactorization_map_quotient_eq_iff_sub_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) (P Q : R[X]) :
    P.map (Ideal.Quotient.mk I) = Q.map (Ideal.Quotient.mk I) ↔
      ∀ n : ℕ, (P - Q).coeff n ∈ I := by
  rw [henselFactorization_map_eq_iff_sub_coeff_mem_ker]
  constructor
  · intro h n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).1 (h n)
  · intro h n
    exact (henselFactorization_mem_ker_quotient_mk_iff I _).2 (h n)

theorem henselFactorization_coeff_mem_ker_sub_mul_of_lifts
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {f g0 h0 : R[X]} {gbar hbar : k[X]}
    (hfbar : f.map φ = gbar * hbar)
    (hg0 : g0.map φ = gbar) (hh0 : h0.map φ = hbar) :
    ∀ n : ℕ, (f - g0 * h0).coeff n ∈ RingHom.ker φ := by
  have hmap : (f - g0 * h0).map φ = 0 := by
    calc
      (f - g0 * h0).map φ = f.map φ - g0.map φ * h0.map φ := by
        exact henselFactorization_map_sub_mul φ f g0 h0
      _ = gbar * hbar - gbar * hbar := by
        rw [hfbar, hg0, hh0]
      _ = 0 := sub_self _
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_coeff_mem_maximalIdeal_sub_mul_of_residue_lifts
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f g0 h0 : R[X]} {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hh0 : h0.map (IsLocalRing.residue R) = hbar) :
    ∀ n : ℕ, (f - g0 * h0).coeff n ∈ IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (f - g0 * h0).coeff n ∈ RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_coeff_mem_ker_sub_mul_of_lifts
      (IsLocalRing.residue R) hfbar hg0 hh0 n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_coeff_mem_ker_sub_one_of_map_eq_one
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P : R[X]} (hP : P.map φ = 1) :
    ∀ n : ℕ, (P - 1).coeff n ∈ RingHom.ker φ := by
  have hmap : (P - 1).map φ = 0 := by
    calc
      (P - 1).map φ = P.map φ - 1 := by
        simp only [Polynomial.map_sub, Polynomial.map_one]
      _ = 0 := by
        rw [hP, sub_self]
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_coeff_mem_maximalIdeal_sub_one_of_bezout_lift
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 : R[X]}
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1) :
    ∀ n : ℕ, (a * g0 + b * h0 - 1).coeff n ∈
      IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (a * g0 + b * h0 - 1).coeff n ∈
        RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_coeff_mem_ker_sub_one_of_map_eq_one
      (IsLocalRing.residue R) hbez n
  rwa [IsLocalRing.ker_residue] at hker

theorem henselFactorization_division_by_monic_degree_lt
    {R : Type*} [CommRing R] [Nontrivial R] (F g : R[X]) (hg : g.Monic) :
    ∃ q p : R[X], F = g * q + p ∧ p.degree < g.degree := by
  refine ⟨F /ₘ g, F %ₘ g, ?_, ?_⟩
  · calc
      F = F %ₘ g + g * (F /ₘ g) := by
        exact (Polynomial.modByMonic_add_div F g).symm
      _ = g * (F /ₘ g) + F %ₘ g := by
        ring
  · exact Polynomial.degree_modByMonic_lt F hg

theorem henselFactorization_division_by_unit_leading_degree_lt
    {R : Type*} [CommRing R] [Nontrivial R] (F g : R[X])
    (hunit : IsUnit g.leadingCoeff) :
    ∃ q p : R[X], F = g * q + p ∧ p.degree < g.degree := by
  rcases henselFactorization_monic_normalization_of_unit_leadingCoeff
    (g := g) hunit with
    ⟨u, _hu, hmonic, hdegree, _hnatDegree⟩
  rcases henselFactorization_division_by_monic_degree_lt F
    (Polynomial.C ((u⁻¹ : Rˣ) : R) * g) hmonic with
    ⟨q, p, hdiv, hpdeg⟩
  refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * q, p, ?_, ?_⟩
  · calc
      F = (Polynomial.C ((u⁻¹ : Rˣ) : R) * g) * q + p := hdiv
      _ = g * (Polynomial.C ((u⁻¹ : Rˣ) : R) * q) + p := by
        ring
  · rwa [hdegree] at hpdeg

theorem henselFactorization_division_by_lifted_factor_degree_lt
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]}
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hdegree : g0.natDegree = gbar.natDegree)
    (hlead : gbar.leadingCoeff ≠ 0) (F : R[X]) :
    ∃ q p : R[X], F = g0 * q + p ∧ p.degree < g0.degree := by
  exact henselFactorization_division_by_unit_leading_degree_lt F g0
    (henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq hg0 hdegree hlead)

theorem henselFactorization_correction_identity_after_division
    {R : Type*} [CommSemiring R] {a b g0 h0 fn q p : R[X]}
    (hdiv : b * fn = g0 * q + p) :
    g0 * (a * fn + h0 * q) + h0 * p = (a * g0 + b * h0) * fn := by
  calc
    g0 * (a * fn + h0 * q) + h0 * p =
        a * g0 * fn + h0 * (g0 * q + p) := by
      ring
    _ = a * g0 * fn + h0 * (b * fn) := by
      rw [← hdiv]
    _ = (a * g0 + b * h0) * fn := by
      ring

theorem henselFactorization_correction_congruence_after_division
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {a b g0 h0 fn q p : R[X]}
    (hbez : (a * g0 + b * h0).map φ = 1)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈ RingHom.ker φ := by
  have halg :=
    henselFactorization_correction_identity_after_division
      (a := a) (h0 := h0) hdiv
  have hmap :
      (g0 * (a * fn + h0 * q) + h0 * p - fn).map φ = 0 := by
    calc
      (g0 * (a * fn + h0 * q) + h0 * p - fn).map φ =
          (((a * g0 + b * h0) * fn - fn).map φ) := by
        rw [halg]
      _ = (a * g0 + b * h0).map φ * fn.map φ - fn.map φ := by
        exact henselFactorization_map_mul_sub_self φ (a * g0 + b * h0) fn
      _ = 0 := by
        rw [hbez, one_mul, sub_self]
  exact (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ _).1 hmap

theorem henselFactorization_correction_congruence_span_singleton_after_division
    {R : Type*} [CommRing R] {π : R}
    {a b g0 h0 fn q p e : R[X]}
    (hbez : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        Ideal.span ({π} : Set R) := by
  have halg :=
    henselFactorization_correction_identity_after_division
      (a := a) (h0 := h0) hdiv
  have hfactor :
      g0 * (a * fn + h0 * q) + h0 * p - fn =
        Polynomial.C π * (e * fn) := by
    calc
      g0 * (a * fn + h0 * q) + h0 * p - fn =
          (a * g0 + b * h0 - 1) * fn := by
        rw [halg]
        ring
      _ = Polynomial.C π * (e * fn) := by
        rw [hbez]
        ring
  intro n
  rw [hfactor, Polynomial.coeff_C_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right π ((e * fn).coeff n)

theorem henselFactorization_correction_mem_maximalIdeal_after_division
    {R : Type*} [CommRing R] [IsLocalRing R]
    {a b g0 h0 fn q p : R[X]}
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * q + p) :
    ∀ n : ℕ,
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        IsLocalRing.maximalIdeal R := by
  intro n
  have hker :
      (g0 * (a * fn + h0 * q) + h0 * p - fn).coeff n ∈
        RingHom.ker (IsLocalRing.residue R) :=
    henselFactorization_correction_congruence_after_division
      (IsLocalRing.residue R) hbez hdiv n
  rwa [IsLocalRing.ker_residue] at hker

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort054
