import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Order.WithBot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M019

section Src_DotTwoQuotientInertiaPort04

section

namespace AbelianVarieties
namespace NOSProofs
namespace KernelStabilization

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite

universe u

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end KernelStabilization
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace KernelStabilization
universe u
noncomputable section
namespace AlgebraicGeometry
namespace KernelTowerStabilization
end KernelTowerStabilization
end AlgebraicGeometry
end
end KernelStabilization
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace KernelStabilization
universe u
noncomputable section
namespace AlgebraicGeometry
namespace KernelTowerStabilization

section Vanishing

variable {G : Scheme.{u}}

abbrev res (U : G.Opens) (e : Γ(G, ⊤)) : Γ(G, U) :=
  G.presheaf.map (homOfLE le_top).op e

theorem app_res {T : Scheme.{u}} (x : T ⟶ G) (U : G.Opens) (e : Γ(G, ⊤)) :
    x.app U (res U e) = T.presheaf.map (homOfLE le_top).op (x.appTop e) := by
  have h := x.naturality (homOfLE (le_top : U ≤ ⊤)).op
  have h' := congrArg (fun φ => φ.hom e) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h'
  exact h'

theorem eq_zero_of_forall_res_eq_zero {T : Scheme.{u}} (x : T ⟶ G) {ι : Type*} (U : ι → G.Opens)
    (hU : ∀ g : G, ∃ i, g ∈ U i) (s : Γ(T, ⊤))
    (hs : ∀ i, T.presheaf.map (homOfLE (le_top : x ⁻¹ᵁ U i ≤ ⊤)).op s = 0) : s = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext T.IsSheaf
  intro t _
  obtain ⟨i, hi⟩ := hU (x.base t)
  refine ⟨x ⁻¹ᵁ U i, le_top, hi, ?_⟩
  rw [hs i, map_zero]

end Vanishing

section Stabilization

variable {G : Scheme.{u}}

def Kills {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (n : ℕ) {T : Scheme.{u}} (x : T ⟶ G) : Prop :=
  ∀ a, x.appTop (e n a) = 0

def J {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) (n : ℕ) : Ideal Γ(G, U) :=
  Ideal.span (⋃ m ∈ Set.Iic n, Set.range fun a : A m => res U (e m a))

theorem J_mono {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) : Monotone (J e U) := by
  intro n n' h
  apply Ideal.span_mono
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop] at hs ⊢
  obtain ⟨m, hm, a, ha⟩ := hs
  exact ⟨m, hm.trans h, a, ha⟩

theorem res_mem_J {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) {m n : ℕ} (h : m ≤ n)
    (a : A m) : res U (e m a) ∈ J e U n := by
  apply Ideal.subset_span
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop]
  exact ⟨m, h, a, rfl⟩

theorem exists_J_stable {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens)
    [IsNoetherianRing Γ(G, U)] : ∃ N, ∀ n, N ≤ n → J e U N = J e U n :=
  (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨J e U, J_mono e U⟩

theorem J_le_ker {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) (n : ℕ)
    {T : Scheme.{u}} (x : T ⟶ G) (hx : ∀ m ≤ n, Kills e m x) :
    J e U n ≤ RingHom.ker (x.app U).hom := by
  apply Ideal.span_le.mpr
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop] at hs
  obtain ⟨m, hm, a, rfl⟩ := hs
  rw [SetLike.mem_coe, RingHom.mem_ker, app_res, hx m hm a, map_zero]

theorem exists_forall_kills_of_isNoetherian [IsNoetherian G] {A : ℕ → Type*}
    (e : ∀ n, A n → Γ(G, ⊤)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, Kills e n x) → ∀ n, Kills e n x := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : G.affineOpens => (U.1 : Set G))
    (fun U => U.1.2) (fun g _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hgU, -⟩ :=
        G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ g) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hgU⟩)
  have hst : ∀ U : G.affineOpens, ∃ N, ∀ n, N ≤ n → J e U.1 N = J e U.1 n := fun U => by
    have : IsNoetherianRing Γ(G, U) := IsLocallyNoetherian.component_noetherian U
    exact exists_J_stable e U.1
  choose Nf hNf using hst
  refine ⟨t.sup Nf, fun {T} x hx n a => ?_⟩
  by_cases hn : n ≤ t.sup Nf
  · exact hx n hn a
  push Not at hn
  apply eq_zero_of_forall_res_eq_zero x (fun U : t => (U.1.1 : G.Opens))
  · intro g
    obtain ⟨U, hU, hgU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
    exact ⟨⟨U, hU⟩, hgU⟩
  · rintro ⟨U, hU⟩
    have hle : Nf U ≤ t.sup Nf := Finset.le_sup hU
    have h1 : res U.1 (e n a) ∈ J e U.1 (t.sup Nf) := by
      have h2 : res U.1 (e n a) ∈ J e U.1 n := res_mem_J e U.1 le_rfl a
      rw [← hNf U n (hle.trans hn.le)] at h2
      exact J_mono e U.1 hle h2
    have h3 := J_le_ker e U.1 (t.sup Nf) x hx h1
    rw [RingHom.mem_ker, app_res] at h3
    exact h3

end Stabilization

section Matrix

variable {G : Scheme.{u}}

def eqns (d : ℕ → ℕ) (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤)) (n : ℕ)
    (ij : Fin (d n) × Fin (d n)) : Γ(G, ⊤) :=
  (ρ n (𝟙 G) : Matrix (Fin (d n)) (Fin (d n)) Γ(G, ⊤)) ij.1 ij.2 -
    (1 : Matrix (Fin (d n)) (Fin (d n)) Γ(G, ⊤)) ij.1 ij.2

theorem eq_one_iff_kills (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x))
    (n : ℕ) {T : Scheme.{u}} (x : T ⟶ G) :
    ρ n x = 1 ↔ Kills (eqns d ρ) n x := by
  have hx : ρ n x = Matrix.GeneralLinearGroup.map x.appTop.hom (ρ n (𝟙 G)) := by
    rw [← hρ n x (𝟙 G), Category.comp_id]
  constructor
  · intro h ij
    have h1 : (ρ n x : Matrix (Fin (d n)) (Fin (d n)) Γ(T, ⊤)) ij.1 ij.2 =
        (1 : GL (Fin (d n)) Γ(T, ⊤)) ij.1 ij.2 := by rw [h]
    rw [hx, Matrix.GeneralLinearGroup.map_apply] at h1
    simp only [eqns, map_sub, h1, Units.val_one]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero, sub_self]
  · intro h
    apply Units.ext
    ext i j
    have h1 := h (i, j)
    simp only [eqns, map_sub, sub_eq_zero] at h1
    rw [hx, Matrix.GeneralLinearGroup.map_apply, h1, Units.val_one, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]

end Matrix

end KernelTowerStabilization
end AlgebraicGeometry
end
end KernelStabilization
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace KernelStabilization
universe u
noncomputable section

end

end KernelStabilization
end NOSProofs
end AbelianVarieties
end

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AbelianVarieties.NOSProofs.KernelStabilization.AlgebraicGeometry.KernelTowerStabilization

namespace AlgebraicGeometry

universe u

theorem exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
    {G : Scheme.{u}} [IsNoetherian G] (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, ρ n x = 1) → ∀ n, ρ n x = 1 := by
  obtain ⟨N, hN⟩ := exists_forall_kills_of_isNoetherian (G := G) (eqns d ρ)
  refine ⟨N, fun {T} x hx n => ?_⟩
  rw [eq_one_iff_kills d ρ hρ]
  exact hN x (fun m hm => (eq_one_iff_kills d ρ hρ m x).mp (hx m hm)) n

end AlgebraicGeometry
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace InfinitesimalSections

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
open Topology

universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end InfinitesimalSections
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AbelianVarieties
namespace NOSProofs
namespace InfinitesimalSections
open Topology
universe u
namespace AlgebraicGeometry
namespace InfinitesimallyConstantH1
end InfinitesimallyConstantH1
end AlgebraicGeometry
end InfinitesimalSections
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AbelianVarieties
namespace NOSProofs
namespace InfinitesimalSections
open Topology
universe u
namespace AlgebraicGeometry
namespace InfinitesimallyConstantH1

section OnePoint

variable {k : Type u} [Field k]

theorem fst_injective_of_section {X S : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] : Function.Injective (pullback.fst x s) := by
  have : Surjective σ := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIso (σ ≫ s) := by rw [hσ]; infer_instance
  let π : pullback (pullback.snd x s) σ ⟶ pullback x s := pullback.fst (pullback.snd x s) σ
  have key : π ≫ pullback.fst x s =
      (pullbackLeftPullbackSndIso x s σ).hom ≫ pullback.fst x (σ ≫ s) :=
    (pullbackLeftPullbackSndIso_hom_fst x s σ).symm
  have hinj : Function.Injective (π ≫ pullback.fst x s) := by
    rw [key]
    exact (pullback.fst x (σ ≫ s)).injective.comp (pullbackLeftPullbackSndIso x s σ).hom.injective
  intro z₁ z₂ h
  obtain ⟨w₁, rfl⟩ := π.surjective z₁
  obtain ⟨w₂, rfl⟩ := π.surjective z₂
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at h
  rw [hinj h]

theorem subsingleton_primeSpectrum_quotient (O : Type u) [CommRing O] [IsLocalRing O] (n : ℕ) :
    Subsingleton (PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n)) := by
  have hcomap : ∀ Q : PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n),
      Q.asIdeal.comap (Ideal.Quotient.mk _) = IsLocalRing.maximalIdeal O := by
    intro Q
    have : (Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))).IsPrime :=
      Ideal.IsPrime.comap _
    have hle : IsLocalRing.maximalIdeal O ≤ Q.asIdeal.comap (Ideal.Quotient.mk _) := by
      intro a ha
      have han : a ^ n ∈ Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
        exact Q.asIdeal.zero_mem
      exact Ideal.IsPrime.mem_of_pow_mem inferInstance n han
    exact ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) hle).symm
  refine ⟨fun Q₁ Q₂ => ?_⟩
  apply PrimeSpectrum.ext
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₁.asIdeal,
    ← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₂.asIdeal, hcomap, hcomap]

theorem map_map_pow_eq_bot {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {F G : Type*} [FunLike F A B] [RingHomClass F A B] [FunLike G B C] [RingHomClass G B C]
    (f : F) (g : G) (I : Ideal A) (n : ℕ) (hI : I ^ n = ⊥) :
    ((I.map f).map g) ^ n = ⊥ := by
  rw [← Ideal.map_pow, ← Ideal.map_pow, hI, Ideal.map_bot, Ideal.map_bot]

end OnePoint

section Main

variable {k : Type u} [Field k]

private theorem section_kernel_pow_eq_bot {A : Type u} [CommRing A] [Algebra k A]
    (n : ℕ) (q : A →ₐ[k] k) (hq : Function.Surjective q)
    (hker : RingHom.ker q.toRingHom ^ n = ⊥)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    (hι₁ : ι ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap k A))) = 𝟙 Y)
    (hι₂ : ι ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A))) =
      y ≫ Spec.map (CommRingCat.ofHom q.toRingHom)) :
    RingHom.ker ι.appTop.hom ^ n = ⊥ := by
  let g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k A))
  set ΓY : Type u := (Γ(Y, ⊤) : Type u) with hΓY
  let algY : Algebra k ΓY := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ y.appTop).hom.toAlgebra
  have H : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom (algebraMap k ΓY))
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (pullback.snd y g).appTop)
      (pullback.fst y g).appTop :=
    AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat y A
  let ε : CommRingCat.of (A ⊗[k] ΓY) ≅ Γ(pullback y g, ⊤) :=
    IsPushout.isoIsPushout _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
  let εr : A ⊗[k] ΓY →+* Γ(pullback y g, ⊤) := ε.hom.hom
  have hεsurj : ∀ z, ∃ w, εr w = z := fun z => ⟨ε.inv.hom z, by
    change (ε.inv ≫ ε.hom).hom z = z
    rw [Iso.inv_hom_id]; rfl⟩
  have hεl : ∀ a : A, εr (a ⊗ₜ 1) =
      (pullback.snd y g).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) :=
          by
    intro a
    have h := IsPushout.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := (congrArg (fun zq => zq.hom a) h)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'
  have hεr : ∀ s : ΓY, εr (1 ⊗ₜ s) = (pullback.fst y g).appTop.hom s := by
    intro s
    have h := IsPushout.inr_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := (congrArg (fun zq => zq.hom s) h)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'
  let Λ : A ⊗[k] ΓY →ₐ[k] ΓY :=
    (Algebra.TensorProduct.lid k ΓY).toAlgHom.comp (Algebra.TensorProduct.map q (AlgHom.id k ΓY))
  have hΛ : ∀ (a : A) (s : ΓY), Λ (a ⊗ₜ s) = algebraMap k ΓY (q.toRingHom a) * s := by
    intro a s
    simp only [Λ, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rfl
  have hkerΛ : RingHom.ker Λ.toRingHom =
      (RingHom.ker q.toRingHom).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY) := by
    have h1 : RingHom.ker Λ.toRingHom =
        RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id k ΓY)) := by
      ext w
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Λ, AlgHom.coe_comp,
        Function.comp_apply]
      exact map_eq_zero_iff _ (Algebra.TensorProduct.lid k ΓY).injective
    rw [h1]
    have hs : Function.Surjective q := hq
    exact Algebra.TensorProduct.rTensor_ker q hs
  have hιl : ∀ a : A, ι.appTop.hom ((pullback.snd y g).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (q.toRingHom a)) := by
    intro a
    have h1 : (pullback.snd y g).appTop ≫ ι.appTop =
        (Spec.map (CommRingCat.ofHom q.toRingHom)).appTop ≫ y.appTop := by
      rw [← Scheme.Hom.comp_appTop, hι₂, Scheme.Hom.comp_appTop]
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec.map (CommRingCat.ofHom q.toRingHom)).appTop =
          CommRingCat.ofHom q.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q.toRingHom)).symm
    have h3 := (congrArg (fun zq => zq.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) h1)
    have h4 := (congrArg (fun zq => zq.hom a) h2)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3 h4
    rw [h3, h4]
    rfl
  have hιr : ∀ s : ΓY, ι.appTop.hom ((pullback.fst y g).appTop.hom s) = s := by
    intro s
    have h1 : (pullback.fst y g).appTop ≫ ι.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hι₁, Scheme.Hom.id_appTop]
    have h3 := (congrArg (fun zq => zq.hom s) h1)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    exact h3
  have halg : ∀ c : k, algebraMap k ΓY c =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) := fun c => rfl
  have hιε : ∀ w : A ⊗[k] ΓY, ι.appTop.hom (εr w) = Λ w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a s =>
      have hsplit : a ⊗ₜ[k] s = (a ⊗ₜ[k] (1 : ΓY)) * ((1 : A) ⊗ₜ[k] s) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, map_mul, map_mul, hεl, hεr, hιl, hιr, ← hsplit, hΛ, halg]
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  have hK : RingHom.ker ι.appTop.hom ^ n = ⊥ := by
    let K' : Ideal Γ(pullback y g, ⊤) :=
      ((RingHom.ker q.toRingHom).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY)).map εr
    have hle : RingHom.ker ι.appTop.hom ≤ K' := by
      intro z hz
      obtain ⟨w, rfl⟩ := hεsurj z
      have hw : w ∈ RingHom.ker Λ.toRingHom := by
        rw [RingHom.mem_ker] at hz ⊢
        change Λ w = 0
        rw [← hιε]
        exact hz
      rw [hkerΛ] at hw
      exact Ideal.mem_map_of_mem _ hw
    have hK' : K' ^ n = ⊥ :=
      map_map_pow_eq_bot (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY) εr _ n hker
    exact le_bot_iff.mp (hK' ▸ Ideal.pow_right_mono hle n)
  exact hK

theorem main {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (y₀ : ↥P) (hy₀ : P₀.base (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k) = y₀)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n))) ≫ P.fromSpecStalk y₀)
    (g : Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)) ⟶ Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^
          n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y) (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y₀)
            ^ n)),
      β ≫ jn = α := by
  obtain ⟨φ₀, rfl⟩ := Spec.map_surjective g
  obtain ⟨qσ, rfl⟩ := Spec.map_surjective σ
  let O : CommRingCat.{u} := P.presheaf.stalk y₀
  let A : Type u := O ⧸ IsLocalRing.maximalIdeal O ^ n
  let algA : Algebra k A := φ₀.hom.toAlgebra
  have hσg : Spec.map qσ ≫ Spec.map φ₀ = 𝟙 _ := by
    rw [← hg, ← Category.assoc, hσ, hP₀]
  have hφq : φ₀ ≫ qσ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hσg]
  have hφq' : ∀ c : k, qσ.hom (φ₀.hom c) = c := fun c => by
    change (φ₀ ≫ qσ).hom c = c
    rw [hφq]; rfl
  have hqsurj : Function.Surjective qσ.hom := fun c => ⟨φ₀.hom c, hφq' c⟩
  have hkerq : RingHom.ker qσ.hom ^ n = ⊥ := by
    have hprime : (RingHom.ker qσ.hom).IsPrime := RingHom.ker_isPrime _
    have hcomap : ((RingHom.ker qσ.hom).comap (Ideal.Quotient.mk _)) = IsLocalRing.maximalIdeal O
        := by
      have : ((RingHom.ker qσ.hom).comap
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))).IsPrime := Ideal.IsPrime.comap _
      have hle : IsLocalRing.maximalIdeal O ≤ (RingHom.ker qσ.hom).comap (Ideal.Quotient.mk _) := by
        intro a ha
        have han : a ^ n ∈ (RingHom.ker qσ.hom).comap
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := by
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
          exact Ideal.zero_mem _
        exact Ideal.IsPrime.mem_of_pow_mem inferInstance n han
      exact ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
        (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have hle : RingHom.ker qσ.hom ≤ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk _) := by
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
        Ideal.Quotient.mk_surjective (RingHom.ker qσ.hom), hcomap]
    apply le_bot_iff.mp
    calc RingHom.ker qσ.hom ^ n ≤ ((IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk _)) ^ n :=
          Ideal.pow_right_mono hle n
      _ = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have : Subsingleton ↥(Spec (CommRingCat.of A)) := subsingleton_primeSpectrum_quotient O n
  have hfst : Function.Injective (pullback.fst y (Spec.map φ₀)) :=
    fst_injective_of_section y (Spec.map φ₀) (Spec.map qσ) hσg
  have hιsurj : ∀ z : ↥(pullback y (Spec.map φ₀)), ι (pullback.fst y (Spec.map φ₀) z) = z := by
    intro z
    apply hfst
    rw [← Scheme.Hom.comp_apply, hι₁]
    rfl
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hαU : Set.range α ⊆ (U : Set ↥P) := by
    rintro _ ⟨z, rfl⟩
    rw [← hιsurj z, ← Scheme.Hom.comp_apply, hα, Scheme.Hom.comp_apply]
    have : P₀ (y (pullback.fst y (Spec.map φ₀) z)) = y₀ := by
      rw [show y (pullback.fst y (Spec.map φ₀) z) = IsLocalRing.closedPoint k from
        Subsingleton.elim _ _]
      exact hy₀
    rw [this]; exact hyU
  set R : CommRingCat.{u} := Γ(P, U) with hR
  let αR : pullback y (Spec.map φ₀) ⟶ Spec R :=
    IsOpenImmersion.lift hU.fromSpec α (by rw [hU.range_fromSpec]; exact hαU)
  have hαR : αR ≫ hU.fromSpec = α := IsOpenImmersion.lift_fac _ _ _
  let P₀R : Spec (CommRingCat.of k) ⟶ Spec R :=
    IsOpenImmersion.lift hU.fromSpec P₀ (by
      rw [hU.range_fromSpec]
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k)]
      change P₀.base (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k) ∈ (U : Set ↥P)
      rw [hy₀]; exact hyU)
  have hP₀R : P₀R ≫ hU.fromSpec = P₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective P₀R
  obtain ⟨ψk, hψk⟩ := Spec.map_surjective (hU.fromSpec ≫ p)
  have hψψk : ψk ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hψ, hψk, ← Category.assoc, hP₀R, hP₀]
  have hψsurj : Function.Surjective ψ.hom := fun c => ⟨ψk.hom c, by
    change (ψk ≫ ψ).hom c = c; rw [hψψk]; rfl⟩
  have hια : ι ≫ αR = y ≫ P₀R := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, hαR, hα, Category.assoc, hP₀R]
  set 𝔭 : Ideal R := (hU.primeIdealOf ⟨y₀, hyU⟩).asIdeal with h𝔭
  have h𝔭pt : hU.primeIdealOf ⟨y₀, hyU⟩ = P₀R (show Spec (CommRingCat.of k) from
      IsLocalRing.closedPoint k) := by
    apply hU.fromSpec.injective
    rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hP₀R]
    exact hy₀.symm
  have h𝔭ker : 𝔭 = RingHom.ker ψ.hom := by
    rw [h𝔭, h𝔭pt, ← hψ]
    ext r
    change r ∈ ((Spec.map ψ).base (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint
        k)).asIdeal ↔ _
    rw [Spec.map_base]
    change r ∈ (PrimeSpectrum.comap ψ.hom (show Spec (CommRingCat.of k) from
        IsLocalRing.closedPoint k)).asIdeal ↔ _
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
    change ψ.hom r ∈ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  have h𝔭max : 𝔭.IsMaximal := by
    rw [h𝔭ker]; exact RingHom.ker_isMaximal_of_surjective ψ.hom hψsurj
  let algRO : Algebra R O := (P.presheaf.germ U y₀ hyU).hom.toAlgebra
  have : IsLocalization.AtPrime O 𝔭 := hU.isLocalization_stalk ⟨y₀, hyU⟩
  let qσₐ : A →ₐ[k] k := { qσ.hom with commutes' := fun c => hφq' c }
  have hK : RingHom.ker ι.appTop.hom ^ n = ⊥ :=
    section_kernel_pow_eq_bot n qσₐ hqsurj hkerq y ι hι₁ hι₂
  have hval : ∀ r : R, ι.appTop.hom (αR.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r)) := by
    intro r
    have h1 : αR.appTop ≫ ι.appTop = P₀R.appTop ≫ y.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hια]
    have h2 : (Scheme.ΓSpecIso R).inv ≫ P₀R.appTop = ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        := by
      rw [← hψ, Scheme.ΓSpecIso_inv_naturality]
    have h3 : ∀ s, ι.appTop.hom (αR.appTop.hom s) = y.appTop.hom (P₀R.appTop.hom s) := by
      intro s
      change (αR.appTop ≫ ι.appTop).hom s = (P₀R.appTop ≫ y.appTop).hom s
      rw [h1]
    have h4 : P₀R.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r) := by
      change ((Scheme.ΓSpecIso R).inv ≫ P₀R.appTop).hom r =
        (ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom r
      rw [h2]
    rw [h3, h4]
  have hI : 𝔭 ^ n ≤ RingHom.ker ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
    have h1 : 𝔭 ≤ (RingHom.ker ι.appTop.hom).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
      intro r hr
      rw [h𝔭ker, RingHom.mem_ker] at hr
      have h := hval r
      have h0 : y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r)) = 0 := by
        rw [hr, RingHom.map_zero, RingHom.map_zero]
      exact h.trans h0
    calc 𝔭 ^ n ≤ ((RingHom.ker ι.appTop.hom).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom) ^ n :=
          Ideal.pow_right_mono h1 n
      _ ≤ (RingHom.ker ι.appTop.hom ^ n).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom :=
          Ideal.le_comap_pow _ n
      _ = RingHom.ker ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
          exact congrArg (Ideal.comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom) hK
  let e' : (R ⧸ 𝔭 ^ n) ≃ₐ[R] A := IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔭 O n
  let β : pullback y (Spec.map φ₀) ⟶ Spec (CommRingCat.of A) :=
    αR.liftQuotient (𝔭 ^ n) hI ≫ Spec.map (CommRingCat.ofHom e'.symm.toRingHom)
  refine ⟨β, ?_⟩
  have hring : P.presheaf.germ U y₀ hyU ≫ CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal O ^ n)) ≫ CommRingCat.ofHom e'.symm.toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n)) := by
    ext r
    change e'.symm (Ideal.Quotient.mk _ (algebraMap R O r)) = Ideal.Quotient.mk _ r
    rw [← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk 𝔭 O n r]
    exact e'.symm_apply_apply _
  have hjn' : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal O ^ n))) ≫ Spec.map (P.presheaf.germ U y₀ hyU) ≫ hU.fromSpec := by
    rw [hjn, ← hU.fromSpecStalk_eq_fromSpecStalk hyU]
    rfl
  have hSpec : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n))) =
      Spec.map (CommRingCat.ofHom e'.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          Spec.map (P.presheaf.germ U y₀ hyU) := by
    rw [← hring]
    exact (Spec.map_comp _ _).trans
      ((congrArg (fun z => z ≫ Spec.map (P.presheaf.germ U y₀ hyU))
        (Spec.map_comp
          (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) :
            O ⟶ CommRingCat.of A)
          (CommRingCat.ofHom e'.symm.toRingHom))).trans (Category.assoc _ _ _))
  calc β ≫ jn
      = αR.liftQuotient (𝔭 ^ n) hI ≫ (Spec.map (CommRingCat.ofHom e'.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          Spec.map (P.presheaf.germ U y₀ hyU)) ≫ hU.fromSpec := by
        rw [hjn']; simp only [β, Category.assoc]
    _ = αR.liftQuotient (𝔭 ^ n) hI ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n))) ≫
          hU.fromSpec := by
        rw [← hSpec]
    _ = αR ≫ hU.fromSpec := by rw [← Category.assoc, Scheme.Hom.liftQuotient_comp]
    _ = α := hαR

end Main

end InfinitesimallyConstantH1
end AlgebraicGeometry
end InfinitesimalSections
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AbelianVarieties
namespace NOSProofs
namespace InfinitesimalSections
open Topology
universe u

end InfinitesimalSections
end NOSProofs
end AbelianVarieties
end
end

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.InfinitesimalSections
open Topology
universe u
theorem AlgebraicGeometry.exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
        IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (P.presheaf.stalk
        (P₀.base (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k))) ^ n))) ≫
      P.fromSpecStalk _)
    (g : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
        IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)) ⟶
        Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
          IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y)
    (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
              IsLocalRing.closedPoint k))) ^ n)),
      β ≫ jn = α :=
  AlgebraicGeometry.InfinitesimallyConstantH1.main p P₀ hP₀ n _ rfl jn hjn g hg σ hσ y ι hι₁ hι₂ α
      hα

end

section
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AbelianVarieties
namespace NOSProofs
namespace InfinitesimalSections
open Topology
universe u

end InfinitesimalSections
end NOSProofs
end AbelianVarieties
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace LocalRigidity

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite

universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end LocalRigidity
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace LocalRigidity
universe u
namespace AlgebraicGeometry
namespace InfinitesimalRigidity
end InfinitesimalRigidity
end AlgebraicGeometry
end LocalRigidity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace LocalRigidity
universe u
namespace AlgebraicGeometry
namespace InfinitesimalRigidity

theorem ringHom_ext_of_forall_quotient_pow {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsLocalRing A] (φ ψ : B →+* A)
    (h : ∀ n : ℕ, (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ n)).comp φ =
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ n)).comp ψ) :
    φ = ψ := by
  ext b
  have hmem : φ b - ψ b ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    rw [← Ideal.Quotient.eq, ← RingHom.comp_apply, h n, RingHom.comp_apply]
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top,
    Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

theorem exists_not_mem_and_forall_mul_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    [IsNoetherianRing R] [Algebra R A] (𝔭 : Ideal R) [𝔭.IsPrime] [IsLocalization.AtPrime A 𝔭]
    (I : Ideal R) (hI : ∀ i ∈ I, algebraMap R A i = 0) :
    ∃ m : R, m ∉ 𝔭 ∧ ∀ i ∈ I, m * i = 0 := by
  classical
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹_› I
  have hgen : ∀ g ∈ t, ∃ m : R, m ∉ 𝔭 ∧ m * g = 0 := by
    intro g hg
    have hgI : g ∈ I := ht ▸ Ideal.subset_span hg
    obtain ⟨⟨m, hm⟩, hmg⟩ :=
      (IsLocalization.map_eq_zero_iff 𝔭.primeCompl A g).mp (hI g hgI)
    exact ⟨m, hm, hmg⟩
  choose! mf hmf using hgen
  refine ⟨∏ g ∈ t, mf g, ?_, ?_⟩
  · intro hmem
    obtain ⟨g, hg, hg'⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact (hmf g hg).1 hg'
  · intro i hi
    rw [← ht] at hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hi
    · intro g hg
      obtain ⟨u, hu⟩ : mf g ∣ ∏ g' ∈ t, mf g' := Finset.dvd_prod_of_mem _ hg
      rw [hu, mul_comm (mf g) u, mul_assoc, (hmf g hg).2, mul_zero]
    · exact mul_zero _
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, mul_left_comm, ha, mul_zero]

theorem exists_mem_and_ι_comp_eq {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y)
    (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  classical
  set A : CommRingCat.{u} := X.presheaf.stalk x with hA
  let 𝔪 : Ideal A := IsLocalRing.maximalIdeal A
  let q : ∀ n : ℕ, A ⟶ CommRingCat.of (A ⧸ 𝔪 ^ n) := fun n =>
    CommRingCat.ofHom (Ideal.Quotient.mk (𝔪 ^ n))
  have hq : ∀ n : ℕ, Spec.map (q n) ≫ X.fromSpecStalk x ≫ f =
      Spec.map (q n) ≫ X.fromSpecStalk x ≫ g := h
  have hfg : f x = g x := by
    have : Nontrivial (A ⧸ 𝔪 ^ 1) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        rw [pow_one]; exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (A ⧸ 𝔪 ^ 1))) := inferInstance
    have hp : (Spec.map (q 1)) p = IsLocalRing.closedPoint A := by
      apply PrimeSpectrum.ext
      apply ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
        (PrimeSpectrum.isPrime _).ne_top ?_).symm
      intro a ha
      change a ∈ Ideal.comap (Ideal.Quotient.mk (𝔪 ^ 1)) p.asIdeal
      rw [Ideal.mem_comap]
      have : Ideal.Quotient.mk (𝔪 ^ 1) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact ha)
      rw [this]
      exact zero_mem _
    have key : ∀ (φ : X ⟶ Y), (Spec.map (q 1) ≫ X.fromSpecStalk x ≫ φ) p = φ x := by
      intro φ
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp]
      erw [Scheme.fromSpecStalk_closedPoint]
    rw [← key f, ← key g, hq 1]
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have hV : IsAffineOpen V := hV
  have hxW : x ∈ f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V := ⟨hyV, show g x ∈ V from hfg ▸ hyV⟩
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, hU₀W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V).isOpen
  have hU₀ : IsAffineOpen U₀ := hU₀
  have ef : U₀ ≤ f ⁻¹ᵁ V := fun z hz => (hU₀W hz).1
  have eg : U₀ ≤ g ⁻¹ᵁ V := fun z hz => (hU₀W hz).2
  have hchart : ∀ (φ : X ⟶ Y) (e : U₀ ≤ φ ⁻¹ᵁ V) (n : ℕ),
      Spec.map (q n) ≫ X.fromSpecStalk x ≫ φ =
        Spec.map (φ.appLE V U₀ e ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n) ≫ hV.fromSpec := by
    intro φ e n
    rw [← hU₀.fromSpecStalk_eq_fromSpecStalk hxU₀]
    change Spec.map (q n) ≫ (Spec.map (X.presheaf.germ U₀ x hxU₀) ≫ hU₀.fromSpec) ≫ φ = _
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec φ hV hU₀ e,
      Spec.map_comp_assoc, Spec.map_comp_assoc]
  have hring : ∀ n : ℕ,
      f.appLE V U₀ ef ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n =
        g.appLE V U₀ eg ≫ X.presheaf.germ U₀ x hxU₀ ≫ q n := by
    intro n
    have := hq n
    rw [hchart f ef n, hchart g eg n, cancel_mono] at this
    exact Spec.map_injective this
  have hstalk : (f.appLE V U₀ ef ≫ X.presheaf.germ U₀ x hxU₀).hom =
      (g.appLE V U₀ eg ≫ X.presheaf.germ U₀ x hxU₀).hom := by
    apply ringHom_ext_of_forall_quotient_pow
    intro n
    have := congrArg (fun φ => CommRingCat.Hom.hom φ) (hring n)
    simp only [CommRingCat.hom_comp, RingHom.comp_assoc] at this
    exact this
  have : IsNoetherianRing Γ(X, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  let : Algebra Γ(X, U₀) A :=
    X.presheaf.algebra_section_stalk (⟨x, hxU₀⟩ : U₀)
  have : IsLocalization.AtPrime A (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal :=
    hU₀.isLocalization_stalk ⟨x, hxU₀⟩
  set φ : Γ(Y, V) →+* Γ(X, U₀) := (f.appLE V U₀ ef).hom with hφ
  set ψ : Γ(Y, V) →+* Γ(X, U₀) := (g.appLE V U₀ eg).hom with hψ
  let I : Ideal Γ(X, U₀) := Ideal.span (Set.range fun b => φ b - ψ b)
  have hI : ∀ i ∈ I, algebraMap Γ(X, U₀) A i = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hi
    · rintro _ ⟨b, rfl⟩
      have := congrArg (fun χ => χ b) hstalk
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      change (X.presheaf.germ U₀ x hxU₀).hom (φ b - ψ b) = 0
      rw [map_sub, sub_eq_zero]
      exact this
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, map_mul, ha, mul_zero]
  obtain ⟨m, hm𝔭, hmI⟩ := exists_not_mem_and_forall_mul_eq_zero
    (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal I hI
  have hxm : x ∈ X.basicOpen m := by
    rw [X.mem_basicOpen m x hxU₀]
    exact IsLocalization.map_units A (⟨m, hm𝔭⟩ : (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal.primeCompl)
  refine ⟨X.basicOpen m, hxm, ?_⟩
  have hDle : X.basicOpen m ≤ U₀ := X.basicOpen_le m
  have hres : f.appLE V U₀ ef ≫ X.presheaf.map (homOfLE hDle).op =
      g.appLE V U₀ eg ≫ X.presheaf.map (homOfLE hDle).op := by
    ext b
    change algebraMap Γ(X, U₀) Γ(X, X.basicOpen m) (φ b) =
      algebraMap Γ(X, U₀) Γ(X, X.basicOpen m) (ψ b)
    have : IsLocalization.Away m Γ(X, X.basicOpen m) := hU₀.isLocalization_basicOpen m
    rw [← sub_eq_zero, ← map_sub,
      IsLocalization.map_eq_zero_iff (Submonoid.powers m) Γ(X, X.basicOpen m)]
    exact ⟨⟨m, Submonoid.mem_powers m⟩, hmI _ (Ideal.subset_span ⟨b, rfl⟩)⟩
  have hD : IsAffineOpen (X.basicOpen m) := hU₀.basicOpen m
  have key : ∀ (χ : X ⟶ Y) (e : U₀ ≤ χ ⁻¹ᵁ V),
      (X.basicOpen m).ι ≫ χ =
        hD.isoSpec.hom ≫ Spec.map (χ.appLE V U₀ e ≫ X.presheaf.map (homOfLE hDle).op) ≫
          hV.fromSpec := by
    intro χ e
    rw [Scheme.Hom.appLE_map, IsAffineOpen.SpecMap_appLE_fromSpec χ hV hD (hDle.trans e),
      ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
  rw [key f ef, key g eg, hres]

end InfinitesimalRigidity
end AlgebraicGeometry
end LocalRigidity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace LocalRigidity
universe u

end LocalRigidity
end NOSProofs
end AbelianVarieties
end

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AbelianVarieties.NOSProofs.LocalRigidity.AlgebraicGeometry.InfinitesimalRigidity

namespace AlgebraicGeometry

universe u

theorem exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g :=
  exists_mem_and_ι_comp_eq f g x h

end AlgebraicGeometry
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace GenericFlatness

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology

universe u

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end GenericFlatness
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace GenericFlatness
universe u
noncomputable section
namespace AlgebraicGeometry
namespace GenericFlatnessScheme
end GenericFlatnessScheme
end AlgebraicGeometry
end
end GenericFlatness
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace GenericFlatness
universe u
noncomputable section
namespace AlgebraicGeometry
namespace GenericFlatnessScheme

private theorem sourceLocal_of_ringHomProperty (P : MorphismProperty Scheme.{u})
    (Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance

private theorem flatSourceLocal :
    IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
  sourceLocal_of_ringHomProperty _ RingHom.Flat

private theorem flatRespectsIso :
    MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) := by
  rw [HasRingHomProperty.eq_affineLocally (@Flat : MorphismProperty Scheme.{u})]
  exact affineLocally_respectsIso RingHom.Flat RingHom.Flat.respectsIso

local instance s2li_flatSourceLocal : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
  flatSourceLocal

local instance s2li_flatRespectsIso : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
  flatRespectsIso

open TensorProduct in
theorem exists_ne_zero_flat_away {A B : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    ∃ a : A, a ≠ 0 ∧ Module.Flat A (Localization.Away (algebraMap A B a)) := by
  obtain ⟨a, ha, hflat⟩ :=
    Module.Flat.exists_ne_zero_flat_localization_tensorProduct (A := A) (B := B) (M := B)
  refine ⟨a, ha, ?_⟩
  have : Module.Flat A (Localization.Away (algebraMap A B a) ⊗[B] B) := hflat
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.rid B (Localization (Submonoid.powers (algebraMap A B a)))).restrictScalars
        A).symm

section Transport

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem flat_ι_comp_of_le {W₁ W₂ : X.Opens} (e : W₁ ≤ W₂) (h : Flat (W₂.ι ≫ f)) :
    Flat (W₁.ι ≫ f) := by
  rw [← X.homOfLE_ι e, Category.assoc]; infer_instance

theorem flat_image_ι_comp {Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (W : Y.Opens)
    (h : Flat (W.ι ≫ i ≫ f)) : Flat ((i ''ᵁ W).ι ≫ f) := by
  have e : W.ι ≫ i ≫ f = (i.isoImage W).hom ≫ (i ''ᵁ W).ι ≫ f := by
    rw [← Category.assoc, ← Scheme.Hom.isoImage_hom_ι, Category.assoc]
  rw [e] at h
  exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mp h

theorem flat_preimage_image_ι_comp (W : S.Opens) (U : (W : Scheme.{u}).Opens)
    (h : Flat (((f ∣_ W) ⁻¹ᵁ U).ι ≫ (f ∣_ W))) : Flat ((f ⁻¹ᵁ (W.ι ''ᵁ U)).ι ≫ f) := by
  have h1 : Flat (((f ∣_ W) ⁻¹ᵁ U).ι ≫ (f ∣_ W) ≫ W.ι) := by
    rw [← Category.assoc]; infer_instance
  rw [morphismRestrict_ι] at h1
  have h2 := flat_image_ι_comp f (f ⁻¹ᵁ W).ι ((f ∣_ W) ⁻¹ᵁ U) h1
  rwa [image_morphismRestrict_preimage] at h2

end Transport

section Affine

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem exists_ne_zero_flat_of_isAffine [IsAffine X] [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] :
    ∃ b : Γ(S, ⊤), b ≠ 0 ∧ Flat ((f ⁻¹ᵁ S.basicOpen b).ι ≫ f) := by
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  let φ : Γ(S, ⊤) →+* Γ(X, ⊤) := f.appTop.hom
  have hφ : φ.FiniteType := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := φ.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) := hφ
  obtain ⟨b, hb, hflat⟩ := exists_ne_zero_flat_away (A := Γ(S, ⊤)) (B := Γ(X, ⊤))
  refine ⟨b, hb, ?_⟩
  have hφb : algebraMap Γ(S, ⊤) Γ(X, ⊤) b = φ b := rfl
  rw [hφb] at hflat
  set L : Type u := Localization.Away (φ b) with hL
  have h1 : (algebraMap Γ(S, ⊤) L).Flat := RingHom.flat_algebraMap_iff.mpr hflat
  have h1' : ((algebraMap Γ(X, ⊤) L).comp φ).Flat := by
    have : algebraMap Γ(S, ⊤) L = (algebraMap Γ(X, ⊤) L).comp (algebraMap Γ(S, ⊤) Γ(X, ⊤)) :=
      IsScalarTower.algebraMap_eq _ _ _
    rwa [this] at h1
  have h2 : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L)) ≫ Spec.map f.appTop) := by
    rw [← Spec.map_comp]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr h1'
  have hpre : f ⁻¹ᵁ S.basicOpen b = X.basicOpen (φ b) := Scheme.preimage_basicOpen_top f b
  rw [hpre]
  have hrange : Set.range ((X.basicOpen (φ b)).ι ≫ X.toSpecΓ) =
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) := by
    have e1 : Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) =
        (PrimeSpectrum.basicOpen (φ b) : Set (PrimeSpectrum Γ(X, ⊤))) := by
      rw [← PrimeSpectrum.localization_away_comap_range L (φ b)]
      rfl
    rw [e1, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    have e2 : ((X.basicOpen (φ b) : X.Opens) : Set X) =
        X.toSpecΓ ⁻¹' (PrimeSpectrum.basicOpen (φ b) : Set (PrimeSpectrum Γ(X, ⊤))) := by
      rw [← Scheme.toSpecΓ_preimage_basicOpen]; rfl
    rw [e2]
    exact Set.image_preimage_eq _ X.toSpecΓ.surjective
  let e := IsOpenImmersion.isoOfRangeEq ((X.basicOpen (φ b)).ι ≫ X.toSpecΓ)
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) L))) hrange
  have h3 : Flat ((X.basicOpen (φ b)).ι ≫ f ≫ S.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality, ← Category.assoc,
      ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange, Category.assoc]
    exact inferInstance
  rw [← Category.assoc] at h3
  exact (MorphismProperty.cancel_right_of_respectsIso @Flat _ _).mp h3

end Affine

section Core

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem exists_nonempty_forall_flat [IsAffine S] [IsIntegral S] [IsLocallyNoetherian S]
    [LocallyOfFiniteType f] (t : Finset X.Opens) (ht : ∀ V ∈ t, IsAffineOpen V) :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ ∀ V ∈ t, Flat ((V ⊓ f ⁻¹ᵁ U).ι ≫ f) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ?_, fun V hV => (Finset.notMem_empty V hV).elim⟩
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    exact ⟨s, trivial⟩
  | insert V t hVt ih =>
    obtain ⟨U, hUne, hU⟩ := ih (fun W hW => ht W (Finset.mem_insert_of_mem hW))
    have hV : IsAffineOpen V := ht V (Finset.mem_insert_self V t)
    obtain ⟨s, hs⟩ := hUne
    obtain ⟨_, ⟨_, ⟨b₀, rfl⟩, rfl⟩, hsb, hbU⟩ :=
      (isBasis_basicOpen S).exists_subset_of_mem_open hs U.isOpen
    let V' : X.Opens := V ⊓ f ⁻¹ᵁ S.basicOpen b₀
    have hV'eq : V' = X.basicOpen (f.appLE ⊤ V le_top b₀) := by
      simp only [V', Scheme.Hom.appLE, CommRingCat.comp_apply]
      rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    have hV' : IsAffineOpen V' := hV'eq ▸ hV.basicOpen _
    have : IsAffine (V' : Scheme.{u}) := hV'
    have hD : IsAffineOpen (S.basicOpen b₀) := (isAffineOpen_top S).basicOpen b₀
    have : IsAffine (S.basicOpen b₀ : Scheme.{u}) := hD
    have : Nonempty (S.basicOpen b₀ : Scheme.{u}) := ⟨⟨s, hsb⟩⟩
    have : IsIntegral (S.basicOpen b₀ : Scheme.{u}) :=
      isIntegral_of_isOpenImmersion (S.basicOpen b₀).ι
    let g := f.resLE (S.basicOpen b₀) V' inf_le_right
    obtain ⟨b₁, hb₁, hflat₁⟩ := exists_ne_zero_flat_of_isAffine g
    let U₁ : S.Opens := (S.basicOpen b₀).ι ''ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁
    have hU₁D : U₁ ≤ S.basicOpen b₀ := Scheme.Hom.image_le_opensRange _ _ |>.trans_eq
      (Scheme.Opens.opensRange_ι _)
    have hU₁U : U₁ ≤ U := hU₁D.trans hbU
    refine ⟨U₁, ?_, ?_⟩
    · have hne : ((S.basicOpen b₀ : Scheme.{u}).basicOpen b₁ : Set (S.basicOpen b₀)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro h0
        apply hb₁
        have : (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁ = ⊥ := Opens.ext h0
        exact (basicOpen_eq_bot_iff b₁).mp this
      obtain ⟨y, hy⟩ := hne
      exact ⟨(S.basicOpen b₀).ι y, ⟨y, hy, rfl⟩⟩
    · intro W hW
      rcases Finset.mem_insert.mp hW with rfl | hW'
      · have h1 : Flat ((g ⁻¹ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁).ι ≫ g ≫ (S.basicOpen
            b₀).ι) := by
          rw [← Category.assoc]; infer_instance
        rw [Scheme.Hom.resLE_comp_ι] at h1
        have h2 := flat_image_ι_comp f V'.ι _ h1
        have h3 : V'.ι ''ᵁ (g ⁻¹ᵁ (S.basicOpen b₀ : Scheme.{u}).basicOpen b₁) = W ⊓ f ⁻¹ᵁ U₁ := by
          rw [Scheme.Hom.resLE_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
            Scheme.Opens.opensRange_ι]
          apply le_antisymm
          · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
          · refine le_inf (le_inf inf_le_left ?_) inf_le_right
            exact inf_le_right.trans (Scheme.Hom.preimage_mono f hU₁D)
        rwa [h3] at h2
      · exact flat_ι_comp_of_le f
          (inf_le_inf_left W (Scheme.Hom.preimage_mono f hU₁U)) (hU W hW')

theorem exists_nonempty_flat_of_isAffine_of_isIntegral [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ : ∃ t : Finset X.Opens, (∀ V ∈ t, IsAffineOpen V) ∧ ⨆ V ∈ t, V = ⊤ := by
    obtain ⟨t, -, htfin, hcov⟩ := (isCompact_univ (X := X)).elim_finite_subcover_image
      (b := (Set.univ : Set X.affineOpens)) (c := fun V : X.affineOpens => ((V : X.Opens) : Set X))
      (fun V _ => (V : X.Opens).isOpen)
      (by
        intro x _
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        exact Set.mem_iUnion₂.mpr ⟨⟨V, hV⟩, trivial, hxV⟩)
    refine ⟨htfin.toFinset.image (fun V : X.affineOpens => (V : X.Opens)), ?_, ?_⟩
    · intro V hV
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hV
      exact W.2
    · rw [eq_top_iff]
      rintro x -
      obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
      refine Opens.mem_iSup.mpr ⟨(W : X.Opens), Opens.mem_iSup.mpr ⟨?_, hxW⟩⟩
      exact Finset.mem_image.mpr ⟨W, htfin.mem_toFinset.mpr hW, rfl⟩
  obtain ⟨U, hUne, hU⟩ := exists_nonempty_forall_flat f t ht.1
  refine ⟨U, hUne, ?_⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat)
    (fun V : t => (f ⁻¹ᵁ U).ι ⁻¹ᵁ (V : X.Opens))
  · rw [eq_top_iff]
    rintro x -
    have hx : (f ⁻¹ᵁ U).ι x ∈ (⊤ : X.Opens) := trivial
    rw [← ht.2] at hx
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hVt, hxV⟩ := Opens.mem_iSup.mp hV
    exact Opens.mem_iSup.mpr ⟨⟨V, hVt⟩, hxV⟩
  · rintro ⟨V, hVt⟩
    have h1 := hU V hVt
    have h2 : (f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V) = V ⊓ f ⁻¹ᵁ U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    rw [← h2] at h1
    have e : ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V).ι ≫ (f ⁻¹ᵁ U).ι ≫ f =
        ((f ⁻¹ᵁ U).ι.isoImage _).hom ≫ ((f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ V)).ι ≫ f := by
      rw [← Category.assoc, ← Scheme.Hom.isoImage_hom_ι, Category.assoc]
    rw [e]
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mpr h1

end Core

section Reduced

variable {S : Scheme.{u}}

theorem exists_isAffineOpen_isIntegral [IsReduced S] [IsLocallyNoetherian S] [Nonempty S] :
    ∃ W : S.Opens, IsAffineOpen W ∧ Nonempty (W : Scheme.{u}) ∧ IsIntegral (W : Scheme.{u}) := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hsW₁, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  have : IsAffine (W₁ : Scheme.{u}) := hW₁
  have : IsNoetherian (W₁ : Scheme.{u}) := ⟨⟩
  let s₁ : (W₁ : Scheme.{u}) := ⟨s, hsW₁⟩
  obtain ⟨o, ho, hone, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (irreducibleComponent s₁) (irreducibleComponent_mem_irreducibleComponents s₁)
  have hoirr : IsPreirreducible o :=
    (isIrreducible_irreducibleComponent (x := s₁)).isPreirreducible.open_subset ho hoZ
  have ho' : IsOpen (Scheme.Opens.ι W₁ '' o) := (Scheme.Opens.ι W₁).isOpenEmbedding.isOpenMap o ho
  have hoirr' : IsPreirreducible (Scheme.Opens.ι W₁ '' o) :=
    hoirr.image _ (Scheme.Opens.ι W₁).continuous.continuousOn
  obtain ⟨y, hy⟩ := hone
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWo⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_image_of_mem _ hy) ho'
  refine ⟨W, hW, ⟨⟨_, hyW⟩⟩, ?_⟩
  have : Nonempty (W : Scheme.{u}) := ⟨⟨_, hyW⟩⟩
  have hWirr : IsIrreducible ((W : S.Opens) : Set S) :=
    ⟨⟨_, hyW⟩, hoirr'.open_subset W.isOpen hWo⟩
  have : IrreducibleSpace (W : Scheme.{u}) := Subtype.irreducibleSpace hWirr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Reduced

theorem exists_nonempty_flat {X S : Scheme.{u}} (f : X ⟶ S) [IsReduced S] [IsLocallyNoetherian S]
    [Nonempty S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
  obtain ⟨W, hW, hne, hint⟩ := exists_isAffineOpen_isIntegral (S := S)
  have : IsAffine (W : Scheme.{u}) := hW
  obtain ⟨U, hUne, hU⟩ := exists_nonempty_flat_of_isAffine_of_isIntegral (f ∣_ W)
  refine ⟨W.ι ''ᵁ U, ?_, flat_preimage_image_ι_comp f W U hU⟩
  obtain ⟨y, hy⟩ := hUne
  exact ⟨W.ι y, ⟨y, hy, rfl⟩⟩

end GenericFlatnessScheme
end AlgebraicGeometry
end
end GenericFlatness
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace GenericFlatness
universe u
noncomputable section

end

end GenericFlatness
end NOSProofs
end AbelianVarieties
end

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AbelianVarieties.NOSProofs.GenericFlatness.AlgebraicGeometry.GenericFlatnessScheme

namespace AlgebraicGeometry

universe u

theorem exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType {X S :
    Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsReduced S] [Nonempty S]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) :=
  exists_nonempty_flat f

end AlgebraicGeometry
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace GlobalRigidity

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite

universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end GlobalRigidity
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace GlobalRigidity
universe u
namespace AlgebraicGeometry
namespace InfinitesimalRigidityGlobal
end InfinitesimalRigidityGlobal
end AlgebraicGeometry
end GlobalRigidity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace GlobalRigidity
universe u
namespace AlgebraicGeometry
namespace InfinitesimalRigidityGlobal

theorem eq_of_isSchemeTheoreticallyDominant_comp_eq {W X Y Z : Scheme.{u}} (ι : W ⟶ X)
    [IsSchemeTheoreticallyDominant ι] (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s]
    (hs : f ≫ s = g ≫ s) (hU : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g hs.symm
  let ι' : U' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  have hlift : (equalizer.lift ι' (by ext1; exact hU)).left ≫ (equalizer.ι f' g').left = ι := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have hker : (equalizer.ι f' g').left.ker = ⊥ := by
    have := Scheme.Hom.le_ker_comp (equalizer.lift ι' (by ext1; exact hU)).left
      (equalizer.ι f' g').left
    rw [hlift] at this
    exact le_bot_iff.mp (this.trans (le_of_eq ι.ker_eq_bot))
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have key : (equalizer.ι f' g').left ≫ f = (equalizer.ι f' g').left ≫ g :=
    (congrArg (fun zq => zq.left) (equalizer.condition f' g'))
  exact (cancel_epi ((equalizer.ι f' g').left)).mp key

theorem eq_of_forall_jets_eq {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by
  obtain ⟨U, hxU, hU⟩ :=
    exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
      f g x h
  have : IsSchemeTheoreticallyDominant U.ι := hX U ⟨x, hxU⟩
  exact eq_of_isSchemeTheoreticallyDominant_comp_eq U.ι f g s hs hU

theorem eq_of_forall_jets_eq_of_isIntegral {X Y Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X]
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by
  refine eq_of_forall_jets_eq (fun U hU => ?_) f g s hs x h
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.2.dense hU)
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end InfinitesimalRigidityGlobal
end AlgebraicGeometry
end GlobalRigidity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AbelianVarieties
namespace NOSProofs
namespace GlobalRigidity
universe u

end GlobalRigidity
end NOSProofs
end AbelianVarieties
end

open CategoryTheory
open AbelianVarieties.NOSProofs.GlobalRigidity.AlgebraicGeometry.InfinitesimalRigidityGlobal

namespace AlgebraicGeometry

universe u

theorem eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
    {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g :=
  eq_of_forall_jets_eq hX f g s hs x h

end AlgebraicGeometry
end

end Src_DotTwoQuotientInertiaPort04

section Src_DotTwoTamePort073

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

structure ExponentialValuation (K : Type*) [Field K] where

  toFun : K → WithTop ℝ

  eq_top_iff : ∀ x, toFun x = ⊤ ↔ x = 0

  map_mul : ∀ x y, toFun (x * y) = toFun x + toFun y

  (add_le_min : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x + y))

instance exponentialValuationCoeFun {K : Type*} [Field K] :
    CoeFun (ExponentialValuation K) (fun _ => K → WithTop ℝ) where
  coe v := v.toFun

def TrivialExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 0

def EquivalentExponentialValuations {K : Type*} [Field K]
    (v w : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    w x = (r : WithTop ℝ) ∧ v x = ((s * r : ℝ) : WithTop ℝ)

def AssociatedAbsoluteValue {K : Type*} [Field K]
    (v : ExponentialValuation K) (q : ℝ) (abv : AbsoluteValue K ℝ) : Prop :=
  1 < q ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    v x = (r : WithTop ℝ) ∧ abv x = Real.rpow q (-r)

def exponentialValuationRing {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) ≤ v x}

theorem exponentialValuation_ne_top_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    v x ≠ ⊤ := by
  intro htop
  exact hx ((v.eq_top_iff x).mp htop)

theorem exponentialValuation_exists_real_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    ∃ r : ℝ, v x = (r : WithTop ℝ) := by
  rcases WithTop.ne_top_iff_exists.mp
      (exponentialValuation_ne_top_of_ne_zero v hx) with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

@[simp]
theorem exponentialValuation_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (one_ne_zero : (1 : K) ≠ 0)
  have hmul := v.map_mul (1 : K) (1 : K)
  rw [one_mul, hr] at hmul
  have hmul_real : r = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  exact hr.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hr0)

@[simp]
theorem exponentialValuation_neg_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (-1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v
      (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
  have hmul := v.map_mul (-1 : K) (-1 : K)
  have hsq : (-1 : K) * (-1 : K) = 1 := by ring
  rw [hsq, exponentialValuation_one v, hr] at hmul
  have hmul_real : (0 : ℝ) = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  exact hr.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hr0)

@[simp]
theorem exponentialValuation_neg {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    v (-x) = v x := by
  rw [← neg_one_mul, v.map_mul, exponentialValuation_neg_one, zero_add]

theorem exponentialValuation_ne_zero_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    x ≠ 0 := by
  intro hzero
  have htop : v x = ⊤ := (v.eq_top_iff x).mpr hzero
  rw [hx] at htop
  exact WithTop.coe_ne_top htop

theorem exponentialValuation_inv_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    v x⁻¹ = 0 := by
  have hx0 : x ≠ 0 := exponentialValuation_ne_zero_of_value_eq_zero v hx
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx0, exponentialValuation_one v, hx] at hmul
  simpa using hmul.symm

theorem exponentialValuation_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) {r : ℝ}
    (hval : v x = (r : WithTop ℝ)) :
    v x⁻¹ = ((-r : ℝ) : WithTop ℝ) := by
  obtain ⟨s, hs⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (inv_ne_zero hx)
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, exponentialValuation_one v, hval, hs] at hmul
  have hmul_real : (0 : ℝ) = r + s :=
    WithTop.coe_eq_coe.mp (by simpa only [WithTop.coe_add, WithTop.coe_zero] using hmul)
  have hs_eq : s = -r := by
    linarith
  rw [hs, hs_eq]

def exponentialValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) : Subring K where
  carrier := exponentialValuationRing v; add_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x + y)
    exact (le_min hx hy).trans (v.add_le_min x y)
  zero_mem' := by
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    exact le_top
  one_mem' := by
    change (0 : WithTop ℝ) ≤ v (1 : K)
    rw [exponentialValuation_one]
  neg_mem' := by
    intro x hx
    change (0 : WithTop ℝ) ≤ v x at hx
    change (0 : WithTop ℝ) ≤ v (-x)
    simpa using hx
  mul_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x * y)
    rw [v.map_mul]
    exact add_nonneg hx hy

theorem mem_exponentialValuationSubring_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ↔ (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

theorem exponentialValuationRing_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationRing v ∨ x⁻¹ ∈ exponentialValuationRing v := by
  by_cases hx : x = 0
  · left
    subst x
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    exact le_top
  · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx
    by_cases hr_nonneg : 0 ≤ r
    · left
      change (0 : WithTop ℝ) ≤ v x
      rw [hr]
      exact WithTop.coe_le_coe.mpr hr_nonneg
    · right
      have hneg_nonneg : 0 ≤ -r := by
        linarith
      change (0 : WithTop ℝ) ≤ v x⁻¹
      rw [exponentialValuation_inv_value v hx hr]
      exact WithTop.coe_le_coe.mpr hneg_nonneg

theorem exponentialValuationSubring_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ∨
      x⁻¹ ∈ exponentialValuationSubring v := by
  simpa [exponentialValuationSubring] using
    exponentialValuationRing_mem_or_inv_mem v x

def exponentialValuationSubringAsValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K) :
    ValuationSubring K :=
  ValuationSubring.ofSubring (exponentialValuationSubring v)
    (exponentialValuationSubring_mem_or_inv_mem v)

theorem mem_exponentialValuationSubringAsValuationSubring_iff
    {K : Type*} [Field K] (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubringAsValuationSubring v ↔
      (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

def exponentialUnitSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | v x = 0}

def exponentialMaxIdealSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) < v x}

theorem equivalentExponentialValuations_value_nonneg_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) ≤ v x ↔ (0 : WithTop ℝ) ≤ w x := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    rw [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_nonneg
      have hsr_nonneg : 0 ≤ s * r := by
        have hwt :
            ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) := by
          simpa only [hv, WithTop.coe_zero] using hv_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hr_nonneg : 0 ≤ r :=
        nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hsr_nonneg) hs_pos
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hr_nonneg
      simpa only [hw, WithTop.coe_zero] using hwt
    · intro hw_nonneg
      have hr_nonneg : 0 ≤ r := by
        have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
          simpa only [hw, WithTop.coe_zero] using hw_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hsr_nonneg : 0 ≤ s * r :=
        mul_nonneg (le_of_lt hs_pos) hr_nonneg
      have hwt :
          ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hsr_nonneg
      simpa only [hv, WithTop.coe_zero] using hwt

theorem equivalentExponentialValuations_value_eq_zero_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    v x = 0 ↔ w x = 0 := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    rw [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_zero
      have hsr_zero : s * r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa only [hv, WithTop.coe_zero] using hv_zero)
      have hr_zero : r = 0 :=
        (mul_eq_zero.mp hsr_zero).resolve_left hs_pos.ne'
      exact hw.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hr_zero)
    · intro hw_zero
      have hr_zero : r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa only [hw, WithTop.coe_zero] using hw_zero)
      exact hv.trans (congrArg (fun r : ℝ => (r : WithTop ℝ))
        (by rw [hr_zero, mul_zero]))

theorem equivalentExponentialValuations_value_pos_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) < v x ↔ (0 : WithTop ℝ) < w x := by
  constructor
  · intro hv_pos
    have hw_nonneg :
        (0 : WithTop ℝ) ≤ w x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mp
        (le_of_lt hv_pos)
    have hw_ne_zero : w x ≠ 0 := by
      intro hw_zero
      have hv_zero :
          v x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mpr
          hw_zero
      exact (ne_of_gt hv_pos) hv_zero
    exact lt_of_le_of_ne hw_nonneg (Ne.symm hw_ne_zero)
  · intro hw_pos
    have hv_nonneg :
        (0 : WithTop ℝ) ≤ v x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mpr
        (le_of_lt hw_pos)
    have hv_ne_zero : v x ≠ 0 := by
      intro hv_zero
      have hw_zero :
          w x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mp
          hv_zero
      exact (ne_of_gt hw_pos) hw_zero
    exact lt_of_le_of_ne hv_nonneg (Ne.symm hv_ne_zero)

theorem equivalentExponentialValuations_ring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationRing v = exponentialValuationRing w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_subring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubring v = exponentialValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_valuationSubring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubringAsValuationSubring v =
      exponentialValuationSubringAsValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_unitSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialUnitSet v = exponentialUnitSet w := by
  ext x
  exact equivalentExponentialValuations_value_eq_zero_iff hequiv x

theorem equivalentExponentialValuations_maxIdealSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialMaxIdealSet v = exponentialMaxIdealSet w := by
  ext x
  exact equivalentExponentialValuations_value_pos_iff hequiv x

theorem associatedAbsoluteValue_le_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x ≤ 1 ↔ (0 : WithTop ℝ) ≤ v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_le_one : ¬ q ≤ 1 := not_le.mpr hq
  constructor
  · intro habv_le
    have hpow : q ^ (-r) ≤ 1 := by
      simpa [habv] using habv_le
    have hneg_nonpos : -r ≤ 0 := by
      rcases (Real.rpow_le_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_le_one hcase.1).elim
    have hr_nonneg : 0 ≤ r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr hr_nonneg
    simpa [hval] using hwt
  · intro hval_nonneg
    have hr_nonneg : 0 ≤ r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        simpa [hval] using hval_nonneg
      exact WithTop.coe_le_coe.mp hwt
    have hneg_nonpos : -r ≤ 0 := by linarith
    have hpow : q ^ (-r) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hq) hneg_nonpos
    simpa [habv] using hpow

theorem associatedAbsoluteValue_lt_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x < 1 ↔ (0 : WithTop ℝ) < v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_lt_one : ¬ q < 1 := not_lt.mpr (le_of_lt hq)
  constructor
  · intro habv_lt
    have hpow : q ^ (-r) < 1 := by
      simpa [habv] using habv_lt
    have hneg_neg : -r < 0 := by
      rcases (Real.rpow_lt_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_lt_one hcase.1).elim
    have hr_pos : 0 < r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr hr_pos
    simpa [hval] using hwt
  · intro hval_pos
    have hr_pos : 0 < r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) := by
        simpa [hval] using hval_pos
      exact WithTop.coe_lt_coe.mp hwt
    have hneg_neg : -r < 0 := by linarith
    have hpow : q ^ (-r) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq hneg_neg
    simpa [habv] using hpow

theorem associatedAbsoluteValue_eq_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x = 1 ↔ v x = 0 := by
  constructor
  · intro habv_one
    have hle : (0 : WithTop ℝ) ≤ v x :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mp
        (le_of_eq habv_one)
    have hnlt : ¬ (0 : WithTop ℝ) < v x := by
      intro hvpos
      have habv_lt :
          abv x < 1 :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mpr hvpos
      exact (not_lt_of_ge (le_of_eq habv_one.symm)) habv_lt
    exact le_antisymm (le_of_not_gt hnlt) hle
  · intro hvzero
    have hle : abv x ≤ 1 :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mpr
        hvzero.symm.le
    have hnlt : ¬ abv x < 1 := by
      intro habv_lt
      have hvpos :
          (0 : WithTop ℝ) < v x :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mp habv_lt
      exact (not_lt_of_ge hvzero.le) hvpos
    exact le_antisymm hle (le_of_not_gt hnlt)

theorem associatedAbsoluteValue_ring_eq_closed_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialValuationRing v = {x : K | abv x ≤ 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    change (0 : WithTop ℝ) ≤ v 0 ↔ abv 0 ≤ 1
    rw [(v.eq_top_iff 0).mpr rfl, abv.map_zero]
    exact iff_of_true le_top zero_le_one
  · exact (associatedAbsoluteValue_le_one_iff
      (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem associatedAbsoluteValue_unitSet_eq_unit_sphere
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialUnitSet v = {x : K | abv x = 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    change v 0 = 0 ↔ abv 0 = 1
    rw [(v.eq_top_iff 0).mpr rfl, abv.map_zero]
    exact iff_of_false WithTop.top_ne_coe zero_ne_one
  · exact (associatedAbsoluteValue_eq_one_iff
      (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem associatedAbsoluteValue_maxIdealSet_eq_open_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialMaxIdealSet v = {x : K | abv x < 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    change (0 : WithTop ℝ) < v 0 ↔ abv 0 < 1
    rw [(v.eq_top_iff 0).mpr rfl, abv.map_zero]
    exact iff_of_true (WithTop.coe_lt_top 0) zero_lt_one
  · exact (associatedAbsoluteValue_lt_one_iff
      (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem exponentialUnitSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialUnitSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) ≤ v x
  rw [hx]

theorem exponentialMaxIdealSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdealSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) < v x at hx
  change (0 : WithTop ℝ) ≤ v x
  exact le_of_lt hx

def exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) : Ideal (exponentialValuationSubring v) where
  carrier := {x | (0 : WithTop ℝ) < v (x : K)}; add_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) < v ((x + y : exponentialValuationSubring v) : K)
    have hmin : (0 : WithTop ℝ) < min (v (x : K)) (v (y : K)) :=
      lt_min hx hy
    exact lt_of_lt_of_le hmin (by simpa using v.add_le_min (x : K) (y : K))
  zero_mem' := by
    change (0 : WithTop ℝ) < v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    exact WithTop.coe_lt_top (0 : ℝ)
  smul_mem' := by
    intro a x hx
    change (0 : WithTop ℝ) < v ((a : K) * (x : K))
    have ha : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    rw [v.map_mul]
    have hx_le : v (x : K) ≤ v (a : K) + v (x : K) := by
      simpa [zero_add] using
        (add_le_add ha (le_rfl : v (x : K) ≤ v (x : K)))
    exact lt_of_lt_of_le hx hx_le

theorem mem_exponentialMaxIdeal_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∈ exponentialMaxIdeal v ↔ (0 : WithTop ℝ) < v (x : K) :=
  Iff.rfl

theorem one_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (1 : exponentialValuationSubring v) ∉ exponentialMaxIdeal v := by
  change ¬ (0 : WithTop ℝ) < v (1 : K)
  rw [exponentialValuation_one]
  exact lt_irrefl _

theorem not_mem_exponentialMaxIdeal_iff_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∉ exponentialMaxIdeal v ↔ v (x : K) = 0 := by
  constructor
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K) at hx
    exact le_antisymm (le_of_not_gt hx) x.property
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K)
    exact not_lt_of_ge hx.le

theorem isUnit_of_exponentialValuation_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : v (x : K) = 0) :
    IsUnit x := by
  rw [Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)]
  constructor
  · exact exponentialValuation_ne_zero_of_value_eq_zero v hx
  · change (0 : WithTop ℝ) ≤ v ((x : K)⁻¹)
    rw [exponentialValuation_inv_of_value_eq_zero v hx]

theorem exponentialValuation_eq_zero_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    v (x : K) = 0 := by
  have hx_inv :=
    (Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)).mp hx
  have hx_nonneg : (0 : WithTop ℝ) ≤ v (x : K) := x.property
  have hinv_nonneg : (0 : WithTop ℝ) ≤ v ((x : K)⁻¹) := hx_inv.2
  have hmul := v.map_mul (x : K) ((x : K)⁻¹)
  rw [mul_inv_cancel₀ hx_inv.1, exponentialValuation_one v] at hmul
  have hx_le_zero : v (x : K) ≤ 0 := by
    calc
      v (x : K) ≤ v (x : K) + v ((x : K)⁻¹) :=
        le_add_of_nonneg_right hinv_nonneg
      _ = 0 := hmul.symm
  exact le_antisymm hx_le_zero hx_nonneg

theorem isUnit_of_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : x ∉ exponentialMaxIdeal v) :
    IsUnit x :=
  isUnit_of_exponentialValuation_eq_zero v
    ((not_mem_exponentialMaxIdeal_iff_value_eq_zero v x).mp hx)

theorem not_mem_exponentialMaxIdeal_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    x ∉ exponentialMaxIdeal v := by
  have hzero : v (x : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hx
  change ¬ (0 : WithTop ℝ) < v (x : K)
  exact not_lt_of_ge hzero.le

theorem isUnit_iff_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    IsUnit x ↔ x ∉ exponentialMaxIdeal v := by
  constructor
  · exact not_mem_exponentialMaxIdeal_of_isUnit v
  · exact isUnit_of_not_mem_exponentialMaxIdeal v

theorem associatedAbsoluteValue_isUnit_iff_eq_one
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv)
    (x : exponentialValuationSubring v) :
    IsUnit x ↔ abv (x : K) = 1 := by
  constructor
  · intro hx
    have hvzero : v (x : K) = 0 :=
      exponentialValuation_eq_zero_of_isUnit v hx
    have hx0 : (x : K) ≠ 0 :=
      exponentialValuation_ne_zero_of_value_eq_zero v hvzero
    exact
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mpr hvzero
  · intro habv_one
    have hx0 : (x : K) ≠ 0 := by
      intro hx_zero
      have hzero : abv (x : K) = 0 := by
        rw [hx_zero, map_zero]
      rw [hzero] at habv_one
      norm_num at habv_one
    have hvzero : v (x : K) = 0 :=
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mp habv_one
    exact isUnit_of_exponentialValuation_eq_zero v hvzero

theorem exponentialMaxIdeal_isMaximal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (exponentialMaxIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · exact one_not_mem_exponentialMaxIdeal v
  · intro J x hIJ hx_not_mem hxJ
    exact (Ideal.eq_top_iff_one J).mp
      (J.eq_top_of_isUnit_mem hxJ
        ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem))

instance exponentialValuationSubringIsLocalRing {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    IsLocalRing (exponentialValuationSubring v) :=
  IsLocalRing.of_nonunits_add fun x y hx hy => by
    have hx_mem : x ∈ exponentialMaxIdeal v := by
      by_contra hx_not_mem
      exact hx ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem)
    have hy_mem : y ∈ exponentialMaxIdeal v := by
      by_contra hy_not_mem
      exact hy ((isUnit_iff_not_mem_exponentialMaxIdeal v y).mpr hy_not_mem)
    have hxy_mem : x + y ∈ exponentialMaxIdeal v :=
      (exponentialMaxIdeal v).add_mem hx_mem hy_mem
    exact fun hxy_unit =>
      (not_mem_exponentialMaxIdeal_of_isUnit v hxy_unit) hxy_mem

theorem exponentialMaxIdeal_eq_maximalIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdeal v =
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
  IsLocalRing.eq_maximalIdeal (exponentialMaxIdeal_isMaximal v)

def DiscreteExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = (((m : ℝ) * s : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (s : WithTop ℝ)

def NormalizedExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  DiscreteExponentialValuation v ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = ((m : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (1 : WithTop ℝ)

def PrimeElementFor {K : Type*} [Field K]
    (v : ExponentialValuation K) (π : K) : Prop :=
  π ≠ 0 ∧ v π = (1 : WithTop ℝ)

theorem primeElementFor_of_value_eq_one {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : v π = (1 : WithTop ℝ)) :
    PrimeElementFor v π := by
  constructor
  · intro hzero
    have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
    rw [hπ] at htop
    exact WithTop.coe_ne_top htop
  · exact hπ

theorem normalizedExponentialValuation_exists_primeElement
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) :
    ∃ π : K, PrimeElementFor v π := by
  rcases hv.2.2 with ⟨π, hπ⟩
  exact ⟨π, primeElementFor_of_value_eq_one v hπ⟩

def primeElementInValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ.2]
    change ((0 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr zero_le_one⟩

theorem primeElement_mem_exponentialMaxIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈ exponentialMaxIdeal v := by
  change (0 : WithTop ℝ) < v π
  rw [hπ.2]
  change ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ)
  exact WithTop.coe_lt_coe.mpr zero_lt_one

theorem primeElement_mem_maximalIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact primeElement_mem_exponentialMaxIdeal v hπ

theorem primeElementInValuationSubring_ne_zero
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ≠ 0 := by
  intro hzero
  exact hπ.1 (by
    simpa [primeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hzero)

theorem primeElementInValuationSubring_not_isUnit
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    ¬ IsUnit (primeElementInValuationSubring v hπ) := by
  intro hunit
  exact
    (not_mem_exponentialMaxIdeal_of_isUnit v hunit)
      (primeElement_mem_exponentialMaxIdeal v hπ)

theorem primeElementFor_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
  exact exponentialValuation_inv_value v hπ.1 hπ.2

theorem primeElementFor_pow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v (π ^ n) = ((n : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp only [pow_zero, exponentialValuation_one, Nat.cast_zero, WithTop.coe_zero]
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ.2]
      norm_num [Nat.cast_succ, WithTop.coe_add]

theorem primeElementFor_pow_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    π ^ n ≠ 0 :=
  pow_ne_zero n hπ.1

theorem primeElementFor_zpow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (m : ℤ) :
    v (π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  cases m with
  | ofNat n =>
      simpa [zpow_natCast] using primeElementFor_pow_value v hπ n
  | negSucc n =>
      have hpow_ne : π ^ (n + 1) ≠ 0 :=
        pow_ne_zero (n + 1) hπ.1
      have hpow_val :
          v (π ^ (n + 1)) = (((n + 1 : ℕ) : ℝ) : WithTop ℝ) :=
        primeElementFor_pow_value v hπ (n + 1)
      have hinv :
          v ((π ^ (n + 1))⁻¹) =
            ((-(((n + 1 : ℕ) : ℝ)) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      simpa [zpow_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using hinv

theorem primeElementFor_unit_mul_zpow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    (u : exponentialValuationSubring v) (hu : IsUnit u) (m : ℤ) :
    v ((u : K) * π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  have hu_val : v (u : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hu
  rw [v.map_mul, hu_val, primeElementFor_zpow_value v hπ m, zero_add]

theorem normalizedExponentialValuation_exists_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m := by
  rcases hv.2.1 x hx with ⟨m, hm⟩
  have hπm_ne : π ^ m ≠ 0 :=
    zpow_ne_zero m hπ.1
  have hπm_val : v (π ^ m) = ((m : ℝ) : WithTop ℝ) :=
    primeElementFor_zpow_value v hπ m
  have hπm_inv_val :
      v ((π ^ m)⁻¹) = ((-(m : ℝ) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hπm_ne hπm_val
  let uK : K := x * (π ^ m)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hm, hπm_inv_val]
    norm_num [WithTop.coe_add]
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_val_sub : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  refine ⟨m, u, isUnit_of_exponentialValuation_eq_zero v hu_val_sub, ?_⟩
  change x = (x * (π ^ m)⁻¹) * π ^ m
  rw [mul_assoc, inv_mul_cancel₀ hπm_ne, mul_one]

theorem primeElementFor_unit_mul_zpow_unit_unique
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π) {m : ℤ}
    {u t : exponentialValuationSubring v}
    (h : (u : K) * π ^ m = (t : K) * π ^ m) :
    u = t := by
  apply Subtype.ext
  exact mul_right_cancel₀ (zpow_ne_zero m hπ.1) h

theorem primeElementFor_unit_mul_zpow_exponent_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n := by
  have hmval := primeElementFor_unit_mul_zpow_value v hπ u hu m
  have hnval := primeElementFor_unit_mul_zpow_value v hπ t ht n
  have hcoe : ((m : ℝ) : WithTop ℝ) = ((n : ℝ) : WithTop ℝ) := by
    rw [← hmval, h, hnval]
  have hreal : (m : ℝ) = (n : ℝ) :=
    WithTop.coe_eq_coe.mp hcoe
  exact Int.cast_inj.mp hreal

theorem primeElementFor_unit_mul_zpow_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n ∧ u = t := by
  have hmn : m = n :=
    primeElementFor_unit_mul_zpow_exponent_unique v hπ hu ht h
  have hunit : u = t := by
    apply primeElementFor_unit_mul_zpow_unit_unique hπ
    simpa [hmn] using h
  exact ⟨hmn, hunit⟩

theorem normalizedExponentialValuation_exists_unique_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m ∧
        ∀ n : ℤ, ∀ t : exponentialValuationSubring v,
          IsUnit t → x = (t : K) * π ^ n → n = m ∧ t = u := by
  rcases normalizedExponentialValuation_exists_unit_mul_zpow hv hπ hx with
    ⟨m, u, hu, hrep⟩
  refine ⟨m, u, hu, hrep, ?_⟩
  intro n t ht ht_rep
  have htu : (t : K) * π ^ n = (u : K) * π ^ m := by
    rw [← ht_rep, hrep]
  have huniq :=
    primeElementFor_unit_mul_zpow_unique v hπ ht hu htu
  exact huniq

theorem primeElementInValuationSubring_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v ((primeElementInValuationSubring v hπ : exponentialValuationSubring v) ^ n : K) =
      ((n : ℝ) : WithTop ℝ) := by
  change v (π ^ n) = ((n : ℝ) : WithTop ℝ)
  exact primeElementFor_pow_value v hπ n

theorem exponentialMaxIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialMaxIdeal v =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  apply le_antisymm
  · intro x hx
    change (0 : WithTop ℝ) < v (x : K) at hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact
        Ideal.zero_mem
          (Ideal.span
            ({primeElementInValuationSubring v hπ} :
              Set (exponentialValuationSubring v)))
    · rcases hv.2.1 (x : K) hx0 with ⟨m, hm⟩
      have hxpos_real : (0 : ℝ) < (m : ℝ) := by
        have hxpos_wt :
            ((0 : ℝ) : WithTop ℝ) < ((m : ℝ) : WithTop ℝ) := by
          simpa [hm] using hx
        exact WithTop.coe_lt_coe.mp hxpos_wt
      have hm_pos : (0 : ℤ) < m := by
        exact Int.cast_pos.mp hxpos_real
      have hm_ge_one : (1 : ℤ) ≤ m := by
        omega
      have hm_sub_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm_ge_one
        linarith
      have hπinv : v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) :=
        primeElementFor_inv_value v hπ
      have hy_val :
          v ((x : K) * π⁻¹) = (((m : ℝ) - 1 : ℝ) : WithTop ℝ) := by
        rw [v.map_mul, hm, hπinv]
        rw [← WithTop.coe_add, sub_eq_add_neg]
      have hy_mem : (x : K) * π⁻¹ ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v ((x : K) * π⁻¹)
        rw [hy_val]
        change ((0 : ℝ) : WithTop ℝ) ≤ (((m : ℝ) - 1 : ℝ) : WithTop ℝ)
        exact WithTop.coe_le_coe.mpr hm_sub_nonneg
      let y : exponentialValuationSubring v := ⟨(x : K) * π⁻¹, hy_mem⟩
      refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
      apply Subtype.ext
      change ((x : K) * π⁻¹) * π = (x : K)
      rw [mul_assoc, inv_mul_cancel₀ hπ.1, mul_one]
  · exact
      (Ideal.span_singleton_le_iff_mem
        (I := exponentialMaxIdeal v)
        (x := primeElementInValuationSubring v hπ)).mpr
        (primeElement_mem_exponentialMaxIdeal v hπ)

theorem maximalIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsLocalRing.maximalIdeal (exponentialValuationSubring v) =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ

theorem span_primeElement_isMaximal_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsMaximal := by
  rw [← maximalIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact IsLocalRing.maximalIdeal.isMaximal (exponentialValuationSubring v)

theorem span_primeElement_isPrime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsPrime :=
  Ideal.IsMaximal.isPrime
    (span_primeElement_isMaximal_of_normalized hv hπ)

theorem primeElementInValuationSubring_prime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Prime (primeElementInValuationSubring v hπ) :=
  (Ideal.span_singleton_prime
    (primeElementInValuationSubring_ne_zero v hπ)).mp
    (span_primeElement_isPrime_of_normalized hv hπ)

theorem primeElementInValuationSubring_irreducible_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Irreducible (primeElementInValuationSubring v hπ) :=
  (primeElementInValuationSubring_prime_of_normalized hv hπ).irreducible

theorem exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialMaxIdeal v) ^ n =
      Ideal.span
        ({(primeElementInValuationSubring v hπ) ^ n} :
          Set (exponentialValuationSubring v)) := by
  rw [exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact Ideal.span_singleton_pow (primeElementInValuationSubring v hπ) n

def uniformizerPowerIdeal {O : Type*} [CommRing O] (π : O) (n : ℕ) : Ideal O :=
  Ideal.span ({π ^ n} : Set O)

theorem uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal πR n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  constructor
  · intro hx
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hx
    rcases hx with ⟨a, ha⟩
    have hcast : (x : K) = (a : K) * π ^ n := by
      have hcast0 :=
        congrArg (fun y : exponentialValuationSubring v => (y : K)) ha.symm
      simpa [hπR] using hcast0
    have ha_nonneg : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    have hpow_val :
        v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
      hpow n
    have hx_val :
        v (x : K) = v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      rw [hcast, v.map_mul, hpow_val]
    calc
      (((n : ℝ) * s : ℝ) : WithTop ℝ) =
          0 + (((n : ℝ) * s : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) := add_le_add ha_nonneg le_rfl
      _ = v (x : K) := hx_val.symm
  · intro hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact Ideal.zero_mem (uniformizerPowerIdeal πR n)
    · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx0
      have hn_le_r : (n : ℝ) * s ≤ r := by
        have hle :
            ((((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ)) := by
          simpa [hr] using hx
        exact WithTop.coe_le_coe.mp hle
      have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
      have hpow_val :
          v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
        hpow n
      have hinv_val :
          v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      let aK : K := (x : K) * (π ^ n)⁻¹
      have ha_val :
          v aK = (((r - (n : ℝ) * s) : ℝ) : WithTop ℝ) := by
        dsimp [aK]
        rw [v.map_mul, hr, hinv_val]
        exact (WithTop.coe_add r (-((n : ℝ) * s))).symm.trans
          (congrArg (fun t : ℝ => (t : WithTop ℝ))
            (sub_eq_add_neg r ((n : ℝ) * s)).symm)
      have ha_mem : aK ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v aK
        rw [ha_val]
        exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hn_le_r)
      let a : exponentialValuationSubring v := ⟨aK, ha_mem⟩
      rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
      refine ⟨a, ?_⟩
      apply Subtype.ext
      change ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n = (x : K)
      rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]

theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal πR n ≤ I := by
  have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hpow_val :
      v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
    hpow n
  have hinv_val :
      v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hpow_ne hpow_val
  let uK : K := (x : K) * (π ^ n)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hxval, hinv_val]
    change ((((n : ℝ) * s + -((n : ℝ) * s) : ℝ) : WithTop ℝ) = 0)
    rw [add_neg_cancel, WithTop.coe_zero]
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_subval : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  have hu_unit : IsUnit u :=
    isUnit_of_exponentialValuation_eq_zero v hu_subval
  have hx_repr : x = u * πR ^ n := by
    apply Subtype.ext
    change (x : K) = ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n
    rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
  rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem]
  rcases hu_unit with ⟨uUnit, huUnit⟩
  have hxI' : u * πR ^ n ∈ I := by
    simpa [hx_repr] using hxI
  have hmem :
      ((uUnit⁻¹ : (exponentialValuationSubring v)ˣ) :
          exponentialValuationSubring v) *
        (u * πR ^ n) ∈ I :=
    I.mul_mem_left _ hxI'
  simpa [← huUnit, mul_assoc] using hmem

theorem ideal_exists_min_value_of_nat_indexed_values
    {O α : Type*} [CommRing O] [Preorder α]
    (value : O → α) (weight : ℕ → α) (hweight : Monotone weight)
    (hvalue : ∀ x : O, x ≠ 0 → ∃ n : ℕ, value x = weight n)
    (I : Ideal O) (hI : I ≠ ⊥) :
    ∃ n : ℕ, ∃ x : O,
      x ∈ I ∧ x ≠ 0 ∧ value x = weight n ∧
        ∀ y : O, y ∈ I → y ≠ 0 → weight n ≤ value y := by
  classical
  have hnonzero : ∃ x : O, x ∈ I ∧ x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P : ℕ → Prop := fun n => ∃ x : O, x ∈ I ∧ x ≠ 0 ∧ value x = weight n
  have hP : ∃ n : ℕ, P n := by
    rcases hnonzero with ⟨x, hxI, hx0⟩
    rcases hvalue x hx0 with ⟨n, hn⟩
    exact ⟨n, x, hxI, hx0, hn⟩
  let n : ℕ := Nat.find hP
  rcases Nat.find_spec hP with ⟨x, hxI, hx0, hxval⟩
  refine ⟨n, x, hxI, hx0, hxval, ?_⟩
  intro y hyI hy0
  rcases hvalue y hy0 with ⟨m, hm⟩
  have hnm : n ≤ m := Nat.find_min' hP ⟨y, hyI, hy0, hm⟩
  exact (hweight hnm).trans_eq hm.symm

theorem uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ↔
      ((n : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  simpa [mul_one] using
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      n x

theorem exists_nat_index_of_nonneg_int_multiple
    {a : WithTop ℝ} {s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h : ∃ m : ℤ, a = (((m : ℝ) * s : ℝ) : WithTop ℝ)) :
    ∃ n : ℕ, a = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  rcases h with ⟨m, rfl⟩
  cases m with
  | ofNat n => exact ⟨n, by rw [Int.ofNat_eq_natCast, Int.cast_natCast]⟩
  | negSucc n =>
      have hmneg : ((Int.negSucc n : ℤ) : ℝ) < 0 := by
        have hcast :
            ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
          norm_num [Int.cast_negSucc]
        rw [hcast]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact False.elim <| (not_lt_of_ge (WithTop.coe_le_coe.mp ha))
        (mul_neg_of_neg_of_pos hmneg hs)

theorem normalizedExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v)
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
  have hindexed :
      ∃ m : ℤ, v (x : K) = (((m : ℝ) * 1 : ℝ) : WithTop ℝ) := by
    rcases hv.2.1 (x : K) hx with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  rcases exists_nat_index_of_nonneg_int_multiple x.property zero_lt_one hindexed with
    ⟨n, hn⟩
  exact ⟨n, by simpa using hn⟩

theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π)
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = ((n : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ≤ I := by
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      hxI (by simpa [mul_one] using hxval)

theorem nonzero_ideal_eq_uniformizerPowerIdeal
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π)
    (I : Ideal (exponentialValuationSubring v)) (hI : I ≠ ⊥) :
    ∃ n : ℕ,
      I = uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n := by
  have hvalue :
      ∀ x : exponentialValuationSubring v, x ≠ 0 →
        ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
    intro x hx
    apply normalizedExponentialValuation_subring_exists_nat_value hv
    intro hxK
    exact hx (Subtype.ext hxK)
  rcases ideal_exists_min_value_of_nat_indexed_values
      (value := fun x : exponentialValuationSubring v => v (x : K))
      (weight := fun n : ℕ => ((n : ℝ) : WithTop ℝ))
      (fun _ _ hnm => WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hnm))
      hvalue I hI with
    ⟨n, x, hxI, _hx0, hxval, hmin⟩
  refine ⟨n, le_antisymm ?_ ?_⟩
  · intro y hyI
    rw [uniformizerPowerIdeal_mem_iff_value_ge v hπ n y]
    by_cases hyK0 : (y : K) = 0
    · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
      rw [hyval_top]
      exact le_top
    · have hy0 : y ≠ 0 := by
        intro hy0
        exact hyK0 (by
          simpa using
            congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
      exact hmin y hyI hy0
  · exact uniformizerPowerIdeal_le_ideal_of_mem_value_eq hπ hxI hxval

theorem normalizedExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, (Submodule.span_singleton_eq_bot.mpr rfl).symm⟩
  · rcases nonzero_ideal_eq_uniformizerPowerIdeal hv hπ I hI with
      ⟨n, hIn⟩
    refine ⟨(primeElementInValuationSubring v hπ) ^ n, ?_⟩
    rw [hIn, uniformizerPowerIdeal]

theorem normalizedExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isPrincipalIdealRing hv hπ
  refine { not_a_field' := ?_ }
  intro hmax
  have hπ_mem :
      primeElementInValuationSubring v hπ ∈
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    primeElement_mem_maximalIdeal v hπ
  have hπ_bot :
      primeElementInValuationSubring v hπ ∈
        (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : primeElementInValuationSubring v hπ = 0 := by
    simpa using hπ_bot
  exact primeElementInValuationSubring_ne_zero v hπ hπ_zero

def discretePrimeElementInValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 ≤ s) (hπ : v π = (s : WithTop ℝ)) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ]
    exact WithTop.coe_le_coe.mpr hs⟩

theorem discretePrimeElement_ne_zero_of_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) :
    π ≠ 0 := by
  intro hzero
  have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
  rw [hπ] at htop
  exact WithTop.coe_ne_top htop

theorem discretePrimeElement_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) (n : ℕ) :
    v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp only [pow_zero, exponentialValuation_one, Nat.cast_zero, zero_mul, WithTop.coe_zero]
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ]
      change ((((n : ℝ) * s + s : ℝ) : WithTop ℝ) =
        ((((n + 1 : ℕ) : ℝ) * s : ℝ) : WithTop ℝ))
      congr 1
      norm_num [Nat.cast_succ]
      ring

theorem discreteExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {s : ℝ} (hs : 0 < s)
    (hvalues : ∀ x : K, x ≠ 0 → ∃ m : ℤ,
      v x = (((m : ℝ) * s : ℝ) : WithTop ℝ))
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  exact exists_nat_index_of_nonneg_int_multiple x.property hs (hvalues (x : K) hx)

theorem discrete_uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal
        (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) n x

theorem discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal
      (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ≤ I := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) hxI hxval

theorem discreteExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, (Submodule.span_singleton_eq_bot.mpr rfl).symm⟩
  · have hvalue :
        ∀ x : exponentialValuationSubring v, x ≠ 0 →
          ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      intro x hx
      apply discreteExponentialValuation_subring_exists_nat_value hs hvalues
      intro hxK
      exact hx (Subtype.ext hxK)
    rcases ideal_exists_min_value_of_nat_indexed_values
        (value := fun x : exponentialValuationSubring v => v (x : K))
        (weight := fun n : ℕ => (((n : ℝ) * s : ℝ) : WithTop ℝ))
        (fun _ _ hnm => WithTop.coe_le_coe.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) (le_of_lt hs)))
        hvalue I hI with ⟨n, x, hxI, _hx0, hxval, hmin⟩
    refine ⟨πR ^ n, le_antisymm ?_ ?_⟩
    · intro y hyI
      change y ∈ uniformizerPowerIdeal πR n
      rw [discrete_uniformizerPowerIdeal_mem_iff_value_ge v hs hπ n y]
      by_cases hyK0 : (y : K) = 0
      · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
        rw [hyval_top]
        exact le_top
      · have hy0 : y ≠ 0 := by
          intro hy0
          exact hyK0 (by
            simpa using
              congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
        exact hmin y hyI hy0
    · change uniformizerPowerIdeal πR n ≤ I
      exact discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq hs hπ hxI hxval

theorem discreteExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  have hv' : DiscreteExponentialValuation v :=
    ⟨s, hs, hvalues, π, hπ⟩
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    discreteExponentialValuationSubring_isPrincipalIdealRing hv'
  refine { not_a_field' := ?_ }
  intro hmax
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  have hπ_mem :
      πR ∈ IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
    rw [← exponentialMaxIdeal_eq_maximalIdeal v]
    change (0 : WithTop ℝ) < v π
    rw [hπ]
    exact WithTop.coe_lt_coe.mpr hs
  have hπ_bot : πR ∈ (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : πR = 0 := by
    simpa using hπ_bot
  have hπ_ne : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact hπ_ne (by
    simpa [πR, discretePrimeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hπ_zero)
end Valuations
end LubinTate

end

end Src_DotTwoTamePort073
