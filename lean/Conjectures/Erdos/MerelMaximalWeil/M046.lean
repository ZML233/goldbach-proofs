import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M036
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M041

section Src_DotTwoGroupLikePort09

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
open P2mFibDim (ringKrullDim_localization_le)
open AlgebraicCurves.Geometry.Schemes.Proofs
open SmoothOfRelativeDimension_topologicalKrullDim_le.P2mSmoothOfRelativeDimensionKrullDim
  (ringKrullDim_le_of_faithfullyFlat)

section

namespace SchemeTheory.HopfGroupLike

open Coalgebra
open TensorProduct
open Coalgebra.TensorProduct
open Module
open WithConv

universe u v w

namespace TorsionCharacters

section LinAlg

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

theorem exists_common_eigenvector [IsAlgClosed k]
    (S : Set (Module.End k V)) (hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    ∀ (n : ℕ) (p : Submodule k V), FiniteDimensional k p → Module.finrank k p = n → p ≠ ⊥ →
      (∀ f ∈ S, ∀ v ∈ p, f v ∈ p) →
      ∃ v ∈ p, v ≠ 0 ∧ ∀ f ∈ S, ∃ c : k, f v = c • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hfd hn hp hstab
  by_cases hscalar : ∀ f ∈ S, ∃ c : k, ∀ v ∈ p, f v = c • v
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    exact ⟨v, hv, hv0, fun f hf => (hscalar f hf).imp fun c hc => hc v hv⟩
  · push Not at hscalar
    obtain ⟨f, hfS, hf⟩ := hscalar
    have : FiniteDimensional k p := hfd
    have : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hp
    let fp : Module.End k p := f.restrict (fun v hv => hstab f hfS v hv)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fp
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    let p' : Submodule k V := p ⊓ LinearMap.ker (f - μ • LinearMap.id)
    have hp'le : p' ≤ p := inf_le_left
    have hmem : ∀ v : V, v ∈ p' ↔ v ∈ p ∧ f v = μ • v := by
      intro v
      simp only [p', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have hp'ne : p' ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨(w : V), (hmem w).mpr ⟨w.2, ?_⟩, fun h0 => hw.2 (Subtype.ext h0)⟩
      have h1 := hw.apply_eq_smul
      have h2 : ((fp w : p) : V) = f w := rfl
      rw [← h2, h1]
      rfl
    have hp'lt : p' < p := by
      obtain ⟨v, hv, hvne⟩ := hf μ
      refine lt_of_le_of_ne hp'le ?_
      intro heq
      exact hvne ((hmem v).mp (heq ▸ hv)).2
    have : FiniteDimensional k p' := Submodule.finiteDimensional_of_le hp'le
    have hlt : Module.finrank k p' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hp'lt
    have hstab' : ∀ g ∈ S, ∀ v ∈ p', g v ∈ p' := by
      intro g hg v hv
      obtain ⟨hvp, hfv⟩ := (hmem v).mp hv
      refine (hmem _).mpr ⟨hstab g hg v hvp, ?_⟩
      have hc := hS f hfS g hg
      calc f (g v) = g (f v) := by
            change (f * g) v = (g * f) v
            rw [hc.eq]
        _ = μ • g v := by rw [hfv, map_smul]
    obtain ⟨v, hv, hv0, hev⟩ := ih _ hlt p' inferInstance rfl hp'ne hstab'
    exact ⟨v, hp'le hv, hv0, hev⟩

theorem tmul_eq_zero_of_forall_lTensor {M : Type v} {N : Type w} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (t : M ⊗[k] N)
    (h : ∀ ξ : N →ₗ[k] k, LinearMap.lTensor M ξ t = 0) : t = 0 := by
  classical
  let 𝒞 := Module.Free.chooseBasis k N
  apply (TensorProduct.equivFinsuppOfBasisRight (M := M) 𝒞).injective
  rw [map_zero]
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, h, map_zero, Finsupp.zero_apply]

end LinAlg

section Rho

variable (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H]

noncomputable def rho (ξ : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.lTensor H ξ ∘ₗ Coalgebra.comul

variable {k H}

theorem rho_apply (ξ : H →ₗ[k] k) (a : H) :
    rho k H ξ a = TensorProduct.rid k H (LinearMap.lTensor H ξ (Coalgebra.comul a)) := rfl

theorem rho_apply_repr (ξ : H →ₗ[k] k) {a : H} {ι𝓡 : Type*} (𝓡 : Coalgebra.Repr k a ι𝓡) :
    rho k H ξ a = ∑ i ∈ 𝓡.index, ξ (𝓡.right i) • 𝓡.left i := by
  rw [rho_apply, ← 𝓡.eq]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

theorem rho_counit (a : H) : rho k H (Coalgebra.counit) a = a := by
  rw [rho_apply, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

theorem rho_convOne : rho k H (1 : WithConv (H →ₗ[k] k)).ofConv = LinearMap.id := by
  ext a
  rw [LinearMap.convOne_def]
  change rho k H (Algebra.linearMap k k ∘ₗ Coalgebra.counit) a = a
  have : (Algebra.linearMap k k ∘ₗ (Coalgebra.counit : H →ₗ[k] k)) = Coalgebra.counit := by
    ext x; rfl
  rw [this, rho_counit]

theorem rho_convMul (ξ ξ' : WithConv (H →ₗ[k] k)) :
    rho k H (ξ * ξ').ofConv = rho k H ξ.ofConv ∘ₗ rho k H ξ'.ofConv := by
  ext a
  let 𝓡 := ℛ k a
  let a₁ := fun (i : H × H) => ℛ k (𝓡.left i)
  let a₂ := fun (i : H × H) => ℛ k (𝓡.right i)
  have hco := sum_tmul_tmul_eq 𝓡 a₁ a₂
  let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ
      LinearMap.lTensor H (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ.ofConv ξ'.ofConv)
  have hΦ : ∀ x y z : H, Φ (x ⊗ₜ (y ⊗ₜ z)) = (ξ.ofConv y * ξ'.ofConv z) • x := by
    intro x y z
    simp only [Φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul]
  have h2 := congrArg Φ hco
  simp only [map_sum, hΦ] at h2
  rw [rho_apply_repr _ 𝓡]
  have hL : ∀ i ∈ 𝓡.index, (ξ * ξ').ofConv (𝓡.right i) • 𝓡.left i =
      ∑ j ∈ (a₂ i).index, (ξ.ofConv ((a₂ i).left j) * ξ'.ofConv ((a₂ i).right j)) • 𝓡.left i := by
    intro i _
    rw [← Finset.sum_smul]
    congr 1
    exact (a₂ i).convMul_apply ξ ξ'
  rw [Finset.sum_congr rfl hL, ← h2]
  rw [LinearMap.comp_apply, rho_apply_repr _ 𝓡, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, rho_apply_repr _ (a₁ i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

noncomputable def rhoHom : WithConv (H →ₗ[k] k) →* Module.End k H where
  toFun ξ := rho k H ξ.ofConv
  map_one' := rho_convOne
  map_mul' ξ ξ' := by
    rw [Module.End.mul_eq_comp]
    exact rho_convMul ξ ξ'

theorem rhoHom_apply (ξ : WithConv (H →ₗ[k] k)) : rhoHom ξ = rho k H ξ.ofConv := rfl

theorem counit_rho (ξ : H →ₗ[k] k) (a : H) : Coalgebra.counit (rho k H ξ a) = ξ a := by
  rw [rho_apply_repr _ (ℛ k a), map_sum]
  simp only [map_smul, smul_eq_mul]
  have h := sum_counit_smul (R := k) (ℛ k a)
  calc ∑ i ∈ (ℛ k a).index, ξ ((ℛ k a).right i) * Coalgebra.counit ((ℛ k a).left i)
      = ξ (∑ i ∈ (ℛ k a).index, Coalgebra.counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = ξ a := by rw [h]

noncomputable def orbit (a : H) : Submodule k H :=
  Submodule.span k (Set.range fun ξ : H →ₗ[k] k => rho k H ξ a)

theorem rho_mem_orbit_gen (ξ : H →ₗ[k] k) (a : H) : rho k H ξ a ∈ orbit (k := k) a :=
  Submodule.subset_span ⟨ξ, rfl⟩

theorem self_mem_orbit (a : H) : a ∈ orbit (k := k) a := by
  have := rho_mem_orbit_gen (k := k) (Coalgebra.counit) a
  rwa [rho_counit] at this

theorem orbit_le_span (a : H) {ι𝓡 : Type*} (𝓡 : Coalgebra.Repr k a ι𝓡) :
    orbit (k := k) a ≤ Submodule.span k (𝓡.left '' (𝓡.index : Set ι𝓡)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ξ, rfl⟩
  change rho k H ξ a ∈ _
  rw [rho_apply_repr _ 𝓡]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨i, hi, rfl⟩

scoped instance orbit_finiteDimensional (a : H) : FiniteDimensional k (orbit (k := k) a) := by
  let 𝓡 := ℛ k a
  have hfin : (𝓡.left '' (𝓡.index : Set (H × H))).Finite := (Finset.finite_toSet _).image _
  have : FiniteDimensional k (Submodule.span k (𝓡.left '' (𝓡.index : Set (H × H)))) :=
    FiniteDimensional.span_of_finite k hfin
  exact Submodule.finiteDimensional_of_le (orbit_le_span a 𝓡)

theorem rho_mem_orbit (ξ : H →ₗ[k] k) {a v : H} (hv : v ∈ orbit (k := k) a) :
    rho k H ξ v ∈ orbit (k := k) a := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨ξ', rfl⟩ := hx
      have : rho k H ξ (rho k H ξ' a) = rho k H (toConv ξ * toConv ξ').ofConv a := by
        rw [rho_convMul]; rfl
      rw [this]
      exact rho_mem_orbit_gen _ a
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem exists_isGroupLikeElem_of_common_eigenvector {w : H} (hw : w ≠ 0)
    (hev : ∀ ξ : H →ₗ[k] k, ∃ c : k, rho k H ξ w = c • w) :
    ∃ b : H, IsGroupLikeElem k b ∧ ∀ ξ : H →ₗ[k] k, rho k H ξ w = ξ b • w := by
  obtain ⟨θ, hθ⟩ := Module.Projective.exists_dual_eq_one k hw
  let 𝓡 := ℛ k w
  let b : H := ∑ i ∈ 𝓡.index, θ (𝓡.left i) • 𝓡.right i
  have hb : ∀ ξ : H →ₗ[k] k, rho k H ξ w = ξ b • w := by
    intro ξ
    obtain ⟨c, hc⟩ := hev ξ
    have hξb : ξ b = c := by
      have h1 : θ (rho k H ξ w) = c := by rw [hc, map_smul, hθ, smul_eq_mul, mul_one]
      rw [← h1, rho_apply_repr _ 𝓡, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hξb, hc]
  refine ⟨b, ?_, hb⟩
  have hΔ : Coalgebra.comul (R := k) w = w ⊗ₜ[k] b := by
    rw [← sub_eq_zero]
    apply tmul_eq_zero_of_forall_lTensor
    intro ξ
    rw [map_sub, sub_eq_zero]
    apply (TensorProduct.rid k H).injective
    rw [← rho_apply, hb ξ, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have hε : Coalgebra.counit (R := k) b = 1 := by
    have h1 := hb Coalgebra.counit
    rw [rho_counit] at h1
    have h2 : (Coalgebra.counit (R := k) b - 1) • w = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hw
  refine ⟨hε, ?_⟩
  have hco := Coalgebra.coassoc_apply (R := k) w
  rw [hΔ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hΔ, TensorProduct.assoc_tmul] at hco
  have h3 : w ⊗ₜ[k] (Coalgebra.comul (R := k) b - b ⊗ₜ[k] b) = 0 := by
    rw [TensorProduct.tmul_sub, hco, sub_self]
  have h4 := congrArg (fun t => TensorProduct.lid k _ (LinearMap.rTensor _ θ t)) h3
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hθ, one_smul, map_zero] at h4
  exact (sub_eq_zero.mp h4)

theorem main [IsAlgClosed k] [Coalgebra.IsCocomm k H]
    (φ : WithConv (H →ₐ[k] k)) (m : ℕ) (hm : (m : k) ≠ 0) (hφ : φ ^ m = 1)
    (h1 : ∀ g : H, IsGroupLikeElem k g → φ g = 1) : φ = 1 := by
  let ψ : WithConv (H →ₗ[k] k) := toConv φ.ofConv.toLinearMap
  have hψ : ψ ^ m = 1 := by
    change (toConv φ.ofConv.toLinearMap) ^ m = 1
    rw [← AlgHom.toLinearMap_convPow, hφ, AlgHom.toLinearMap_convOne]
  let R : Module.End k H := rhoHom ψ
  have hRψ : R = rho k H φ.ofConv.toLinearMap := rfl
  have hRm : R ^ m = 1 := by
    change (rhoHom ψ) ^ m = 1
    rw [← map_pow, hψ, map_one]
  have hcomm : ∀ ξ : H →ₗ[k] k, rho k H ξ ∘ₗ R = R ∘ₗ rho k H ξ := by
    intro ξ
    change rhoHom (toConv ξ) * rhoHom ψ = rhoHom ψ * rhoHom (toConv ξ)
    rw [← map_mul, ← map_mul, mul_comm]
  have key : ∀ (μ : k) (v : H), v ≠ 0 → R v = μ • v → μ = 1 := by
    intro μ v hv hRv
    let W := orbit (k := k) v
    have hWeig : ∀ x ∈ W, R x = μ • x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨ξ, rfl⟩ := hx
          calc R (rho k H ξ v) = rho k H ξ (R v) := by
                rw [← LinearMap.comp_apply, ← hcomm ξ, LinearMap.comp_apply]
            _ = μ • rho k H ξ v := by rw [hRv, map_smul]
      | zero => rw [map_zero, smul_zero]
      | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
      | smul c x _ hx => rw [map_smul, hx, smul_comm]
    let S : Set (Module.End k H) := Set.range (rho k H)
    have hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
      rintro _ ⟨ξ, rfl⟩ _ ⟨ξ', rfl⟩
      change rhoHom (toConv ξ) * rhoHom (toConv ξ') = rhoHom (toConv ξ') * rhoHom (toConv ξ)
      rw [← map_mul, ← map_mul, mul_comm]
    have hstab : ∀ f ∈ S, ∀ x ∈ W, f x ∈ W := by
      rintro _ ⟨ξ, rfl⟩ x hx
      exact rho_mem_orbit ξ hx
    have hWne : W ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨v, self_mem_orbit v, hv⟩
    obtain ⟨w, hwW, hw0, hev⟩ :=
      exists_common_eigenvector S hS _ W inferInstance rfl hWne hstab
    have hev' : ∀ ξ : H →ₗ[k] k, ∃ c : k, rho k H ξ w = c • w := fun ξ => hev _ ⟨ξ, rfl⟩
    obtain ⟨b, hb, hbev⟩ := exists_isGroupLikeElem_of_common_eigenvector hw0 hev'
    have hφb : φ b = 1 := h1 b hb
    have e1 : R w = w := by
      rw [hRψ, hbev]
      change φ b • w = w
      rw [hφb, one_smul]
    have e2 : R w = μ • w := hWeig w hwW
    have e3 : (μ - 1) • w = 0 := by rw [sub_smul, one_smul, ← e2, e1, sub_self]
    rcases smul_eq_zero.mp e3 with h | h
    · exact (sub_eq_zero.mp h)
    · exact absurd h hw0
  have hRid : ∀ a : H, R a = a := by
    intro a
    let W := orbit (k := k) a
    have hWst : ∀ x ∈ W, R x ∈ W := fun x hx => rho_mem_orbit _ hx
    let T : Module.End k W := R.restrict hWst
    have hTm : T ^ m = 1 := by
      rw [Module.End.pow_restrict m hWst]
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (R ^ m) x = x
      rw [hRm]
      rfl
    have hsep : Squarefree (Polynomial.X ^ m - Polynomial.C (1 : k)) :=
      (Polynomial.separable_X_pow_sub_C (1 : k) hm one_ne_zero).squarefree
    have haev : Polynomial.aeval T (Polynomial.X ^ m - Polynomial.C (1 : k)) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hTm, sub_self]
    have hss : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep haev
    have hss1 : (T - algebraMap k (Module.End k W) 1).IsSemisimple :=
      (Module.End.isSemisimple_sub_algebraMap_iff).mpr hss
    have hT1 : T - algebraMap k (Module.End k W) 1 = 0 := by
      rw [hss1.eq_zero_iff_forall_eigenvalue]
      intro ν hν
      obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
      have hxne : (x : H) ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
      have happ := hx.apply_eq_smul
      have hRx : R (x : H) = (ν + 1) • (x : H) := by
        have h3 : (((T - algebraMap k (Module.End k W) 1) x : W) : H) = R x - x := by
          rw [map_one]
          rfl
        have h4 : (((T - algebraMap k (Module.End k W) 1) x : W) : H) = ν • (x : H) := by
          rw [happ]; rfl
        rw [add_smul, one_smul, ← h4, h3, sub_add_cancel]
      have hν1 := key (ν + 1) x hxne hRx
      exact add_right_cancel (hν1.trans (zero_add 1).symm)
    have hT : T = 1 := by
      have := (sub_eq_zero (a := T)).mp hT1
      rw [this, map_one]
    have := LinearMap.congr_fun hT ⟨a, self_mem_orbit a⟩
    exact congrArg Subtype.val this
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  have h := congrArg (Coalgebra.counit (R := k) (A := H)) (hRid a)
  rw [hRψ, counit_rho] at h
  change φ a = (1 : WithConv (H →ₐ[k] k)) a
  rw [AlgHom.convOne_apply]
  exact h

end Rho

end TorsionCharacters

end SchemeTheory.HopfGroupLike

namespace HopfAlgebra

universe u v w

open SchemeTheory.HopfGroupLike
open SchemeTheory.HopfGroupLike.TorsionCharacters

theorem withConv_algHom_eq_one_of_pow_eq_one_of_forall_isGroupLikeElem
    (k : Type u) [Field k] [IsAlgClosed k] (H : Type v) [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H]
    (φ : WithConv (H →ₐ[k] k)) (m : ℕ) (hm : (m : k) ≠ 0) (hφ : φ ^ m = 1)
    (h1 : ∀ g : H, IsGroupLikeElem k g → φ g = 1) :
    φ = 1 :=
  TorsionCharacters.main φ m hm hφ h1

end HopfAlgebra
end

section

namespace SchemeTheory.HopfGroupLike

open AddMonoidAlgebra WithConv

namespace CharacterCount

universe u v w

section Char

variable (k : Type u) [CommRing k] (M : Type v) [AddCommGroup M]
  (A : Type w) [CommRing A] [Algebra k A]

noncomputable def convEquivChar :
    WithConv (AddMonoidAlgebra k M →ₐ[k] A) ≃* (Multiplicative M →* A) where
  toEquiv := (WithConv.equiv _).trans (AddMonoidAlgebra.lift k A M).symm
  map_mul' φ ψ := by
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.mul_apply]
    change (AddMonoidAlgebra.lift k A M).symm (φ * ψ).ofConv x =
      (AddMonoidAlgebra.lift k A M).symm φ.ofConv x * (AddMonoidAlgebra.lift k A M).symm ψ.ofConv x
    rw [AddMonoidAlgebra.lift_symm_apply, AddMonoidAlgebra.lift_symm_apply,
      AddMonoidAlgebra.lift_symm_apply, AlgHom.convMul_apply]
    rw [(AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k)
      (Multiplicative.toAdd x)).comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

theorem convEquivChar_apply (φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A)) (x : Multiplicative M) :
    convEquivChar k M A φ x = φ.ofConv (single (Multiplicative.toAdd x) 1) := rfl

end Char

section Count

variable {M : Type v} [AddCommGroup M] {A : Type w} [CommRing A]

theorem char_ext {ι : Type*} (b : Module.Basis ι ℤ M) (ψ ψ' : Multiplicative M →* A)
    (h : ∀ i, ψ (Multiplicative.ofAdd (b i)) = ψ' (Multiplicative.ofAdd (b i))) : ψ = ψ' := by
  have key : (MonoidHom.toAdditiveRight ψ.toHomUnits).toIntLinearMap =
      (MonoidHom.toAdditiveRight ψ'.toHomUnits).toIntLinearMap := by
    refine b.ext fun i => ?_
    simp only [AddMonoidHom.coe_toIntLinearMap]
    change Additive.ofMul (ψ.toHomUnits (Multiplicative.ofAdd (b i))) =
      Additive.ofMul (ψ'.toHomUnits (Multiplicative.ofAdd (b i)))
    congr 1
    exact Units.ext (h i)
  refine MonoidHom.ext fun x => ?_
  have hx := LinearMap.congr_fun key (Multiplicative.toAdd x)
  simp only [AddMonoidHom.coe_toIntLinearMap] at hx
  have hx' : ψ.toHomUnits x = ψ'.toHomUnits x := Additive.ofMul.injective hx
  have := congrArg (fun u : Aˣ => (u : A)) hx'
  exact this

variable (M A)

theorem natCard_char_pow_eq_one [Module.Free ℤ M] [Module.Finite ℤ M]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity A m] :
    Nat.card {ψ : Multiplicative M →* A // ψ ^ m = 1} = m ^ Module.finrank ℤ M := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ M
  let b : Module.Basis ι ℤ M := Module.Free.chooseBasis ℤ M
  have : Fintype ι := inferInstance
  have hpow : ∀ (ψ : Multiplicative M →* A) (x : Multiplicative M) (n : ℕ),
      (ψ ^ n) x = ψ x ^ n := fun ψ x n => MonoidHom.pow_apply ψ n x
  let F : {ψ : Multiplicative M →* A // ψ ^ m = 1} → (ι → rootsOfUnity m A) := fun ψ i =>
    ⟨ψ.1.toHomUnits (Multiplicative.ofAdd (b i)), by
      rw [mem_rootsOfUnity]
      ext
      rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, ← hpow, ψ.2, Units.val_one,
        MonoidHom.one_apply]⟩
  have hF : ∀ ψ i, ((F ψ i : Aˣ) : A) = ψ.1 (Multiplicative.ofAdd (b i)) := fun ψ i => rfl
  have hinj : Function.Injective F := by
    intro ψ ψ' hψ
    apply Subtype.ext
    refine char_ext b _ _ fun i => ?_
    rw [← hF ψ i, ← hF ψ' i, hψ]
  have hsurj : Function.Surjective F := by
    intro ζ
    let θ : M →ₗ[ℤ] Additive Aˣ := b.constr ℤ fun i => Additive.ofMul (ζ i : Aˣ)
    have hθb : ∀ i, θ (b i) = Additive.ofMul (ζ i : Aˣ) :=
      fun i => b.constr_basis ℤ (fun j => Additive.ofMul (ζ j : Aˣ)) i
    let χ : Multiplicative M →* Aˣ := AddMonoidHom.toMultiplicativeLeft θ.toAddMonoidHom
    let ψ : Multiplicative M →* A := (Units.coeHom A).comp χ
    have hψ : ∀ x : M, ψ (Multiplicative.ofAdd x) = ((Additive.toMul (θ x) : Aˣ) : A) :=
      fun x => rfl
    have hmθ : (m : ℤ) • θ = 0 := by
      refine b.ext fun i => ?_
      rw [LinearMap.smul_apply, hθb, LinearMap.zero_apply]
      have hζ : ((ζ i : Aˣ)) ^ m = 1 := (mem_rootsOfUnity _ _).1 (ζ i).2
      change Additive.ofMul ((ζ i : Aˣ) ^ (m : ℤ)) = Additive.ofMul 1
      rw [zpow_natCast, hζ]
    have hψm : ψ ^ m = 1 := by
      refine MonoidHom.ext fun x => ?_
      rw [hpow, MonoidHom.one_apply]
      have hx := LinearMap.congr_fun hmθ (Multiplicative.toAdd x)
      rw [LinearMap.smul_apply, LinearMap.zero_apply] at hx
      have hx' : (Additive.toMul (θ (Multiplicative.toAdd x)) : Aˣ) ^ (m : ℤ) = 1 :=
        congrArg Additive.toMul hx
      rw [zpow_natCast] at hx'
      have := congrArg (fun u : Aˣ => (u : A)) hx'
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    refine ⟨⟨ψ, hψm⟩, funext fun i => ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [hF]
    change ψ (Multiplicative.ofAdd (b i)) = _
    rw [hψ, hθb]
    rfl
  rw [Nat.card_eq_of_bijective F ⟨hinj, hsurj⟩, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity A m, Module.finrank_eq_card_basis b]

end Count

theorem main
    (k : Type u) [CommRing k] (M : Type v) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (A : Type w) [CommRing A] [Algebra k A]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity A m] :
    Nat.card {φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A) // φ ^ m = 1} =
      m ^ Module.finrank ℤ M := by
  let e := convEquivChar k M A
  have he : {φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A) // φ ^ m = 1} ≃
      {ψ : Multiplicative M →* A // ψ ^ m = 1} :=
    e.toEquiv.subtypeEquiv fun φ => by
      change φ ^ m = 1 ↔ e φ ^ m = 1
      rw [← map_pow, e.map_eq_one_iff]
  rw [Nat.card_congr he, natCard_char_pow_eq_one M A m]

end CharacterCount

universe u v w

end SchemeTheory.HopfGroupLike

namespace AddMonoidAlgebra

universe u v w

open SchemeTheory.HopfGroupLike
open SchemeTheory.HopfGroupLike.CharacterCount

theorem natCard_withConv_algHom_pow_eq_one
    (k : Type u) [CommRing k] (M : Type v) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (A : Type w) [CommRing A] [Algebra k A]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity A m] :
    Nat.card {φ : WithConv (AddMonoidAlgebra k M →ₐ[k] A) // φ ^ m = 1} =
      m ^ Module.finrank ℤ M :=
  CharacterCount.main k M A m

end AddMonoidAlgebra
end

section

namespace SchemeTheory.HopfGroupLike

open Polynomial

namespace LaurentDimension

theorem ringKrullDim_laurentPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    ringKrullDim (LaurentPolynomial R) = ringKrullDim R + 1 := by
  apply le_antisymm
  · calc ringKrullDim (LaurentPolynomial R) ≤ ringKrullDim R[X] :=
          ringKrullDim_localization_le (S := LaurentPolynomial R) (.powers (X : R[X]))
      _ = ringKrullDim R + 1 := Polynomial.ringKrullDim_of_isNoetherianRing
  · let φ : LaurentPolynomial R →ₐ[R] R := AddMonoidAlgebra.lift R R ℤ 1
    have hφT : φ (LaurentPolynomial.T 1) = 1 := by
      change AddMonoidAlgebra.lift R R ℤ 1 (AddMonoidAlgebra.single 1 1) = 1
      rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
    have hsurj : Function.Surjective φ := fun r => ⟨algebraMap R _ r, φ.commutes r⟩
    have hne : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial R) ≠ 0 := by
      refine sub_ne_zero.mpr (fun h => ?_)
      have hd := congrArg LaurentPolynomial.degree h
      rw [LaurentPolynomial.degree_T, ← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T] at hd
      exact one_ne_zero (WithBot.coe_injective hd)
    have hr : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial R) ∈
        nonZeroDivisors (LaurentPolynomial R) :=
      mem_nonZeroDivisors_of_ne_zero hne
    have hφzero : φ (LaurentPolynomial.T 1 - 1) = 0 := by
      rw [map_sub, hφT, map_one, sub_self]
    exact ringKrullDim_succ_le_of_surjective φ.toRingHom hsurj hr hφzero

end LaurentDimension

namespace LaurentDimension

theorem noeth_and_dim (κ : Type*) [Field κ] :
    ∀ t : ℕ, IsNoetherianRing (AddMonoidAlgebra κ (Fin t → ℤ)) ∧
      ringKrullDim (AddMonoidAlgebra κ (Fin t → ℤ)) = t
  | 0 => by
      let e : AddMonoidAlgebra κ (Fin 0 → ℤ) ≃+* κ := AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)
      refine ⟨isNoetherianRing_of_ringEquiv κ e.symm, ?_⟩
      rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
      rfl
  | (t + 1) => by
      obtain ⟨hN, hd⟩ := noeth_and_dim κ t
      let e1 : (Fin (t + 1) → ℤ) ≃+ ℤ × (Fin t → ℤ) :=
        { (Fin.consEquiv fun _ : Fin (t + 1) => ℤ).symm with
          map_add' := fun f g => rfl }
      let E : AddMonoidAlgebra κ (Fin (t + 1) → ℤ) ≃+*
          LaurentPolynomial (AddMonoidAlgebra κ (Fin t → ℤ)) :=
        (AddMonoidAlgebra.domCongr κ κ e1).toRingEquiv.trans AddMonoidAlgebra.curryRingEquiv
      have : IsNoetherianRing (AddMonoidAlgebra κ (Fin t → ℤ)) := hN
      have : IsNoetherianRing (LaurentPolynomial (AddMonoidAlgebra κ (Fin t → ℤ))) :=
        IsLocalization.isNoetherianRing
          (.powers (X : (AddMonoidAlgebra κ (Fin t → ℤ))[X])) _ inferInstance
      refine ⟨isNoetherianRing_of_ringEquiv _ E.symm, ?_⟩
      rw [ringKrullDim_eq_of_ringEquiv E, ringKrullDim_laurentPolynomial, hd]
      rfl

end LaurentDimension

end SchemeTheory.HopfGroupLike

namespace AddMonoidAlgebra

universe u v w

open SchemeTheory.HopfGroupLike
open SchemeTheory.HopfGroupLike.LaurentDimension

theorem ringKrullDim_pi_fin_int_eq (κ : Type*) [Field κ] (t : ℕ) :
    ringKrullDim (AddMonoidAlgebra κ (Fin t → ℤ)) = t := (LaurentDimension.noeth_and_dim κ t).2

end AddMonoidAlgebra
end

section

namespace SchemeTheory.HopfGroupLike

open AlgebraicGeometry
open CategoryTheory
open Coalgebra
open scoped TensorProduct
open scoped Coalgebra.TensorProduct

universe u v

namespace CharacterLattice

section Plumbing

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Algebra k H] (h : ℕ)
  (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H))

include hsm

theorem smoothOfRelativeDimension_specMap :
    SmoothOfRelativeDimension h (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension h)).mpr hsm

theorem finiteType : Algebra.FiniteType k H := by
  have : SmoothOfRelativeDimension h (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    smoothOfRelativeDimension_specMap k H h hsm
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    SmoothOfRelativeDimension.smooth h _
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k H))) := inferInstance
  have hft : RingHom.FiniteType (algebraMap k H) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  exact RingHom.finiteType_algebraMap.mp hft

theorem isReduced : IsReduced H := by
  have : SmoothOfRelativeDimension h (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    smoothOfRelativeDimension_specMap k H h hsm
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    SmoothOfRelativeDimension.smooth h _
  have := AlgebraicGeometry.isReduced_of_smooth_of_field
    (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  exact (affine_isReduced_iff (CommRingCat.of H)).mp this

theorem ringKrullDim_le : ringKrullDim H ≤ h := by
  have : SmoothOfRelativeDimension h (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    smoothOfRelativeDimension_specMap k H h hsm
  have := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) h
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact this

end Plumbing

section Hopf

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

theorem linearIndependent_pow_of_orderOf (g : GroupLike k H) :
    LinearIndependent k (fun i : Fin (orderOf g) => (g ^ (i : ℕ)).val) := by
  have hinj : Function.Injective (fun i : Fin (orderOf g) => g ^ (i : ℕ)) := by
    intro i j hij
    apply Fin.ext
    have := pow_inj_mod.mp hij
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact (linearIndep_groupLikeVal (R := k) (A := H)).comp _ hinj

theorem orderOf_ne_of_cast_eq_zero [IsReduced H] (g : GroupLike k H) {q : ℕ} (hq : q.Prime)
    (hqk : (q : k) = 0) : orderOf g ≠ q := by
  intro hord
  have : Fact q.Prime := ⟨hq⟩
  have hchar : CharP k q := by
    have := (CharP.cast_eq_zero_iff k (ringChar k) q).mp hqk
    rcases (Nat.dvd_prime hq).mp this with h1 | h1
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact h1 ▸ (inferInstance : CharP k (ringChar k))
  have : Nontrivial H := Bialgebra.nontrivial k
  have : CharP H q := charP_of_injective_algebraMap (algebraMap k H).injective q
  have hpow : g.val ^ q = 1 := by
    have := pow_orderOf_eq_one g
    rw [hord] at this
    exact congrArg GroupLike.val this
  have hnil : IsNilpotent (g.val - 1) := ⟨q, by rw [sub_pow_char, hpow, one_pow, sub_self]⟩
  have h1 : g.val = 1 := sub_eq_zero.mp hnil.eq_zero
  have hg1 : g = 1 := GroupLike.ext h1
  rw [hg1, orderOf_one] at hord
  exact hq.one_lt.ne hord

theorem orderOf_ne_of_cast_ne_zero [ConnectedSpace (PrimeSpectrum H)] (g : GroupLike k H) {q : ℕ}
    (hq : q.Prime) (hqk : (q : k) ≠ 0) : orderOf g ≠ q := by
  intro hord
  have : Nontrivial H := Bialgebra.nontrivial k
  have : NeZero q := ⟨hq.ne_zero⟩
  let x : H := g.val
  have hxq : x ^ q = 1 := by
    have := pow_orderOf_eq_one g
    rw [hord] at this
    exact congrArg GroupLike.val this
  let s : H := ∑ i : Fin q, x ^ (i : ℕ)
  have hxs : ∀ j : Fin q, x ^ (j : ℕ) * s = s := by
    intro j
    simp only [s, Finset.mul_sum]
    have : ∀ i : Fin q, x ^ (j : ℕ) * x ^ (i : ℕ) = x ^ ((j + i : Fin q) : ℕ) := by
      intro i
      rw [← pow_add, Fin.val_add]
      conv_lhs => rw [← Nat.mod_add_div ((j : ℕ) + i) q, pow_add, pow_mul, hxq, one_pow, mul_one]
    simp_rw [this]
    exact Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun i => rfl)
  have hss : s * s = (q : H) * s := by
    calc s * s = ∑ j : Fin q, x ^ (j : ℕ) * s := by rw [Finset.sum_mul]
      _ = ∑ _j : Fin q, s := Finset.sum_congr rfl fun j _ => hxs j
      _ = (q : H) * s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : Invertible (q : H) := invertibleOfNonzero (α := k) hqk |>.map (algebraMap k H) |>.copy _
    (by rw [map_natCast])
  let e : H := ⅟(q : H) * s
  have he : IsIdempotentElem e := by
    change ⅟(q : H) * s * (⅟(q : H) * s) = ⅟(q : H) * s
    calc ⅟(q : H) * s * (⅟(q : H) * s) = ⅟(q : H) * ⅟(q : H) * (s * s) := by ring
      _ = ⅟(q : H) * ⅟(q : H) * ((q : H) * s) := by rw [hss]
      _ = ⅟(q : H) * s := by
          rw [← mul_assoc, mul_assoc (⅟(q : H)), invOf_mul_self, mul_one]
  have hli := linearIndependent_pow_of_orderOf g
  rw [hord] at hli
  have hq1 : 1 < q := hq.one_lt
  rcases eq_zero_or_eq_one_of_isIdempotentElem he with h0 | h1
  · have hs0 : s = 0 := by
      have := congrArg (fun y => (q : H) * y) h0
      simpa only [e, ← mul_assoc, mul_invOf_self, one_mul, mul_zero] using this
    have := (Fintype.linearIndependent_iff.mp hli) (fun _ => (1 : k)) (by
      simpa only [one_smul, GroupLike.val_pow] using hs0) ⟨0, hq.pos⟩
    exact one_ne_zero this
  · have hs1 : s = (q : H) := by
      have := congrArg (fun y => (q : H) * y) h1
      simpa only [e, ← mul_assoc, mul_invOf_self, one_mul, mul_one] using this
    let c : Fin q → k := fun i => if i = 0 then 1 - (q : k) else 1
    have hsum : ∑ i : Fin q, c i • x ^ (i : ℕ) = 0 := by
      have hsplit : ∀ i : Fin q, c i • x ^ (i : ℕ) =
          (1 : k) • x ^ (i : ℕ) - (if i = 0 then (q : k) • x ^ (i : ℕ) else 0) := by
        intro i
        by_cases hi : i = 0
        · simp only [c, ite_eq_left hi, sub_smul]
        · simp only [c, ite_eq_right hi, sub_zero]
      simp_rw [hsplit, Finset.sum_sub_distrib, one_smul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_eq' Finset.univ (0 : Fin q),
        ite_eq_left (Finset.mem_univ _), Finset.sum_singleton]
      change s - (q : k) • x ^ ((0 : Fin q) : ℕ) = 0
      rw [hs1, Fin.val_zero, pow_zero, Algebra.smul_def, mul_one, map_natCast, sub_self]
    have := (Fintype.linearIndependent_iff.mp hli) c hsum ⟨1, hq1⟩
    have hne : (⟨1, hq1⟩ : Fin q) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    simp only [c, ite_eq_right hne] at this
    exact one_ne_zero this

theorem groupLike_eq_one_of_pow_eq_one [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
    (g : GroupLike k H) {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) : g = 1 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hg⟩
  have hne : orderOf g ≠ 0 := hfin.orderOf_pos.ne'
  by_contra hg1
  have hord1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord1
  have hordq : orderOf (g ^ (orderOf g / q)) = q := orderOf_pow_orderOf_div hne hqd
  by_cases hqk : (q : k) = 0
  · exact orderOf_ne_of_cast_eq_zero _ hq hqk hordq
  · exact orderOf_ne_of_cast_ne_zero _ hq hqk hordq

theorem isMulTorsionFree [IsReduced H] [ConnectedSpace (PrimeSpectrum H)] :
    IsMulTorsionFree (GroupLike k H) := by
  refine ⟨fun n hn a b _ hab => ?_⟩
  change a ^ n = b ^ n at hab
  have h : (a * b⁻¹) ^ n = 1 := by rw [mul_pow, hab, ← mul_pow, mul_inv_cancel, one_pow]
  have := groupLike_eq_one_of_pow_eq_one (a * b⁻¹) (Nat.pos_of_ne_zero hn) h
  exact mul_inv_eq_one.mp this

end Hopf

section GroupAlgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

abbrev CharLat : Type u := Additive (GroupLike k H)

variable {k H} in

def gl (m : CharLat k H) : H := (Additive.toMul m : GroupLike k H).val

noncomputable def inclHom : Multiplicative (CharLat k H) →* H :=
  AddMonoidHom.toMultiplicativeLeft (MonoidHom.toAdditive (GroupLike.valMonoidHom k H))

noncomputable def φ : AddMonoidAlgebra k (CharLat k H) →ₐ[k] H :=
  AddMonoidAlgebra.lift k H (CharLat k H) (inclHom k H)

variable {k H}

theorem isGroupLikeElem_gl (m : CharLat k H) : IsGroupLikeElem k (gl m) :=
  (Additive.toMul m : GroupLike k H).2

theorem gl_add (m n : CharLat k H) : gl (m + n) = gl m * gl n := rfl

theorem gl_zero : gl (0 : CharLat k H) = 1 := rfl

theorem gl_neg (m : CharLat k H) : gl (-m) = HopfAlgebra.antipode k (gl m) := rfl

theorem φ_single (m : CharLat k H) (c : k) :
    φ k H (AddMonoidAlgebra.single m c) = c • gl m := by
  rw [φ, AddMonoidAlgebra.lift_single]
  rfl

theorem φ_apply (f : AddMonoidAlgebra k (CharLat k H)) :
    φ k H f = f.coeff.sum fun m c => c • gl m := by
  rw [φ, AddMonoidAlgebra.lift_apply]
  rfl

theorem φ_injective : Function.Injective (φ k H) := by
  have hli : LinearIndependent k (gl : CharLat k H → H) :=
    (linearIndep_groupLikeVal (R := k) (A := H)).comp _ Additive.toMul.injective
  intro f g hfg
  have : Finsupp.linearCombination k (gl : CharLat k H → H) f.coeff =
      Finsupp.linearCombination k (gl : CharLat k H → H) g.coeff := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← φ_apply, ← φ_apply]
    exact hfg
  exact AddMonoidAlgebra.coeff_injective (hli this)

variable (k H)

noncomputable def K : Subalgebra k H := (φ k H).range

variable {k H}

theorem mem_K_iff (x : H) : x ∈ K k H ↔ ∃ f : AddMonoidAlgebra k (CharLat k H), φ k H f = x :=
  AlgHom.mem_range _

theorem gl_mem (m : CharLat k H) : gl m ∈ K k H :=
  (mem_K_iff _).mpr ⟨AddMonoidAlgebra.single m 1, by rw [φ_single, one_smul]⟩

theorem comul_mem (x : H) (hx : x ∈ K k H) :
    comul (R := k) x ∈ Submodule.span k
      {t : H ⊗[k] H | ∃ a ∈ K k H, ∃ b ∈ K k H, t = a ⊗ₜ[k] b} := by
  obtain ⟨f, rfl⟩ := (mem_K_iff _).mp hx
  rw [φ_apply, map_finsuppSum]
  refine Submodule.sum_mem _ fun m _ => ?_
  dsimp only
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨gl m, gl_mem m, gl m, gl_mem m, (isGroupLikeElem_gl m).comul_eq_tmul_self⟩

theorem antipode_mem (x : H) (hx : x ∈ K k H) : HopfAlgebra.antipode k x ∈ K k H := by
  obtain ⟨f, rfl⟩ := (mem_K_iff _).mp hx
  rw [φ_apply, map_finsuppSum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  dsimp only
  rw [map_smul, ← gl_neg]
  exact Subalgebra.smul_mem _ (gl_mem (-m)) _

theorem faithfullyFlat_K [Algebra.FiniteType k H] : Module.FaithfullyFlat (K k H) H :=
  HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem (K k H)
    (comul_mem (k := k) (H := H)) (antipode_mem (k := k) (H := H))

def augI (S : Set (CharLat k H)) : Ideal H := Ideal.span ((fun m => gl m - 1) '' S)

theorem augI_mono {S T : Set (CharLat k H)} (h : S ⊆ T) : augI S ≤ augI T :=
  Ideal.span_mono (Set.image_mono h)

theorem sub_one_mem_augI {S : Set (CharLat k H)} {m : CharLat k H} (hm : m ∈ S) :
    gl m - 1 ∈ augI S :=
  Ideal.subset_span ⟨m, hm, rfl⟩

noncomputable def glK (m : CharLat k H) : K k H := ⟨gl m, gl_mem m⟩

noncomputable def augJ (S : Set (CharLat k H)) : Ideal (K k H) :=
  Ideal.span ((fun m => glK m - 1) '' S)

theorem map_augJ (S : Set (CharLat k H)) :
    (augJ S).map (algebraMap (K k H) H) = augI S := by
  rw [augJ, Ideal.map_span, ← Set.image_comp]
  rfl

noncomputable def ψ (N : Submodule ℤ (CharLat k H)) :
    K k H →ₐ[k] AddMonoidAlgebra k (CharLat k H ⧸ N) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k N.mkQ.toAddMonoidHom).comp
    (AlgEquiv.ofInjective (φ k H) φ_injective).symm.toAlgHom

theorem ψ_glK (N : Submodule ℤ (CharLat k H)) (m : CharLat k H) :
    ψ N (glK m) = AddMonoidAlgebra.single (N.mkQ m) 1 := by
  have h1 : (AlgEquiv.ofInjective (φ k H) φ_injective) (AddMonoidAlgebra.single m 1) = glK m := by
    apply Subtype.ext
    rw [AlgEquiv.ofInjective_apply, φ_single, one_smul]
    rfl
  have h2 : (AlgEquiv.ofInjective (φ k H) φ_injective).symm (glK m) =
      AddMonoidAlgebra.single m 1 := by
    rw [← h1, AlgEquiv.symm_apply_apply]
  change AddMonoidAlgebra.mapDomainAlgHom k k N.mkQ.toAddMonoidHom
    ((AlgEquiv.ofInjective (φ k H) φ_injective).symm (glK m)) = _
  rw [h2, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem augJ_le_ker (N : Submodule ℤ (CharLat k H)) :
    augJ (N : Set (CharLat k H)) ≤ RingHom.ker (ψ N) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one]
  change ψ N (glK m) - 1 = 0
  rw [ψ_glK, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hm,
    AddMonoidAlgebra.one_def,
    sub_self]

theorem mem_of_sub_one_mem_augI [Algebra.FiniteType k H] (N : Submodule ℤ (CharLat k H))
    (m : CharLat k H) (hm : gl m - 1 ∈ augI (N : Set (CharLat k H))) : m ∈ N := by
  have : Module.FaithfullyFlat (K k H) H := faithfullyFlat_K
  have hJ : glK m - 1 ∈ augJ (N : Set (CharLat k H)) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := H) (augJ (N : Set (CharLat k H))),
      Ideal.mem_comap, map_augJ, map_sub, map_one]
    exact hm
  have h0 : ψ N (glK m - 1) = 0 := augJ_le_ker N hJ
  rw [map_sub, map_one, ψ_glK, AddMonoidAlgebra.one_def, sub_eq_zero] at h0
  have : N.mkQ m = 0 :=
    (Finsupp.single_left_inj one_ne_zero).mp (congrArg AddMonoidAlgebra.coeff h0)
  rw [Submodule.mkQ_apply] at this
  exact (Submodule.Quotient.mk_eq_zero N).mp this

theorem moduleFinite_charLat [Algebra.FiniteType k H] : Module.Finite ℤ (CharLat k H) := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let e : Submodule ℤ (CharLat k H) ↪o Ideal H :=
    OrderEmbedding.ofMapLEIff (fun N => augI (N : Set (CharLat k H))) fun N₁ N₂ =>
      ⟨fun h m hm => mem_of_sub_one_mem_augI N₂ m (h (sub_one_mem_augI hm)),
        fun h => augI_mono h⟩
  have : WellFoundedGT (Submodule ℤ (CharLat k H)) := e.strictMono.wellFoundedGT
  have : IsNoetherian ℤ (CharLat k H) := isNoetherian_mk inferInstance
  infer_instance

theorem ringKrullDim_K [Module.Free ℤ (CharLat k H)] [Module.Finite ℤ (CharLat k H)] :
    ringKrullDim (K k H) = Module.finrank ℤ (CharLat k H) := by
  set r := Module.finrank ℤ (CharLat k H)
  let b : Module.Basis (Fin r) ℤ (CharLat k H) := Module.finBasis ℤ (CharLat k H)
  let e : CharLat k H ≃+ (Fin r → ℤ) := b.equivFun.toAddEquiv
  have h1 : ringKrullDim (K k H) = ringKrullDim (AddMonoidAlgebra k (CharLat k H)) :=
    ringKrullDim_eq_of_ringEquiv (AlgEquiv.ofInjective (φ k H) φ_injective).symm.toRingEquiv
  have h2 : ringKrullDim (AddMonoidAlgebra k (CharLat k H)) =
      ringKrullDim (AddMonoidAlgebra k (Fin r → ℤ)) :=
    ringKrullDim_eq_of_ringEquiv (AddMonoidAlgebra.domCongr k k e).toRingEquiv
  rw [h1, h2, AddMonoidAlgebra.ringKrullDim_pi_fin_int_eq]

theorem finrank_le_ringKrullDim [Algebra.FiniteType k H] [Module.Free ℤ (CharLat k H)]
    [Module.Finite ℤ (CharLat k H)] :
    (Module.finrank ℤ (CharLat k H) : WithBot ℕ∞) ≤ ringKrullDim H := by
  have : Module.FaithfullyFlat (K k H) H := faithfullyFlat_K
  rw [← ringKrullDim_K (k := k) (H := H)]
  exact ringKrullDim_le_of_faithfullyFlat (K k H) H

end GroupAlgebra

end CharacterLattice

end SchemeTheory.HopfGroupLike

namespace HopfAlgebra

universe u v w

open SchemeTheory.HopfGroupLike
open SchemeTheory.HopfGroupLike.CharacterLattice

theorem free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
    (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (h : ℕ)
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H)) :
    Module.Free ℤ (Additive (GroupLike k H)) ∧ Module.Finite ℤ (Additive (GroupLike k H)) ∧
      Module.finrank ℤ (Additive (GroupLike k H)) ≤ h := by
  have : Algebra.FiniteType k H := finiteType k H h hsm
  have : IsReduced H := isReduced k H h hsm
  have hfin : Module.Finite ℤ (CharLat k H) := moduleFinite_charLat
  have : IsMulTorsionFree (GroupLike k H) := isMulTorsionFree
  have : HasUniqueRoots (GroupLike k H) :=
    ⟨fun _ hn a b hab => eq_of_pow_eq_pow_of_commute hn (Commute.all a b) hab⟩
  have hfree : Module.Free ℤ (CharLat k H) := Module.free_of_finite_type_torsion_free'
  refine ⟨hfree, hfin, ?_⟩
  have h1 := finrank_le_ringKrullDim (k := k) (H := H)
  have h2 := ringKrullDim_le k H h hsm
  exact_mod_cast h1.trans h2

end HopfAlgebra
end

end Src_DotTwoGroupLikePort09

section Src_DotTwoIdentityNYLL05

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace IdentityComponentFiniteIndex

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  TopologicalSpace

noncomputable section

universe u

namespace P2mIdentityComponent

section Maps

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
  (LN : RelativeGroupLaw k gN)


def const {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    SchemeHomOver t gN :=
  GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) s
@[local simp]
theorem const_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    (const t s).1 = t ≫ s.1 := rfl

theorem const_pt (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : const (𝟙 (Spec (CommRingCat.of k))) s = s :=
  Subtype.ext (Category.id_comp _)

theorem const_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (const t s) = const t' s :=
  Subtype.ext (by simp [← hψ])

theorem const_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    const t (LN.mul (𝟙 (Spec (CommRingCat.of k))) s s') = LN.mul t (const t s) (const t s') :=
  LN.mul_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t) s s'

theorem const_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    const t (LN.one (𝟙 (Spec (CommRingCat.of k)))) = LN.one t :=
  LN.one_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) =
      LN.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := LN.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) *
      GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    change LN.mul t' _ _ = LN.one t'
    rw [← LN.mul_natural t t' ψ hψ, LN.inv_mul_cancel, LN.one_natural]
  exact eq_inv_of_mul_eq_one_left h

def transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N ⟶ N :=
  (LN.mul gN (const gN s) RelativeGroupLaw.idPoint).1

theorem comp_transl {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : x.1 ≫ transl LN s = (LN.mul t (const t s) x).1 := by
  have h := LN.mul_natural gN t x.1 x.2 (const gN s) RelativeGroupLaw.idPoint
  have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (const gN s) = const t s :=
    const_transition gN t x.1 x.2 s
  have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) = x :=
    Subtype.ext (Category.comp_id _)
  rw [h1, h2] at h
  exact congrArg Subtype.val h

theorem transl_one : transl LN (LN.one (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 N := by
  have h := comp_transl LN (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) (LN.one (𝟙 (Spec (CommRingCat.of k))))
  rw [const_one, LN.one_mul] at h
  simpa using h

theorem transl_comp (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s ≫ transl LN s' = transl LN (LN.mul (𝟙 (Spec (CommRingCat.of k))) s' s) := by
  have h := comp_transl LN (LN.mul gN (const gN s) RelativeGroupLaw.idPoint) s'
  rw [← LN.mul_assoc, ← const_mul] at h
  exact h

scoped instance isIso_transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : IsIso (transl LN s) := by
  let := LN.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  refine ⟨⟨transl LN (LN.inv (𝟙 (Spec (CommRingCat.of k))) s), ?_, ?_⟩⟩
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) s = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.inv_mul_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) s (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.mul_inv_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]

abbrev clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N := x.1 (IsLocalRing.closedPoint k)

theorem transl_clpt (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s (clpt x) = clpt (LN.mul (𝟙 (Spec (CommRingCat.of k))) s x) := by
  have h := comp_transl LN x s
  rw [const_pt] at h
  change (x.1 ≫ transl LN s) (IsLocalRing.closedPoint k) = _
  rw [h]

theorem range_coe_eq (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : Set.range x.1 = {clpt x} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [this]; rfl
  · rintro rfl; exact ⟨_, rfl⟩

def invN : N ⟶ N := (LN.inv gN RelativeGroupLaw.idPoint).1

theorem comp_invN {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN) :
    x.1 ≫ invN LN = (LN.inv t x).1 := by
  have h := inv_natural LN gN t x.1 x.2 RelativeGroupLaw.idPoint
  have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) = x :=
    Subtype.ext (Category.comp_id _)
  rw [h2] at h
  exact congrArg Subtype.val h

theorem invN_invN : invN LN ≫ invN LN = 𝟙 N := by
  let := LN.pointGroup gN
  have h := comp_invN LN (LN.inv gN RelativeGroupLaw.idPoint)
  rw [show LN.inv gN (LN.inv gN RelativeGroupLaw.idPoint) = RelativeGroupLaw.idPoint from
    inv_inv (RelativeGroupLaw.idPoint : SchemeHomOver gN gN)] at h
  exact h

scoped instance isIso_invN : IsIso (invN LN) := ⟨⟨invN LN, invN_invN LN, invN_invN LN⟩⟩

theorem invN_clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : invN LN (clpt x) = clpt (LN.inv (𝟙 (Spec (CommRingCat.of k))) x) := by
  change (x.1 ≫ invN LN) (IsLocalRing.closedPoint k) = _
  rw [comp_invN]

end Maps

section Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

theorem image_mem_irreducibleComponents (h : α ≃ₜ β) {Z : Set α}
    (hZ : Z ∈ irreducibleComponents α) : h '' Z ∈ irreducibleComponents β := by
  refine ⟨hZ.1.image h h.continuous.continuousOn, fun W hW hZW => ?_⟩
  have h1 : IsIrreducible (h.symm '' W) := hW.image h.symm h.symm.continuous.continuousOn
  have h2 : Z ⊆ h.symm '' W := by
    intro z hz
    exact ⟨h z, hZW ⟨z, hz, rfl⟩, h.symm_apply_apply z⟩
  have h3 : h.symm '' W ⊆ Z := hZ.2 h1 h2
  intro w hw
  exact ⟨h.symm w, h3 ⟨w, hw, rfl⟩, h.apply_symm_apply w⟩

end Topology

section Component

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}

open AlgebraicGeometry.Scheme.IdealSheafData

abbrev redSub (Z : Closeds N) : Scheme.{u} := (vanishingIdeal Z).subscheme

abbrev redι (Z : Closeds N) : redSub Z ⟶ N := (vanishingIdeal Z).subschemeι

scoped instance isReduced_redSub (Z : Closeds N) : IsReduced (redSub Z) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker Z).1

theorem range_redι (Z : Closeds N) : Set.range (redι Z) = (Z : Set N) := by
  rw [range_subschemeι]
  rfl

def redLift (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) : T ⟶ redSub Z :=
  IsClosedImmersion.lift (redι Z) f (by
    rw [ker_subschemeι]
    exact (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker
      Z).2 f hf)
@[simp]
theorem redLift_ι (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) : redLift Z f hf ≫ redι Z = f :=
  IsClosedImmersion.lift_fac _ _ _

@[simp]
theorem redLift_ι_assoc (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    redLift Z f hf ≫ redι Z ≫ hᵣ = f ≫ hᵣ := by
  rw [← Category.assoc, redLift_ι] <;> simp only [Category.assoc]

theorem irreducibleSpace_redSub {Z : Closeds N} (hZ : IsIrreducible (Z : Set N)) :
    IrreducibleSpace (redSub Z) := by
  have h : IsIrreducible (Set.range (redι Z)) := by rwa [range_redι]
  have e : Set.range (redι Z) ≃ₜ redSub Z :=
    ((redι Z).isEmbedding.toHomeomorph).symm
  have := Subtype.irreducibleSpace h
  exact e.irreducibleSpace_iff.mp inferInstance

theorem isIntegral_redSub {Z : Closeds N} (hZ : IsIrreducible (Z : Set N)) :
    IsIntegral (redSub Z) := by
  have := irreducibleSpace_redSub hZ
  exact isIntegral_of_irreducibleSpace_of_isReduced (redSub Z)

def ratLift (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    (hs : clpt s ∈ (Z : Set N)) :
    Spec (CommRingCat.of k) ⟶ redSub Z :=
  redLift Z s.1 (by rw [range_coe_eq]; exact Set.singleton_subset_iff.mpr hs)
@[simp]
theorem ratLift_ι (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    (hs : clpt s ∈ (Z : Set N)) : ratLift Z s hs ≫ redι Z = s.1 :=
  redLift_ι _ _ _

@[simp]
theorem ratLift_ι_assoc (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    (hs : clpt s ∈ (Z : Set N)) {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    ratLift Z s hs ≫ redι Z ≫ hᵣ = s.1 ≫ hᵣ := by
  rw [← Category.assoc, ratLift_ι] <;> simp only [Category.assoc]

theorem ratLift_over (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    (hs : clpt s ∈ (Z : Set N)) : ratLift Z s hs ≫ redι Z ≫ gN = 𝟙 _ := by
  rw [ratLift_ι_assoc, s.2]

end Component

section Mul

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
  (LN : RelativeGroupLaw k gN)


def mulMap (C₁ C₂ : Closeds N) : pullback (redι C₁ ≫ gN) (redι C₂ ≫ gN) ⟶ N :=
  (LN.mul (pullback.fst (redι C₁ ≫ gN) (redι C₂ ≫ gN) ≫ redι C₁ ≫ gN)
    ⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ redι C₂, by simpa using pullback.condition.symm⟩).1

theorem lift_mulMap (C₁ C₂ : Closeds N) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (a : T ⟶ redSub C₁) (b : T ⟶ redSub C₂) (ha : a ≫ redι C₁ ≫ gN = t)
    (hb : b ≫ redι C₂ ≫ gN = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ mulMap LN C₁ C₂ =
      (LN.mul t ⟨a ≫ redι C₁, by simpa using ha⟩ ⟨b ≫ redι C₂, by simpa using hb⟩).1 := by
  have hψ : pullback.lift a b (ha.trans hb.symm) ≫
      (pullback.fst (redι C₁ ≫ gN) (redι C₂ ≫ gN) ≫ redι C₁ ≫ gN) = t := by
    rw [pullback.lift_fst_assoc, ha]
  have hnat := LN.mul_natural _ t (pullback.lift a b (ha.trans hb.symm)) hψ
    ⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ redι C₂, by simpa using pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩ : SchemeHomOver _ gN) =
      ⟨a ≫ redι C₁, by simpa using ha⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.snd _ _ ≫ redι C₂, by simpa using pullback.condition.symm⟩ :
        SchemeHomOver _ gN) =
      ⟨b ≫ redι C₂, by simpa using hb⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_snd])
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

theorem one_mem_range_mulMap (C₁ C₂ : Closeds N) (e₁ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (C₁ : Set N))
    (e₂ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (C₂ : Set N)) :
    clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ Set.range (mulMap LN C₁ C₂) := by
  let a : Spec (CommRingCat.of k) ⟶ redSub C₁ := ratLift C₁ (LN.one (𝟙 (Spec (CommRingCat.of k)))) e₁
  let b : Spec (CommRingCat.of k) ⟶ redSub C₂ := ratLift C₂ (LN.one (𝟙 (Spec (CommRingCat.of k)))) e₂
  have ha : a ≫ redι C₁ ≫ gN = (𝟙 (Spec (CommRingCat.of k))) := ratLift_over _ _ _
  have hb : b ≫ redι C₂ ≫ gN = (𝟙 (Spec (CommRingCat.of k))) := ratLift_over _ _ _
  have hj := lift_mulMap LN C₁ C₂ (𝟙 (Spec (CommRingCat.of k))) a b ha hb
  have h1 : (⟨a ≫ redι C₁, by simpa using ha⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) = LN.one (𝟙 (Spec (CommRingCat.of k))) :=
    Subtype.ext (ratLift_ι _ _ _)
  have h2 : (⟨b ≫ redι C₂, by simpa using hb⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) = LN.one (𝟙 (Spec (CommRingCat.of k))) :=
    Subtype.ext (ratLift_ι _ _ _)
  rw [h1, h2, LN.mul_one] at hj
  exact ⟨pullback.lift a b (ha.trans hb.symm) (IsLocalRing.closedPoint k),
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ N => f (IsLocalRing.closedPoint k)) hj⟩

variable [IsAlgClosed k] [LocallyOfFiniteType gN]

scoped instance isIntegral_pullback_redι (C₁ C₂ : Closeds N) [Fact (IsIrreducible (C₁ : Set N))]
    [Fact (IsIrreducible (C₂ : Set N))] : IsIntegral (pullback (redι C₁ ≫ gN) (redι C₂ ≫ gN)) := by
  have : IsIntegral (redSub C₁) := isIntegral_redSub (Fact.out : IsIrreducible (C₁ : Set N))
  have : IsIntegral (redSub C₂) := isIntegral_redSub (Fact.out : IsIrreducible (C₂ : Set N))
  have : GeometricallyIntegral (redι C₁ ≫ gN) :=
    AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed _
  have : IsLocallyNoetherian (redSub C₂) := LocallyOfFiniteType.isLocallyNoetherian (redι C₂ ≫ gN)
  infer_instance

theorem isIrreducible_range_mulMap (C₁ C₂ : Closeds N) (h₁ : IsIrreducible (C₁ : Set N))
    (h₂ : IsIrreducible (C₂ : Set N)) : IsIrreducible (Set.range (mulMap LN C₁ C₂)) := by
  have : Fact (IsIrreducible (C₁ : Set N)) := ⟨h₁⟩
  have : Fact (IsIrreducible (C₂ : Set N)) := ⟨h₂⟩
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (mulMap LN C₁ C₂).continuous.continuousOn

end Mul

section IdComp

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)


def idComp : Closeds G :=
  ⟨irreducibleComponent (clpt (L.one (𝟙 (Spec (CommRingCat.of k))))), isClosed_irreducibleComponent⟩

omit [IsAlgClosed k] [LocallyOfFiniteType f] in
theorem idComp_mem : (idComp L : Set G) ∈ irreducibleComponents G :=
  irreducibleComponent_mem_irreducibleComponents _

omit [IsAlgClosed k] [LocallyOfFiniteType f] in
theorem one_mem_idComp : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (idComp L : Set G) :=
  mem_irreducibleComponent

omit [IsAlgClosed k] [LocallyOfFiniteType f] in
theorem isIrreducible_idComp : IsIrreducible (idComp L : Set G) :=
  isIrreducible_irreducibleComponent

theorem eq_idComp_of_one_mem {Z : Set G} (hZ : Z ∈ irreducibleComponents G)
    (he : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ Z) : Z = idComp L :=
  GoodReductionJacobian.RelativeGroupLaw.eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
    k L (L.one (𝟙 (Spec (CommRingCat.of k)))) hZ (idComp_mem L) he (one_mem_idComp L)

theorem subset_idComp_of_isIrreducible {W : Set G} (hW : IsIrreducible W)
    (he : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ W) : W ⊆ idComp L := by
  obtain ⟨Z, hZ, hWZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hW
  rw [← eq_idComp_of_one_mem L hZ (hWZ he)]
  exact hWZ

theorem exists_clpt_mem_of_isClosed {Z : Set G} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, clpt s ∈ Z := by
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, hzZ, hz⟩ := nonempty_inter_closedPoints hne hZ.isLocallyClosed
  refine ⟨(pointEquivClosedPoint f).symm ⟨z, hz⟩, ?_⟩
  have h := congrArg Subtype.val ((pointEquivClosedPoint f).apply_symm_apply ⟨z, hz⟩)
  simp only [pointEquivClosedPoint_apply_coe] at h
  change ((pointEquivClosedPoint f).symm ⟨z, hz⟩).1 (IsLocalRing.closedPoint k) ∈ Z
  rw [h]; exact hzZ

theorem disjoint_idComp_of_ne {Z : Set G} (hZ : Z ∈ irreducibleComponents G) (hne : Z ≠ idComp L) :
    Disjoint Z (idComp L : Set G) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  have hcl : IsClosed (Z ∩ (idComp L : Set G)) :=
    (isClosed_of_mem_irreducibleComponents _ hZ).inter (idComp L).2
  obtain ⟨s, hs⟩ := exists_clpt_mem_of_isClosed (f := f) hcl (Set.nonempty_iff_ne_empty.mpr h)
  exact hne
    (GoodReductionJacobian.RelativeGroupLaw.eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
    k L s hZ (idComp_mem L) hs.1 hs.2)

variable [QuasiCompact f]

include f in
omit [IsAlgClosed k] in
private theorem finite_irreducibleComponents : (irreducibleComponents G).Finite := by
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian G := ⟨⟩
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

omit [QuasiCompact f] in
theorem compl_idComp_eq :
    (idComp L : Set G)ᶜ = ⋃ Z ∈ {Z ∈ irreducibleComponents G | Z ≠ idComp L}, Z := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
      mem_irreducibleComponent⟩
    intro h
    exact hx (h ▸ mem_irreducibleComponent)
  · rintro ⟨Z, ⟨hZ, hne⟩, hxZ⟩ hx
    exact Set.disjoint_left.mp (disjoint_idComp_of_ne L hZ hne) hxZ hx

theorem isOpen_idComp : IsOpen (idComp L : Set G) := by
  rw [← isClosed_compl_iff, compl_idComp_eq L]
  refine Set.Finite.isClosed_biUnion ((finite_irreducibleComponents (f := f)).subset fun Z hZ =>
    hZ.1)
    fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

theorem isClopen_idComp : IsClopen (idComp L : Set G) := ⟨(idComp L).2, isOpen_idComp L⟩

def U₀ : G.Opens := ⟨idComp L, isOpen_idComp L⟩

abbrev G₀ : Scheme.{u} := (U₀ L : Scheme.{u})

abbrev ι₀ : G₀ L ⟶ G := (U₀ L).ι

abbrev f₀ : G₀ L ⟶ Spec (CommRingCat.of k) := ι₀ L ≫ f

theorem range_ι₀ : Set.range (ι₀ L) = (idComp L : Set G) := (U₀ L).range_ι

theorem ι₀_apply_mem (a : G₀ L) : ι₀ L a ∈ (idComp L : Set G) := by
  rw [← range_ι₀ L]; exact ⟨a, rfl⟩

scoped instance irreducibleSpace_G₀ : IrreducibleSpace (G₀ L) := by
  have h : IsIrreducible (Set.range (ι₀ L)) := by rw [range_ι₀]; exact isIrreducible_idComp L
  have e : Set.range (ι₀ L) ≃ₜ G₀ L := ((ι₀ L).isEmbedding.toHomeomorph).symm
  have := Subtype.irreducibleSpace h
  exact e.irreducibleSpace_iff.mp inferInstance

scoped instance isClosedImmersion_ι₀ : IsClosedImmersion (ι₀ L) :=
  .of_isPreimmersion _ (by rw [range_ι₀]; exact (idComp L).2)

theorem range_ι₀_eq_connectedComponent :
    Set.range (ι₀ L) = connectedComponent (clpt (L.one (𝟙 (Spec (CommRingCat.of k))))) := by
  rw [range_ι₀]
  refine Set.Subset.antisymm ?_ ?_
  · exact (isIrreducible_idComp L).isConnected.isPreconnected.subset_connectedComponent
      (one_mem_idComp L)
  · exact (isClopen_idComp L).connectedComponent_subset (one_mem_idComp L)

end IdComp

section Law

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


def toG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t f :=
  ⟨x.1 ≫ ι₀ L, by rw [Category.assoc]; exact x.2⟩
@[local simp]
theorem toG_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (f₀ L)) :
    (toG L x).1 = x.1 ≫ ι₀ L := rfl

theorem toG_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Injective (toG L (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (ι₀ L)).mp (congrArg Subtype.val h))

theorem toG_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (f₀ L)) :
    toG L (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toG L x) :=
  Subtype.ext (Category.assoc _ _ _)

def liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t f)
    (hy : Set.range y.1 ⊆ (idComp L : Set G)) : SchemeHomOver t (f₀ L) :=
  ⟨IsOpenImmersion.lift (ι₀ L) y.1 (by rw [range_ι₀]; exact hy), by
    rw [IsOpenImmersion.lift_fac_assoc]; exact y.2⟩
@[local simp]
theorem toG_liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (y : SchemeHomOver t f)
    (hy : Set.range y.1 ⊆ (idComp L : Set G)) : toG L (liftPt L y hy) = y :=
  Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

def M : pullback (f₀ L) (f₀ L) ⟶ G :=
  (L.mul (pullback.fst (f₀ L) (f₀ L) ≫ f₀ L)
    ⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩).1

theorem lift_M {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (a b : T ⟶ G₀ L) (ha : a ≫ f₀ L = t) (hb : b ≫ f₀ L = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ M L =
      (L.mul t ⟨a ≫ ι₀ L, by simpa using ha⟩ ⟨b ≫ ι₀ L, by simpa using hb⟩).1 := by
  have hψ : pullback.lift a b (ha.trans hb.symm) ≫ (pullback.fst (f₀ L) (f₀ L) ≫ f₀ L) = t := by
    rw [pullback.lift_fst_assoc, ha]
  have hnat := L.mul_natural _ t (pullback.lift a b (ha.trans hb.symm)) hψ
    ⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.fst _ _ ≫ ι₀ L, Category.assoc _ _ _⟩ : SchemeHomOver _ f) =
      ⟨a ≫ ι₀ L, by simpa using ha⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.snd _ _ ≫ ι₀ L, by simpa using pullback.condition.symm⟩ : SchemeHomOver _ f) =
      ⟨b ≫ ι₀ L, by simpa using hb⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_snd])
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

abbrev A : Scheme.{u} := redSub (idComp L)

abbrev ιA : A L ⟶ G := redι (idComp L)

def j : A L ⟶ G₀ L :=
  IsOpenImmersion.lift (ι₀ L) (ιA L) (by rw [range_ι₀, range_redι])
@[simp]
theorem j_ι₀ : j L ≫ ι₀ L = ιA L := IsOpenImmersion.lift_fac _ _ _

@[simp]
theorem j_ι₀_assoc {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    j L ≫ ι₀ L ≫ hᵣ = ιA L ≫ hᵣ := by
  rw [← Category.assoc, j_ι₀] <;> simp only [Category.assoc]

theorem range_j : Set.range (j L) = Set.univ := by
  refine Set.eq_univ_of_forall fun u => ?_
  have hu : ι₀ L u ∈ Set.range (ιA L) := by rw [range_redι]; exact ι₀_apply_mem L u
  obtain ⟨a, ha⟩ := hu
  refine ⟨a, (ι₀ L).isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, j_ι₀, ha]

def φ : pullback (ιA L ≫ f) (ιA L ≫ f) ⟶ pullback (f₀ L) (f₀ L) :=
  pullback.map _ _ _ _ (j L) (j L) (𝟙 _)
    (by rw [Category.comp_id, f₀, ← Category.assoc, j_ι₀])
    (by rw [Category.comp_id, f₀, ← Category.assoc, j_ι₀])

theorem range_φ : Set.range (φ L) = Set.univ := by
  rw [φ, Scheme.Pullback.range_map, range_j]
  simp only [Set.preimage_univ, Set.inter_self]

theorem φ_M : φ L ≫ M L = mulMap L (idComp L) (idComp L) := by
  have hφ : φ L = pullback.lift (pullback.fst _ _ ≫ j L) (pullback.snd _ _ ≫ j L)
      (by simp only [Category.assoc, j_ι₀_assoc]; exact pullback.condition) := by
    apply pullback.hom_ext <;> simp [φ]
  have ha : (pullback.fst (ιA L ≫ f) (ιA L ≫ f) ≫ j L) ≫ f₀ L =
      pullback.fst (ιA L ≫ f) (ιA L ≫ f) ≫ ιA L ≫ f := by
    rw [Category.assoc, ← Category.assoc (j L), j_ι₀]
  have hb : (pullback.snd (ιA L ≫ f) (ιA L ≫ f) ≫ j L) ≫ f₀ L =
      pullback.fst (ιA L ≫ f) (ιA L ≫ f) ≫ ιA L ≫ f := by
    rw [Category.assoc, ← Category.assoc (j L), j_ι₀]; exact pullback.condition.symm
  rw [hφ, lift_M L _ _ _ ha hb]
  change _ = (L.mul _ _ _).1
  congr 2
  · apply Subtype.ext
    change (pullback.fst (ιA L ≫ f) (ιA L ≫ f) ≫ j L) ≫ ι₀ L = pullback.fst _ _ ≫ redι (idComp L)
    rw [Category.assoc, j_ι₀]
  · apply Subtype.ext
    change (pullback.snd (ιA L ≫ f) (ιA L ≫ f) ≫ j L) ≫ ι₀ L = pullback.snd _ _ ≫ redι (idComp L)
    rw [Category.assoc, j_ι₀]

theorem range_M_subset : Set.range (M L) ⊆ (idComp L : Set G) := by
  have h1 : Set.range (M L) = Set.range (φ L ≫ M L) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_φ, Set.image_univ]
  rw [h1, φ_M]
  exact subset_idComp_of_isIrreducible L
    (isIrreducible_range_mulMap L _ _ (isIrreducible_idComp L) (isIrreducible_idComp L))
    (one_mem_range_mulMap L _ _ (one_mem_idComp L) (one_mem_idComp L))

theorem range_mul_toG_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    Set.range (L.mul t (toG L x) (toG L y)).1 ⊆ (idComp L : Set G) := by
  have h : (L.mul t (toG L x) (toG L y)).1 = pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ M L := by
    rw [lift_M L t x.1 y.1 x.2 y.2]; rfl
  rw [h, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans (range_M_subset L)

omit [QuasiCompact f] [IsAlgClosed k] [LocallyOfFiniteType f] in
theorem range_one_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    Set.range (L.one t).1 ⊆ (idComp L : Set G) := by
  rw [← const_one L t, const_coe, Scheme.Hom.comp_base, TopCat.coe_comp]
  refine (Set.range_comp_subset_range _ _).trans ?_
  rw [range_coe_eq]
  exact Set.singleton_subset_iff.mpr (one_mem_idComp L)

theorem range_ι₀_invN_subset : Set.range (ι₀ L ≫ invN L) ⊆ (idComp L : Set G) := by
  let h : G ≃ₜ G := (invN L).homeomorph
  have h1 : h '' (idComp L : Set G) ∈ irreducibleComponents G :=
    image_mem_irreducibleComponents h (idComp_mem L)
  have h2 : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ h '' (idComp L : Set G) := by
    refine ⟨clpt (L.one (𝟙 (Spec (CommRingCat.of k)))), one_mem_idComp L, ?_⟩
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    change invN L (clpt (L.one (𝟙 (Spec (CommRingCat.of k))))) = _
    rw [invN_clpt, show L.inv (𝟙 (Spec (CommRingCat.of k))) (L.one (𝟙 (Spec (CommRingCat.of k)))) = L.one (𝟙 (Spec (CommRingCat.of k))) from inv_one]
  have h3 := eq_idComp_of_one_mem L h1 h2
  rintro _ ⟨a, rfl⟩
  rw [← h3]
  exact ⟨ι₀ L a, ι₀_apply_mem L a, rfl⟩

theorem range_inv_toG_subset {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (f₀ L)) :
    Set.range (L.inv t (toG L x)).1 ⊆ (idComp L : Set G) := by
  rw [← comp_invN L (toG L x), toG_coe, Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans (range_ι₀_invN_subset L)

def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t (f₀ L) :=
  liftPt L (L.mul t (toG L x) (toG L y)) (range_mul_toG_subset L t x y)

theorem toG_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    toG L (mulPt L t x y) = L.mul t (toG L x) (toG L y) :=
  toG_liftPt _ _ _

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : SchemeHomOver t (f₀ L) :=
  liftPt L (L.one t) (range_one_subset L t)

theorem toG_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toG L (onePt L t) = L.one t :=
  toG_liftPt _ _ _

def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (f₀ L)) :
    SchemeHomOver t (f₀ L) :=
  liftPt L (L.inv t (toG L x)) (range_inv_toG_subset L t x)

theorem toG_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (f₀ L)) : toG L (invPt L t x) = L.inv t (toG L x) :=
  toG_liftPt _ _ _

def law₀ : RelativeGroupLaw k (f₀ L) where
  mul t x y := mulPt L t x y
  one t := onePt L t
  inv t x := invPt L t x
  mul_assoc t x y z := by
    apply toG_injective L
    simp only [toG_mulPt]
    exact L.mul_assoc t _ _ _
  one_mul t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_onePt]
    exact L.one_mul t _
  mul_one t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_onePt]
    exact L.mul_one t _
  inv_mul_cancel t x := by
    apply toG_injective L
    simp only [toG_mulPt, toG_invPt, toG_onePt]
    exact L.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply toG_injective L
    rw [toG_transition]
    simp only [toG_mulPt]
    rw [L.mul_natural t t' ψ hψ, toG_transition, toG_transition]

theorem toG_law₀_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (f₀ L)) :
    toG L ((law₀ L).mul t x y) = L.mul t (toG L x) (toG L y) :=
  toG_mulPt L t x y

theorem hom_ι₀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (f₀ L)) :
    NeronModelInfra.schemeHomOverComp ((law₀ L).mul t x y) (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f))
        (NeronModelInfra.schemeHomOverComp y (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f)) :=
  toG_law₀_mul L t x y

theorem isCommutative_law₀ (hc : L.IsCommutative) : (law₀ L).IsCommutative := by
  intro T t x y
  apply toG_injective L
  rw [toG_law₀_mul, toG_law₀_mul]
  exact hc t _ _

end Law

section FiniteIndex

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)


omit [QuasiCompact f] in
theorem clpt_mul_inv_mem_idComp (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {Z : Set G}
    (hZ : Z ∈ irreducibleComponents G) (hx : clpt x ∈ Z) (hs : clpt s ∈ Z) :
    clpt (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) ∈ (idComp L : Set G) := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let h : G ≃ₜ G := (transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s)).homeomorph
  have h1 : h '' Z ∈ irreducibleComponents G := image_mem_irreducibleComponents h hZ
  have h2 : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ h '' Z := by
    refine ⟨clpt s, hs, ?_⟩
    change transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s) (clpt s) = _
    rw [transl_clpt, show L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) s = L.one (𝟙 (Spec (CommRingCat.of k))) from inv_mul_cancel s]
  have h3 : h '' Z = idComp L := eq_idComp_of_one_mem L h1 h2
  have h4 : clpt (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) = h (clpt x) := by
    change _ = transl L (L.inv (𝟙 (Spec (CommRingCat.of k))) s) (clpt x)
    rw [transl_clpt]
  rw [h4, ← h3]
  exact ⟨clpt x, hx, rfl⟩

theorem exists_finite_cosets :
    ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (f₀ L),
        x = L.mul (𝟙 (Spec (CommRingCat.of k))) s (NeronModelInfra.schemeHomOverComp a (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f))
          := by
  classical
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  have : Finite (irreducibleComponents G) := (finite_irreducibleComponents (f := f)).to_subtype
  choose rep hrep using fun Z : irreducibleComponents G =>
    exists_clpt_mem_of_isClosed (f := f) (isClosed_of_mem_irreducibleComponents _ Z.2)
      Z.2.1.nonempty
  refine ⟨Set.range rep, Set.finite_range rep, fun x => ?_⟩
  let Z : irreducibleComponents G :=
    ⟨irreducibleComponent (clpt x), irreducibleComponent_mem_irreducibleComponents _⟩
  let s := rep Z
  have hy : clpt (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) ∈ (idComp L : Set G) :=
    clpt_mul_inv_mem_idComp L x s Z.2 mem_irreducibleComponent (hrep Z)
  let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (f₀ L) :=
    liftPt L (L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x) (by
      rw [range_coe_eq]; exact Set.singleton_subset_iff.mpr hy)
  refine ⟨s, ⟨Z, rfl⟩, a, ?_⟩
  have ha : NeronModelInfra.schemeHomOverComp a (⟨ι₀ L, rfl⟩ : SchemeHomOver (f₀ L) f) =
      L.mul (𝟙 (Spec (CommRingCat.of k))) (L.inv (𝟙 (Spec (CommRingCat.of k))) s) x :=
    toG_liftPt L _ _
  rw [ha]
  change x = s * (s⁻¹ * x)
  rw [mul_inv_cancel_left]

end FiniteIndex

end P2mIdentityComponent

end
end IdentityComponentFiniteIndex
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open IdentityComponentFiniteIndex.P2mIdentityComponent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  TopologicalSpace

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

theorem exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) :
    ∃ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) (L₀ : RelativeGroupLaw k (i ≫ f)),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧ IrreducibleSpace G₀ ∧
      Set.range i =
        connectedComponent ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      (L.IsCommutative → L₀.IsCommutative) ∧
      ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
          ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
            x = L.mul (𝟙 (Spec (CommRingCat.of k))) s
              (NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  obtain ⟨S, hS, hcos⟩ := exists_finite_cosets L
  exact ⟨G₀ L, ι₀ L, law₀ L, inferInstance, inferInstance, inferInstance,
    range_ι₀_eq_connectedComponent L, fun t x y => hom_ι₀ L t x y, isCommutative_law₀ L,
    S, hS, hcos⟩
end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoIdentityNYLL05

section Src_DotTwoImageNYLL05

section

namespace AbelianVarieties.NOSProofs.TranslationAutomorphisms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace Translations

variable {k : Type u} [CommRing k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L :
    RelativeGroupLaw k f)

abbrev idPt (f : G ⟶ Spec (CommRingCat.of k)) : SchemeHomOver f f :=
  NeronModelInfra.schemeHomOverId f

def const (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}} (t : T ⟶ Spec
    (CommRingCat.of k)) :
    SchemeHomOver t f :=
  schemeHomOverComp t (Category.comp_id t) a

@[local simp]
theorem const_coe (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) : (const a t).1 = t ≫ a.1 := rfl

theorem comp_const (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t =
      t') :
    schemeHomOverComp ψ hψ (const a t) = const a t' := by
  apply Subtype.ext
  change ψ ≫ (t ≫ a.1) = t' ≫ a.1
  rw [← Category.assoc, hψ]

def rt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f (idPt f) (const a f)).1

theorem rt_over (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : rt L a ≫ f = f :=
  (L.mul f (idPt f) (const a f)).2

theorem comp_rt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (P : SchemeHomOver t f) :
    P.1 ≫ rt L a = (L.mul t P (const a t)).1 := by
  have hP : schemeHomOverComp P.1 P.2 (idPt f) = P := Subtype.ext (Category.comp_id _)
  have := L.mul_natural f t P.1 P.2 (idPt f) (const a f)
  rw [hP, comp_const] at this
  rw [← this]
  rfl

theorem rt_mul (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    rt L a ≫ rt L b = rt L (L.mul (𝟙 _) a b) := by
  have h1 : rt L a ≫ rt L b = (L.mul f (L.mul f (idPt f) (const a f)) (const b f)).1 := by
    rw [← comp_rt L b f]; rfl
  rw [h1, L.mul_assoc]
  have h2 : L.mul f (const a f) (const b f) = const (L.mul (𝟙 _) a b) f := by
    simp only [const]
    rw [← L.mul_natural (𝟙 _) f f (Category.comp_id f)]
  rw [h2]; rfl

theorem rt_one : rt L (L.one (𝟙 _)) = 𝟙 G := by
  have : const (L.one (𝟙 (Spec (CommRingCat.of k)))) f = L.one f := L.one_natural (𝟙 _) f f
    (Category.comp_id f)
  change (L.mul f (idPt f) (const (L.one (𝟙 _)) f)).1 = 𝟙 G
  rw [this, L.mul_one]
  rfl

def rtIso (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ≅ G where
  hom := rt L a
  inv := rt L (L.inv (𝟙 _) a)
  hom_inv_id := by rw [rt_mul, L.mul_inv_cancel, rt_one]
  inv_hom_id := by rw [rt_mul, L.inv_mul_cancel, rt_one]

scoped instance (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : IsIso (rt L a) := (rtIso L
    a).isIso_hom

end Translations

end

end TranslationAutomorphisms
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.TranslationAutomorphisms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_one_comp_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R g)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) g) :
    ∃ τ : X ≅ X, τ.hom ≫ g = g ∧ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ τ.hom = a.1 := by
  refine ⟨Translations.rtIso L a, Translations.rt_over L a, ?_⟩
  change (L.one (𝟙 _)).1 ≫ Translations.rt L a = a.1
  rw [Translations.comp_rt, L.one_mul]
  change 𝟙 _ ≫ a.1 = a.1
  rw [Category.id_comp]
end
end

section

namespace AbelianVarieties.NOSProofs.GroupObjects

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory NeronModelInfra
    GoodReductionJacobian

universe u

end GroupObjects
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GroupObjects
open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory NeronModelInfra
    GoodReductionJacobian
universe u
theorem GoodReductionJacobian.RelativeGroupLaw.exists_grpObj_eq
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) :
    ∃ g : GrpObj (Over.mk f),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a b : Over.mk t ⟶ Over.mk f),
        overHomToSchemeHomOver (lift a b ≫ g.mul) =
          G.mul t (overHomToSchemeHomOver a) (overHomToSchemeHomOver b)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        overHomToSchemeHomOver (toUnit (Over.mk t) ≫ g.one) = G.one t) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : Over.mk t ⟶ Over.mk f),
        overHomToSchemeHomOver (a ≫ g.inv) = G.inv t (overHomToSchemeHomOver a)) :=
  ⟨G.grpObjOverMk, fun t a b => G.overHomToSchemeHomOver_mul t a b,
    fun t => G.overHomToSchemeHomOver_one t, fun t a => G.overHomToSchemeHomOver_inv t a⟩
end
end

section

namespace AbelianVarieties.NOSProofs.MultiplicationPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

variable {R : Type u} [CommRing R] {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

end MultiplicationPullback
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.MultiplicationPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
variable {R : Type u} [CommRing R] {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)
lemma GoodReductionJacobian.RelativeGroupLaw.inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec
    (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x) =
      LG.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  have hyz : LG.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = LG.one t' := by
    rw [← LG.mul_natural t t' ψ hψ, LG.inv_mul_cancel, LG.one_natural]
  calc GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x)
      = LG.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x)) (LG.one t') :=
        (LG.mul_one t' _).symm
    _ = LG.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x))
          (LG.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x)
            (LG.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x))) := by rw
              [LG.mul_inv_cancel]
    _ = LG.mul t' (LG.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (LG.inv t x))
          (GoodReductionJacobian.schemeHomOverComp ψ hψ x))
          (LG.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x)) := by rw [LG.mul_assoc]
    _ = LG.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by rw [hyz, LG.one_mul]
theorem GoodReductionJacobian.RelativeGroupLaw.isPullback_mul_fst
    {R : Type u} [CommRing R] {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)} (LG :
      RelativeGroupLaw R g) :
    IsPullback
      (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g,
        pullback.condition.symm⟩).1
      (pullback.fst g g) g g := by
  set A : SchemeHomOver (pullback.fst g g ≫ g) g := ⟨pullback.fst g g, rfl⟩ with hA
  set B : SchemeHomOver (pullback.fst g g ≫ g) g := ⟨pullback.snd g g, pullback.condition.symm⟩ with
    hB
  have wφ : pullback.fst g g ≫ g = (LG.mul _ A B).1 ≫ g := (LG.mul _ A B).2.symm
  have wψ : pullback.fst g g ≫ g = (LG.mul _ (LG.inv _ A) B).1 ≫ g := (LG.mul _ (LG.inv _ A)
    B).2.symm
  let φ : pullback g g ⟶ pullback g g := pullback.lift (pullback.fst g g) (LG.mul _ A B).1 wφ
  let ψ : pullback g g ⟶ pullback g g := pullback.lift (pullback.fst g g) (LG.mul _ (LG.inv _ A)
    B).1 wψ
  have hφ₁ : φ ≫ pullback.fst g g = pullback.fst g g := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd g g = (LG.mul _ A B).1 := pullback.lift_snd _ _ _
  have hψ₁ : ψ ≫ pullback.fst g g = pullback.fst g g := pullback.lift_fst _ _ _
  have hψ₂ : ψ ≫ pullback.snd g g = (LG.mul _ (LG.inv _ A) B).1 := pullback.lift_snd _ _ _
  have hφt : φ ≫ pullback.fst g g ≫ g = pullback.fst g g ≫ g := by rw [← Category.assoc, hφ₁]
  have hψt : ψ ≫ pullback.fst g g ≫ g = pullback.fst g g ≫ g := by rw [← Category.assoc, hψ₁]
  have hφA : GoodReductionJacobian.schemeHomOverComp φ hφt A = A := Subtype.ext hφ₁
  have hφB : GoodReductionJacobian.schemeHomOverComp φ hφt B = LG.mul _ A B := Subtype.ext hφ₂
  have hψA : GoodReductionJacobian.schemeHomOverComp ψ hψt A = A := Subtype.ext hψ₁
  have hψB : GoodReductionJacobian.schemeHomOverComp ψ hψt B = LG.mul _ (LG.inv _ A) B :=
    Subtype.ext hψ₂
  have h1 : φ ≫ (LG.mul _ (LG.inv _ A) B).1 = pullback.snd g g := by
    change (GoodReductionJacobian.schemeHomOverComp φ hφt (LG.mul _ (LG.inv _ A) B)).1 = B.1
    rw [LG.mul_natural _ _ φ hφt, LG.inv_natural _ _ φ hφt, hφA, hφB, ← LG.mul_assoc,
      LG.inv_mul_cancel, LG.one_mul]
  have h2 : ψ ≫ (LG.mul _ A B).1 = pullback.snd g g := by
    change (GoodReductionJacobian.schemeHomOverComp ψ hψt (LG.mul _ A B)).1 = B.1
    rw [LG.mul_natural _ _ ψ hψt, hψA, hψB, ← LG.mul_assoc, LG.mul_inv_cancel, LG.one_mul]
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, hψ₁, hφ₁]
    · rw [Category.id_comp, Category.assoc, hψ₂, h1]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, hφ₁, hψ₁]
    · rw [Category.id_comp, Category.assoc, hφ₂, h2]
  exact (IsPullback.of_hasPullback g g).flip.of_iso ⟨ψ, φ, hψφ, hφψ⟩ (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id]; exact h2.symm)
    (by rw [Iso.refl_hom, Category.comp_id]; exact hψ₁.symm)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
end
end

section

namespace AbelianVarieties.NOSProofs.ShearIsomorphisms

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

noncomputable section

namespace GoodReductionJacobian
namespace RelativeGroupLaw
open RelativeGroupLaw
namespace Shear

variable {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R))

def prG : SchemeHomOver (pullback.fst t g ≫ t) g := ⟨pullback.snd t g, pullback.condition.symm⟩

def lift (b : SchemeHomOver t g) : SchemeHomOver (pullback.fst t g ≫ t) g :=
  ⟨pullback.fst t g ≫ b.1, by rw [Category.assoc, b.2]⟩

lemma lift_eq (b : SchemeHomOver t g) :
    lift t b = GoodReductionJacobian.schemeHomOverComp (pullback.fst t g) rfl b := rfl

def shear (b : SchemeHomOver t g) : pullback t g ⟶ pullback t g :=
  pullback.lift (pullback.fst t g) (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).1
    (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).2.symm

@[local simp] lemma shear_fst (b : SchemeHomOver t g) : shear L t b ≫ pullback.fst t g =
    pullback.fst t g :=
  pullback.lift_fst _ _ _

@[local simp] lemma shear_snd (b : SchemeHomOver t g) :
    shear L t b ≫ pullback.snd t g = (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).1 :=
  pullback.lift_snd _ _ _

lemma mul_lift (b c : SchemeHomOver t g) :
    L.mul (pullback.fst t g ≫ t) (lift t b) (lift t c) = lift t (L.mul t b c) := by
  rw [lift_eq, lift_eq, lift_eq, ← L.mul_natural]

lemma shear_comp_shear (b c : SchemeHomOver t g) :
    shear L t b ≫ shear L t c = shear L t (L.mul t c b) := by
  have hψ : shear L t b ≫ pullback.fst t g ≫ t = pullback.fst t g ≫ t := by
    rw [← Category.assoc, shear_fst]
  apply pullback.hom_ext
  · simp only [Category.assoc, shear_fst]
  · simp only [Category.assoc, shear_snd]
    have nat := congrArg Subtype.val
      (L.mul_natural (pullback.fst t g ≫ t) (pullback.fst t g ≫ t) (shear L t b) hψ (lift t c) (prG
        t))
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at nat
    rw [nat]
    have h1 : GoodReductionJacobian.schemeHomOverComp (shear L t b) hψ (lift t c) = lift t c := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, lift, ← Category.assoc, shear_fst]
    have h2 : GoodReductionJacobian.schemeHomOverComp (shear L t b) hψ (prG t) =
        L.mul (pullback.fst t g ≫ t) (lift t b) (prG t) := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, prG, shear_snd]
    rw [h1, h2, ← L.mul_assoc, mul_lift]

lemma shear_one : shear L t (L.one t) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [shear_fst, Category.id_comp]
  · simp only [shear_snd, Category.id_comp]
    have : lift t (L.one t) = L.one (pullback.fst t g ≫ t) := by
      rw [lift_eq, L.one_natural]
    rw [this, L.one_mul]
    rfl

def shearIso (a : SchemeHomOver t g) : pullback t g ≅ pullback t g where
  hom := shear L t a
  inv := shear L t (L.inv t a)
  hom_inv_id := by rw [shear_comp_shear, L.inv_mul_cancel, shear_one]
  inv_hom_id := by rw [shear_comp_shear, L.mul_inv_cancel, shear_one]

end GoodReductionJacobian.RelativeGroupLaw.Shear

end

end ShearIsomorphisms
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ShearIsomorphisms
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
universe u
open GoodReductionJacobian.RelativeGroupLaw.Shear in
theorem
    GoodReductionJacobian.RelativeGroupLaw.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul
    {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t g) :
    ∃ σ : pullback t g ≅ pullback t g,
      σ.hom ≫ pullback.fst t g = pullback.fst t g ∧
      σ.hom ≫ pullback.snd t g =
        (L.mul (pullback.fst t g ≫ t) ⟨pullback.fst t g ≫ a.1, by rw [Category.assoc, a.2]⟩
          ⟨pullback.snd t g, pullback.condition.symm⟩).1 :=
  ⟨shearIso L t a, shear_fst L t a, shear_snd L t a⟩
end
end

section

namespace AbelianVarieties.NOSProofs.TranslationFormulas

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace Translation

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem inv_natural (L : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t =
      t')
    (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

end Translation

end TranslationFormulas
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.TranslationFormulas
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Translation in
theorem GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul
    (R : Type u) [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : GoodReductionJacobian.RelativeGroupLaw R f)
    (d : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    ∃ τ : A ≅ A, τ.hom ≫ f = f ∧ τ.inv ≫ f = f ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : NeronModelInfra.SchemeHomOver t f),
        x.1 ≫ τ.hom = (L.mul t x (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t)
          d)).1) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : NeronModelInfra.SchemeHomOver t f),
        x.1 ≫ τ.inv = (L.mul t x (L.inv t (GoodReductionJacobian.schemeHomOverComp t
          (Category.comp_id t) d))).1) := by
  let e : SchemeHomOver f f := ⟨𝟙 A, Category.id_comp f⟩
  let dA : SchemeHomOver f f := schemeHomOverComp f (Category.comp_id f) d
  let th : A ⟶ A := (L.mul f e dA).1
  let ti : A ⟶ A := (L.mul f e (L.inv f dA)).1
  have hth : th ≫ f = f := (L.mul f e dA).2
  have hti : ti ≫ f = f := (L.mul f e (L.inv f dA)).2
  have key : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) (y :
    SchemeHomOver f f),
      x.1 ≫ (L.mul f e y).1 = (L.mul t x (schemeHomOverComp x.1 x.2 y)).1 := by
    intro T t x y
    have h := congrArg Subtype.val (L.mul_natural f t x.1 x.2 e y)
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
    rw [h]
    have hx : schemeHomOverComp x.1 x.2 e = x := Subtype.ext (Category.comp_id _)
    rw [hx]
  have hdA : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
      schemeHomOverComp x.1 x.2 dA = schemeHomOverComp t (Category.comp_id t) d := by
    intro T t x
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, dA]
    rw [← Category.assoc, x.2]
  have hpt : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
      x.1 ≫ th = (L.mul t x (schemeHomOverComp t (Category.comp_id t) d)).1 := by
    intro T t x
    rw [key t x dA, hdA t x]
  have hpt' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
      x.1 ≫ ti = (L.mul t x (L.inv t (schemeHomOverComp t (Category.comp_id t) d))).1 := by
    intro T t x
    rw [key t x (L.inv f dA), inv_natural L f t x.1 x.2 dA, hdA t x]
  have h1 : th ≫ ti = 𝟙 A := by
    have h := hpt' f ⟨th, hth⟩
    rw [h]
    have hth' : (⟨th, hth⟩ : SchemeHomOver f f) = L.mul f e dA := rfl
    rw [hth']
    change (L.mul f (L.mul f e dA) (L.inv f dA)).1 = 𝟙 A
    rw [L.mul_assoc, L.mul_inv_cancel, L.mul_one]
  have h2 : ti ≫ th = 𝟙 A := by
    have h := hpt f ⟨ti, hti⟩
    rw [h]
    have hti' : (⟨ti, hti⟩ : SchemeHomOver f f) = L.mul f e (L.inv f dA) := rfl
    rw [hti']
    change (L.mul f (L.mul f e (L.inv f dA)) dA).1 = 𝟙 A
    rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
  exact ⟨⟨th, ti, h1, h2⟩, hth, hti, fun t x => hpt t x, fun t x => hpt' t x⟩
end
end

section

namespace AbelianVarieties.NOSProofs.KernelTorsor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace Torsor

variable {k : Type u} [CommRing k]

theorem map_one {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of
    k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (L.one t) q = LQ.one t := by
  let : Group (SchemeHomOver t fQ) := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.one t) q * NeronModelInfra.schemeHomOverComp (L.one
    t) q =
      NeronModelInfra.schemeHomOverComp (L.one t) q := by
    change LQ.mul t _ _ = _
    rw [← hq, L.one_mul]
  exact mul_eq_right.mp h

theorem map_inv {G Q : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} {fQ : Q ⟶ Spec (CommRingCat.of
    k)}
    (L : RelativeGroupLaw k f) (LQ : RelativeGroupLaw k fQ) (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.inv t x) q = LQ.inv t (NeronModelInfra.schemeHomOverComp x
      q) := by
  let : Group (SchemeHomOver t fQ) := LQ.pointGroup t
  have h : NeronModelInfra.schemeHomOverComp (L.inv t x) q * NeronModelInfra.schemeHomOverComp x q =
    1 := by
    change LQ.mul t _ _ = LQ.one t
    rw [← hq, L.inv_mul_cancel, map_one L LQ q hq]
  exact eq_inv_of_mul_eq_one_left h

theorem inv_natural {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

end Torsor

private theorem
    exists_pullback_iso_pullback_of_comp_eq_one_iff_s6aux
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    ∃ e : pullback q.1 q.1 ≅ pullback (i ≫ f) f, e.hom ≫ pullback.snd (i ≫ f) f = pullback.snd q.1
      q.1 := by
  classical
  let t : pullback q.1 q.1 ⟶ Spec (CommRingCat.of k) := pullback.snd q.1 q.1 ≫ f
  have hfst : pullback.fst q.1 q.1 ≫ f = t := by
    change _ = pullback.snd q.1 q.1 ≫ f
    calc pullback.fst q.1 q.1 ≫ f = (pullback.fst q.1 q.1 ≫ q.1) ≫ fQ := by rw [Category.assoc, q.2]
      _ = (pullback.snd q.1 q.1 ≫ q.1) ≫ fQ := by rw [pullback.condition]
      _ = pullback.snd q.1 q.1 ≫ f := by rw [Category.assoc, q.2]
  let x : SchemeHomOver t f := ⟨pullback.fst q.1 q.1, hfst⟩
  let y : SchemeHomOver t f := ⟨pullback.snd q.1 q.1, rfl⟩
  have hxy : NeronModelInfra.schemeHomOverComp x q = NeronModelInfra.schemeHomOverComp y q :=
    Subtype.ext pullback.condition
  let z : SchemeHomOver t f := L.mul t x (L.inv t y)
  have hz : NeronModelInfra.schemeHomOverComp z q = LQ.one t := by
    let : Group (SchemeHomOver t fQ) := LQ.pointGroup t
    change NeronModelInfra.schemeHomOverComp (L.mul t x (L.inv t y)) q = 1
    rw [hq, Torsor.map_inv L LQ q hq, hxy]
    exact mul_inv_cancel _
  obtain ⟨n, hn⟩ := (hker t z).mp hz
  have hn1 : n.1 ≫ i = z.1 := congrArg Subtype.val hn
  let t' : pullback (i ≫ f) f ⟶ Spec (CommRingCat.of k) := pullback.snd (i ≫ f) f ≫ f
  let n' : SchemeHomOver t' (i ≫ f) := ⟨pullback.fst (i ≫ f) f, pullback.condition⟩
  let y' : SchemeHomOver t' f := ⟨pullback.snd (i ≫ f) f, rfl⟩
  let in' : SchemeHomOver t' f := NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i
    ≫ f) f)
  have hin' : NeronModelInfra.schemeHomOverComp in' q = LQ.one t' := (hker t' in').mpr ⟨n', rfl⟩
  let w : SchemeHomOver t' f := L.mul t' in' y'
  have hw : w.1 ≫ q.1 = y'.1 ≫ q.1 := by
    have := hq t' in' y'
    rw [hin', LQ.one_mul] at this
    exact congrArg Subtype.val this
  let φ : pullback q.1 q.1 ⟶ pullback (i ≫ f) f :=
    pullback.lift n.1 (pullback.snd q.1 q.1) (by rw [n.2])
  let ψ : pullback (i ≫ f) f ⟶ pullback q.1 q.1 := pullback.lift w.1 y'.1 hw
  have hφ : φ ≫ t' = t := by change φ ≫ pullback.snd _ _ ≫ f = _; rw [pullback.lift_snd_assoc]
  have hψ : ψ ≫ t = t' := by change ψ ≫ pullback.snd _ _ ≫ f = _; rw [pullback.lift_snd_assoc]
  have hφin : GoodReductionJacobian.schemeHomOverComp φ hφ in' = z :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, in',
      NeronModelInfra.schemeHomOverComp_coe,
      n', φ, pullback.lift_fst_assoc, hn1])
  have hφy : GoodReductionJacobian.schemeHomOverComp φ hφ y' = y :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, y', y, φ,
      pullback.lift_snd])
  have hψx : GoodReductionJacobian.schemeHomOverComp ψ hψ x = w :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, x, ψ,
      pullback.lift_fst])
  have hψy : GoodReductionJacobian.schemeHomOverComp ψ hψ y = y' :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, y, y', ψ,
      pullback.lift_snd])
  refine ⟨⟨φ, ψ, ?_, ?_⟩, pullback.lift_snd _ _ _⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change φ ≫ ψ ≫ pullback.fst q.1 q.1 = x.1
      rw [pullback.lift_fst]
      have : GoodReductionJacobian.schemeHomOverComp φ hφ w = x := by
        change GoodReductionJacobian.schemeHomOverComp φ hφ (L.mul t' in' y') = x
        rw [L.mul_natural, hφin, hφy]
        change L.mul t (L.mul t x (L.inv t y)) y = x
        rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
      exact congrArg Subtype.val this
    · rw [Category.assoc, Category.id_comp]
      show φ ≫ ψ ≫ pullback.snd q.1 q.1 = pullback.snd q.1 q.1
      rw [pullback.lift_snd, pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      show ψ ≫ φ ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) f
      rw [pullback.lift_fst, ← cancel_mono i, Category.assoc, hn1]
      have : GoodReductionJacobian.schemeHomOverComp ψ hψ z = in' := by
        change GoodReductionJacobian.schemeHomOverComp ψ hψ (L.mul t x (L.inv t y)) = in'
        rw [L.mul_natural, Torsor.inv_natural, hψx, hψy]
        change L.mul t' (L.mul t' in' y') (L.inv t' y') = in'
        rw [L.mul_assoc, L.mul_inv_cancel, L.mul_one]
      exact congrArg Subtype.val this
    · rw [Category.assoc, Category.id_comp]
      show ψ ≫ φ ≫ pullback.snd (i ≫ f) f = pullback.snd (i ≫ f) f
      rw [pullback.lift_snd, pullback.lift_snd]
end KernelTorsor
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.KernelTorsor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem
    GoodReductionJacobian.RelativeGroupLaw.exists_pullback_iso_pullback_of_comp_eq_one_iff
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    ∃ e : pullback q.1 q.1 ≅ pullback (i ≫ f) f, e.hom ≫ pullback.snd (i ≫ f) f = pullback.snd q.1
      q.1 := by
  apply AbelianVarieties.NOSProofs.KernelTorsor.exists_pullback_iso_pullback_of_comp_eq_one_iff_s6aux (k := k) (G := G) (f := f) (L := L) (N := N) (i := i) (Q := Q) (fQ := fQ) (LQ := LQ) (q := q) (hq := hq) (hker := hker) <;> assumption
end
end

section

namespace AbelianVarieties.NOSProofs.KernelPoints

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom

end KernelPoints
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.KernelPoints
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
theorem GoodReductionJacobian.RelativeGroupLaw.exists_schemeHomOver_pullback_unit_equiv_ker
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f) :
    ∃ e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ≃
          {x : SchemeHomOver t g // NeronModelInfra.schemeHomOverComp x u = L.one t},
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (y : SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1)),
        ((e t y : {_x : SchemeHomOver t g // _}) : SchemeHomOver t g).1 =
          y.1 ≫ pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
  S17Glue.exists_schemeHomOver_pullback_unit_equiv_ker L u
end
end

end Src_DotTwoImageNYLL05
