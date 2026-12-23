import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Set
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M086
import Conjectures.Erdos.MerelMaximalWeil.M088
import Conjectures.Erdos.MerelMaximalWeil.M092
import Conjectures.Erdos.MerelMaximalWeil.M094
import Conjectures.Erdos.MerelMaximalWeil.M096

section Src_DotTwoChevalleyPort053

section

namespace AbelianVarieties.NOSProofs.GaloisTorsorTrace

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

namespace TorsorConstruction
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian

variable {K : Type u} [Field K] {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of K)}

def bigProd (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) {ι : Type*} (s : Finset ι) (F : ι → SchemeHomOver t fA) :
    SchemeHomOver t fA :=
  @Finset.prod ι (SchemeHomOver t fA) (pointCommGroup LA hc t).toCommMonoid s F

theorem nsmul_eq_pow (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : SchemeHomOver t fA) :
    LA.nsmul t n x = (let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t; x ^ n) := by
  let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t
  induction n with
  | zero => rfl
  | succ n ih => rw [LA.nsmul_succ, pow_succ, ih]; rfl

theorem bigProd_natural (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') {ι : Type*} (s : Finset ι) (F : ι → SchemeHomOver t fA) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (bigProd LA hc t s F) =
      bigProd LA hc t' s (fun i => GoodReductionJacobian.schemeHomOverComp ψ hψ (F i)) := by
  let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t
  let : CommGroup (SchemeHomOver t' fA) := LA.pointCommGroup hc t'
  let φ : SchemeHomOver t fA →* SchemeHomOver t' fA :=
    { toFun := GoodReductionJacobian.schemeHomOverComp ψ hψ
      map_one' := LA.one_natural t t' ψ hψ
      map_mul' := fun x y => LA.mul_natural t t' ψ hψ x y }
  exact map_prod φ F s

theorem bigProd_mul_left (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) {ι : Type*} [Fintype ι] (a : SchemeHomOver t fA)
    (F : ι → SchemeHomOver t fA) :
    bigProd LA hc t Finset.univ (fun i => LA.mul t a (F i)) =
      LA.mul t (bigProd LA hc t Finset.univ F) (LA.nsmul t (Fintype.card ι) a) := by
  let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t
  rw [nsmul_eq_pow LA hc]
  change (∏ i, a * F i) = (∏ i, F i) * a ^ (Fintype.card ι)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_comm]

theorem bigProd_equiv (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (F G : ι → SchemeHomOver t fA) (h : ∀ i, F i = G (e i)) :
    bigProd LA hc t Finset.univ F = bigProd LA hc t Finset.univ G := by
  let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t
  exact Fintype.prod_equiv e F G h

theorem bigProd_congr (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) {ι : Type*} (s : Finset ι)
    (F G : ι → SchemeHomOver t fA) (h : ∀ i, F i = G i) :
    bigProd LA hc t s F = bigProd LA hc t s G := by
  let : CommGroup (SchemeHomOver t fA) := LA.pointCommGroup hc t
  exact Finset.prod_congr rfl fun i _ => h i

structure TorsorData (LA : RelativeGroupLaw K fA) {V : Scheme.{u}}
    (g : V ⟶ Spec (CommRingCat.of K)) where

  act : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)),
    SchemeHomOver t fA → SchemeHomOver t g → SchemeHomOver t g

  act_natural : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (a : SchemeHomOver t fA) (v : SchemeHomOver t g),
    GoodReductionJacobian.schemeHomOverComp ψ hψ (act t a v) =
      act t' (GoodReductionJacobian.schemeHomOverComp ψ hψ a)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ v)

  act_mul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a b : SchemeHomOver t fA) (v : SchemeHomOver t g),
    act t (LA.mul t a b) v = act t a (act t b v)

  act_torsor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g),
    ∃! a : SchemeHomOver t fA, act t a v = w

namespace TorsorData

variable {LA : RelativeGroupLaw K fA} {V : Scheme.{u}} {g : V ⟶ Spec (CommRingCat.of K)}
  (D : TorsorData LA g)

def delta {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g) :
    SchemeHomOver t fA :=
  (D.act_torsor t w v).choose

theorem act_delta {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g) :
    D.act t (D.delta t v w) w = v :=
  (D.act_torsor t w v).choose_spec.1

theorem delta_unique {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g)
    (a : SchemeHomOver t fA) (ha : D.act t a w = v) : a = D.delta t v w :=
  (D.act_torsor t w v).unique ha (D.act_delta t v w)

theorem delta_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (v w : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (D.delta t v w) =
      D.delta t' (GoodReductionJacobian.schemeHomOverComp ψ hψ v)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ w) := by
  apply D.delta_unique
  rw [← D.act_natural, D.act_delta]

theorem delta_act {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (a : SchemeHomOver t fA)
    (v w : SchemeHomOver t g) :
    D.delta t (D.act t a v) w = LA.mul t a (D.delta t v w) := by
  symm
  apply D.delta_unique
  rw [D.act_mul, D.act_delta]

end TorsorData

section Galois

variable (K' : Type u) [Field K'] [Algebra K K']

abbrev baseExt (K : Type u) [Field K] (K' : Type u) [Field K'] [Algebra K K'] :
    Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K'))

abbrev specAut {K : Type u} [Field K] {K' : Type u} [Field K'] [Algebra K K'] (σ : K' ≃ₐ[K] K') :
    Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K') :=
  Spec.map (CommRingCat.ofHom ((σ : K' →ₐ[K] K') : K' →+* K'))

theorem specAut_comp_baseExt (σ : K' ≃ₐ[K] K') : specAut σ ≫ baseExt K K' = baseExt K K' := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact σ.commutes x

theorem specAut_mul (σ τ : K' ≃ₐ[K] K') : specAut (τ * σ) = specAut τ ≫ specAut σ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable {K'}
variable {V : Scheme.{u}} {g : V ⟶ Spec (CommRingCat.of K)}
  (P : Spec (CommRingCat.of K') ⟶ V) (hP : P ≫ g = baseExt K K')

def conjPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (t' : T ⟶ Spec (CommRingCat.of K'))
    (ht : t' ≫ baseExt K K' = t) (σ : K' ≃ₐ[K] K') : SchemeHomOver t g :=
  ⟨t' ≫ specAut σ ≫ P, by rw [Category.assoc, Category.assoc, hP, specAut_comp_baseExt, ht]⟩

@[local simp]
theorem conjPt_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (t' : T ⟶ Spec
  (CommRingCat.of K'))
    (ht : t' ≫ baseExt K K' = t) (σ : K' ≃ₐ[K] K') :
    (conjPt P hP t t' ht σ).1 = t' ≫ specAut σ ≫ P := rfl

theorem conjPt_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t₂ : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t₂)
    (t' : T ⟶ Spec (CommRingCat.of K')) (ht : t' ≫ baseExt K K' = t) (σ : K' ≃ₐ[K] K') :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (conjPt P hP t t' ht σ) =
      conjPt P hP t₂ (ψ ≫ t') (by rw [Category.assoc, ht, hψ]) σ :=
  Subtype.ext (by
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, conjPt_coe, Category.assoc])

theorem conjPt_twist {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T ⟶ Spec (CommRingCat.of K')) (τ : K' ≃ₐ[K] K')
    (ht : (t' ≫ specAut τ) ≫ baseExt K K' = t) (ht' : t' ≫ baseExt K K' = t) (σ : K' ≃ₐ[K] K') :
    conjPt P hP t (t' ≫ specAut τ) ht σ = conjPt P hP t t' ht' (τ * σ) :=
  Subtype.ext (by
    simp only [conjPt_coe, specAut_mul, Category.assoc])

variable (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative) (D : TorsorData LA g)
  [FiniteDimensional K K']

def Psi {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (t' : T ⟶ Spec (CommRingCat.of K'))
    (ht : t' ≫ baseExt K K' = t) (v : SchemeHomOver t g) : SchemeHomOver t fA :=
  bigProd LA hc t Finset.univ (fun σ : K' ≃ₐ[K] K' => D.delta t v (conjPt P hP t t' ht σ))

theorem Psi_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t₂ : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t₂)
    (t' : T ⟶ Spec (CommRingCat.of K')) (ht : t' ≫ baseExt K K' = t) (v : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (Psi P hP LA hc D t t' ht v) =
      Psi P hP LA hc D t₂ (ψ ≫ t') (by rw [Category.assoc, ht, hψ])
        (GoodReductionJacobian.schemeHomOverComp ψ hψ v) := by
  unfold Psi
  rw [bigProd_natural]
  refine bigProd_congr LA hc t₂ _ _ _ fun σ => ?_
  rw [D.delta_natural, conjPt_natural]

theorem Psi_congr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    {t'₁ t'₂ : T ⟶ Spec (CommRingCat.of K')} (e : t'₁ = t'₂)
    (h₁ : t'₁ ≫ baseExt K K' = t) (h₂ : t'₂ ≫ baseExt K K' = t)
    {v₁ v₂ : SchemeHomOver t g} (ev : v₁.1 = v₂.1) :
    Psi P hP LA hc D t t'₁ h₁ v₁ = Psi P hP LA hc D t t'₂ h₂ v₂ := by
  subst e
  cases Subtype.ext ev
  rfl

theorem Psi_twist {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T ⟶ Spec (CommRingCat.of K')) (τ : K' ≃ₐ[K] K')
    (ht : (t' ≫ specAut τ) ≫ baseExt K K' = t) (ht' : t' ≫ baseExt K K' = t) (v : SchemeHomOver t
      g) :
    Psi P hP LA hc D t (t' ≫ specAut τ) ht v = Psi P hP LA hc D t t' ht' v := by
  unfold Psi
  refine bigProd_equiv LA hc t (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [conjPt_twist P hP t t' τ ht ht']
  rfl

theorem Psi_act {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T ⟶ Spec (CommRingCat.of K')) (ht : t' ≫ baseExt K K' = t)
    (a : SchemeHomOver t fA) (v : SchemeHomOver t g) :
    Psi P hP LA hc D t t' ht (D.act t a v) =
      LA.mul t (Psi P hP LA hc D t t' ht v) (LA.nsmul t (Fintype.card (K' ≃ₐ[K] K')) a) := by
  unfold Psi
  rw [← bigProd_mul_left]
  refine bigProd_congr LA hc t _ _ _ fun σ => ?_
  rw [D.delta_act]

end Galois

section Descent

variable (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K']
  (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative)
  {V : Scheme.{u}} {g : V ⟶ Spec (CommRingCat.of K)} (D : TorsorData LA g)
  (P : Spec (CommRingCat.of K') ⟶ V) (hP : P ≫ g = baseExt K K')

abbrev tV : pullback g (baseExt K K') ⟶ Spec (CommRingCat.of K) :=
  pullback.snd g (baseExt K K') ≫ baseExt K K'

def vpt : SchemeHomOver (tV K' (g := g)) g :=
  ⟨pullback.fst g (baseExt K K'), pullback.condition⟩

def psiPt : SchemeHomOver (tV K' (g := g)) fA :=
  Psi P hP LA hc D (tV K') (pullback.snd g (baseExt K K')) rfl (vpt K')

def fK : pullback g (baseExt K K') ⟶ pullback fA (baseExt K K') :=
  pullback.lift (psiPt K' LA hc D P hP).1 (pullback.snd g (baseExt K K')) (psiPt K' LA hc D P hP).2

theorem fK_fst : fK K' LA hc D P hP ≫ pullback.fst fA (baseExt K K') = (psiPt K' LA hc D P hP).1 :=
  pullback.lift_fst _ _ _

theorem fK_fst_assoc
    {Z' : Scheme.{u}} (h' : _ ⟶ Z') :
    fK K' LA hc D P hP ≫ pullback.fst fA (baseExt K K') ≫ h' = (psiPt K' LA hc D P hP).1 ≫ h' := by
  rw [← Category.assoc, fK_fst]


theorem fK_snd : fK K' LA hc D P hP ≫ pullback.snd fA (baseExt K K') = pullback.snd g (baseExt K
  K') :=
  pullback.lift_snd _ _ _

theorem fK_snd_assoc
    {Z' : Scheme.{u}} (h' : _ ⟶ Z') :
    fK K' LA hc D P hP ≫ pullback.snd fA (baseExt K K') ≫ h' = pullback.snd g (baseExt K
  K') ≫ h' := by
  rw [← Category.assoc, fK_snd]


theorem comp_psiPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x : T ⟶ pullback g (baseExt K K')) (hx : x ≫ tV K' = t) :
    x ≫ (psiPt K' LA hc D P hP).1 =
      (Psi P hP LA hc D t (x ≫ pullback.snd g (baseExt K K')) (by rw [Category.assoc]; exact hx)
        ⟨x ≫ pullback.fst g (baseExt K K'), by
          rw [Category.assoc, pullback.condition]; exact hx⟩).1 := by
  have h := congrArg Subtype.val
    (Psi_natural P hP LA hc D (tV K') t x hx (pullback.snd g (baseExt K K')) rfl (vpt K'))
  exact h

theorem twist_comp_fK (σ : K' ≃ₐ[K] K') (hσ : specAut σ ≫ baseExt K K' = baseExt K K') :
    pullback.map g (baseExt K K') g (baseExt K K') (𝟙 V) (specAut σ) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ fK K' LA hc
          D P hP =
      fK K' LA hc D P hP ≫ pullback.map fA (baseExt K K') fA (baseExt K K') (𝟙 A) (specAut σ) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, fK_fst, Category.comp_id]
    have hx : pullback.map g (baseExt K K') g (baseExt K K') (𝟙 V) (specAut σ) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ tV K' = tV
          K' := by
      rw [← Category.assoc, pullback.lift_snd, Category.assoc, hσ]
    rw [comp_psiPt K' LA hc D P hP (tV K') _ hx]
    have e : pullback.map g (baseExt K K') g (baseExt K K') (𝟙 V) (specAut σ) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫
          pullback.snd g (baseExt K K') = pullback.snd g (baseExt K K') ≫ specAut σ :=
      pullback.lift_snd _ _ _
    have hs : (pullback.snd g (baseExt K K') ≫ specAut σ) ≫ baseExt K K' = tV K' := by
      rw [Category.assoc, hσ]
    rw [congrArg Subtype.val (Psi_congr P hP LA hc D (tV K') e _ hs (v₂ := vpt K')
      (by change _ ≫ pullback.fst g (baseExt K K') = pullback.fst g (baseExt K K')
          rw [pullback.lift_fst]; exact Category.comp_id _))]
    exact congrArg Subtype.val (Psi_twist P hP LA hc D (tV K') _ σ hs rfl (vpt K'))
  · simp only [Category.assoc, pullback.lift_snd, fK_snd, fK_snd_assoc]

theorem comp_eq_Psi (φ : V ⟶ A)
    (hφ' : (psiPt K' LA hc D P hP).1 = pullback.fst g (baseExt K K') ≫ φ)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (t' : T ⟶ Spec (CommRingCat.of K'))
    (ht : t' ≫ baseExt K K' = t) (w : SchemeHomOver t g) :
    w.1 ≫ φ = (Psi P hP LA hc D t t' ht w).1 := by
  let x : T ⟶ pullback g (baseExt K K') := pullback.lift w.1 t' (by rw [w.2, ht])
  have hx : x ≫ tV K' = t := by rw [← Category.assoc, pullback.lift_snd, ht]
  calc w.1 ≫ φ = (x ≫ pullback.fst g (baseExt K K')) ≫ φ := by rw [pullback.lift_fst]
    _ = x ≫ (psiPt K' LA hc D P hP).1 := by rw [Category.assoc, ← hφ']
    _ = _ := comp_psiPt K' LA hc D P hP t x hx
    _ = (Psi P hP LA hc D t t' ht w).1 :=
        congrArg Subtype.val (Psi_congr P hP LA hc D t (pullback.lift_snd _ _ _) _ ht
          (pullback.lift_fst _ _ _))

variable [IsGalois K K'] [IsSeparated fA] [LocallyOfFiniteType fA]

theorem exists_descent :
    ∃ (φ : V ⟶ A), φ ≫ fA = g ∧
      (psiPt K' LA hc D P hP).1 = pullback.fst g (baseExt K K') ≫ φ := by
  obtain ⟨φ, hφ, hf, -⟩ :=
    exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq_of_finiteDimensional
      K K' V A g fA (fK K' LA hc D P hP) (fK_snd K' LA hc D P hP)
      (fun σ hσ => twist_comp_fK K' LA hc D P hP σ hσ)
  refine ⟨φ, hφ, ?_⟩
  rw [← fK_fst, hf, pullback.lift_fst]

end Descent

theorem exists_hom (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [IsSeparated fA] [LocallyOfFiniteType fA]
    (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative)
    {V : Scheme.{u}} {g : V ⟶ Spec (CommRingCat.of K)} (D : TorsorData LA g)
    (P : Spec (CommRingCat.of K') ⟶ V) (hP : P ≫ g = baseExt K K') :
    ∃ φ : SchemeHomOver g fA,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (a : SchemeHomOver t fA)
        (v : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (D.act t a v) φ =
          LA.mul t (NeronModelInfra.schemeHomOverComp v φ)
            (LA.nsmul t (Module.finrank K K') a) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_descent K' LA hc D P hP
  refine ⟨⟨φ, hφ⟩, fun {T} t a v => ?_⟩
  have hcard : Fintype.card (K' ≃ₐ[K] K') = Module.finrank K K' := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K K'
  apply Subtype.ext
  simp only [NeronModelInfra.schemeHomOverComp_coe]
  let p := pullback.fst t (baseExt K K')
  let t' := pullback.snd t (baseExt K K')
  have hp : t' ≫ baseExt K K' = p ≫ t := pullback.condition.symm
  rw [← cancel_epi p]
  have eL : p ≫ (D.act t a v).1 ≫ φ =
      (LA.mul (p ≫ t)
        (Psi P hP LA hc D (p ≫ t) t' hp (GoodReductionJacobian.schemeHomOverComp p rfl v))
        (LA.nsmul (p ≫ t) (Fintype.card (K' ≃ₐ[K] K'))
          (GoodReductionJacobian.schemeHomOverComp p rfl a))).1 := by
    have h1 : p ≫ (D.act t a v).1 =
        (D.act (p ≫ t) (GoodReductionJacobian.schemeHomOverComp p rfl a)
          (GoodReductionJacobian.schemeHomOverComp p rfl v)).1 :=
      congrArg Subtype.val (D.act_natural t (p ≫ t) p rfl a v)
    rw [← Category.assoc, h1, comp_eq_Psi K' LA hc D P hP φ hφ' (p ≫ t) t' hp, Psi_act]
  have eR : p ≫ (LA.mul t (NeronModelInfra.schemeHomOverComp v ⟨φ, hφ⟩)
        (LA.nsmul t (Module.finrank K K') a)).1 =
      (LA.mul (p ≫ t)
        (Psi P hP LA hc D (p ≫ t) t' hp (GoodReductionJacobian.schemeHomOverComp p rfl v))
        (LA.nsmul (p ≫ t) (Fintype.card (K' ≃ₐ[K] K'))
          (GoodReductionJacobian.schemeHomOverComp p rfl a))).1 := by
    have h1 := congrArg Subtype.val
      (LA.mul_natural t (p ≫ t) p rfl (NeronModelInfra.schemeHomOverComp v ⟨φ, hφ⟩)
        (LA.nsmul t (Module.finrank K K') a))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
    rw [h1, ← LA.nsmul_natural, hcard]
    have h2 : GoodReductionJacobian.schemeHomOverComp p rfl
        (NeronModelInfra.schemeHomOverComp v ⟨φ, hφ⟩) =
        Psi P hP LA hc D (p ≫ t) t' hp (GoodReductionJacobian.schemeHomOverComp p rfl v) := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe,
        ← Category.assoc]
      exact comp_eq_Psi K' LA hc D P hP φ hφ' (p ≫ t) t' hp
        (GoodReductionJacobian.schemeHomOverComp p rfl v)
    rw [h2]
  rw [eL, eR]

end TorsorConstruction

end
end AbelianVarieties.NOSProofs.GaloisTorsorTrace

namespace GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.GaloisTorsorTrace
universe u

theorem exists_schemeHomOverComp_act_eq_mul_nsmul_finrank_of_isGalois
    (K : Type u) [Field K] {A : Scheme.{u}} (fA : A ⟶ Spec (CommRingCat.of K))
    [IsSeparated fA] [LocallyOfFiniteType fA]
    (LA : RelativeGroupLaw K fA) (hc : LA.IsCommutative)
    {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of K))
    (act : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)),
      SchemeHomOver t fA → SchemeHomOver t g → SchemeHomOver t g)
    (act_natural : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
      (a : SchemeHomOver t fA) (v : SchemeHomOver t g),
      GoodReductionJacobian.schemeHomOverComp ψ hψ (act t a v) =
        act t' (GoodReductionJacobian.schemeHomOverComp ψ hψ a)
          (GoodReductionJacobian.schemeHomOverComp ψ hψ v))
    (act_mul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (a b : SchemeHomOver t fA) (v : SchemeHomOver t g),
      act t (LA.mul t a b) v = act t a (act t b v))
    (act_torsor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (v w : SchemeHomOver t g),
      ∃! a : SchemeHomOver t fA, act t a v = w)
    (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    (P : Spec (CommRingCat.of K') ⟶ V) (hP : P ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K
      K'))) :
    ∃ φ : SchemeHomOver g fA,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (a : SchemeHomOver t fA)
        (v : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (act t a v) φ =
          LA.mul t (NeronModelInfra.schemeHomOverComp v φ) (LA.nsmul t (Module.finrank K K') a) :=
  TorsorConstruction.exists_hom K' LA hc ⟨act, act_natural, act_mul, act_torsor⟩ P hP

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.RosenlichtRetractions

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

namespace RetractionConstruction
open GoodReductionJacobian.RelativeGroupLaw hiding action
open GoodReductionJacobian

section Calculus

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  {fX : X ⟶ Spec (CommRingCat.of k)} {fY : Y ⟶ Spec (CommRingCat.of k)}
  {fZ : Z ⟶ Spec (CommRingCat.of k)}

open AbelianVarieties.NOSProofs.GaloisTorsorTrace.TorsorConstruction (nsmul_eq_pow)

theorem comp_eq_transition {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (x : SchemeHomOver t fX) (P : SchemeHomOver fX fY) :
    NeronModelInfra.schemeHomOverComp x P = GoodReductionJacobian.schemeHomOverComp x.1 x.2 P :=
  rfl

theorem comp_lawMul (LY : RelativeGroupLaw k fY) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t fX) (P Q : SchemeHomOver fX fY) :
    NeronModelInfra.schemeHomOverComp x (LY.mul fX P Q) =
      LY.mul t (NeronModelInfra.schemeHomOverComp x P) (NeronModelInfra.schemeHomOverComp x Q) := by
  rw [comp_eq_transition, LY.mul_natural fX t x.1 x.2 P Q]
  rfl

theorem comp_lawOne (LY : RelativeGroupLaw k fY) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t fX) :
    NeronModelInfra.schemeHomOverComp x (LY.one fX) = LY.one t := by
  rw [comp_eq_transition, LY.one_natural fX t x.1 x.2]

theorem comp_lawNsmul (LY : RelativeGroupLaw k fY) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t fX) (n : ℕ) (P : SchemeHomOver fX fY) :
    NeronModelInfra.schemeHomOverComp x (LY.nsmul fX n P) =
      LY.nsmul t n (NeronModelInfra.schemeHomOverComp x P) := by
  rw [comp_eq_transition, LY.nsmul_natural fX t x.1 x.2 n P]
  rfl

theorem comp_lawInv (LY : RelativeGroupLaw k fY) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t fX) (P : SchemeHomOver fX fY) :
    NeronModelInfra.schemeHomOverComp x (LY.inv fX P) =
      LY.inv t (NeronModelInfra.schemeHomOverComp x P) := by
  exact LY.inv_natural fX t x.1 x.2 P

def IsHom (LX : RelativeGroupLaw k fX) (LY : RelativeGroupLaw k fY) (φ : SchemeHomOver fX fY) :
    Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t fX),
    NeronModelInfra.schemeHomOverComp (LX.mul t x y) φ =
      LY.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ)

namespace IsHom

variable {LX : RelativeGroupLaw k fX} {LY : RelativeGroupLaw k fY} {LZ : RelativeGroupLaw k fZ}

theorem one {φ : SchemeHomOver fX fY} (h : IsHom LX LY φ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (LX.one t) φ = LY.one t := by
  let : Group (SchemeHomOver t fY) := LY.pointGroup t
  have h1 := h t (LX.one t) (LX.one t)
  rw [LX.one_mul] at h1
  have : NeronModelInfra.schemeHomOverComp (LX.one t) φ *
      NeronModelInfra.schemeHomOverComp (LX.one t) φ =
      NeronModelInfra.schemeHomOverComp (LX.one t) φ := h1.symm
  exact mul_eq_left.mp this

theorem inv {φ : SchemeHomOver fX fY} (h : IsHom LX LY φ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t fX) :
    NeronModelInfra.schemeHomOverComp (LX.inv t x) φ =
      LY.inv t (NeronModelInfra.schemeHomOverComp x φ) := by
  let : Group (SchemeHomOver t fY) := LY.pointGroup t
  have h1 : LY.mul t (NeronModelInfra.schemeHomOverComp (LX.inv t x) φ)
      (NeronModelInfra.schemeHomOverComp x φ) = LY.one t := by
    rw [← h, LX.inv_mul_cancel, h.one]
  exact (inv_eq_of_mul_eq_one_left h1).symm

theorem nsmul {φ : SchemeHomOver fX fY} (h : IsHom LX LY φ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (n : ℕ) (x : SchemeHomOver t fX) :
    NeronModelInfra.schemeHomOverComp (LX.nsmul t n x) φ =
      LY.nsmul t n (NeronModelInfra.schemeHomOverComp x φ) := by
  induction n with
  | zero => exact h.one t
  | succ n ih => rw [LX.nsmul_succ, LY.nsmul_succ, h, ih]

theorem comp {φ : SchemeHomOver fX fY} {ψ : SchemeHomOver fY fZ} (h₁ : IsHom LX LY φ)
    (h₂ : IsHom LY LZ ψ) : IsHom LX LZ (NeronModelInfra.schemeHomOverComp φ ψ) := by
  intro T t x y
  rw [← NeronModelInfra.schemeHomOverComp_assoc, h₁, h₂, NeronModelInfra.schemeHomOverComp_assoc,
    NeronModelInfra.schemeHomOverComp_assoc]

end IsHom

theorem eq_of_comp_mono_eq (φ : SchemeHomOver fX fY) [Mono φ.1] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} {x y : SchemeHomOver t fX}
    (hxy : NeronModelInfra.schemeHomOverComp x φ = NeronModelInfra.schemeHomOverComp y φ) :
    x = y := by
  have hval := congrArg Subtype.val hxy
  simp only [NeronModelInfra.schemeHomOverComp_coe] at hval
  exact Subtype.ext ((cancel_mono φ.1).1 hval)

theorem isCommutative_of_isHom_mono {LX : RelativeGroupLaw k fX} {LY : RelativeGroupLaw k fY}
    (hc : LY.IsCommutative) (φ : SchemeHomOver fX fY) [Mono φ.1] (h : IsHom LX LY φ) :
    LX.IsCommutative := by
  intro T t x y
  apply eq_of_comp_mono_eq φ
  rw [h t x y, h t y x, hc t]

def castLaw {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂) (L : RelativeGroupLaw k f₁) :
    RelativeGroupLaw k f₂ :=
  e ▸ L

theorem castLaw_mul_val {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f₂) :
    ((castLaw e L).mul t x y).1 =
      (L.mul t ⟨x.1, by rw [e]; exact x.2⟩ ⟨y.1, by rw [e]; exact y.2⟩).1 := by
  subst e
  rfl

theorem castLaw_isCommutative {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) (hc : L.IsCommutative) : (castLaw e L).IsCommutative := by
  subst e
  exact hc

theorem castLaw_isHom {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) (LY : RelativeGroupLaw k fY) (φ : SchemeHomOver f₁ fY)
    (h : IsHom L LY φ) : IsHom (castLaw e L) LY ⟨φ.1, by rw [φ.2, e]⟩ := by
  subst e
  exact h

end Calculus

section Points
variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

abbrev idPt (f : G ⟶ Spec (CommRingCat.of k)) : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩

def constPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : SchemeHomOver t f :=
  ⟨t ≫ s.1, by rw [Category.assoc, s.2, Category.comp_id]⟩

@[local simp]
theorem constPt_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : (constPt t s).1 = t ≫ s.1 :=
  rfl

theorem comp_constPt {H : Scheme.{u}} {fH : H ⟶ Spec (CommRingCat.of k)} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fH) :
    NeronModelInfra.schemeHomOverComp x (constPt f s) = constPt t s := by
  apply Subtype.ext
  simp only [NeronModelInfra.schemeHomOverComp_coe, constPt_coe, ← Category.assoc, x.2]

theorem constPt_id (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    constPt (𝟙 (Spec (CommRingCat.of k))) s = s :=
  Subtype.ext (Category.id_comp _)

theorem comp_idPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (idPt f) = x :=
  Subtype.ext (Category.comp_id _)

end Points

section Generic

theorem isIso_specMap_residue_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    IsIso (Spec.map (X.residue (genericPoint X))) := by
  have hF : IsField (X.presheaf.stalk (genericPoint X)) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _
      (by rw [genericPoint_closure, irreducibleComponents_eq_singleton]; exact Set.mem_singleton _)
  have hbij : Function.Bijective (X.residue (genericPoint X)) := by
    refine ⟨?_, X.residue_surjective _⟩
    change Function.Injective (IsLocalRing.residue (X.presheaf.stalk (genericPoint X)))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      ← IsLocalRing.isField_iff_maximalIdeal_eq]
    exact hF
  have : IsIso (X.residue (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  infer_instance

theorem isDominant_asFiberHom_genericPoint {X Y : Scheme.{u}} [IrreducibleSpace X] (q : X ⟶ Y) :
    IsDominant (q.asFiberHom (genericPoint X)) := by
  constructor
  rw [DenseRange, Scheme.Hom.range_asFiberHom, dense_iff_closure_eq]
  let e := q.fiberHomeo (q.base (genericPoint X))
  have he : e (q.asFiber (genericPoint X)) = ⟨genericPoint X, rfl⟩ :=
    e.apply_symm_apply _
  have h1 : closure ({(⟨genericPoint X, rfl⟩ : q.base ⁻¹' {q.base (genericPoint X)})} :
      Set (q.base ⁻¹' {q.base (genericPoint X)})) = Set.univ := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton]
    change Subtype.val ⁻¹' closure {genericPoint X} = Set.univ
    rw [genericPoint_closure]
    rfl
  have h2 := e.symm.image_closure {(⟨genericPoint X, rfl⟩ : q.base ⁻¹' {q.base (genericPoint X)})}
  rw [h1, Set.image_univ, Set.image_singleton, ← he, Homeomorph.symm_apply_apply,
    Set.range_eq_univ.mpr e.symm.surjective] at h2
  exact h2.symm

theorem flat_and_surjective_of_field {K k : Type u} [Field K] [Field k]
    (σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) : Flat σ ∧ Surjective σ := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective σ
  refine ⟨?_, ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩⟩
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  let : Algebra k K := φ.hom.toAlgebra
  exact inferInstanceAs (Module.Flat k K)

end Generic

section FibreTorsor

variable {k : Type u} [Field k] {K : Type u} [Field K] {G A Q : Scheme.{u}}
  {f : G ⟶ Spec (CommRingCat.of k)} {fA : A ⟶ Spec (CommRingCat.of k)}
  {fQ : Q ⟶ Spec (CommRingCat.of k)}

def toG (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of K)} (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    SchemeHomOver (t ≫ ιη ≫ fQ) f :=
  ⟨v.1 ≫ pullback.fst q.1 ιη, by
    have h : pullback.fst q.1 ιη ≫ f = pullback.fst q.1 ιη ≫ q.1 ≫ fQ := by rw [q.2]
    rw [Category.assoc, h, pullback.condition_assoc, ← Category.assoc, v.2]⟩

@[local simp]
theorem toG_coe (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of K)} (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    (toG q ιη v).1 = v.1 ≫ pullback.fst q.1 ιη :=
  rfl

theorem toG_injective (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of K)} {v w : SchemeHomOver t (pullback.snd q.1 ιη)}
    (h : toG q ιη v = toG q ιη w) : v = w := by
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg Subtype.val h
  · exact v.2.trans w.2.symm

theorem comp_toG_q (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of K)} (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    (NeronModelInfra.schemeHomOverComp (toG q ιη v) q).1 = t ≫ ιη := by
  rw [NeronModelInfra.schemeHomOverComp_coe, toG_coe, Category.assoc, pullback.condition,
    ← Category.assoc, v.2]

theorem toG_transition (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q) {T T' :
  Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of K)} {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    toG q ιη (GoodReductionJacobian.schemeHomOverComp ψ hψ v) =
      GoodReductionJacobian.schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (toG q ιη v) :=
  Subtype.ext (Category.assoc _ _ _)

def actG (L : RelativeGroupLaw k f) (jG : SchemeHomOver fA f) (q : SchemeHomOver f fQ)
    (ιη : Spec (CommRingCat.of K) ⟶ Q) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) : SchemeHomOver (t ≫ ιη ≫ fQ) f :=
  L.mul (t ≫ ιη ≫ fQ)
    (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ) a) jG)
    (toG q ιη v)

variable (L : RelativeGroupLaw k f) (LA : RelativeGroupLaw k fA) (LQ : RelativeGroupLaw k fQ)
  (jG : SchemeHomOver fA f) (q : SchemeHomOver f fQ) (ιη : Spec (CommRingCat.of K) ⟶ Q)
  (hqker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
      ∃ z : SchemeHomOver t fA, NeronModelInfra.schemeHomOverComp z jG = x)
  (hq : IsHom L LQ q)

include hqker hq in
theorem actG_comp_q {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    (actG L jG q ιη t a v).1 ≫ q.1 = t ≫ ιη := by
  have h : NeronModelInfra.schemeHomOverComp (actG L jG q ιη t a v) q =
      NeronModelInfra.schemeHomOverComp (toG q ιη v) q := by
    rw [actG, hq, (hqker _ _).mpr ⟨_, rfl⟩, LQ.one_mul]
  have := congrArg Subtype.val h
  rw [NeronModelInfra.schemeHomOverComp_coe] at this
  rw [this]
  exact comp_toG_q q ιη v

def act {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) : SchemeHomOver t (pullback.snd q.1 ιη) :=
  ⟨pullback.lift (actG L jG q ιη t a v).1 t (actG_comp_q L LQ jG q ιη hqker hq t a v),
    pullback.lift_snd _ _ _⟩

theorem toG_act {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    toG q ιη (act L LQ jG q ιη hqker hq t a v) = actG L jG q ιη t a v :=
  Subtype.ext (pullback.lift_fst _ _ _)

theorem act_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (t' : T' ⟶ Spec (CommRingCat.of K)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (act L LQ jG q ιη hqker hq t a v) =
      act L LQ jG q ιη hqker hq t' (GoodReductionJacobian.schemeHomOverComp ψ hψ a)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ v) := by
  apply toG_injective q ιη
  rw [toG_transition, toG_act, toG_act, actG, actG, L.mul_natural, ← toG_transition q ιη ψ hψ v]
  rfl

theorem act_mul (hj : IsHom LA L jG) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (a b : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA))
    (v : SchemeHomOver t (pullback.snd q.1 ιη)) :
    act L LQ jG q ιη hqker hq t ((LA.baseChange (ιη ≫ fQ)).mul t a b) v =
      act L LQ jG q ιη hqker hq t a (act L LQ jG q ιη hqker hq t b v) := by
  apply toG_injective q ιη
  rw [toG_act, toG_act, actG, actG, toG_act, actG, RelativeGroupLaw.baseChangePointToBase_mul]
  rw [hj, L.mul_assoc]

theorem act_torsor [Mono jG.1] {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (v w : SchemeHomOver t (pullback.snd q.1 ιη)) :
    ∃! a : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) fA),
      act L LQ jG q ιη hqker hq t a v = w := by
  have hk : NeronModelInfra.schemeHomOverComp (L.mul _ (toG q ιη w) (L.inv _ (toG q ιη v))) q =
      LQ.one _ := by
    rw [hq, hq.inv]
    have : NeronModelInfra.schemeHomOverComp (toG q ιη w) q =
        NeronModelInfra.schemeHomOverComp (toG q ιη v) q :=
      Subtype.ext ((comp_toG_q q ιη w).trans (comp_toG_q q ιη v).symm)
    rw [this]
    exact LQ.mul_inv_cancel _ _
  obtain ⟨z, hz⟩ := (hqker _ _).mp hk
  refine ⟨RelativeGroupLaw.baseChangePointOfBase (ιη ≫ fQ) z, ?_, ?_⟩
  · apply toG_injective q ιη
    rw [toG_act, actG, RelativeGroupLaw.baseChangePointToBase_ofBase, hz, L.mul_assoc,
      L.inv_mul_cancel, L.mul_one]
  · intro b hb
    have h1 := congrArg (toG q ιη) hb
    rw [toG_act, actG] at h1
    have h2 : NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ)
      b) jG =
        NeronModelInfra.schemeHomOverComp z jG := by
      rw [hz]
      calc NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ) b) jG
          = L.mul _ (L.mul _ (NeronModelInfra.schemeHomOverComp
              (RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ) b) jG) (toG q ιη v))
              (L.inv _ (toG q ιη v)) := by
            rw [L.mul_assoc, L.mul_inv_cancel, L.mul_one]
        _ = L.mul _ (toG q ιη w) (L.inv _ (toG q ιη v)) := by rw [h1]
    have h3 : RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ) b = z := eq_of_comp_mono_eq jG h2
    rw [← h3, RelativeGroupLaw.baseChangePointOfBase_toBase]

end FibreTorsor

section BaseChangeNsmul

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
  (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
  {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem baseChangePointToBase_nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ)
    (x : SchemeHomOver t' (RelativeGroupLaw.baseChangeStr ι f)) :
    RelativeGroupLaw.baseChangePointToBase ι ((G.baseChange ι).nsmul t' n x) =
      G.nsmul (t' ≫ ι) n (RelativeGroupLaw.baseChangePointToBase ι x) := by
  induction n with
  | zero => exact RelativeGroupLaw.baseChangePointToBase_one ι G t'
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ,
      RelativeGroupLaw.baseChangePointToBase_mul, ih]

end BaseChangeNsmul

section Main

theorem exists_retraction (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    [Smooth (j ≫ f)] (LA : RelativeGroupLaw k (j ≫ f)) (hj : IsHom LA L ⟨j, rfl⟩) :
    ∃ (n : ℕ) (π : SchemeHomOver f (j ≫ f)), 0 < n ∧ IsHom L LA π ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (j ≫ f)),
        NeronModelInfra.schemeHomOverComp
            (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f)) π =
          LA.nsmul t n x := by
  classical
  set jG : SchemeHomOver (j ≫ f) f := ⟨j, rfl⟩ with hjG
  have hAc : LA.IsCommutative := isCommutative_of_isHom_mono hc jG hj
  have hAab : AbelianSchemePropertyBundle k (j ≫ f) :=
    ⟨inferInstance, inferInstance, fun s => by
      have : (j ≫ f).base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun _w => Subsingleton.elim _
          _
      rw [this]; exact isConnected_univ, ⟨LA⟩⟩
  obtain ⟨g, hg⟩ :=
    exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing L
  obtain ⟨a, ha⟩ :=
    exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing LA
  have hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (m : SchemeHomOver t (j ≫ f)), ∃ m' : SchemeHomOver t (j ≫ f),
        NeronModelInfra.schemeHomOverComp m' jG =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp m jG)) (L.inv t x) := by
    intro T t x m
    refine ⟨m, ?_⟩
    let : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
    change _ = x * _ * x⁻¹
    exact (mul_inv_cancel_comm _ _).symm
  obtain ⟨Q, fQ, LQ, q, hQsep, hQqc, hQsm, -, hqsm, hqsurj, hqhom, hQcomm, hqker⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g j LA a hj hnormal
  have : Smooth q.1 := SmoothOfRelativeDimension.smooth a q.1
  have hqH : IsHom L LQ q := hqhom
  have : IrreducibleSpace G := by
    obtain ⟨G₀, i₀, -, hoi, -, hirr, -, -, hrange, -⟩ :=
      exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
        k L
    rw [PreconnectedSpace.connectedComponent_eq_univ, Set.range_eq_univ] at hrange
    rw [irreducibleSpace_def, Set.top_eq_univ, ← Set.image_univ_of_surjective hrange]
    exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ G₀) _ i₀.continuous.continuousOn
  have : IsReduced G := AlgebraicGeometry.isReduced_of_smooth_of_field f
  have : IsIntegral G := isIntegral_of_irreducibleSpace_of_isReduced G
  set η : G := genericPoint G with hη
  set y : Q := q.1.base η with hy
  let K : Type u := Q.residueField y
  let ιη : Spec (CommRingCat.of K) ⟶ Q := Q.fromSpecResidueField y
  let V : Scheme.{u} := pullback q.1 ιη
  let gV : V ⟶ Spec (CommRingCat.of K) := pullback.snd q.1 ιη
  let ιV : V ⟶ G := pullback.fst q.1 ιη
  have : Smooth gV := by change Smooth (pullback.snd _ _); infer_instance
  have : QuasiCompact q.1 :=
    MorphismProperty.of_postcomp (W := @QuasiCompact) (W' := @QuasiSeparated) q.1 fQ inferInstance
      (by rw [q.2]; infer_instance)
  have : QuasiCompact gV := by change QuasiCompact (pullback.snd _ _); infer_instance
  have : Nonempty V := ⟨show ↥(q.1.fiber y) from q.1.asFiber η⟩
  have : IsReduced V := AlgebraicGeometry.isReduced_of_smooth_of_field gV
  obtain ⟨K', _, _, _, _, P', hP'⟩ :=
    AlgebraicGeometry.exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty K gV
  let F₀ := SeparableClosure K
  let φ₀ : K' →ₐ[K] F₀ := IsSepClosed.lift
  let : Algebra K' F₀ := φ₀.toRingHom.toAlgebra
  have : IsScalarTower K K' F₀ := IsScalarTower.of_algebraMap_eq fun x => (φ₀.commutes x).symm
  let K'' := IntermediateField.normalClosure K K' F₀
  let P : Spec (CommRingCat.of K'') ⟶ V := Spec.map (CommRingCat.ofHom (algebraMap K' K'')) ≫ P'
  have hP : P ≫ gV = Spec.map (CommRingCat.ofHom (algebraMap K K'')) := by
    simp only [P, Category.assoc, hP', ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have : IsSeparated (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) (j ≫ f)) := by
    change IsSeparated (pullback.snd _ _); infer_instance
  have : LocallyOfFiniteType (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) (j ≫ f)) := by
    change LocallyOfFiniteType (pullback.snd _ _); infer_instance
  obtain ⟨φ, hφ⟩ :=
    exists_schemeHomOverComp_act_eq_mul_nsmul_finrank_of_isGalois
      K (RelativeGroupLaw.baseChangeStr (ιη ≫ fQ) (j ≫ f)) (LA.baseChange (ιη ≫ fQ))
      (hAc.baseChange _) gV
      (fun t => act L LQ jG q ιη hqker hqH t)
      (act_natural L LQ jG q ιη hqker hqH) (act_mul L LA LQ jG q ιη hqker hqH hj)
      (act_torsor L LQ jG q ιη hqker hqH) K'' P hP
  set nn : ℕ := Module.finrank K K'' with hnn_def
  have hnn : 0 < nn := Module.finrank_pos
  let φA : V ⟶ A := φ.1 ≫ pullback.fst (j ≫ f) (ιη ≫ fQ)
  have hιVf : ιV ≫ f = gV ≫ ιη ≫ fQ := by
    have h : ιV ≫ f = ιV ≫ q.1 ≫ fQ := by rw [q.2]
    rw [h]
    exact pullback.condition_assoc _
  have hφAf : φA ≫ j ≫ f = ιV ≫ f := by
    simp only [φA, Category.assoc]
    rw [pullback.condition, ← Category.assoc, φ.2, hιVf]
  let ξ : Spec (G.residueField η) ⟶ V := q.1.asFiberHom η
  have hξι : ξ ≫ ιV = G.fromSpecResidueField η := q.1.asFiberHom_fiberι η
  have : IsDominant ξ := isDominant_asFiberHom_genericPoint q.1
  have hres : IsIso (Spec.map (G.residue η)) := isIso_specMap_residue_genericPoint G
  let φst : Spec (G.presheaf.stalk η) ⟶ A := CategoryTheory.inv (Spec.map (G.residue η)) ≫ ξ ≫ φA
  have hφst : φst ≫ (j ≫ f) = G.fromSpecStalk η ≫ f := by
    simp only [φst, Category.assoc]
    rw [hφAf, ← Category.assoc ξ ιV f, hξι, Scheme.fromSpecResidueField, Category.assoc,
      IsIso.inv_hom_id_assoc]
  obtain ⟨U, hηU, fU, hfU1, hfU2⟩ := spread_out_of_isGermInjective' f (j ≫ f) φst hφst
  have : Nonempty U.toScheme := ⟨(⟨η, hηU⟩ : U)⟩
  obtain ⟨ψ, hψ1, hψ2⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle f hAab U.ι
      fU hfU2
  have hVψ : ιV ≫ ψ = φA := by
    refine ext_of_isDominant_of_isSeparated (j ≫ f) ?_ ξ ?_
    · rw [Category.assoc, hψ1, hφAf]
    · rw [← Category.assoc, hξι, Scheme.fromSpecResidueField, Category.assoc,
        ← Scheme.Opens.fromSpecStalkOfMem_ι U η hηU, Category.assoc, hψ2, ← hfU1]
      simp only [φst, IsIso.hom_inv_id_assoc]
  let ψpt : SchemeHomOver f (j ≫ f) := ⟨ψ, hψ1⟩
  let c : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (j ≫ f) :=
    NeronModelInfra.schemeHomOverComp (L.one (𝟙 _)) ψpt
  let π : SchemeHomOver f (j ≫ f) := LA.mul f ψpt (LA.inv f (constPt f c))
  have hπe : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) π =
      LA.one (𝟙 (Spec (CommRingCat.of k))) := by
    simp only [π]
    rw [comp_lawMul, comp_lawInv, comp_constPt, constPt_id]
    exact LA.mul_inv_cancel _ _
  have hπhom : IsHom L LA π :=
    comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle
      k L LA hAab π hπe
  have hψπ : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x ψpt =
        LA.mul t (NeronModelInfra.schemeHomOverComp x π) (constPt t c) := by
    intro T t x
    simp only [π]
    rw [comp_lawMul, comp_lawInv, comp_constPt, LA.mul_assoc, LA.inv_mul_cancel, LA.mul_one]
  have hkey : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
      (a₀ : SchemeHomOver (t ≫ ιη ≫ fQ) (j ≫ f)) (v : SchemeHomOver t gV),
      NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a₀ jG) π =
        LA.nsmul _ nn a₀ := by
    intro T t a₀ v
    let : CommGroup (SchemeHomOver (t ≫ ιη ≫ fQ) (j ≫ f)) :=
      LA.pointCommGroup hAc (t ≫ ιη ≫ fQ)
    have h1 := congrArg (RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ))
      (hφ t (RelativeGroupLaw.baseChangePointOfBase (ιη ≫ fQ) a₀) v)
    rw [RelativeGroupLaw.baseChangePointToBase_mul, baseChangePointToBase_nsmul,
      RelativeGroupLaw.baseChangePointToBase_ofBase] at h1
    have hVψ' : φ.1 ≫ pullback.fst (j ≫ f) (ιη ≫ fQ) = pullback.fst q.1 ιη ≫ ψ := hVψ.symm
    have eL : RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ)
        (NeronModelInfra.schemeHomOverComp
          (act L LQ jG q ιη hqker hqH t (RelativeGroupLaw.baseChangePointOfBase (ιη ≫ fQ) a₀) v)
            φ) =
        NeronModelInfra.schemeHomOverComp
          (L.mul _ (NeronModelInfra.schemeHomOverComp a₀ jG) (toG q ιη v)) ψpt := by
      apply Subtype.ext
      have := congrArg Subtype.val
        (toG_act L LQ jG q ιη hqker hqH t (RelativeGroupLaw.baseChangePointOfBase (ιη ≫ fQ) a₀) v)
      simp only [toG_coe] at this
      simp only [RelativeGroupLaw.baseChangePointToBase_coe, NeronModelInfra.schemeHomOverComp_coe,
        Category.assoc]
      rw [hVψ', ← Category.assoc, this, actG, RelativeGroupLaw.baseChangePointToBase_ofBase]
    have eR : RelativeGroupLaw.baseChangePointToBase (ιη ≫ fQ) (NeronModelInfra.schemeHomOverComp
      v φ) =
        NeronModelInfra.schemeHomOverComp (toG q ιη v) ψpt := by
      apply Subtype.ext
      simp only [RelativeGroupLaw.baseChangePointToBase_coe, NeronModelInfra.schemeHomOverComp_coe,
        Category.assoc, toG_coe]
      rw [hVψ']
    rw [eL, eR, hψπ, hψπ, hπhom] at h1
    set X := NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a₀ jG) π
    set Y := NeronModelInfra.schemeHomOverComp (toG q ιη v) π
    set C := constPt (t ≫ ιη ≫ fQ) c
    set N := LA.nsmul (t ≫ ιη ≫ fQ) nn a₀
    change X * Y * C = Y * C * N at h1
    have h2 : X * (Y * C) = N * (Y * C) := by rw [← Semigroup.mul_assoc, h1, mul_comm _ N]
    exact mul_right_cancel h2
  obtain ⟨hσfl, hσsurj⟩ := flat_and_surjective_of_field (K := K) (k := k) (ιη ≫ fQ)
  have : Flat (ιη ≫ fQ) := hσfl
  have : Surjective (ιη ≫ fQ) := hσsurj
  have : Surjective gV := ⟨fun p => ⟨Classical.arbitrary V, Subsingleton.elim _ _⟩⟩
  have : Flat (gV ≫ ιη ≫ fQ) := inferInstance
  have : Surjective (gV ≫ ιη ≫ fQ) := inferInstance
  have : Epi (pullback.fst (j ≫ f) (gV ≫ ιη ≫ fQ)) := Flat.epi_of_flat_of_surjective _
  have hE : j ≫ π.1 = LA.schemeNsmul nn := by
    rw [← cancel_epi (pullback.fst (j ≫ f) (gV ≫ ιη ≫ fQ))]
    let t₀ : pullback (j ≫ f) (gV ≫ ιη ≫ fQ) ⟶ Spec (CommRingCat.of K) := pullback.snd _ _ ≫ gV
    let a₀ : SchemeHomOver (t₀ ≫ ιη ≫ fQ) (j ≫ f) :=
      ⟨pullback.fst _ _, by simp only [t₀, Category.assoc]; exact pullback.condition⟩
    let v₀ : SchemeHomOver t₀ gV := ⟨pullback.snd _ _, rfl⟩
    have h := congrArg Subtype.val (hkey t₀ a₀ v₀)
    have h' := congrArg Subtype.val (comp_lawNsmul LA a₀ nn (idPt (j ≫ f)))
    rw [comp_idPt] at h'
    rw [← h'] at h
    simp only [NeronModelInfra.schemeHomOverComp_coe, Category.assoc] at h
    exact h
  refine ⟨nn, π, hnn, hπhom, fun t x => ?_⟩
  apply Subtype.ext
  have h' := congrArg Subtype.val (comp_lawNsmul LA x nn (idPt (j ≫ f)))
  rw [comp_idPt] at h'
  rw [← h']
  simp only [NeronModelInfra.schemeHomOverComp_coe, Category.assoc]
  change x.1 ≫ j ≫ π.1 = x.1 ≫ LA.schemeNsmul nn
  rw [hE]

end Main

end RetractionConstruction

end
end AbelianVarieties.NOSProofs.RosenlichtRetractions

namespace GoodReductionJacobian.RelativeGroupLaw
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.RosenlichtRetractions.RetractionConstruction
universe u

theorem exists_retraction_up_to_nsmul_of_proper_subgroup
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    [Smooth (j ≫ f)] (LA : RelativeGroupLaw k (j ≫ f))
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ f)),
      NeronModelInfra.schemeHomOverComp (LA.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))) :
    ∃ (n : ℕ) (π : SchemeHomOver f (j ≫ f)), 0 < n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) π =
          LA.mul t (NeronModelInfra.schemeHomOverComp x π)
            (NeronModelInfra.schemeHomOverComp y π)) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (j ≫ f)),
        NeronModelInfra.schemeHomOverComp
            (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f)) π =
          LA.nsmul t n x := by
  obtain ⟨n, π, hn, hπ, hπj⟩ := exists_retraction k f L hc j LA hj
  exact ⟨n, π, hn, hπ, hπj⟩

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoChevalleyPort053

section Src_DotTwoNeronPort184Part1

noncomputable local instance kaehlerPresheafModuleLocInst184.{w} {A : Type w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U))
      ((AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf f).obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace AbelianVarieties.NOSProofs.InvariantTopForms

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian
open AlgebraicGeometry.Scheme.Hom
  (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
   isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
   eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
   isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension)

universe u

noncomputable section

namespace PullbackSections

open AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}}

abbrev topSec (M : X.Modules) (s : Γ(M, ⊤)) : Γ(M, ⊤) := s

lemma comp_inv_app_pls (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U) (pullbackLocalSection (f ≫ g) s) =
      pullbackLocalSection f (pullbackLocalSection g s) := by
  have h := AlgebraicGeometry.Scheme.Modules.unit_app_comp_pullbackComp_inv f g M U
  exact congrFun (congrArg (fun κ => (ConcreteCategory.hom κ : Γ(M, U) → _)) h) s

lemma comp_hom_app_pls (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    ((pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ U) (pullbackLocalSection f (pullbackLocalSection
      g s)) =
      pullbackLocalSection (f ≫ g) s := by
  rw [← comp_inv_app_pls f g M U s, ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, Scheme.Modules.Hom.id_app]
  rfl

lemma map_app_pls (f : X ⟶ Y) {M N : Y.Modules} (θ : M ⟶ N) (U : Y.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).map θ).app (f ⁻¹ᵁ U) (pullbackLocalSection f s) =
      pullbackLocalSection f (θ.app U s) :=
  (pullbackLocalSection_app f θ s).symm

lemma congr_hom_app_pls {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U))
    (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ U) (hW' : W ≤ f' ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback f').obj M).presheaf.map (homOfLE hW).op
        (((pullbackCongr h).hom.app M).app (f ⁻¹ᵁ U) (pullbackLocalSection f s)) =
      ((Scheme.Modules.pullback f').obj M).presheaf.map (homOfLE hW').op (pullbackLocalSection f' s)
        := by
  subst h
  rfl

lemma congr_inv_app_pls {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U))
    (W : X.Opens) (hW : W ≤ f' ⁻¹ᵁ U) (hW' : W ≤ f ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hW).op
        (((pullbackCongr h).inv.app M).app (f' ⁻¹ᵁ U) (pullbackLocalSection f' s)) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hW').op (pullbackLocalSection f s)
        := by
  subst h
  rfl

lemma pullbackId_hom_app_pls (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ((pullbackId X).hom.app M).app ((𝟙 X) ⁻¹ᵁ U) (pullbackLocalSection (𝟙 X) s) = s := by
  rw [app_pullbackLocalSection]
  have h := conjugateEquiv_pullbackId_hom X
  have h2 : (pullbackPushforwardAdjunction (𝟙 X)).homEquiv M _ ((pullbackId X).hom.app M) =
      (pushforwardId X).inv.app M := by
    rw [← h]
    rfl
  rw [h2]
  rfl

lemma app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) :=
  (SchemeTheory.DifferentialPullback.Locality.app_naturality φ i x).symm

lemma congr_hom_app_pls_top {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤ (pullbackLocalSection f s) = pullbackLocalSection f' s := by
  subst h; rfl

lemma congr_inv_app_pls_top {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).inv.app M).app ⊤ (pullbackLocalSection f' s) = pullbackLocalSection f s := by
  subst h; rfl

lemma comp_inv_app_pls_top (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp f g).inv.app M).app ⊤ (pullbackLocalSection (f ≫ g) s) =
      pullbackLocalSection f (pullbackLocalSection g s) :=
  comp_inv_app_pls f g M ⊤ s

lemma comp_hom_app_pls_top (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp f g).hom.app M).app ⊤ (pullbackLocalSection f (pullbackLocalSection g s)) =
      pullbackLocalSection (f ≫ g) s :=
  comp_hom_app_pls f g M ⊤ s

lemma map_app_pls_top (f : X ⟶ Y) {M N : Y.Modules} (θ : M ⟶ N) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map θ).app ⊤ (pullbackLocalSection f s) =
      pullbackLocalSection f (θ.app ⊤ s) :=
  map_app_pls f θ ⊤ s

lemma app_smul_top {M N : X.Modules} (φ : M ⟶ N) (r : Γ(X, ⊤)) (x : Γ(M, ⊤)) :
    φ.app ⊤ (r • topSec M x) = r • topSec N (φ.app ⊤ x) :=
  Scheme.Modules.Hom.app_smul φ r x

lemma map_homOfLE_top (M : X.Modules) (s : Γ(M, ⊤)) (h : (⊤ : X.Opens) ≤ ⊤) :
    M.presheaf.map (homOfLE h).op s = s := by
  have : homOfLE h = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]; rfl

private lemma triple_hom_app_restrict {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (k : X ⟶ T)
    (hk : (f ≫ g) ≫ h = k) (M : T.Modules) (U : T.Opens) (s : Γ(M, U))
    (hi : (⊤ : X.Opens) ≤ f ⁻¹ᵁ g ⁻¹ᵁ h ⁻¹ᵁ U) (hj : (⊤ : X.Opens) ≤ k ⁻¹ᵁ U) :
    ((pullbackCongr hk).hom.app M).app ⊤
      (((pullbackComp (f ≫ g) h).hom.app M).app ⊤
        (((pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M)).app ⊤
          (((Scheme.Modules.pullback f).obj
            ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M))).presheaf.map
            (homOfLE hi).op (pullbackLocalSection f
              (pullbackLocalSection g (pullbackLocalSection h s)))))) =
      ((Scheme.Modules.pullback k).obj M).presheaf.map (homOfLE hj).op
        (pullbackLocalSection k s) := by
  let i := homOfLE hi
  have e₁ := app_map ((pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M)) i
    (pullbackLocalSection f (pullbackLocalSection g (pullbackLocalSection h s)))
  have e₁' := comp_hom_app_pls f g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U)
    (pullbackLocalSection h s)
  have e₂ := app_map ((pullbackComp (f ≫ g) h).hom.app M) i
    (pullbackLocalSection (f ≫ g) (pullbackLocalSection h s))
  have e₂' := comp_hom_app_pls (f ≫ g) h M U s
  have e₃ := app_map ((pullbackCongr hk).hom.app M) i
    (pullbackLocalSection ((f ≫ g) ≫ h) s)
  have e₃' := congr_hom_app_pls hk M U s ⊤ hi hj
  have c₁ := e₁.trans (congrArg (fun w =>
    ((Scheme.Modules.pullback (f ≫ g)).obj
      ((Scheme.Modules.pullback h).obj M)).presheaf.map i.op w) e₁')
  have c₂ := e₂.trans (congrArg (fun w =>
    ((Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj M).presheaf.map i.op w) e₂')
  have c₃ := e₃.trans e₃'
  exact ((congrArg (fun w => ((pullbackCongr hk).hom.app M).app ⊤ w)
    ((congrArg (fun w => ((pullbackComp (f ≫ g) h).hom.app M).app ⊤ w) c₁).trans c₂)).trans c₃)

end PullbackSections

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K)) (LG :
  RelativeGroupLaw K g) (d : ℕ)

abbrev mulMap : pullback g g ⟶ G :=
  (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g,
    pullback.condition.symm⟩).1

lemma mulMap_comp : mulMap g LG ≫ g = pullback.fst g g ≫ g :=
  (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g,
    pullback.condition.symm⟩).2

lemma isPullback_mulMap : IsPullback (mulMap g LG) (pullback.fst g g) g g :=
  GoodReductionJacobian.RelativeGroupLaw.isPullback_mul_fst LG

variable (V : G.Opens) (hV : IsAffineOpen V)

abbrev XV : Scheme.{u} := ↑(pullback.fst g g ⁻¹ᵁ V)

abbrev gXV : XV g V ⟶ Spec (CommRingCat.of Γ(G, V)) := (pullback.fst g g ∣_ V) ≫ hV.isoSpec.hom

abbrev φ₂ : XV g V ⟶ G := (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.snd g g

abbrev φm : XV g V ⟶ G := (pullback.fst g g ⁻¹ᵁ V).ι ≫ mulMap g LG

abbrev baseV : Spec (CommRingCat.of Γ(G, V)) ⟶ Spec (CommRingCat.of K) :=
  let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
  Spec.map (CommRingCat.ofHom (algebraMap K Γ(G, V)))

lemma isoSpec_hom_baseV : hV.isoSpec.hom ≫ baseV g V = V.ι ≫ g := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) hV (le_top : V ≤ g ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← IsAffineOpen.isoSpec_inv_ι] at h
  change hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appLE ⊤ V le_top).hom) = _
  rw [CommRingCat.ofHom_hom, Spec.map_comp, h, Category.assoc, Iso.hom_inv_id_assoc]

lemma φ₂_comm : φ₂ g V ≫ g = gXV g V hV ≫ baseV g V := by
  simp only [Category.assoc]
  rw [isoSpec_hom_baseV, ← Category.assoc (pullback.fst g g ∣_ V), morphismRestrict_ι,
    Category.assoc,
    pullback.condition]

lemma φm_comm : φm g LG V ≫ g = gXV g V hV ≫ baseV g V := by
  simp only [Category.assoc]
  rw [isoSpec_hom_baseV, ← Category.assoc (pullback.fst g g ∣_ V), morphismRestrict_ι,
    Category.assoc,
    mulMap_comp]

lemma isPullback_φ₂ : IsPullback (φ₂ g V) (gXV g V hV) g (baseV g V) := by
  have P := (isPullback_morphismRestrict (pullback.fst g g) V).flip.paste_horiz
    (IsPullback.of_hasPullback g g).flip
  refine P.of_iso (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, isoSpec_hom_baseV]

lemma isPullback_φm : IsPullback (φm g LG V) (gXV g V hV) g (baseV g V) := by
  have P := (isPullback_morphismRestrict (pullback.fst g g) V).flip.paste_horiz (isPullback_mulMap g
    LG)
  refine P.of_iso (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, isoSpec_hom_baseV]

lemma exists_θ [SmoothOfRelativeDimension d g] (φ : XV g V ⟶ G) (hφ : φ ≫ g = gXV g V hV ≫ baseV g
  V)
    (hpb : IsPullback φ (gXV g V hV) g (baseV g V)) :
    let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    ∃ θ : (Scheme.Modules.pullback φ).obj (g.topDifferentials d) ⟶ (gXV g V hV).topDifferentials d,
    IsIso θ ∧
      ∀ (U : G.Opens) (_hU : IsAffineOpen U) (W : (XV g V).Opens) (_hW : IsAffineOpen W)
        (hWU : W ≤ φ
        ⁻¹ᵁ U),
        let _ : Algebra K Γ(G, U) := g.sectionsAlgebra U
        let _ : Algebra Γ(G, V) Γ(XV g V, W) := (gXV g V hV).sectionsAlgebra W
        let : Algebra Γ(G, U) Γ((XV g V), W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra K Γ((XV g V), W)] [IsScalarTower K Γ(G, V) Γ((XV g V), W)] [IsScalarTower K Γ(G,
          U) Γ((XV g V), W)]
          (η : ⋀[Γ(G, U)]^d (g.kaehlerPresheaf.obj (op U))),
          ((gXV g V hV).topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (g.topToSections d U η))) =
            (gXV g V hV).topToSections d W (NeronModelInfra.TopFormOrder.topFormMap K Γ(G, V) Γ(G,
              U) Γ((XV g V), W) d η) := by
  intro algV
  obtain ⟨θ, hθ⟩ := exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    g (gXV g V hV) φ hφ d
  exact ⟨θ,
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
    g (gXV g V hV) φ hpb d θ hθ, hθ⟩

variable [SmoothOfRelativeDimension d g]

def θ₂ : (Scheme.Modules.pullback (φ₂ g V)).obj (g.topDifferentials d) ⟶ (gXV g V
  hV).topDifferentials d :=
  (exists_θ g d V hV (φ₂ g V) (φ₂_comm g V hV) (isPullback_φ₂ g V hV)).choose

def θm : (Scheme.Modules.pullback (φm g LG V)).obj (g.topDifferentials d) ⟶ (gXV g V
  hV).topDifferentials d :=
  (exists_θ g d V hV (φm g LG V) (φm_comm g LG V hV) (isPullback_φm g LG V hV)).choose

scoped instance : IsIso (θ₂ g d V hV) := (exists_θ g d V hV (φ₂ g V) (φ₂_comm g V hV) (isPullback_φ₂
  g V hV)).choose_spec.1
scoped instance : IsIso (θm g LG d V hV) :=
  (exists_θ g d V hV (φm g LG V) (φm_comm g LG V hV) (isPullback_φm g LG V hV)).choose_spec.1

def Ψ : (Scheme.Modules.pullback (φm g LG V)).obj (g.topDifferentials d) ≅
    (Scheme.Modules.pullback (φ₂ g V)).obj (g.topDifferentials d) :=
  asIso (θm g LG d V hV) ≪≫ (asIso (θ₂ g d V hV)).symm

abbrev σV : (↑V : Scheme.{u}) ⟶ XV g V :=
  IsOpenImmersion.lift (pullback.fst g g ⁻¹ᵁ V).ι
    (pullback.lift V.ι (LG.one (V.ι ≫ g)).1 (by rw [(LG.one (V.ι ≫ g)).2]))
    (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change (pullback.lift V.ι (LG.one (V.ι ≫ g)).1 _ ≫ pullback.fst g g).base z ∈ (V : Set G)
      rw [pullback.lift_fst]
      exact z.2)

lemma σV_φm : σV g LG V ≫ φm g LG V = V.ι := by
  change σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ mulMap g LG = V.ι
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  have hψ : pullback.lift V.ι (LG.one (V.ι ≫ g)).1 (by rw [(LG.one (V.ι ≫ g)).2]) ≫ (pullback.fst g
    g ≫ g) =
      V.ι ≫ g := by rw [pullback.lift_fst_assoc]
  have key := congrArg Subtype.val (LG.mul_natural (pullback.fst g g ≫ g) (V.ι ≫ g) _ hψ
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  have h1 : schemeHomOverComp _ hψ ⟨pullback.fst g g, rfl⟩ = (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ g)
    g) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have h2 : schemeHomOverComp _ hψ ⟨pullback.snd g g, pullback.condition.symm⟩ = LG.one (V.ι ≫ g) :=
    Subtype.ext (pullback.lift_snd _ _ _)
  rw [h1, h2, LG.mul_one] at key
  exact key

lemma σV_φ₂ : σV g LG V ≫ φ₂ g V = (LG.one (V.ι ≫ g)).1 := by
  change σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.snd g g = _
  rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]

abbrev eV : (↑V : Scheme.{u}) ⟶ G := (LG.one (V.ι ≫ g)).1

def trivV : (Scheme.Modules.pullback V.ι).obj (g.topDifferentials d) ≅
    (Scheme.Modules.pullback (eV g LG V)).obj (g.topDifferentials d) :=
  ((Scheme.Modules.pullbackCongr (σV_φm g LG V)).app (g.topDifferentials d)).symm ≪≫
    ((Scheme.Modules.pullbackComp (σV g LG V) (φm g LG V)).app (g.topDifferentials d)).symm ≪≫
    (Scheme.Modules.pullback (σV g LG V)).mapIso (Ψ g LG d V hV) ≪≫
    (Scheme.Modules.pullbackComp (σV g LG V) (φ₂ g V)).app (g.topDifferentials d) ≪≫
    (Scheme.Modules.pullbackCongr (σV_φ₂ g LG V)).app (g.topDifferentials d)

abbrev e₀ : Spec (CommRingCat.of K) ⟶ G := (LG.one (𝟙 _)).1

lemma eV_eq : eV g LG V = (V.ι ≫ g) ≫ e₀ g LG :=
  (congrArg Subtype.val (LG.one_natural (𝟙 _) (V.ι ≫ g) (V.ι ≫ g) (Category.comp_id _))).symm

lemma eV_preimage_eq_top {U : G.Opens} (hU : ∀ p : Spec (CommRingCat.of K), (e₀ g LG).base p ∈ U) :
    (eV g LG V) ⁻¹ᵁ U = ⊤ := by
  ext v
  constructor
  · intro; trivial
  · intro _
    change (eV g LG V).base v ∈ U
    rw [eV_eq, Scheme.Hom.comp_apply]
    exact hU _

section smooth

lemma isInvertible_L : Scheme.Modules.IsInvertible (g.topDifferentials d) :=
  (AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension g d).2

lemma exists_frame_nhds_unit : ∃ (U : G.Opens) (s : Γ(g.topDifferentials d, U)),
    (∀ p : Spec (CommRingCat.of K), (e₀ g LG).base p ∈ U) ∧ Scheme.Modules.IsFrameOn s U := by
  obtain ⟨U, s, hU, hs⟩ := (isInvertible_L g d).exists_isFrameOn ((e₀ g LG).base (show Spec
    (CommRingCat.of K) from IsLocalRing.closedPoint K))
  refine ⟨U, s, fun p => ?_, hs⟩
  have : p = (show Spec (CommRingCat.of K) from IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  rw [this]; exact hU

lemma exists_frame_eV : ∃ t : Γ((Scheme.Modules.pullback (eV g LG V)).obj (g.topDifferentials d),
  ⊤),
    Scheme.Modules.IsFrameOn t ⊤ := by
  obtain ⟨U, s, hU, hs⟩ := exists_frame_nhds_unit g LG d
  have htop : (eV g LG V) ⁻¹ᵁ U = ⊤ := eV_preimage_eq_top g LG V hU
  refine ⟨((Scheme.Modules.pullback (eV g LG V)).obj (g.topDifferentials d)).presheaf.map (eqToHom
    htop.symm).op
    (Scheme.Modules.pullbackLocalSection (eV g LG V) s), ?_⟩
  have h := (hs.pullbackLocalSection (eV g LG V))
  exact (h.map (eqToHom htop.symm)).mono htop.ge

include LG hV in
lemma exists_frame_pullback_ι : ∃ t : Γ((Scheme.Modules.pullback V.ι).obj (g.topDifferentials d),
  ⊤),
    Scheme.Modules.IsFrameOn t ⊤ := by
  obtain ⟨t, ht⟩ := exists_frame_eV g LG d V
  exact ⟨(trivV g LG d V hV).inv.app ⊤ t, ht.map_iso (trivV g LG d V hV).symm⟩

def U₀ : G.Opens := (exists_frame_nhds_unit g LG d).choose

def s₀ : Γ(g.topDifferentials d, U₀ g LG d) := (exists_frame_nhds_unit g LG d).choose_spec.choose
lemma U₀_spec : ∀ p : Spec (CommRingCat.of K), (e₀ g LG).base p ∈ U₀ g LG d :=
  (exists_frame_nhds_unit g LG d).choose_spec.choose_spec.1
lemma s₀_frame : Scheme.Modules.IsFrameOn (s₀ g LG d) (U₀ g LG d) :=
  (exists_frame_nhds_unit g LG d).choose_spec.choose_spec.2

abbrev ιV : XV g V ⟶ pullback g g := (pullback.fst g g ⁻¹ᵁ V).ι

abbrev Lm : (pullback g g).Modules := (Scheme.Modules.pullback (mulMap g LG)).obj
  (g.topDifferentials d)

abbrev L₂ : (pullback g g).Modules := (Scheme.Modules.pullback (pullback.snd g g)).obj
  (g.topDifferentials d)

def cVm : (Scheme.Modules.pullback (ιV g V)).obj (Lm g LG d) ≅
    (Scheme.Modules.pullback (φm g LG V)).obj (g.topDifferentials d) :=
  (Scheme.Modules.pullbackComp (ιV g V) (mulMap g LG)).app (g.topDifferentials d)

def cV2 : (Scheme.Modules.pullback (ιV g V)).obj (L₂ g d) ≅
    (Scheme.Modules.pullback (φ₂ g V)).obj (g.topDifferentials d) :=
  (Scheme.Modules.pullbackComp (ιV g V) (pullback.snd g g)).app (g.topDifferentials d)

def ΨV' : (Scheme.Modules.pullback (ιV g V)).obj (Lm g LG d) ≅ (Scheme.Modules.pullback (ιV g
  V)).obj (L₂ g d) :=
  cVm g LG d V ≪≫ Ψ g LG d V hV ≪≫ (cV2 g d V).symm

lemma pullback_map_pullbackComp_hom_app {X' X P S : Scheme.{u}} (j : X' ⟶ X) (ι : X ⟶ P) (ι' : X' ⟶
  P)
    (e : j ≫ ι = ι') (m : P ⟶ S) (L : S.Modules) :
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp ι m).app L).hom =
      ((Scheme.Modules.pullbackComp j ι).app ((Scheme.Modules.pullback m).obj L)).hom ≫
        ((Scheme.Modules.pullbackCongr e).app ((Scheme.Modules.pullback m).obj L)).hom ≫
        ((Scheme.Modules.pullbackComp ι' m).app L).hom ≫
        ((Scheme.Modules.pullbackCongr (show j ≫ ι ≫ m = ι' ≫ m by rw [← e, Category.assoc])).app
          L).inv ≫
        ((Scheme.Modules.pullbackComp j (ι ≫ m)).app L).inv := by
  subst e
  have h := Scheme.Modules.pseudofunctor_associativity j ι m
  rw [← Functor.isoWhiskerRight_inv, Iso.inv_comp_eq, Iso.inv_comp_eq] at h
  have hL := NatTrans.congr_app h L
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj, eqToHom_app, Category.id_comp] at hL
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.app_hom, Iso.app_inv, eqToIso.inv,
    eqToHom_app,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.comp_obj]
  rw [← Category.assoc, hL]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [Iso.hom_inv_id_app, Category.comp_id]

lemma ΨV'_compat_assembly {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {Am Pm Ω P2 A2 : C} {Bm Am' Pm' Qm Ω' Q2 P2' A2' B2 : D}
    (cVm : Am ≅ Pm) (θm : Pm ⟶ Ω) [IsIso θm] (θ₂ : P2 ⟶ Ω) [IsIso θ₂] (cV2 : A2 ≅ P2)
    (compLm : F.obj Am ≅ Bm) (congrLm : Bm ≅ Am') (cVm' : Am' ≅ Pm') (θm' : Pm' ⟶ Ω') [IsIso θm']
    (θ₂' : P2' ⟶ Ω') [IsIso θ₂'] (cV2' : A2' ≅ P2') (compL₂ : F.obj A2 ≅ B2) (congrL₂ : B2 ≅ A2')
    (θj : F.obj Ω ⟶ Ω')
    {compjm : F.obj Pm ≅ Qm} {congrχm : Qm ≅ Pm'} {compj2 : F.obj P2 ≅ Q2} {congrχ2 : Q2 ≅ P2'}
    (Cm : θm' = congrχm.inv ≫ compjm.inv ≫ F.map θm ≫ θj)
    (C2 : θ₂' = congrχ2.inv ≫ compj2.inv ≫ F.map θ₂ ≫ θj)
    {cVmK : Am ≅ Pm} {compLmK : F.obj Am ≅ Bm} {congrLmK : Bm ≅ Am'} {cVmK' : Am' ≅ Pm'}
    {congrχmK : Qm ≅ Pm'} {compjmK : F.obj Pm ≅ Qm}
    (Km : F.map cVmK.hom = compLmK.hom ≫ congrLmK.hom ≫ cVmK'.hom ≫ congrχmK.inv ≫ compjmK.inv)
    {cV2K : A2 ≅ P2} {compL₂K : F.obj A2 ≅ B2} {congrL₂K : B2 ≅ A2'} {cV2K' : A2' ≅ P2'}
    {congrχ2K : Q2 ≅ P2'} {compj2K : F.obj P2 ≅ Q2}
    (K2 : F.map cV2K.hom = compL₂K.hom ≫ congrL₂K.hom ≫ cV2K'.hom ≫ congrχ2K.inv ≫ compj2K.inv)
    (h1 : cVmK = cVm) (h2 : compLmK = compLm) (h3 : congrLmK = congrLm) (h4 : cVmK' = cVm')
    (h5 : congrχmK = congrχm) (h6 : compjmK = compjm)
    (h1' : cV2K = cV2) (h2' : compL₂K = compL₂) (h3' : congrL₂K = congrL₂) (h4' : cV2K' = cV2')
    (h5' : congrχ2K = congrχ2) (h6' : compj2K = compj2) :
    F.mapIso (cVm ≪≫ (asIso θm ≪≫ (asIso θ₂).symm) ≪≫ cV2.symm) =
      (compLm ≪≫ congrLm) ≪≫ (cVm' ≪≫ (asIso θm' ≪≫ (asIso θ₂').symm) ≪≫ cV2'.symm) ≪≫
        (compL₂ ≪≫ congrL₂).symm := by
  subst h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
  have Em : F.map cVmK.hom ≫ F.map θm ≫ θj = compLmK.hom ≫ congrLmK.hom ≫ cVmK'.hom ≫ θm' := by
    rw [Cm, Km]; simp only [Category.assoc]
  have E2 : F.map cV2K.hom ≫ F.map θ₂ ≫ θj = compL₂K.hom ≫ congrL₂K.hom ≫ cV2K'.hom ≫ θ₂' := by
    rw [C2, K2]; simp only [Category.assoc]
  have E2' : θj = (F.map (inv θ₂) ≫ F.map cV2K.inv) ≫ compL₂K.hom ≫ congrL₂K.hom ≫ cV2K'.hom ≫ θ₂'
    := by
    rw [← E2]
    simp only [Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_assoc,
      IsIso.inv_hom_id, F.map_id, Category.id_comp]
  ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Functor.map_comp,
    Category.assoc]
  have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ Em; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra1); rw [← hra1, E2']
  simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc,
    IsIso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, ← F.map_comp]

theorem chain_congr
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A
      C]
    [IsScalarTower A B C]
    {X Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A)) (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (hψ : ψ ≫ gZ = gY ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap B C))) (d : ℕ)
    (θψ : (Scheme.Modules.pullback ψ).obj (gZ.topDifferentials d) ⟶ gY.topDifferentials d)
    (hθψ : ∀ (U : Z.Opens) (_hU : IsAffineOpen U) (W : Y.Opens) (_hW : IsAffineOpen W) (hWU : W ≤ ψ
      ⁻¹ᵁ U),
        let := gZ.sectionsAlgebra U
        let := gY.sectionsAlgebra W
        let : Algebra Γ(Z, U) Γ(Y, W) := (ψ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(Y, W)] [IsScalarTower A B Γ(Y, W)] [IsScalarTower A Γ(Z, U) Γ(Y, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gY.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θψ.app (ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection ψ (gZ.topToSections d U η))) =
            gY.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Z, U) Γ(Y, W) d η))
    (θφ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθφ : ∀ (U : Y.Opens) (_hU : IsAffineOpen U) (W : X.Opens) (_hW : IsAffineOpen W) (hWU : W ≤ φ
      ⁻¹ᵁ U),
        let := gY.sectionsAlgebra U
        let := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra B Γ(X, W)] [IsScalarTower B C Γ(X, W)] [IsScalarTower B Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θφ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap B C Γ(Y, U) Γ(X, W) d η))
    (χ : X ⟶ Z) (hχ : φ ≫ ψ = χ)
    (θ : (Scheme.Modules.pullback χ).obj (gZ.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Z.Opens) (_hU : IsAffineOpen U) (W : X.Opens) (_hW : IsAffineOpen W)
      (hWU : W ≤ χ ⁻¹ᵁ
      U),
        let := gZ.sectionsAlgebra U
        let := gX.sectionsAlgebra W
        let : Algebra Γ(Z, U) Γ(X, W) := (χ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A C Γ(X, W)] [IsScalarTower A Γ(Z, U) Γ(X, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (χ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection χ (gZ.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A C Γ(Z, U) Γ(X, W) d η))
              :
    θ = ((Scheme.Modules.pullbackCongr hχ).app (gZ.topDifferentials d)).inv ≫
      ((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv ≫
      (Scheme.Modules.pullback φ).map θψ ≫ θφ := by
  subst hχ
  refine (eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
    gZ gY gX ψ hψ φ hφ d θψ hθψ θφ hθφ θ hθ).trans ?_
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.app_inv, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp]

lemma isScalarTower_sectionsAlgebra (V' : G.Opens) (hle : V' ≤ V) :
    let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
    let _ : Algebra K Γ(G, V') := g.sectionsAlgebra V'
    let : Algebra Γ(G, V) Γ(G, V') := (G.presheaf.map (homOfLE hle).op).hom.toAlgebra
    IsScalarTower K Γ(G, V) Γ(G, V') :=
  SchemeTheory.DifferentialPullback.Construction.tower_sections
    g hle

lemma homOfLE_gXV (V' : G.Opens) (hV' : IsAffineOpen V') (hle : V' ≤ V) :
    (pullback g g).homOfLE (fun _ hx => hle hx) ≫ gXV g V hV =
      gXV g V' hV' ≫ Spec.map (G.presheaf.map (homOfLE hle).op) := by
  have h1 : (pullback g g).homOfLE (fun _ hx => hle hx) ≫ (pullback.fst g g ∣_ V) =
      (pullback.fst g g ∣_ V') ≫ G.homOfLE hle := by
    rw [← cancel_mono V.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ pullback.fst g g)
        ((pullback g g).homOfLE_ι (fun _ hx => hle hx)))
  change (pullback g g).homOfLE (fun _ hx => hle hx) ≫ (pullback.fst g g ∣_ V) ≫ hV.isoSpec.hom =
    ((pullback.fst g g ∣_ V') ≫ hV'.isoSpec.hom) ≫ Spec.map (G.presheaf.map (homOfLE hle).op)
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom,
    IsAffineOpen.isoSpec_hom,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map]

lemma ΨV'_compat (V' : G.Opens) (hV' : IsAffineOpen V') (hle : V' ≤ V) :
    let j : XV g V' ⟶ XV g V := (pullback g g).homOfLE (fun _ hx => hle hx)
    (Scheme.Modules.pullback j).mapIso (ΨV' g LG d V hV) =
      ((Scheme.Modules.pullbackComp j (ιV g V)).app (Lm g LG d) ≪≫
        (Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι (fun _ hx => hle hx))).app (Lm g LG
          d)) ≪≫
      ΨV' g LG d V' hV' ≪≫
      ((Scheme.Modules.pullbackComp j (ιV g V)).app (L₂ g d) ≪≫
        (Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι (fun _ hx => hle hx))).app (L₂ g
          d)).symm := by
  intro j
  let aV : Algebra K Γ(G, V) := g.sectionsAlgebra V
  let aV' : Algebra K Γ(G, V') := g.sectionsAlgebra V'
  let aVV' : Algebra Γ(G, V) Γ(G, V') := (G.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower K Γ(G, V) Γ(G, V') := isScalarTower_sectionsAlgebra g V V' hle
  have hφ : j ≫ gXV g V hV = gXV g V' hV' ≫
      Spec.map (CommRingCat.ofHom (algebraMap (G.presheaf.obj (op V)) (G.presheaf.obj (op V')))) :=
        by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact homOfLE_gXV g V hV V' hV' hle
  obtain ⟨θj, hθj⟩ :=
    exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
      (gXV g V hV) (gXV g V' hV') j hφ d
  have hjι : j ≫ ιV g V = ιV g V' := (pullback g g).homOfLE_ι _
  have hχm : j ≫ φm g LG V = φm g LG V' := by
    change j ≫ (ιV g V ≫ mulMap g LG) = ιV g V' ≫ mulMap g LG
    rw [← Category.assoc, hjι]
  have hχ2 : j ≫ φ₂ g V = φ₂ g V' := by
    change j ≫ (ιV g V ≫ pullback.snd g g) = ιV g V' ≫ pullback.snd g g
    rw [← Category.assoc, hjι]
  have Cm := chain_congr g (gXV g V hV) (gXV g V' hV') (φm g LG V) (φm_comm g LG V hV) j hφ d
    (θm g LG d V hV) (exists_θ g d V hV (φm g LG V) (φm_comm g LG V hV) (isPullback_φm g LG V
      hV)).choose_spec.2
    θj hθj (φm g LG V') hχm (θm g LG d V' hV')
    (exists_θ g d V' hV' (φm g LG V') (φm_comm g LG V' hV') (isPullback_φm g LG V'
      hV')).choose_spec.2
  have C2 := chain_congr g (gXV g V hV) (gXV g V' hV') (φ₂ g V) (φ₂_comm g V hV) j hφ d
    (θ₂ g d V hV) (exists_θ g d V hV (φ₂ g V) (φ₂_comm g V hV) (isPullback_φ₂ g V hV)).choose_spec.2
    θj hθj (φ₂ g V') hχ2 (θ₂ g d V' hV')
    (exists_θ g d V' hV' (φ₂ g V') (φ₂_comm g V' hV') (isPullback_φ₂ g V' hV')).choose_spec.2
  have Km := pullback_map_pullbackComp_hom_app j (ιV g V) (ιV g V') hjι (mulMap g LG)
    (g.topDifferentials d)
  have K2 := pullback_map_pullbackComp_hom_app j (ιV g V) (ιV g V') hjι (pullback.snd g g)
    (g.topDifferentials d)
  exact ΨV'_compat_assembly (Scheme.Modules.pullback j) (cVm g LG d V) (θm g LG d V hV) (θ₂ g d V
    hV) (cV2 g d V)
    ((Scheme.Modules.pullbackComp j (ιV g V)).app (Lm g LG d))
    ((Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι (fun _ hx => hle hx))).app (Lm g LG d))
    (cVm g LG d V') (θm g LG d V' hV') (θ₂ g d V' hV') (cV2 g d V')
    ((Scheme.Modules.pullbackComp j (ιV g V)).app (L₂ g d))
    ((Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι (fun _ hx => hle hx))).app (L₂ g d))
    θj Cm C2 Km K2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

lemma exists_Ψglob : ∃ Ψg : Lm g LG d ≅ L₂ g d, ∀ (U : G.Opens) (hU : IsAffineOpen U),
    (Scheme.Modules.pullback (ιV g U)).mapIso Ψg = ΨV' g LG d U hU := by
  have hsurj : ∀ (V V' : G.Opens), pullback.fst g g ⁻¹ᵁ V' ≤ pullback.fst g g ⁻¹ᵁ V → V' ≤ V := by
    intro V V' h x hx
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := g) x x rfl
    have hz' : z ∈ pullback.fst g g ⁻¹ᵁ V := h (by
      change (pullback.fst g g).base z ∈ V'
      rw [hz]
      exact hx)
    rw [← hz]; exact hz'
  have hU : ⨆ V : G.affineOpens, pullback.fst g g ⁻¹ᵁ (V : G.Opens) = ⊤ :=
    (pullback.fst g g).iSup_preimage_eq_top (iSup_affineOpens_eq_top G)
  have hB : ∀ i j : G.affineOpens,
      pullback.fst g g ⁻¹ᵁ (i : G.Opens) ⊓ pullback.fst g g ⁻¹ᵁ (j : G.Opens) ≤
        ⨆ (k : {k : G.affineOpens // pullback.fst g g ⁻¹ᵁ (k : G.Opens) ≤
            pullback.fst g g ⁻¹ᵁ (i : G.Opens) ⊓ pullback.fst g g ⁻¹ᵁ (j : G.Opens)}),
          pullback.fst g g ⁻¹ᵁ ((k.1 : G.affineOpens) : G.Opens) := by
    intro i j z hz
    have hx : (pullback.fst g g).base z ∈ ((i : G.Opens) ⊓ (j : G.Opens) : G.Opens) := hz
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWle⟩ :=
      G.isBasis_affineOpens.exists_subset_of_mem_open hx ((i : G.Opens) ⊓ (j : G.Opens)).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, fun y hy => hWle hy⟩, hxW⟩
  have he : ∀ (i j : G.affineOpens)
      (h : pullback.fst g g ⁻¹ᵁ (j : G.Opens) ≤ pullback.fst g g ⁻¹ᵁ (i : G.Opens)),
      (Scheme.Modules.pullback ((pullback g g).homOfLE h)).mapIso (ΨV' g LG d i i.2) =
        ((Scheme.Modules.pullbackComp ((pullback g g).homOfLE h) (ιV g i)).app (Lm g LG d) ≪≫
            (Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι h)).app (Lm g LG d)) ≪≫
          ΨV' g LG d j j.2 ≪≫
          ((Scheme.Modules.pullbackComp ((pullback g g).homOfLE h) (ιV g i)).app (L₂ g d) ≪≫
            (Scheme.Modules.pullbackCongr ((pullback g g).homOfLE_ι h)).app (L₂ g d)).symm :=
    fun i j h => ΨV'_compat g LG d i i.2 j j.2 (hsurj i j h)
  obtain ⟨Ψg, hΨ, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_iSup_eq_top
      (Lm g LG d) (L₂ g d) (fun V : G.affineOpens => pullback.fst g g ⁻¹ᵁ (V : G.Opens)) hU hB
      (fun V => ΨV' g LG d V V.2) he
  exact ⟨Ψg, fun U hU => hΨ ⟨U, hU⟩⟩

def Ψglob : Lm g LG d ≅ L₂ g d := (exists_Ψglob g LG d).choose
lemma Ψglob_restrict (U : G.Opens) (hU : IsAffineOpen U) :
    (Scheme.Modules.pullback (ιV g U)).mapIso (Ψglob g LG d) = ΨV' g LG d U hU :=
  (exists_Ψglob g LG d).choose_spec U hU

abbrev σ : G ⟶ pullback g g :=
  pullback.lift (𝟙 G) (g ≫ e₀ g LG) (by rw [Category.id_comp, Category.assoc, (LG.one (𝟙 _)).2,
    Category.comp_id])

lemma σ_mulMap : σ g LG ≫ mulMap g LG = 𝟙 G := by
  have hψ : σ g LG ≫ (pullback.fst g g ≫ g) = 𝟙 G ≫ g := by rw [pullback.lift_fst_assoc]
  have key := congrArg Subtype.val (LG.mul_natural (pullback.fst g g ≫ g) (𝟙 G ≫ g) _ hψ
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  have h1 : schemeHomOverComp _ hψ ⟨pullback.fst g g, rfl⟩ = (⟨𝟙 G, rfl⟩ : SchemeHomOver (𝟙 G ≫ g)
    g) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have h2 : schemeHomOverComp _ hψ ⟨pullback.snd g g, pullback.condition.symm⟩ = LG.one (𝟙 G ≫ g) :=
    by
    refine Subtype.ext ?_
    rw [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_snd]
    exact (congrArg Subtype.val (LG.one_natural (𝟙 _) (𝟙 G ≫ g) (𝟙 G ≫ g) (Category.comp_id _)))
  rw [h1, h2, LG.mul_one] at key
  exact key

lemma σ_snd : σ g LG ≫ pullback.snd g g = g ≫ e₀ g LG := pullback.lift_snd _ _ _

def triv : (Scheme.Modules.pullback (𝟙 G)).obj (g.topDifferentials d) ≅
    (Scheme.Modules.pullback (g ≫ e₀ g LG)).obj (g.topDifferentials d) :=
  ((Scheme.Modules.pullbackCongr (σ_mulMap g LG)).app (g.topDifferentials d)).symm ≪≫
    ((Scheme.Modules.pullbackComp (σ g LG) (mulMap g LG)).app (g.topDifferentials d)).symm ≪≫
    (Scheme.Modules.pullback (σ g LG)).mapIso (Ψglob g LG d) ≪≫
    (Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).app (g.topDifferentials d) ≪≫
    (Scheme.Modules.pullbackCongr (σ_snd g LG)).app (g.topDifferentials d)

lemma ge₀_preimage_eq_top {U : G.Opens} (hU : ∀ p : Spec (CommRingCat.of K), (e₀ g LG).base p ∈ U) :
    (g ≫ e₀ g LG) ⁻¹ᵁ U = ⊤ := by
  ext v
  constructor
  · intro; trivial
  · intro _
    change (g ≫ e₀ g LG).base v ∈ U
    rw [Scheme.Hom.comp_apply]
    exact hU _

def tglob : Γ((Scheme.Modules.pullback (g ≫ e₀ g LG)).obj (g.topDifferentials d), ⊤) :=
  ((Scheme.Modules.pullback (g ≫ e₀ g LG)).obj (g.topDifferentials d)).presheaf.map
    (eqToHom (ge₀_preimage_eq_top g LG (U₀_spec g LG d)).symm).op
    (Scheme.Modules.pullbackLocalSection (g ≫ e₀ g LG) (s₀ g LG d))

lemma tglob_frame : Scheme.Modules.IsFrameOn (tglob g LG d) ⊤ :=
  (((s₀_frame g LG d).pullbackLocalSection (g ≫ e₀ g LG)).map
    (eqToHom (ge₀_preimage_eq_top g LG (U₀_spec g LG d)).symm)).mono
    (ge₀_preimage_eq_top g LG (U₀_spec g LG d)).ge

def ωglob' : Γ(g.topDifferentials d, ⊤) :=
  ((Scheme.Modules.pullbackId G).app (g.topDifferentials d)).hom.app ⊤
    ((triv g LG d).inv.app ⊤ (tglob g LG d))

lemma ωglob'_frame : Scheme.Modules.IsFrameOn (ωglob' g LG d) ⊤ :=
  ((tglob_frame g LG d).map_iso (triv g LG d).symm).map_iso ((Scheme.Modules.pullbackId G).app
    (g.topDifferentials d))

omit hV in
lemma ι_σ : V.ι ≫ σ g LG = σV g LG V ≫ ιV g V := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst]
    change V.ι ≫ 𝟙 G = σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.fst g g
    rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd]
    change V.ι ≫ g ≫ e₀ g LG = σV g LG V ≫ (pullback.fst g g ⁻¹ᵁ V).ι ≫ pullback.snd g g
    rw [← Category.assoc (σV g LG V), IsOpenImmersion.lift_fac, pullback.lift_snd, ← Category.assoc,
      ← eV_eq]

lemma Ψglob_pls_mulMap (ω : Γ(g.topDifferentials d, ⊤)) (ρ : Γ(XV g V, ⊤))
    (hρ : (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) =
      ρ • (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω)) :
    Scheme.Modules.pullbackLocalSection (ιV g V)
        ((Ψglob g LG d).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω)) =
      ρ • PullbackSections.topSec ((Scheme.Modules.pullback (ιV g V)).obj (L₂ g d))
        (Scheme.Modules.pullbackLocalSection (ιV g V)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)) := by
  have hΨ : (Ψ g LG d V hV).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) =
      ρ • PullbackSections.topSec ((Scheme.Modules.pullback (φ₂ g V)).obj (g.topDifferentials d))
        (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω) := by
    have hinj : Function.Injective ((θ₂ g d V hV).app ⊤) :=
      (ConcreteCategory.bijective_of_isIso ((θ₂ g d V hV).app ⊤)).1
    apply hinj
    rw [Scheme.Modules.Hom.app_smul, ← hρ]
    change ((Ψ g LG d V hV).hom ≫ θ₂ g d V hV).app ⊤ _ = _
    have : (Ψ g LG d V hV).hom ≫ θ₂ g d V hV = θm g LG d V hV := by
      simp only [Ψ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [this]
  have hR := Ψglob_restrict g LG d V hV
  have h1 : ((Scheme.Modules.pullback (ιV g V)).map (Ψglob g LG d).hom).app ⊤
      (Scheme.Modules.pullbackLocalSection (ιV g V) (Scheme.Modules.pullbackLocalSection (mulMap g
        LG) ω)) =
      (ΨV' g LG d V hV).hom.app ⊤
        (Scheme.Modules.pullbackLocalSection (ιV g V) (Scheme.Modules.pullbackLocalSection (mulMap g
          LG) ω)) := by
    rw [← Functor.mapIso_hom, hR]
  refine (PullbackSections.map_app_pls_top (ιV g V) (Ψglob g LG d).hom
    (PullbackSections.topSec (Lm g LG d)
      (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω))).symm.trans (h1.trans ?_)
  let xm : Γ((Scheme.Modules.pullback (ιV g V)).obj (Lm g LG d), ⊤) :=
    Scheme.Modules.pullbackLocalSection (ιV g V)
      (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω)
  let x₂ : Γ((Scheme.Modules.pullback (ιV g V)).obj (L₂ g d), ⊤) :=
    Scheme.Modules.pullbackLocalSection (ιV g V)
      (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)
  have hm : (cVm g LG d V).hom.app ⊤ xm =
      PullbackSections.topSec ((Scheme.Modules.pullback (φm g LG V)).obj
        (g.topDifferentials d)) (Scheme.Modules.pullbackLocalSection (φm g LG V) ω) :=
    PullbackSections.comp_hom_app_pls_top (ιV g V) (mulMap g LG) _ ω
  have h₂ : (cV2 g d V).hom.app ⊤ x₂ =
      PullbackSections.topSec ((Scheme.Modules.pullback (φ₂ g V)).obj
        (g.topDifferentials d)) (Scheme.Modules.pullbackLocalSection (φ₂ g V) ω) :=
    PullbackSections.comp_hom_app_pls_top (ιV g V) (pullback.snd g g) _ ω
  change (cV2 g d V).inv.app ⊤
      ((Ψ g LG d V hV).hom.app ⊤ ((cVm g LG d V).hom.app ⊤ xm)) = ρ • x₂
  rw [hm, hΨ, Scheme.Modules.Hom.app_smul]
  congr 1
  rw [← h₂]
  change ((cV2 g d V).hom ≫ (cV2 g d V).inv).app ⊤ x₂ = x₂
  rw [Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
  rfl

lemma specK_side (lam : Γ(Spec (CommRingCat.of K), ⊤)) (he0top : (e₀ g LG) ⁻¹ᵁ U₀ g LG d = ⊤)
    (hlam : lam • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (e₀ g LG) (ωglob' g
      LG d)) =
      ((Scheme.Modules.pullback (e₀ g LG)).obj (g.topDifferentials d)).presheaf.map (homOfLE
        he0top.ge).op
        (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d)))
    (hk : ((V.ι ≫ g) ≫ e₀ g LG) ⁻¹ᵁ U₀ g LG d = ⊤) :
    (V.ι ≫ g).appTop lam • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection ((V.ι ≫ g)
      ≫ e₀ g LG) (ωglob' g LG d)) =
      ((Scheme.Modules.pullback ((V.ι ≫ g) ≫ e₀ g LG)).obj (g.topDifferentials d)).presheaf.map
        (homOfLE hk.ge).op
        (Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG) (s₀ g LG d)) := by
  have h1 : Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
        (lam • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (e₀ g LG) (ωglob' g LG
          d))) =
      Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
        (((Scheme.Modules.pullback (e₀ g LG)).obj (g.topDifferentials d)).presheaf.map (homOfLE
          he0top.ge).op
          (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d))) := congrArg _ hlam
  rw [Scheme.Modules.pullbackLocalSection_smul,
    ← Scheme.Modules.map_homOfLE_pullbackLocalSection (V.ι ≫ g) he0top.ge] at h1
  have p₁ : (V.ι ≫ g) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (V.ι ≫ g) ⁻¹ᵁ ((e₀ g LG) ⁻¹ᵁ U₀ g
    LG d) :=
    fun _ hx => he0top.ge hx
  have h3 := Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app (g.topDifferentials d))
    ((V.ι ≫ g).app ⊤ lam)
    (Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
      (PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (e₀ g LG) (ωglob' g LG d))) :
      Γ((Scheme.Modules.pullback (e₀ g LG) ⋙ Scheme.Modules.pullback (V.ι ≫ g)).obj
        (g.topDifferentials d),
        (V.ι ≫ g) ⁻¹ᵁ ⊤))
  have h4 := congrArg (fun z => ((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app
    (g.topDifferentials d)).app ((V.ι ≫ g) ⁻¹ᵁ ⊤) z) h1
  have key := h3.symm.trans h4
  have h5 : ((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app (g.topDifferentials d)).app
    ((V.ι ≫ g) ⁻¹ᵁ ⊤)
      (Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
        (PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (e₀ g LG) (ωglob' g LG d))))
          =
      Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG) (ωglob' g LG d) :=
    PullbackSections.comp_hom_app_pls (V.ι ≫ g) (e₀ g LG) (g.topDifferentials d) ⊤ (ωglob' g LG d)
  rw [h5] at key
  have h6 : ((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app (g.topDifferentials d)).app
    ((V.ι ≫ g) ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullback (V.ι ≫ g)).obj ((Scheme.Modules.pullback (e₀ g LG)).obj
        (g.topDifferentials d))).presheaf.map (homOfLE p₁).op
        (Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
          (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d)))) =
      ((Scheme.Modules.pullback ((V.ι ≫ g) ≫ e₀ g LG)).obj (g.topDifferentials d)).presheaf.map
        (homOfLE p₁).op
        (((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app (g.topDifferentials d)).app
          ((V.ι ≫ g) ⁻¹ᵁ ((e₀ g LG) ⁻¹ᵁ U₀ g LG d))
          (Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
            (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d)))) :=
    PullbackSections.app_map _ _ _
  have h7 : ((Scheme.Modules.pullbackComp (V.ι ≫ g) (e₀ g LG)).hom.app (g.topDifferentials d)).app
        ((V.ι ≫ g) ⁻¹ᵁ ((e₀ g LG) ⁻¹ᵁ U₀ g LG d))
        (Scheme.Modules.pullbackLocalSection (V.ι ≫ g)
          (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d))) =
      Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG) (s₀ g LG d) :=
    PullbackSections.comp_hom_app_pls (V.ι ≫ g) (e₀ g LG) (g.topDifferentials d) (U₀ g LG d) (s₀ g
      LG d)
  exact (key.trans h6).trans (congrArg _ h7)

lemma frame_cancel (r₁ r₂ : Γ(↑V, ⊤))
    (h : r₁ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG)
      (ωglob' g LG d)) =
      r₂ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG)
        (ωglob' g LG d))) :
    r₁ = r₂ := by
  have hfr := ((ωglob'_frame g LG d).pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG)).bijective
    (W := ((V.ι ≫ g) ≫ e₀ g LG) ⁻¹ᵁ ⊤) le_rfl le_rfl
  simp only [CategoryTheory.homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.id_apply] at hfr
  exact hfr.1 h

private lemma globalComparison_unit_pullback
    (hW1 : (⊤ : G.Opens) ≤ (σ g LG) ⁻¹ᵁ ((pullback.snd g g) ⁻¹ᵁ U₀ g LG d)) :
    Scheme.Modules.pullbackLocalSection (σ g LG)
        ((Ψglob g LG d).hom.app ⊤
          (PullbackSections.topSec (Lm g LG d)
            (Scheme.Modules.pullbackLocalSection (mulMap g LG) (ωglob' g LG d)))) =
      ((Scheme.Modules.pullback (σ g LG)).obj (L₂ g d)).presheaf.map (homOfLE hW1).op
        (Scheme.Modules.pullbackLocalSection (σ g LG)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) (s₀ g LG d))) := by
  let L : G.Modules := g.topDifferentials d
  let ω : Γ(g.topDifferentials d, ⊤) := ωglob' g LG d
  set y := (Ψglob g LG d).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω) with hy
  have hge : (g ≫ e₀ g LG) ⁻¹ᵁ U₀ g LG d = ⊤ := ge₀_preimage_eq_top g LG (U₀_spec g LG d)
  have hz : Scheme.Modules.pullbackLocalSection (𝟙 G) ω = (triv g LG d).inv.app ⊤ (tglob g LG d) :=
    by
    have hinj : Function.Injective (((Scheme.Modules.pullbackId G).hom.app L).app ⊤) :=
      (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullbackId G).hom.app L).app ⊤)).1
    apply hinj
    rw [show (((Scheme.Modules.pullbackId G).hom.app L).app ⊤) (Scheme.Modules.pullbackLocalSection
      (𝟙 G) ω) = ω
      from PullbackSections.pullbackId_hom_app_pls L ⊤ ω]
    rfl
  have hT : (triv g LG d).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (𝟙 G) ω) = tglob g LG d :=
    by
    rw [hz, ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  have hT' : tglob g LG d =
      ((Scheme.Modules.pullbackCongr (σ_snd g LG)).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).hom.app L).app ⊤
          (Scheme.Modules.pullbackLocalSection (σ g LG) y)) := by
    rw [← hT]
    change ((Scheme.Modules.pullbackCongr (σ_snd g LG)).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).hom.app L).app ⊤
          (((Scheme.Modules.pullback (σ g LG)).map (Ψglob g LG d).hom).app ⊤
            (((Scheme.Modules.pullbackComp (σ g LG) (mulMap g LG)).inv.app L).app ⊤
              (((Scheme.Modules.pullbackCongr (σ_mulMap g LG)).inv.app L).app ⊤
                (Scheme.Modules.pullbackLocalSection (𝟙 G) ω))))) = _
    rw [PullbackSections.congr_inv_app_pls_top (σ_mulMap g LG) L ω,
      PullbackSections.comp_inv_app_pls_top]
    exact congrArg (fun w => ((Scheme.Modules.pullbackCongr (σ_snd g LG)).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).hom.app L).app ⊤ w))
      (PullbackSections.map_app_pls (σ g LG) (Ψglob g LG d).hom ⊤
        (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω))
  have hT2 : Scheme.Modules.pullbackLocalSection (σ g LG) y =
      ((Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).inv.app L).app ⊤
        (((Scheme.Modules.pullbackCongr (σ_snd g LG)).inv.app L).app ⊤ (tglob g LG d)) := by
    rw [hT']
    change _ = (((Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).hom.app L ≫
        ((Scheme.Modules.pullbackCongr (σ_snd g LG)).hom.app L ≫
          (Scheme.Modules.pullbackCongr (σ_snd g LG)).inv.app L) ≫
        (Scheme.Modules.pullbackComp (σ g LG) (pullback.snd g g)).inv.app L).app ⊤
          (Scheme.Modules.pullbackLocalSection (σ g LG) y))
    rw [Iso.hom_inv_id_app, Category.id_comp, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
    rfl
  have result : Scheme.Modules.pullbackLocalSection (σ g LG) y =
      ((Scheme.Modules.pullback (σ g LG)).obj (L₂ g d)).presheaf.map (homOfLE hW1).op
        (Scheme.Modules.pullbackLocalSection (σ g LG)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) (s₀ g LG d))) := by
    rw [hT2]
    have htg : tglob g LG d = ((Scheme.Modules.pullback (g ≫ e₀ g LG)).obj L).presheaf.map (homOfLE
      hge.ge).op
        (Scheme.Modules.pullbackLocalSection (g ≫ e₀ g LG) (s₀ g LG d)) := by
      change ((Scheme.Modules.pullback (g ≫ e₀ g LG)).obj L).presheaf.map
          (eqToHom (ge₀_preimage_eq_top g LG (U₀_spec g LG d)).symm).op _ = _
      congr 2
    rw [htg, PullbackSections.app_map, PullbackSections.congr_inv_app_pls (σ_snd g LG) L (U₀ g LG d)
      (s₀ g LG d) ⊤ hge.ge hW1,
      PullbackSections.app_map, PullbackSections.comp_inv_app_pls]
    rfl
  exact result

private lemma chartComparison_unit_pullback (ρ : Γ(XV g V, ⊤))
    (hρ : (θm g LG d V hV).app ⊤
        (Scheme.Modules.pullbackLocalSection (φm g LG V) (ωglob' g LG d)) =
      ρ • (θ₂ g d V hV).app ⊤
        (Scheme.Modules.pullbackLocalSection (φ₂ g V) (ωglob' g LG d))) :
    Scheme.Modules.pullbackLocalSection V.ι
        (Scheme.Modules.pullbackLocalSection (σ g LG)
          ((Ψglob g LG d).hom.app ⊤
            (PullbackSections.topSec (Lm g LG d)
              (Scheme.Modules.pullbackLocalSection (mulMap g LG) (ωglob' g LG d))))) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _
        (Scheme.Modules.pullbackLocalSection V.ι
          (Scheme.Modules.pullbackLocalSection (σ g LG)
            (Scheme.Modules.pullbackLocalSection (pullback.snd g g) (ωglob' g LG d)))) := by
  let ω : Γ(g.topDifferentials d, ⊤) := ωglob' g LG d
  let y : Γ(L₂ g d, ⊤) := (Ψglob g LG d).hom.app ⊤
    (PullbackSections.topSec (Lm g LG d)
      (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω))
  have hS1 : Scheme.Modules.pullbackLocalSection (ιV g V) y =
      ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (ιV g V)
        (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)) := Ψglob_pls_mulMap g LG d V hV
          ω ρ hρ
  have hS2 : Scheme.Modules.pullbackLocalSection (σV g LG V) (Scheme.Modules.pullbackLocalSection
    (ιV g V) y) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (σV g LG
        V)
        (Scheme.Modules.pullbackLocalSection (ιV g V)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω))) := by
    rw [hS1]; exact Scheme.Modules.pullbackLocalSection_smul _ _ _
  have hS3 : (((Scheme.Modules.pullbackComp (σV g LG V) (ιV g V)).hom.app (L₂ g d)).app ⊤)
      (Scheme.Modules.pullbackLocalSection (σV g LG V) (Scheme.Modules.pullbackLocalSection (ιV g V)
        y)) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (σV g LG
        V ≫ ιV g V)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)) := by
    rw [hS2]
    exact (Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg _
      (PullbackSections.comp_hom_app_pls_top _ _ _ _))
  rw [PullbackSections.comp_hom_app_pls_top] at hS3
  have hS4 : (((Scheme.Modules.pullbackCongr (ι_σ g LG V)).inv.app (L₂ g d)).app ⊤)
      (Scheme.Modules.pullbackLocalSection (σV g LG V ≫ ιV g V) y) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (V.ι ≫ σ
        g LG)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)) := by
    rw [hS3]
    exact (Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg _
      (PullbackSections.congr_inv_app_pls_top _ _ _))
  rw [PullbackSections.congr_inv_app_pls_top] at hS4
  have hS5 : (((Scheme.Modules.pullbackComp V.ι (σ g LG)).inv.app (L₂ g d)).app ⊤)
      (Scheme.Modules.pullbackLocalSection (V.ι ≫ σ g LG) y) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection V.ι
        (Scheme.Modules.pullbackLocalSection (σ g LG)
          (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω))) := by
    rw [hS4]
    exact (Scheme.Modules.Hom.app_smul _ _ _).trans (congrArg _
      (PullbackSections.comp_inv_app_pls_top _ _ _ _))
  rw [PullbackSections.comp_inv_app_pls_top] at hS5
  exact hS5

theorem ratio_unit_section_const :
    ∃ lam : Γ(Spec (CommRingCat.of K), ⊤), IsUnit lam ∧
      ∀ (V : G.Opens) (hV : IsAffineOpen V) (ρ : Γ(XV g V, ⊤)),
        (θm g LG d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φm g LG V) (ωglob' g LG d)) =
          ρ • (θ₂ g d V hV).app ⊤ (Scheme.Modules.pullbackLocalSection (φ₂ g V) (ωglob' g LG d)) →
        (σV g LG V).appTop ρ = (V.ι ≫ g).appTop lam := by
  classical
  set L := g.topDifferentials d with hL
  set ω := ωglob' g LG d with hω
  have he0top : (e₀ g LG) ⁻¹ᵁ U₀ g LG d = ⊤ :=
    top_le_iff.mp fun p _ => U₀_spec g LG d p
  have hr : (e₀ g LG) ⁻¹ᵁ U₀ g LG d ≤ (e₀ g LG) ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hfr₁ : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d))
      ((e₀ g LG) ⁻¹ᵁ U₀ g LG d) := (s₀_frame g LG d).pullbackLocalSection (e₀ g LG)
  have hfr₂ : Scheme.Modules.IsFrameOn
      (((Scheme.Modules.pullback (e₀ g LG)).obj L).presheaf.map (homOfLE hr).op
        (Scheme.Modules.pullbackLocalSection (e₀ g LG) ω)) ((e₀ g LG) ⁻¹ᵁ U₀ g LG d) :=
    (((ωglob'_frame g LG d).pullbackLocalSection (e₀ g LG)).map (homOfLE hr)).mono hr
  obtain ⟨lam, hlamU, hlam⟩ := AlgebraicGeometry.Scheme.Modules.IsFrameOn.exists_isUnit_smul_eq hfr₂
    hfr₁
    (W := ⊤) he0top.ge he0top.ge
  refine ⟨lam, hlamU, fun V hV ρ hρ => ?_⟩
  have hlam' : lam • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection (e₀ g LG) ω) =
      ((Scheme.Modules.pullback (e₀ g LG)).obj L).presheaf.map (homOfLE he0top.ge).op
        (Scheme.Modules.pullbackLocalSection (e₀ g LG) (s₀ g LG d)) := by
    rw [← hlam, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    congr 1
    exact (PullbackSections.map_homOfLE_top _ _ le_rfl).symm
  let y : Γ(L₂ g d, ⊤) :=
    (Ψglob g LG d).hom.app ⊤
      (PullbackSections.topSec (Lm g LG d) (Scheme.Modules.pullbackLocalSection (mulMap g LG) ω))
  have hW1 : (⊤ : G.Opens) ≤ (σ g LG) ⁻¹ᵁ ((pullback.snd g g) ⁻¹ᵁ U₀ g LG d) := by
    change (⊤ : G.Opens) ≤ (σ g LG ≫ pullback.snd g g) ⁻¹ᵁ U₀ g LG d
    rw [σ_snd]
    exact (ge₀_preimage_eq_top g LG (U₀_spec g LG d)).ge
  have hT3 := globalComparison_unit_pullback g LG d hW1
  have hS5 := chartComparison_unit_pullback g LG d V hV ρ hρ
  rw [hT3] at hS5
  have hM := Scheme.Modules.map_pullbackLocalSection V.ι (homOfLE hW1)
    (Scheme.Modules.pullbackLocalSection (σ g LG)
      (Scheme.Modules.pullbackLocalSection (pullback.snd g g) (s₀ g LG d)))
  replace hS5 := hM.trans hS5
  have hk : (V.ι ≫ σ g LG) ≫ pullback.snd g g = (V.ι ≫ g) ≫ e₀ g LG := by
    rw [Category.assoc, σ_snd, Category.assoc]
  have hktop : ((V.ι ≫ g) ≫ e₀ g LG) ⁻¹ᵁ U₀ g LG d = ⊤ :=
    top_le_iff.mp fun x _ => by
      change ((V.ι ≫ g) ≫ e₀ g LG).base x ∈ U₀ g LG d
      rw [Scheme.Hom.comp_apply]; exact U₀_spec g LG d _
  have hS6 := congrArg (fun w => (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤)
      ((((Scheme.Modules.pullbackComp (V.ι ≫ σ g LG) (pullback.snd g g)).hom.app L).app ⊤)
        ((((Scheme.Modules.pullbackComp V.ι (σ g LG)).hom.app (L₂ g d)).app ⊤) w))) hS5
  dsimp only at hS6
  have hR : (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤)
      ((((Scheme.Modules.pullbackComp (V.ι ≫ σ g LG) (pullback.snd g g)).hom.app L).app ⊤)
        ((((Scheme.Modules.pullbackComp V.ι (σ g LG)).hom.app (L₂ g d)).app ⊤)
          (Scheme.Modules.pullbackLocalSection V.ι
            (Scheme.Modules.pullbackLocalSection (σ g LG)
              (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω))))) =
      Scheme.Modules.pullbackLocalSection ((V.ι ≫ g) ≫ e₀ g LG) ω :=
    (congrArg (fun w => (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤)
      ((((Scheme.Modules.pullbackComp (V.ι ≫ σ g LG) (pullback.snd g g)).hom.app L).app ⊤) w))
      (PullbackSections.comp_hom_app_pls_top V.ι (σ g LG) (L₂ g d)
        (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω))).trans
    ((congrArg (fun w => (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤) w)
      (PullbackSections.comp_hom_app_pls_top (V.ι ≫ σ g LG) (pullback.snd g g) L ω)).trans
    (PullbackSections.congr_hom_app_pls_top hk L ω))
  have hRHS : (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤)
      ((((Scheme.Modules.pullbackComp (V.ι ≫ σ g LG) (pullback.snd g g)).hom.app L).app ⊤)
        ((((Scheme.Modules.pullbackComp V.ι (σ g LG)).hom.app (L₂ g d)).app ⊤)
          ((σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection V.ι
            (Scheme.Modules.pullbackLocalSection (σ g LG)
              (Scheme.Modules.pullbackLocalSection (pullback.snd g g) ω)))))) =
      (σV g LG V).appTop ρ • PullbackSections.topSec _ (Scheme.Modules.pullbackLocalSection ((V.ι ≫
        g) ≫ e₀ g LG) ω) :=
    (congrArg (fun w => (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤)
      ((((Scheme.Modules.pullbackComp (V.ι ≫ σ g LG) (pullback.snd g g)).hom.app L).app ⊤) w))
      (PullbackSections.app_smul_top _ _ _)).trans
    ((congrArg (fun w => (((Scheme.Modules.pullbackCongr hk).hom.app L).app ⊤) w)
      (PullbackSections.app_smul_top _ _ _)).trans
    ((PullbackSections.app_smul_top _ _ _).trans (congrArg _ hR)))
  have hL' := PullbackSections.triple_hom_app_restrict V.ι (σ g LG)
    (pullback.snd g g) ((V.ι ≫ g) ≫ e₀ g LG) hk L (U₀ g LG d) (s₀ g LG d)
    (fun _ _ => hW1 trivial) hktop.ge
  have hfinal := hL'.symm.trans (hS6.trans hRHS)
  have hK := specK_side g LG d V lam he0top hlam' hktop
  exact frame_cancel g LG d V _ _ (hfinal.symm.trans hK.symm)

end smooth

end TranslationForms

namespace ChartFormulas

open SchemeTheory.DifferentialPullback.Locality (app_naturality)

theorem map_irrel {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens} (i j : W ⟶ V) (x : Γ(M, V)) :
    M.presheaf.map i.op x = M.presheaf.map j.op x := by
  rw [Subsingleton.elim i j]

theorem map_comp_apply {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (x
  : Γ(M, U)) :
    M.presheaf.map j.op (M.presheaf.map i.op x) = M.presheaf.map (j ≫ i).op x := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]; rfl

theorem topToSections_smul {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of
  A))
    (d : ℕ) (U : X.Opens) (c : Γ(X, U)) (η : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))) :
    f.topToSections d U (c • η) = c • f.topToSections d U η := by
  rw [AbelianVarieties.NOSProofs.AffineExteriorSections.ExteriorSections.topToSections_eq,
    map_smul, AbelianVarieties.NOSProofs.AffineExteriorSections.ExteriorSections.unitD_smul]
  rfl

theorem topToSections_smul' {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of
  A))
    (d : ℕ) (U : X.Opens) (c : Γ(X, U))
    (η : let := f.sectionsAlgebra U; ⋀[Γ(X, U)]^d (Ω[Γ(X, U)⁄A])) :
    let := f.sectionsAlgebra U
    f.topToSections d U (c • η) = c • f.topToSections d U η :=
  topToSections_smul f d U c η

theorem topToSections_add {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of
  A))
    (d : ℕ) (U : X.Opens) (η η' : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))) :
    f.topToSections d U (η + η') = f.topToSections d U η + f.topToSections d U η' := by
  rw [AbelianVarieties.NOSProofs.AffineExteriorSections.ExteriorSections.topToSections_eq,
    map_add, AbelianVarieties.NOSProofs.AffineExteriorSections.ExteriorSections.unitD_add]
  rfl

section chart

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
  (φ : X ⟶ Y) (d : ℕ)

def ChartFormula (θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials
  d) : Prop :=
  ∀ (U : Y.Opens) (_hU : IsAffineOpen U) (W : X.Opens) (_hW : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U),
    let := gY.sectionsAlgebra U
    let := gX.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
    ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
      (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
      (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
          (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
        gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η)

theorem chart_formula_top
    (θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ChartFormula gY gX φ d θ)
    (s : Γ(gY.topDifferentials d, ⊤)) (U : Y.Opens) (hU : IsAffineOpen U)
    (W : X.Opens) (hW : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U)
    (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U)))
    (hη : gY.topToSections d U η = (gY.topDifferentials d).presheaf.map (homOfLE le_top).op s) :
    let := gY.sectionsAlgebra U
    let := gX.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
    ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)],
      (gX.topDifferentials d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
          (θ.app ⊤ (Scheme.Modules.pullbackLocalSection φ s)) =
        gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η) := by
  intro algYU algXW algUW _ _ _
  have hle : φ ⁻¹ᵁ U ≤ (⊤ : X.Opens) := le_top
  let z : Γ((Scheme.Modules.pullback φ).obj (gY.topDifferentials d), ⊤) :=
    Scheme.Modules.pullbackLocalSection φ s
  have hn := app_naturality θ (homOfLE hle) z
  change (gX.topDifferentials d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (θ.app ⊤ z) = _
  rw [map_irrel (gX.topDifferentials d) (homOfLE (le_top : W ≤ ⊤))
    (homOfLE hWU ≫ homOfLE hle), ← map_comp_apply, hn]
  have hs : ((Scheme.Modules.pullback φ).obj (gY.topDifferentials d)).presheaf.map (homOfLE hle).op
      z =
      Scheme.Modules.pullbackLocalSection φ ((gY.topDifferentials d).presheaf.map (homOfLE
        le_top).op s) :=
    Scheme.Modules.map_homOfLE_pullbackLocalSection φ (le_top : U ≤ ⊤) s
  rw [hs, ← hη]
  exact hθ U hU W hW hWU η

end chart

theorem ratio {X : Scheme.{u}} {M : X.Modules} (s₁ s₂ : Γ(M, ⊤))
    (h₁ : Scheme.Modules.IsFrameOn s₁ ⊤) (h₂ : Scheme.Modules.IsFrameOn s₂ ⊤) :
    ∃ ρ : Γ(X, ⊤), IsUnit ρ ∧ s₁ = ρ • s₂ := by
  obtain ⟨ρ, hρ, heq⟩ := Scheme.Modules.IsFrameOn.exists_isUnit_smul_eq h₂ h₁
    (W := ⊤) le_rfl le_rfl
  simp only [PullbackSections.map_homOfLE_top] at heq
  exact ⟨ρ, hρ, heq.symm⟩

end ChartFormulas

namespace FormScalars

open NeronModelInfra.TopFormOrder

open SchemeTheory.DifferentialPullback.Construction (topFormMap_smul)

theorem ratio_transport
    (R₁ R₂ R₃ O₁ P₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing P₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₁ P₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra P₁ O₂] [Algebra P₁ O₃] [IsScalarTower P₁ O₂ O₃]
    [aR₁O₂ : Algebra R₁ O₂] [towerO₁ : IsScalarTower R₁ O₁ O₂]
    [towerP₁ : IsScalarTower R₁ P₁ O₂] [towerR₂ : IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ P₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (d : ℕ) (η'' : ⋀[O₁]^d (Ω[O₁⁄R₁])) (η' : ⋀[P₁]^d (Ω[P₁⁄R₁])) (ρ : O₂)
    (h : topFormMap R₁ R₂ O₁ O₂ d η'' = ρ • topFormMap R₁ R₂ P₁ O₂ d η') :
    topFormMap R₁ R₃ O₁ O₃ d η'' = algebraMap O₂ O₃ ρ • topFormMap R₁ R₃ P₁ O₃ d η' := by
  rw [← topFormMap_topFormMap R₁ R₂ R₃ O₁ O₂ O₃ d η'', h, topFormMap_smul,
    topFormMap_topFormMap R₁ R₂ R₃ P₁ O₂ O₃ d η']

theorem cocycle_of_smul {C M : Type u} [CommRing C] [AddCommGroup M] [Module C M]
    (T X Y : M) (hT : Function.Injective fun c : C => c • T) (r₁ r₂ r₃ : C)
    (h₁ : X = r₁ • Y) (h₂ : Y = r₂ • T) (h₃ : X = r₃ • T) : r₃ = r₁ * r₂ := by
  apply hT
  change r₃ • T = (r₁ * r₂) • T
  rw [← h₃, h₁, h₂, smul_smul]

end FormScalars

end

end AbelianVarieties.NOSProofs.InvariantTopForms

end

end Src_DotTwoNeronPort184Part1
