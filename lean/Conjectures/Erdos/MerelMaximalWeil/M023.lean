import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.KrullDimension.Basic
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014

section Src_DotTwoNativeTateActionDraft

namespace DotTwoMerel
noncomputable def nativeTateAction (l : ℕ) [Fact l.Prime] (G A : Type*) [Monoid G]
    [AddCommGroup A] [DistribMulAction G A] : G →* Module.End ℤ_[l] (TateModule l A) where
  toFun g := TateModule.map l (DistribSMul.toAddMonoidHom A g)
  map_one' := LinearMap.ext fun x => Subtype.ext (funext fun n => one_smul G ((x : ℕ → A) n))
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (funext fun n => mul_smul g h ((x : ℕ → A) n))

theorem nativeTateAction_conj_eq_pow
    (l : ℕ) [Fact l.Prime] {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (F s : G) (q : ℕ)
    (h : ∀ n : ℕ, ∀ x : A, l ^ n • x = 0 → (F*s*F⁻¹) • x = s^q • x) :
    nativeTateAction l G A (F*s*F⁻¹) = (nativeTateAction l G A s)^q := by
  rw [← map_pow]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  exact h n ((x : ℕ → A) n) (by simpa only [natCast_zsmul] using TateModule.torsion x n)

end DotTwoMerel

end Src_DotTwoNativeTateActionDraft

section Src_DotTwoNeronPort035

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})

noncomputable abbrev presheafExteriorPower (n : ℕ) : X.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.exteriorPowerFunctor X.sheaf.obj n

noncomputable def exteriorPower (n : ℕ) : X.Modules ⥤ X.Modules :=
  Modules.toPresheafOfModules X ⋙ presheafExteriorPower X n ⋙
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

variable {X} in

noncomputable abbrev det (n : ℕ) (M : X.Modules) : X.Modules := (exteriorPower X n).obj M

variable {X} in
@[simp] lemma exteriorPower_obj (n : ℕ) (M : X.Modules) :
    (exteriorPower X n).obj M =
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((presheafExteriorPower X n).obj M.val) := rfl

end AlgebraicGeometry.Scheme.Modules

end Src_DotTwoNeronPort035

section Src_DotTwoNeronPort068

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]

def IsCohenMacaulayOfDim (d : ℕ) : Prop :=
  ringKrullDim R = d ∧ Module.depth R R = d

namespace IsCohenMacaulayOfDim

variable {R} {d : ℕ}

lemma ringKrullDim_eq (h : IsCohenMacaulayOfDim R d) : ringKrullDim R = d := h.1

lemma depth_eq (h : IsCohenMacaulayOfDim R d) : Module.depth R R = d := h.2

end IsCohenMacaulayOfDim

end IsLocalRing

end Src_DotTwoNeronPort068

section Src_DotTwoPositiveRank

open scoped TensorProduct BigOperators

namespace DotTwoMerel
universe u

theorem charZero_of_pos_integer_rank {R : Type u} [Ring R]
    (h : (1 : Cardinal) ≤ Module.rank ℤ R) : CharZero R := by
  obtain ⟨v, hv⟩ := (Module.le_rank_iff (R := ℤ) (M := R)).mp h
  have hh := Fintype.linearIndependent_iff.mp hv
  constructor
  intro a b hab
  let c : Fin 1 → ℤ := fun _ => (a : ℤ) - (b : ℤ)
  have hsum : (∑ i, c i • v i) = 0 := by
    have hz : ((a : ℤ) - (b : ℤ) : ℤ) = c 0 := rfl
    simp only [Fin.sum_univ_one, c, sub_smul, Nat.cast_smul_eq_nsmul]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    simp [hab]
  have hc := hh c hsum 0
  exact_mod_cast (sub_eq_zero.mp hc)

end DotTwoMerel

end Src_DotTwoPositiveRank

section Src_DotTwoTamePort007

noncomputable section

namespace RamificationTheory.HilbertRamification.ValuationSubring

universe u v

theorem mem_ramificationGroup_iff_principalUnitMultipliers
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) (σ : inertiaGroup K V) :
    σ ∈ ramificationGroup K V ↔
      ∀ x : V, ∃ a : Vˣ,
        (σ : decompositionGroup K V) • x = x * (a : V) ∧
          (a : V) - 1 ∈ IsLocalRing.maximalIdeal V := by
  change (∀ x : Lˣ,
    Units.map (((σ : decompositionGroup K V) : L ≃ₐ[K] L).toRingHom.toMonoidHom) x /
      x ∈ V.principalUnitGroup) ↔ _
  exact (DiscreteValuationRing.principalUnitMultipliers_iff_unitQuotients V
    (((σ : decompositionGroup K V) : L ≃ₐ[K] L).toRingHom)
    (MulSemiringAction.toRingHom (decompositionGroup K V) V
      (σ : decompositionGroup K V)) rfl).symm

end RamificationTheory.HilbertRamification.ValuationSubring

end

end Src_DotTwoTamePort007

section Src_DotTwoTamePort028

universe u v w

open TensorProduct

lemma Algebra.FiniteEtale.of_finiteEtale_tensorProduct_of_faithfullyFlat {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    (T : Type u) [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    [Algebra.FiniteEtale T (T ⊗[R] S)] :
    Algebra.FiniteEtale R S := by
  have : Algebra.Etale R S :=
    .of_etale_tensorProduct_of_faithfullyFlat T
  have : Module.Finite R S :=
    .of_finite_tensorProduct_of_faithfullyFlat T
  constructor

end Src_DotTwoTamePort028

section Src_DotTwoTamePort062

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_remainder_natDegree_le_of_degree_lt
    {R : Type*} [CommRing R] {g0 p : R[X]} {m : ℕ}
    (hg0nat : g0.natDegree = m) (hpdeg : p.degree < g0.degree) :
    p.natDegree ≤ m := by
  apply Polynomial.natDegree_le_of_degree_le
  have hlt : p.degree < (m : WithBot ℕ) := by
    calc
      p.degree < g0.degree := hpdeg
      _ ≤ (g0.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ = (m : WithBot ℕ) := by rw [hg0nat]
  exact hlt.le

theorem henselFactorization_residue_remainder_natDegree_le_of_degree_lt
    {R : Type*} [CommRing R] [IsLocalRing R]
    {g0 p : R[X]} {m : ℕ}
    (hg0nat : g0.natDegree = m) (hpdeg : p.degree < g0.degree) :
    (p.map (IsLocalRing.residue R)).natDegree ≤ m := by
  exact Polynomial.natDegree_map_le.trans
    (henselFactorization_remainder_natDegree_le_of_degree_lt hg0nat hpdeg)

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort062
