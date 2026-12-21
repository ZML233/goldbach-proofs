import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2


abbrev Link := Duo cyclHat

variable (q : Primes)


def slot (x : Gq q) (hx : x.det = 1) : Link :=
  ⟨hereG q x, 1, by rw [map_one, dpos_local q hx]⟩


def tab (k : Kq q) (hk : k.det = 1) : Link :=
  slot q (kin q k) (by simp [hk])


def tie (t : GLoc q) (ht : t ∈ inertia q) (k : Kq q)
    (e : k.det = cycl q (loc q t)) : Link :=
  ⟨hereK q k, loc q t, inertia_dpos q ht k e⟩


def bow (t : GLoc q) (ht : t ∈ inertia q) : Link :=
  tie q t ht (mirror q t) (det_diagA _)


def skid : Link :=
  ⟨(hereG q (diagA (uniformizer q)))⁻¹, loc q (glide q), glide_dpos q⟩

variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]


def Held (U : Subgroup (Kq q)) (w : W) : Prop :=
  ∀ k (e : k.det = 1), k ∈ U → tab q k e • w = w


def Bound (w : W) : Prop :=
  ∃ m, ∀ t (ht : t ∈ inertia q), mirror q t ∈ ball q m → bow q t ht • w = w



def invisible (R : AddSubgroup W) : AddSubgroup W where
        carrier := {w | ∀ k (e : k.det = 1), tab q k e • w ∈ R}
        zero_mem' := fun _ _ => by simp
  /- -/ add_mem' := fun hx hy k e => by rw [smul_add]; exact R.add_mem (hx k e) (hy k e)
        neg_mem' := fun hx k e => by rw [smul_neg]; exact R.neg_mem (hx k e)


def ice (R C : AddSubgroup W) : AddSubgroup W :=
  C ⊓ invisible q R


def Anchored (H : AddSubgroup W) : Prop :=
  ∀ a : Link, (∃ t, a.base = loc q t) → ∀ w ∈ H, a • w ∈ H


structure Channel (J : AddSubgroup W) (D : W → Gq q → Gq q → Additive ℂˣ) :
    Prop extends Rectangle J D where
  move (w : W) : w ∈ J → ∀ a : Link, ∀ g, a.ga = hereG q g →
    ∀ t ∈ inertia q, a.base = loc q t →
      ∀ x y, D (a • w) x y = D w (g⁻¹ * x) (g⁻¹ * y)
  slide (w : W) : w ∈ J → ∀ x y,
    D (skid q • w) x y =
      q.val • D w (diagA (uniformizer q) * x) (diagA (uniformizer q) * y)



structure Shelf (R C : AddSubgroup W) (b : ℕ) : Prop where
  pos : 0 < b

  anchor : Anchored q C
  residue (a : Link) (t) : a.base = loc q t → (evG q a.ga).c = 0 →
    ∀ w ∈ R, a • w ∈ R

  r_upper (w : W) (x) : slot q (upper x) (det_upper x) • w - w ∈ R
  r_inertia (w : W) (t) (ht : t ∈ inertia q) : bow q t ht • w - w ∈ R
  r_froben (w : W) : skid q • w - q.val • w ∈ R

  graph (w : W) : w ∈ ice q R C → w ≠ 0 →
    ∃ D, Channel q (ice q R C) D ∧ ∃ x y, D w x y ≠ 0

  plain (w : W) : Held q ⊤ w → b • w ∈ C
  lift (w : W) : w ∈ C → Held q (flag q 1) w →
    ∃ y ∈ C, Held q ⊤ y ∧ y - b • w ∈ R
  differences (w : W) : Bound q w →
    ∀ a : Link, a.base = 1 → evG q a.ga = 1 → (∀ l, (evG l a.ga).det = 1) →
      a • w - w ∈ C

  wild (w : W) : Held q (ball q 1) w →
    ∀ t (ht : t ∈ North.wild q), bow q t (wild_le_inertia q ht) • w - w ∈ C
  torus : ∃ (k : Kq q) (e : k.det = cycl q (loc q (tau q))),
    orderOf (GL2.map PadicInt.toZMod k) = q.val ^ 2 - 1 ∧
    ∀ w : W, Held q (ball q 1) w →
      ∑ i ∈ Finset.range (q.val + 1), tie q (tau q) (tau_mem q) k e ^ i • w ∈ C
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Geometry -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology


class Geometry : Prop where
  holds : ∀ (p q : Primes), p ≠ q →
    ∃ (R C : AddSubgroup (Analytic.V p)) (b : ℕ), Glacier.Shelf q R C b
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.High -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

namespace Aux
open UniformSpace

def Cap : Type := Completion (QL p)

instance : NontriviallyNormedField (Cap p) := by
    unfold Cap
    constructor
    obtain ⟨x,h⟩ := NontriviallyNormedField.non_trivial (α := QL p)
    exact ⟨x, by simpa⟩

instance : NormedAlgebra (QL p) (Cap p) :=
  inferInstanceAs (NormedAlgebra (QL p) (Completion (QL p)))

instance : CompleteSpace (Cap p) := inferInstanceAs (CompleteSpace (Completion (QL p)))
instance : IsUltrametricDist (Cap p) := IsUltrametricDist.of_normedAlgebra (QL p)

abbrev i := algebraMap (QL p) (Cap p)

lemma dense_i : DenseRange (i p) := Completion.denseRange_coe

instance : CharZero (Cap p) :=
  (RingHom.charZero_iff (i p).injective).mp inferInstance

instance : IsAlgClosed (Cap p) := IsAlgClosed.of_denseRange (dense_i p)

private lemma isom (g : GLoc p) : Isometry g.toAlgHom.toRingHom := isometry_gloc g

def climb (g : GLoc p) : Cap p →+* Cap p :=
  Completion.mapRingHom g.toAlgHom.toRingHom (isom p g).continuous

lemma climb_i (g : GLoc p) (x : QL p) : climb p g (i p x) = i p (g x) :=
  Completion.mapRingHom_coe (isom p g).continuous x

lemma climb_isometry (g : GLoc p) : Isometry (climb p g) :=
  Completion.isometry_mapRingHom (isom p g)
end Aux
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Full -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

variable {L : Type*} [Field L] (u : AbsoluteValue L ℝ)


def Total (K : Subfield L) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ s : ℕ → L,
  (∀ n, s n ∈ K ∧ u (s (n+1) - s n) ≤ b ^ n) →
    ∃ x ∈ K, ∀ n : ℕ, u (x - s n) ≤ b ^ n

section
variable {A : Type*} [NormedField A] [IsUltrametricDist A]

lemma total_iff (K : Subfield A) :
    Total (NormedField.toAbsoluteValue A) K ↔ CompleteSpace K := by
  constructor
  · intro h
    let b : ℝ := 1/2
    have hb : 0 < b := by unfold b; norm_num
    have hb' : b < 1 := by unfold b; norm_num
    apply Metric.complete_of_convergent_controlled_sequences (b^·) (fun n => pow_pos hb _)
    intro s hs
    obtain ⟨x,hx,H⟩ := h b hb hb' (fun n => s n) fun n =>
      ⟨(s n).2, by simpa only [dist_eq_norm] using! (hs n (n+1) n (by omega) le_rfl).le⟩
    refine ⟨⟨x,hx⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hb'
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (H n).trans_lt ((pow_le_pow_of_le_one hb.le hb'.le hn).trans_lt hN)
  · intro _ b hb hb' s hs
    let t (n : ℕ) : K := ⟨s n, (hs n).1⟩
    have ht {n m : ℕ} (hm : m ≥ n) : dist (t m) (t n) ≤ b ^ n := by
      induction m, hm using Nat.le_induction with
      | base => rw [dist_self]; exact pow_nonneg hb.le _
      | succ m hm ih =>
        apply (IsUltrametricDist.dist_triangle_max _ (t m) _).trans
        refine max_le ?_ ih
        rw [dist_eq_norm]
        exact (hs m).2.trans (pow_le_pow_of_le_one hb.le hb'.le hm)

    have hc : CauchySeq t := Metric.cauchySeq_iff'.mpr fun ε he => by
      obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hb'
      exact ⟨N, fun m hm => (ht hm).trans_lt hN⟩
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x,x.2,fun n => ?_⟩
    change ‖x - t n‖ ≤ _
    rw [← dist_eq_norm]
    exact le_of_tendsto (hx.dist tendsto_const_nhds) ((eventually_ge_atTop n).mono fun m hm => ht hm)

end

theorem total_transfer {K : Subfield L} (hu : IsNonarchimedean u)
    (ht : Total u K) (hn : ∃ x ∈ K, 1 < u x) :
    (∀ [Algebra.IsAlgebraic K L] (g : Gal(L/K)) (x : L), u (g x) = u x) ∧
    (∀ (F : IntermediateField K L) [FiniteDimensional K F], Total u F.toSubfield) := by
  let := u.toNormedField
  have : IsUltrametricDist L := by
    constructor
    intro x y z
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
    exact hu _ _
  have : CompleteSpace K := (total_iff K).mp ht
  obtain ⟨x,hx,h⟩ := hn
  let : NontriviallyNormedField K := ⟨⟨⟨x,hx⟩,h⟩⟩
  let : NormedAlgebra K L :=
    { (inferInstance : Algebra K L) with
      norm_smul_le := fun _ _ => (norm_mul _ _).le }
  constructor
  · intro _ g y
    change ‖g y‖ = ‖y‖
    simpa only [NormedAlgebra.norm_eq_spectralNorm K] using (spectralNorm_eq_of_equiv g y).symm
  · intro F _
    exact (total_iff F.toSubfield).mpr (FiniteDimensional.complete K F)
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Snow -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

namespace Aux

private abbrev tameFloor := IntermediateField.fixedField (inertia p)

private def waterline := (tameFloor p).toSubfield.map (i p)

def Dew : Subfield (Cap p) := (waterline p).topologicalClosure

lemma dew_closed : IsClosed (Dew p : Set (Cap p)) := isClosed_closure

lemma dew_i {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : i p x ∈ Dew p :=
  subset_closure (s := (waterline p : Set (Cap p))) ⟨x,(IntermediateField.mem_fixedField_iff ..).mpr h,rfl⟩

lemma climb_dew (g : GLoc p) : Set.MapsTo (climb p g) (Dew p) (Dew p) := by
  suffices Set.MapsTo (climb p g) (waterline p) (waterline p) from
    this.closure (climb_isometry p g).continuous
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨g x, (IntermediateField.mem_fixedField_iff ..).mpr fun t ht => ?_,
    (climb_i p g x).symm⟩
  have e := (IntermediateField.mem_fixedField_iff (inertia p) x).mp hx _
    (Subgroup.Normal.conj_mem' (H := inertia p) (by infer_instance) _ ht g)
  simpa using congrArg g e

lemma alg_i (x : QL p) : IsAlgebraic (Dew p) (i p x) := by
  let j := ((i p).comp (algebraMap ℚ_[p] (QL p))).codRestrict (Dew p)
    (fun a => dew_i p fun g _ => g.commutes a)
  exact IsAlgebraic.ringHom_of_comp_eq j (i p) (Algebra.IsAlgebraic.isAlgebraic x) j.injective
    (RingHom.ext fun _ => rfl)

open Cardinal

private lemma arch_iso {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (h : #K = 𝔠) (j : QB →+* K) :
    ∃ e : ℂ ≃ₐ[ℚ] K, ∀ x : QB, e (arch x) = j x := by
  let := j.toAlgebra
  obtain ⟨e⟩ := sky_isomorphism h
  obtain ⟨s,hs⟩ := surjective_resC (e.symm.restrictNormal QB)
  refine ⟨s.trans e, fun x => ?_⟩
  rw [AlgEquiv.trans_apply, ← arch_resC, hs, e.symm.restrictNormal_commutes, e.apply_symm_apply]
  rfl

private lemma exists_into :
    ∃ f : ℂ →+* Cap p, (∀ x, f (arch x) = i p (via p x)) ∧
      (∀ y, y ∈ Set.range f ↔ IsAlgebraic (Dew p) y) := by
  let L := algebraicClosure (Dew p) (Cap p)
  let j := (i p).codRestrict L (fun x => mem_algebraicClosure_iff.mpr (alg_i p x))
  have hL : #↥L = 𝔠 := by
    have ub := mk_closure_le_pow _ (dense_i p)
    rw [mk_QL, continuum_power_aleph0] at ub
    refine le_antisymm ((mk_le_of_injective Subtype.val_injective).trans ub) ?_
    rw [← mk_QL p]
    exact mk_le_of_injective j.injective
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (Dew p)
  obtain ⟨e,he⟩ := arch_iso hL (j.comp (via p))
  refine ⟨(algebraMap L (Cap p)).comp e.toAlgHom.toRingHom,
    fun x => congrArg Subtype.val (he x), fun y => ?_⟩

  constructor
  · rintro ⟨x,rfl⟩
    exact mem_algebraicClosure_iff.mp (e x).2
  · intro h
    obtain ⟨x,hx⟩ := e.surjective ⟨y,mem_algebraicClosure_iff.mpr h⟩
    exact ⟨x,congrArg Subtype.val hx⟩

def into : ℂ →+* Cap p := (exists_into p).choose

lemma into_arch (x : QB) : into p (arch x) = i p (via p x) := (exists_into p).choose_spec.1 x

lemma range_into (y : Cap p) : y ∈ Set.range (into p) ↔ IsAlgebraic (Dew p) y :=
  (exists_into p).choose_spec.2 y

lemma alg_into (x : ℂ) : IsAlgebraic (Dew p) (into p x) := (range_into p _).mp ⟨x,rfl⟩

lemma dew_range {y : Cap p} (hy : y ∈ Dew p) : y ∈ Set.range (into p) :=
  (range_into p y).mpr (isAlgebraic_algebraMap (x := (⟨y,hy⟩ : Dew p)))

lemma lands {A : Type*} [Field A] (j : A →+* Cap p)
    (h : ∀ a, IsAlgebraic (Dew p) (j a)) :
    ∃ f : A →+* ℂ, ∀ a, into p (f a) = j a := by
  choose f hf using fun a => (range_into p _).mpr (h a)
  refine ⟨⟨⟨⟨f,?_⟩,?_⟩,?_,?_⟩,hf⟩ <;> intros <;>
    apply (into p).injective <;> simp [hf]

end Aux
open Aux



def pour : QL p →+* ℂ := (lands p _ (alg_i p)).choose

lemma into_pour (x : QL p) : into p (pour p x) = i p x := (lands p _ (alg_i p)).choose_spec x

lemma pour_via (x : QB) : pour p (via p x) = arch x :=
  (into p).injective (by rw [into_pour, into_arch])

def v : AbsoluteValue ℂ ℝ := (NormedField.toAbsoluteValue (Cap p)).comp (into p).injective

lemma v_eq (x : ℂ) : v p x = ‖into p x‖ := by rfl

lemma v_nonarch : IsNonarchimedean (v p) := by
  intro x y
  rw [v_eq, v_eq, v_eq, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma v_pour (x : QL p) : v p (pour p x) = ‖x‖ := by
  rw [v_eq, into_pour]
  exact norm_algebraMap' _ x

lemma v_arch (x : QB) : v p (arch x) = ‖via p x‖ := by rw [← pour_via p, v_pour]

lemma approx (x : ℂ) {ε : ℝ} (he : 0 < ε) : ∃ y, v p (x - pour p y) < ε := by
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp (dense_i p) (into p x) ε he
  exact ⟨y, by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩


def snow : Subfield ℂ := (Dew p).comap (into p)

lemma snow_mem (x : ℂ) : x ∈ snow p ↔ into p x ∈ Dew p := Iff.rfl

lemma pour_mem_snow {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : pour p x ∈ snow p := by
  rw [snow_mem, into_pour]
  exact dew_i p h

lemma approx_snow {x : ℂ} (hx : x ∈ snow p) {ε : ℝ} (he : 0 < ε) :
    ∃ y : QL p, (∀ g ∈ inertia p, g y = y) ∧ v p (x - pour p y) < ε := by
  change into p x ∈ closure (Aux.waterline p : Set (Cap p)) at hx
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx ε he
  exact ⟨y, (IntermediateField.mem_fixedField_iff (inertia p) y).mp hy,
    by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩

scoped instance : Algebra.IsAlgebraic (snow p) ℂ := by
  let j := ((into p).comp (snow p).subtype).codRestrict (Dew p) (fun x => x.2)
  constructor
  intro x
  refine IsAlgebraic.of_ringHom_of_comp_eq j (into p) (alg_into p x) ?_
    (into p).injective (RingHom.ext (fun _ => rfl))
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := dew_range p hy
  exact ⟨⟨z,hy⟩,rfl⟩

abbrev Complete := Total (v p)

lemma complete_snow : Complete p (snow p) := by
  have ht := (total_iff (Dew p)).mpr ((dew_closed p).completeSpace_coe)
  intro b hb hb' s hs
  obtain ⟨y,hy,h⟩ := ht b hb hb' (fun n => into p (s n)) fun n =>
    ⟨(hs n).1, by rw [← map_sub]; exact (hs n).2⟩
  obtain ⟨x,rfl⟩ := dew_range p hy
  exact ⟨x,hy,fun n => by rw [v_eq, map_sub]; exact h n⟩

namespace Aux

lemma climbs (g : GLoc p) : ∃ f : ℂ →+* ℂ, ∀ x, into p (f x) = climb p g (into p x) := by
  let j := ((climb p g).comp (Dew p).subtype).codRestrict (Dew p)
    (fun x => climb_dew p g x.2)
  exact lands p ((climb p g).comp (into p)) fun x =>
    IsAlgebraic.ringHom_of_comp_eq j (climb p g) (alg_into p x) j.injective
      (RingHom.ext fun _ => rfl)

end Aux

lemma exists_lift (g : GLoc p) :
    ∃ f : ℂ →+* ℂ, (∀ x, f (pour p x) = pour p (g x)) ∧
      (∀ x, v p (f x) = v p x) ∧ (∀ x ∈ snow p, f x ∈ snow p) := by
  obtain ⟨f,hf⟩ := climbs p g
  refine ⟨f,fun x => (into p).injective ?_,fun x => ?_,fun x hx => ?_⟩
  · rw [hf, into_pour, into_pour, climb_i]
  · rw [v_eq, v_eq, hf]
    simpa using (climb_isometry p g).dist_eq (into p x) 0
  · rw [snow_mem, hf]
    exact climb_dew p g hx
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Rise -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

lemma v_sub_rev (x y : ℂ) : v p (x - y) = v p (y - x) := by
  rw [← neg_sub, AbsoluteValue.map_neg]

lemma v_triangle (x y z : ℂ) : v p (x - z) ≤ max (v p (x - y)) (v p (y - z)) := by
  rw [← sub_add_sub_cancel x y z]
  exact v_nonarch p _ _

private lemma eq_by_approx (f g : ℂ →ₐ[ℚ] ℂ)
    (hf : ∀ x, v p (f x) = v p x) (hg : ∀ x, v p (g x) = v p x)
    (x : ℂ) (h : ∀ ε : ℝ, 0 < ε → ∃ y, f y = g y ∧ v p (x - y) < ε) :
    f x = g x := by
  by_contra hne
  obtain ⟨y,hy,hlt⟩ := h _ ((v p).pos (sub_ne_zero.mpr hne))
  apply (v_triangle p (f x) (f y) (g x)).not_gt
  rw [← map_sub, hf, hy, v_sub_rev p (g y), ← map_sub, hg, max_self]
  exact hlt

private lemma lift_ext (f g : ℂ →ₐ[ℚ] ℂ)
    (hf : ∀ x, v p (f x) = v p x) (hg : ∀ x, v p (g x) = v p x)
    (h : ∀ y, f (pour p y) = g (pour p y)) : f = g :=
  DFunLike.ext _ _ fun x => eq_by_approx p f g hf hg x fun _ he => by
    obtain ⟨y,hy⟩ := approx p x he
    exact ⟨_, h y, hy⟩

private lemma rise_exists :
    ∃ r : GLoc p →* Gal(ℂ/ℚ), ∀ g, (∀ x, r g (pour p x) = pour p (g x)) ∧
      (∀ x, v p (r g x) = v p x) ∧ (∀ x ∈ snow p, r g x ∈ snow p) := by
  choose f pour' norm normSnow using exists_lift p
  let r : GLoc p →* (ℂ →ₐ[ℚ] ℂ) :=
    { toFun := fun g => { f g with commutes' := fun x => by simp }
      map_one' := lift_ext p _ _ (norm 1) (fun _ => rfl) (pour' 1)
      map_mul' := fun g h => lift_ext p _ _ (norm _) (fun x => (norm g _).trans (norm h x))
        (by
          intro x
          change f (g*h) _ = f g (f h _)
          rw [pour', pour', pour']
          rfl) }
  exact ⟨(AlgEquiv.algHomUnitsEquiv ℚ ℂ).toMonoidHom.comp r.toHomUnits,
    fun g => ⟨pour' g, norm g, normSnow g⟩⟩

def rise : GLoc p →* Gal(ℂ/ℚ) := (rise_exists p).choose

lemma rise_pour (g : GLoc p) (x : QL p) : rise p g (pour p x) = pour p (g x) :=
  ((rise_exists p).choose_spec g).1 x

lemma v_rise (g : GLoc p) (x : ℂ) : v p (rise p g x) = v p x :=
  ((rise_exists p).choose_spec g).2.1 x

lemma rise_mem_snow (g : GLoc p) {x : ℂ} (hx : x ∈ snow p) : rise p g x ∈ snow p :=
  ((rise_exists p).choose_spec g).2.2 x hx

lemma rise_arch (g : GLoc p) (x : QB) : rise p g (arch x) = arch (loc p g x) := by
  rw [← pour_via p x, rise_pour, ← via_loc, pour_via]

lemma resC_rise (g : GLoc p) : resC (rise p g) = loc p g :=
  DFunLike.ext _ _ fun x => arch.injective (by rw [arch_resC, rise_arch])

lemma rise_fix {g : GLoc p} (hg : g ∈ inertia p) {x : ℂ} (hx : x ∈ snow p) :
    rise p g x = x :=
  eq_by_approx p (rise p g).toAlgHom 1 (v_rise p g) (fun _ => rfl) x fun _ he => by
    obtain ⟨y,hy,h⟩ := approx_snow p hx he
    refine ⟨_,?_,h⟩
    change rise p g (pour p y) = pour p y
    rw [rise_pour, hy g hg]

lemma v_big : ∃ x ∈ snow p, 1 < v p x := by
  obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
  refine ⟨_, pour_mem_snow p (fun g _ => g.commutes x), ?_⟩
  rwa [v_pour, norm_algebraMap']

lemma rise_onto (f : Gal(ℂ/ℚ)) (hf : ∀ x ∈ snow p, f x = x) :
    ∃ g ∈ inertia p, rise p g = f := by
  let f₀ : Gal(ℂ/snow p) := { f with commutes' := fun x => hf _ x.2 }
  have norm : ∀ x, v p (f x) = v p x :=
    (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).1 f₀
  let := (pour p).toAlgebra
  let := ((pour p).comp (algebraMap ℚ_[p] (QL p))).toAlgebra
  have : IsScalarTower ℚ_[p] (QL p) ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  let f₁ : Gal(ℂ/ℚ_[p]) :=
    { f with commutes' := fun x => hf _ (pour_mem_snow p (fun g _ => g.commutes x)) }
  let g : GLoc p := f₁.restrictNormal (QL p)
  have comm (x : QL p) : pour p (g x) = f (pour p x) := f₁.restrictNormal_commutes _ x
  refine ⟨g,?_,?_⟩
  · have : (IntermediateField.fixedField (inertia p)).fixingSubgroup = inertia p :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_,isClosed_inertia p⟩
    rw [← this, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (pour p).injective ((comm x).trans
      (hf _ (pour_mem_snow p ((IntermediateField.mem_fixedField_iff ..).mp hx))))
  · have h := lift_ext p (rise p g).toAlgHom f.toAlgHom (v_rise p g) norm
      (fun x => (rise_pour p g x).trans (comm x))
    have hh := DFunLike.congr_fun h
    exact DFunLike.ext _ _ hh

lemma mem_snow_iff (x : ℂ) : x ∈ snow p ↔ ∀ g ∈ inertia p, rise p g x = x := by
  refine ⟨fun hx g hg => rise_fix p hg hx, fun h => ?_⟩
  have fix (f : Gal(ℂ/snow p)) : f x = x := by
    obtain ⟨g,hg,he⟩ := rise_onto p (f.restrictScalars ℚ) fun z hz => f.commutes ⟨z,hz⟩
    change f.restrictScalars ℚ x = x
    rw [← he, h g hg]
  obtain ⟨c,rfl⟩ := of_gal_fixed (snow p) fix
  exact c.2

scoped instance : IsAlgClosure (snow p) ℂ := ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (snow p) ℂ := ⟨⟩

lemma locally_rise (x : ℂ) :
    IsLocallyConstant (fun g : inertia p => rise p g x) := by
  let f (g : inertia p) : Gal(ℂ/snow p) :=
    { rise p g with commutes' := fun y => rise_fix p g.2 y.2 }
  have onto : Surjective f := by
    intro h
    obtain ⟨g,hg,he⟩ := rise_onto p (h.restrictScalars ℚ) fun z hz => h.commutes ⟨z,hz⟩
    have hy := DFunLike.congr_fun he
    exact ⟨⟨g,hg⟩, DFunLike.ext _ _ hy⟩
  let b (h : Gal(ℂ/snow p)) := resC (h.restrictScalars ℚ)
  have bf (g : inertia p) : b (f g) = loc p g := resC_rise p g
  have emb : IsEmbedding b := by
    have cb : Continuous b := continuous_gal fun h y => by
      filter_upwards [eventually_eval _ h (arch y)] with h' he
      exact arch.injective (by unfold b; rw [arch_resC, arch_resC]; exact he)
    refine (cb.isClosedEmbedding ?_).isEmbedding
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [bf, bf]
    exact fun h => congrArg f (Subtype.ext (injective_loc p h))
  have : Continuous f := emb.continuous_iff.mpr (by
    rw [show b ∘ f = _ from funext bf]
    exact (continuous_loc p).comp continuous_subtype_val)
  have h := (locally_eval (snow p) x).comp_continuous this
  exact h

lemma finite_rise (x : ℂ) : (Set.range (fun g : inertia p => rise p g x)).Finite :=
  (locally_rise p x).range_finite
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Drip -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

lemma v_p_norm : v p (p : ℕ) = ‖((p : ℕ) : QL p)‖ := by
  simpa using v_pour p (p : ℕ)

lemma v_p : v p (p : ℕ) = ((p : ℕ) : ℝ)⁻¹ := (v_p_norm p).trans (norm_p p)

lemma v_p_pos : 0 < v p (p : ℕ) := v_p_norm p ▸ norm_p_pos p

lemma v_p_lt_one : v p (p : ℕ) < 1 := v_p_norm p ▸ norm_p_lt_one p

variable {x y : ℂ}

lemma v_sub_le (x y : ℂ) : v p (x - y) ≤ max (v p x) (v p y) := by
  simpa using v_triangle p x 0 y

lemma v_bound (x y : ℂ) : v p y ≤ max (v p x) (v p (x-y)) := by
  simpa using v_sub_le p x (x-y)

lemma v_close (h : v p (x-y) < v p x) : v p y = v p x := by
  apply le_antisymm ((v_bound p x y).trans (max_le le_rfl h.le))
  have := v_bound p y x
  rw [v_sub_rev, le_max_iff] at this
  exact this.resolve_right h.not_ge


def rem (x : ℂ) : kL p := small p (approx p x one_pos).choose

lemma rem_close {z : QL p} (h : v p (x - pour p z) < 1) : rem p x = small p z := by
  unfold rem
  apply small_of_close
  rw [← v_pour, map_sub]
  refine (v_triangle p _ x _).trans_lt (max_lt ?_ h)
  rw [v_sub_rev]
  exact (approx p x one_pos).choose_spec

lemma rem_pour (z : QL p) : rem p (pour p z) = small p z := rem_close p (by simp)

lemma rem_arch (x : QB) : rem p (arch x) = small p (via p x) := by rw [← pour_via p, rem_pour]

lemma rem_eq_of_close (h : v p (x - y) < 1) : rem p x = rem p y := by
  obtain ⟨z,hz⟩ := approx p y one_pos
  rw [rem_close p hz]
  exact rem_close p ((v_triangle p _ y _).trans_lt (max_lt h hz))

lemma rem_ne_zero : rem p x ≠ 0 ↔ v p x = 1 := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, small_ne_zero, ← v_pour]
  constructor
  · intro h
    rw [v_close p (y := x) (x := pour p z) (by rwa [h, v_sub_rev]), h]
  · intro h
    rw [v_close p (by rwa [h]), h]

lemma rem_out (h : ¬ v p x ≤ 1) : rem p x = 0 :=
  not_ne_iff.mp fun hn => h ((rem_ne_zero p).mp hn).le

lemma rem_zero_iff (h : v p x ≤ 1) : rem p x = 0 ↔ v p x < 1 := by
  rw [← not_ne_iff, rem_ne_zero]
  exact ⟨lt_of_le_of_ne h, ne_of_lt⟩

@[simp] lemma rem_zero : rem p 0 = 0 := by simpa using rem_pour p 0
@[simp] lemma rem_one : rem p 1 = 1 := by simpa using rem_pour p 1
@[simp] lemma rem_natCast (n : ℕ) : rem p n = n := by simpa using rem_pour p n
@[simp] lemma rem_intCast (n : ℤ) : rem p n = n := by simpa using rem_pour p n

@[simp] lemma rem_neg (x : ℂ) : rem p (-x) = -rem p x := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, ← small_neg]
  apply rem_close
  rwa [map_neg, neg_sub_neg, v_sub_rev]

private lemma approx₁ (hx : v p x ≤ 1) :
    ∃ z, v p (x - pour p z) < 1 ∧ ‖z‖ ≤ 1 := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  exact ⟨z,hz,by rw [← v_pour]; exact (v_bound p ..).trans (max_le hx hz.le)⟩

lemma rem_add (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x+y) = rem p x + rem p y := by
  obtain ⟨z,hz,bz⟩ := approx₁ p hx
  obtain ⟨w,hw,bw⟩ := approx₁ p hy
  rw [rem_close p hz, rem_close p hw, ← small_add p bz bw]
  apply rem_close
  rw [map_add, add_sub_add_comm]
  exact (v_nonarch p ..).trans_lt (max_lt hz hw)

lemma rem_sub (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x-y) = rem p x - rem p y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, rem_add p hx (by simpa using hy), rem_neg]

lemma rem_eq_iff (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p x = rem p y ↔ v p (x-y) < 1 := by
  rw [← sub_eq_zero, ← rem_sub p hx hy]
  exact rem_zero_iff p ((v_sub_le p ..).trans (max_le hx hy))

lemma rem_mul (hx : v p x ≤ 1) (hy : v p y ≤ 1) :
    rem p (x*y) = rem p x * rem p y := by
  obtain ⟨z,hz,bz⟩ := approx₁ p hx
  obtain ⟨w,hw,bw⟩ := approx₁ p hy
  rw [rem_close p hz, rem_close p hw, ← small_mul p bz bw]
  apply rem_close
  rw [map_mul]
  apply (v_triangle p _ (pour p z * y) _).trans_lt
  rw [← sub_mul, ← mul_sub, map_mul, map_mul, v_pour]
  exact max_lt ((mul_le_of_le_one_right ((v p).nonneg _) hy).trans_lt hz)
    ((mul_le_of_le_one_left ((v p).nonneg _) bz).trans_lt hw)

lemma rem_mul_unit (x : ℂ) (hy : v p y = 1) :
    rem p (x*y) = rem p x * rem p y := by
  by_cases hx : v p x ≤ 1
  · exact rem_mul p hx hy.le
  rw [rem_out p hx, zero_mul]
  exact rem_out p (by rwa [map_mul, hy, mul_one])

@[simp] lemma rem_pow (x : ℂ) (n : ℕ) : rem p (x ^ n) = rem p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : v p x ≤ 1
    · rw [pow_succ, pow_succ, rem_mul, ih]
      · rw [map_pow]
        exact pow_le_one₀ ((v p).nonneg _) h
      · exact h
    rw [rem_out p h, zero_pow (by omega)]
    exact rem_out p (by rw [map_pow]; exact (one_lt_pow₀ (lt_of_not_ge h) (by omega)).not_ge)

@[simp] lemma rem_inv (x : ℂ) : rem p x⁻¹ = (rem p x)⁻¹ := by
  by_cases h : v p x = 1
  · have hx : x ≠ 0 := (v p).pos_iff.mp (by rw [h]; exact one_pos)
    apply eq_inv_of_mul_eq_one_left
    rw [← rem_mul_unit p _ h, inv_mul_cancel₀ hx, rem_one]
  have : rem p x = 0 := not_ne_iff.mp (mt (rem_ne_zero p).mp h)
  rw [this, inv_zero, ← not_ne_iff, rem_ne_zero, map_inv₀, inv_eq_one]
  exact h

lemma rem_div_unit (x : ℂ) (hy : v p y = 1) :
    rem p (x/y) = rem p x / rem p y := by
  rw [div_eq_mul_inv, rem_mul_unit p x (by simp [hy]), rem_inv, div_eq_mul_inv]


def leftover {A : Type*} [Ring A] (f : A →+* ℂ) (h : ∀ x, v p (f x) ≤ 1) : A →+* kL p where
  toFun x := rem p (f x)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by rw [map_add, rem_add p (h x) (h y)]
  map_mul' x y := by rw [map_mul, rem_mul p (h x) (h y)]

lemma rem_surj (a : kL p) : ∃ x ∈ snow p, v p x ≤ 1 ∧ rem p x = a := by
  obtain rfl | h := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  obtain ⟨n,hn,ha⟩ := residue_torsion p h
  obtain ⟨z,e,hz⟩ := lift_root p ha hn
  have he := (rem_pour p z).trans e
  exact ⟨_, pour_mem_snow p (fun _ hg => inertia_root p hg hz hn),
    ((rem_ne_zero p).mp (by rwa [he])).le, he⟩

lemma rem_rise (g : GLoc p) (x : ℂ) : rem p (rise p g x) = air p g (rem p x) := by
  obtain ⟨z,hz⟩ := approx p x one_pos
  rw [rem_close p hz, air_small]
  exact rem_close p (by rwa [← rise_pour, ← map_sub, v_rise])

lemma rem_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : ℂ) :
    rem p (rise p g x) = rem p x := by rw [rem_rise, (air_eq_one p).mpr hg]; rfl

lemma rem_frob (x : ℂ) :
    rem p (rise p (frob p) x) = rem p x ^ (p : ℕ) := by
  rw [rem_rise, (air_eq_drift p).mpr (froben_frob p), drift_apply]

lemma rem_ratio_congr {g : GLoc p} (hg : g ∈ inertia p) (h : v p x = v p y) :
    rem p (rise p g x / x) = rem p (rise p g y / y) := by
  obtain rfl | hy := eq_or_ne y 0
  · have : x = 0 := by simpa using h
    rw [this]
  let u := x / y
  have hu : v p u = 1 := by
    rw [show u = x / y from rfl, map_div₀, h, div_self ((v p).pos hy).ne']
  have e : x = y * u := (mul_div_cancel₀ _ hy).symm
  have hgu : v p (rise p g u / u) = 1 := by simp [v_rise, hu]
  rw [e, map_mul, mul_div_mul_comm, rem_mul_unit p _ hgu, rem_div_unit p _ hu,
    rem_inertia p hg, div_self ((rem_ne_zero p).mpr hu), mul_one]

lemma exists_v_local (x : ℂ) : ∃ z : QL p, ‖z‖ = v p x := by
  obtain rfl | h := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨z,hz⟩ := approx p x ((v p).pos h)
  exact ⟨z, (v_pour p z).symm.trans (v_close p hz)⟩

lemma rem_hue {g : GLoc p} (hg : g ∈ inertia p) {z : QL p} (hz : ‖z‖ = v p x) :
    rem p (rise p g x / x) = hue p g z := by
  rw [rem_ratio_congr p hg ((v_pour p z).trans hz).symm, rise_pour, ← map_div₀, rem_pour]
  rfl

lemma rem_tame {g : GLoc p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ (p : ℕ) ∣ n) {m : ℤ} (hx : v p x ^ n = v p (p : ℕ) ^ m) :
    rem p (rise p g x / x) = (rem p (arch (zeta n)) ^ (tame p n g).val) ^ m := by
  obtain ⟨z,hz⟩ := exists_v_local p x
  rw [rem_hue p hg hz, rem_arch]
  exact hue_formula hg hn (by rwa [hz, ← v_p_norm])

lemma rem_tau {n : ℕ} (hn : ¬ (p : ℕ) ∣ n) {m : ℤ} (hx : v p x ^ n = v p (p : ℕ) ^ m) :
    rem p (rise p (tau p) x / x) = rem p (arch (zeta n)) ^ m := by
  obtain ⟨z,hz⟩ := exists_v_local p x
  rw [rem_hue p (tau_mem p) hz, rem_arch]
  exact hue_tau p hn (by rwa [hz, ← v_p_norm])
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.North.Surplus -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

open IntermediateField Module

def Uniformizer (K : Subfield ℂ) (z : ℂ) : Prop :=
  z ∈ K ∧ z ≠ 0 ∧ v p z < 1 ∧ ∀ x ∈ K, v p x < 1 → v p x ≤ v p z

lemma uniformizer_snow : Uniformizer p (snow p) (p : ℕ) := by
  refine ⟨natCast_mem _ _, (v p).pos_iff.mp (v_p_pos p), v_p_lt_one p,
    fun x hx h => ?_⟩
  obtain rfl | h0 := eq_or_ne x 0
  · rw [map_zero]; exact (v_p_pos p).le
  obtain ⟨z,hz,e⟩ := approx_snow p hx ((v p).pos h0)
  rw [v_p_norm, ← v_close p e, v_pour]
  exact unram_bound hz (by rwa [← v_pour, v_close p e])

lemma Uniformizer.pow {p : Nat.Primes} {K : Subfield ℂ} {z x : ℂ}
    (hz : Uniformizer p K z) (hx : x ∈ K) (h0 : x ≠ 0) (h : v p x ≤ 1) :
    ∃ n : ℕ, v p x = v p z ^ n := by
  have xp := (v p).pos h0
  have zp := (v p).pos hz.2.1
  have ex : ∃ n : ℕ, v p z ^ n ≤ v p x := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one xp hz.2.2.1
    exact ⟨n,hn.le⟩
  generalize e : Nat.find ex = n
  have hn := Nat.find_spec ex
  rw [e] at hn
  refine ⟨n, le_antisymm ?_ hn⟩
  cases n with
  | zero => simpa
  | succ n =>
    by_contra! lt
    have hi := hz.2.2.2 _ (K.div_mem (K.pow_mem hz.1 (n+1)) hx)
    rw [map_div₀, map_pow, div_lt_one xp, div_le_iff₀ xp] at hi
    apply Nat.find_min ex (m := n) (by omega)
    exact le_of_mul_le_mul_left (by simpa [pow_succ'] using hi lt) zp

lemma Uniformizer.zpow {p : Nat.Primes} {K : Subfield ℂ} {z x : ℂ}
    (hz : Uniformizer p K z) (hx : x ∈ K) (h0 : x ≠ 0) :
    ∃ n : ℤ, v p x = v p z ^ n := by
  rcases le_total (v p x) 1 with h|h
  · obtain ⟨n,e⟩ := hz.pow hx h0 h
    exact ⟨n,by simpa⟩
  · obtain ⟨n,e⟩ := hz.pow (K.inv_mem hx) (inv_ne_zero h0)
      (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast, ← e, map_inv₀, inv_inv]⟩

section finite
variable (F : IntermediateField (snow p) ℂ) [FiniteDimensional (snow p) F]

lemma complete_finite : Complete p F.toSubfield :=
  (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).2 F

lemma snow_norm {x : ℂ} (hx : x ∈ F) :
    ∃ y ∈ snow p, v p y = v p x ^ finrank (snow p) F := by
  let a : F := ⟨x,hx⟩
  have h (σ : F →ₐ[snow p] ℂ) : v p (σ a) = v p x := by
    let g := AlgEquiv.ofBijective (σ.liftNormal ℂ) (AlgHom.normal_bijective _ _ ℂ _)
    have he : g x = σ a := σ.liftNormal_commutes ℂ a
    rw [← he]
    exact (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).1 g x
  let b := Algebra.norm (snow p) a
  refine ⟨algebraMap (snow p) ℂ b,b.2,?_⟩
  unfold b
  rw [Algebra.norm_eq_prod_embeddings, map_prod]
  simp [h, AlgHom.card]

lemma exists_uniformizer_finite : ∃ z, Uniformizer p F.toSubfield z := by
  classical
  let d := finrank (snow p) F
  have dn : d ≠ 0 := finrank_pos.ne'
  have ex : ∃ n : ℕ, ∃ z ∈ F, v p z < 1 ∧ v p z ^ d = v p (p : ℕ) ^ n :=
    ⟨d,_,F.natCast_mem _,v_p_lt_one p,rfl⟩
  obtain ⟨z,hz,lt,e⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_,lt,fun x hx h => ?_⟩
  · rintro rfl
    rw [map_zero, zero_pow dn] at e
    exact (pow_pos (v_p_pos p) _).ne e
  obtain rfl | h0 := eq_or_ne x 0
  · rw [map_zero]; exact (v p).nonneg _
  obtain ⟨y,hy,ey⟩ := snow_norm p F hx
  obtain ⟨m,hm⟩ := (uniformizer_snow p).pow hy
    ((v p).pos_iff.mp (by rw [ey]; exact pow_pos ((v p).pos h0) _))
    (by rw [ey]; exact pow_le_one₀ ((v p).nonneg _) h.le)
  have exx : v p x ^ d = v p (p : ℕ) ^ m := ey.symm.trans hm
  apply le_of_pow_le_pow_left₀ dn ((v p).nonneg _)
  rw [e, exx]
  exact pow_le_pow_of_le_one (v_p_pos p).le (v_p_lt_one p).le
    (Nat.find_min' ex ⟨x,hx,h,exx⟩)

lemma uniformizer_of_pow {z : ℂ} (hz : z ∈ F) {n : ℕ} (hn : finrank (snow p) F ≤ n)
    (e : v p z ^ n = v p (p : ℕ)) : Uniformizer p F.toSubfield z := by
  have d : 0 < finrank (snow p) F := finrank_pos
  have n0 := (d.trans_le hn).ne'
  refine ⟨hz,?_,?_,fun x hx h => ?_⟩
  · rintro rfl
    rw [map_zero, zero_pow n0] at e
    exact (v_p_pos p).ne e
  · by_contra! h
    exact (v_p_lt_one p).not_ge (e ▸ one_le_pow₀ h)
  obtain ⟨y,hy,ey⟩ := snow_norm p F hx
  have lt : v p y < 1 := ey.symm ▸ pow_lt_one₀ ((v p).nonneg _) h d.ne'
  apply le_of_pow_le_pow_left₀ n0 ((v p).nonneg _)
  rw [e]
  refine (pow_le_pow_of_le_one ((v p).nonneg _) h.le hn).trans ?_
  rw [← ey]
  exact (uniformizer_snow p).2.2.2 _ hy lt

end finite

lemma snow_adjoin (s : Set ℂ) :
    snow p ⊔ Subfield.closure s = (adjoin (snow p) s).toSubfield := by
  have : Set.range (algebraMap (snow p) ℂ) = ↑(snow p) := Subtype.range_val
  rw [adjoin_toSubfield, this, Subfield.closure_union, Subfield.closure_eq]

lemma complete_adjoin {s : Set ℂ} (h : s.Finite) :
    Complete p (snow p ⊔ Subfield.closure s) := by
  rw [snow_adjoin]
  have := h.fintype
  have : FiniteDimensional (snow p) (adjoin (snow p) s) :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact complete_finite p _

lemma exists_uniformizer_adjoin {s : Set ℂ} (h : s.Finite) :
    ∃ z, Uniformizer p (snow p ⊔ Subfield.closure s) z := by
  rw [snow_adjoin]
  have := h.fintype
  have : FiniteDimensional (snow p) (adjoin (snow p) s) :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  exact exists_uniformizer_finite ..

open Polynomial

lemma v_pow_primitive {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    v p (z-1) ^ Nat.totient ((p : ℕ)^n) = v p (p : ℕ) := by
  obtain ⟨x,rfl⟩ := descends QB
    (hz.isIntegral (pow_pos p.2.pos _)).tower_top.isAlgebraic
  have hx := IsPrimitiveRoot.of_map_of_injective hz arch.injective
  change v p (arch x - 1) ^ _ = _
  rw [← map_one arch, ← map_sub, v_arch, map_sub, map_one, v_p_norm]
  exact primitive_norm_pow p hn (hx.map_of_injective (via p).injective)

lemma uniformizer_cycl {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    Uniformizer p (snow p ⊔ Subfield.closure {z}) (z-1) := by
  rw [snow_adjoin]
  have hi : IsIntegral (snow p) z := Algebra.IsIntegral.isIntegral z
  have := adjoin.finiteDimensional hi
  refine uniformizer_of_pow p _ (sub_mem (mem_adjoin_simple_self _ z) (one_mem _))
    ?_ (v_pow_primitive p hn hz)
  rw [adjoin.finrank hi, ← natDegree_cyclotomic _ (snow p)]
  apply natDegree_le_natDegree
  apply minpoly.min _ _ (cyclotomic.monic ..)
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hz.isRoot_cyclotomic (pow_pos p.2.pos _)
end OAI.NumberTheory.RankCircuits.XL.North.Over
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Samples -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

variable {α β γ : Type*} {s : Set α} {f : α → β}



theorem samples_extending (h : (f '' s).Finite)
    {p : Set α} (hp : p ⊆ s) (hinj : p.InjOn f) :
    ∃ t : Finset α, (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) ∧
      (∀ ⦃a⦄, a ∈ p → a ∈ t) := by
  have (y : β) (hy : y ∈ f '' s) : ∃ a ∈ s, f a = y ∧ (y ∈ f '' p → a ∈ p) := by
    by_cases hp' : y ∈ f '' p
    · obtain ⟨a, ha, rfl⟩ := hp'
      exact ⟨a, hp ha, rfl, fun _ => ha⟩
    · obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, ha, rfl, fun e => (hp' e).elim⟩
  choose g hg e hp' using fun y : f '' s => this y y.property
  have := h.fintype
  refine ⟨(Set.finite_range g).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hg y
  · intro a ha
    let y : f '' s := ⟨f a, ⟨a, ha, rfl⟩⟩
    exact ⟨g y, ⟨y, rfl⟩, (e y).symm⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
    rw [e, e] at he
    exact congrArg g (Subtype.ext he)
  · intro a ha
    let y : f '' s := ⟨f a, ⟨a, hp ha, rfl⟩⟩
    exact ⟨y, hinj (hp' y ⟨a, ha, rfl⟩) ha (e y)⟩

theorem samples (h : (f '' s).Finite) :
    ∃ t : Finset α, (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, _⟩ := samples_extending h (Set.empty_subset _) (by simp)
  exact ⟨t, mem, get, inj⟩

theorem samples_with (h : (f '' s).Finite) {a : α} (ha : a ∈ s) :
    ∃ t : Finset α, a ∈ t ∧ (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, inc⟩ :=
    samples_extending h (Set.singleton_subset_iff.mpr ha) (Set.injOn_singleton _ _)
  exact ⟨t, inc rfl, mem, get, inj⟩


lemma finite_via (h : (f '' s).Finite)
    {g : α → γ} (hg : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → g a = g b) :
    (g '' s).Finite := by
  obtain ⟨t, mem, get, _⟩ := samples h
  apply (t.finite_toSet.image g).subset
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, eq⟩ := get ha
  exact ⟨b, hb, (hg ha (mem hb) eq).symm⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Orbit -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F] {G : Type*} [Group G] [MulSemiringAction G F]


def Quiet (H : Subgroup G) (x : F) : Prop := ∀ ⦃g⦄, g ∈ H → g • x = x


def Stays (H : Subgroup G) (R : Span F) : Prop :=
  ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, x ∈ R → g • x ∈ R


def hush (H : Subgroup G) (R : Span F) : Span F :=
  Span.ofPred (fun x => x ∈ R ∧ Quiet H x)
    ⟨zero_mem R, fun _ _ => smul_zero _⟩
    fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, fun _ hg => by rw [smul_sub, hx.2 hg, hy.2 hg]⟩

variable {H : Subgroup G} {R S : Span F} {x y : F}

lemma mem_hush : x ∈ hush H R ↔ x ∈ R ∧ Quiet H x := Span.mem_ofPred

lemma box_hush (H : Subgroup G) (h : Box R) : Box (hush H R) :=
  ⟨Span.one_le.mpr (mem_hush.mpr ⟨h.one_mem, fun _ _ => smul_one _⟩),
   Span.mul_le.mpr fun _ _ hx hy => by
     rw [mem_hush] at *
     exact ⟨h.mul_mem hx.1 hy.1, fun _ hg => by rw [smul_mul', hx.2 hg, hy.2 hg]⟩⟩


def Rolls (H : Subgroup G) (R : Span F) : Prop :=
  ((fun g : G => fun x : (R : Set F) => g • x.val) '' H).Finite


structure Tab (H : Subgroup G) (R : Span F) (t : Finset G) : Prop where
  one : 1 ∈ t
  mem : ∀ ⦃g⦄, g ∈ t → g ∈ H
  get : ∀ ⦃g⦄, g ∈ H → ∃ h ∈ t, ∀ ⦃x⦄, x ∈ R → g • x = h • x
  sep : ∀ ⦃g⦄, g ∈ t → ∀ ⦃h⦄, h ∈ t → (∀ ⦃x⦄, x ∈ R → g • x = h • x) → g = h

lemma Rolls.tab (h : Rolls H R) : ∃ t, Tab H R t := by
  obtain ⟨t, one, mem, get, sep⟩ := samples_with h H.one_mem
  refine ⟨t, one, mem, fun _ hg => ?_, fun _ hg _ hk eq => sep hg hk ?_⟩
  · obtain ⟨k, hk, eq⟩ := get hg
    exact ⟨k, hk, fun x hx => congrFun eq ⟨x,hx⟩⟩
  · exact funext fun x => eq x.property

lemma Rolls.of_code {β : Type*} {c : G → β} (h : (c '' H).Finite)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → c g = c k → ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    Rolls H R :=
  finite_via h fun _ hg _ hk e => funext fun x => sep hg hk e x.property

lemma Rolls.mono (h : Rolls H R) {J : Subgroup G} (hj : J ≤ H) (hs : S ≤ R) :
    Rolls J S :=
  of_code (h.subset (Set.image_mono hj))
    fun _ _ _ _ e x hx => congrFun e ⟨x,hs hx⟩

lemma Rolls.finite (h : Rolls H R) {β : Type*} {f : G → β}
    (hf : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H →
      (∀ ⦃x⦄, x ∈ R → g • x = k • x) → f g = f k) :
    (f '' H).Finite :=
  finite_via h fun _ hg _ hk e => hf hg hk fun x hx => congrFun e ⟨x,hx⟩

lemma Rolls.orbit (h : Rolls H R) (hx : x ∈ R) : ((fun g : G => g • x) '' H).Finite :=
  h.finite fun _ _ _ _ e => e hx

variable {t : Finset G}


lemma Tab.bound (ht : Tab H R t) {ι : Type*} [Fintype ι] (P : G → ι → Prop)
    (total : ∀ ⦃g⦄, g ∈ H → ∃ i, P g i)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → ∀ ⦃i⦄, P g i → P k i →
      ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    t.card ≤ Fintype.card ι := by
  choose i hi using fun g : t => total (ht.mem g.property)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective i fun g k e =>
    Subtype.ext (ht.sep g.property k.property (sep (ht.mem g.property) (ht.mem k.property)
      (hi g) (e.symm ▸ hi k)))

lemma Tab.trace (ht : Tab H R t) (hx : x ∈ R) :
    Quiet H (∑ g ∈ t, g • x) := by
  intro k hk
  choose j hj e using fun g (hg : g ∈ t) => ht.get (H.mul_mem hk (ht.mem hg))
  change MulSemiringAction.toRingHom G F k (∑ g ∈ t, g • x) = _
  rw [map_sum]
  refine Finset.sum_bij j hj ?_ ?_ ?_
  · intro g hg g' hg' he
    refine ht.sep hg hg' fun y hy => ?_
    apply MulAction.injective k
    beta_reduce
    rw [← mul_smul, ← mul_smul, e g hg hy, e g' hg' hy, he]
  · intro i hi
    obtain ⟨g,hg,eq⟩ := ht.get (H.mul_mem (H.inv_mem hk) (ht.mem hi))
    refine ⟨g,hg, ht.sep (hj g hg) hi fun y hy => ?_⟩
    rw [← e g hg hy, mul_smul, ← eq hy, mul_smul, smul_inv_smul]
  · intro g hg
    change k • (g • x) = _
    rw [← mul_smul, e g hg hx]



lemma quiet_product (h : ((fun g : G => g • x) '' H).Finite) :
    ∃ rest : Finset F, (∀ ⦃y⦄, y ∈ rest → y ≠ x ∧ ∃ g ∈ H, g • x = y) ∧
      Quiet H (x * (∏ y ∈ rest, y)) := by
  classical
  refine ⟨h.toFinset.erase x, fun y hy => ?_, ?_⟩
  · rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
    exact hy
  have hx : x ∈ h.toFinset := h.mem_toFinset.mpr ⟨1,H.one_mem, one_smul _ _⟩
  rw [Finset.mul_prod_erase _ (fun x => x) hx]
  have step {k : G} (hk : k ∈ H) {y} (hy : y ∈ h.toFinset) : k • y ∈ h.toFinset := by
    obtain ⟨g,hg,rfl⟩ := h.mem_toFinset.mp hy
    exact h.mem_toFinset.mpr ⟨k*g, H.mul_mem hk hg, mul_smul ..⟩
  intro k hk
  change MulSemiringAction.toRingHom G F k (∏ y ∈ _, y) = _
  rw [map_prod]
  exact Finset.prod_bij (fun y _ => k • y) (fun _ => step hk)
    (fun _ _ _ _ e => MulAction.injective k e)
    (fun y hy => ⟨k⁻¹ • y, step (H.inv_mem hk) hy, smul_inv_smul k y⟩)
    (fun _ _ => rfl)


lemma avoid {α ι : Type*} [Infinite α] (t : Finset ι) (p : ι → α → Prop)
    (h : ∀ i ∈ t, ∀ a b, a ≠ b → ¬p i a → ¬p i b → False) :
    ∃ a, ∀ i ∈ t, p i a := by
  have hf : (⋃ i ∈ t, {a | ¬p i a}).Finite :=
    t.finite_toSet.biUnion fun i hi => Set.Subsingleton.finite fun a ha b hb =>
      not_ne_iff.mp fun hn => h i hi a b hn ha hb
  obtain ⟨a,ha⟩ := hf.exists_notMem
  exact ⟨a,fun i hi => of_not_not fun e => ha (Set.mem_biUnion hi e)⟩

variable [CharZero F]

private lemma primitive (h : ∀ g ∈ t, ∃ x ∈ R, g • x ≠ x) :
    ∃ x ∈ R, ∀ g ∈ t, g • x ≠ x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert g t _ ih =>
    obtain ⟨x,hx,s⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨y,hy,r⟩ := h g (Finset.mem_insert_self ..)
    obtain ⟨a,ha⟩ := avoid (insert g t) (fun k (a : ℕ) =>
      k • (x + a • y) ≠ x + a • y) (by
        intro k hk a b hn ha hb
        rw [not_ne_iff, smul_add, smul_comm k] at ha hb
        simp only [nsmul_eq_mul] at ha hb
        have hh := congrArg₂ (· - ·) ha hb
        rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
          ← sub_mul, ← sub_mul] at hh
        have hky := mul_left_cancel₀ (sub_ne_zero.mpr (Nat.cast_injective.ne hn)) hh
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact r hky
        rw [hky] at ha
        exact s k hk (add_right_cancel ha))
    exact ⟨x + a • y, add_mem hx (nsmul_mem hy a), ha⟩

omit [CharZero F] in
private lemma expand (h : Box S) {α : Type*} (s : Finset α) (x : α → F)
    (hx : ∀ i ∈ s, x i ∈ S) :
    ∃ c : Fin (s.card + 1) → F, (∀ j, c j ∈ S) ∧
      ∀ a : F, ∑ j, a ^ j.val * c j = ∏ i ∈ s, (a - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.card_empty]; exact ⟨fun _ => 1, fun _ => h.one_mem, fun a => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    obtain ⟨c,hc,e⟩ := ih (fun _ h' => hx _ (Finset.mem_insert_of_mem h'))
    let l : Fin (s.card + 1 + 1) → F := Fin.cons 0 c
    let r : Fin (s.card + 1 + 1) → F := Fin.snoc c 0
    refine ⟨fun j => l j - r j * x i, ?_, fun a => ?_⟩
    · intro j
      refine sub_mem ?_ (h.mul_mem ?_ (hx i (by simp)))
      · cases j using Fin.cases <;> simp [l,hc]
      · cases j using Fin.lastCases <;> simp [r,hc]
    rw [Finset.prod_insert hi]
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => a^j.val * r j)]
    simp [l,r,pow_succ',mul_assoc,← Finset.mul_sum,e]
    rw [sub_mul, mul_comm _ (x i)]

private lemma inlay (ht : Tab H R t) (hr : Stays H R) (hs : Box S)
    (hm : Over S R) (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    ∃ v : Fin t.card → F, (∀ i, v i ∈ K) ∧ ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  classical
  let u := t.erase 1
  have sub : u ⊆ t := Finset.erase_subset ..
  obtain ⟨b,hb,dist⟩ := primitive (R := S) (t := u) fun g h => by
    by_contra! e
    exact (Finset.mem_erase.mp h).1 (ht.sep (sub h) ht.one fun x hx =>
      (sep (ht.mem (sub h)) e hx).trans (one_smul _ _).symm)
  obtain ⟨a,ha,r⟩ := expand hs u (fun g => g • b)
    (fun _ h => hg (ht.mem (sub h)) hb)
  let d := ∑ i, b ^ i.val * a i
  have dn : d ≠ 0 := (r b).trans_ne <| Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (dist _ h).symm
  have hd : d ∈ S := sum_mem fun i _ => hs.mul_mem (hs.pow_mem hb _) (ha i)
  have card : t.card = u.card + 1 := (Finset.card_erase_add_one ht.one).symm
  rw [card]
  refine ⟨fun i => a i * d⁻¹, fun i => hk.box.mul_mem (le (ha i)) (hk.inv (le hd)), ?_⟩
  intro x hx
  refine ⟨fun i => ∑ g ∈ t, g • (x * b ^ i.val), fun i => ?_, ?_⟩
  · have hxb : x * b ^ i.val ∈ R := by
      rw [mul_comm]; exact hm.mul_mem (hs.pow_mem hb _) hx
    exact mem_hush.mpr ⟨sum_mem fun _ h => hr (ht.mem h) hxb, ht.trace hxb⟩
  · simp only [Finset.sum_mul, smul_mul', smul_pow']
    rw [Finset.sum_comm]
    have eq (g : G) :
        ∑ i, g • x * (g • b) ^ i.val * (a i * d⁻¹) =
          g • x * (∑ i, (g • b) ^ i.val * a i) * d⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp_rw [eq]
    rw [Finset.sum_eq_single_of_mem 1 ht.one]
    · rw [one_smul, one_smul]
      exact mul_inv_cancel_right₀ dn x
    · intro g h hn
      rw [r, Finset.prod_eq_zero (show g ∈ u from Finset.mem_erase.mpr ⟨hn,h⟩) (sub_self _),
        mul_zero, zero_mul]




lemma Tab.spanning (ht : Tab H R t) (hr : Stays H R) (hb : Box R) :
    ∃ v : Fin t.card → F, ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  have safe : Safe (⊤ : Span F) := ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩
  obtain ⟨v,_,hv⟩ := inlay ht hr hb hb.over hr (fun _ _ h => h) safe le_top
  exact ⟨v,hv⟩


lemma Rolls.descent (h : Rolls H R) (hr : Stays H R) (hs : Box S) (hm : Over S R)
    (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    R ≤ K * hush H R := by
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv,span⟩ := inlay ht hr hs hm hg sep hk le
  rw [mul_comm]
  intro x hx
  obtain ⟨_,hc,rfl⟩ := span x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (hv i)

lemma Rolls.small (h : Rolls H R) (hr : Stays H R) (hb : Box R) :
    ∃ s : Finset F, R ≤ hush H R * hull s := by
  classical
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  refine ⟨Finset.univ.image v, fun x hx => ?_⟩
  obtain ⟨_,hc,rfl⟩ := hv x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (mem_hull (Finset.mem_image_of_mem v (Finset.mem_univ i)))

private lemma short {n d : ℕ} (hd : d < n) {A : Type*} [CommRing A] [Nontrivial A]
    (a : Fin n → Fin d → A) :
    ∃ c : Fin n → A, (∃ i, c i ≠ 0) ∧ ∀ j, ∑ i, c i * a i j = 0 := by
  let p : (Fin n → A) →ₗ[A] Fin d → A :=
    { toFun := fun x j => ∑ i, x i * a i j
      map_add' := fun x y => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext; simp [mul_assoc, Finset.mul_sum] }
  have : ¬ Function.Injective p :=
    fun h => hd.not_ge (StrongRankCondition.le_of_fin_injective p h)
  obtain ⟨x,y,e,hn⟩ := Function.not_injective_iff.mp this
  refine ⟨x - y, ?_, fun j => congrFun (show p (x-y) = 0 by rw [map_sub,e,sub_self]) j⟩
  by_contra! h
  exact hn (sub_eq_zero.mp (funext h))

lemma Tab.dependent (ht : Tab H R t) (hr : Stays H R) (hb : Box R)
    {n : ℕ} (hn : t.card < n) (f : Fin n → F) (hf : ∀ i, f i ∈ R) :
    ∃ c : Fin n → F, (∀ i, c i ∈ hush H R) ∧ (∃ i, c i ≠ 0) ∧ ∑ i, c i * f i = 0 := by
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  choose a ha e using fun i => hv _ (hf i)
  let A : Subring F :=
    { carrier := hush H R
      zero_mem' := zero_mem _
      one_mem' := (box_hush H hb).one_mem
/- -/ add_mem' := add_mem
      neg_mem' := neg_mem
      mul_mem' := (box_hush H hb).mul_mem }
  obtain ⟨c, ⟨i,hn'⟩, hc⟩ := short hn fun i j => (⟨a i j, ha i j⟩ : A)
  refine ⟨fun i => (c i : F), fun i => (c i).property,
    ⟨i, fun E => hn' (Subtype.ext E)⟩, ?_⟩
  have z (j) : ∑ i, (c i : F) * a i j = 0 := by
    have u := congrArg A.subtype (hc j)
    rw [map_sum,map_zero] at u
    exact u
  simp_rw [← e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,z]

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Reach -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F]


structure Stiff (R : Span F) (x y : F) : Prop where
  fst : x ∈ R
  snd : y ∈ R
  cancel : ∀ ⦃b⦄, b ∈ R → b * y ∈ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) → b ∈ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))


def Reach (R : Span F) (x y : F) (n : ℕ) : Prop :=
  ∃ f : Fin n → F, (∀ i, f i ∈ R) ∧ ∀ i, ∃ I, Pocket R I ∧ x ∈ I ∧ y ∈ I ∧
    f i ∉ I ∧ ∀ j, j < i → f j ∈ I

variable {R m : Span F} {x y z : F} {n d : ℕ}

namespace Reach

lemma zero : Reach R x y 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma swap (h : Reach R x y n) : Reach R y x n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨I,p,hx,hy,t⟩ := s i
  exact ⟨I,p,hy,hx,t⟩

lemma move (h : Reach R x y n) (hz : z ∈ R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) : Reach R x z n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨I,p,hx,hy,t⟩ := s i
  exact ⟨I,p,hx,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R _d0; (fun h_1 ↦ h (Weave.memForward z I h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) (Weave.s_one F) I _d1 (Weave.memBackward z _d1 hz) (Weave.m_prod' _d1 (Weave.s_one F) I _d0 R I (Weave.ident _d1) (Weave.m_join _d0 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d0) (Weave.memBackward x I hx) (Weave.memBackward y I hy)) p.1)))),t⟩

lemma one (r : Local R m) (hx : x ∈ m) (hy : y ∈ m) : Reach R x y 1 :=
  ⟨fun _ => 1, fun _ => r.box.one_mem, fun i =>
   ⟨m,r.pocket,hx,hy,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h ↦ (Local.prime r).3 (Weave.forward (Weave.s_one F) m h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward (Weave.co F) m h))))),fun j h => by omega⟩⟩

lemma sharp (r : Local R m) (hx : x ∈ m) (hy : y ∈ m) (h : ¬Reach R x y 2) :
    m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) := by
  refine le_antisymm (fun a ha => ?_) (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R _d0; (fun h_1 ↦ h (Weave.forward _d1 m h_1)) (Weave.m_prod' _d1 (Weave.s_one F) m _d0 R m (Weave.ident _d1) (Weave.m_join _d0 (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d0) (Weave.memBackward x m hx) (Weave.memBackward y m hy)) (Local.prime r).2.1))))
  by_contra nh
  apply h
  refine ⟨Fin.cases a (fun _ => 1), ?_, ?_⟩
  · intro i
    cases i using Fin.cases
    · exact r.pocket.le ha
    · exact r.box.one_mem
  intro i
  cases i using Fin.cases
  · exact ⟨_,by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R _d0; have _d2 := Weave.ident _d1; have _d3 := Local.prime r; (fun h_1 ↦ h (Pocket.mk (Weave.m_swap _d1 R _d1 (Weave.m_prod _d1 R _d1 R _d0 R _d2 _d3.1.2 (Weave.m_swap R _d0 _d1 _d2))) (Weave.forward _d1 R h_1))) (Weave.m_prod' _d1 (Weave.s_one F) R _d0 R m _d2 (Weave.m_join _d0 (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d0) (Weave.memBackward x m hx) (Weave.memBackward y m hy)) (Weave.m_post R m R m _d3.2.1 (Weave.backward m R _d3.2.2))))),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R _d0; (fun h_1 ↦ h (Weave.memForward x _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d1 _d0 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d0 _d1 (Weave.m_pre (Weave.s_one F) _d0 _d1 R (Weave.backward (Weave.s_one F) R (Local.prime r).1.1) (Weave.ident _d1)))))),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d1 := Weave.s_mul R _d0; (fun h_1 ↦ h (Weave.memForward y _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.s_one F) _d1 _d0 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d0 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)))) (Weave.m_swap (Weave.s_one F) _d0 _d1 (Weave.m_pre (Weave.s_one F) _d0 _d1 R (Weave.backward (Weave.s_one F) R (Local.prime r).1.1) (Weave.ident _d1)))))),nh,fun j h => by omega⟩
  · refine ⟨m,r.pocket,hx,hy,?_,fun j h => ?_⟩
    · change (1 : F) ∉ m; focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ (fun h ↦ (Local.prime r).3 (Weave.forward (Weave.s_one F) m h)) (Weave.m_pre (Weave.s_one F) (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.backward (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co F)) (Weave.s_one F) atom_one)) (Classical.byContradiction fun h_1 ↦ h fun h ↦ h_1 (Weave.memBackward (Weave.co F) m h)))))
    · rw [show j = 0 by omega]; exact ha

lemma mul (a : Reach R x y n) (b : Reach R x z d)
    (r : Box R) (hy : y ∈ R) (hz : Stiff R x z) :
    Reach R x (y*z) (n+d) := by
  obtain ⟨f,hf,s⟩ := a
  obtain ⟨g,hg,t⟩ := b
  have hx := hz.fst; have hzr := hz.snd
  refine ⟨Fin.append (fun i => f i * z) g, Fin.addCases ?_ ?_, Fin.addCases ?_ ?_⟩
  · intro i; rw [Fin.append_left]; exact r.mul_mem (hf i) hzr
  · intro i; rw [Fin.append_right]; exact hg i
  · intro i
    rw [Fin.append_left]
    obtain ⟨I,p,hx',hy',hn,h⟩ := s i
    refine ⟨I * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) + R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)), by focus (rename_i _ri0; exact (let _d0 := Weave.s_mul I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_add _d0 _d1; have _d3 := Weave.m_join _d2; have _d4 := Weave.ident _d2; have _d5 := Weave.ident _d0; have _d6 := Weave.m_swap R I I p.1; have _d7 := Weave.ident _d1; Pocket.mk (Weave.m_swap _d2 R _d2 (_d3 R _d2 _d0 _d1 _d4 (Weave.m_post _d0 R _d2 _d0 (Weave.m_prod _d0 R _d0 I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I _d5 _d6 (Weave.m_swap I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d0 _d5)) (Weave.backward _d0 _d2 (Weave.addLeft _d0 _d1))) (Weave.m_post _d1 R _d2 _d1 (Weave.m_prod _d1 R _d1 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d7 r.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d1 _d7)) (Weave.backward _d1 _d2 (Weave.addRight _d0 _d1))))) (Weave.forward _d2 R (Weave.m_pre _d2 (Weave.s_one F) R I (_d3 (Weave.s_one F) I _d0 _d1 _d4 (Weave.m_prod' _d0 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I R _d5 (Weave.memBackward z R hzr) _d6) (Weave.m_prod' _d1 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R I _d7 (Weave.memBackward x I hx') p.1)) (Weave.backward I R p.2))))),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_add _d0 _d1; (fun h_1 ↦ h (Weave.memForward x _d2 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.s_one F) _d2 _d1 (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d1 R (Weave.backward (Weave.s_one F) R r.1) (Weave.ident _d1))) (Weave.backward _d1 _d2 (Weave.addRight _d0 _d1))))),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_add _d0 _d1; (fun h_1 ↦ h (Weave.memForward (Weave.times y z) _d2 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_one F) _d2 _d0 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul y z)) (Weave.memBackward y I hy') (Weave.m_swap I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d0 (Weave.ident _d0))) (Weave.backward _d0 _d2 (Weave.addLeft _d0 _d1))))), ?_,Fin.addCases ?_ ?_⟩
    · intro e
      obtain ⟨_,h1,u,h2,eq⟩ := Span.mem_add.mp e
      obtain ⟨w,hw,rfl⟩ := mem_mul_atom.mp h1
      have : f i - w ∈ R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) := hz.cancel (by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.minus (f i) w) R h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (f i) w)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (w)) (Weave.triangleX (Weave.minus (f i) w) w (f i) (Weave.minus_eq (f i) w)) (Weave.memBackward (f i) R (hf i)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (w)) (Weave.s_one F) R I (Weave.memBackward w I hw) (Weave.backward I R p.2)))))) (by
        rw [sub_mul, ← eq, add_sub_cancel_left]
        exact h2)
      focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h ↦ hn (Weave.memForward (f i) I h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (f i) w)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (w)) (Weave.triangleZ (Weave.minus (f i) w) w (f i) (Weave.minus_eq (f i) w)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (f i) w)) (Weave.s_one F) I _d0 (Weave.memBackward (Weave.minus (f i) w) _d0 this) (Weave.m_prod' _d0 (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R I (Weave.ident _d0) (Weave.memBackward x I hx') p.1)) (Weave.memBackward w I hw))))
    · intro j hj
      rw [Fin.append_left]; focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)); let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.s_add _d0 _d1; (fun h ↦ h_1 (Weave.memForward (Weave.times (f j) z) _d2 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (f j) z)) (Weave.s_one F) _d2 _d0 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (f j) z)) (Weave.s_one F) _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) I (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (f j) z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul (f j) z)) (Weave.memBackward (f j) I (h j hj)) (Weave.m_swap I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) _d0 (Weave.ident _d0))) (Weave.backward _d0 _d2 (Weave.addLeft _d0 _d1)))))
    · intro j hj; change n+j.val < i.val at hj; omega
  · intro i
    rw [Fin.append_right]
    obtain ⟨I,p,hx',hz',hn,h⟩ := t i
    refine ⟨I,p,hx',by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.times y z) I h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times y z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul y z)) (Weave.memBackward y R hy) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R I I (Weave.memBackward z I hz') (Weave.m_swap R I I p.1))))),hn,Fin.addCases ?_ ?_⟩
    · intro j _; rw [Fin.append_left]; focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.times (f j) z) I h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (f j) z)) (Weave.s_one F) I (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (f j) z)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z))) (atom_mul (f j) z)) (Weave.memBackward (f j) R (hf j)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) R I I (Weave.memBackward z I hz') (Weave.m_swap R I I p.1)))))
    · intro j hj; rw [Fin.append_right]; exact h j (Nat.lt_of_add_lt_add_left hj)

lemma pow (h : Reach R x y n) (r : Box R) (hy : Stiff R x y) (d : ℕ) :
    Reach R x (y ^ d) (d*n) := by
  induction d with
  | zero => rw [zero_mul]; exact zero
  | succ d ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h r (r.pow_mem hy.snd d) hy

lemma prod {α : Type*} (r : Box R) (s : Finset α)
    (f : α → F) (n : α → ℕ)
    (hf : ∀ i ∈ s, Stiff R x (f i))
    (hn : ∀ i ∈ s, Reach R x (f i) (n i)) :
    Reach R x (∏ i ∈ s, f i) (∑ i ∈ s, n i) := by
  classical
  suffices (∏ i ∈ s, f i) ∈ R ∧ Reach R x (∏ i ∈ s, f i) (∑ i ∈ s, n i) from this.2
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact ⟨r.one_mem,zero⟩
  | @insert i s hi ih =>
    obtain ⟨mem,h⟩ := ih (fun _ h => hf _ (Finset.mem_insert_of_mem h))
      (fun _ h => hn _ (Finset.mem_insert_of_mem h))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_comm, mul_comm]
    have k := hf i (Finset.mem_insert_self ..)
    exact ⟨r.mul_mem mem k.snd, h.mul (hn _ (Finset.mem_insert_self ..)) r mem k⟩

lemma slide (h : Reach R x y n) {G : Type*} [Group G] [MulSemiringAction G F]
    (g : G) (pos : ∀ ⦃a⦄, a ∈ R → g • a ∈ R) (neg : ∀ ⦃a⦄, a ∈ R → g⁻¹ • a ∈ R) :
    Reach R (g • x) (g • y) n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨fun i => g • f i, fun i => pos (hf i),fun i => ?_⟩
  obtain ⟨I,p,hx,hy,hn,h⟩ := s i
  refine ⟨Span.ofPred (fun a => g⁻¹ • a ∈ I) (by simp) (fun _ _ h k => by
    rw [smul_sub]; exact sub_mem h k), ?_, ?_⟩
  · refine ⟨Span.mul_le.mpr ?_, ?_⟩
    · simp only [Span.mem_ofPred, smul_mul']
      exact fun _ _ ha => p.over.mul_mem (neg ha)
    · intro a ha
      rw [Span.mem_ofPred] at ha
      simpa using pos (p.le ha)
  · simpa only [Span.mem_ofPred, inv_smul_smul] using And.intro hx (And.intro hy (And.intro hn h))

end Reach


def Shut (R m : Span F) : Prop :=
  ∀ ⦃I⦄, Pocket R I → ∀ ⦃a : F⦄, (∀ n : ℕ, a ∈ I + R * m ^ n) → a ∈ I

variable {G : Type*} [Group G] [MulSemiringAction G F] {H : Subgroup G}

lemma Quiet.div (hx : Quiet H x) (hy : Quiet H y) : Quiet H (x/y) := by
  intro g hg
  change MulSemiringAction.toRingHom G F g (x/y) = _
  rw [map_div₀]
  exact congrArg₂ _ (hx hg) (hy hg)





lemma Reach.bound [CharZero F] (h : Reach R x y n)
    (r : Local R m) (closed : Shut R m)
    (hx : x ∈ m) (hy : y ∈ m) (nx : x ≠ 0) (stiff : Stiff R x y)
    (stays : Stays H R)
    (fixed : Quiet H x)
    (gen : hush H m ≤ hush H R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))))
    {t} (tab : Tab H R t) :
    n ≤ t.card := by
  obtain ⟨f,hf,step⟩ := h
  let S := hush H R
  have le : S ≤ R := fun _ ha => (mem_hush.mp ha).1
  have split {a} (ha : a ∈ S) (am : a ∈ m) : a ∈ S * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) :=
    gen (mem_hush.mpr ⟨am,(mem_hush.mp ha).2⟩)
  let I := R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x))
  have pI : Pocket R I := by focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); have _d1 := Weave.ident _d0; have _d2 := Local.prime r; (fun h_1 ↦ h (Pocket.mk (Weave.m_swap _d0 R _d0 (Weave.m_prod _d0 R _d0 R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d1 _d2.1.2 (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 _d1))) (Weave.forward _d0 R h_1))) (Weave.m_pre _d0 (Weave.s_one F) R m (Weave.m_prod' _d0 (Weave.s_one F) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R m _d1 (Weave.memBackward x m hx) _d2.2.1) (Weave.backward m R _d2.2.2))))
  have approx (k : ℕ) (c : Fin n → F) (hc : ∀ i, c i ∈ S)
      (rel : ∑ i, c i * f i ∈ I) : ∀ i, c i ∈ I + R * m ^ k := by
    induction k generalizing c with
    | zero =>
      intro i; rw [pow_zero, mul_one]; focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_add _d0 R; (fun h_1 ↦ h (Weave.memForward (c i) _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (Weave.s_one F) _d1 (hush H R) (Weave.memBackward (c i) (hush H R) (hc i)) (Weave.m_pre (hush H R) (Weave.s_one F) _d1 R (Weave.backward (hush H R) R le) (Weave.backward R _d1 (Weave.addRight _d0 R))))))
    | succ k ih =>
      have cm (i : Fin n) : c i ∈ m := by
        induction i using WellFoundedGT.induction with
        | ind i ind =>
          obtain ⟨J,p,hx',hy',hn,u⟩ := step i
          have : (∑ j ∈ Finset.univ.erase i, c j * f j) ∈ J := by
            refine sum_mem fun j hj => ?_
            rcases (Finset.mem_erase.mp hj).1.lt_or_gt with h|h
            · focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times (c j) (f j); (fun h ↦ h_1 (Weave.memForward _d0 J h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j))) (atom_mul (c j) (f j))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c j)) (Weave.s_one F) R (hush H R) (Weave.memBackward (c j) (hush H R) (hc j)) (Weave.backward (hush H R) R le)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) R J J (Weave.memBackward (f j) J (u j h)) (Weave.m_swap R J J p.1)))))
            · focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times (c j) (f j); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); let _d2 := Weave.s_mul (hush H R) _d1; (fun h ↦ h_1 (Weave.memForward _d0 J h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j))) (atom_mul (c j) (f j))) (Weave.memBackward (c j) _d2 (split (hc j) (ind j h))) (Weave.m_swap _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) J (Weave.m_pre _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) J J (Weave.m_prod' _d2 (Weave.s_one F) J _d1 (hush H R) J (Weave.ident _d2) (Weave.m_join _d1 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.ident _d1) (Weave.memBackward x J hx') (Weave.memBackward y J hy')) (Weave.m_pre (hush H R) J J R (Weave.backward (hush H R) R le) p.1)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) J J (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f j)) J J R (Weave.memBackward (f j) R (hf j)) p.1)))))))
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at rel
          focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)); let _d1 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (c i))); have _d2 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (Weave.s_one F); let _d3 := Weave.times (c i) (f i); let _d4 := Weave.plus _d3 (∑ x ∈ Finset.univ.erase i, c x * f x); let _d5 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h ↦ hn (Weave.memForward (f i) J h)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) J (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) J _d1 (Weave.backward (Weave.s_one F) _d1 (Weave.inv_ge (c i) fun h_1 ↦ (fun h_2 ↦ (fun h_3 ↦ h (Weave.memForward (c i) m h_3)) (_d2 m (Weave.s_zero F) h_2 (Weave.m_zero (Weave.s_one F) m))) (Weave.memBackward (c i) (Weave.s_zero F) ((Weave.van_iff (c i)).mpr h_1)))) (Weave.m_prod _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (c i))) J (Weave.ident _d1) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (_d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i))) (atom_mul (c i) (f i))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∑ x ∈ Finset.univ.erase i, c x * f x)) (Weave.triangleX _d3 (∑ x ∈ Finset.univ.erase i, c x * f x) _d4 (Weave.plus_eq _d3 (∑ x ∈ Finset.univ.erase i, c x * f x))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d4)) (Weave.s_one F) J _d5 (Weave.memBackward _d4 _d5 rel) (Weave.m_prod' _d5 (Weave.s_one F) J (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R J (Weave.ident _d5) (Weave.memBackward x J hx') p.1)) (Weave.memBackward (∑ x ∈ Finset.univ.erase i, c x * f x) J this))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (c i))) J J R (Weave.memBackward (Weave.inv (c i)) R (Weave.local_inv R m (c i) r (Weave.memForward (c i) R (_d2 R (hush H R) (Weave.memBackward (c i) (hush H R) (hc i)) (Weave.backward (hush H R) R le))) fun h_1 ↦ (fun h_2 ↦ h (Weave.memForward (c i) m h_2)) (Weave.memBackward (c i) m h_1))) p.1))))))
      have step' (i : Fin n) : ∃ d ∈ S, c i - d * y ∈ I := by
        have h := split (hc i) (cm i)
        rw [mul_add] at h
        obtain ⟨a,ha,_,hb,e⟩ := Span.mem_add.mp h
        obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp hb
        exact ⟨d,hd,by rw [← e, add_sub_cancel_right]; focus (rename_i _ri0 _ri1 _ri2 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_mul (hush H R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward a _d0 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one F) _d0 _d1 (Weave.memBackward a _d1 ha) (Weave.m_prod _d1 (Weave.s_one F) _d0 (hush H R) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R (Weave.ident _d1) (Weave.backward (hush H R) R le) (Weave.m_swap R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 (Weave.ident _d0))))))⟩
      choose d hd e using step'
      have h : (∑ i, d i * f i) ∈ I := by
        refine stiff.cancel (sum_mem fun i _ => r.box.mul_mem (le (hd i)) (hf i)) ?_
        have : ∑ i, c i * f i - (∑ i, d i * f i) * y ∈ I := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine sum_mem fun i _ => ?_
          rw [mul_right_comm (d i), ← sub_mul]
          focus (rename_i _ri0 _ _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (c i) (Weave.times (d i) y); let _d1 := Weave.times _d0 (f i); let _d2 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward _d1 _d2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one F) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) _d2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i))) (atom_mul _d0 (f i))) (Weave.memBackward _d0 _d2 (e i)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f i)) _d2 _d2 R (Weave.memBackward (f i) R (hf i)) pI.1))))
        focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times (∑ i, d i * f i) y; let _d1 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.minus (∑ i, c i * f i) _d0; (fun h_1 ↦ h (Weave.memForward _d0 _d1 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one F) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∑ i, c i * f i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.triangleY _d2 _d0 (∑ i, c i * f i) (Weave.minus_eq (∑ i, c i * f i) _d0)) (Weave.memBackward (∑ i, c i * f i) _d1 rel) (Weave.memBackward _d2 _d1 this))))
      intro i
      focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_add _d0; let _d2 := Weave.s_pow m (k.add 1); let _d3 := Weave.s_mul R _d2; let _d4 := _d1 _d3; let _d5 := Weave.minus (c i) (Weave.times (d i) y); have _d6 := Weave.backward _d0 _d4 (Weave.addLeft _d0 _d3); let _d7 := Weave.s_mul R (Weave.s_pow m k); let _d8 := _d1 _d7; have _d9 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)); have _d10 := Weave.m_pre (Weave.s_pow m 1); (fun h ↦ h_1 (Weave.memForward (c i) _d4 h)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (Weave.s_one F) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (d i) y)) (Weave.triangleZ _d5 (Weave.times (d i) y) (c i) (Weave.minus_eq (c i) (Weave.times (d i) y))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d5)) (Weave.s_one F) _d4 _d0 (Weave.memBackward _d5 _d0 (e i)) _d6) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (d i) y)) (Weave.s_one F) _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) _d8 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times (d i) y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (d i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) (atom_mul (d i) y)) (Weave.memBackward (d i) _d8 (ih d hd h i)) (_d9 _d8 _d4 (Weave.s_pow m 1) (_d9 (Weave.s_one F) (Weave.s_pow m 1) m (Weave.memBackward y m hy) (Weave.backward m (Weave.s_pow m 1) (Weave.eqR (Weave.s_pow m 1) m (Weave.powOneEx m)))) (Weave.m_swap _d8 (Weave.s_pow m 1) _d4 (Weave.m_join _d8 (Weave.s_pow m 1) _d4 _d0 _d7 (Weave.ident _d8) (Weave.m_swap (Weave.s_pow m 1) _d0 _d4 (_d10 _d0 _d4 R (_d10 (Weave.s_one F) R m (Weave.backward (Weave.s_pow m 1) m (Weave.eqL (Weave.s_pow m 1) m (Weave.powOneEx m))) (Weave.backward m R (Local.prime r).2.2)) (Weave.m_post R _d0 _d4 _d0 pI.1 _d6))) (Weave.m_post _d7 (Weave.s_pow m 1) _d4 _d3 (Weave.m_prod' _d7 (Weave.s_pow m 1) _d3 (Weave.s_pow m k) R _d2 (Weave.ident _d7) (Weave.eqR _d2 (Weave.s_mul (Weave.s_pow m k) (Weave.s_pow m 1)) (Weave.powAdd m k 1)) (Weave.ident _d3)) (Weave.backward _d3 _d4 (Weave.addRight _d0 _d3))))))))))
  have exactRel (k : ℕ) (c : Fin n → F) (hc : ∀ i, c i ∈ S)
      (rel : ∑ i, c i * f i = 0) : ∀ i, c i ∈ R * m ^ k := by
    induction k generalizing c with
    | zero =>
      rw [pow_zero,mul_one]; exact fun i => le (hc i)
    | succ k ih =>
      have hd (i) : c i / x ∈ S := by
        have : c i ∈ I := closed pI fun k => approx k c hc (rel ▸ zero_mem I) i
        exact mem_hush.mpr ⟨by focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d1 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); (fun h_1 ↦ h (Weave.memForward (Weave.slash (c i) x) R h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash (c i) x)) (Weave.s_one F) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) _d0 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash (c i) x)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (Weave.slash_atom (c i) x)) (Weave.memBackward (c i) _d0 this) (Weave.m_swap _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) R (Weave.m_prod' _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) R _d1 (Weave.ident _d0) (Weave.ident _d1) (Weave.m_swap _d1 R R (Weave.m_pre _d1 R R (Weave.s_one F) (Weave.backward _d1 (Weave.s_one F) (Weave.inv_le x)) (Weave.m_swap R (Weave.s_one F) R (Weave.m_refl R))))))))), (mem_hush.mp (hc i)).2.div fixed⟩
      have eq : ∑ i, c i / x * f i = 0 := by
        simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
        rw [rel, zero_mul]
      intro i
      focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_pow m (k.add 1); let _d1 := Weave.s_mul R _d0; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)); let _d3 := Weave.s_mul R (Weave.s_pow m k); have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); (fun h_1 ↦ h (Weave.memForward (c i) _d1 h_1)) (Weave.m_swap (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) _d1 (Weave.m_pre (Weave.s_one F) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) _d1 _d2 (Weave.backward (Weave.s_one F) _d2 (Weave.inv_ge x fun h ↦ (fun h ↦ nx ((Weave.van_iff x).mp (Weave.memForward x (Weave.s_zero F) h))) (Weave.memBackward x (Weave.s_zero F) ((Weave.van_iff x).mpr h)))) (Weave.m_prod' _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d3 (Weave.ident _d2) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) _d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash (c i) x)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash (c i) x)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash (c i) x)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (c i)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv x))) (Weave.slash_atom (c i) x))) (Weave.memBackward (Weave.slash (c i) x) _d3 (ih (fun i ↦ c i / x) hd eq i))) (_d4 _d3 _d1 (Weave.s_pow m 1) (_d4 (Weave.s_one F) (Weave.s_pow m 1) m (Weave.memBackward x m hx) (Weave.backward m (Weave.s_pow m 1) (Weave.eqR (Weave.s_pow m 1) m (Weave.powOneEx m)))) (Weave.m_swap _d3 (Weave.s_pow m 1) _d1 (Weave.m_prod' _d3 (Weave.s_pow m 1) _d1 (Weave.s_pow m k) R _d0 (Weave.ident _d3) (Weave.eqR _d0 (Weave.s_mul (Weave.s_pow m k) (Weave.s_pow m 1)) (Weave.powAdd m k 1)) (Weave.ident _d1)))))))))
  by_contra! bad
  obtain ⟨c,hc,⟨i,hn⟩,rel⟩ := tab.dependent stays r.box bad f hf
  exact hn (Span.mem_zero.mp (closed (by focus (rename_i _ri0 _ _ _; exact (Pocket.mk (Weave.m_swap (Weave.s_zero F) R (Weave.s_zero F) (Weave.m_zero R (Weave.s_zero F))) (Weave.forward (Weave.s_zero F) R (Weave.m_zero (Weave.s_one F) R))))) fun k => by
    rw [zero_add]; exact exactRel k c hc rel i))

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Mic -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]

def cutBall (K : Span F) (v : AbsoluteValue F ℝ) : Set F :=
  {x | x ∈ K ∧ v x ≤ 1}


structure Cuts (S : Set (AbsoluteValue F ℝ)) (K R : Span F) : Prop where
  safe : Safe K
  field : frac R = K
  mem {x : F} : x ∈ R ↔ x ∈ K ∧ ∀ v ∈ S, v x ≤ 1
  ultra : ∀ v ∈ S, IsNonarchimedean v
  finite : ∀ x ∈ K, (cutBall K '' {v | v ∈ S ∧ 1 < v x}).Finite


structure Sheet (S : Set (AbsoluteValue F ℝ)) (K R m : Span F) : Prop where
  cuts : Cuts S K R
  noeth : Noeth R R
  point : Local R m
  below : ∀ v ∈ S, ∃ x ∈ m, v x = 1


structure CutRoot (S : Set (AbsoluteValue F ℝ)) (K : Span F) (n : ℕ) (f : F) : Prop where
  ne : f ≠ 0
  mem : f ∈ K
  root : ∀ v ∈ S, ∃ x ∈ K, v (f * x ^ n) = 1

def Cartier (K R : Span F) (n : ℕ) (f : F) : Prop :=
  ∃ x ∈ K, UnitAt R (f * x ^ n)


structure Spoke (R m : Span F) (r : ℕ) (η : F) : Prop where
  unit : UnitAt R η
  pow : η ^ r - 1 ∈ m
  lower : ∀ i : ℕ, 0 < i → i < r → η ^ i - 1 ∉ m

def knot (R : Span F) (x y z : F) (d : ℕ) : Span F :=
  R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z ^ d)))


structure Petal (R m : Span F) (x y z : F) (d r : ℕ) : Prop where
  dp : 0 < d
  big : 1 < r
  tame : (r : F) ∉ m
  ne : m ≠ 0
  gen : m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)))
  relation : ∃ a b, UnitAt R a ∧ UnitAt R b ∧
    y ^ r - a * x ^ r - b * z ^ (d * r) ∈ m * knot R x y z d ^ r
  split : ∀ a ∈ R, ∀ k : ℕ, 0 < k → ∃ b ∈ R, a - b ^ k ∈ m


structure Spin (R m : Span F) (x y z : F) (d : ℕ) (σ : F ≃+* F) (ξ η : F) : Prop where
  unit : UnitAt R ξ
  inertia : ∀ a ∈ R, σ a - a ∈ m
  onX : σ x - ξ ^ d * x ∈ m * knot R x y z d
  onY : σ y - η * ξ ^ d * y ∈ m * knot R x y z d
  onZ : σ z - ξ * z ∈ m ^ 2

class MicAPI (F : Type*) [Field F] : Prop where
  regular {S K R m} {x y : F} {n f} :
    Sheet S K R m → m = R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y))) →
    0 < n → CutRoot S K n f → Cartier K R n f
  scalar {S K R m} {x y z : F} {d r σ ξ} {n : ℕ} {f} :
    Sheet S K R m → Petal R m x y z d r → Spin R m x y z d σ ξ 1 →
    (∃ η, Spoke R m r η) → (n : F) ∉ m →
    CutRoot S K n f → CutRoot S K n (σ f) →
    Cartier K R n (σ f / f)
  norm {S K R m} {x y z : F} {d r σ ξ η} {n : ℕ} {f} :
    Sheet S K R m → Petal R m x y z d r → Spin R m x y z d σ ξ η →
    Spoke R m r η → (n : F) ∉ m →
    (∀ i : ℕ, CutRoot S K n ((σ ^ i) f)) →
    Cartier K R n (∏ i ∈ Finset.range r, (σ ^ i) f)

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

