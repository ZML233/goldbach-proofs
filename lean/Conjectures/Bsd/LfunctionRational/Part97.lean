import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Norm -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma cocompact [ProperSpace L]
    {P : Subgroup Lˣ} (hp : (P : Set Lˣ) ∈ 𝓝 1)
    (x : Lˣ) (mem : x ∈ P) (hx : 1 < ‖x.val‖) :
    P.index ≠ 0 := by
  let a := ‖x.val‖
  let T := Metric.closedBall (0 : L) a \ Metric.ball 0 1
  let S := Units.val ⁻¹' T
  have c : IsCompact S := by
    rw [Units.isOpenEmbedding_val.isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset ?_]
    · exact (isCompact_closedBall _ _).diff Metric.isOpen_ball
    · exact fun y hy ↦ ⟨Units.mk0 y (by rintro rfl; exact hy.2 (by simp)), rfl⟩
  have u : Set.univ = QuotientGroup.mk' P '' S := by
    refine Set.Subset.antisymm (fun q _ ↦ ?_) (Set.subset_univ _)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P q
    obtain ⟨n, l, r⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) hx
    refine ⟨y/x^n, ?_, ?_⟩
    · simp only [S, T, Set.mem_preimage, Set.mem_sdiff, Metric.mem_closedBall,
        Metric.mem_ball, dist_zero_right, not_lt, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
      have ha : 0 < a := zero_lt_one.trans hx
      rw [add_comm, zpow_add₀ ha.ne', zpow_one] at r
      exact ⟨(div_le_iff₀ (zpow_pos ha n)).mpr r.le, (one_le_div (zpow_pos ha n)).mpr l⟩
    · rw [map_div, map_zpow,
        show QuotientGroup.mk' P x = 1 from (QuotientGroup.eq_one_iff x).mpr mem, one_zpow, div_one]

  have : CompactSpace (Lˣ ⧸ P) := ⟨u.symm ▸ c.image QuotientGroup.continuous_mk⟩
  have : DiscreteTopology (Lˣ ⧸ P) :=
    QuotientGroup.discreteTopology_iff.mpr (P.isOpen_of_mem_nhds hp)
  have : Finite (Lˣ ⧸ P) := finite_of_compact_of_discrete
  rw [P.index_eq_card]
  exact Nat.card_pos.ne'

open Additive

lemma cyclic [CharZero K] [CompleteSpace K]
    [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (hr : 0 < (NormedSpace.expSeries K L).radius)
    (σ : Gal(L/K)) (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let i := Units.map (algebraMap K L).toMonoidHom
  have hi : Function.Injective i := fun _ _ e ↦
    Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  let N := i.comp (Units.map (Algebra.norm K (S := L)))
  let D := MonoidHom.id _ / Units.map (σ : L →* L)
  have kerD : D.ker = i.range := by
    ext y
    change y / (σ • y) = 1 ↔ ∃ x, i x = y
    rw [div_eq_one, eq_comm]
    constructor
    · intro e
      obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y.val).mpr (fun g ↦
        congrArg Units.val (smul_eq_self_of_mem_zpowers (gen g) e))
      exact ⟨Units.mk0 x (fun h ↦ y.ne_zero (by rw [← hx, h, map_zero])), Units.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Units.ext (σ.commutes x)

  have valD (v : Lˣ) : (D v).val = v.val / σ v.val :=
    Units.val_div_eq_div_val v (σ • v)
  have exactN : N.ker = D.range := by
    ext y
    rw [N.mem_ker, MonoidHom.comp_apply, map_eq_one_iff _ hi]
    constructor
    · intro e
      have : IsCyclic Gal(L/K) := isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨σ, eq_top_iff.mpr (fun x _ ↦ gen x)⟩
      obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one gen
        (show Algebra.norm K y.val = 1 from congrArg Units.val e)
      exact ⟨v, Units.ext ((valD v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      change Units.map (Algebra.norm K) (v / (σ • v)) = 1
      rw [map_div, div_eq_one]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ _).symm

  rw [← Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_map_map_of_injective _ _ hi,
    ← MonoidHom.range_comp, ← MonoidHom.range_eq_map, ← kerD]

  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm K
  let v : Kˣ := Units.mk0 u (norm_pos_iff.mp (zero_lt_one.trans hu))
  let x := i v
  have hx : D x = 1 := D.mem_ker.mp (kerD.symm ▸ ⟨_, rfl⟩)
  have hxN : N x = x ^ Module.finrank K L := by
    change i (Units.map (Algebra.norm K) x) = i v ^ _
    rw [← map_pow]
    exact congrArg _ (Units.ext (Algebra.norm_algebraMap ..))
  have hx' : 1 < ‖x.val‖ := by
    change 1 < ‖algebraMap K L u‖
    simpa using hu
  have T : {x : L | ‖x‖ = 1} ∈ 𝓝 1 := by
    filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : ‖z + -1‖ < max ‖z‖ ‖(-1 : L)‖ := lt_max_of_lt_right (by simpa [← sub_eq_add_neg])
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max e
  obtain ⟨A, r, inj, n, small, sync⟩ := orbit hr T
  let U : Subgroup Lˣ := r.range.toSubgroup
  refine norm_index D N exactN ?_ _ Module.finrank_pos.ne' x hx hxN U ?_ ?_ ?_
  · rw [kerD]; exact fun _ ⟨_, e⟩ ↦ ⟨_, e⟩
  · refine dry_regular gen (fun a => toMul (r a))
      (toMul.injective.comp inj) (by simp) (fun _ ↦ .rfl) ?_ ?_
    · intro a
      rw [map_sub, toMul_sub, sync]
      rfl
    · intro a
      have e : N (toMul (r a)) = ∏ g : Gal(L/K), g • toMul (r a) := by
        apply Units.ext
        change _ = Units.coeHom L _
        rw [map_prod]
        exact Algebra.norm_eq_prod_automorphisms K _
      rw [e, map_sum, toMul_sum]
      simp_rw [sync]
  · intro j hj
    obtain ⟨a, h⟩ := hj
    have eq : ‖x.val‖ ^ j = 1 := by
      rw [← norm_zpow, ← Units.val_zpow_eq_zpow_val]
      rw [← show toMul (r a) = x ^ j from h]
      exact small a
    rw [← zpow_zero ‖x.val‖] at eq
    exact (zpow_right_strictMono₀ hx').injective eq
  · apply cocompact _ x _ hx'
    · exact mem_of_superset n (show U ≤ _ from le_sup_left)
    · exact (show Subgroup.zpowers x ≤ _ from le_sup_right) (Subgroup.mem_zpowers x)
end OAI.NumberTheory.RankCircuits.LT.CFT.Local
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Apply -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open NormedSpace FormalMultilinearSeries

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]

variable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

include hp in
lemma radius [NormedAlgebra K L] : 0 < (expSeries K L).radius := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpos : 0 < (p : ℝ) := zero_lt_one.trans hp'
  let r : NNReal := ⟨(p : ℝ)⁻¹, by positivity⟩
  have hr : 0 < (r : ENNReal) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (inv_pos.mpr hpos))
  refine hr.trans_le (le_radius_of_bound _ 1 (fun n ↦ ?_))
  change ‖ofScalars L (fun n => (n.factorial : K)⁻¹) n‖ * ((p : ℝ)⁻¹)^n ≤ _
  rw [ofScalars_norm, norm_inv, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv, inv_pow,
    ← div_eq_mul_inv, div_le_one (by positivity)]
  exact pow_le_pow_right₀ hp'.le (padicValNat_factorial_le p n)

lemma index_of_cycle
    [NormedAlgebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [CharZero K] [CompleteSpace K]
    [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (i : K →+* L) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hip : ∀ x, i (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] L x)
    (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    (d : ℕ) (inj : Function.Injective (fun j : Fin d ↦ σ ^ j.val))
    (dim : Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] K * d)
    (N : L →* K) (norm : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    (Units.map N).range.index = d := by
  let := i.toAlgebra
  let : NormedAlgebra K L := ⟨fun x y => by
    change ‖i x * y‖ ≤ _
    rw [norm_mul, hi]⟩
  have : IsScalarTower ℚ_[p] K L := .of_algebraMap_eq (fun x ↦ (hip x).symm)
  have : Module.Finite K L := .of_restrictScalars_finite ℚ_[p] K L
  have e : Module.finrank K L = d :=
    mul_left_cancel₀ Module.finrank_pos.ne' ((Module.finrank_mul_finrank ℚ_[p] K L).trans dim)
  let g : Gal(L/K) := {σ with commutes' := hσ}
  have pow (j : ℕ) (x : L) : (g ^ j) x = (σ ^ j) x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ']; exact congrArg g ih

  have j : Function.Injective (fun j : Fin d ↦ g ^ j.val) := by
    intro j k h
    refine inj (RingEquiv.ext fun x => ?_)
    exact (pow _ _).symm.trans ((DFunLike.congr_fun h x).trans (pow _ _))
  have equal : Fintype.card Gal(L/K) = Module.finrank K L := by
    apply Nat.le_antisymm AlgEquiv.card_le
    rw [e, ← Fintype.card_fin d]
    exact Fintype.card_le_of_injective _ j
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank _ _
    ((Fintype.card_eq_nat_card).symm.trans equal)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j, by rw [equal, Fintype.card_fin, e]⟩
  have norm_eq : N = Algebra.norm K := by
    refine DFunLike.ext _ _ fun x => i.injective ?_
    rw [norm, show i = algebraMap K L from rfl,
      Algebra.norm_eq_prod_automorphisms]
    exact Fintype.prod_bijective _ bij _ _ (fun j ↦ (pow _ x).symm)
  rw [norm_eq]
  refine (cyclic (radius p) g ?_).trans e
  intro h
  obtain ⟨j, rfl⟩ := bij.surjective h
  exact pow_mem (Subgroup.mem_zpowers _) _
end OAI.NumberTheory.RankCircuits.LT.CFT.Local
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Flight -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

namespace Local

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v)

lemma index : (t.NSpotU h).range.index = t.stretch v := by
  by_cases hs : t.Split v
  · rw [Flight.stretch, ite_eq_left hs, Subgroup.index_eq_one, MonoidHom.range_eq_top]
    exact fun x ↦ ⟨Spot.mapU _ h x, Units.ext (by
      simpa [Flight.stretch, hs] using t.NSpot_map h x)⟩
  rw [Flight.stretch, ite_eq_right hs]
  refine index_of_cycle p (Spot.map _ h) (Spot.map_norm _ h) (Spot.map_algebraMap _ h)
    (t.localσ h hs) (fun x => by rw [t.localσ_apply, t.localJob_i]) t.d ?_ ?_ (t.NSpot h) ?_
  · intro j k e
    exact Fin.ext (by simpa [t.localσ_order, Nat.mod_eq_of_lt]
      using pow_inj_mod.mp e)
  · rw [w.finrank, v.finrank, t.deg h, Flight.stretch, ite_eq_right hs]
  · intro x
    have hp (j : ℕ) : (t.localσ h hs ^ j) x = (t.localJob h hs)^[j] x := by
      induction j with
      | zero => rw [pow_zero]; rfl
      | succ j ih => rw [Function.iterate_succ_apply', ← ih, pow_succ', ← t.localσ_apply]; rfl
    rw [t.nonsplit_norm h hs, Finset.prod_range]
    simp_rw [hp]

lemma units_norm
    (disc : ∀ y : w.Fˣ, ∃ j : ℤ, ‖(y : w.F)‖ = (p.val : ℝ)⁻¹ ^ j)
    (x : v.F) (hx : ‖x‖ = 1) :
    ∃ y : w.F, t.NSpot h y = x ∧ ‖y‖ = 1 := by
  let H := (t.NSpotU h).range
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have ob (x : v.Fˣ) (m : ℤ) (e : ‖(x : v.F)‖ = (p.val : ℝ)⁻¹ ^ m)
      (hx : x ∈ H) : (t.stretch v : ℤ) ∣ m := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨j, ej⟩ := disc y
    change ‖t.NSpot h y‖ = _ at e
    rw [t.norm_NSpot, ej] at e
    refine ⟨j, (zpow_right_strictAnti₀ (by positivity) (inv_lt_one_of_one_lt₀ hp)).injective ?_⟩
    rw [mul_comm, zpow_mul, zpow_natCast, e]
  have val (j : ℤ) : ‖((v.pi ^ j : v.Fˣ) : v.F)‖ = (p.val : ℝ)⁻¹ ^ j := by
    rw [Units.val_zpow_eq_zpow_val, Spot.coe_pi, norm_zpow, ← map_natCast (algebraMap ℚ_[p] v.F),
      norm_algebraMap', Padic.norm_p]
  have yes {j : ℤ} (h : (t.stretch v : ℤ) ∣ j) : v.pi ^ j ∈ H := by
    obtain ⟨i, rfl⟩ := h
    rw [zpow_mul, zpow_natCast]
    exact H.zpow_mem ⟨_, t.NSpotU_pi ‹_›⟩ _
  have sd : t.stretch v ≠ 0 := by
    unfold Flight.stretch
    split
    · exact one_ne_zero
    · exact t.prime.ne_zero
  have top : H ⊔ Subgroup.zpowers v.pi = ⊤ := by
    rw [← Subgroup.index_eq_one]
    apply mul_left_cancel₀ sd
    rw [mul_one]
    nth_rw 1 [← span_relIndex H v.pi (t.stretch v) (fun j ↦ ⟨ob _ j (val j), yes⟩)]
    rw [← Subgroup.relIndex_sup_left, Subgroup.relIndex_mul_index le_sup_left]
    exact index t h
  let a : v.Fˣ := Units.mk0 x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
  have aH : a ∈ H := by
    have m : a ∈ H ⊔ Subgroup.zpowers v.pi := top ▸ trivial
    obtain ⟨u, hu, _, ⟨j, rfl⟩, e⟩ := Subgroup.mem_sup.mp m
    rw [← e]
    refine H.mul_mem hu (yes (ob u⁻¹ j ?_ (H.inv_mem hu)))
    have : ‖(a : v.F)‖ = 1 := hx
    rw [← mul_one ‖_‖, ← this, ← norm_mul, ← Units.val_mul, ← e, inv_mul_cancel_left, val]
  obtain ⟨y, ey⟩ := aH
  have e : t.NSpot h y = x := Units.ext_iff.mp ey
  refine ⟨_, e, (pow_left_inj₀ (norm_nonneg _) zero_le_one sd).mp ?_⟩
  rw [← t.norm_NSpot h, e, hx, one_pow]
end Local
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Seam -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

class Post : Prop where
  index {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
      (h : w.under t.i = v) :
    (t.NSpotU h).range.index = t.stretch v
  unit {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
      (h : w.under t.i = v) (good : Good L p)
      (x : v.F) (hx : ‖x‖ = 1) :
    ∃ y : w.F, t.NSpot h y = x ∧ ‖y‖ = 1

class Global : Prop where
  isOpenMap {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) : IsOpenMap t.NAU

  hasse {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) (x : K)
      (h : ∀ r, ∃ y, t.NB r y = B.diag r x) :
    ∃ y, t.N y = x

  normCharacter {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) :
    ∃ χ : (Ade K)ˣ →* ℂ,
      Continuous χ ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      (∀ y, χ (t.NAU y) = 1) ∧
      (∀ x, χ x ^ t.d = 1) ∧
      ∃ x, χ x ≠ 1

  hasseIdele {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]
      (t : Flight K L) (x : Kˣ)
      (h : ∃ y, t.NAU y = Ade.diagU x) :
    ∃ y, t.NU y = x

  trivial {K : Type} [Field K] [NumberField K]
      (χ : (Ade K)ˣ →* ℂ)
      (cont : Continuous χ) (fin : (Set.range χ).Finite)
      (prin : ∀ a, χ (Ade.diagU a) = 1)
      (u : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), χ v.P = 1)
      (x) :
    χ x = 1

  dirichlet {K : Type} [Field K] [NumberField K]
      (tc : AllComplex K)
      (x : (Ade K)ˣ)
      (U : Set (Ade K)ˣ) (hU : U ∈ 𝓝 1) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u

  artin {K : Type} [Field K] [NumberField K]
      (tc : AllComplex K) (a : Emb K)
      (χ : MulAction.stabilizer GQ a →* ℂ)
      (cont : Continuous χ) (fin : (Set.range χ).Finite) :
    ∃ θ : (Ade K)ˣ →* ℂ,
      Continuous θ ∧ (Set.range θ).Finite ∧
      (∀ y, θ (Ade.diagU y) = 1) ∧
      ∀ᶠ p in cofinite, ∀ g : GQ,
        let v := Spot.of (some p) (g • a)
        ∃ h, θ v.P = χ ⟨g⁻¹ * loc p (frob p) ^ v.deg * g, h⟩

  tri {L : Type} [Field L] [NumberField L]
      (t : Flight ℚ L) (d : t.d = 2)
      (hs : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
        t.Split v ↔ p.val % 3 = 1)
      (χ : (Ade ℚ)ˣ →* ℂ) (cont : Continuous χ)
      (prin : ∀ a, χ (Ade.diagU a) = 1)
      (norm : ∀ y, χ (t.NAU y) = 1)
      (nontriv : ∃ x, χ x ≠ 1) :
    χ (Ade.postU none (-1)) = -1 ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      χ v.P = if t.Split v then 1 else -1
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Done -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

theorem donePost : Post where
  index := Local.index
  unit t _ _ _ h good := Local.units_norm t h (fun y => by
    simpa only [Spot.norm_p] using good.norm_zpow _ y.ne_zero)
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Box -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

lemma row_open (r) : IsOpenMap (t.NBU r) := by
  have pow : map (· ^ t.d) (𝓝 (1 : B K r)) = 𝓝 1 := by
    have f := (hasStrictFDerivAt_pow (𝕜:=Ground r) t.d (x:= (1 : B K r)))
    rw [f.map_nhds_eq_of_surj,one_pow]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(t.d : Ground r)⁻¹ • y,?_⟩
    change (_ • ContinuousLinearMap.id (Ground r) (B K r)) _ = _
    have nz : (t.d : Ground r) ≠ 0 := by exact_mod_cast t.prime.ne_zero
    simpa [nsmul_eq_mul, Algebra.smul_def,smul_eq_mul] using smul_inv_smul₀ nz y
  have equ : map (t.NBU r) (map (B.mapU r t.i) (𝓝 1)) = 𝓝 1 := by
    apply map_injective Units.val_injective
    rw [map_map, map_map,
      show (Units.val ∘ t.NBU r) ∘ B.mapU r t.i = (· ^ t.d) ∘ Units.val from
        funext (fun x => t.NB_i x.val), ← map_map,
      Units.isOpenEmbedding_val.map_nhds_eq, Units.val_one, pow]
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr (equ.ge.trans (map_mono ?_))
  simpa only [map_one,Tendsto] using (B.continuous_mapU r t.i).tendsto 1

lemma row_unit : ∀ᶠ r in cofinite,
    B.intU K r ≤ (B.intU L r).map (t.NBU r) := by
  have := donePost
  refine cofinite_row.mpr ((good_late L).mono fun p good x hx => ?_)
  have e : (∏ v : Spot K (some p), v.postU (v.readU x)) = x := by
    refine Units.ext (B.ext_spot fun v => ?_)
    change v.read ((Units.coeHom _) _) = _
    rw [map_prod,map_prod,Finset.prod_eq_single v]
    · exact v.read_post _
    · exact fun w _ h => Spot.read_post_of_ne h.symm _
    · simp
  rw [← e]
  refine Subgroup.prod_mem _ fun v _ => ?_
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  obtain ⟨y,a,b⟩ := Post.unit t h good _
    (Spot.intU_iff.mp (B.intU_iff.mp hx v))
  refine ⟨w.postU (Units.mk0 y (by intro e; simp [e] at b)), B.intU_iff.mpr (fun z =>
    Spot.intU_iff.mpr ?_), Units.ext ?_⟩
  · change ‖z.read (w.post y)‖ = 1
    by_cases e : z = w
    · subst z; rw [Spot.read_post,b]
    · rw [Spot.read_post_of_ne e,norm_one]
  · exact (B.normMap_post _ h y).trans (congrArg v.post a)

lemma lift_box (U : ∀ r, Set (B L r)ˣ)
    (h : ∀ᶠ r in cofinite, U r = B.intU L r)
    (x : (Ade K)ˣ) (hit : ∀ r, Ade.getU r x ∈ t.NBU r '' U r) :
    ∃ y, (∀ r, Ade.getU r y ∈ U r) ∧ t.NAU y = x := by
  choose y o e using hit
  obtain ⟨z,hz⟩ := Ade.mkU y (h.mono fun r hr => hr.subset (o r))
  exact ⟨z,fun r => (hz r).symm ▸ o r, Ade.extU (fun r => by
    rw [← e r, ← hz]
    exact Units.ext (Ade.normMap_apply ..))⟩

lemma row_sum_open : IsOpenMap t.NAU := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr (le_map_iff.mpr fun V hV => ?_)
  obtain ⟨U,op,m,h,u⟩ := Ade.nhdsU.mp hV
  have im (r) : t.NBU r '' U r ∈ 𝓝 (Ade.getU r 1) := by
    simpa only [map_one] using (row_open t r).image_mem_nhds ((op r).mem_nhds (m r))
  refine mem_of_superset (Ade.ripU.box_mem im ((h.and (row_unit t)).mono
    (fun r hr => by rw [hr.1]; exact hr.2))) ?_
  intro x hx
  obtain ⟨y,hy,e⟩ := lift_box t U h x hx
  exact ⟨_,u hy,e⟩

lemma lift_raw (x : Kˣ) (h : ∀ r, ∃ y, t.NB r y = B.diag r (x : K)) :
    ∃ y, t.NAU y = Ade.diagU x := by
  let z := Ade.diagU x
  let ok (r) := Ade.getU r z ∈ (B.intU L r).map (t.NBU r)
  let U (r) : Set (B L r)ˣ := if ok r then B.intU L r else Set.univ
  refine Exists.imp (fun y h => h.2) ( lift_box t U
    (((row_unit t).and (Ade.lateU z)).mono (fun r m => ite_eq_left (m.1 m.2))) z ?_)
  intro r
  unfold U
  split
  · assumption
  obtain ⟨y,e⟩ := h r
  have b := (x.isUnit.map (B.diag r)).map (B.map r t.i)
  rw [← e, t.i_NB] at b
  have u : IsUnit y := isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun j => (B.map r t.job)^[j] y)
      (Finset.mem_range.mpr t.prime.pos)) b
  exact ⟨u.unit,trivial,Units.ext (e.trans (Ade.diag_apply ..).symm)⟩

lemma raw_bridge
    (law : ∀ x, (∃ y, t.NAU y = Ade.diagU x) → ∃ y, t.NU y = x)
    (x : K) (h : ∀ r, ∃ y, t.NB r y = B.diag r x) :
    ∃ y, t.N y = x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨t.i 0, by rw [t.N_i, zero_pow t.prime.ne_zero]⟩
  obtain ⟨y,e⟩ := law _ (lift_raw t (Units.mk0 x hx) h)
  exact ⟨y,Units.ext_iff.mp e⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Done -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

local instance : Gust := doneGust

private lemma hasse [Ells]
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    (x : Kˣ) (e : ∃ y, t.NAU y = Ade.diagU x) : ∃ y, t.NU y = x := by
  obtain ⟨_,c,_,_,_,h⟩ := ready (Pennon.flag t)
  obtain ⟨y,ey⟩ := e
  exact h.hasse c x y ey

theorem doneGlobal [Ells] : Global where
  isOpenMap := row_sum_open
  hasseIdele := hasse
  hasse t := raw_bridge t (hasse t)
  normCharacter t := by
    obtain ⟨_,_,_,_,_,h⟩ := ready (Pennon.flag t)
    exact h.character
  trivial χ c f := stop χ (cold χ c f)
  dirichlet := dirichlet
  artin tc a χ c f := by
    obtain ⟨θ,c,m,h⟩ := law a χ c f tc
    exact ⟨θ,c,f.subset m,h⟩
  tri := tri
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Guide -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT




def Flight.Guided {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (t : Flight F E) : Prop :=
  ∃ ζ : E, ζ^2 + ζ + 1 = 0 ∧
    ((t.d = 2 ∧ t.job ζ ≠ ζ) ∨ (t.d = 3 ∧ t.job ζ = ζ))

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Rod -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L)

private lemma eigen (hd : t.d = 3) (ζ : L) (h : ζ^2 + ζ + 1 = 0)
    (hfix : t.job ζ = ζ) :
    ∃ x : L, x ≠ 0 ∧ t.job x = ζ*x := by
  obtain ⟨y, hy⟩ : ∃ y, t.job y ≠ y := by
    by_contra! h
    have e : t.σ = 1 := RingEquiv.ext h
    rw [← t.order, e, orderOf_one] at hd
    contradiction
  let z := t.job y - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hy
  have h0 : t.job (t.job z) + t.job z + z = 0 := by
    have h3 := t.job_d y
    rw [hd] at h3
    change t.job (t.job (t.job y)) = y at h3
    simp only [z, map_sub, h3]
    ring
  by_cases e : t.job z + (1+ζ)*z = 0
  · refine ⟨z^2, pow_ne_zero _ hz, ?_⟩
    rw [map_pow, eq_neg_of_add_eq_zero_left e]
    linear_combination z^2*h
  refine ⟨_, e, ?_⟩
  rw [map_add, map_mul, map_add, map_one, hfix]
  linear_combination h0 - z*h

private lemma cubic (hd : t.d = 3) (ζ : L) (h : ζ^2 + ζ + 1 = 0)
    (hfix : t.job ζ = ζ) :
    ∃ e : L, e + t.job e + t.job (t.job e) = 1 ∧
      e * t.job e + (e + t.job e) * t.job (t.job e) = 0 := by
  obtain ⟨x, hx, hx'⟩ := eigen t hd ζ h hfix
  let y := x⁻¹
  have hxy : x*y = 1 := mul_inv_cancel₀ hx
  have hy : t.job y = -(ζ+1)*y := by
    unfold y
    have hz : ζ⁻¹ = -(ζ+1) := inv_eq_of_mul_eq_one_right (by linear_combination -h)
    rw [map_inv₀, hx', mul_inv, hz]
  let e := (1+x+y)/3
  have h1 : t.job e = (1+ζ*x-(ζ+1)*y)/3 := by
    simp only [e,map_div₀,map_add,map_one,map_ofNat,hx',hy,neg_mul,sub_eq_add_neg]
  have h2 : t.job (t.job e) = (1-(ζ+1)*x+ζ*y)/3 := by
    rw [h1]
    simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat, hfix, hx', hy]
    linear_combination (x+y)/3*h
  refine ⟨e, ?_, ?_⟩
  · rw [h2,h1]
    unfold e
    ring
  rw [h2,h1]
  unfold e
  linear_combination -(x-y)^2 / 9 * h - hxy/3

structure Rod where
  e : L
  f : L
  shape :
    (t.d = 2 ∧ e + t.job e = 1 ∧ e * t.job e = 1 ∧ f = (2-e)/3) ∨
    (t.d = 3 ∧ e + t.job e + t.job (t.job e) = 1 ∧
     e * t.job e + (e + t.job e) * t.job (t.job e) = 0 ∧ f = e)

theorem rod_exists (hg : t.Guided) : Nonempty (Rod t) := by
  obtain ⟨ζ,h,(⟨hd,h'⟩|⟨hd,h'⟩)⟩ := hg
  · have e : (t.job ζ)^2 + t.job ζ + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one t.job, ← map_add, h, map_zero]
    have hsum : ζ + t.job ζ + 1 = 0 := by
      apply (mul_eq_zero.mp (_ : (t.job ζ - ζ) * (ζ + t.job ζ + 1) = 0)).resolve_left
        (sub_ne_zero.mpr h')
      linear_combination e-h
    refine ⟨-ζ, _, .inl ⟨hd, ?_, ?_, rfl⟩⟩
    · rw [map_neg]; linear_combination -hsum
    rw [map_neg]
    linear_combination ζ*hsum - h
  · obtain ⟨e,h1,h2⟩ := cubic t hd ζ h h'
    exact ⟨e,e,.inr ⟨hd,h1,h2,rfl⟩⟩

def Crossed (a b : L) : Prop :=
  ∀ i < t.d, ∑ j ∈ Finset.range t.d, t.deck j (a * t.deck i b) = if i = 0 then 1 else 0

variable {t} (r : Rod t)

lemma Rod.total : ∑ j ∈ Finset.range t.d, t.deck j r.e = 1 := by
  rcases r.shape with ⟨hd,h,_⟩|⟨hd,h,_⟩ <;>
    rw [hd] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Flight.deck_iterate] <;>
    exact h

lemma Rod.turn : ∃ n : ℕ, r.e = r.f + n • (t.job r.f - r.f) := by
  rcases r.shape with ⟨_,h,_,hf⟩|⟨_,_,_,hf⟩
  · use 2
    rw [hf,map_div₀,map_sub,map_ofNat,map_ofNat,two_smul]
    linear_combination (2/3)*h
  · exact ⟨0, by simp [hf]⟩

private lemma cross2 {a b : L} (hd : t.d = 2)
    (h : a*b + t.job a * t.job b = 1)
    (h' : a*t.job b + t.job a*b = 0) : Crossed t a b := by
  have h2 : t.job (t.job b) = b := by have := t.job_d b; rw [hd] at this; exact this
  intro i hi
  rw [hd] at hi ⊢
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl|rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Flight.deck_zero, RingHom.id_apply, Flight.deck_one, map_mul, h2] <;>
    assumption

lemma Rod.crossed : Crossed t r.e r.f ∧ Crossed t r.f r.e := by
  rcases r.shape with ⟨hd,h,hp,hf⟩|⟨hd,h,hp,hf⟩
  · have h1 : r.e*r.f + t.job r.e * t.job r.f = 1 := by
      rw [hf, map_div₀, map_sub, map_ofNat, map_ofNat]
      linear_combination (1-r.e-t.job r.e)/3*h + 2/3*hp
    have h2 : r.e*t.job r.f + t.job r.e*r.f = 0 := by
      rw [hf, map_div₀, map_sub, map_ofNat, map_ofNat]
      linear_combination 2/3*h - 2/3*hp
    exact ⟨cross2 hd h1 h2, cross2 hd (by linear_combination h1) (by linear_combination h2)⟩
  rw [hf,and_self]
  have h3 : t.job (t.job (t.job r.e)) = r.e := by
    have := t.job_d r.e; rw [hd] at this; exact this
  intro i hi
  rw [hd] at hi ⊢
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl|rfl|rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Flight.deck_iterate,
      Function.iterate_succ_apply', Function.iterate_zero_apply, map_mul, h3] <;>
    split_ifs <;> try contradiction
  · linear_combination (r.e+t.job r.e+t.job (t.job r.e)+1)*h - 2*hp
  · linear_combination hp
  · linear_combination hp

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Bin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

def Bin (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :=
  (p : s) → B K (some p.1)

namespace Bin

instance : NormedCommRing (Bin K s) := inferInstanceAs (NormedCommRing ((p : s) → B K (some p.1)))

instance : ProperSpace (Bin K s) := inferInstanceAs (ProperSpace ((p : s) → B K (some p.1)))

def atRow (p : s) : Bin K s →+* B K (some p.1) := Pi.evalRingHom (fun p : s => B K (some p.1)) p

def pack (f : (p : s) → B K (some p.1)) : Bin K s := f

@[simp] lemma at_pack (p : s) (f : (p : s) → B K (some p.1)) :
    atRow p (pack f) = f p := by rfl

lemma ext {x y : Bin K s} (h : ∀ p, atRow p x = atRow p y) : x = y :=
  funext h

lemma continuous_atRow (p : s) : Continuous (atRow (K := K) p) :=
  continuous_apply p

lemma continuous_by {X : Type*} [TopologicalSpace X] {u : X → Bin K s}
    (h : ∀ p, Continuous (fun x => atRow p (u x))) : Continuous u :=
  continuous_pi h

lemma norm_le (x : Bin K s) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ p, ‖atRow p x‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

lemma norm_lt (x : Bin K s) {r : ℝ} (hr : 0 < r) :
    ‖x‖ < r ↔ ∀ p, ‖atRow p x‖ < r :=
  pi_norm_lt_iff hr

variable (s) in
def read : Ade K →+* Bin K s :=
  RingHom.pi fun p => Ade.get (some p.1)

@[simp] lemma at_read (p : s) (x : Ade K) : atRow p (read s x) = x (some p.1) := by rfl

lemma continuous_read (s : Finset Nat.Primes) : Continuous (read (K := K) s) :=
  continuous_by fun _ => Ade.continuous_get _

variable (s) in
def map (i : K →+* L) : Bin K s →+* Bin L s :=
  RingHom.pi fun p => (B.map _ i).comp (atRow p)

@[simp] lemma at_map (i : K →+* L) (p : s) (x : Bin K s) :
    atRow p (map s i x) = B.map _ i (atRow p x) := by rfl

lemma map_isometry (s : Finset Nat.Primes) (i : K →+* L) : Isometry (map s i) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h {r : ℝ} (hr : 0 ≤ r) : ‖map s i (x-y)‖ ≤ r ↔ ‖x-y‖ ≤ r := by
    rw [norm_le _ hr, norm_le (x-y) hr]
    simp_rw [at_map, (B.map_isometry _ i).norm_map_of_map_zero (map_zero _)]
  exact le_antisymm ((h (norm_nonneg _)).mpr le_rfl) ((h (norm_nonneg _)).mp le_rfl)

lemma continuous_map (s : Finset Nat.Primes) (i : K →+* L) :
    Continuous (map s i) :=
  (map_isometry s i).continuous

variable (s) in
def diag : K →+* Bin K s := (read s).comp Ade.diag

@[simp] lemma at_diag (p : s) (x : K) : atRow p (diag s x) = B.diag _ x := by
  simp [diag]

lemma map_diag (s : Finset Nat.Primes) (i : K →+* L) (x : K) :
    map s i (diag s x) = diag s (i x) :=
  ext fun _ => by simp

end Bin

def pitch (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

variable (K s)

lemma tendsto_pitch : Tendsto (fun n : ℕ => (pitch s : Bin K s)^n) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((Bin.norm_lt _ zero_lt_one).mpr fun p => ?_)
  rw [map_natCast, ← map_natCast (algebraMap (Ground (some p.1)) _), norm_algebraMap']
  change ‖(pitch s : Padic p.1.val)‖ < 1
  exact Padic.norm_natCast_lt_one_iff.mpr (Finset.dvd_prod_of_mem _ p.property)

lemma pitch_unit : IsUnit (pitch s : Bin K s) := by
  rw [← map_natCast (Bin.diag s)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p _ => p.prop.ne_zero))).map _

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Local -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto

variable {K : Type} [Field K] [NumberField K] {S T : Set (Place K)}

def Rooted (S : Set (Place K)) (g : GL2 (Ade K)) : Prop :=
  ∀ v ∉ S, GL2.map v.read g = 1

namespace Rooted
variable {x y : GL2 (Ade K)}

lemma mono (h : Rooted S x) (e : S ⊆ T) : Rooted T x := fun v hv => h v (mt (@e v) hv)

lemma one (S : Set (Place K)) : Rooted S 1 := fun _ _ => map_one _

lemma mul (h : Rooted S x) (h' : Rooted S y) : Rooted S (x*y) := fun v hv => by
  rw [map_mul, h v hv, h' v hv, one_mul]

lemma inv (h : Rooted S x) : Rooted S x⁻¹ := fun v hv => by rw [map_inv, h v hv, inv_one]

lemma closed (S : Set (Place K)) : IsClosed {x | Rooted S x} := by
  simp only [Rooted, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (GL2.continuous_map v.continuous_read) continuous_const

lemma ext (h : ∀ v : Place K, GL2.map v.read x = GL2.map v.read y) : x = y := by
  apply GL2.ext <;> apply Ade.ext_place <;> intro v
  · exact congrArg GL2.a (h v)
  · exact congrArg GL2.b (h v)
  · exact congrArg GL2.c (h v)
  · exact congrArg GL2.d (h v)

lemma commute (h : Rooted S x) (h' : Rooted T y) (d : Disjoint S T) : Commute x y := by
  apply ext
  intro v
  rw [map_mul, map_mul]
  by_cases hv : v ∈ S
  · rw [h' v (Set.disjoint_left.mp d hv), mul_one, one_mul]
  · rw [h v hv, one_mul, mul_one]

end Rooted

namespace Amp

def Local (A : Amp (GL2 (Ade K))) (S : Set (Place K)) : Prop :=
  A.Within {x | Rooted S x}

namespace Local
variable {A B : Amp (GL2 (Ade K))}

lemma within (h : A.Local S) : A.Within {x | Rooted S x} := h

lemma mono (h : A.Local S) (e : S ⊆ T) : A.Local T :=
  h.within.mono fun _ hx => Rooted.mono hx e

lemma point {x} (h : Rooted S x) : (Amp.point x).Local S :=
  (within_point x).mono (Set.singleton_subset_iff.mpr h)

lemma zero (S : Set (Place K)) : (0 : Amp (GL2 (Ade K))).Local S := within_zero _

lemma one (S : Set (Place K)) : (1 : Amp (GL2 (Ade K))).Local S := point (Rooted.one S)

lemma univ (A : Amp (GL2 (Ade K))) : A.Local Set.univ :=
  A.within_univ.mono fun _ _ v hv => (hv (Set.mem_univ v)).elim

lemma add (h : A.Local S) (h' : B.Local S) : (A+B).Local S := h.within.add h'

lemma neg (h : A.Local S) : (-A).Local S := h.within.neg

lemma sub (h : A.Local S) (h' : B.Local S) : (A-B).Local S := h.within.sub h'

lemma smul (h : A.Local S) (c : ℂ) : (c • A).Local S := h.within.smul c

lemma star (h : A.Local S) : (star A).Local S := h.within.star.mono fun _ hx => by
  simpa only [inv_inv, Set.mem_ofPred_eq] using Rooted.inv hx

lemma mul (h : A.Local S) (h' : B.Local S) : (A*B).Local S :=
  (h.within.mul h'.within).mono (by rintro _ ⟨x,hx,y,hy,rfl⟩; exact Rooted.mul hx hy)

lemma pow (h : A.Local S) (n : ℕ) : (A^n).Local S := by
  induction n with
  | zero => rw [pow_zero]; exact one S
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma list_prod {L : List (Amp (GL2 (Ade K)))} (h : ∀ A ∈ L, A.Local S) : L.prod.Local S := by
  induction L with
  | nil => exact one S
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons]
    exact ha.mul (ih hL)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Amp (GL2 (Ade K))}
    (h : ∀ i ∈ s, (f i).Local S) : (∑ i ∈ s, f i).Local S :=
  Finset.sum_induction f (·.Local S) (fun _ _ => add) (zero S) h

lemma commute (h : A.Local S) (h' : B.Local T) (d : Disjoint S T) : Commute A B :=
  h.within.commute h'.within fun _ hx _ hy => Rooted.commute hx hy d

end Local

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Reed -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


open XL Seed North
open Filter Topology IsUltrametricDist

namespace Flute

def ej : AddChar ℝ ℂ where
  toFun x := Complex.exp (x * (2 * Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma ej_rat (x : ℚ) : ej x = 1 ↔ ∃ n : ℤ, x = n := by
  simp [ej, Complex.exp_eq_one_iff, Real.pi_ne_zero]
  exact_mod_cast Iff.rfl

variable {p : Nat.Primes}

private lemma plus {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x+y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

private lemma minus {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact plus hx (by simpa)

lemma ej_rat' (x : ℚ) : ej x = 1 ↔ ∀ p : Nat.Primes, ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [ej_rat]
  constructor
  · rintro ⟨n, rfl⟩ p
    simpa using norm_intCast_le_one ℚ_[p] n
  intro h
  use x.num
  symm
  apply (x.den_eq_one_iff).mp
  by_contra hne
  obtain ⟨p',hd⟩ : ∃ p' : Nat.Primes, p'.val ∣ x.den := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    exact ⟨⟨p,hp⟩, hd⟩
  have := h p'
  obtain ⟨a,b,e⟩ := x.isCoprime_num_den
  have eq : ((a : ℚ_[p']) * x + b) * x.den = 1 := by
    have : ((a : ℚ) * x + b) * x.den = 1 := by
      rw [add_mul, mul_assoc, Rat.mul_den_eq_num]
      exact_mod_cast e
    simpa using congrArg (Rat.cast (K:=ℚ_[p'])) this
  have le : ‖(a : ℚ_[p']) * x + b‖ ≤ 1 :=
    plus (by
      rw [norm_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (norm_intCast_le_one _ _) (norm_nonneg _) this)
      (norm_intCast_le_one _ _)
  replace eq := congrArg norm eq
  rw [norm_mul, norm_one] at eq
  have lt : ‖(x.den : ℚ_[p'])‖ < 1 :=
    Padic.norm_natCast_lt_one_iff.mpr hd
  exact (eq.ge.trans (mul_le_of_le_one_left (norm_nonneg _) le)).not_gt lt


def Slice (x : ℚ_[p]) (r : ℚ) : Prop :=
  ‖x - r‖ ≤ 1 ∧ ∀ q : Nat.Primes, q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1

lemma exists_slice (x : ℚ_[p]) : ∃ r, Slice x r := by
  let t := (p.val : ℚ_[p])
  have t0 : t ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have h : Tendsto (fun n : ℕ => ‖x * t^n‖) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖t‖ < 1 from Padic.norm_p_lt_one)
    simpa using (ht.const_mul x).norm
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  let y : ℤ_[p] := ⟨x * t^n, hn.le⟩
  obtain ⟨m,hm⟩ := PadicInt.denseRange_natCast.exists_dist_lt y
    (show 0 < ‖t^n‖ from norm_pos_iff.mpr (pow_ne_zero _ t0))
  refine ⟨(m : ℚ) / p.val^n, ?_, ?_⟩
  · push_cast
    rw [sub_div' (pow_ne_zero n t0), norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    rw [dist_eq_norm, PadicInt.norm_def] at hm
    simpa using hm.le
  · intro q hq
    push_cast
    rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.prop p.prop).mpr (fun h => hq (Subtype.ext h))),
      one_pow, div_one]
    apply norm_natCast_le_one


def low (x : ℚ_[p]) : ℂ :=
  (ej (exists_slice x).choose)⁻¹

lemma Slice.value {x : ℚ_[p]} {r : ℚ} (h : Slice x r) :
    low x = (ej r)⁻¹ := by
  let s := (exists_slice x).choose
  have hs : Slice x s := (exists_slice x).choose_spec
  change (ej s)⁻¹ = _
  rw [inv_inj, ← div_eq_one_iff_eq (ej.val_isUnit _).ne_zero,
    ← ej.map_sub_eq_div, ← Rat.cast_sub, ej_rat']
  intro q
  rw [Rat.cast_sub]
  by_cases e : q = p
  · subst q
    simpa using minus h.1 hs.1
  exact minus (hs.2 q e) (h.2 q e)

lemma low_eq_one {x : ℚ_[p]} : low x = 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · obtain ⟨r,h⟩ := exists_slice x
    rw [h.value, inv_eq_one, ej_rat']
    intro hr
    simpa using plus h.1 (hr p)
  · intro hx
    have : Slice x 0 := by simpa [Slice]
    simp [this.value]

lemma low_add (x y : ℚ_[p]) : low (x+y) = low x * low y := by
  obtain ⟨r,h⟩ := exists_slice x
  obtain ⟨s,j⟩ := exists_slice y
  have : Slice (x+y) (r+s) := by
    refine ⟨?_, fun q e => ?_⟩
    · rw [Rat.cast_add, add_sub_add_comm]
      exact plus h.1 j.1
    · rw [Rat.cast_add]
      exact plus (h.2 q e) (j.2 q e)
  rw [this.value,h.value,j.value,Rat.cast_add,ej.map_add_eq_mul,mul_inv]



end Flute

namespace Ground
open Flute

def ψ (r : Row) : AddChar (Ground r) ℂ :=
  match r with
  | none => ej
  | some _ =>
    { toFun := low
      map_zero_eq_one' := low_eq_one.mpr (by simp)
      map_add_eq_mul' := low_add }

lemma ψ_none (x : ℝ) :
    ψ none x = Complex.exp (x * (2 * Real.pi * Complex.I)) := rfl

lemma ψ_some_one {p : Nat.Primes} {x : ℚ_[p]} :
    ψ (some p) x = 1 ↔ ‖x‖ ≤ 1 :=
  low_eq_one

lemma continuous_ψ (r : Row) : Continuous (ψ r) := by
  cases r with
  | none =>
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  | some p =>
    change Continuous (fun x : ℚ_[p] => low x)
    apply continuous_iff_continuousAt.mpr
    intro x
    refine continuousAt_const (y:=low x) |>.congr ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    have : low (y-x) = 1 := low_eq_one.mpr (by rw [← dist_eq_norm]; exact hy.le)
    simpa [this] using (low_add (y-x) x).symm

lemma norm_ψ (r : Row) (x : Ground r) : ‖ψ r x‖ = 1 := by
  have h (y : ℝ) : ‖ej y‖ = 1 := by simp [ej,Complex.norm_exp]
  cases r with
  | none => exact h x
  | some p =>
    change ‖low x‖ = 1
    rw [low,norm_inv,h,inv_one]

lemma ψ_nontrivial (r : Row) : ∃ x, ψ r x ≠ 1 := by
  cases r with
  | none =>
    refine ⟨((1:ℝ)/2), ?_⟩
    rw [ψ_none]
    convert show Complex.exp (Real.pi * Complex.I) ≠ 1 by rw [Complex.exp_pi_mul_I]; norm_num using 2
    push_cast
    ring
  | some p =>
    obtain ⟨x,h⟩ := NormedField.exists_lt_norm ℚ_[p] 1
    exact ⟨x, mt ψ_some_one.mp h.not_ge⟩



lemma prod_ψ (s : Finset Row) (h : none ∈ s) (x : ℚ)
    (hx : ∀ p : Nat.Primes, some p ∉ s → ‖(x : ℚ_[p])‖ ≤ 1) :
    ∏ r ∈ s, ψ r x = 1 := by
  obtain ⟨s,h0,eq⟩ : ∃ t : Finset Row, none ∉ t ∧ s = insert none t :=
    ⟨_, Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩
  subst_vars
  rw [Finset.prod_insert h0]
  change ej x * _ = 1
  simp only [Finset.mem_insert, Option.some_ne_none, false_or] at hx
  clear h
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.prod_empty, mul_one, ej_rat']
    simpa using hx
  | @insert r s hr ih =>
    obtain ⟨h0r,h0s⟩ := not_or.mp (mt Finset.mem_insert.mpr h0)
    obtain ⟨p,rfl⟩ := Option.ne_none_iff_exists'.mp (Ne.symm h0r)
    obtain ⟨y,hy⟩ := exists_slice (p:=p) x
    rw [Finset.prod_insert hr, ← mul_assoc]
    change ej x * low (p:=p) x * _ = 1
    rw [hy.value, ← div_eq_mul_inv, ← ej.map_sub_eq_div, ← Rat.cast_sub]
    refine Eq.trans ?_ (ih (x-y) h0s ?_)
    · congr 1
      refine Finset.prod_congr rfl ?_
      rintro (_|q) hq
      · exact (h0s hq).elim
      have h1 : ψ (some q) y = 1 :=
        ψ_some_one.mpr (hy.2 q (by rintro rfl; exact hr hq))
      rw [Rat.cast_sub, AddChar.map_sub_eq_div, h1, div_one]
    · intro q hq
      rw [Rat.cast_sub]
      by_cases e : q=p
      · exact e ▸ hy.1
      exact minus (hx q (by simpa [e])) (hy.2 q e)
end Ground
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Spot -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


namespace B


def ψ : AddChar (B K r) ℂ :=
  (Ground.ψ r).compAddMonoidHom (trace r).toAddMonoidHom

lemma ψ_def (x : B K r) : ψ x = Ground.ψ r (trace r x) := rfl

lemma continuous_ψ : Continuous (ψ (K:=K) (r:=r)) :=
  (Ground.continuous_ψ r).comp continuous_trace

lemma norm_ψ (x : B K r) : ‖ψ x‖ = 1 := Ground.norm_ψ _ _

lemma ψ_iso (f : K ≃+* L) (x : B K r) :
    ψ (map r f.toRingHom x) = ψ x := by
  rw [ψ_def, ψ_def]
  congr 1
  apply (algebraMap (Ground r) (Air r)).injective
  rw [trace_eq, trace_eq]
  simp_rw [map_apply]
  refine Fintype.sum_equiv
    ⟨(·.comp f.toRingHom), (·.comp f.symm.toRingHom), ?_, ?_⟩ _ _ (fun _ => rfl)
  · intro b
    exact Emb.ext fun a => congrArg b (f.apply_symm_apply a)
  · intro b
    exact Emb.ext fun a => congrArg b (f.symm_apply_apply a)

lemma ψ_diag (x : K) :
    ψ (diag r x) = Ground.ψ r ↑(Algebra.trace ℚ K x) := by
  rw [ψ_def, trace_diag]



lemma trace_norm_le (x : B K (some p)) :
    ‖trace (some p) x‖ ≤ ‖x‖ := by
  rw [← norm_algebraMap' (Air (some p)), trace_eq]
  obtain ⟨a, _, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ x
  exact h.trans (x.norm_apply_le _)

lemma ψ_of_norm_le_one {x : B K (some p)} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  rw [ψ_def]
  exact Ground.ψ_some_one.mpr ((trace_norm_le x).trans h)

lemma isLocallyConstant_ψ :
    IsLocallyConstant (ψ (K:=K) (r:=some p)) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_⟩
  intro y hy
  rw [← div_eq_one_iff_eq (ψ.val_isUnit _).ne_zero, ← ψ.map_sub_eq_div]
  exact ψ_of_norm_le_one (by rw [← dist_eq_norm]; exact hy.le)

lemma zero_of_ψ (x : B K r) (h : ∀ y, ψ (x*y)=1) : x=0 := by
  refine trace_separates fun a => ?_
  by_contra hn
  obtain ⟨z,hz⟩ := Ground.ψ_nontrivial r
  have := h ((z / trace r (x * diag r a)) • diag r a)
  rw [mul_smul_comm, ψ_def, map_smul, smul_eq_mul, div_mul_cancel₀ z hn] at this
  exact hz this

end B


namespace Spot
variable (v : Spot K r)

def ψ : AddChar v.F ℂ :=
  B.ψ.compAddMonoidHom v.send.toAddMonoidHom

lemma ψ_send (x : v.F) : B.ψ (v.send x) = v.ψ x := rfl

lemma norm_ψ (x : v.F) : ‖v.ψ x‖ = 1 := B.norm_ψ _

lemma continuous_ψ : Continuous v.ψ :=
  B.continuous_ψ.comp v.continuous_send

lemma ψ_of_norm_le_one (v : Spot K (some p)) {x : v.F} (h : ‖x‖ ≤ 1) :
    v.ψ x = 1 :=
  B.ψ_of_norm_le_one (by simpa)

lemma isLocallyConstant_ψ (v : Spot K (some p)) : IsLocallyConstant v.ψ :=
  B.isLocallyConstant_ψ.comp_continuous v.continuous_send

lemma ψ_scalar (x : Ground r) :
    v.ψ (algebraMap _ _ x) = Ground.ψ r (v.deg * x) := by
  rw [← ψ_send, B.ψ_def]
  congr 1
  apply (algebraMap (Ground r) (Air r)).injective
  let c := algebraMap (Ground r) (Air r) x
  have key (a : Emb K) :
      (v.send (algebraMap _ _ x)) a = if a ∈ v.fiber then c else 0 := by
    simp only [mem_fiber]
    split
    next h => rw [← lift_read h, read_send, AlgHom.commutes]
    next h => rw [← lift_read (a:=a) rfl, read_send_of_ne h, map_zero]
  rw [B.trace_eq, map_mul, map_natCast]
  simp_rw [key]
  rw [← Finset.sum_filter]
  simp [c, deg, -mem_fiber]

lemma ψ_nontrivial : ∃ x, v.ψ x ≠ 1 := by
  obtain ⟨x,hx⟩ := Ground.ψ_nontrivial r
  use algebraMap _ _ (x / v.deg)
  rw [ψ_scalar, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr v.deg_pos.ne')]
  exact hx


lemma ψ_real (v : Spot K none) (h : v.deg = 1) (x : v.F) :
    v.ψ x = Complex.exp ((v.real h x : ℂ) * (2 * Real.pi * Complex.I)) := by
  obtain ⟨y, rfl⟩ := (v.ground h).symm.surjective x
  rw [v.real_def, RingEquiv.apply_symm_apply, ground_symm, ψ_scalar]
  simp only [h, Nat.cast_one, one_mul]
  rfl

lemma ψ_cplx (v : Spot K none) (h : v.deg = 2) (x : v.F) :
    v.ψ x = Complex.exp ((v.cplx h x).re * (4 * Real.pi * Complex.I)) := by
  rw [← ψ_send, B.ψ_def, Ground.ψ_none]
  let y := v.send x
  let z := v.cplx h x
  have key (a : Emb K) :
      Complex.re (y a) = if a ∈ v.fiber then z.re else 0 := by
    simp only [mem_fiber]; split
    next e =>
      obtain ⟨g,rfl⟩ := of_eq.mp (v.of_rep.trans e.symm)
      rw [B.equiv, ← embed_read]
      dsimp [y,z]
      rw [read_send,cplx_apply]
      rcases galAir_arch g with rfl|rfl <;> rfl
    next e =>
      rw [← lift_read (a:=a) rfl]
      dsimp [y]
      rw [read_send_of_ne e, map_zero]
      rfl
  have tr : (B.trace none y : ℝ) = 2 * z.re := by
    change Complex.re (algebraMap (Ground none) (Air none) (B.trace none y)) = _
    rw [B.trace_eq]
    change Complex.re (∑ a : Emb K, (y a : ℂ)) = _
    rw [Complex.re_sum]
    simp_rw [key]
    rw [← Finset.sum_filter]
    have : v.fiber.card = 2 := h
    simp [this, -mem_fiber]
  rw [tr]
  push_cast
  congr 1
  unfold z
  ring


lemma bounded_dual {s : Set v.F} (h : s ∈ 𝓝 0) :
    ∃ C, ∀ x, (∀ y ∈ s, v.ψ (x*y) = 1) → ‖x‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨z,hz⟩ := v.ψ_nontrivial
  use ‖z‖ / r
  intro x hx
  by_contra! e
  have x0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) e)
  rw [div_lt_iff₀ hr, mul_comm] at e
  apply hz
  rw [← mul_div_cancel₀ z x0]
  apply hx
  apply hs
  simpa [Metric.mem_ball, div_lt_iff₀ (norm_pos_iff.mpr x0)]

end Spot

lemma B.ψ_spots (x : B K r) : B.ψ x = ∏ v : Spot K r, v.ψ (v.read x) := by
  have e : ∑ v : Spot K r, v.send (v.read x) = x := by
    refine B.ext_spot fun w => ?_
    rw [map_sum]
    rw [Fintype.sum_eq_single w]
    · simp
    · intro v h; exact Spot.read_send_of_ne h.symm _
  conv_lhs => rw [← e]
  generalize (Finset.univ : Finset (Spot K r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih, a.ψ_send]
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Dual -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


open Filter Topology

namespace Flute

variable {K R : Type} [Field K] [Infinite K] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [FirstCountableTopology R]



theorem self_dual
    (d : K →+* R)
    (cocompact : ∃ S : Set R, IsCompact S ∧ ∀ x, ∃ a, x + d a ∈ S)
    (ψ : AddChar R ℂ) (cont : Continuous ψ)
    (triv : ∀ a, ψ (d a) = 1)
    (sep : ∀ x, (∀ z, ψ (x*z) = 1) → x = 0)
    (x : R) (hx : ∀ a, ψ (x * d a) = 1) :
    ∃ a, x = d a := by
  obtain ⟨S,cS,cov⟩ := cocompact
  
  obtain ⟨U,V,oU,_,mem,sub,small⟩ :=
    generalized_tube_lemma (s:={(0:R)}) isCompact_singleton cS
      (n:={p | ‖ψ (p.1 * p.2) - 1‖ < 1}) (isOpen_lt (((cont.comp continuous_mul).sub continuous_const).norm) continuous_const)
      (by rintro ⟨_,b⟩ ⟨rfl,_⟩; simp)
  have tiny {a b : K} (h : x * d a + d b ∈ U) : x * d a + d b = 0 := by
    let y := x * d a + d b
    have inv c : ψ (y * d c) = 1 := by
      unfold y
      rw [add_mul, mul_assoc, ← map_mul, ← map_mul, ψ.map_add_eq_mul, hx, triv, mul_one]
    let f z := ‖ψ (y*z) - 1‖
    obtain ⟨z,hz,hmax⟩ := cS.exists_isMaxOn
      (by obtain ⟨_,h⟩ := cov 0; exact ⟨_,h⟩) (f:=f) (((cont.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.continuousOn)
    have le t : f t ≤ f z := by
      obtain ⟨c,hc⟩ := cov t
      simpa [f,mul_add,ψ.map_add_eq_mul,inv] using hmax hc

    have lt : ‖ψ (y*z) - 1‖ < 1 := small (a:=(y,z)) ⟨h,sub hz⟩
    have big : 1 < ‖ψ (y*z) + 1‖ := by
      have := norm_sub_le (ψ (y*z) + 1) (ψ (y*z) - 1)
      rw [show _ - _ = (2:ℂ) by ring] at this
      norm_num at this
      linarith
    have vanish : f z ≤ 0 := by
      by_contra! pos
      have := le (z+z)
      unfold f at *
      rw [mul_add, ψ.map_add_eq_mul, show ψ (y*z)*ψ (y*z)-1=(ψ (y*z)-1)*(ψ (y*z)+1) by ring, norm_mul] at this
      nlinarith
    exact sep y fun t => sub_eq_zero.mp (norm_le_zero_iff.mp ((le t).trans vanish))
  
  let e := Infinite.natEmbedding K
  choose b hb using fun n => cov (x * d (e n))
  let g n := x * d (e n) + d (b n)
  obtain ⟨z,_,i,hi,lim⟩ := cS.tendsto_subseq (x:=g) hb
  have sub : Tendsto (fun n => g (i n) - g (i (n+1))) atTop (𝓝 0) := by
    simpa using lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n,hn⟩ := (sub.eventually (oU.mem_nhds (mem (Set.mem_singleton _)))).exists
  dsimp [g] at hn
  rw [add_sub_add_comm, ← mul_sub, ← map_sub d, ← map_sub d] at hn
  let a := e (i n) - e (i (n+1))
  have ha : a ≠ 0 := sub_ne_zero.mpr (e.injective.ne (hi (Nat.lt_succ_self _)).ne)
  have eq : x * d a = -d _ := eq_neg_of_add_eq_zero_left (tiny hn)
  refine ⟨(-(b (i n) - b (i (n+1)))) * a⁻¹, ?_⟩
  rw [map_mul,map_neg, ← eq, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
end Flute
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Reprise -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


namespace Flute
open Filter Topology
variable {I M X : Type*}



lemma after_head {P : I → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ s : Finset I in atTop, ∀ i, i ∉ s → P i := by
  classical
  filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with s hs i hi
  by_contra! e
  exact hi (hs (by simpa))

lemma after_head_prod {P : X × I → Prop} {l : Filter X}
    (h : ∀ᶠ xi in l ×ˢ cofinite, P xi) :
    ∀ᶠ s : Finset I in atTop, ∀ᶠ x in l, ∀ i, i ∉ s → P (x,i) := by
  obtain ⟨u,hu,v,hv,sub⟩ := mem_prod_iff.mp h
  filter_upwards [after_head (P:=fun i => i ∈ v) hv] with s hs
  filter_upwards [hu] with x hx i hi
  exact sub (a:=(x,i)) ⟨hx,hs i hi⟩

variable [CommMonoid M]

lemma to_head {f : I → M} {s : Finset I} (h : ∀ i, i ∉ s → f i = 1) :
    ∏ᶠ i, f i = ∏ i ∈ s, f i :=
  finprod_eq_prod_of_mulSupport_subset f
    fun i hi => not_not.mp (fun e => hi (h i e))

lemma head {f : I → M} (h : ∀ᶠ i in cofinite, f i = 1) :
    ∀ᶠ s : Finset I in atTop, ∏ᶠ i, f i = ∏ i ∈ s, f i :=
  (after_head h).mono fun _ => to_head

lemma continuous_finprod [TopologicalSpace X] [TopologicalSpace M] [ContinuousMul M]
    {f : X → I → M} (hc : ∀ i, Continuous (fun x => f x i))
    (h : ∀ x : X, ∀ᶠ yi in 𝓝 x ×ˢ cofinite, f yi.1 yi.2 = 1) :
    Continuous (fun x => ∏ᶠ i, f x i) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs⟩ := (after_head_prod (h x)).exists
  have : Continuous (fun x => ∏ i ∈ s, f x i) := by fun_prop
  refine this.continuousAt.congr ?_
  filter_upwards [hs] with y hy
  exact (to_head hy).symm


lemma places {K : Type} [Field K] [NumberField K] {f : Place K → M}
    (h : ∀ᶠ v in cofinite, f v = 1) :
    ∏ᶠ v, f v = ∏ᶠ r, ∏ v : Spot K r, f v.place := by
  classical
  let e : (Σ r, Spot K r) ≃ Place K :=
    ⟨fun rv => rv.2.place, fun v => ⟨v.row,v.spot⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← finprod_comp_equiv e]
  obtain ⟨s,hs⟩ := (after_head (Place.cofinite_iff.mp h)).exists
  rw [to_head (s:=s.sigma fun _ => Finset.univ), Finset.prod_sigma]
  · exact (to_head (s:=s) (fun r hr => Finset.prod_eq_one fun v _ => hs _ hr v)).symm
  · rintro ⟨r,v⟩ hrv
    exact hs r (by simpa using hrv) v
end Flute
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Ade -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


namespace Ade

lemma late_ψ (x : Ade K) : ∀ᶠ r in cofinite, B.ψ (x r) = 1 := by
  rw [cofinite_row]
  exact (cofinite_row.mp x.late).mono fun _ h => B.ψ_of_norm_le_one (B.mem_int.mp h)

def ψ : AddChar (Ade K) ℂ where
  toFun x := ∏ᶠ r, B.ψ (x r)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [add_apply, AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.late_ψ y.late_ψ

lemma ψ_rows (x : Ade K) : ψ x = ∏ᶠ r, B.ψ (x r) := by rfl

lemma ψ_iso (f : K ≃+* L) (x : Ade K) : ψ (map f.toRingHom x) = ψ x := by
  simp only [ψ_rows,map_apply,B.ψ_iso]

lemma norm_ψ (x : Ade K) : ‖ψ x‖ = 1 := by
  obtain ⟨s,hs⟩ := (Flute.head x.late_ψ).exists
  rw [ψ_rows, hs]
  simp [norm_prod, B.norm_ψ]

lemma continuous_ψ : Continuous (ψ (K:=K)) := by
  refine Flute.continuous_finprod (fun r => B.continuous_ψ.comp (continuous_ap r)) ?_
  intro x
  filter_upwards [(tendsto.mp (tendsto_id (x:=𝓝 x))).2,
    tendsto_snd.eventually (eventually_cofinite_ne (none : Row))] with yr h e
  rcases yr with ⟨y,(_|p)⟩
  · exact False.elim (e rfl)
  · exact B.ψ_of_norm_le_one (B.mem_int.mp h)


lemma ψ_diag (x : K) : ψ (diag x) = 1 := by
  obtain ⟨s,hs,h,h0⟩ := ((Flute.head (diag x).late_ψ).and
    ((Flute.after_head (diag x).late_ψ).and (eventually_ge_atTop ({none}:Finset Row)))).exists
  rw [ψ_rows,hs]
  simp only [diag_apply, B.ψ_diag] at h ⊢
  exact Ground.prod_ψ s (h0 (by simp)) _ (fun p hp => Ground.ψ_some_one.mp (h _ hp))

lemma ψ_send (x : B K r) : ψ (send r x) = B.ψ x := by
  rw [ψ_rows, finprod_eq_single _ r, send_apply]
  intro q h
  rw [send_apply_of_ne h, AddChar.map_zero_eq_one]

lemma zero_of_ψ (x : Ade K) (h : ∀ y, ψ (x*y) = 1) : x = 0 := by
  refine ext fun r => ?_
  rw [zero_apply]
  refine B.zero_of_ψ _ fun y => ?_
  have : x * send r y = send r (x r * y) :=
    ext fun q => by
      rw [mul_apply]
      by_cases e : q = r
      · subst q; simp
      · simp [send_apply_of_ne e]
  simpa only [this,ψ_send] using h (send r y)

lemma ψ_principal_aux
    (hc : ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + diag a ∈ s)
    (x : Ade K) (h : ∀ a, ψ (x * diag a) = 1) : ∃ a, x = diag a :=
  Flute.self_dual diag hc ψ continuous_ψ ψ_diag zero_of_ψ x h

end Ade


abbrev Place.ψ (v : Place K) : AddChar v.F ℂ := v.spot.ψ

lemma Place.ψ_send (v : Place K) (x : v.F) : Ade.ψ (v.send x) = v.ψ x := by
  rw [v.send_def,Ade.ψ_send,Spot.ψ_send]

lemma Ade.late_place_ψ (x : Ade K) :
    ∀ᶠ v : Place K in cofinite, v.ψ (v.read x) = 1 := by
  rw [Place.cofinite_iff, cofinite_row]
  exact (cofinite_row.mp (Place.cofinite_iff.mp x.late_place)).mono fun _ h v =>
    v.ψ_of_norm_le_one (Spot.mem_int.mp (h v))

lemma Ade.ψ_places (x : Ade K) :
    ψ x = ∏ᶠ v : Place K, v.ψ (v.read x) := by
  rw [Flute.places x.late_place_ψ, ψ_rows]
  simp_rw [B.ψ_spots]
  rfl
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology
open GL2


def badPlaces (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) : Set (Place K) :=
  {v | ∃ p ∉ S, v.row = some p}

variable {K : Type} [Field K] [NumberField K]


structure Pad (S : Set Nat.Primes) (W : Amp (GL2 (Ade K))) : Prop where
  idem : W * W = W
  selfadj : star W = W
  rooted : W.Local (badPlaces K S)
  level : ∀ᶠ g in 𝓝 1, Rooted (badPlaces K S) g → Amp.point g * W = W
  pin {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (he : ∀ x g, f (upper x * g) = Ade.ψ x * f g)
    {t : (Ade K)ˣ} (ht : Rooted (badPlaces K S) (diagA t)) :
    W.act f (diagA t) = 0 ∨ Amp.point (diagA t) * W = W


structure Pads (S : Set Nat.Primes) (W : ℕ → Amp (GL2 (Ade K))) : Prop where
  pad (n : ℕ) : Pad S (W n)
  limit {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (he : ∀ x g, f (upper x * g) = Ade.ψ x * f g) :
    Tendsto (fun n => W n f) atTop (𝓝 (f 1))

class PadLaw : Prop where
  paired {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (ht : t.Guided) (S : Set Nat.Primes) (hs : S ∈ cofinite) :
    ∃ (W : ℕ → Amp (GL2 (Ade E))) (V : ℕ → Amp (GL2 (Ade F))),
      Pads S W ∧ Pads S V ∧ (∀ n, t.Matches (W n) (V n)) ∧
      (∀ n, (W n).push (GL2.map (Ade.map t.job)) = W n)

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Route -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

def Out (s : Finset Nat.Primes) (r : Row) : Prop :=
  ∀ p : s, r ≠ some p.1

lemma extAde (s : Finset Nat.Primes) {x y : Ade K}
    (h : ∀ p : s, x (some p.1) = y (some p.1))
    (h' : ∀ r, Out s r → x r = y r) : x = y := by
  refine Ade.ext fun r => ?_
  by_cases e : ∃ p : s, r = some p.1
  · obtain ⟨p, rfl⟩ := e; exact h p
  · exact h' r (by simpa [Out] using e)

def fill (x : Bin K s) : Ade K :=
  ∑ p : s, Ade.send _ (atRow p x)

lemma fill_some (x : Bin K s) (p : s) : fill x (some p.1) = atRow p x := by
  rw [fill, Ade.sum_apply, Fintype.sum_eq_single p, Ade.send_apply]
  exact fun _ h => Ade.send_apply_of_ne (fun e => h (Subtype.ext (Option.some.inj e.symm))) _

lemma fill_out (x : Bin K s) {r} (h : Out s r) : fill x r = 0 := by
  rw [fill, Ade.sum_apply]
  exact Finset.sum_eq_zero fun p _ => Ade.send_apply_of_ne (h p) _

def send : Bin K s →ₙ+* Ade K where
  toFun := fill
  map_zero' := by simp [fill]
  map_add' x y := by simp [fill, Finset.sum_add_distrib]
  map_mul' x y := extAde s (by simp [fill_some]) (fun r h => by simp [fill_out _ h])

@[simp] lemma send_some (x : Bin K s) (p : s) : send x (some p.1) = atRow p x :=
  fill_some x p

lemma send_out (x : Bin K s) {r} (h : Out s r) : send x r = 0 := fill_out x h

lemma send_rw (x : Bin K s) : send x = ∑ p : s, Ade.send _ (atRow p x) := by rfl

lemma continuous_send : Continuous (send (K := K) (s := s)) := by
  change Continuous (fun x : Bin K s => ∑ p : s, Ade.send _ (atRow p x))
  exact Finset.induction_on (Finset.univ : Finset s)
    (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun p u hp ih => by simp only [Finset.sum_insert hp]; exact ((Ade.continuous_send _).comp (continuous_atRow p)).add ih)

lemma map_send (i : K →+* L) (x : Bin K s) : Ade.map i (send x) = send (map s i x) :=
  extAde s (by simp) (fun _ h => by simp [send_out _ h])

lemma mul_send (x : Ade K) (y : Bin K s) : x * send y = send (read s x * y) :=
  extAde s (by simp) (fun _ h => by simp [send_out _ h])

def post : Bin K s →* Ade K where
  toFun x := send x + 1 - send (1 : Bin K s)
  map_one' := by simp
  map_mul' x y := extAde s (by simp) (fun _ h => by simp only
    [Ade.sub_apply, Ade.add_apply, Ade.mul_apply, send_out _ h, Ade.one_apply]; simp)

lemma post_eq (x : Bin K s) : post x = send x + 1 - send (1 : Bin K s) := by rfl

@[simp] lemma post_some (x : Bin K s) (p : s) : post x (some p.1) = atRow p x := by
  simp [post_eq]

lemma post_out (x : Bin K s) {r} (h : Out s r) : post x r = 1 := by
  simp [post_eq, send_out _ h]

open GL2

def postG : GL2 (Bin K s) →* GL2 (Ade K) :=
  GL.slot send post post_eq

lemma continuous_postG : Continuous (postG (K := K) (s := s)) :=
  GL.continuous_slot _ _ post_eq continuous_send
    ((continuous_send.add continuous_const).sub continuous_const)

variable (g : GL2 (Bin K s))

@[simp] lemma postG_a : (postG g).a = post g.a := by rfl
@[simp] lemma postG_b : (postG g).b = send g.b := by rfl
@[simp] lemma postG_c : (postG g).c = send g.c := by rfl
@[simp] lemma postG_d : (postG g).d = post g.d := by rfl

lemma map_post (i : K →+* L) (x : Bin K s) : Ade.map i (post x) = post (map s i x) :=
  extAde s (by simp) (fun _ h => by simp [post_out _ h])

lemma map_postG (i : K →+* L) :
    GL2.map (Ade.map i) (postG g) = postG (GL2.map (map s i) g) := by
  apply GL2.ext <;> simp [map_send, map_post]

lemma postG_upper (x : Bin K s) : postG (upper x) = upper (send x) := by
  apply GL2.ext <;> simp

lemma postG_out {r} (h : Out s r) : Ade.getG r (postG g) = 1 := by
  apply GL2.ext <;> simp [post_out _ h, send_out _ h]

lemma rooted_postG : Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) (postG g) := by
  intro v hv
  have h : Out s v.row := fun p e => hv ⟨p.1, by simp, e⟩
  change v.readG _ = _
  rw [Place.readG_def, postG_out _ h, map_one]

lemma postG_read {g : GL2 (Ade K)} (h : Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) g) :
    postG (GL2.map (read s) g) = g := by
  refine Ade.ext_readG fun v => ?_
  by_cases hv : v ∈ badPlaces K (s : Set Nat.Primes)ᶜ
  · rw [Place.readG_def, Place.readG_def]
    refine congrArg _ ?_
    obtain ⟨p, hp, e⟩ := hv
    let q : s := ⟨p, by simpa using hp⟩
    rw [show v.row = some q.1 from e]
    apply GL2.ext <;> simp
  · exact (rooted_postG _ v hv).trans (h v hv).symm

end Bin

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Carpet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

def ψ : AddChar (Bin K s) ℂ :=
  Ade.ψ.compAddMonoidHom send.toAddMonoidHom

lemma ψ_def (x : Bin K s) : ψ x = Ade.ψ (send x) := by rfl

lemma continuous_ψ : Continuous (ψ (K := K) (s := s)) :=
  Ade.continuous_ψ.comp continuous_send

lemma norm_ψ (x : Bin K s) : ‖ψ x‖ = 1 := Ade.norm_ψ _

lemma character_sum {I M : Type*} [AddCommMonoid M] (χ : AddChar M ℂ)
    (u : Finset I) (f : I → M) : χ (∑ i ∈ u, f i) = ∏ i ∈ u, χ (f i) := by
  classical
  induction u using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]

lemma ψ_rows (x : Bin K s) : ψ x = ∏ p : s, B.ψ (atRow p x) := by
  simp [ψ_def, send_rw, character_sum, Ade.ψ_send]

lemma ψ_small {x : Bin K s} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  rw [ψ_rows]
  exact Finset.prod_eq_one fun p _ =>
    B.ψ_of_norm_le_one ((norm_le _ zero_le_one).mp h p)

lemma row_bound {u : Set (Bin K s)} (hu : u ∈ 𝓝 0)
    (p : s) (v : Spot K (some p.1)) :
    ∃ C, ∀ x : Bin K s, (∀ y ∈ u, ψ (x*y) = 1) → ‖v.read (atRow p x)‖ ≤ C := by
  let w := v.place
  have ht := ((continuous_read s (K := K)).comp w.continuous_send).tendsto 0
  simp only [Function.comp_apply, map_zero] at ht
  obtain ⟨C,hC⟩ := v.bounded_dual (ht hu)
  refine ⟨C, fun x h => ?_⟩
  rw [← send_some]
  change ‖w.read (send x)‖ ≤ C
  refine hC _ fun y hy => ?_
  change w.ψ (w.read (send x) * y) = 1
  have e : w.send (w.read (send x) * y) = w.send y * send x :=
    Ade.ext_place fun z => by
      by_cases hz : z = w
      · subst z; simp [mul_comm]
      · simp [Place.read_send_of_ne hz]
  rw [← w.ψ_send, e, mul_send, ← ψ_def, mul_comm]
  exact h _ hy

lemma bound {u : Set (Bin K s)} (hu : u ∈ 𝓝 0) :
    ∃ C, ∀ x : Bin K s, (∀ y ∈ u, ψ (x*y) = 1) → ‖x‖ ≤ C := by
  have h : ∀ᶠ C in atTop, ∀ (p : s) (v : Spot K (some p.1)) (x : Bin K s),
      (∀ y ∈ u, ψ (x*y) = 1) → ‖v.read (atRow p x)‖ ≤ C := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun v => ?_
    obtain ⟨C,hC⟩ := row_bound hu p v
    exact (eventually_ge_atTop C).mono fun _ h x hx => (hC x hx).trans h
  obtain ⟨C,hC,hpos⟩ := (h.and (eventually_ge_atTop 0)).exists
  exact ⟨C, fun x hx => (norm_le x hpos).mpr fun p =>
    B.norm_le_spots.mpr fun v => hC p v x hx⟩

def unitBall : AddSubgroup (Bin K s) where
        carrier := {x | ‖x‖ ≤ 1}
        zero_mem' := by simp
        neg_mem' := by simp
  /- -/ add_mem' := by
          simp only [Set.mem_ofPred_eq]
          intro a b ha hb
          apply (norm_le _ zero_le_one).mpr
          intro p
          rw [map_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le ((norm_le _ zero_le_one).mp ha p) ((norm_le _ zero_le_one).mp hb p))

def polar (a : AddSubgroup (Bin K s)) : AddSubgroup (Bin K s) where
        carrier := {x | ∀ y ∈ a, ψ (x*y) = 1}
        zero_mem' := by simp
        neg_mem' hx y hy := by
          rw [neg_mul, AddChar.map_neg_eq_inv, hx y hy, inv_one]
  /- -/ add_mem' hx hz y hy := by
          rw [add_mul, AddChar.map_add_eq_mul, hx y hy, hz y hy, one_mul]

end Bin

structure Thick {M : Type*} [AddGroup M] [TopologicalSpace M]
    (a : AddSubgroup M) : Prop where
  nhd : (a : Set M) ∈ 𝓝 0
  compact : IsCompact (a : Set M)


structure Carpet (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) where
  warp : AddSubgroup (Bin K s)
  weft : AddSubgroup (Bin K s)
  thickWarp : Thick warp
  thickWeft : Thick weft
  dual (x : Bin K s) : x ∈ warp ↔ ∀ y ∈ weft, Bin.ψ (x*y) = 1

lemma carpet_exists (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Nonempty (Carpet K s) := by
  let b : AddSubgroup (Bin K s) := Bin.unitBall
  have eq : (b : Set (Bin K s)) = Metric.closedBall 0 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have hb : Thick b := ⟨eq.symm ▸ Metric.closedBall_mem_nhds _ zero_lt_one,
    eq.symm ▸ isCompact_closedBall _ _⟩
  refine ⟨Bin.polar b, b, ?_, hb, fun _ => Iff.rfl⟩
  have hn : (Bin.polar b : Set (Bin K s)) ∈ 𝓝 0 :=
    mem_of_superset hb.nhd fun x hx y hy => Bin.ψ_small ((norm_mul_le _ _).trans
      (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy))
  obtain ⟨C,hC⟩ := Bin.bound hb.nhd
  refine ⟨hn, (isCompact_closedBall 0 C).of_isClosed_subset
    ((Bin.polar b).isClosed_of_isOpen ((Bin.polar b).isOpen_of_mem_nhds hn)) fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC x hx

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Trace -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

variable (t : Flight K L)

lemma deck_fix (j : ℕ) (x : Bin K s) :
    map s (t.deck j) (map s t.i x) = map s t.i x :=
  ext fun p => by
    rw [at_map, at_map, t.deckB]
    exact Function.IsFixedPt.iterate (t.jobB_i _) j

lemma job_fix (x : Bin K s) : map s t.job (map s t.i x) = map s t.i x := by
  rw [← t.deck_one, deck_fix]

lemma deck_iterate (j : ℕ) (x : Bin L s) :
    map s (t.deck j) x = (map s t.job)^[j] x := by
  induction j with
  | zero => exact ext fun p => by rw [at_map,t.deckB]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ext fun p => by
      rw [at_map, t.deckB, at_map, at_map, t.deckB, Function.iterate_succ_apply']

lemma deck_zero (x : Bin L s) : map s (t.deck 0) x = x := deck_iterate t 0 x

lemma deck_d (x : Bin L s) : map s (t.deck t.d) x = x := by
  rw [t.deck_d, ← t.deck_zero, deck_zero]

lemma deck_add (j k : ℕ) (x : Bin L s) :
    map s (t.deck (j+k)) x = map s (t.deck j) (map s (t.deck k) x) := by
  rw [deck_iterate, deck_iterate, deck_iterate, Function.iterate_add_apply]

private lemma hasTrace (x : Bin L s) :
    ∃ y, map s t.i y = ∑ j ∈ Finset.range t.d, map s (t.deck j) x := by
  choose y hy using fun p => t.trace_exists (atRow p x)
  exact ⟨pack y, ext fun p => by simp [hy, t.deckB]⟩

def trace : Bin L s →+ Bin K s where
  toFun x := (hasTrace t x).choose
  map_zero' := (map_isometry s t.i).injective (by rw [(hasTrace t _).choose_spec]; simp)
  map_add' x y := (map_isometry s t.i).injective (by
    rw [map_add, (hasTrace t _).choose_spec, (hasTrace t _).choose_spec,
      (hasTrace t _).choose_spec]
    simp [map_add, Finset.sum_add_distrib])

lemma map_trace (x : Bin L s) :
    map s t.i (trace t x) = ∑ j ∈ Finset.range t.d, map s (t.deck j) x :=
  (hasTrace t x).choose_spec

lemma continuous_trace : Continuous (trace (s := s) t) := by
  rw [(map_isometry s t.i).isEmbedding.isInducing.continuous_iff]
  simp_rw [Function.comp_def, map_trace]
  exact Finset.induction_on (Finset.range t.d)
    (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun j u hj ih => by simp only [Finset.sum_insert hj]; exact (continuous_map s (t.deck j)).add ih)

lemma ψ_trace (x : Bin L s) : ψ (trace t x) = ψ x := by
  rw [ψ_rows, ψ_rows]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [B.ψ_def, B.ψ_def]
  apply congrArg
  apply t.trace_eq
  rw [← at_map, map_trace, map_sum]
  simp only [at_map, t.deckB]

lemma trace_mul (x : Bin L s) (y : Bin K s) :
    trace t (x * map s t.i y) = trace t x * y := by
  apply (map_isometry s t.i).injective
  simp [map_trace, Finset.sum_mul, deck_fix]

lemma trace_job (x : Bin L s) : trace t (map s t.job x) = trace t x := by
  apply (map_isometry s t.i).injective
  calc
    _ = map s t.job (map s t.i (trace t x)) := by
      rw [map_trace, map_trace, map_sum]
      simp only [deck_iterate, ← Function.iterate_succ_apply,
        ← Function.iterate_succ_apply']
    _ = _ := job_fix t _

lemma ψ_job (x : Bin L s) : ψ (map s t.job x) = ψ x := by
  rw [← ψ_trace t, trace_job, ψ_trace]

end Bin

open Bin

variable {t : Flight K L} {a b : L}

lemma Rod.trace_one (r : Rod t) : trace t (diag s r.e) = 1 := by
  apply (map_isometry s t.i).injective
  simp only [map_trace, map_diag, ← map_sum, r.total, map_one]

lemma Crossed.trace_basis (h : Crossed t a b) {i} (hi : i < t.d) :
    trace t (diag s a * map s (t.deck i) (diag s b)) = if i = 0 then 1 else 0 := by
  apply (map_isometry s t.i).injective
  rw [map_trace, map_diag, ← map_mul]
  simp only [map_diag, ← map_sum, h i hi]
  split <;> simp

lemma Crossed.reconstruct (h : Crossed t a b) (x : Bin L s) :
    ∑ j ∈ Finset.range t.d, map s (t.deck j) (diag s a) *
      map s t.i (trace t (x * map s (t.deck j) (diag s b))) = x := by
  simp_rw [map_trace, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ Finset.range t.d, map s (t.deck i) x *
        map s t.i (trace t (diag s a * map s (t.deck i) (diag s b))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_left_comm, map_mul, ← deck_add, add_comm i j, deck_add]
    _ = ∑ i ∈ Finset.range t.d, if i = 0 then x else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h.trace_basis (Finset.mem_range.mp hi)]
      split
      · subst i; rw [deck_zero, map_one, mul_one]
      · rw [map_zero, mul_zero]
    _ = x := by simp [t.prime.pos]

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Lift -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open Bin

def liftLattice (t : Flight K L) (b : L) (A : AddSubgroup (Bin K s)) :
          AddSubgroup (Bin L s) where
        carrier := {x | ∀ j < t.d, trace t (x * map s (t.deck j) (diag s b)) ∈ A}
        zero_mem' := by simp
  /- -/ add_mem' hx hy j hj := by rw [add_mul, map_add]; exact A.add_mem (hx j hj) (hy j hj)
        neg_mem' hx j hj := by rw [neg_mul,map_neg]; exact A.neg_mem (hx j hj)

variable {t : Flight K L} {a b : L}
    {A : AddSubgroup (Bin K s)}

lemma job_mem_lift {x : Bin L s} (hx : x ∈ liftLattice t b A) :
    map s t.job x ∈ liftLattice t b A := by
  intro j hj
  obtain ⟨k,hk,e⟩ : ∃ k < t.d, t.deck j = t.deck (1+k) := by
    cases j with
    | zero =>
      exact ⟨t.d - 1, by omega, by rw [Nat.add_sub_of_le hj, t.deck_d, t.deck_zero]⟩
    | succ j => exact ⟨j, by omega, by rw [add_comm]⟩
  rw [e, deck_add, t.deck_one, ← map_mul, trace_job]
  exact hx k hk

lemma Crossed.mem_lift (h : Crossed t a b) {y : Bin K s} (hy : y ∈ A) :
    diag s a * map s t.i y ∈ liftLattice t b A := by
  intro j hj
  rw [mul_right_comm, trace_mul, h.trace_basis hj]
  split
  · rwa [one_mul]
  · rw [zero_mul]; exact A.zero_mem

lemma Crossed.mem_lift_deck (h : Crossed t a b) {y : Bin K s} (hy : y ∈ A) (j : ℕ) :
    map s (t.deck j) (diag s a) * map s t.i y ∈ liftLattice t b A := by
  induction j with
  | zero => rw [deck_zero]; exact h.mem_lift hy
  | succ j ih =>
    have := job_mem_lift ih
    rw [map_mul, job_fix] at this
    rwa [show j+1 = 1+j from add_comm .., deck_add, t.deck_one]

lemma Crossed.thick (h : Crossed t a b) (hA : Thick A) : Thick (liftLattice t b A) := by
  have hn : (liftLattice t b A : Set (Bin L s)) ∈ 𝓝 0 := by
    change ∀ᶠ x in 𝓝 0, ∀ j ∈ Set.Iio t.d, trace t (x * map s (t.deck j) (diag s b)) ∈ A
    refine (eventually_all_finite (Set.finite_Iio _)).mpr fun j _ => ?_
    have c := ((continuous_trace t).comp
      (continuous_id.mul_const (map s (t.deck j) (diag s b)))).tendsto 0
    simp only [Function.comp_apply,id_eq,zero_mul,map_zero] at c
    exact c hA.nhd
  refine ⟨hn, ?_⟩
  have := isCompact_iff_compactSpace.mp hA.compact
  let f (y : Fin t.d → A) := ∑ j, map s (t.deck j.val) (diag s a) * map s t.i (y j)
  have hc : Continuous f := by
    unfold f
    exact Finset.induction_on (Finset.univ : Finset (Fin t.d))
      (by simp only [Finset.sum_empty]; exact continuous_const)
      (fun j u hj ih => by simp only [Finset.sum_insert hj]; exact (continuous_const.mul ((continuous_map s t.i).comp (continuous_subtype_val.comp (continuous_apply j)))).add ih)
  refine (isCompact_range hc).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ hn)) fun x hx => ?_
  refine ⟨fun j => ⟨_, hx _ j.isLt⟩, ?_⟩
  have e := h.reconstruct x
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

def Rod.lift (r : Rod t) (C : Carpet K s) : Carpet L s where
  warp := liftLattice t r.f C.warp
  weft := liftLattice t r.e C.weft
  thickWarp := r.crossed.1.thick C.thickWarp
  thickWeft := r.crossed.2.thick C.thickWeft
  dual x := by
    constructor
    · intro hx y hy
      rw [← r.crossed.2.reconstruct y, Finset.mul_sum, character_sum]
      refine Finset.prod_eq_one fun j hj => ?_
      rw [← ψ_trace t, ← mul_assoc, trace_mul]
      exact (C.dual _).mp (hx _ (Finset.mem_range.mp hj)) _ (hy _ (Finset.mem_range.mp hj))
    intro h j hj
    refine (C.dual _).mpr fun y hy => ?_
    rw [← trace_mul, ψ_trace, mul_assoc]
    exact h _ (r.crossed.2.mem_lift_deck hy _)


structure Links (r : Rod t) (A : AddSubgroup (Bin K s))
    (D : AddSubgroup (Bin L s)) : Prop where
  job_mem {y} : y ∈ D → map s t.job y ∈ D
  lift_mem {x} : x ∈ A → diag s r.e * map s t.i x ∈ D
  cover {z} : z ∈ D → ∃ x ∈ A, ∃ y ∈ D,
    diag s r.e * map s t.i x + (map s t.job y - y) = z

lemma Crossed.links (h : Crossed t a b) (r : Rod t) (n : ℕ)
    (hn : r.e = a + n • (t.job a - a)) :
    Links r A (liftLattice t b A) := by
  have one {x : Bin K s} (hx : x ∈ A) (j : ℕ) :
      ∃ y ∈ liftLattice t b A, diag s r.e * map s t.i x + (map s t.job y - y) =
        map s (t.deck j) (diag s a) * map s t.i x := by
    induction j with
    | zero =>
      refine ⟨_, neg_mem (nsmul_mem (h.mem_lift hx) n), ?_⟩
      rw [deck_zero, hn, map_add, map_nsmul, map_sub, map_neg, map_nsmul, map_mul, job_fix,
        map_diag]
      simp only [nsmul_eq_mul]
      ring
    | succ j ih =>
      obtain ⟨y,hy,e⟩ := ih
      refine ⟨_, add_mem hy (h.mem_lift_deck hx j), ?_⟩
      rw [map_add,map_mul,job_fix,show j+1 = 1+j from add_comm .., deck_add, t.deck_one]
      linear_combination e
  refine ⟨fun h => job_mem_lift h, fun {x} hx => ?_, fun {z} hz => ?_⟩
  · obtain ⟨y,hy,e⟩ := one hx 0
    rw [eq_sub_of_add_eq e]
    exact sub_mem (h.mem_lift_deck hx 0) (sub_mem (job_mem_lift hy) hy)
  choose y hy he using fun j : Fin t.d => one (hz _ j.isLt) j
  refine ⟨_, A.sum_mem (fun j (_ : j ∈ (Finset.univ : Finset (Fin _))) => hz _ j.isLt),
    ∑ j, y j, AddSubgroup.sum_mem _ (fun j _ => hy j), ?_⟩
  rw [map_sum, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [he]
  have e := h.reconstruct z
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

lemma Rod.links_warp (r : Rod t) (C : Carpet K s) :
    Links r C.warp (r.lift C).warp :=
  r.crossed.1.links r 0 (by simp)

lemma Rod.links_weft (r : Rod t) (C : Carpet K s) :
    Links r C.weft (r.lift C).weft := by
  obtain ⟨n,hn⟩ := r.turn
  exact r.crossed.2.links r n hn

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Haar -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Pad
open Amp

def flat (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] : Amp X :=
  haar (Multiplicative X)

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y]

lemma flat_prod : flat (X × Y) = (flat X).prod (flat Y) := by
  have h := (avg_haar (G := Multiplicative X)).prod (avg_haar (G := Multiplicative Y))
  rw [Subgroup.top_prod_top] at h
  exact (avg_haar (G := Multiplicative (X × Y))).unique h

lemma flat_pair {f : X × Y → ℂ} (hf : Continuous f) :
    flat (X × Y) f = flat X (fun x => flat Y (fun y => f (x,y))) := by
  rw [flat_prod, prod_apply _ _ hf]

lemma flat_add (x : X) {f : X → ℂ} (hf : Continuous f) :
    flat X (fun y => f (x+y)) = flat X f := by
  have h := point_mul_apply (Multiplicative.ofAdd x)
    (haar (Multiplicative X)) (G := Multiplicative X) (f := f) hf
  rw [avg_haar.left _ (Subgroup.mem_top _)] at h
  exact h.symm

lemma flat_add' (x : X) {f : X → ℂ} (hf : Continuous f) :
    flat X (fun y => f (y+x)) = flat X f := by
  simpa only [add_comm x] using flat_add x hf

lemma flat_mass : (flat X).mass = 1 := (avg_haar (G := Multiplicative X)).mass

lemma flat_const (z : ℂ) : flat X (fun _ => z) = z := by
  rw [eval_const, flat_mass, one_mul]

lemma flat_mirror : (flat X).mirror = flat X :=
  (avg_haar (G := Multiplicative X)).mirror_eq

lemma flat_bound : (flat X).Bound 1 Set.univ :=
  bound_haar (G := Multiplicative X)

lemma flat_congr {f g : X → ℂ} (h : ∀ x, f x = g x) : flat X f = flat X g :=
  congrArg _ (funext h)

lemma flat_value {f : X → ℂ} {z : ℂ} (h : ∀ x, f x = z) : flat X f = z :=
  (flat_congr h).trans (flat_const z)

lemma eventual_all {I Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {l : Filter I} {P : I → Z → Prop}
    (h : ∀ z, ∀ᶠ w : I × Z in l ×ˢ 𝓝 z, P w.1 w.2) :
    ∀ᶠ i in l, ∀ z, P i z := by
  have e : ∀ᶠ w : I × Z in l ×ˢ (𝓝ˢ Set.univ), P w.1 w.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun z _ => h z
  exact e.curry.mono fun _ hz z => hz.self_of_nhdsSet z (Set.mem_univ z)

lemma flat_tendsto {I : Type*} {l : Filter I} {F : I → X → ℂ} {g : X → ℂ}
    (hc : ∀ i, Continuous (F i)) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun z => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun i => flat X (F i)) l (𝓝 (flat X g)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have e : ∀ᶠ i in l, ∀ x, dist (F i x) (g x) ≤ ε/2 := by
    apply eventual_all
    intro x
    have t := (h x).dist ((hg.tendsto x).comp tendsto_snd)
    rw [dist_self] at t
    exact t.eventually (ge_mem_nhds (half_pos he))
  filter_upwards [e] with i hi
  have z := flat_bound.dist (hc i) hg (half_pos he).le (fun x _ => hi x)
  rw [one_mul] at z
  exact z.trans_lt (half_lt_self he)

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Tilt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Pad

variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup W]

def Tilt (p : ℕ) (F L : X → Y) : Prop :=
  ∀ (s : ℕ) (x d : X), ∃ e : Y, F (x+s • d) = F x + s • (L d + p • e)

variable {p : ℕ} {F L : X → Y}

lemma Tilt.linear (f : X →+ Y) : Tilt p f f :=
  fun _ _ _ => ⟨0, by simp⟩

lemma Tilt.of_add (h : ∀ x y, F (x+y) = F x + F y) : Tilt p F F := by
  have h0 : F 0 = 0 := by simpa using (h 0 0).symm
  exact Tilt.linear ⟨⟨F, h0⟩, h⟩

lemma Tilt.ident : Tilt p (fun x : X => x) (fun x => x) :=
  .of_add fun _ _ => rfl

lemma Tilt.const (y : Y) : Tilt p (fun _ : X => y) (fun _ => 0) :=
  fun _ _ _ => ⟨0, by simp⟩

lemma Tilt.add {G M : X → Y} (h : Tilt p F L) (h' : Tilt p G M) :
    Tilt p (fun x => F x + G x) (fun x => L x + M x) := by
  intro s x d
  obtain ⟨e, he⟩ := h s x d
  obtain ⟨e', he'⟩ := h' s x d
  refine ⟨e+e', ?_⟩
  dsimp only
  rw [he, he']
  simp only [smul_add]
  ac_rfl

lemma Tilt.pair {G M : X → Z} (h : Tilt p F L) (h' : Tilt p G M) :
    Tilt p (fun x => (F x, G x)) (fun x => (L x, M x)) := by
  intro s x d
  obtain ⟨e, he⟩ := h s x d
  obtain ⟨e', he'⟩ := h' s x d
  exact ⟨(e,e'), Prod.ext he he'⟩

lemma Tilt.change_linear {M : X → Y} (h : Tilt p F L) (e : ∀ x, L x = M x) :
    Tilt p F M :=
  funext e ▸ h

lemma Tilt.small {G M : X → Z} (h : Tilt p F L) (h' : Tilt p G M)
    (b : Y →+ Z →+ W) (hb : ∀ y z, ∃ w, b y z = p • w) :
    Tilt p (fun x => b (F x) (G x)) (fun _ => 0) := by
  intro s x d
  obtain ⟨_, he⟩ := h s x d
  obtain ⟨_, he'⟩ := h' s x d
  dsimp only
  rw [he, he']
  generalize (L d + _) = y
  generalize (M d + _) = z
  obtain ⟨u, hu⟩ := hb (F x) z
  obtain ⟨v, hv⟩ := hb y (G x + s • z)
  exact ⟨u+v, by
    rw [map_add b, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.smul_apply, hv,
      map_add, map_nsmul, hu, zero_add, smul_add p, smul_add, add_assoc]⟩

def Contract (p : ℕ) (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ x, Tendsto (fun z : ℕ × X => p ^ z.1 • z.2) (atTop ×ˢ 𝓝 x) (𝓝 0)

variable [TopologicalSpace X] [TopologicalSpace Y]

lemma Contract.prod (h : Contract p X) (h' : Contract p Y) : Contract p (X × Y) := by
  intro z
  exact ((h z.1).comp (tendsto_fst.prodMk ((continuous_fst.tendsto z).comp tendsto_snd))).prodMk_nhds
    ((h' z.2).comp (tendsto_fst.prodMk ((continuous_snd.tendsto z).comp tendsto_snd)))

variable [IsTopologicalAddGroup X] [CompactSpace X]
    [IsTopologicalAddGroup Y] [CompactSpace Y]

lemma Tilt.blur (h : Tilt p F L) (hc : Continuous F)
    (hs : Function.Surjective L) (n : ℕ) {f : Y → ℂ} (hf : Continuous f) :
    flat X (fun x => flat Y (fun z => f (F x + p^n • z))) = flat Y f := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, one_smul]
    exact flat_value fun _ => flat_add _ hf
  | succ n ih =>
    let g (y : Y) := flat Y (fun z => f (y + p^(n+1) • z))
    have hadd : Continuous (fun z : Y × Y => z.1 + p^(n+1) • z.2) := by fun_prop
    have hg : Continuous g := (flat Y).continuous (hf.comp hadd)
    have vol : flat Y g = flat Y f := by
      unfold g
      rw [Amp.swap _ _ (by fun_prop)]
      exact flat_value fun _ => flat_add' _ hf
    rw [← vol, ← ih hg, Amp.swap (F := fun x z => g (F x + p^n • z)) _ _ (by fun_prop)]
    symm
    refine flat_value fun z => ?_
    obtain ⟨d, rfl⟩ := hs z
    change _ = flat X (fun x => g (F x))
    rw [← flat_add' (p^n • d) (f := fun x => g (F x)) (by fun_prop)]
    refine flat_congr fun x => ?_
    obtain ⟨e, he⟩ := h (p^n) x d
    rw [he, smul_add, ← mul_smul, ← pow_succ, ← add_assoc]
    generalize (F x + _) = y
    unfold g
    rw [← flat_add e (by fun_prop)]
    exact flat_congr fun z => by rw [smul_add, add_assoc]

lemma Tilt.eval (h : Tilt p F L) (hy : Contract p Y) (hc : Continuous F)
    (hs : Function.Surjective L) {f : Y → ℂ} (hf : Continuous f) :
    flat X (fun x => f (F x)) = flat Y f := by
  have tend : Tendsto (fun n => flat (X × Y) (fun z => f (F z.1 + p^n • z.2))) atTop
      (𝓝 (flat (X × Y) (fun z => f (F z.1)))) := by
    refine flat_tendsto (by intros; fun_prop) (by fun_prop) fun z => ?_
    apply (hf.tendsto _).comp
    have a := (hc.comp continuous_fst).tendsto z
    have b := (hy z.2).comp (tendsto_fst.prodMk ((continuous_snd.tendsto z).comp tendsto_snd))
    have t := (a.comp tendsto_snd).add b
    rw [add_zero] at t
    exact t
  simp (disch := fun_prop) only [flat_pair, flat_const, h.blur hc hs _ hf] at tend
  exact tendsto_nhds_unique tend tendsto_const_nhds

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Grid -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open scoped Matrix

abbrev Mat (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :=
  Matrix (Fin 2) (Fin 2) (Bin K s)

lemma openEmbedding_mat : IsOpenEmbedding (GL2.mat (R := Bin K s)) := by
  have hu : IsOpenEmbedding (Units.val (α := Bin K s)) := Units.isOpenEmbedding_val
  have hdet : Continuous (Matrix.det : Mat K s → Bin K s) := continuous_id.matrix_det
  have hr : Set.range (GL2.mat (R := Bin K s)) = Matrix.det ⁻¹' Set.range (Units.val (α := Bin K s)) := by
    ext M
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨GL2.det g, by rw [← GL2.det_mat]⟩
    · rintro ⟨u, hu'⟩
      refine ⟨⟨M 0 0, M 0 1, M 1 0, M 1 1, ?_⟩, ?_⟩
      · rw [← Matrix.det_fin_two, ← hu']; exact u.isUnit
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hopen : IsOpen (Set.range (GL2.mat (R := Bin K s))) := hr ▸ hu.isOpen_range.preimage hdet
  let v : Set.range (GL2.mat (R := Bin K s)) → GL2 (Bin K s) := fun z => z.property.choose
  have w (z : Set.range (GL2.mat (R := Bin K s))) : GL2.mat (v z) = z.1 := z.property.choose_spec
  have ha : Continuous (fun z => (v z).a) := by simpa [← GL2.mat_00, w] using continuous_subtype_val.matrix_elem 0 0
  have hb : Continuous (fun z => (v z).b) := by simpa [← GL2.mat_01, w] using continuous_subtype_val.matrix_elem 0 1
  have hc : Continuous (fun z => (v z).c) := by simpa [← GL2.mat_10, w] using continuous_subtype_val.matrix_elem 1 0
  have hd : Continuous (fun z => (v z).d) := by simpa [← GL2.mat_11, w] using continuous_subtype_val.matrix_elem 1 1
  have hdu : Continuous (fun z => GL2.det (v z)) :=
    hu.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def, ← GL2.det_mat, w] using hdet.comp continuous_subtype_val)
  have hi : Continuous (fun z => GL.invdet (v z)) := Units.continuous_val.comp hdu.inv
  have cv : Continuous v := GL.embedding_coords.continuous_iff.mpr (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk hi))))
  have hemb : IsEmbedding (GL2.mat (R := Bin K s)) :=
    IsEmbedding.subtypeVal.comp (.of_leftInverse (fun x => GL2.mat_injective (w ⟨GL2.mat x, x, rfl⟩)) cv
      (GL2.continuous_mat.subtype_mk _))
  exact ⟨hemb, hopen⟩

namespace Carpet

variable (C : Carpet K s)

def cell (i j : Fin 2) := if i = 0 ∧ j = 1 then C.weft else C.warp

lemma thick (i j) : Thick (C.cell i j) := by
  rw [cell]
  split
  · exact C.thickWeft
  · exact C.thickWarp

def grid : AddSubgroup (Mat K s) where
        carrier := {x | ∀ i j, x i j ∈ C.cell i j}
        zero_mem' _ _ := zero_mem _
  /- -/ add_mem' hx hy i j := add_mem (hx i j) (hy i j)
        neg_mem' hx i j := neg_mem (hx i j)

lemma mem_grid (x : Mat K s) : x ∈ C.grid ↔ ∀ i j, x i j ∈ C.cell i j := by rfl

lemma entry (x : C.grid) (i j) : x.val i j ∈ C.cell i j :=
  (C.mem_grid _).mp x.property i j

lemma nhd_grid : (C.grid : Set (Mat K s)) ∈ 𝓝 0 := by
  change ∀ᶠ x : Mat K s in 𝓝 0, ∀ i j, x i j ∈ C.cell i j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have c : Continuous (fun x : Mat K s => x i j) := by fun_prop
  exact (c.tendsto 0) (C.thick i j).nhd

instance : CompactSpace C.grid :=
  isCompact_iff_compactSpace.mp
    (show IsCompact (C.grid : Set (Mat K s)) from
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => (C.thick i j).compact)

lemma contract : Contract (pitch s) C.grid := by
  intro x
  rw [tendsto_subtype_rng]
  change Tendsto (fun z : ℕ × C.grid => pitch s ^ z.1 • z.2.val) _ (𝓝 0)
  simp_rw [← Nat.cast_smul_eq_nsmul (Bin K s), Nat.cast_pow]
  have h := ((tendsto_pitch K s).comp tendsto_fst).smul
    ((continuous_subtype_val.tendsto x).comp tendsto_snd)
  rwa [zero_smul] at h

def Clip (β : Bin K s) : Prop :=
  ∀ x y : C.grid, ∃ z : C.grid, β • (x.val*y.val) = pitch s • z.val

lemma eventually_clip : ∀ᶠ β in 𝓝 0, C.Clip β := by
  let u := (pitch_unit K s).unit
  have h : ∀ᶠ β in 𝓝 (0 : Bin K s), ∀ z : C.grid × C.grid,
      ((u⁻¹).val * β) • (z.1.val * z.2.val) ∈ C.grid := by
    apply eventual_all
    intro z
    rw [← nhds_prod_eq]
    have hc : Continuous (fun v : Bin K s × C.grid × C.grid =>
        ((u⁻¹).val * v.1) • (v.2.1.val * v.2.2.val)) := by fun_prop
    have ht := hc.tendsto (0,z)
    simp only [mul_zero, zero_smul] at ht
    exact ht C.nhd_grid
  refine h.mono fun β hβ x y => ⟨⟨_, hβ (x,y)⟩, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (Bin K s)]
  change _ = u.val • (((u⁻¹).val * β) • (x.val * y.val))
  rw [← mul_smul, ← mul_assoc, Units.mul_inv, one_mul]

variable {C} {β : Bin K s}

lemma Clip.mem (h : C.Clip β) (x y : C.grid) : β • (x.val*y.val) ∈ C.grid := by
  obtain ⟨z, he⟩ := h x y
  rw [he]
  exact nsmul_mem z.property _

def Clip.times (h : C.Clip β) (x y : C.grid) : C.grid :=
  ⟨_, h.mem x y⟩

lemma Clip.val_times (h : C.Clip β) (x y : C.grid) :
    (h.times x y).val = β • (x.val*y.val) := by rfl

lemma Clip.continuous_times (h : C.Clip β) :
    Continuous (fun z : C.grid × C.grid => h.times z.1 z.2) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, Clip.val_times]
  fun_prop

lemma Clip.tilt {X : Type*} [AddCommGroup X] {f g F G : X → C.grid}
    (h : C.Clip β) (hf : Tilt (pitch s) f F) (hg : Tilt (pitch s) g G) :
    Tilt (pitch s) (fun x => h.times (f x) (g x)) (fun _ => 0) := by
  let b : C.grid →+ C.grid →+ C.grid :=
    { toFun := fun x =>
        { toFun := h.times x
          map_zero' := Subtype.ext (by simp [Clip.val_times])
          map_add' := fun y z => Subtype.ext (by simp [Clip.val_times,mul_add]) }
      map_zero' := AddMonoidHom.ext fun x => Subtype.ext
        (show (h.times 0 x).val = 0 by simp [Clip.val_times])
      map_add' := fun x y => AddMonoidHom.ext fun z => Subtype.ext
        (show (h.times (x+y) z).val = (h.times x z + h.times y z).val by
          simp [Clip.val_times,add_mul]) }
  refine hf.small hg b fun x y => ?_
  obtain ⟨z,e⟩ := h x y
  exact ⟨z, Subtype.ext e⟩

end Carpet

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Surface -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open GL2

structure Surface (C : Carpet K s) where
  u : (Bin K s)ˣ
  safe (x : C.grid) : 1 + u.val • x.val ∈ Set.range mat
  clip : C.Clip u.val

lemma eventually_surface (C : Carpet K s) :
    ∀ᶠ b in 𝓝 (0 : Bin K s), IsUnit b → ∃ S : Surface C, S.u.val = b := by
  have h : ∀ᶠ b in 𝓝 (0 : Bin K s), ∀ x : C.grid, 1 + b • x.val ∈ Set.range mat := by
    apply eventual_all
    intro x
    rw [← nhds_prod_eq]
    have hc : Continuous (fun z : Bin K s × C.grid => 1 + z.1 • z.2.val) := by fun_prop
    apply hc.tendsto (0,x)
    exact openEmbedding_mat.isOpen_range.mem_nhds ⟨1, by simp⟩
  filter_upwards [h,C.eventually_clip] with b safe clip hb
  exact ⟨⟨hb.unit, safe, clip⟩, rfl⟩

namespace Surface

variable {C : Carpet K s} (S : Surface C)

def row (x : C.grid) : GL2 (Bin K s) :=
  (S.safe x).choose

lemma mat_row (x : C.grid) : mat (S.row x) = 1 + S.u.val • x.val :=
  (S.safe x).choose_spec

lemma continuous_row : Continuous S.row := by
  rw [openEmbedding_mat.isInducing.continuous_iff]
  simp only [Function.comp_def, mat_row]
  fun_prop

def col (x y : C.grid) : C.grid := x + y + S.clip.times x y

lemma continuous_col :
    Continuous (fun z : C.grid × C.grid => S.col z.1 z.2) := by
  exact (continuous_fst.add continuous_snd).add S.clip.continuous_times

lemma tilt_col {X : Type*} [AddCommGroup X] {f g F G : X → C.grid}
    (hf : Tilt (pitch s) f F) (hg : Tilt (pitch s) g G) :
    Tilt (pitch s) (fun x => S.col (f x) (g x)) (fun x => F x + G x) :=
  ((hf.add hg).add (S.clip.tilt hf hg)).change_linear fun _ => add_zero _

lemma flat_col (x : C.grid) {f : C.grid → ℂ} (hf : Continuous f) :
    flat C.grid (fun y => f (S.col x y)) = flat C.grid f := by
  have hc : Continuous (fun y => S.col x y) := by
    rw [continuous_induced_rng]
    simp only [Function.comp_def, col, AddSubgroup.coe_add, Carpet.Clip.val_times]
    fun_prop
  exact (S.tilt_col (Tilt.const x) Tilt.ident).eval C.contract hc
    (fun y => ⟨y, zero_add _⟩) hf

lemma row_col (x y : C.grid) : S.row (S.col x y) = S.row x * S.row y := by
  apply mat_injective
  simp [map_mul,mat_row,col,Carpet.Clip.val_times]
  rw [mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm]
  simp only [add_assoc]

def χ (x : C.grid) : ℂ := Bin.ψ ((S.u⁻¹).val * x.val 0 1)

lemma continuous_χ : Continuous S.χ := by
  exact Bin.continuous_ψ.comp (continuous_const.mul (continuous_subtype_val.matrix_elem _ _))

lemma norm_χ (x : C.grid) : ‖S.χ x‖ = 1 := Bin.norm_ψ _

lemma χ_add (x y : C.grid) : S.χ (x+y) = S.χ x * S.χ y := by
  simp [χ, mul_add, AddChar.map_add_eq_mul]

lemma χ_times (x y : C.grid) : S.χ (S.clip.times x y) = 1 := by
  rw [χ, Carpet.Clip.val_times, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    Units.inv_mul, one_mul, Matrix.mul_apply, Fin.sum_univ_two, AddChar.map_add_eq_mul]
  have h1 := (C.dual _).mp (show _ ∈ C.warp from C.entry x 0 0) _ (C.entry y 0 1)
  have h2 := (C.dual _).mp (show _ ∈ C.warp from C.entry y 1 1) _ (C.entry x 0 1)
  rw [h1, one_mul, mul_comm, h2]

lemma χ_col (x y : C.grid) : S.χ (S.col x y) = S.χ x * S.χ y := by
  rw [col,χ_add,χ_add,χ_times,mul_one]

def shift : GL2 (Bin K s) := diagA (S.u * S.u)


def chart (x : C.grid) : GL2 (Bin K s) :=
  S.shift⁻¹ * S.row x * S.shift

lemma chart_col (x y : C.grid) : S.chart (S.col x y) = S.chart x * S.chart y := by
  simp only [chart,row_col,mul_assoc,mul_inv_cancel_left]

lemma continuous_chart : Continuous S.chart := by
  exact (continuous_const.mul S.continuous_row).mul continuous_const

lemma chart_entries (x : C.grid) :
    (S.chart x).a = 1 + S.u.val * x.val 0 0 ∧
    (S.chart x).b = (S.u⁻¹).val * x.val 0 1 ∧
    (S.chart x).c = S.u.val ^ 3 * x.val 1 0 ∧
    (S.chart x).d = 1 + S.u.val * x.val 1 1 := by
  simp only [chart,shift, ← map_inv, mul_a, mul_b, mul_c, mul_d, diagA_a, diagA_b,
    diagA_c, diagA_d, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  simp only [← mat_00, ← mat_01, ← mat_10, ← mat_11, mat_row,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [mul_right_comm, Units.inv_mul, one_mul]; rfl
  · simp [mul_assoc]
  · simp
    ring

lemma χ_chart (x : C.grid) : S.χ x = Bin.ψ (S.chart x).b := by
  rw [(S.chart_entries x).2.1]; rfl

lemma covers :
    ∀ᶠ g in 𝓝 (1 : GL2 (Bin K s)), ∃ x, S.chart x = g ∧ S.χ x = 1 := by
  let q (g : GL2 (Bin K s)) := (S.u⁻¹).val • (mat (S.shift * g * S.shift⁻¹) - 1)
  have h : Tendsto q (𝓝 1) (𝓝 0) := by
    have hc1 : Continuous (fun g : GL2 (Bin K s) => S.shift * g * S.shift⁻¹) := by fun_prop
    have hc2 : Continuous (fun g : GL2 (Bin K s) => mat (S.shift * g * S.shift⁻¹) - 1) :=
      (GL2.continuous_mat.comp hc1).sub continuous_const
    have hc : Continuous q := (continuous_const_smul (S.u⁻¹).val).comp hc2
    have := hc.tendsto 1
    simpa only [q, mul_one, mul_inv_cancel, map_one, sub_self, smul_zero] using this
  have hb := (continuous_b (R := Bin K s)).tendsto 1
  rw [one_b] at hb
  filter_upwards [h C.nhd_grid, hb (Metric.closedBall_mem_nhds _ zero_lt_one)] with g hg b
  let x : C.grid := ⟨q g,hg⟩
  have he : S.row x = S.shift * g * S.shift⁻¹ := by
    apply mat_injective
    rw [mat_row]
    unfold x q
    rw [← mul_smul, Units.mul_inv, one_smul, add_sub_cancel]
  have e : S.chart x = g := by simp [chart, he, mul_assoc]
  exact ⟨x, e, by rw [χ_chart,e]; exact Bin.ψ_small (by simpa using b)⟩

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Test -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

def aim (x : C.grid) := Bin.postG (S.chart x)

lemma continuous_aim : Continuous S.aim := Bin.continuous_postG.comp S.continuous_chart

lemma aim_col (x y : C.grid) : S.aim (S.col x y) = S.aim x * S.aim y := by
  rw [aim,chart_col,map_mul]; rfl

def W : Amp (GL2 (Ade K)) :=
  ((flat C.grid).weigh (fun x => star (S.χ x))).push S.aim

lemma eval (hf : Continuous f) :
    S.W f = flat C.grid (fun x => star (S.χ x) * f (S.aim x)) := by
  rw [W, push_apply _ S.continuous_aim hf,
    weigh_apply _ (show Continuous (fun x => star (S.χ x)) from S.continuous_χ.star)
      (show Continuous (fun x => f (S.aim x)) from hf.comp S.continuous_aim)]

lemma χ_unit (x : C.grid) : S.χ x * star (S.χ x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_χ]; simp

lemma untwist (x : C.grid) (hf : Continuous f) :
    S.χ x * S.W (fun g => f ((S.aim x)⁻¹ * g)) = S.W f := by
  have h1 : Continuous (fun g => f ((S.aim x)⁻¹ * g)) := hf.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun y => star (S.χ y) * f ((S.aim x)⁻¹ * S.aim y)) :=
    S.continuous_χ.star.mul (hf.comp (continuous_const.mul S.continuous_aim))
  have h3 : Continuous (fun y => S.χ x * (star (S.χ y) * f ((S.aim x)⁻¹ * S.aim y))) :=
    continuous_const.mul h2
  rw [eval _ h1, eval _ hf, ← eval_left _ _ h2, ← S.flat_col x h3]
  refine flat_congr fun y => ?_
  rw [χ_col, aim_col, inv_mul_cancel_left, star_mul',
    mul_assoc, ← mul_assoc (S.χ x), χ_unit, one_mul]

lemma eigen (x : C.grid) : point (S.aim x) * S.W = S.χ x • S.W := by
  apply Amp.ext; intro f hf
  rw [point_mul_apply _ _ hf, Amp.smul_apply]
  have h := S.untwist x (f := fun g => f (S.aim x * g)) (by fun_prop)
  simpa only [mul_inv_cancel_left] using h.symm

lemma star_eval (hf : Continuous f) :
    (star S.W) f = flat C.grid (fun x => S.χ x * f ((S.aim x)⁻¹)) := by
  rw [star_apply _ hf, eval _ (by fun_prop)]
  conv => rhs; rw [← flat_mirror, mirror_apply _ (show Continuous (fun x => S.χ x * f ((S.aim x)⁻¹)) from S.continuous_χ.mul (hf.comp S.continuous_aim.inv))]
  simp only [star_mul']

lemma star_left : star S.W * S.W = S.W := by
  apply Amp.ext; intro f hf
  rw [mul_apply _ _ hf, star_eval _ (show Continuous (fun x => S.W (fun y => f (x * y))) from S.W.continuous (hf.comp continuous_mul))]
  exact flat_value fun x => S.untwist x hf

lemma selfadj : star S.W = S.W := by
  have h := congrArg star S.star_left
  rw [star_mul, star_star, S.star_left] at h
  exact h.symm

lemma idem : S.W * S.W = S.W := by simpa only [S.selfadj] using S.star_left

lemma pair (hf : Continuous f) :
    S.W f = flat (C.grid × C.grid) (fun z =>
      S.χ z.1 * (star (S.χ z.2) * f ((S.aim z.1)⁻¹ * S.aim z.2))) := by
  have hp : Continuous (fun z : C.grid × C.grid => S.χ z.1 * (star (S.χ z.2) * f ((S.aim z.1)⁻¹ * S.aim z.2))) :=
    (S.continuous_χ.comp continuous_fst).mul ((S.continuous_χ.comp continuous_snd).star.mul
      (hf.comp ((S.continuous_aim.comp continuous_fst).inv.mul (S.continuous_aim.comp continuous_snd))))
  rw [flat_pair hp]
  symm
  refine flat_value fun x => ?_
  have h := S.untwist x hf
  have h1 : Continuous (fun g => f ((S.aim x)⁻¹ * g)) := hf.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun y => star (S.χ y) * f ((S.aim x)⁻¹ * S.aim y)) :=
    S.continuous_χ.star.mul (hf.comp (continuous_const.mul S.continuous_aim))
  rw [eval _ h1, ← eval_left _ _ h2] at h
  exact h

lemma rooted : S.W.Local (badPlaces K (s : Set Nat.Primes)ᶜ) := by
  intro f g hf hg e
  rw [eval _ hf, eval _ hg]
  exact flat_congr fun x => congrArg _ (e (Bin.rooted_postG (S.chart x)))

lemma level : ∀ᶠ g in 𝓝 1, Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) g →
    point g * S.W = S.W := by
  have ht := (continuous_map (Bin.continuous_read s (K := K))).tendsto 1
  rw [map_one] at ht
  filter_upwards [ht.eventually S.covers] with g h hg
  obtain ⟨x,hx,hχ⟩ := h
  have e : S.aim x = g := by rw [aim,hx,Bin.postG_read hg]
  rw [← e, eigen, hχ, one_smul]

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Tandem -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

structure Tandem (t : Flight K L) (C : Carpet K s) (D : Carpet L s) where
  rod : Rod t
  down : Surface C
  up : Surface D
  warp : Links rod C.warp D.warp
  weft : Links rod C.weft D.weft
  scale : Bin.map s t.i down.u.val = up.u.val
  reserve : C.Clip (Bin.diag s (t.N rod.e) * down.u.val)

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)

def mapM (s : Finset Nat.Primes) (f : K →+* L) : Mat K s →+* Mat L s :=
  (Bin.map s f).mapMatrix

lemma mat_map (f : K →+* L) (g : GL2 (Bin K s)) :
    GL2.mat (GL2.map (Bin.map s f) g) = mapM s f (GL2.mat g) :=
  GL2.mat_map g _

lemma mapM_smul (f : K →+* L) (a : Bin K s) (x : Mat K s) :
    mapM s f (a • x) = Bin.map s f a • mapM s f x :=
  Matrix.map_smulₛₗ _ _ _ (fun _ => map_mul ..) _

lemma continuous_mapM (s : Finset Nat.Primes) (f : K →+* L) : Continuous (mapM s f) :=
  continuous_id.matrix_map (Bin.continuous_map s f)

lemma mapM_fix (x : Mat K s) : mapM s t.job (mapM s t.i x) = mapM s t.i x :=
  Matrix.ext fun _ _ => job_fix t _

lemma links (i j) : Links P.rod (C.cell i j) (D.cell i j) := by
  rw [Carpet.cell,Carpet.cell]
  split
  · exact P.weft
  · exact P.warp

def spin (y : D.grid) : D.grid :=
  ⟨mapM s t.job y.val, (D.mem_grid _).mpr fun i j => (P.links i j).job_mem (D.entry y i j)⟩

lemma val_spin (y : D.grid) : (P.spin y).val = mapM s t.job y.val := by rfl

lemma spin_add (y z : D.grid) : P.spin (y+z) = P.spin y + P.spin z :=
  Subtype.ext (map_add (mapM s t.job) y.val z.val)

lemma continuous_spin : Continuous P.spin :=
  ((continuous_mapM s t.job).comp continuous_subtype_val).subtype_mk _

def stitch (x : C.grid) : D.grid :=
  ⟨diag s P.rod.e • mapM s t.i x.val,
    (D.mem_grid _).mpr fun i j => (P.links i j).lift_mem (C.entry x i j)⟩

lemma val_stitch (x : C.grid) :
    (P.stitch x).val = diag s P.rod.e • mapM s t.i x.val := by rfl

lemma stitch_add (x z : C.grid) : P.stitch (x+z) = P.stitch x + P.stitch z :=
  Subtype.ext (by simp [val_stitch])

lemma continuous_stitch : Continuous P.stitch := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, val_stitch]
  exact (continuous_const (y := diag s P.rod.e)).smul ((continuous_mapM s t.i).comp continuous_subtype_val)

lemma cover (z : D.grid) : ∃ x y, P.stitch x + (P.spin y - y) = z := by
  choose x hx y hy e using fun i j => (P.links i j).cover (D.entry z i j)
  exact ⟨⟨Matrix.of x, (C.mem_grid _).mpr hx⟩,
    ⟨Matrix.of y, (D.mem_grid _).mpr hy⟩, Subtype.ext (Matrix.ext fun i j => e i j)⟩

lemma spin_surj : Function.Surjective P.spin := by
  intro y
  have h (j : ℕ) (k l) : ((P.spin^[j] y).val k l) = (map s t.job)^[j] (y.val k l) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]; rfl
  refine ⟨P.spin^[t.d - 1] y, ?_⟩
  rw [← Function.iterate_succ_apply' P.spin, show (t.d-1).succ = t.d from Nat.sub_add_cancel t.prime.pos]
  apply Subtype.ext
  exact Matrix.ext fun i j => by rw [h,← deck_iterate,deck_d]

lemma scale_inv : map s t.i (P.down.u⁻¹).val = (P.up.u⁻¹).val :=
  congrArg (fun u : (Bin L s)ˣ => (u⁻¹).val) (show Units.map (map s t.i) P.down.u = P.up.u
    from Units.ext P.scale)

lemma scale_fixed : map s t.job P.up.u.val = P.up.u.val := by rw [← P.scale, job_fix]

lemma χ_stitch (x : C.grid) : P.up.χ (P.stitch x) = P.down.χ x := by
  change ψ ((P.up.u⁻¹).val * (diag s P.rod.e * map s t.i (x.val 0 1))) = _
  rw [← P.scale_inv, mul_left_comm, ← map_mul, ← ψ_trace t,
    trace_mul, P.rod.trace_one, one_mul]
  rfl

lemma χ_spin (y : D.grid) : P.up.χ (P.spin y) = P.up.χ y := by
  have e : map s t.job (P.up.u⁻¹).val = (P.up.u⁻¹).val := by rw [← P.scale_inv, job_fix]
  change ψ ((P.up.u⁻¹).val * map s t.job (y.val 0 1)) = _
  rw [← e, ← map_mul, ψ_job]
  rfl

lemma shift_fixed : GL2.map (map s t.job) P.up.shift = P.up.shift := by
  rw [Surface.shift,GL2.map_diagA,map_mul]
  rw [show Units.map (map s t.job) P.up.u = P.up.u from Units.ext P.scale_fixed]

lemma aim_spin (y : D.grid) :
    GL2.map (Ade.map t.job) (P.up.aim y) = P.up.aim (P.spin y) := by
  have h : GL2.map (map s t.job) (P.up.row y) = P.up.row (P.spin y) :=
    GL2.mat_injective (by
      rw [mat_map, Surface.mat_row, map_add, map_one, mapM_smul, P.scale_fixed,
        Surface.mat_row, val_spin])
  simp only [Surface.aim, Surface.chart, map_postG, map_mul, map_inv, P.shift_fixed, h]

lemma stable : P.up.W.push (GL2.map (Ade.map t.job)) = P.up.W := by
  apply Amp.ext; intro f hf
  have hmap : Continuous (GL2.map (Ade.map t.job)) := GL2.continuous_map (Ade.continuous_map t.job)
  have hfs : Continuous (fun y => star (P.up.χ y) * f (P.up.aim y)) :=
    P.up.continuous_χ.star.mul (hf.comp P.up.continuous_aim)
  rw [Amp.push_apply _ hmap hf, Surface.eval _ (show Continuous (fun x => f (GL2.map (Ade.map t.job) x)) from hf.comp hmap), Surface.eval _ hf]
  conv =>
    rhs
    rw [← (Tilt.of_add P.spin_add).eval D.contract P.continuous_spin P.spin_surj hfs]
  simp_rw [P.aim_spin, P.χ_spin]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Round -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)



def tail (x : C.grid) : C.grid :=
  if t.d = 2 then x else P.reserve.times x x

def round (x : C.grid) : C.grid :=
  x + P.down.clip.times (P.tail x) x

lemma χ_round (x : C.grid) : P.down.χ (P.round x) = P.down.χ x := by
  rw [round,Surface.χ_add,Surface.χ_times,mul_one]

lemma continuous_tail : Continuous P.tail := by
  unfold tail; split
  · exact continuous_id
  · rw [continuous_induced_rng]
    simp only [Function.comp_def, Carpet.Clip.val_times]
    fun_prop

lemma continuous_round : Continuous P.round := by
  have htail := P.continuous_tail
  rw [continuous_induced_rng]
  simp only [Function.comp_def, round, AddSubgroup.coe_add, Carpet.Clip.val_times]
  fun_prop

lemma tilt_round : Tilt (pitch s) P.round (fun x => x) := by
  have ht : ∃ f, Tilt (pitch s) P.tail f := by
    unfold tail; split
    · exact ⟨_, .ident⟩
    · exact ⟨_, P.reserve.tilt .ident .ident⟩
  obtain ⟨_, h⟩ := ht
  exact (Tilt.ident.add (P.down.clip.tilt h .ident)).change_linear fun _ => add_zero _

private def corridor {M : Type} [Field M] [NumberField M]
    (d : ℕ) (m : Bin M s) (x : Mat M s) : Mat M s :=
  1 + (x + (if d = 2 then x else m • (x*x)) * x)

private lemma raw_tail (x : C.grid) :
    P.down.u.val • (P.tail x).val =
      let y := P.down.u.val • x.val
      if t.d = 2 then y else diag s (t.N P.rod.e) • (y*y) := by
  dsimp only
  rw [tail]; split
  · rfl
  rw [Carpet.Clip.val_times, mul_smul, smul_mul_assoc, mul_smul_comm]
  exact smul_comm ..

private lemma mat_round (x : C.grid) :
    GL2.mat (P.down.row (P.round x)) =
      corridor t.d (diag s (t.N P.rod.e)) (P.down.u.val • x.val) := by
  have h := P.raw_tail x
  dsimp only at h
  rw [corridor, ← h, smul_mul_assoc, mul_smul_comm, Surface.mat_row, round]
  simp only [AddSubgroup.coe_add, Carpet.Clip.val_times, smul_add]

private lemma map_corridor (f : K →+* L) (d : ℕ) (m : Bin K s) (x : Mat K s) :
    mapM s f (corridor d m x) = corridor d (map s f m) (mapM s f x) := by
  unfold corridor; split
  · rw [map_add, map_one, map_add, map_mul]
  · rw [map_add, map_one, map_add, map_mul, mapM_smul, map_mul]

private lemma fire (a b : Bin L s) (x : Mat L s) :
          (1+a • x)*(1+b • x) = 1 + ((a+b) • x + (a*b) • (x*x)) := by
        rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
    /- -/ add_smul, mul_smul, add_assoc, add_assoc]

private lemma burn (a p c : Bin L s) (x : Mat L s) :
    (1+(a • x + p • (x*x)))*(1+c • x) =
      1 + ((a+c) • x + ((p+a*c) • (x*x) + ((p*c) • (x*x)) * x)) := by
  rw [mul_add,mul_one,add_mul,one_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm]
  simp only [add_smul,mul_smul]
  abel

private lemma sweep (x : Mat L s) (hx : mapM s t.job x = x) :
    bfold (mapM s t.job) t.d (1+diag s P.rod.e • x) =
      corridor t.d (diag s (t.i (t.N P.rod.e))) x := by
  have step (z : L) :
      mapM s t.job (1+diag s z • x) = 1+diag s (t.job z) • x := by
    rw [map_add,map_one,mapM_smul,map_diag,hx]
  rcases P.rod.shape with ⟨hd,h,hp,_⟩|⟨hd,h,hp,_⟩
  · rw [hd,bfold_succ,bfold_one,Function.iterate_one,step,fire,
      ← map_add,h,map_one,← map_mul,hp,map_one,one_smul,one_smul,corridor,ite_eq_left rfl]
  · have hn : t.i (t.N P.rod.e) =
        P.rod.e * t.job P.rod.e * t.job (t.job P.rod.e) := by
      rw [t.i_N,hd,Finset.prod_range_succ,Finset.prod_range_succ,
        Finset.prod_range_succ,Finset.prod_range_zero,one_mul]
      rfl
    rw [hd,bfold_succ,bfold_succ,bfold_one]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step]
    rw [fire,burn,corridor,hn,ite_eq_right (by decide)]
    simp only [← map_add, ← map_mul, h, hp, map_one, map_zero, one_smul, zero_smul, zero_add]

lemma sweep_row (x : C.grid) :
    bfold (GL2.map (map s t.job)) t.d (P.up.row (P.stitch x)) =
      GL2.map (map s t.i) (P.down.row (P.round x)) := by
  apply GL2.mat_injective
  rw [map_bfold GL2.mat (mat_map t.job), mat_map,
    P.mat_round, map_corridor, map_diag, ← P.sweep _ (mapM_fix _),
    Surface.mat_row, P.val_stitch, mapM_smul, P.scale, smul_comm]

lemma cast (x : C.grid) :
    t.castUp (P.up.aim (P.stitch x)) = t.castDown (P.down.aim (P.round x)) := by
  simp only [Surface.aim, Surface.chart, map_mul, map_inv]
  rw [mul_assoc,t.castUp_mul,map_inv, Bin.map_postG, P.shift_fixed, t.castDown_mul,
    mul_inv_cancel_right, mul_inv_cancel_left]
  rw [Flight.castUp, Flight.castDown,
    ← map_bfold Bin.postG (fun g => (Bin.map_postG g t.job).symm),
    P.sweep_row, Bin.map_postG]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

