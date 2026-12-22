import Mathlib
import Conjectures.Erdos.P436.C63Subdirect

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Vertical.Modes
/-! # Simultaneous central frequency extraction for separated blocks -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open NilpotentLieBCHGroup

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

/-- The character coordinates refer to actual periods of rational central
lines. They need not be primitive periods. -/
def Mode (G : Geometry s d) (v : Fin r → G.L) (k : Fin r → ℤ) (T : Nil G) : Prop :=
  ∀ i (t : ℝ) y,
    T.observable (realBCHLine
      (hnil := G.model.filtration.realification.lowerCentralSeries_eq_bot)
      (Central.direction G.model (v i)) t • y) =
        character (k i • (t : Angle)) * T.observable y

def modeCost (p : ℝ) : ℝ :=
  let b := p^2 + 3*p + 4
  p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4

theorem modeCost_ge (hp : 0 ≤ p) : p ≤ modeCost p := by
  unfold modeCost
  exact ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))

theorem modeCost_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → modeCost p ≤ (p+C)^C := by
  let b : Polynomial ℕ := Polynomial.X ^ 2 + 3 * Polynomial.X + 4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4)
  exact ⟨C,hC,fun p hp => by simpa [modeCost,b,Polynomial.eval₂_pow] using h p hp⟩

theorem many_mono (h : D.Many (exp p) (NativeTest G D.h p)) (hpq : p ≤ q) :
    D.Many (exp q) (NativeTest G D.h q) := by
  refine (h.mono (exp_le_exp.mpr hpq)).map ?_
  rintro u f _ ⟨T,hT⟩
  exact ⟨T,hT.mono hpq⟩

/-- Every retained block uses the original geometry. All blocks use one
frequency, and the cutoff and periodic multiplier on each are untouched. -/
theorem many_modes (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p)
    (hr : r ≤ d) (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hq : modeCost p ≤ q) :
    ∃ k : Fin r → ℤ, (∀ i, |(k i:ℝ)| ≤ exp q) ∧ D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v k t) := by
  classical
  let := G.model.metricSpace
  let A i := Central.action G.model (v i) (hz i)
  let b := p^2 + 3*p + 4
  let B : ℝ≥0 := ⟨exp (p^2 + 3*p), exp_nonneg _⟩
  have hp₀ := zero_le_one.trans hp
  have hpb : p+3 ≤ b := by dsimp [b]; nlinarith [sq_nonneg p]
  have hb : 0 ≤ b := by linarith
  have hr' : (Fintype.card (Fin r):ℝ) ≤ b := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hr).trans (hG.1.trans (by linarith))
  have hδ : (1/(2*exp p)/2)⁻¹ ≤ exp b := by
    rw [inv_div, div_div_eq_mul_div, div_one]
    refine le_trans ?_ (exp_le_exp.mpr hpb)
    rw [exp_add, show 2 * (2 * exp p) = exp p * 4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (exp_nonneg _)
  have hB : (B:ℝ) ≤ exp b := exp_le_exp.mpr (by dsimp [b]; linarith)
  obtain ⟨J,inst,ν,V,hcard,hheight,_,hops⟩ := exists_uniform_controlled_commuting_circle_operators
    A (fun i j => Central.commutes G.model (v i) (hz i) (v j) (hz j)) B
      (fun i => Central.displacement G.model (v i) (hz i) hG (hv i))
    _ b (by positivity) hb hr' hB hδ
  have hpq := (modeCost_ge hp₀).trans hq
  have hcost : p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4 ≤ q := hq
  have hbig : 2 * exp p * exp (2*b*(2*b+2)^4) ≤ exp q := by
    refine le_trans ?_ (exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (2*b+2)^4)).trans hcost))
    rw [exp_add,exp_add,mul_comm (2:ℝ) (exp p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 1]) (exp_nonneg _)) (exp_nonneg _)
  suffices h' : ∃ j, D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v (ν j) t) by
    obtain ⟨j,hj⟩ := h'
    refine ⟨ν j,fun i => (hheight j i).trans (exp_le_exp.mpr ?_),hj⟩
    exact (le_add_of_nonneg_left (by positivity)).trans hcost
  apply many_component hd hy h (exp_le_exp.mpr hpq) hpq (exp_pos _) hcard hbig
    (fun j => Mode G v (ν j))
  intro t ht ht₁
  have hlip : (t.lipBound:ℝ) ≤ exp b := by
    refine le_trans ?_ (exp_le_exp.mpr (show p ≤ b by linarith))
    exact (le_add_of_nonneg_left (by positivity)).trans
      (RationalFilteredNilmanifold.Niltest.observable_budget ht)
  obtain ⟨hU,hchar,_,herr⟩ := hops t.observable t.lipBound t.normBound t.lipschitz t.norm_le hlip
  let U (j : J) : Nil G := {t with
    observable := V j t.observable
    lipschitz := (hU j).1
    norm_le := (hU j).2}
  refine ⟨U, fun j => ⟨ht.mono hpq,ht₁,?_⟩,fun x => herr (QuotientGroup.mk
    (G.model.filtration.realification.polynomialOrbitEval _ x t.orbit))⟩
  intro i a y
  have h₁ := hchar j i (a : Angle) y
  unfold A at h₁
  rw [Central.action_coe] at h₁
  exact h₁

end Chowla.Vertical
end
end

-- Chowla.Vertical.Combination
/-! # The character on sums of central directions -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open NilpotentLieBCHGroup Module

variable {s d r : ℕ} {G : Geometry s d} {v : Fin r → G.L}
  {k : Fin r → ℤ} {T : Nil G}

def Invariant (G : Geometry s d) (z : G.L) (T : Nil G) : Prop :=
  ∀ a : G.model.RealGroup, a.coord ∈ (Submodule.span ℚ {z}).baseChange ℝ →
    ∀ x, T.observable (a • x) = T.observable x

theorem Mode.sum_character (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (a : Fin r → ℝ) (S : Finset (Fin r)) (x : G.model.Space) :
    T.observable ((⟨∑ i ∈ S, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) • x) =
      character ((∑ i ∈ S, (k i:ℝ) * a i : ℝ) : Angle) * T.observable x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,AddCircle.coe_zero,character_zero,one_mul]
    exact congrArg _ (one_smul G.model.RealGroup x)
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have he : (⟨a i • Central.direction G.model (v i) +
                  ∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) =
        realBCHLine (Central.direction G.model (v i)) (a i) *
          (⟨∑ j ∈ S, a j • Central.direction G.model (v j)⟩ : G.model.RealGroup) := by
      apply NilpotentLieBCHGroup.ext
      exact (lieBCH_eq_add_of_lie_eq_zero
        G.model.filtration.realification.lowerCentralSeries_eq_bot
        (a := a i • Central.direction G.model (v i))
        (b := ∑ j ∈ S, a j • Central.direction G.model (v j))
        (by rw [smul_lie,Central.direction_central _ _ (hv i),smul_zero])).symm
    rw [he,mul_smul,h i,ih,← AddCircle.coe_zsmul,zsmul_eq_mul,AddCircle.coe_add,
      character_add,mul_assoc]

theorem Mode.invariant_combination (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    {z : G.L} {c : Fin r → ℤ}
    (hz : z = ∑ i, (c i:ℚ) • ((Central.period G.model (v i):ℚ) • v i))
    (hc : (∑ i, c i*k i) = 0) : Invariant G z T := by
  intro g hg x
  rw [Submodule.baseChange_span,Set.image_singleton] at hg
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hg
  let a i := t * (c i:ℝ)
  have he : g =
      (⟨∑ i, a i • Central.direction G.model (v i)⟩ : G.model.RealGroup) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = ∑ i, a i • Central.direction G.model (v i)
    change t • rationalLieInclusion z = g.coord at ht
    rw [← ht,hz,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a i = t * (c i:ℝ) from rfl,mul_smul]
    simp only [Int.cast_smul_eq_zsmul,map_zsmul,Central.direction]
  have hzero : (∑ i, (k i:ℝ)*a i) = 0 := by
    have hcr : (∑ i, (c i:ℝ)*(k i:ℝ)) = 0 := by exact_mod_cast hc
    calc
      _ = t * (∑ i, (c i:ℝ)*(k i:ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold a; ring
      _ = 0 := by rw [hcr,mul_zero]
  rw [he,h.sum_character hv,hzero,AddCircle.coe_zero,character_zero,one_mul]

theorem Mode.invariant_of_zero (h : Mode G v k T) {i : Fin r} (hk : k i = 0) :
    Invariant G (v i) T := by
  intro g hg x
  rw [Submodule.baseChange_span,Set.image_singleton] at hg
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hg
  have hm : (Central.period G.model (v i):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos G.model (v i)).ne'
  have he : g = realBCHLine (Central.direction G.model (v i)) (t / Central.period G.model (v i)) := by
    apply NilpotentLieBCHGroup.ext
    change g.coord = (t / Central.period G.model (v i)) • Central.direction G.model (v i)
    rw [Central.direction_eq,smul_smul,div_mul_cancel₀ _ hm]
    exact ht.symm
  rw [he,h i,hk,zero_smul,character_zero,one_mul]

theorem Mode.vertical (h : Mode G v k T) (hv : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    {i : Fin r} (hk : k i ≠ 0) : Terminal.VerticalTest T := by
  let := G.model.metricSpace
  have he (t : Angle) (x : G.model.Space) :
      T.observable ((Central.action G.model (v i) (hv i)).act t x) =
        character (k i • t) * T.observable x := by
    induction t using QuotientAddGroup.induction_on with
    | H t =>
      exact (congrArg T.observable (Central.action_coe G.model (v i) (hv i) t x)).trans (h i t x)
  obtain ⟨z,hz,hcomm,hf⟩ := exists_twist G.model (v i) (hv i) hk T.observable he
  exact ⟨z,hz,hcomm,-1,by norm_num,hf⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Abelian
/-! # The scalar polynomial in an abelian central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module NilpotentLieBCHGroup

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem abelian_mode (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0) (k : Fin d → ℤ)
    {t : Nil G} (ht : Mode G G.model.basis k t) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ,
      t.eval (fun _ => n) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (P.eval (n:ℝ)) := by
  classical
  let m i := Central.period G.model (G.model.basis i)
  let e := G.model.basis.baseChange ℝ
  let L : (ℝ ⊗[ℚ] G.L) →ₗ[ℝ] ℝ := ∑ i, ((k i:ℝ) / m i) • e.coord i
  have hL (v : ℝ ⊗[ℚ] G.L) : L v = ∑ i, (k i:ℝ) * (e.repr v i / m i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hobs (g : G.model.RealGroup) :
      t.observable (QuotientGroup.mk g) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (L g.coord) := by
    let a (i : Fin d) := e.repr g.coord i / m i
    have hcoord : (∑ i, a i • Central.direction G.model (G.model.basis i)) = g.coord := by
      refine (sum_congr rfl (fun i _ => ?_)).trans (e.sum_repr _)
      have hm : (m i : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Central.period_pos G.model (G.model.basis i)).ne'
      rw [Central.direction_eq,smul_smul,show a i = e.repr g.coord i / m i from rfl,
        div_mul_cancel₀ _ hm]
      exact congrArg (fun w => e.repr g.coord i • w) (Basis.baseChange_apply ℝ G.model.basis i).symm
    have hh := ht.sum_character (fun i => hcomm (G.model.basis i)) a univ
      (QuotientGroup.mk (1 : G.model.RealGroup))
    rw [hcoord,show (⟨g.coord⟩ : G.model.RealGroup) = g from rfl,
      MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] at hh
    rw [hh,hL,mul_comm]
    exact rfl
  obtain ⟨P,hP,he⟩ := scalar_orbit (L.restrictScalars ℚ) t.orbit.log t.orbit.degreeLE
  refine ⟨P,hP,fun n => ?_⟩
  rw [RationalFilteredNilmanifold.Niltest.eval,hobs,
    NilpotentLieFiltration.polynomialOrbitEval_coord,← he]
  rfl

theorem many_abelian (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0)
    (hq : modeCost p ≤ q) :
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) := by
  have hv (i j : Fin d) : rationalLogHeight (G.model.basis.repr (G.model.basis i) j) ≤ p := by
    rw [Basis.repr_self_apply]
    split <;> simpa [rationalLogHeight] using (zero_le_one.trans hp)
  obtain ⟨k,_,hk⟩ := many_modes hd hy h hp hG le_rfl G.model.basis
    (fun i => hcomm (G.model.basis i)) hv hq
  apply hk.map
  rintro u f _ ⟨t,ht,hm⟩
  obtain ⟨P,hP,he⟩ := abelian_mode hcomm k hm
  obtain ⟨l,r,m,hl,hr,ht',hpos,hb,ψ,hper,hunit,hf⟩ := ht.data
  let z := t.observable (QuotientGroup.mk (1:G.model.RealGroup))
  have hz : ‖z‖ ≤ 1 := (t.norm_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨P,hP,l,r,m,hl,hr,ht',hpos,hb,fun n => ψ n * z,?_,?_,?_⟩
  · intro n
    exact congrArg (fun w => w*z) (hper n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hunit n)
  · intro n
    simp only [hf n,he,Int.cast_natCast,z,mul_assoc]

end Chowla.Vertical
end
end

-- Chowla.Vertical.Drop
/-! # Descending all invariant modes to one smaller model -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module LocalLift RationalFilteredNilmanifold

def dropExponent (s : ℕ) : ℕ := Classical.choose (exists_idealInvariant_niltest_budget.{0,0} s)

theorem dropExponent_two (s : ℕ) : 2 ≤ dropExponent s :=
  (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0,0} s)).1

def dropCost (s : ℕ) (p : ℝ) : ℝ :=
  (quotientHeight p + 2) ^ dropExponent s

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem dropCost_ge (s : ℕ) (hp : 0 ≤ p) : quotientHeight p ≤ dropCost s p :=
  le_power_budget (hp.trans (quotientHeight_ge hp))
    (show 1 ≤ dropExponent s by have := dropExponent_two s; omega)

private theorem dim_lt (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    {n : ℕ} (E : RationalFilteredNilmanifold (G.L ⧸ centralIdeal v hz) s n) : n < d := by
  let I := centralIdeal v hz
  have : Module.Finite ℚ G.L := Module.Finite.of_basis G.model.basis
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := central_mem v hz
    rw [he] at hm
    exact hv (by simpa using hm)
  have hq : finrank ℚ (G.L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ G.L :=
    I.toSubmodule.finrank_quotient_add_finrank
  have h₁ : finrank ℚ G.L = d := by rw [finrank_eq_card_basis G.model.basis,Fintype.card_fin]
  have h₂ : finrank ℚ (G.L ⧸ I) = n := by rw [finrank_eq_card_basis E.basis,Fintype.card_fin]
  omega

/-- A single rational kernel line suffices to descend every retained test.
The block cutoffs, multipliers and words are unchanged. -/
theorem many_drop (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    (hp : 0 ≤ p) (hG : G.model.GeometryComplexityLE p)
    (hb : ∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ p)
    (h : D.Many (exp p) (fun u f => ∃ t : Nil G, Native G D.h p u f t ∧ Invariant G v t))
    (hcost : dropCost s p ≤ q) :
    ∃ n < d, ∃ E : Geometry s n,
      E.model.GeometryComplexityLE q ∧ D.Many (exp q) (NativeTest E D.h q) := by
  classical
  let I := centralIdeal v hz
  obtain ⟨n,_,B,hF,hΓ,hB,he⟩ := quotient_model G.model v I rfl hp hG hb
  let : FiniteDimensional ℚ (G.L ⧸ I) := B.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (G.L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (G.L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (G.L ⧸ I)) := realification_moduleTopology_t2 B.basis
  let E : Geometry s n := { L := G.L ⧸ I, model := B }
  have hq := (dropCost_ge s hp).trans hcost
  have hpq := (quotientHeight_ge hp).trans hq
  refine ⟨n,dim_lt (G:=G) v hv hz B,E,GeometryComplexityLE.mono B hB hq,?_⟩
  apply (h.mono (exp_le_exp.mpr hpq)).map
  rintro u f _ ⟨t,ht,hi⟩
  have hI : G.model.filtration.layer (s+1) ≤ I.toSubmodule :=
    by rw [G.model.filtration.terminal]; exact bot_le
  obtain ⟨U,_,hu,hU,_,heval,_⟩ := (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0,0} s)).2
    G.model I hI B hF hΓ t (quotientHeight p) (hp.trans (quotientHeight_ge hp))
    (ht.complexity.mono (quotientHeight_ge hp)) hB (fun i j => he j i) hi
  obtain ⟨l,r,m,hl,hr,hu',hm,hmb,ψ,hψ,hψ',hf⟩ := ht.data
  refine ⟨U,hU.mono hcost,hu.le.trans ht.norm,l,r,m,hl,hr,hu',hm,
    hmb.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun n => ?_⟩
  change f n = if n ∈ Ico l r then ψ n * U.eval (fun _ => n) else 0
  rw [heval,hf]

end Chowla.Vertical
end
end

-- Chowla.Vertical.Dichotomy
/-! # A rational central kernel or a one-dimensional vertical character -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module RationalFilteredNilmanifold

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem center_rank (v : Fin r → G.L) (hc : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v))
    (hl : LinearIndependent ℚ v) :
    finrank ℚ (LieAlgebra.center ℚ G.L) = r := by
  have he : (LieAlgebra.center ℚ G.L).toSubmodule = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · intro w hw
      exact hspan w (fun y => by rw [← lie_skew,show ⁅y,w⁆ = 0 from hw y,neg_zero])
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩ y
      rw [← lie_skew,hc,neg_zero]
  change finrank ℚ (LieAlgebra.center ℚ G.L).toSubmodule = r
  rw [he,finrank_span_eq_card hl,Fintype.card_fin]

theorem center_pos (hcomm : ¬(∀ x y : G.L, ⁅x,y⁆ = 0)) (v : Fin r → G.L)
    (hspan : ∀ w : G.L, (∀ y : G.L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) :
    0 < r := by
  by_contra! hr
  have h₀ : r = 0 := by omega
  subst r
  obtain ⟨x,hx⟩ := not_forall.mp hcomm
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨z,hz,_,hc⟩ := LocalLift.central_in_kernel G.model.filtration
    (0 : G.L →ₗ⁅ℚ⁆ G.L) ⟨⁅x,y⁆,hy,rfl⟩
  have he := hspan z hc
  have hem : Set.range v = ∅ := Set.range_eq_empty v
  rw [hem,Submodule.span_empty] at he
  exact hz he

def frequencyCost (p : ℝ) := modeCost p + p + p^2

theorem many_central (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ¬(∀ x y : G.L, ⁅x,y⁆ = 0))
    (hq : (frequencyCost ((p+4)^14) + 4)^4 ≤ q) :
    (∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v,w⁆ = 0) ∧
      (∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ q) ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G v t)) ∨
    (finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t)) := by
  classical
  let a := (p+4)^14
  let b := frequencyCost a
  have hpa : p ≤ a := by
    have hp' : 1 ≤ p+4 := by linarith
    exact (show p ≤ p+4 by linarith).trans (le_self_pow₀ hp' (by decide))
  have ha := hp.trans hpa
  have ha₀ := zero_le_one.trans ha
  have hmb : modeCost a ≤ b := (le_add_of_nonneg_right ha₀).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hab := (modeCost_ge ha₀).trans hmb
  have hb := ha.trans hab
  have hbq : b ≤ q := (show b ≤ b+4 by linarith).trans
    ((le_self_pow₀ (by linarith : 1 ≤ b+4) (by decide : 4 ≠ (0:ℕ))).trans hq)
  have hGa := GeometryComplexityLE.mono G.model hG hpa
  obtain ⟨r,v,hr,hc,hv,hs,hl⟩ := Terminal.Center.basis G.model hp hG
  have hr₀ := center_pos (G:=G) hcomm v hs
  obtain ⟨k,hk,hm⟩ := many_modes hd hy (many_mono h hpa) ha hGa hr v hc hv hmb
  have hchoose (z : G.L) (hz : z ≠ 0) (hz' : ∀ w : G.L, ⁅z,w⁆ = 0)
      (hheight : ∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q)
      (hi : ∀ t : Nil G, Mode G v k t → Invariant G z t) :
      z ≠ 0 ∧ (∀ w : G.L, ⁅z,w⁆ = 0) ∧
        (∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q) ∧
        D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G z t) := by
    refine ⟨hz,hz',hheight,(hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hbq,hi t ht'⟩
  by_cases hr' : 2 ≤ r
  · let m i := Central.period G.model (v i)
    have hmb' (i : Fin r) : (m i:ℝ) ≤ exp b := by
      refine (Central.period_bound G.model (v i) hGa (hv i)).trans (exp_le_exp.mpr ?_)
      have h₁ : 0 ≤ modeCost a := ha₀.trans (modeCost_ge ha₀)
      have h₂ := mul_le_mul_of_nonneg_right hGa.1 ha₀
      exact add_le_add (le_add_of_nonneg_left h₁) (h₂.trans_eq (sq a).symm)
    obtain ⟨z,hz,hc',hh,c,he,hz'⟩ := Terminal.Center.line G.model.basis hb hr' v hc
      (fun i j => (hv i j).trans hab) hl k hk m
      (fun i => Central.period_pos G.model (v i)) hmb'
    exact Or.inl ⟨z,hchoose z hz hc' (fun i => (hh i).trans hq)
      (fun _ ht => ht.invariant_combination hc he hz')⟩
  let i : Fin r := ⟨0,hr₀⟩
  by_cases hk₀ : k i = 0
  · exact Or.inl ⟨v i,hchoose _ (hl.ne_zero i) (hc i)
      (fun j => (hv i j).trans (hab.trans hbq)) (fun _ ht => ht.invariant_of_zero hk₀)⟩
  refine Or.inr ⟨(center_rank (G:=G) v hc hs hl).trans (by omega),
    (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
  rintro u f _ ⟨t,ht,ht'⟩
  exact ⟨t,ht.mono hbq,ht'.vertical hc hk₀⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Reduction
/-! # Uniform vertical reduction at polynomial logarithmic cost -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open RationalFilteredNilmanifold LocalLift

def kernelCost (p : ℝ) := (frequencyCost ((p+4)^14) + 4)^4

theorem kernelCost_ge {p : ℝ} (hp : 1 ≤ p) : modeCost ((p+4)^14) ≤ kernelCost p := by
  let a := (p+4)^14
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : modeCost a ≤ frequencyCost a := (le_add_of_nonneg_right ha).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hf := ha.trans ((modeCost_ge ha).trans hm)
  exact hm.trans ((show frequencyCost a ≤ frequencyCost a + 4 by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ frequencyCost a + 4) (by decide)))

theorem reduction_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → dropCost s (kernelCost p) ≤ (p+C)^C := by
  let a : Polynomial ℕ := (Polynomial.X + 4)^14
  let b := a^2 + 3*a + 4
  let c := a + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4
  let f := c + a + a^2
  let g := (f + 4)^4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((((g+3)^51+2)^9 + 2) ^ dropExponent s)
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [dropCost,quotientHeight,kernelCost,frequencyCost,modeCost,a,b,c,f,g,
    Polynomial.eval₂_pow] using h p hp

/-- The terminal trichotomy. The cost is independent of ambient dimension,
the central basis, the number of blocks and the observable list. -/
theorem reduction (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Reduction s C := by
  obtain ⟨C,hC,hcost⟩ := reduction_bound s
  refine ⟨C,hC,?_⟩
  intro d G D p hp hd hy hG h
  let a := (p+4)^14
  have hpa : p ≤ a :=
    (show p ≤ p+4 by linarith).trans (le_self_pow₀ (by linarith : 1 ≤ p+4) (by decide))
  have hp₀ := zero_le_one.trans hp
  have hak : a ≤ kernelCost p := (modeCost_ge (hp₀.trans hpa)).trans (kernelCost_ge hp)
  have hpk := hpa.trans hak
  have hk₀ := hp₀.trans hpk
  have hcost' := hcost p hp₀
  have hkq := ((quotientHeight_ge hk₀).trans (dropCost_ge s hk₀)).trans hcost'
  by_cases hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0
  · exact Or.inl (many_abelian hd hy (many_mono h hpa) (hp.trans hpa)
      (GeometryComplexityLE.mono G.model hG hpa) hcomm ((kernelCost_ge hp).trans hkq))
  rcases many_central hd hy h hp hG hcomm (q:=kernelCost p) le_rfl with
    ⟨v,hv,hz,hb,hm⟩ | ⟨hr,hm⟩
  · exact Or.inr (Or.inl (many_drop v hv hz hk₀
      (GeometryComplexityLE.mono G.model hG hpk) hb hm hcost'))
  · refine Or.inr (Or.inr ⟨hcomm,hr,(hm.mono (exp_le_exp.mpr hkq)).map ?_⟩)
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hkq,ht'⟩

end Chowla.Vertical
end
end

-- Chowla.PrimeTwist.SceneGeometry
noncomputable section
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum


open Finset

open Chowla.Lift Chowla.Terminal Chowla.Levels Chowla.MarkedGraph Chowla.Ladder
open Real

universe u v

variable {a b B C : ℝ} {j : ℕ}

def SceneGeometry (D : Scene) (r A k : ℕ) : Prop :=
  ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α]
    {E : Edges α} {z : α → ℕ} {f : α → Word} {M : Bracket ι} {b₀ : ℕ}
    {v : α → ℕ → ι → ℝ} {w : α → ℕ → ℝ},
    Fintype.card ι = r →
    Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
    0 < b₀ → (b₀:ℝ) ≤ boost D.x k → M.Bounded (boost D.x k) →
    Poly.Raw M A b₀ E (fun i => position D.h (z i)) v w D.Q (100*(D.h:ℝ)) (boost D.x k) →
    ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), D.Y ≤ boost D.x (k+1) * S.card ∧
      0 < a ∧ (a:ℝ) ≤ boost D.x (k+1) ∧ m ≠ 0 ∧
      (∀ t, |(m t : ℝ)| ≤ boost D.x (k+1)) ∧
      ∀ i ∈ S, ∃ P : ℕ → ℤ, ∀ t : ℝ, |t - z i| ≤ 100*(D.h:ℝ) →
        |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval A (v i) t q) - rightEval A P t| ≤
          boost D.x (k+1)

theorem eventually_scene_geometry (hb : 1000000 ≤ b)
    (r A k : ℕ) (hk : 1 ≤ k) (hg : Frequent.{u,v} r A) :
    ∀ᶠ D in scenes a b B C j, SceneGeometry.{u,v} D r A k := by
  have hb' : 0 < b := by linarith
  obtain ⟨L,c,_,hc,hg⟩ := hg
  have hlog := logY_power_Q (a := a) (B := B) (C := C) (j := j) 1000000
    (by simpa using hb : ((1000000:ℕ):ℝ) ≤ b)
  filter_upwards [(Y_tendsto hb').eventually hg, hlog, Q_power 3, height_power 2,
    window, (Q_tendsto hb').eventually_ge_atTop 100, rate_card hb' k hc,
    (boost_tendsto hk).eventually_ge_atTop 2, tempo_tendsto.eventually_ge_atTop (L:ℝ),
    rate_pow_card hb' k 1] with D hg hlog hq hy hw hQ ht ht₂ hL hU
  intro α ι _ _ E z f M b₀ v w hr hgraph hb₀ hbound hM he
  have hh : 100 ≤ (D.h:ℝ) := hQ.trans hw.1.Qh
  have hh₀ : 0 < (D.h:ℝ) := Nat.cast_pos.mpr hw.1.h_pos
  have hh₁ : (D.Q:ℝ)^20 ≤ 100*(D.h:ℝ) := hw.1.long.trans (by linarith)
  have hh₂ : 100*(D.h:ℝ) ≤ D.Y :=
    (mul_le_mul_of_nonneg_right hh hh₀.le).trans (by simpa only [sq] using hy)
  have hmass : D.Y * (D.U.card:ℝ)^2 ≤ boost D.x k * countEdges E univ univ := by
    have hi := hgraph.dense
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (boost_pos ..), mul_comm _ (boost _ _)] at hi
    exact hi
  have hp := hgraph.positions
  have hn : 0 < (D.U.card:ℝ) := (pow_pos (boost_pos ..) _).trans_le hU
  let _ := nonempty_positions hp hn hmass
  rw [D.dyadic] at hp ht hmass
  obtain ⟨S,a,m,hS,ha,ha',_,hm,hm',hE⟩ :=
    hg D.Q hlog hq hr hp hgraph.balanced ht₂ ht hh₁ hh₂ hmass hb₀ hbound hM he
  have hpay := boost_nat_pow hL ((Nat.cast_nonneg _).trans hL) k
  refine ⟨S,a,m,hS.trans (mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg _)),
    ha,ha'.trans hpay,hm,fun t => (hm' t).trans hpay,?_⟩
  intro i hi
  obtain ⟨P,hP⟩ := hE i hi
  refine ⟨P,fun t ht => (hP t ?_).trans hpay⟩
  rwa [position, mul_div_cancel₀ _ (by positivity)]

theorem eventually_scene_geometries (hb : 1000000 ≤ b)
    (d A k : ℕ) (hk : 1 ≤ k) (hg : ∀ r ≤ d, Frequent.{u,v} r A) :
    ∀ᶠ D in scenes a b B C j, ∀ r ≤ d, SceneGeometry.{u,v} D r A k := by
  induction d with
  | zero =>
    filter_upwards [eventually_scene_geometry hb 0 A k hk (hg _ le_rfl)] with D h
    intro r hr
    rwa [Nat.eq_zero_of_le_zero hr]
  | succ d ih =>
    filter_upwards [ih (fun r hr => hg r (Nat.le_succ_of_le hr)),
      eventually_scene_geometry hb (d+1) A k hk (hg _ le_rfl)] with D h h'
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact h'
    exact h _ (Nat.le_of_lt_succ hlt)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.FrameRates
noncomputable section
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum


open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k l s d : ℕ}
  {G : Geometry s d} {x p q : ℝ}

theorem frame_increase {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e p) (hp : 0 ≤ p) (hpq : p ≤ q) : F.Bounds e q := by
  have h (n : ℕ) : (p+2)^n ≤ (q+2)^n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  exact ⟨fun i j => (hF.basis i j).trans (h _), fun i j => (hF.inverse i j).trans (h _),
    fun i j => (hF.horizontal i j).trans (h _), fun i => (hF.scalar i).trans (h _),
    hF.denominator.trans (exp_le_exp.mpr (h _)),
    fun i j => (hF.bracket i j).trans (exp_le_exp.mpr (h _))⟩

theorem nonabelian_step (h : ∃ x y : G.L, ⁅x,y⁆ ≠ 0) : 2 ≤ s := by
  by_contra! hs
  obtain ⟨x,y,hxy⟩ := h
  have hh : ⁅x,y⁆ ∈ Chowla.Subdirect.layer G.L s :=
    LieModule.antitone_lowerCentralSeries ℚ G.L G.L (show s ≤ 1 by omega)
      (Chowla.Subdirect.mem_comm x y)
  rw [Chowla.Subdirect.layer,G.model.filtration.lowerCentralSeries_eq_bot] at hh
  exact hxy hh

theorem links_increase {D : Scene} {z : ι → ℕ} {T : ι → Nil G} {E : Chowla.Lift.Edges ι}
    (h : Links D G z T E l) (hw : 0 < width D.h D.Q)
    (hp : 0 ≤ log (boost D.x l)) (hl : log (boost D.x l) ≤ log (boost D.x k)) :
    Links D G z T E k := by
  have hpow : (log (boost D.x l)+2)^8 ≤ (log (boost D.x k)+2)^8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  intro i j p q he
  obtain ⟨b,h₁,h₂,h₃,h₄,S,g,hg,hi,hj,φ,hφ,ha,hb⟩ := h he
  exact ⟨b,h₁,h₂,h₃,h₄,S,g,hg.mono _ hw hl,hi,hj,φ,hφ,
    fun i j => (ha i j).trans hpow,fun i j => (hb i j).trans hpow⟩

def obstructionIndex (k : ℕ) := (k+2)*109

structure FrameRates (x : ℝ) (l k : ℕ) : Prop where
  nonneg : 0 ≤ log (boost x l)
  compare : log (boost x l) ≤ log (boost x (k+1))
  height : (log (boost x l) + 2)^101 ≤ log (boost x k)
  inverse : log (boost x k) ≤ log (boost x (k+1))
  form : (log (boost x (k+1)) + 2)^109 ≤ log (boost x (obstructionIndex k))
  cut : 2 * boost x (k+1) ≤ boost x (obstructionIndex k)

theorem eventually_frame_rates (l k : ℕ) (hk : (l+1)*101 ≤ k) :
    ∀ᶠ x : ℝ in atTop, FrameRates x l k := by
  filter_upwards [boost_comp l 101, boost_comp (k+1) 109,
    tempo_large.eventually_ge_atTop 2, R_tendsto.eventually_ge_atTop 1,
    (boost_atTop (k+1) (Nat.succ_pos _)).eventually_ge_atTop 2]
    with x hl hf hx hR ht
  have hx₁ : 1 ≤ tempo x := by linarith
  have hn (u : ℕ) := log_nonneg (boost_ge_one hR u)
  have hm {u v : ℕ} (huv : u ≤ v) := log_le_log (boost_pos x u) (boost_mono hx₁ huv)
  refine ⟨hn _,hm (by omega),?_,hm (Nat.le_succ _),?_,?_⟩
  · refine le_trans ?_ (hl.trans (hm hk))
    exact pow_le_pow_left₀ (by linarith [hn l]) (by norm_num) _
  · refine le_trans ?_ hf
    exact pow_le_pow_left₀ (by linarith [hn (k+1)]) (by norm_num) _
  · have hs := boost_nat_pow (A := 2) (by simpa using hx) (by linarith) (k+1)
    have hmul : 2 * boost x (k+1) ≤ boost x (k+1)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ht (boost_pos _ _).le
    exact hmul.trans
      (hs.trans (boost_mono hx₁ (by unfold obstructionIndex; omega)))

theorem FrameRates.bracket (h : FrameRates x l k)
    {F : Chowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
    (hF : F.Bounds e (log (boost x l))) : F.bracket.Bounded (boost x k) := by
  intro i j
  exact (hF.bracket i j).trans ((exp_le_exp.mpr h.height).trans_eq (exp_log (boost_pos ..)))

theorem FrameRates.bound (h : FrameRates x l k) : boost x (k+1) ≤ boost x (obstructionIndex k) :=
  (le_mul_of_one_le_left (boost_pos ..).le (by norm_num : (1:ℝ) ≤ 2)).trans h.cut

theorem cut_choice (S : Finset ι) (σ : ι → Bool) :
    ∃ o : Bool, ∃ V : Finset ι, V ⊆ S ∧ S.card ≤ 2 * V.card ∧ ∀ i ∈ V, σ i = o := by
  let U := S.filter fun i => σ i = true
  let W := S.filter fun i => ¬σ i = true
  have hc : U.card + W.card = S.card := card_filter_add_card_filter_not _
  rcases le_total W.card U.card with h|h
  · exact ⟨true,U,filter_subset ..,by omega,fun _ hi => (mem_filter.mp hi).2⟩
  refine ⟨false,W,filter_subset ..,by omega,?_⟩
  intro i hi
  have h := (mem_filter.mp hi).2
  cases hi' : σ i
  · rfl
  exact (h hi').elim

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ObstructionPull
noncomputable section
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum


open Finset

open Chowla.Terminal Chowla.Ladder Chowla.Direct Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct

variable {s d k l : ℕ} {G : Geometry s d}
  {F : Chowla.Subdirect.Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L}

theorem pull_vertex (T : Nil G) (m : Fin F.k → ℤ) {a u h : ℕ} {P : ℕ → ℤ}
    {U : ℝ} (ha : 0 < a) (ha' : (a:ℝ) ≤ U)
    (he : ∀ t : ℝ, |t-u| ≤ 100*(h:ℝ) →
      |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval (2*s) (horiz F φ T) t q) -
        rightEval (2*s) P t| ≤ U) :
    Chowla.Horizontal.Approx (F.pullAlong m φ) T (2*s) u h U := by
  refine ⟨P,a,ha,ha',?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
  have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ : (n:ℝ) < u+h := by exact_mod_cast hn₂
  have hd : DegreeLE Chowla.StepDrop.wt (2*s) T.orbit.log :=
    fun i hi => T.orbit.degreeLE i (lt_of_le_of_lt (by omega) hi)
  have h₃ := Chowla.Subdirect.orbitV_eval F φ T.orbit.log hd (n:ℚ)
  rw [Rat.cast_natCast] at h₃
  have ht := he n (by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith)
  unfold horiz at ht
  rw [h₃] at ht
  rw [F.pullAlong_real, NilpotentLieFiltration.polynomialOrbitEval_coord]
  simpa only [Int.cast_natCast] using ht

theorem FrameRates.pull {x : ℝ} (hr : FrameRates x l k)
    (hd : (d:ℝ) ≤ log (boost x l)) (hF : F.Bounds G.model.basis (log (boost x l)))
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j)
      ≤ log (boost x k))
    (m : Fin F.k → ℤ) (hm : ∀ t, |(m t:ℝ)| ≤ boost x (k+1)) (o : Bool) (j : Fin d) :
    rationalLogHeight (F.pullAlong m (if o then φ else .refl) (G.model.basis j))
      ≤ log (boost x (obstructionIndex k)) := by
  have hp := hr.nonneg.trans hr.compare
  have h₀ := frame_increase hF hr.nonneg hr.compare
  have ha : ∀ i j, rationalLogHeight (G.model.basis.repr
      ((if o then φ else .refl) (G.model.basis i)) j) ≤ (log (boost x (k+1))+2)^8 := by
    cases o
    · exact Chowla.Subdirect.refl_bound _ hp
    intro i j
    exact (hφ i j).trans (hr.inverse.trans
      (by linarith [Chowla.Subdirect.poly_ge hp (by decide : 1 ≤ 8)]))
  have hb : ∀ t, |(m t:ℝ)| ≤ exp ((log (boost x (k+1))+2)^106) := by
    intro t
    refine (hm t).trans ?_
    rw [← log_le_iff_le_exp (boost_pos ..)]
    exact le_trans (by linarith : log (boost x (k+1)) ≤ log (boost x (k+1))+2)
      (Chowla.Subdirect.poly_ge hp (by decide))
  exact (F.pullAlong_bound m _ hp (hd.trans hr.compare) h₀ ha le_rfl hb j).trans hr.form

universe u

variable {ι : Type u} [Fintype ι] {D : Scene} {E : Chowla.Lift.Edges ι}
  {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

theorem obstruction_of_symmetric
    (hr : FrameRates D.x l k) (hd : (d:ℝ) ≤ log (boost D.x l))
    (hF : F.Bounds G.model.basis (log (boost D.x l)))
    (hg : SceneGeometry.{u,0} D F.k (2*s) k)
    (hs : Chowla.Terminal.Symmetric D G z f T E F k) :
    Obstructed D G z T (2*s) (obstructionIndex k) := by
  obtain ⟨φ,hφ,_,b,hb,hb',σ,E',_,hgraph,he⟩ := hs
  obtain ⟨S,a,m,hS,ha,ha',hm,hm',hE⟩ :=
    hg (Fintype.card_fin F.k) hgraph hb hb' (hr.bracket hF) he
  obtain ⟨o,V,hV,hcard,hside⟩ := cut_choice S σ
  let ψ : G.L ≃ₗ⁅ℚ⁆ G.L := if o then φ else .refl
  refine ⟨F.pullAlong m ψ,F.pullAlong_ne m ψ hm,F.pullAlong_horizontal m ψ,
    hr.pull hd hF hφ m hm' o,V,?_,?_⟩
  · have h₁ : (S.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hcard
    refine hS.trans ((mul_le_mul_of_nonneg_left h₁ (boost_pos ..).le).trans ?_)
    rw [← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right hr.cut (Nat.cast_nonneg _)
  · intro i hi
    obtain ⟨P,hP⟩ := hE i (hV hi)
    rw [hside i hi] at hP
    exact (pull_vertex (φ := ψ) (T i) m ha ha' hP).mono hr.bound

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LinksObstruction
noncomputable section
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum


open Finset

open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Ladder Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

universe u

variable {a b B C : ℝ} {j : ℕ}

def LinksObstruction (s d k l : ℕ) (D : Scene) : Prop :=
  ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
    {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
    (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (boost D.x l)) →
    Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) → Links D G z T E l →
    Obstructed D G z T (2*s) (obstructionIndex (projectionCost k (l+1)))

theorem eventually_links_obstructed_of (hb : 1000000 ≤ b) (s d k l : ℕ)
    (hp : LocalProjection s d) (hf : ∀ r ≤ d, Frequent.{u,0} r (2*s)) :
    ∀ᶠ D in scenes a b B C j, LinksObstruction.{u} s d k l D := by
  have hb' : 0 < b := by linarith
  by_cases hs : 2 ≤ s
  · let n := projectionCost k (l+1)
    have hn : (l+1+1)*101 ≤ n := by unfold n projectionCost; omega
    have hn' : 1 ≤ n := by omega
    filter_upwards [projected_of_local.{u} s d k (l+1) hs (by omega) hp,
      eventually_scene_geometries hb d (2*s) n hn' hf,
      large_x.eventually (eventually_frame_rates (l+1) n hn), scene_scale,
      rate_pow_card hb' 1 1, tempo_tendsto.eventually_ge_atTop 1,
      rad_tendsto.eventually_ge_atTop 1] with D hproj hg hr hscale hN hlog hR
    intro G ι _ E z f T hna hgeom graph links
    have hmono := log_le_log (boost_pos ..) (boost_mono hlog (Nat.le_succ l))
    have hgeom' := GeometryComplexityLE.mono G.model hgeom hmono
    have hwidth : 0 < width D.h D.Q := zero_lt_one.trans_le hscale.wide
    have hlinks := links_increase links hwidth (log_nonneg (boost_ge_one hR _)) hmono
    have hu : 0 < D.U.card := Nat.cast_pos.mp ((pow_pos (boost_pos ..) _).trans_le hN)
    obtain ⟨F,hF⟩ := Chowla.Subdirect.two_step G.model.filtration.lowerCentralSeries_eq_bot
      hna hr.nonneg hgeom'.1 hgeom'.2.2.1
    have hsym := hproj F hF graph hlinks hu
    exact obstruction_of_symmetric hr hgeom'.1 hF (hg F.k F.hk.le) hsym
  filter_upwards [] with D
  intro G ι _ E z f T hna
  exact (hs (nonabelian_step hna)).elim

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SceneObstruction
noncomputable section
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum


open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Levels
open OAI.Erdos3 Real ErdosGRH
open scoped TensorProduct

universe u

variable {a b B C : ℝ} {j : ℕ}

theorem eventually_links_obstructed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (s d k l : ℕ) :
    ∃ A k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
        {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
        (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (boost D.x l)) →
        Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) → Links D G z T E l →
        Obstructed D G z T A k' := by
  refine ⟨2*s,obstructionIndex (projectionCost k (l+1)),?_⟩
  exact eventually_links_obstructed_of.{u} hb s d k l (localProjection s d)
    (fun r _ => eventually_frequent.{u,0} hGRH r (2*s)
      (Chowla.Lift.Poly.normalization.{u,0} hGRH r (2*s) _))

theorem projection (hGRH : DirichletLNonvanishingRightOfHalf) (hb : 1000000 ≤ b)
    (s d : ℕ) : Chowla.Terminal.Projection (scenes a b B C j) s d :=
  fun k l _ _ => eventually_links_obstructed.{0} hGRH hb s d k l

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Minimax.Room
/-! # Fitting the inverse theorem inside the permitted triple-logarithmic scale -/

noncomputable section
noncomputable section
open Filter Real

namespace Chowla.Minimax
open Ladder (triple triple_tendsto)

variable {C H B : ℕ} {a c : ℝ}

/-- Exponential size of the required base interval is automatic in this range. -/
theorem triple_room : ∀ᶠ H : ℕ in atTop, 1 ≤ triple H ∧ exp (triple H) ≤ H := by
  have hlog : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0] with H ht hh h
  refine ⟨ht,?_⟩
  rw [triple, exp_log (show 0 < log (log H) from h)]
  exact (log_le_self (zero_le_one.trans hh)).trans (log_le_self (Nat.cast_nonneg H))

theorem base_square : ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
    (H:ℝ)^(1/20:ℝ) ≤ log B → H^2 ≤ B := by
  filter_upwards [eventually_gt_atTop 0,
    Ladder.log_smaller 2 (by norm_num) (by norm_num : (0:ℝ) < 1/20)] with H hh h
  intro B hb hlo
  have he : (H:ℝ)^2 ≤ (B:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    exact h.trans hlo
  exact_mod_cast he

/-- An arbitrary fixed power of the original accuracy parameter fits with
an explicit reduction of the triple-logarithm exponent. -/
theorem power_room (hc : 0 < c) (hca : c * (2*C) ≤ a) :
    ∀ᶠ H : ℕ in atTop, (triple H ^ c + C)^C ≤ triple H ^ a := by
  have ht : Tendsto (fun H : ℕ => triple H ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp triple_tendsto
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop 2] with H hH h₁ h₂
  have h₃ : 0 ≤ triple H := zero_le_one.trans hH
  have hu : triple H ^ c + C ≤ (triple H ^ c)^2 := by
    have hn : 0 ≤ triple H ^ c := by positivity
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hn]
  refine (pow_le_pow_left₀ (by positivity) hu C).trans ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast h₃]
  push_cast
  exact rpow_le_rpow_of_exponent_le hH hca

theorem inverse_room (hC : 2 ≤ C) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t →
      ∀ᶠ H : ℕ in atTop, let q := (triple H ^ c + C)^C; q ≤ triple H ^ a₀ ∧ q ≤ triple H ^ a₁ ∧ exp q ≤ H := by
  let a := min 1 (min a₀ a₁)
  have ha : 0 < a := lt_min zero_lt_one (lt_min ha₀ ha₁)
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨a / (2*C),by positivity,?_⟩
  intro c hpos hu
  have hac : c * (2*C) ≤ a := (le_div_iff₀ (by positivity)).mp hu
  filter_upwards [power_room hpos hac,triple_room] with H hq hh
  have hm {x : ℝ} (hx : a ≤ x) := hq.trans (rpow_le_rpow_of_exponent_le hh.1 hx)
  have ht := hm (show a ≤ 1 from min_le_left _ _)
  rw [rpow_one] at ht
  exact ⟨hm ((min_le_right _ _).trans (min_le_left _ _)),
    hm ((min_le_right _ _).trans (min_le_right _ _)),(exp_le_exp.mpr ht).trans hh.2⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Scales
/-! # Choosing the reference length for the comparison theorem

At fixed accuracy the smaller prime regime uses an auxiliary length
formed from the prime scale alone. At variable accuracy the actual
base length supports the whole enlargement of the product geometry.
-/

noncomputable section
noncomputable section
open Filter Real
namespace Chowla.Minimax
open Ladder (triple triple_tendsto)

variable {H P B C d : ℕ} {q K : ℝ}

def auxLength (P : ℕ) := ⌈(log P)^5⌉₊

lemma rpow_from_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) :
    (x^n)^(1/(n:ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div, mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity),Real.rpow_one]

theorem aux_room (K : ℝ) :
    ∀ᶠ P : ℕ in atTop, K ≤ auxLength P ∧ (auxLength P)^2 ≤ P ∧
      log P ≤ (auxLength P:ℝ)^(1/5:ℝ) ∧ (auxLength P:ℝ)^(1/20:ℝ) ≤ log P := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (isLittleO_log_rpow_rpow_atTop (40:ℝ)
    (by norm_num : (0:ℝ) < 1)).def zero_lt_one
  filter_upwards [ht.eventually_ge_atTop 2, ht.eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb] with P hl hK hP
  change 2 ≤ log P at hl
  change K ≤ log P at hK
  have h : 1 ≤ log P := by linarith only [hl]
  have hp : 0 ≤ log P := zero_le_one.trans h
  have hh : log P ^ 5 ≤ auxLength P := Nat.le_ceil _
  have hu : (auxLength P:ℝ) ≤ log P ^ 20 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ log P ^ 5)).le.trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ h (by decide : 6 ≤ 20))
    rw [pow_succ (log P) 5]
    linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg hp 5),one_le_pow₀ (n:=5) h]
  refine ⟨hK.trans ((le_self_pow₀ h (by decide : 5 ≠ 0)).trans hh), ?_, ?_, ?_⟩
  · have h₀ : log P ^ 40 ≤ (P:ℝ) := by
      change ‖log P ^ (40:ℝ)‖ ≤ (1:ℝ) * ‖(P:ℝ) ^ (1:ℝ)‖ at hP
      have hpw : log P ^ (40:ℝ) = log P ^ (40:ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (log P) 40
      rw [Real.rpow_one, hpw, one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at hP
      exact hP
    have hh' := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
    rw [← pow_mul] at hh'
    exact_mod_cast hh'.trans h₀
  · have hh' := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/5)
    have he : (log P ^ 5) ^ (1/5:ℝ) = log P := by
      simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 5 ≠ 0)
    exact he.ge.trans hh'
  · refine (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 1/20)).trans_eq ?_
    simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 20 ≠ 0)

/-- The small-prime scale condition is implied by the first logarithm. -/
theorem small_room (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P : ℕ, log H ^ 1 ≤ (P:ℝ) → (↑(2*P):ℝ) ≤ (H:ℝ)^(1/100:ℝ) →
      ∃ H₀ : ℕ, H₀^2 ≤ P ∧ H₀ ≤ H ∧
        log P ≤ (H₀:ℝ)^(1/5:ℝ) ∧ (H₀:ℝ)^(1/20:ℝ) ≤ log P ∧ K ≤ H₀ := by
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1 (aux_room K)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop P₀] with H hH h
  intro P hp hsize
  rw [pow_one] at hp
  obtain ⟨hK,h₂,h₃,h₄⟩ := hP₀ P (Nat.cast_le.mp (h.trans hp))
  have h₁ : (P:ℝ) ≤ H :=
    ((Nat.cast_le.mpr (show P ≤ 2*P by omega)).trans hsize).trans
      (by
        simpa using rpow_le_rpow_of_exponent_le
          (show 1 ≤ (H:ℝ) by exact_mod_cast hH) (by norm_num : (1/100:ℝ) ≤ 1))
  have ph : P ≤ H := by exact_mod_cast h₁
  exact ⟨_,h₂,(show auxLength P ≤ auxLength P ^ 2 by nlinarith).trans (h₂.trans ph),h₃,h₄,hK⟩

/-- The two exponential losses at an admissible polynomial input. -/
theorem exp_room (C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ r : ℝ, r ≤ triple H → exp ((exp r+C)^C) ≤ H := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_exp_div_pow_atTop 2).comp triple_tendsto
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 1,
    triple_tendsto.eventually_ge_atTop C,triple_room,hu.eventually_ge_atTop 2]
    with H hH hh hC hw h
  intro r hr
  have hlog : 0 < log H := zero_lt_one.trans (show 1 < log H from hh)
  have hlog' : 0 < log (log H) := log_pos hh
  let t := triple H
  have h₀ : 1 ≤ t := hw.1
  have ht₀ : 0 < t := zero_lt_one.trans_le h₀
  have hct : C * (t+C) ≤ exp t := by
    have h₂ : 2 * t ^ 2 ≤ exp t := (le_div_iff₀ (sq_pos_of_pos ht₀)).mp h
    refine le_trans ?_ h₂
    change (C:ℝ) ≤ t at hC
    have h₁ := mul_le_mul hC (show t+C ≤ t+t by linarith only [hC]) (by positivity) ht₀.le
    linarith only [h₁]
  have he : exp r + C ≤ exp (t+C) := by
    have hd := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr ht₀.le) (Nat.cast_nonneg C)
    rw [exp_add]
    have hrt : exp r ≤ exp t := exp_le_exp.mpr hr
    linarith only [hrt,hd,mul_le_mul_of_nonneg_left (add_one_le_exp C) (exp_pos t).le]
  apply (exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) he C)).trans
  rw [← exp_nat_mul]
  have hl : exp (exp t) = log H := by
    unfold t triple
    rw [exp_log hlog', exp_log hlog]
  exact (exp_le_exp.mpr ((exp_le_exp.mpr hct).trans_eq hl)).trans_eq
    (exp_log (by positivity))

/-- A single decreased exponent works for all current levels and all
permitted test precisions. -/
theorem tower_room (hd : 2 ≤ d) (C : ℕ) (hK : 0 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ H : ℕ in atTop, ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
      exp ((exp ((K + 3*q + d)^d) + C)^C) ≤ H := by
  let a := (1:ℝ)/(↑(2*d):ℝ)
  have ha : 0 < a := by
    unfold a
    have : 0 < d := by omega
    positivity
  have ht : Tendsto (fun H : ℕ => triple H ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp triple_tendsto
  refine ⟨a,ha,?_⟩
  filter_upwards [triple_room,exp_room C,ht.eventually_ge_atTop (K+d),
    ht.eventually_ge_atTop 4] with H h₀ h₁ h₂ h₃
  intro q hq hu
  apply h₁
  have hp : 0 ≤ q := by linarith
  have hq' : K + 3*q + d ≤ (triple H ^ a)^2 := by
    have hn : 0 ≤ triple H ^ a := hp.trans hu
    linarith only [h₂,h₃,hu,mul_le_mul_of_nonneg_right h₃ hn]
  refine (pow_le_pow_left₀ (by positivity) hq' d).trans_eq ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast (zero_le_one.trans h₀.1)]
  unfold a
  rw [div_mul_cancel₀ _ (by exact_mod_cast (by omega : 2*d ≠ 0)), rpow_one]

end Chowla.Minimax
end
end

-- Chowla.Raising.Uniform
noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band
open Law (primes mem_primes)

variable {H B j J : ℕ} {P : Finset ℕ} {Z c ξ z δ : ℝ} {W : Waves}

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma valid : (atLevel H B P Z ξ 0).Valid :=
  (h.parameters (by simpa using (show (4:ℝ) ≤ scale H by linarith [h.large]))
    le_rfl (zero_le_one.trans h.scale_one)).1

lemma sub : P ⊆ primes B := by
  intro p hp
  refine mem_primes.mpr ⟨⟨(h.left p hp).le,?_⟩,h.prime p hp⟩
  have hle : p ≤ 2*B := h.valid.prime_le hp
  refine hle.lt_of_ne ?_
  intro heq
  have hd : 2 ∣ p := heq.symm ▸ dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime p hp)).mp hd
  have hB : 1 < (B:ℝ) := by
    have hpos : (0:ℝ) < B := by exact_mod_cast h.base
    linarith [Real.log_le_sub_one_of_pos hpos, h.log_one]
  have hB' : 1 < B := by exact_mod_cast hB
  omega

lemma dyadic_card : (2:ℝ) * (primes B).card ≤ exp (2*z) * P.card := by
  have hz : 256 ≤ exp z := by
    have ha := Real.add_one_le_exp (z/2)
    have hb : 16 ≤ exp (z/2) := by linarith [h.height]
    rw [show z = z/2+z/2 by ring, Real.exp_add]
    nlinarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h.log_one)
  calc
    _ ≤ 8 * (B:ℝ) := by linarith only [Gram.dyadic_upper h.base]
    _ ≤ 8 * (32 * exp z * log B * P.card) :=
      mul_le_mul_of_nonneg_left h.count (by norm_num)
    _ = 256 * (exp z * P.card * log B) := by ring
    _ ≤ exp z * (exp z * P.card * log B) :=
      mul_le_mul_of_nonneg_right hz
        (mul_nonneg (by positivity) (zero_le_one.trans h.log_one))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

theorem cap (p : P) :
    ((primes B).card:ℝ) * weight P p ≤ exp (2*z) := by
  have hw : weight P p ≤ 2 / (P.card:ℝ) := by
    rw [← Fintype.card_coe]
    exact h.valid.weight_max p
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)),
    mul_comm]
  exact h.dyadic_card

end Large

def LargeApprox (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
    Large H B P Z ξ ((Ladder.triple H)^c) →
    ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-((Ladder.triple H)^c)))

theorem WaveNets.uniform (hn : WaveNets W) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ),
      Large H B P Z ξ z → ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-z)) →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨C,hC,he⟩ := hn.cover
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  filter_upwards [scale_tendsto.eventually_ge_atTop C, eventually_ge_atTop M] with H hu hm
  intro B P Z ξ z h j hj ha
  exact h.raised hj hC hu hn.relative (hM _ (hm.trans (h.length_large j))) ha

theorem WaveNets.raised (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
      Large H B P Z ξ (Ladder.z (Ladder.threshold c H)) →
      ∀ j : ℕ, j ≤ J →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.uniform,ha,scale_tendsto.eventually_ge_atTop ((J:ℝ)+4),
    Ladder.triple_tendsto.eventually_gt_atTop 0] with H h₁ h₂ h₃ ht
  rw [Ladder.threshold_z c ht]
  intro B P Z ξ h j hj
  have hj' := (add_le_add_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ J) 4).trans h₃
  intros r k a hr hr' hk hk' hw hcost
  exact h₁ B P Z ξ _ h j hj' (h₂ B P Z ξ h j hj') hr hr' hk hk' hw hcost

theorem WaveNets.raising {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z : ℝ),
      Large H B P Z ((Ladder.threshold c H)^10) (Ladder.z (Ladder.threshold c H)) →
      Raising W P J H B Z (Ladder.threshold c H) (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.raised ha J] with H h
  intro B P Z hh
  exact Ladder.raising_of_raised fun j hj => h B P Z _ hh j (by omega)

end Chowla.Raise
end
end
