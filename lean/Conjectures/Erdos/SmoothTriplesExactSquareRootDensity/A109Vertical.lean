import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A105Subdirect

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Vertical.Modes
/-! # Simultaneous central frequency extraction for separated blocks -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Combination
/-! # The character on sums of central directions -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Dichotomy
/-! # A rational central kernel or a one-dimensional vertical character -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Drop
/-! # Descending all invariant modes to one smaller model -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end

-- Chowla.Bipartition.Symmetric
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # A symmetric comparison graph with a fixed automorphism -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Terminal

open Levels Direct MarkedGraph OAI.Erdos3 Real


/-- Absorb projection, conversion to the graph scale, and the directed cut. -/
def projectionCost (k l : ℕ) : ℕ := max k ((l+1)*120) + 2

/-- The full vertex family is retained. The choice of side only
affects which automorphism is applied to its polynomial. -/
def Symmetric {s d : ℕ} {α : Type*} [Fintype α] (D : Scene) (G : Geometry s d)
    (z : α → ℕ) (f : α → Word) (T : α → Nil G) (E : Lift.Edges α)
    (F : Subdirect.Frame G.L d) (k : ℕ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ log (boost D.x k)) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ log (boost D.x k)) ∧
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ boost D.x k ∧
      ∃ σ : α → Bool, ∃ E' : Lift.Edges α, E' ≤ E ∧
        Graph E' z f D.U D.X D.h D.Q (1/boost D.x k) ∧
        Lift.Poly.Raw F.bracket (2*s) b E' (fun i => position D.h (z i))
          (fun i => horiz F (if σ i then φ else .refl) (T i))
          (fun i => vertical F (if σ i then φ else .refl) (T i))
          D.Q (100*(D.h:ℝ)) (boost D.x k)

end ArrayChowla.Terminal
end
end
