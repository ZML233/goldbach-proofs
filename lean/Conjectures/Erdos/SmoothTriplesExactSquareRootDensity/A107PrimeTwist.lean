import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A089CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A095Lift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.GeometryFromLift
/-!
# A simultaneous horizontal obstruction on the retained vertices

The conclusion transfers directly from the iterated central graph.
No realization or choice of rational coefficients is required as input.
The degree, dimension and a common polynomial growth exponent are fixed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}
  {B : Bracket α} {W : α → ℝ} {b : ℕ} {D K h : ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}

/-- Transport the conclusion of the graph iteration into the complete
terminal geometry theorem. -/
theorem transfer_terminal (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q)
    (hs : Scale Y F.pos.Q (dyadicPrimes F.pos.Q).card)
    (hg : GeometricScale (Fintype.card α) F.pos.d b Y)
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d (sampleDegree F.pos.d b)
      K h Y (F.pos.X i) (v i))
    (hh : F.pos.Q ≤ h) (hh' : h ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y^b)
    (hB : B.Bounded D) (hD : D ≤ Y^b) (hW : ∀ t, |W t| ≤ Y^b)
    (h₁ : primeThreshold (sampleDegree F.pos.d b) F.pos.Q ≤ CentralLift.sideSize d ^ 2)
    (h₂ : testHeight (Fintype.card α) (sampleDegree F.pos.d b)
      (enlargedError F.pos.d (sampleDegree F.pos.d b) K) (CentralLift.sideSize d ^ 2) ≤ Y)
    (hρ : 0 < CentralLift.sideSize d ^ 2) :
    let N := F.pos.d
    let A := sampleDegree N b
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes F.pos.Q).card)
      D (enlargedError N A K) ((2*F.pos.Q)^N)
      (physicalError (Fintype.card α) N D K (Y^b) Y)
      h Y F.pos.Q (CentralLift.sideSize d ^ 2) F.pos.X v z τ G V := by
  have hp := g.labels
  have hl := g.walks
  rw [hP] at hp hl
  exact RawGraph.toTerminal (terminal_raw g he hv) hp hs hg hl g.large hh hh' hK hk hB hD hW
    hρ (terminal_mass g hP hs.npos) h₁ h₂

def geometryConclusion (r N b : ℕ) (D K h d Y : ℝ) (X : ι → ℝ)
    (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  let a := physicalPower N b
  let L := enlargedError N (sampleDegree N b) K
  let ρ := CentralLift.sideSize d ^ 2
  let M := formHeight r N a D L ρ
  ρ * Y ≤ V.card ∧ SmallForm N h X v V M (formSize r M (formMargin r N a D L ρ) L)

theorem eventually_geometry_from_lift (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (F : CentralLift.Geometry ι α)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E G : Edges ι) (V : Finset ι) (M : ℕ) (τ : ι → CentralLift.Coeff),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → F.pos.N ^ (-densityGap) ≤ 8*d →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      CentralLift.Terminal F Y d E G V M τ →
      OriginalEdges F B K h v z E →
      (∀ i ∈ V, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [eventually_terminal_geometry hGRH (physicalPower N b),
    eventually_geometricScale r N b, eventually_scale hGRH,
    eventually_geometry_budget r N (sampleDegree N b),
    eventually_counts hGRH (eventually_side_budget (sampleDegree N b))]
    with Y ht hg hs htest hside
  intro α ι _ _ _ F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW g he hv
  subst r N
  have hs := hs F.pos.Q hQ₁ hQ₂
  unfold Clusters.Frame.N at hn
  rw [hP] at hn
  obtain ⟨h₁, hρ⟩ := hside F.pos.Q hQ₁ hQ₂ d hd hd' hn
  have hρ' : Y ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 :=
    (Real.rpow_le_rpow_of_nonpos hs.npos hs.size (by norm_num)).trans hρ
  have h₂ := htest K _ hK hk hρ'
  have hY := hs.ypos
  have hkb : K ≤ Y ^ b := by
    rw [← Real.rpow_natCast]
    exact hk.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.y16])
      ((smallLoss_le _).trans (by exact_mod_cast hb)))
  have h₀ : 0 < CentralLift.sideSize d ^ 2 := lt_of_lt_of_le (by positivity) hρ'
  have hw := transfer_terminal g hP hs hg he hv hh hh' hK hkb hB hD hW h₁ h₂ h₀
  exact ⟨hw.vertex_count, ht F.pos.Q hs.lower hs.upper B W F.pos.d M _ D _ _ _ h _ F.pos.X v z τ G V hw⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Geometry
/-!
# From a balanced graph to a simultaneous integral form

The thresholds are uniform over all choices of the underlying finite
types, the polynomial coefficients and all geometric data.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla ErdosGRH

universe u v

theorem eventually_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (F : CentralLift.Geometry ι α) (S : CentralLift.Separation F)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E : Edges ι),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      CentralLift.Fits S → 0 < d → d ≤ 1 → (1+F.J₀)*d ≤ 1 →
      F.pos.N ^ (-densityGap) ≤ 8*d →
      F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
      8*d*(Fintype.card ι : ℝ)*F.pos.N^2 ≤ countEdges E univ univ →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      OriginalEdges F B K h v z E →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      ∃ V : Finset ι, geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [CentralLift.eventually_terminal.{v,u} hGRH,
    eventually_geometry_from_lift.{u,v} hGRH r N b hb] with Y ht hg
  intro α ι _ _ _ _ F S B W v z d D K h E hr hN hP hQ₁ hQ₂ hS hd hd' hj hn
    hE hp hsym hm hh hh' hK hk hB hD hW he hv
  obtain ⟨G, V, M, τ, ht'⟩ := ht ι α F S E d hP hQ₁ hQ₂ hS hd hd' hj hn hE hp hsym hm
  exact ⟨V, hg F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW ht' he (fun i _ => hv i)⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PolynomialHeight
/-!
# Polynomial cost of the simultaneous form

The denominator and analytic accuracy of the output form are bounded by
a fixed power of a common input bound for the bracket coefficients, the
horizontal error and the reciprocal edge density.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Paths ArrayChowla

namespace PowerControl

variable {β : Type*} {T D K R d ρ : β → ℝ}

theorem side (hd : PowerControl T (fun x => (d x)⁻¹))
    (h : ∀ x, 2 ≤ T x → 0 < d x ∧ d x ≤ 1) :
    PowerControl T (fun x => (CentralLift.sideSize (d x) ^ 2)⁻¹) := by
  obtain ⟨a, ha, he⟩ := ((bound_side 1 1 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).pow 2
  refine ((const T (inv_nonneg.mpr ha.le)).mul (hd.pow (7*2))).down ?_
  intro x hx
  obtain ⟨h₁, h₂⟩ := h x hx
  have hb := he (d x) (d x) ⟨h₁,h₂,by simp⟩
  have hh := one_div_le_one_div_of_le (by positivity) hb
  rw [one_div, one_div, mul_inv] at hh
  refine ⟨by positivity, ?_⟩
  rw [inv_pow]
  exact hh

theorem enlarged (hK : PowerControl T K) (N A : ℕ) :
    PowerControl T (fun x => enlargedError N A (K x)) := by
  refine ((const T (zero_le_one.trans (sampleLoss_one N A))).mul hK).down fun x hx => ?_
  rw [enlargedError_eq N A (hK.nonneg hx)]
  exact ⟨mul_nonneg (zero_le_one.trans (sampleLoss_one _ _)) (hK.nonneg hx), le_rfl⟩

theorem height (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formHeight r N a (D x) (K x) (ρ x)) := by
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  exact (h₂.mul hD).sup ((h₂.mul (hK.tests hρ r (geometryHeight N a))).add h₂)

theorem loss (hD : PowerControl T D) (hK : PowerControl T K) (r N A : ℕ) :
    PowerControl T (fun x => centralLoss r N A (D x) (K x)) := by
  have hr := const T (sq_nonneg (r:ℝ))
  have h₃ := const T (by norm_num : (0:ℝ) ≤ 3)
  have hc := const T (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (chartApproxError_nonneg N A))
  exact (hK.add (h₃.mul ((hr.mul hD).mul (hK.pow 2)))).add hc

theorem central (hD : PowerControl T D) (hK : PowerControl T K)
    (hR : PowerControl T R) (r N A : ℕ) :
    PowerControl T (fun x => centralMargin r N A (D x) (K x) (R x)) := by
  have h₁ := const T zero_le_one
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  have hc := const T (chartConstant_pos A).le
  exact ((hc.mul ((hR.add h₁).pow (A+1))).mul (hD.loss hK r N A)).sup ((h₂.mul hR).add h₁)

theorem margin (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formMargin r N a (D x) (K x) (ρ x)) :=
  hD.central hK (hK.tests hρ r (geometryHeight N a)) r N (geometryHeight N a)

theorem size (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x =>
      formSize r (formHeight r N a (D x) (K x) (ρ x))
        (formMargin r N a (D x) (K x) (ρ x)) (K x)) := by
  have hr := const T (Nat.cast_nonneg (α := ℝ) r)
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  exact ((hr.mul (hD.height hK hρ r N a)).mul hK).add (h₂.mul (hD.margin hK hρ r N a))

end PowerControl

structure GeometricCost where
  T : ℝ
  D : ℝ
  K : ℝ
  d : ℝ
  bracket : 0 ≤ D ∧ D ≤ T
  error : 0 ≤ K ∧ K ≤ T
  density : 0 < d ∧ d ≤ 1
  bound : d⁻¹ ≤ T

theorem polynomial_height (r N b : ℕ) :
    ∃ C : ℕ, ∀ D K d T : ℝ, 2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T →
      0 < d → d ≤ 1 → d⁻¹ ≤ T →
      let a := physicalPower N b
      let L := enlargedError N (sampleDegree N b) K
      let ρ := CentralLift.sideSize d ^ 2
      let M := formHeight r N a D L ρ
      ρ⁻¹ ≤ T^C ∧ M ≤ T^C ∧ formSize r M (formMargin r N a D L ρ) L ≤ T^C := by
  have h := PowerControl.input GeometricCost.T
  have hD : PowerControl GeometricCost.T GeometricCost.D :=
    h.down (fun x _ => x.bracket)
  have hK : PowerControl GeometricCost.T GeometricCost.K :=
    h.down (fun x _ => x.error)
  have hd : PowerControl GeometricCost.T (fun x => x.d⁻¹) :=
    h.down (fun x _ => ⟨inv_nonneg.mpr x.density.1.le, x.bound⟩)
  have hρ := hd.side (fun x _ => x.density)
  have hL := hK.enlarged N (sampleDegree N b)
  have hm := hD.height hL hρ r N (physicalPower N b)
  have hs := hD.size hL hρ r N (physicalPower N b)
  obtain ⟨C,hC⟩ := hρ.sup (hm.sup hs)
  refine ⟨C, ?_⟩
  intro D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  exact max_le_iff.mp (hC ⟨T,D,K,d,⟨hD₀,hD⟩,⟨hK₀,hK⟩,⟨hd₀,hd⟩,hd'⟩ hT).2
    |>.imp_right max_le_iff.mp

end ArrayChowla.PrimeTwist.Spectrum
end
