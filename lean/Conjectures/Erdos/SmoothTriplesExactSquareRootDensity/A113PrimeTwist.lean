import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A104Bipartition
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A105Subdirect
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A107PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.ConcreteGeometry
/-!
# The obstruction for the original polynomial comparisons

The comparison used by the central lift truncates an integer polynomial
above the fixed degree. The same polynomial can then be used at the
terminal stage, since truncation does not change its evaluation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {G : CentralLift.Charts ι α} {E : Edges ι} {Y K : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_truncate {x y : ι} {p q : ℕ} {c : α → ℤ} {A : ℕ → ℤ}
    (e : G.Original x y p q K c A) :
    Nonempty (G.Original x y p q K c (CentralLift.truncate G.d A)) := by
  refine ⟨⟨e.e, e.g, e.edeg, e.gdeg, e.esmall, e.gsmall, e.horizontal, ?_⟩⟩
  intro t
  rw [CentralLift.eval_truncate]
  exact e.central t

omit [Fintype ι] [DecidableEq ι] in
theorem input_original (e : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) :
    OriginalEdges (G.setup K hl) G.B K G.h G.v G.z E := by
  intro i j p q hpq
  obtain ⟨c, A, ⟨he⟩⟩ := e hpq
  exact ⟨c, _, polynomial_truncate he,
    CentralLift.Charts.compare_input hK (hp.labels hpq).1 (hp.labels hpq).2 (hp.loc hpq) he⟩

universe u v

/-- The simultaneous integral form on an inverse-polynomial fraction
of vertices after excluding small local obstructions. -/
theorem eventually_concrete_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (G : CentralLift.Charts ι α) (W : α → ℝ) (d K : ℝ) (E : Edges ι),
      Fintype.card α = r → G.d = N → G.P = dyadicPrimes G.Q → G.pos.φ = 0 →
      Real.log Y ^ 1000000 ≤ G.Q → G.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → (1+G.colors K : ℝ)*d ≤ 1 →
      G.pos.N ^ (-densityGap) ≤ 8*d →
      Positions E G.X G.P Y G.Q → Balanced E →
      8*d*(Fintype.card ι : ℝ)*G.pos.N^2 ≤ countEdges E univ univ →
      G.Q ≤ G.h → G.h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      G.D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      G.Input K E → G.Long (G.limit K) → (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100) →
      G.Excludes K → (∀ i, HorizontalControl W N (sampleDegree N b) K G.h Y (G.X i) (G.v i)) →
      ∃ V : Finset ι, geometryConclusion r N b G.D K G.h d Y G.X G.v V := by
  have he : ∀ᶠ n : ℝ in atTop, 2 ≤ n^((3:ℝ)/10000) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10000)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_geometry.{u,v} hGRH r N b hb,
    eventually_scale hGRH, eventually_counts hGRH he] with Y hg hs hn
  intro α ι _ _ _ _ G W d K E hr hN hP hz hQ₁ hQ₂ hd hd' hj hl hp hsym hm
    hh hh' hK hk hD hW hi hlong hload hex hv
  have h₁ := hs G.Q hQ₁ hQ₂
  have h₂ := hn G.Q hQ₁ hQ₂
  rw [← hP] at h₁ h₂
  obtain ⟨S,hS⟩ := CentralLift.Charts.fits hlong
    (by change (1:ℝ) ≤ G.P.card; linarith [h₁.n16]) h₂ hload hex
  have hK₀ := zero_le_one.trans hK
  exact hg (G.setup K hlong) S G.B W G.v G.z d G.D K G.h E hr hN hP hQ₁ hQ₂ hS
    hd hd' hj hl (hi.respects hlong hK₀ hp hz) hp hsym hm hh hh' hK hk G.hB hD hW
    (input_original hi hlong hK₀ hp) hv

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LocalForm
/-!
# A local integral polynomial obstruction

An excluded vertex gives this conclusion directly. In the complementary
case the simultaneous form produced by the central argument is enough,
with its rational polynomial equal to zero.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla.Paths ArrayChowla

variable {α ι : Type*} [Fintype α] {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {V : Finset ι} {N r b C : ℕ} {D K h d Y T U : ℝ}

def LocalForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (U : ℝ) : Prop :=
  ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
    ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
      |(∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U

theorem LocalForm.mono (hv : LocalForm N h X v T) (ht : T ≤ U) : LocalForm N h X v U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, fun t => (h₁ t).trans ht, A, fun s hs => (h₂ s hs).trans ht⟩

theorem LocalForm.recover {R : ι → ℕ → α → ℤ}
    (hv : LocalForm (2*N) h X (fun i => Poly.normalVector N b (v i) (R i)) U)
    (hr : max 1 (Poly.interpolation (2*N) * U) < h) :
    ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
      ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
        |(b:ℝ) * (∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, h₁, undo_normal h₂ hr⟩

theorem SmallForm.local {M : ℝ} (hv : SmallForm N h X v V M K)
    (hV : V.Nonempty) (hm : M ≤ U) (hk : K ≤ U) : LocalForm N h X v U := by
  obtain ⟨m, h₀, h₁, h₂⟩ := hv
  obtain ⟨i,hi⟩ := hV
  refine ⟨i,m,h₀,fun t => (h₁ t).trans hm,0,fun s hs => ?_⟩
  have he : rightEval N 0 s = 0 := by simp [rightEval,coeffEval]
  rw [he,sub_zero]
  exact (h₂ i hi s hs).trans hk

theorem local_or_excludes {G : CentralLift.Charts ι α}
    (ha : G.height (G.limit K) ≤ U) (hb : G.accuracy (G.limit K) ≤ U)
    (hn : ¬ LocalForm G.d G.h G.X G.v U) : G.Excludes K := by
  intro i m hm h₁ A h₂
  exact hn ⟨i,m,hm,fun t => (h₁ t).trans ha,A,fun s hs => (h₂ s hs).trans hb⟩

universe u v

theorem local_form_bound (r N b : ℕ) :
    ∃ C : ℕ, ∀ {α : Type u} {ι : Type v} [Fintype α]
      (D K h d Y T : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι),
      2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T → 0 < d → d ≤ 1 → d⁻¹ ≤ T → 0 < Y →
      geometryConclusion r N b D K h d Y X v V → LocalForm N h X v (T^C) := by
  obtain ⟨C,hC⟩ := polynomial_height r N b
  refine ⟨C, ?_⟩
  intro α ι _ D K h d Y T X v V hT hD₀ hD hK₀ hK hd₀ hd hd' hy hv
  obtain ⟨_,h₁,h₂⟩ := hC D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  have hs : 0 < CentralLift.sideSize d := div_pos (side_pos arithmeticConst_pos hd₀) (by norm_num)
  have hV : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hv.1
  exact SmallForm.local hv.2 (card_pos.mp (Nat.cast_pos.mp hV)) h₁ h₂

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryThreshold
/-!
# Uniform small powers for the geometric threshold

A single restriction on T gives both the central density budget and
the interpolation radius needed to undo normalization.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla

variable {n r C b : ℕ} {T Q Y h : ℝ}

def geometryGain (r : ℕ) : ℝ := min densityGap (smallLoss r)

theorem geometryGain_pos (r : ℕ) : 0 < geometryGain r :=
  lt_min (by unfold densityGap; norm_num) (smallLoss_pos r)

theorem geometryGain_le (r : ℕ) : geometryGain r ≤ 1 :=
  (min_le_right _ _).trans (smallLoss_le r)

def geometryCut (r C : ℕ) : ℝ := geometryGain r / C

theorem geometryCut_pos (r : ℕ) (hC : 0 < C) : 0 < geometryCut r C :=
  div_pos (geometryGain_pos r) (Nat.cast_pos.mpr hC)

theorem geometryCut_power (hs : Scale Y Q n) (hC : 0 < C) (ht : 2 ≤ T)
    (hT : T ≤ (n:ℝ) ^ geometryCut r C) :
    T ^ C ≤ (n:ℝ) ^ geometryGain r := by
  have hN := hs.npos
  have hh := pow_le_pow_left₀ (by linarith) hT C
  rwa [← Real.rpow_mul_natCast hN.le, geometryCut,
    div_mul_cancel₀ _ (show (C:ℝ) ≠ 0 by positivity)] at hh

theorem power_inputs (hs : Scale Y Q n) (hC : 0 < C) (hb : 1 ≤ b) (ht : 2 ≤ T)
    (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    T^C ≤ (n:ℝ)^densityGap ∧ T ≤ Y^smallLoss r ∧ T ≤ Y^b := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hy := hN.trans hs.size
  have h := (le_self_pow₀ (by linarith : 1 ≤ T) hC.ne').trans hT
  have he : T ≤ Y ^ smallLoss r := by
    apply h.trans
    exact (Real.rpow_le_rpow (zero_le_one.trans hN) hs.size (geometryGain_pos r).le).trans
      (Real.rpow_le_rpow_of_exponent_le hy (min_le_right _ _))
  refine ⟨hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)), he, ?_⟩
  rw [← Real.rpow_natCast]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le hy
    ((smallLoss_le _).trans (by exact_mod_cast hb)))

theorem output_radius (hs : Scale Y Q n) (N : ℕ) (hi : Poly.interpolation N ≤ Q)
    (hh : Q^20 ≤ h) (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    max 1 (Poly.interpolation N * T^C) < h := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hQ : 1 ≤ Q := by linarith [hs.q16]
  have hQ₀ := hs.qpos
  have h₁ : Q ≤ h := (le_self_pow₀ hQ (show 20 ≠ 0 by decide)).trans hh
  have h₂ : T^C ≤ 3*Q := hT.trans ((Real.rpow_le_rpow_of_exponent_le hN
    (geometryGain_le r)).trans (by simpa only [Real.rpow_one] using hs.count))
  refine max_lt (by linarith [hs.q16]) ?_
  calc
    _ ≤ Poly.interpolation N * (3*Q) :=
      mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (Poly.interpolation_ge _))
    _ ≤ Q * (3*Q) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 3 * Q^2 := by ring
    _ < Q * Q^2 := mul_lt_mul_of_pos_right (by linarith [hs.q16]) (by positivity)
    _ = Q^3 := by ring
    _ ≤ h := (pow_le_pow_right₀ hQ (by decide : 3 ≤ 20)).trans hh

variable {α ι : Type*} [Fintype α] {E : Edges ι} {X : ι → ℝ}
  {B : Bracket α} {D : ℝ}

def initialCharts (N : ℕ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hh : 0 < h) :
    CentralLift.Charts ι α where
  pos := ⟨N, Q, 1, dyadicPrimes Q, X, 0, hp.hQ, zero_lt_one, hp.primes, hp.band, hp.sep⟩
  h := h
  hpos := hh
  B := B
  D := D
  hB := hB
  v := v
  z := z

omit [Fintype α] in
theorem nonempty_positions [Fintype ι] {P : Finset ℕ}
    (hp : Positions E X P Y Q) (hn : 0 < (P.card:ℝ))
    (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E univ univ) : Nonempty ι := by
  by_contra! h
  have hy := hp.ypos
  have hu : (univ : Finset ι) = ∅ := by ext x; exact isEmptyElim x
  rw [countEdges,hu,sum_empty,Nat.cast_zero,mul_zero] at hm
  exact (by positivity : 0 < Y * (P.card:ℝ)^2).not_ge hm

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SceneGeometry
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-!
# Applying the polynomial geometry on terminal scenes

For fixed horizontal dimension and polynomial degree one rate step
pays for the form, its accuracy and the reciprocal density of the
selected vertices. The graph scale is one hundred block lengths.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace ArrayChowla.PrimeTwist.Spectrum

open Finset



open ArrayChowla.Lift ArrayChowla.Terminal ArrayChowla.Levels ArrayChowla.MarkedGraph ArrayChowla.Ladder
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

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.FrameRates
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-!
# Rates for the two-step projection and the common form

A single increase in the logarithmic complexity exponent covers both
choices of side in the directed cut.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace ArrayChowla.PrimeTwist.Spectrum

open Finset



open ArrayChowla.Terminal ArrayChowla.Ladder ArrayChowla.Direct ArrayChowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct


variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k l s d : ℕ}
  {G : Geometry s d} {x p q : ℝ}

theorem frame_increase {F : ArrayChowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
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
  have hh : ⁅x,y⁆ ∈ ArrayChowla.Subdirect.layer G.L s :=
    LieModule.antitone_lowerCentralSeries ℚ G.L G.L (show s ≤ 1 by omega)
      (ArrayChowla.Subdirect.mem_comm x y)
  rw [ArrayChowla.Subdirect.layer,G.model.filtration.lowerCentralSeries_eq_bot] at hh
  exact hxy hh

theorem links_increase {D : Scene} {z : ι → ℕ} {T : ι → Nil G} {E : ArrayChowla.Lift.Edges ι}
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
    exact (show 2 * boost x (k+1) ≤ boost x (k+1)^2 by rw [sq]; exact mul_le_mul_of_nonneg_right ht (boost_pos _ _).le).trans
      (hs.trans (boost_mono hx₁ (by unfold obstructionIndex; omega)))

theorem FrameRates.bracket (h : FrameRates x l k)
    {F : ArrayChowla.Subdirect.Frame L m} {e : Module.Basis (Fin m) ℚ L}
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

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.NormalizedGeometry
/-!
# The geometric assertion in normalized coordinates

All hypotheses are on the original balanced graph and explicit
polynomial comparisons. The coefficient corrections, successive
lifts and final rational approximants are constructed internally.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla ErdosGRH

universe u v

theorem eventually_normalized_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (W : α → ℝ) (Q h D K T : ℝ) (E : Edges ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (X i) (v i)) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      LocalForm N h X v (T^C) ∧ max 1 (Poly.interpolation N * T^C) < h := by
  obtain ⟨A,hA,ha⟩ := CentralLift.Charts.polynomial_inputs.{v,u} r N
  obtain ⟨L,hL⟩ := local_form_bound.{u,v} r N b
  let C := A * (L+1)
  have hac : A ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 1 ≤ C := by omega
  refine ⟨C,geometryCut r C,hc,geometryCut_pos r hc,?_⟩
  filter_upwards [eventually_concrete_geometry.{u,v} hGRH r N b hb,
    eventually_scale hGRH, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Poly.interpolation N))] with Y hg hs hi
  intro α ι _ _ _ B X v z W Q h D K T E hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  have hs := hs Q hQ₁ hQ₂
  have hh₁ : Q ≤ h := (le_self_pow₀ hp.hQ (show 20 ≠ 0 by decide)).trans hh
  have h₀ := hp.qpos.trans_le hh₁
  let G := initialCharts N v z hp hB h₀
  let _ := nonempty_positions hp hs.npos hm
  have htc := geometryCut_power hs hc ht hT
  obtain ⟨h₁,h₂,h₃⟩ := power_inputs hs hc hb ht htc
  have ht₁ : 1 ≤ T := by linarith
  have hta : T ≤ T^A := le_self_pow₀ ht₁ (by omega)
  have hAc := pow_le_pow_right₀ ht₁ hac
  have hK₀ := zero_le_one.trans hK
  specialize ha G E K T Y hr rfl ht hK₀ hk hD hs (hAc.trans h₁) hh hp hm
  obtain ⟨hd,hd',hj,hl,hm',hlong,hload,hheight,hacc⟩ := ha
  have hG : G.Input K E := he
  refine ⟨?_,output_radius hs N (hi.trans hs.log_q) hh htc⟩
  by_contra hn
  have hex := local_or_excludes (hheight.trans hAc) (hacc.trans hAc) hn
  obtain ⟨V,hV⟩ := hg G W _ K E hr rfl rfl rfl hQ₁ hQ₂ hd hd' hj hl hp hsym hm'
    hh₁ hh' hK (hk.trans h₂) (hD.trans h₃) hW hG hlong hload hex hv
  have hform := hL D K h _ Y (T^A) X v V (ht.trans hta) hB.nonneg (hD.trans hta) hK₀
    (hk.trans hta) hd hd' (inv_inv _).le hp.ypos hV
  apply hn
  apply hform.mono
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht₁ (Nat.mul_le_mul_left A (Nat.le_succ _))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SupportedGeometry
/-!
# Recovering the unnormalized form on a prescribed vertex set

The ambient graph may contain arbitrary other vertices. Only comparisons
and chart bounds on the specified subset enter the argument.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla ErdosGRH

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {Y Q : ℝ} {X : ι → ℝ}

def supportedEdges (E : Edges ι) (S : Finset ι) : Edges (↥S) :=
  fun i j => E i j

theorem supported_mass (E : Edges ι) (S : Finset ι) :
    countEdges (supportedEdges E S) univ univ = countEdges E S S := by
  unfold countEdges supportedEdges
  rw [sum_coe_sort S (fun i => ∑ j : ↥S, (E i j).card)]
  congr 1
  exact sum_congr rfl fun i _ => sum_coe_sort S (fun j => (E i j).card)

theorem supported_positions (hp : Positions E X P Y Q) (S : Finset ι) :
    Positions (supportedEdges E S) (fun i => X i) P Y Q :=
  ⟨hp.hY, hp.hQ, fun i => hp.scale i, fun i j hij =>
    hp.sep i j (fun h => hij (Subtype.ext h)), hp.primes, hp.band,
    fun {_ _ _ _} he => hp.labels he, fun {_ _ _ _} he => hp.loc he⟩

theorem supported_balanced (hb : Balanced E) (S : Finset ι) :
    Balanced (supportedEdges E S) := fun {_ _ _ _} he => hb he

universe u v

theorem eventually_supported_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (a : ℕ) (R : ι → ℕ → α → ℤ) (W : α → ℝ) (Q h D K T : ℝ)
      (E : Edges ι) (S : Finset ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y → Q^20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y^b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E S S →
      (∀ i ∈ S, HorizontalControl W (2*d) (sampleDegree (2*d) b) K h Y (X i)
        (Poly.normalVector d a (v i) (R i))) →
      (∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B (2*d) (Poly.normalVector d a (v i) (R i))
          (Poly.normalVector d a (v j) (R j)) (z i) (z j) p q c A K (h*X i/q) (h/Q))) →
      ∃ i ∈ S, ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T^C) ∧
        ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
          |(a:ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T^C := by
  obtain ⟨C,c,hC,hc,h⟩ := eventually_normalized_geometry.{u,v} hGRH r (2*d) b hb
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with Y hg
  intro α ι _ B X v z a R W Q h D K T E S hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  rw [← supported_mass] at hm
  let v' := fun i : ↥S => Poly.normalVector d a (v i) (R i)
  obtain ⟨hf,hs⟩ := hg B (fun i : ↥S => X i) v' (fun i => z i) W Q h D K T
    (supportedEdges E S) hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW (supported_positions hp S)
    (supported_balanced hsym S) hm (fun i => hv _ i.property)
    (fun {i j _ _} h => he i.property j.property h)
  obtain ⟨i,m,hm⟩ := LocalForm.recover (v := fun i : ↥S => v i)
    (R := fun i => R i) (b := a) hf hs
  exact ⟨i,i.property,m,hm⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Frequent
/-!
# From normalized comparisons to many raw horizontal obstructions

Normalize once. Every remaining dense induced graph then has a local
obstruction with the very same clearing multiplier. Delete all vertices
carrying one of these obstructions, and count the possible integral forms.
-/

noncomputable section
open Filter Finset ArrayChowla.Lift ArrayChowla.Lift.Poly ErdosGRH
namespace ArrayChowla.PrimeTwist.Spectrum

universe u v

theorem eventually_frequent (hGRH : DirichletLNonvanishingRightOfHalf) (r d : ℕ)
    (hn : Normalization.{u,v} r d (sampleDegree (2*d) (d+3))) :
    Frequent.{u,v} r d := by
  obtain ⟨A,a,hA,ha,hn⟩ := hn
  obtain ⟨C,c,_,hc,hg⟩ :=
    eventually_supported_geometry.{v,u} hGRH r d (d+3) (by omega)
  let L := 4 + 2*C + (2*C+3)*r
  have hL : 0 < L := by unfold L; omega
  have hal : 0 < ((A*2 : ℕ):ℝ) := by positivity
  refine ⟨A*L,min a (c / ((A*2 : ℕ):ℝ)),Nat.mul_pos hA hL,
    lt_min ha (div_pos hc hal),?_⟩
  filter_upwards [hn,hg,eventually_scale hGRH] with Y hn hg hscale
  intro Q hQ₁ hQ₂ α ι _ _ _ _ B b₀ E x v z h T hr hp hb ht hT hh hh' hm hb₀ hb₁ hB he
  have hN : 1 ≤ ((dyadicPrimes Q).card:ℝ) := by linarith [(hscale Q hQ₁ hQ₂).n16]
  have hT' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _))
  obtain ⟨S,b,R,W,hb',hbk,hdiv,hsize,hW,hv,he'⟩ :=
    hn Q hQ₁ hQ₂ hr hp hb ht hT' hh hm hb₀ hb₁ he
  let K := T^A
  have ht₁ : 1 ≤ T := by linarith
  have htk : T ≤ K := le_self_pow₀ ht₁ hA.ne'
  have hk := ht.trans htk
  have hk₁ := ht₁.trans htk
  have hk₂ : K ≤ K^2 := le_self_pow₀ hk₁ (by norm_num)
  have hk' : K^2 ≤ ((dyadicPrimes Q).card:ℝ)^c := by
    have hT'' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))
    have ht₂ := pow_le_pow_left₀ (zero_le_one.trans ht₁) hT'' (A*2)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN),div_mul_cancel₀ _ hal.ne',
      pow_mul] at ht₂
    exact ht₂
  let H := fun (i : α) (m : ι → ℤ) => ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h*x i| ≤ h →
    |(b:ℝ) * (∑ t, (m t:ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ K^(2*C)
  have hs : ∀ U ⊆ S, Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ K^(2*C)) ∧ H i m := by
    intro U hU hu
    have hw := hg B x v (fun i => normalCenter B d b (v i) (z i) (R i)) b R W Q h T K (K^2)
      E U hr hQ₁ hQ₂ hh hh' (hk.trans hk₂) hk' hk₁ hk₂ hB (htk.trans hk₂) hW hp hb hu
      (fun i hi => hv i (hU hi)) (fun {_ _ _ _} hi hj h => he' (hU hi) (hU hj) h)
    simpa only [H,pow_mul] using hw
  obtain ⟨U,m,_,hu,hm₀,hmt,hmH⟩ :=
    common_of_supported hp.labelling hb hk hsize (2*C) H hs
  have hmass : K^(3+(2*C+3)*Fintype.card ι) ≤ T^(A*L) := by
    rw [hr,pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hheight : K^(2*C) ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hcost : K ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact le_self_pow₀ hk₁ hL.ne'
  refine ⟨U,b,m,hu.trans (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)),
    hb',hbk.trans hcost,hdiv,hm₀,fun t => (hmt t).trans hheight,?_⟩
  intro i hi
  obtain ⟨D,hD⟩ := hmH i hi
  exact ⟨D,fun s hs => (hD s hs).trans hheight⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Forbidden.Native
/-! # Forbidden labels for the polynomial orbits of the selected tests -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.Forbidden
open Direct Terminal Lift MarkedGraph

variable {s d A : ℕ} {G : Geometry s d} {ι : Type*}

/-- Real interpolation of the original orbit evaluated by a horizontal form. -/
def orbit (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) : ℝ :=
  Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitRealEval
    (fun _ : Unit => 1) (fun _ => t) T.orbit).coord

theorem orbit_nat (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :
    orbit χ T n = Subdirect.realForm χ
      (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n:ℤ)) T.orbit).coord := by
  unfold orbit
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  simp only [Int.cast_natCast]

theorem Approx.horizontal {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {z h : ℕ} {K : ℝ}
    (a : Approx A (orbit χ T) z h K) :
    Horizontal.Approx χ T A z h K := by
  obtain ⟨D,m,hm,hk,ht⟩ := a.on_block
  exact ⟨D,m,hm,hk,fun n hn => by rw [← orbit_nat]; exact ht n hn⟩

variable [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}

/-- Every bounded nonzero horizontal character is excluded from the
cofactor comparison on both sides of a retained edge. -/
def Safe (E : Edges ι) (z : ι → ℕ) (T : ι → Nil G) (A h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms G.model.basis ⌊K⌋₊,
    ¬Cofactor A (orbit χ (T i)) (z i) h K Q q ∧
    ¬Cofactor A (orbit χ (T l)) (z l) h K Q p

theorem intrinsic (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (T : ι → Nil G)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation A * (2*K)) < h)
    (hc : 32 * (labelBound d ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms G.model.basis ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound d ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Safe E' z T A h K Q) := by
  rcases dichotomy a hδ G.model.basis (fun χ i => orbit χ (T i)) hK hr hc with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg,he⟩
  · exact .inl ⟨χ,hχ,V,hv,fun i hi => (hV i hi).horizontal⟩
  right
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  exact ⟨(he hm χ hχ).2.2,(he (hg.balanced hm) χ hχ).2.2⟩

end ArrayChowla.Forbidden
end
end

-- Chowla.Forbidden.Scene
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Absorbing all forbidden-label costs on terminal scenes -/

noncomputable section
noncomputable section
open Filter Finset Real OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.Forbidden

open Direct Terminal Lift MarkedGraph Ladder Levels


variable {a b B C : ℝ} {j : ℕ} {D : Scene}

private lemma long_window {A : ℕ} {T Q h : ℝ}
    (hT : 1 ≤ T) (hq : 32 * Poly.interpolation A < Q) (hh : Q^5*T ≤ h) :
    (2*Q)^4 * max 1 (Poly.interpolation A * (2*T)) < h := by
  have hi := Poly.interpolation_ge A
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := zero_lt_one.trans_le hT
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hi (by linarith : 1 ≤ 2*T))]
  apply lt_of_lt_of_le _ hh
  linarith only [mul_lt_mul_of_pos_right hq (show 0 < Q^4*T by positivity)]

private lemma numerical {T T' N : ℝ} (d : ℕ) (hT : 32 ≤ T)
    (hN : T^(3*d+4) ≤ N) (hT' : T^(3*d+4) ≤ T') :
    32*(labelBound d ⌊T⌋₊ : ℝ) ≤ 1/T*N ∧
    16*(formBound d ⌊T⌋₊ : ℝ)*T ≤ T' ∧ 1/T' ≤ 1/T/2 := by
  have ht : 0 < T := by linarith
  have ht' := (pow_pos ht _).trans_le hT'
  have h₁ : 1 ≤ T := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]
    calc
      _ ≤ T * T^(3*d+2) * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hT
          (labelBound_le (by linarith) (Nat.floor_le ht.le)) (by positivity) ht.le) ht.le
      _ = T^(3*d+4) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := hN
  · calc
      _ ≤ T*T^(3*d)*T := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (formBound_le (by linarith) (Nat.floor_le ht.le))
          (by positivity) ht.le) ht.le
      _ = T^(3*d+2) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by omega : 3*d+2 ≤ 3*d+4)).trans hT'
  · have h₂ : 2*T ≤ T' :=
      (show 2*T ≤ T^2 by nlinarith).trans
        ((pow_le_pow_right₀ h₁ (by omega : 2 ≤ 3*d+4)).trans hT')
    field_simp
    linarith

/-- The dimension and the polynomial degree are fixed. All label costs,
the number of forms, and the density loss fit in one additional boost step. -/
theorem parameters (hb : 0 < b) (k d A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      (2*(D.Q:ℝ))^4 * max 1 (Poly.interpolation A * (2*boost D.x k)) < D.h ∧
      32*(labelBound d ⌊boost D.x k⌋₊ : ℝ) ≤ 1/boost D.x k*D.U.card ∧
      16*(formBound d ⌊boost D.x k⌋₊ : ℝ)*boost D.x k ≤ boost D.x (k+1) ∧
      1/boost D.x (k+1) ≤ 1/boost D.x k/2 := by
  filter_upwards [Q_five_rate hb k, (Q_tendsto hb).eventually_gt_atTop
    (32 * Poly.interpolation A), (boost_tendsto hk).eventually_ge_atTop 32,
    rate_pow_card hb k (3*d+4),tempo_tendsto.eventually_ge_atTop ((3*d+4:ℕ):ℝ)]
    with D hh hq ht hn hr
  exact ⟨long_window (by linarith) hq hh,
    numerical d ht hn (boost_nat_pow hr ((Nat.cast_nonneg _).trans hr) k)⟩

theorem eventually_intrinsic (hb : 0 < b) (s d k A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
      (∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) ∧
        ∃ V : Finset ι, D.Y ≤ boost D.x (k+1) * V.card ∧
          ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) D.h (boost D.x k)) ∨
      (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f D.U D.X D.h D.Q (1 / boost D.x (k+1)) ∧
        Safe E' z T A D.h (boost D.x k) D.Q) := by
  filter_upwards [parameters hb k d A hk] with D hpar
  intro G ι hι E z f T hg
  have ht := boost_pos D.x k
  rcases intrinsic hg (by positivity) T ht.le hpar.1 hpar.2.1 with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg',he⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mem_forms.mp hχ
    refine .inl ⟨χ,h₁,h₂,fun i => Subdirect.logHeight_le (h₃ i)
      (by rw [Real.exp_log ht]; exact Nat.floor_le ht.le),V,?_,hV⟩
    change 1 / boost D.x k * D.Y < _ at hv
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ ht] at hv
    exact hv.le.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hpar.2.2.1 (by positivity))
  exact .inr ⟨E',hs,graph_mono hg' hpar.2.2.2,he⟩

end ArrayChowla.Forbidden
end
end

-- Chowla.Forbidden.Statement
/-! # The single-edge obstruction required by the terminal descent -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct
namespace ArrayChowla.Forbidden
open Direct Terminal StepDrop Pair MarkedGraph

/-- A horizontal character annihilating the middle factor of a projected
comparison approximates the corresponding orbit throughout its cofactor window. -/
def AlignedBound (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {u h b q : ℕ} {Q p : ℝ}
    {i : Bool} {T : Nil G} {χ : G.L →ₗ[ℚ] ℚ}
    {K : LieSubalgebra ℚ (Bool → G.L)} {g : JointPath G},
    0 ≤ p → (d:ℝ) ≤ p → 0 < Q → Q ≤ (q:ℝ) → 0 < h →
    u ≤ q*b → q*b < u+h → Subdirect.Horizontal χ →
    (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) →
    (∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0) →
    Split (square G) g K (width h Q) p → Aligned G g i b q T →
    Cofactor s (orbit χ T) u h (exp ((p+C)^C)) Q q

end ArrayChowla.Forbidden
end
end

-- Chowla.Terminal.Incidence
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Common horizontal obstruction on a selected set of vertices -/

noncomputable section
noncomputable section
namespace ArrayChowla.Terminal

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct
open scoped TensorProduct Classical


variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- A common horizontal character but individual rational polynomials.
The degree is fixed independently of the geometry, as is the complexity
exponent. -/
def Obstructed (D : Scene) (G : Geometry s d) (z : ι → ℕ)
    (T : ι → Nil G) (A k : ℕ) : Prop :=
  ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
    (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) ∧
    ∃ W : Finset ι, D.Y ≤ boost D.x k * W.card ∧
      ∀ i ∈ W, Horizontal.Approx χ (T i) A (z i) D.h (boost D.x k)

/-- Restore the set of locations from a finite set of indices. -/
theorem selected {T : ι → Nil G} {z : ι → ℕ} {f : ι → Word}
    (h : Obstructed D G z T A l)
    (hb : Blocks D.X D.h z) (hz : Function.Injective z)
    (hl : ∀ i, D.Large (boost D.x k) (z i) (f i))
    (ht : ∀ i, Native G D.h (log (boost D.x k)) (z i) (f i) (T i))
    (hr : 1 ≤ R D.x) (hx : 1 ≤ tempo D.x) :
    ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x (max k l))) ∧
      D.Many (boost D.x (max k l)) (fun u g => ∃ t : Nil G,
        Native G D.h (log (boost D.x (max k l))) u g t ∧
        Horizontal.Approx χ t A u D.h (boost D.x (max k l))) := by


  obtain ⟨χ,hχ,hhor,hχ',W,hW,happ⟩ := h
  have hk := boost_mono hx (le_max_left k l)
  have hl' := boost_mono hx (le_max_right k l)
  have hh : Blocks D.X D.h (fun w : W.image z => w.val) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hb.extent i
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hb.sep i j (fun he => hne (Subtype.ext (congrArg z he)))
  refine ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (boost_pos ..) hl'),
    boost_ge_one hr _,W.image z,hh,?_,?_⟩
  · rw [card_image_of_injective _ hz]
    exact hW.trans (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨f i,⟨T i,(ht i).mono (log_le_log (boost_pos ..) hk),(happ i hi).mono hl'⟩,
      (hl i).mono hk⟩

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Clean
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Excluding a deficient projection on every retained edge -/

noncomputable section
noncomputable section
namespace ArrayChowla.Terminal

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair
open scoped TensorProduct Classical


variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Filter Finset Levels Ladder MarkedGraph Forbidden

variable {D : Scene} {k l n A : ℕ} {ι : Type*}
    {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}
    {a b B C : ℝ} {j : ℕ}

/-- A deficient projection produces an approximation in a previously
excluded cofactor window. The diameter, height, and denominators of the
approximation all fit in the same enlarged budget. -/
theorem links_of_safe [Fintype ι] (h₀ : 0 < D.h) (hr : 0 ≤ log (boost D.x l))
    (hgeom : G.model.GeometryComplexityLE (log (boost D.x l)))
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (h₁ : (log (boost D.x l)+2)^30 ≤ log (boost D.x k))
    (h₂ : (log (boost D.x l)+A)^A ≤ log (boost D.x k))
    (hc : AlignedBound s A)
    (hgraph : Graph E z f D.U D.X D.h D.Q (1 / boost D.x n))
    (hs : Safe E z T s D.h (boost D.x k) D.Q)
    (h : Comparisons D G z T E l) :
    Links D G z T E l := by
  intro i j p q he
  obtain ⟨t,hi,hi',hj,hj',K,g,hK,hE,hsplit,ha,hb⟩ := h he
  rcases pair_choices G hcent hr hgeom hK hE with
    ⟨o,χ,hχ,hhor,hχ',ho⟩ | hg
  · exfalso
    have hm : χ ∈ forms G.model.basis ⌊boost D.x k⌋₊ := by
      rw [← exp_log (boost_pos ..),mem_forms_exp]
      exact ⟨hχ,hhor,fun j => (hχ' j).trans h₁⟩


    have hB : exp ((log (boost D.x l)+A)^A) ≤ boost D.x k :=
      (exp_le_exp.mpr h₂).trans_eq (exp_log (boost_pos ..))
    obtain ⟨hp,hq⟩ := hgraph.positions.labels he
    have hq₀ := hgraph.positions.qpos
    cases o
    · have hv := hc (G:=G) (i:=false) hr hgeom.1 hq₀
        (hgraph.positions.band q hq).1 h₀ hi hi' hhor hχ' ho hsplit ha
      exact (hs he χ hm).1 (Approx.mono hv hB)
    · have hv := hc (G:=G) (i:=true) hr hgeom.1 hq₀
        (hgraph.positions.band p hp).1 h₀ hj hj' hhor hχ' ho hsplit hb
      exact (hs he χ hm).2 (Approx.mono hv hB)
  · exact ⟨t,hi,hi',hj,hj',K,g,hsplit,ha,hb,hg⟩

/-- Exponent at which the forbidden-label argument must be applied,
given the input edge density and the log-height exponent. -/
def reserve (n l A : ℕ) : ℕ := max (n+1) (max ((l+1)*30) ((l+1)*A))

theorem reserve_ge (n l A : ℕ) : n+1 ≤ reserve n l A := le_max_left ..


theorem reserve_bounds (n l A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (log (boost x l)+2)^30 ≤ log (boost x (reserve n l A)) ∧
      (log (boost x l)+A)^A ≤ log (boost x (reserve n l A)) := by
  filter_upwards [boost_comp l 30,boost_comp l A,tempo_large.eventually_ge_atTop 1,
    R_tendsto.eventually_ge_atTop 1] with x ht hu hv hw
  have hr := log_nonneg (boost_ge_one hw l)
  constructor
  · have hx : 0 ≤ log (boost x l)+2 := by linarith
    have hh : (log (boost x l)+2)^30 ≤ (log (boost x l)+(↑(30:ℕ):ℝ))^30 :=
      pow_le_pow_left₀ hx (by norm_num) _
    exact (hh.trans ht).trans (log_le_log (boost_pos ..) (boost_mono hv
      ((le_max_left ..).trans (le_max_right ..))))
  · exact hu.trans (log_le_log (boost_pos ..) (boost_mono hv
      ((le_max_right ..).trans (le_max_right ..))))

/-- The vertex set, orbit at each vertex, and the associated test are
unchanged in the second choice. Only some edges are removed. -/
theorem clean (hb : 0 < b) (s d n l A : ℕ) (hc : AlignedBound s A) :
    let k := reserve n l A
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G},
      G.model.GeometryComplexityLE (log (boost D.x l)) →
      Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 →
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x n) → Comparisons D G z T E l →
      Obstructed D G z T s (k+1) ∨
        ∃ E' : Lift.Edges ι, Graph E' z f D.U D.X D.h D.Q (1 / boost D.x (k+1)) ∧
          Links D G z T E' l := by


  intro k
  have hn : n+1 ≤ k := reserve_ge ..
  have hk : 1 ≤ k := by omega
  filter_upwards [window, tempo_tendsto.eventually_ge_atTop 1,
    large_x.eventually (reserve_bounds n l A), eventually_intrinsic hb s d k s hk]
    with D hw hx hbounds hsel
  intro G ι _ E z f T hg hcent hgraph hcomp
  have hr := boost_mono hx (show n ≤ k by omega)
  have h₁ := graph_mono hgraph (one_div_le_one_div_of_le (boost_pos ..) hr)
  rcases hsel T h₁ with ⟨χ,hχ,hhor,hχ',V,hv,hV⟩ | ⟨E',hsub,hG,hSafe⟩
  · have hR := boost_mono hx (Nat.le_succ k)
    exact Or.inl ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (boost_pos ..) hR),
      V,hv,fun i hi => (hV i hi).mono hR⟩
  · exact Or.inr ⟨E',hG,links_of_safe hw.1.h_pos
      (log_nonneg (boost_ge_one hw.1.scale l)) hg hcent hbounds.1 hbounds.2 hc
      hG hSafe (hcomp.sub hsub)⟩

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.ReductionStep
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Dimension loss from horizontal approximations -/

noncomputable section
noncomputable section
namespace ArrayChowla.Terminal

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair
open scoped TensorProduct Classical


variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- Uniform passage from a family with the same horizontal obstruction
to a family on a single smaller rational geometry. -/
def Elimination (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ A k : ℕ, 1 ≤ k → ∃ S K : ℕ, ∀ᶠ D in F,
    ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ),
      Subdirect.Horizontal χ → χ ≠ 0 →
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) →
      D.Many (boost D.x k) (fun u f => ∃ T : Nil G,
        Native G D.h (log (boost D.x k)) u f T ∧ Horizontal.Approx χ T A u D.h (boost D.x k)) →
      Drop D d S K

/-- Consequence of the lifted graph estimate on a two-step quotient. -/
def Projection (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
    ∃ A K : ℕ, ∀ᶠ D in F, ∀ {G : Geometry s d} {ι : Type} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      (∃ x y : G.L, ⁅x,y⁆ ≠ 0) →
      G.model.GeometryComplexityLE (log (boost D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
      Links D G z T E l →
      Obstructed D G z T A K

variable {a b B C : ℝ} {j : ℕ}


theorem Elimination.drop (h : Elimination (scenes a b B C j) s d)
    (k A l : ℕ) (hk : 1 ≤ k) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {V : Finset ℕ}
      {T : V → Nil G} {f : V → Word},
      Blocks D.X D.h (fun i : V => i.val) →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      Obstructed D G (fun i : V => i.val) T A l →
      Drop D d S K := by
  obtain ⟨S,K,hK⟩ := h A (max k l) (hk.trans (le_max_left ..))
  refine ⟨S,K,?_⟩
  filter_upwards [window,tempo_tendsto.eventually_ge_atTop 1,hK] with D hw hx hD
  intro G V T f hb hl hn ho
  obtain ⟨χ,hχ,hhor,hb',hm⟩ := selected ho hb Subtype.val_injective hl hn hw.1.scale hx
  exact hD G χ hhor hχ hb' hm

end ArrayChowla.Terminal
end
end

-- Chowla.Forbidden.Projection
/-! # The projected polynomial identity in a horizontal direction -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace ArrayChowla.Forbidden
open Direct Terminal StepDrop Pair Subdirect

private lemma substitute_real {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (a b : ℚ) (t : ℝ) (P : VectorPolynomial Unit ℚ V) :
    eval₂ (fun _ => t) (substitute (lin a b) P) =
      eval₂ (fun _ => (a:ℝ) + (b:ℝ)*t) P := by
  have he :
      (fun i => MvPolynomial.aeval (fun _ : Unit => t) (lin a b i)) =
      (fun _ : Unit => (a:ℝ) + (b:ℝ)*t) := by
    funext i
    simp [lin]
  rw [← he]
  induction P using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul,eval₂_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add P Q hP hQ => simp only [map_add,hP,hQ]

variable {s d b q : ℕ} {G : Geometry s d} {i : Bool}
  {χ : G.L →ₗ[ℚ] ℚ} {g E B V : JointPath G} {T : Nil G}
  {K : LieSubalgebra ℚ (Bool → G.L)}

def component {L : Type*} [LieRing L] [LieAlgebra ℚ L] (i : Bool)
    (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] (Bool → L)) →ₗ[ℝ] ℝ :=
  (realForm χ).comp (realificationLieHom (liePiEval (M:=fun _ : Bool => L) i)).toLinearMap

def value (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) : ℝ :=
  component i χ (eval₂ (fun _ => t) g.coord.val)

lemma aligned_value (a : Aligned G g i b q T) (χ : G.L →ₗ[ℚ] ℚ) (t : ℝ) :
    value i χ g (t-b) = orbit χ T (q*t) := by
  unfold value component
  rw [LinearMap.comp_apply,← eval₂_map]
  unfold Aligned at a
  rw [a]
  rw [pull_log,substitute_real]
  push_cast
  rw [show (q:ℝ)*b + q*(t-b) = q*t by ring]
  rfl

lemma value_mul (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (i : Bool) (g g' : JointPath G) (t : ℝ) :
    value i χ (g*g') t = value i χ g t + value i χ g' t := by
  let F := (square G).filtration.realification
  let φ := (F.polynomialOrbitRealEval wt (fun _ : Unit => t)).comp
    (F.polynomialOrbitCoordinates wt).symm.toMonoidHom
  have hl : ∀ x y : ℝ ⊗[ℚ] (Bool → G.L), (component i χ).restrictScalars ℚ ⁅x,y⁆ = 0 := by
    intro x y
    change realForm χ (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) ⁅x,y⁆) = 0
    rw [LieHom.map_lie,realForm_lie hχ]
  change component i χ (φ (g*g')).coord =
    component i χ (φ g).coord + component i χ (φ g').coord
  rw [map_mul]
  exact linearMap_lieBCH_eq_add _ hl hs _ _

lemma vanishes (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
    (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (hb : Inside (square G) K B) (t : ℝ) : value i χ B t = 0 :=
  hk _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
    B.coord.val hb (fun _ : Unit => t))

/-- Moving the grid by an arbitrary integer leaves its denominator unchanged. -/
lemma translate_grid {m : ℕ}
    (hg : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (b : ℕ) (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) :
    ∃ V' : JointPath G, (square G).filtration.PolynomialRationalGrid (square G).basis wt m V' ∧
      ∀ t : ℝ, value i χ V (t-b) = value i χ V' t := by
  refine ⟨pull (square G).filtration.realification (-(b:ℚ)) 1 V,?_,?_⟩
  · simpa using back_grid (square G).filtration (square G).basis (b:ℤ) 1 one_pos m V hg
  intro t
  rw [value,value,pull_log,substitute_real]
  simp only [Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,one_mul,sub_eq_add_neg,
    (add_comm) (-(b:ℝ)) t]

/-- The projected comparison is the sum of a local slow term and a rational
polynomial on the global cofactor coordinate. -/
theorem decomposition (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (he : E*B*V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g i b q T) (t : ℝ) :
    orbit χ T (q*t) = value i χ E (t-b) + value i χ V (t-b) := by
  rw [← aligned_value ha,← he,value_mul hs hχ,value_mul hs hχ,vanishes hk hB,add_zero]

lemma value_sum (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) :
    value i χ g t =
      ∑ n ∈ range (s+1), component i χ
        (coefficients g.coord.val (Finsupp.single () n)) * t^n := by
  have hg : DegreeLE wt s g.coord.val :=
    (((square G).filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE
  conv_lhs => rw [value,OrbitNet.univariate_sum _ hg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,eval₂_monomial,map_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp),mul_comm]

end ArrayChowla.Forbidden
end
end

-- Chowla.Forbidden.Aligned
/-! # Scalar slow bounds and common integral coefficients after projection -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace ArrayChowla.Forbidden
open Direct Terminal StepDrop Pair PrimeTwist.Spectrum

variable {s d m : ℕ} {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
  {E V : JointPath G} {p r H : ℝ}

theorem value_grid (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) * value i χ V t =
        rightEval s D t := by
  have hc (n : ℕ) : ∃ a : ℤ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) *
        component i χ (coefficients V.coord.val (Finsupp.single () n)) = a :=
    form_grid G.model.basis χ _ hm (fun j => proj_grid hm hV i j n)
  choose D hD using hc
  refine ⟨D,fun t => ?_⟩
  rw [value_sum,rightEval,coeffEval,mul_sum]
  exact sum_congr rfl fun n _ => by rw [← mul_assoc,hD]

theorem value_slow (i : Bool) (hH : 0 < H)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ r)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) {t : ℝ} (ht : |t| ≤ 2*H) :
    |value i χ E t| ≤ terms s * (d*(exp p * exp r)) := by
  let c (n : ℕ) := component i χ (coefficients E.coord.val (Finsupp.single () n))
  have hc (n : ℕ) : |c n| * H^n ≤ d*(exp p * exp r) :=
    form_slow G.model.basis χ _ hr (by positivity) (fun j => proj_slow hH hE i j n)
  rw [value_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ range (s+1), d*(exp p * exp r)*2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul,abs_pow]
      have hpow : |t|^n ≤ H^n * 2^s := by
        calc
          _ ≤ (2*H)^n := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = H^n * 2^n := by rw [mul_pow,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg (c n))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,terms]; push_cast; ring

/-- On a projected edge with a horizontal annihilator, the cofactor
approximation has a common denominator. The bounds on its size and on
the error are independent of the edge scale and the position. -/
theorem aligned (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧ AlignedBound s C := by
  obtain ⟨C,hC,hcost⟩ := loss_bound s
  refine ⟨C,hC,?_⟩
  intro d G u h b q Q p i T χ K g hp hd hQ hq hh hb hu hχ hr hk hS ha
  obtain ⟨E,B,V,m,he,hE,hm,hm',hV,hB⟩ := hS
  obtain ⟨V',hV',hv⟩ := translate_grid hV b i χ
  obtain ⟨D,hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M:ℝ) ≤ exp p * exp (d*(p+2)^30) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := loss_controls s hp hd hM'
  have ht := exp_le_exp.mpr (hcost p hp)
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D,M,hM,hL.1.trans ht,?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M:ℝ) * orbit χ T ((q:ℝ)*t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M:ℝ)*value i χ V' t := (hD t).symm
  rw [ha',hv t,hD',mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (hL.2.trans ht)

end ArrayChowla.Forbidden
end
end

-- Chowla.Horizontal.Elimination
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Horizontal elimination in the terminal induction -/

noncomputable section
open Filter
namespace ArrayChowla.Horizontal

open Terminal

theorem elimination (a b B C : ℝ) (j s d : ℕ) :
    Elimination (scenes a b B C j) s d := by
  intro A k _
  obtain ⟨K,hK⟩ := descent a b B C j s d k A
  refine ⟨step s A,K,?_⟩
  filter_upwards [hK] with D h
  intro G χ hc hn hb hm
  obtain ⟨e,he,G',hg⟩ := h G χ hc hn hb hm
  exact ⟨step s A,e,le_rfl,he,G',hg⟩

end ArrayChowla.Horizontal
end
