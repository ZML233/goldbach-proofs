import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A051Tuning
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A108Prefix
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A113PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A117Pair
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A118Bipartition

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.ObstructionPull
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-!
# Pulling a common form back to the original rational Lie algebra

The automorphism is fixed on one side of the cut. Selecting a side
containing at least half the successful vertices therefore gives a
single horizontal character for all the original blocks selected.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace ArrayChowla.PrimeTwist.Spectrum

open Finset



open ArrayChowla.Terminal ArrayChowla.Ladder ArrayChowla.Direct ArrayChowla.Levels
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct


variable {s d k l : ℕ} {G : Geometry s d}
  {F : ArrayChowla.Subdirect.Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L}

theorem pull_vertex (T : Nil G) (m : Fin F.k → ℤ) {a u h : ℕ} {P : ℕ → ℤ}
    {U : ℝ} (ha : 0 < a) (ha' : (a:ℝ) ≤ U)
    (he : ∀ t : ℝ, |t-u| ≤ 100*(h:ℝ) →
      |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval (2*s) (horiz F φ T) t q) -
        rightEval (2*s) P t| ≤ U) :
    ArrayChowla.Horizontal.Approx (F.pullAlong m φ) T (2*s) u h U := by
  refine ⟨P,a,ha,ha',?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
  have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hn₁
  have h₂ : (n:ℝ) < u+h := by exact_mod_cast hn₂
  have hd : DegreeLE ArrayChowla.StepDrop.wt (2*s) T.orbit.log :=
    fun i hi => T.orbit.degreeLE i (lt_of_le_of_lt (by omega) hi)
  have h₃ := ArrayChowla.Subdirect.orbitV_eval F φ T.orbit.log hd (n:ℚ)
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
    · exact ArrayChowla.Subdirect.refl_bound _ hp
    intro i j
    exact (hφ i j).trans (hr.inverse.trans
      (by linarith [ArrayChowla.Subdirect.poly_ge hp (by decide : 1 ≤ 8)]))
  have hb : ∀ t, |(m t:ℝ)| ≤ exp ((log (boost x (k+1))+2)^106) := by
    intro t
    refine (hm t).trans ?_
    rw [← log_le_iff_le_exp (boost_pos ..)]
    exact le_trans (by linarith : log (boost x (k+1)) ≤ log (boost x (k+1))+2)
      (ArrayChowla.Subdirect.poly_ge hp (by decide))
  exact (F.pullAlong_bound m _ hp (hd.trans hr.compare) h₀ ha le_rfl hb j).trans hr.form

universe u

variable {ι : Type u} [Fintype ι] {D : Scene} {E : ArrayChowla.Lift.Edges ι}
  {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

theorem obstruction_of_symmetric
    (hr : FrameRates D.x l k) (hd : (d:ℝ) ≤ log (boost D.x l))
    (hF : F.Bounds G.model.basis (log (boost D.x l)))
    (hg : SceneGeometry.{u,0} D F.k (2*s) k)
    (hs : ArrayChowla.Terminal.Symmetric D G z f T E F k) :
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

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LinksObstruction
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-!
# Horizontal obstruction from a graph of linked orbits

The input comparison complexity and the density of the input graph
have independent exponents. The output is simultaneous on the original
vertex type and has degree at most twice the original step.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace ArrayChowla.PrimeTwist.Spectrum

open Finset



open ArrayChowla.Terminal ArrayChowla.Direct ArrayChowla.MarkedGraph ArrayChowla.Ladder ArrayChowla.Levels
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct


universe u

variable {a b B C : ℝ} {j : ℕ}

def LinksObstruction (s d k l : ℕ) (D : Scene) : Prop :=
  ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
    {E : ArrayChowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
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
    obtain ⟨F,hF⟩ := ArrayChowla.Subdirect.two_step G.model.filtration.lowerCentralSeries_eq_bot
      hna hr.nonneg hgeom'.1 hgeom'.2.2.1
    have hsym := hproj F hF graph hlinks hu
    exact obstruction_of_symmetric hr hgeom'.1 hF (hg F.k F.hk.le) hsym
  filter_upwards [] with D
  intro G ι _ E z f T hna
  exact (hs (nonabelian_step hna)).elim

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SceneObstruction
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-!
# The nonabelian horizontal obstruction

The bound on the degree and the rate exponent are independent of the
scene, the graph, the two-step coordinates and the nilmanifold.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace ArrayChowla.PrimeTwist.Spectrum

open ArrayChowla.Terminal ArrayChowla.Direct ArrayChowla.MarkedGraph ArrayChowla.Levels
open OAI.Erdos3 Real ErdosGRH
open scoped TensorProduct


universe u

variable {a b B C : ℝ} {j : ℕ}

/-- A common horizontal obstruction on an arbitrary finite vertex type.
Each selected vertex admits a rational approximating polynomial. -/
theorem eventually_links_obstructed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (s d k l : ℕ) :
    ∃ A k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
        {E : ArrayChowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
        (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (boost D.x l)) →
        Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) → Links D G z T E l →
        Obstructed D G z T A k' := by
  refine ⟨2*s,obstructionIndex (projectionCost k (l+1)),?_⟩
  exact eventually_links_obstructed_of.{u} hb s d k l (localProjection s d)
    (fun r _ => eventually_frequent.{u,0} hGRH r (2*s)
      (ArrayChowla.Lift.Poly.normalization.{u,0} hGRH r (2*s) _))

/-- The two-step projection input to terminal dimension reduction. -/
theorem projection (hGRH : DirichletLNonvanishingRightOfHalf) (hb : 1000000 ≤ b)
    (s d : ℕ) : ArrayChowla.Terminal.Projection (scenes a b B C j) s d :=
  fun k l _ _ => eventually_links_obstructed.{0} hGRH hb s d k l

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Terminal.Vertical
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Descent on a nonabelian model of one-dimensional center -/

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

variable {a b B C : ℝ} {j : ℕ}

/-- Either a deficient projection or the eventual graph comparison
forces a common horizontal obstruction on many original tests. -/
theorem vertical_drop (hb : 0 < b) (s d k n A : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hel : Elimination (scenes a b B C j) s d)
    (hproj : Projection (scenes a b B C j) s d)
    (hc : Forbidden.AlignedBound s A) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  let l := (k+3)*n
  have hkl : k ≤ l := (Nat.le_add_right k 3).trans (Nat.le_mul_of_pos_right _ hn)
  let r := reserve (k+2) l A + 1
  obtain ⟨A',k',hpro⟩ := hproj r l (Nat.succ_pos _) (hk.trans hkl)
  obtain ⟨S₁,K₁,h₁⟩ := hel.drop k s r hk
  obtain ⟨S₂,K₂,h₂⟩ := hel.drop k A' k' hk
  refine ⟨max S₁ S₂,max K₁ K₂,?_⟩
  filter_upwards [tempo_tendsto.eventually_ge_atTop 1, h₁, h₂, hpro,
    clean (a:=a) (B:=B) (C:=C) (j:=j) hb s d (k+2) l A hc] with D hx h₁ h₂ hpro hclean
  intro G hG
  obtain ⟨V,f,T,E,hb',_,hl,ht,_,hg,hc'⟩ := hG.data
  have hgeom := GeometryComplexityLE.mono G.model hG.geometry (log_le_log (boost_pos ..) (boost_mono hx hkl))


  rcases hclean hgeom hG.center hg hc' with ho | ⟨E',hgraph,hlink⟩
  · exact (h₁ hb' hl ht ho).mono hx (le_max_left ..) (le_max_left ..)
  · have hLie := hG.nonabelian
    push Not at hLie
    have hobs := hpro T hLie hgeom hgraph hlink
    exact (h₂ hb' hl ht hobs).mono hx (le_max_right ..) (le_max_right ..)

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Induction
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Induction with uniform degree and complexity losses -/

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

variable {a b B C : ℝ} {j : ℕ}

section

/-- The last step of the argument is uniform in the rational geometry
and in the number of vertices of the labelled graph. -/
structure Inputs (F : Filter Scene) : Prop where
  detector : ∀ s : ℕ, NativeDetector s
  vertical : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ ArrayChowla.Vertical.Reduction s c
  pair : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Pair.Comparison s c
  scalar : ∀ d : ℕ, Lift.Poly.LipschitzTheorem.{0} (d+1) 1
  alignment : ∀ s : ℕ, 1 ≤ s → ∃ c : ℕ, 2 ≤ c ∧ Forbidden.AlignedBound s c
  projection : ∀ s d : ℕ, 2 ≤ s → Projection F s d
  elimination : ∀ s d : ℕ, 2 ≤ s → Elimination F s d

theorem Inputs.vertical_drop (h : Inputs (scenes a b B C j))
    (hb : 0 < b) (s d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  by_cases hs : 2 ≤ s
  · obtain ⟨c,_,hc⟩ := h.alignment s (by omega)
    exact Terminal.vertical_drop hb s d k n c hk hn
      (h.elimination s d hs) (h.projection s d hs) hc
  · exact ⟨0,0,Eventually.of_forall (fun _ _ hG => (hs hG.step).elim)⟩



end

theorem Inputs.descent (h : Inputs (scenes a b B C j))
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) :
    Descent (scenes a b B C j) := by
  intro s d k _
  obtain ⟨A,hA,hc⟩ := h.pair s
  obtain ⟨F,hF,hred⟩ := h.vertical s
  let K := ((k+1)*12+1)*F
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨S,M,hv⟩ := h.vertical_drop (by linarith) s d K A hK (by omega)
  refine ⟨max s S,max K M,hK.trans (le_max_left ..),?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1,hv,
    abelian_of_comparison hGRH ha hb hB hC j (s+1) K (h.scalar (s+1)),
    vertical_cases ha hb hB hC j s d A F k hF hred hc (h.detector s)]
    with D hx hv ha' hcases
  intro G hbad
  rcases hcases G hbad with hscalar | hdrop | ⟨G',hgraph⟩
  · exact (ha' hscalar).elim
  · exact hdrop.mono hx (le_max_left ..) (le_max_left ..)
  · exact (hv G' hgraph).mono hx (le_max_right ..) (le_max_right ..)

theorem all_descent (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b)
    (h : ∀ (a B C : ℝ) (j : ℕ), 0 < a → b ≤ B → 0 < C → Inputs (scenes a b B C j)) :
    AllDescent b := by
  intro a B ha hB
  exact Eventually.of_forall fun j C hC =>
    (h a B C j ha hB hC).descent hGRH ha hb hB hC

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Proof
/-! # The marked estimate for every intrinsic source -/

noncomputable section
namespace ArrayChowla.Terminal
open MarkedGraph

/-- The terminal dimension induction applies simultaneously to every geometry
in the finite family defining a intrinsic source. -/
theorem terminal_estimate (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) : Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent hGRH hb ?_
    intro a B C j _ _ _
    exact {
      detector := intrinsic_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} hGRH (d+1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end ArrayChowla.Terminal
end

-- Chowla.Ladder.Native
/-! # The uniform dyadic conclusion for actual inverse witnesses

The complexity and detection threshold are fixed before the tolerance
in the local cancellation statement. In particular they are independent
of the stage of the array.
-/

noncomputable section
open Filter
namespace ArrayChowla.Ladder
open Direct Wave

/-- Uniformity for one source of interval tests. -/
def LocalDecay (A : Source) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
    D ≤ h → h ≤ x → @mean _ d.sig A.system x h ≤ b

/-- Inverse witnesses and all of the approximation data for one fixed
detection threshold, uniform in the sample length. -/
theorem intrinsic_source (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ SmallApprox A.system ∧ LocalDecay A := by
  obtain ⟨A,κ,hκ,hi,hA,q,hq,hN⟩ := exists_source s hs δ hδ
  have hI : Minimax.InverseFamily NativeWord :=
    ⟨fun _ _ _ h => h.bound, exists_intrinsic_inverse⟩
  obtain ⟨ha,t,ht,h⟩ := Minimax.estimates_of_intrinsic_source hs hA hN hI
    (Minimax.all_comparisons s q hq)
  have hm := Terminal.terminal_estimate hGRH s q A hs hq hN
  refine ⟨A,κ,hκ,hi,hA,ha,fun b hb => ?_⟩
  let c := min t (1/2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  exact local_of_marked (theta_of_grh hGRH) hA.waveNets (h c hc (min_le_left ..))
    hm hc hc' (fun _ h _ hz => A.system.rotate _ hz h) hb

end ArrayChowla.Ladder
end

-- Chowla.Projection.Local
/-! # Transferring the uniform estimates to the real row -/
noncomputable section
open Finset Filter
namespace ArrayChowla.Projection
open Levels Ladder Wave Law Tuning

/-- A row family may have arbitrary real reference scales. -/
def UniformLocal (X : ℕ → ℝ) (s : ℕ → Signal 0) (W : Waves) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ a b : ℝ, 0 < a → 0 < b →
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i → @Ladder.mean _ (s i) W x h ≤ ε

variable {X : ℕ → ℝ} {s : ℕ → Signal 0} {z : ℕ → ℕ → ℂ}
    {a b ε : ℝ} {A : Source} {W : Waves}

theorem uniform_of_arrays (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (h : LocalDecay A) : UniformLocal X s A.system := by
  intro ε he
  obtain ⟨D,hD⟩ := h ε he
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [eventually_ge_atTop D] with h hh a b ha hb
  filter_upwards [hs.eventually (comparable hD ha hb),
    (ht.const_mul_atTop ha).eventually_ge_atTop (h:ℝ)] with i hi hx x hl hu
  exact hi _ hl hu x h rfl hh (by exact_mod_cast hx.trans hl)

lemma total_drift (hX : Tendsto X atTop atTop) (hs : Slow X z)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (h : ℕ) :
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i →
      (∑ u ∈ Ico x (2*x), drift (z i) u h) ≤ (x:ℝ)*h*ε := by
  filter_upwards [(range h).eventually_all.mpr
      (fun j _ => hs j (2*b) (by positivity) (ε*a) (by positivity)),
      hX.eventually_gt_atTop 0] with i hi hx x hl hu
  have hpos : 0 < x := by
    have : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast this
  simp only [drift,sum_Ico_eq_sum_range (fun n => ‖z i n - z i _‖),Nat.add_sub_cancel_left]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => ε*x) (fun j hj => ?_)).trans (by simp; exact le_of_eq (by ring))
  have h₁ := hi j hj (2*x) (by push_cast; linarith)
  refine (sum_le_sum_of_subset_of_nonneg (s := Ico x (2*x)) (t := Ioc 0 (2*x))
    (f := fun u => ‖z i (u+j) - z i u‖)
    (by intro n hn; simp only [mem_Ico] at hn; exact mem_Ioc.mpr ⟨hpos.trans_le hn.1,hn.2.le⟩)
    (fun _ _ _ => norm_nonneg _)).trans (h₁.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl he.le

theorem projected_local (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Slow X z) (hh : LocalDecay A) :
    UniformLocal X (fun i => realSignal (read (s i) (z i)) (read_unit (s i) (hz i))) A.system := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [uniform_of_arrays hs hh _ hd,uniform_of_arrays (mirror_tendsto hs) hh _ hd,
    eventually_gt_atTop 0] with h h₁ h₂ hp a b ha hb
  filter_upwards [h₁ a b ha hb,h₂ a b ha hb,total_drift ht hsl ha hb hd h,
    ht.eventually_gt_atTop 0] with i hi hi' hv ht' x hl hu
  have hx : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hxh : 0 < (x:ℝ)*h := by positivity
  have h₃ := (div_le_iff₀ hxh).mp (hi x hl hu)
  have h₄ := (div_le_iff₀ hxh).mp (hi' x hl hu)
  apply (div_le_iff₀ hxh).mpr
  refine (sum_le_sum (s := Ico x (2*x)) fun u _ => projected_peak (s i) (hz i) A.system u h).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₃,h₄,hv x hl hu]

end ArrayChowla.Projection
end

-- Chowla.Projection.Cut
/-! # Lifting arbitrary outer scales to integer cutoffs

A row is selected separately in each fibre of the integer cutoff.
All choices are allowed and empty fibres carry the zero signal.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace ArrayChowla.Projection
open Levels Ladder Wave Law

/-- Uniformly over all choices of one index per cutoff, a large cutoff
cannot have come from any bounded set of indices. -/
theorem fibre_eventually (N k : ℕ → ℕ) {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, N (k n) = n → p (k n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop ((range M).sup N)] with n hn he
  apply hM
  by_contra! h
  have hh := le_sup (f := N) (mem_range.mpr h)
  omega

theorem tendsto_fibres {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {F : ℕ → ℝ}
    (h : ∀ k : ℕ → ℕ, ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 0) ∧
      ∀ n, N (k n) = n → G n = F (k n)) :
    Tendsto F atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let bad := fun n i => N i = n ∧ ¬dist (F i) 0 < ε
  have pick (n) : ∃ i, (∃ j, bad n j) → bad n i := by
    by_cases h : ∃ j, bad n j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose k hk using pick
  obtain ⟨G,hG,he⟩ := h k
  filter_upwards [hN.eventually (Metric.tendsto_nhds.mp hG ε hε)] with i hi
  by_contra hh
  obtain ⟨hk',hv⟩ := hk (N i) ⟨i,rfl,hh⟩
  rw [he _ hk'] at hi
  exact hv hi

def chooseRow (N k : ℕ → ℕ) (y : Obs) : Obs :=
  fun n => if N (k n) = n then y (k n) else fun _ => 0

theorem choose_bound {y : Obs} (hy : UnitBound y) (N k : ℕ → ℕ) :
    UnitBound (chooseRow N k y) := by
  intro n m
  unfold chooseRow
  split
  · exact hy ..
  · simp

def Dilates (y : Obs) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, ∀ n, y i (d*n) = L d * y i n

theorem choose_dilates {y : Obs} (hy : Dilates y) (N k : ℕ → ℕ) :
    Dilates (chooseRow N k y) := by
  intro d hd
  filter_upwards [fibre_eventually N k (hy d hd)] with n hn m
  unfold chooseRow
  split
  next he => exact hn he m
  next => simp

theorem mean_zero {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (he : y = fun _ => 0)
    (W : Waves) (x h : ℕ) :
    @Ladder.mean _ (realSignal y hy) W x h ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply @sum_peak_le _ (realSignal y hy) W h 0
  intro A _
  have he' (n : ℕ) : @plain _ (realSignal y hy) n = 0 := by
    change @signalAt _ (realSignal y hy) n = 0
    rw [real_at,he]
    simp
  simp only [corr,he',zero_mul,sum_const_zero,norm_zero,le_refl]

/-- Local estimates pass to every selection of rows and every fixed
multiple of the original scale. -/
theorem choose_local {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {t : ℝ} (ht : 0 < t) (k : ℕ → ℕ) {y : Obs} (hy : UnitBound y)
    {W : Waves} (h : UniformLocal X (fun i => realSignal (y i) (hy i)) W) :
    let N := fun i => ⌊t * X i⌋₊
    let v := chooseRow N k y
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
      @Ladder.mean _ (realSignal (v n) (choose_bound hy N k n)) W ⌈x⌉₊ h ≤ ε := by
  intro N v ε he
  filter_upwards [h ε he] with H hH a b ha hb
  filter_upwards [fibre_eventually N k (hH (a*t/2) ((b+1)*t) (by positivity) (by positivity)),
    fibre_eventually N k (hX.eventually_ge_atTop 0),eventually_ge_atTop 1] with n hn hx h1 x hl hu
  by_cases hne : N (k n) = n
  · have hg : v n = y (k n) := ite_eq_left hne
    have heq : realSignal (v n) (choose_bound hy N k n) = realSignal (y (k n)) (hy (k n)) :=
      by simp only [realSignal,hg]
    rw [heq]
    apply hn hne
    · have hx' : t * X (k n) < (n:ℝ)+1 := by
        have hlt := Nat.lt_floor_add_one (t * X (k n))
        change _ < (N (k n):ℝ) + 1 at hlt
        rwa [hne] at hlt
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      exact le_trans (by nlinarith) (hl.trans (Nat.le_ceil x))
    · have hx' := Nat.floor_le (mul_nonneg ht.le (hx hne))
      change (N (k n):ℝ) ≤ _ at hx'
      rw [hne] at hx'
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      have h₂ := Nat.ceil_lt_add_one (le_trans (by positivity) hl)
      nlinarith
  · exact (mean_zero _ (show v n = fun _ => 0 from ite_eq_right hne) W _ _).trans he.le

end ArrayChowla.Projection
end

-- Chowla.Waves.Scalar
/-! # Recovery with an actual source of inverse tests, one cutoff at a time -/
noncomputable section
open Filter Finset
namespace ArrayChowla.Wave
open Law Ladder

/-- The only information required about the values of the observation,
in addition to its pointwise bound and fixed-dilation identities. -/
def Transfer (u : Cut) : Prop :=
  ∀ A : Source, LocalDecay A → Local u A.system

/-- Distinct-site moments of any real triangular array with the transferred
local cancellation estimates. The cutoff law has mass one on the unit initialSegment. -/
theorem scalar (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (u : Cut) (ht : Transfer u) (s : Finset ℕ) (hs : s.Nonempty) :
    correlation u s = 0 := by
  refine shifted u (Prefix.ordinary_recovery u) ?_ s hs
  intro j hj δ hδ
  obtain _|k := j
  · omega
  obtain ⟨A,κ,hκ,hi,hA,ha,hh⟩ := intrinsic_source hGRH k (by omega) δ hδ
  exact ⟨κ,A,hκ,(eventually_gt_atTop 0).mono hi,
    marked_of_plain (plain_of_local (ht A hh)) (change (theta_of_grh hGRH) hA.gram ha)⟩

end ArrayChowla.Wave
end

-- Chowla.Projection.Prefix
/-! # Real initialSegment moments at arbitrary outer scales and residues -/
noncomputable section
open Finset Filter
open scoped Topology
namespace ArrayChowla.Projection
open Levels Ladder Wave Law

def moment (y : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) :=
  (∑ x ∈ Ioc 0 N, g x * ∏ j ∈ s, y (x+j)) / (N : ℝ)

variable {g : ℕ → ℝ} {P : ℕ} {s : Finset ℕ} {y : Obs} {X : ℕ → ℝ}

theorem integer_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
        @Ladder.mean _ (realSignal (y n) (hy n)) A.system ⌈x⌉₊ h ≤ ε)
    (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun N => moment (y N) s g N) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU,y,hy,hd⟩
  have ht : Transfer u := hc
  have h₁ := periodic_moment (g := fun _ n => g n) u (scalar hGRH u ht) s hs
    (fun _ => hg) hp (fun _ => hper)
  have h₂ := tendsto_I u 1 ((show Bdd (fun _ n => g n) from ⟨1,fun _ => hg⟩).mul
    (u.unit_y.prod_shifts s).bdd)
  rw [h₁] at h₂
  refine h₂.congr (fun N => ?_)
  rw [raw,one_mul,moment]
  congr 1
  refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_range] at hn
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro n hn
    rw [mem_Ioc] at hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro n _
    rfl

theorem real_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      UniformLocal X (fun i => realSignal (y i) (hy i)) A.system)
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (y i) s g ⌊t * X i⌋₊) atTop (𝓝 0) := by
  let N := fun i => ⌊t * X i⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (hX.const_mul_atTop ht)
  apply tendsto_fibres hN
  intro k
  let v := chooseRow N k y
  refine ⟨fun n => moment (v n) s g n, integer_moment hGRH (choose_bound hy N k)
    (choose_dilates hd N k) (fun A he => choose_local hX ht k hy (hc A he))
    hs hg hp hper,?_⟩
  intro n hn
  have hv : v n = y (k n) := ite_eq_left hn
  change moment (v n) s g n = moment (y (k n)) s g (N (k n))
  rw [hv,hn]

/-- For the projections the local estimates follow from the two complex
rows, with no twisted-sum estimates imposed on the real array itself. -/
theorem projected_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    {f : ℕ → Signal 0} {z : ℕ → ℕ → ℂ}
    (hf : Tendsto (fun i => (⟨f i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Tuning.Slow X z)
    (hd : Dilates (fun i => read (f i) (z i)))
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (read (f i) (z i)) s g ⌊t * X i⌋₊) atTop (𝓝 0) :=
  real_moment hGRH (base_large.comp hf) (fun i => read_unit _ (hz i)) hd
    (fun _ he => projected_local hf hz hsl he) ht hs hg hp hper

end ArrayChowla.Projection
end
