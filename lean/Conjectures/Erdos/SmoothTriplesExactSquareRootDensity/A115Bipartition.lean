import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A098Mellin
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A104Bipartition
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A109Vertical

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Bipartition.Projected
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # A symmetric graph from the projected edge identities -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Terminal

open Levels Direct MarkedGraph OAI.Erdos3 Real Ladder Bipartition


def projectionIndex (k l : ℕ) := max k ((l+1)*120) + 1

/-- The two additional boost increases are independent of the number
of vertices, the graph density exponent and the prime ranges. -/
structure ProjectionSpace (x : ℝ) (s d k l : ℕ) : Prop where
  room : Bipartition.Room x d (2*s) (projectionIndex k l)
  large : 2 ≤ tempo x
  rank : (d:ℝ) ≤ log (boost x l)
  step : (s:ℝ) ≤ log (boost x l)
  cost : (log (boost x l)+2)^120 ≤ log (boost x (projectionIndex k l))
  smooth : dilationCost (2*s)*exp ((log (boost x l)+2)^120) ≤ boost x (projectionIndex k l)

variable {s d k l : ℕ} {x : ℝ}

theorem projection_space (s d k : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ x : ℝ in atTop, ProjectionSpace x s d k l := by
  let J := max k ((l+1)*120)
  have hj : 0 < J := lt_of_lt_of_le (by positivity) (le_max_right ..)
  have ht := Real.tendsto_log_atTop.comp (boost_atTop l hl)
  filter_upwards [eventually_room d (2*s) (show 0 < J+1 by omega),
    tempo_large.eventually_ge_atTop 2,ht.eventually_ge_atTop d,ht.eventually_ge_atTop s,
    boost_comp l 120,(boost_atTop J hj).eventually_ge_atTop (dilationCost (2*s))]
    with x hu h₁ h₂ h₃ h₄ h₅
  change (d:ℝ) ≤ log (boost x l) at h₂
  change (s:ℝ) ≤ log (boost x l) at h₃
  have hr : 1 ≤ tempo x := by linarith
  have hp : 0 ≤ log (boost x l) := (Nat.cast_nonneg _).trans h₂
  have he : (log (boost x l)+2)^120 ≤ log (boost x J) := by
    refine le_trans ?_ (h₄.trans (Real.log_le_log (boost_pos ..)
      (boost_mono hr (le_max_right ..))))
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 120
  refine ⟨hu,h₁,h₂,h₃,he.trans (Real.log_le_log (boost_pos ..)
    (boost_mono hr (Nat.le_succ J))),?_⟩
  have hq := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (boost_pos ..))
  exact (mul_le_mul h₅ hq (exp_pos _).le (boost_pos ..).le).trans
    (by rw [← sq]; exact boost_nat_pow (by simpa using h₁) (by linarith) J)

variable {D : Scene} {G : Geometry s d} {α : Type*} [Fintype α]
    {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G}

theorem ProjectionSpace.combine (h : ProjectionSpace D.x s d k l)
    (F : Subdirect.Frame G.L d)
    (hg : Graph E z f D.U D.X D.h D.Q (1/boost D.x k)) (hU : 0 < D.U.card)
    (hh : 0 < D.h)
    (he : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      Projected F D.h (z i) p q (T i) (T n) D.Q (log (boost D.x l))) :
    Symmetric D G z f T E F (projectionCost k l) := by
  let r := log (boost D.x l)
  let J := projectionIndex k l
  let t := boost D.x J
  let vx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    horiz F (if u then φ else .refl) (T i)
  let zx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    vertical F (if u then φ else .refl) (T i)
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans h.rank
  have h₁ : (r+2)^8 ≤ log t :=
    (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 120)).trans h.cost
  have h₂ : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      ∃ φ b, (φ,b) ∈ palette G.model.basis (log t) ∧
        DirectedEdge F.bracket (2*s) b (vx φ) (zx φ) (fun i => position D.h (z i))
          D.Q (100*(D.h:ℝ)) t i n p q := by
    intro i n p q hpq
    obtain ⟨φ,hφ,hψ,b,hb,hb',c,W,⟨e⟩⟩ := he hpq
    have hmem : (φ,b) ∈ palette G.model.basis (log t) :=
      mem_palette.mpr ⟨⟨fun i j => (hφ i j).trans h₁,fun i j => (hψ i j).trans h₁⟩,hb,
        hb'.trans (exp_le_exp.mpr h.cost)⟩
    exact ⟨φ,b,hmem,c,W,⟨widen (h := D.h) (u := z i) (Q := (D.Q:ℝ)) e hh hg.positions.qpos (exp_pos _).le h.smooth⟩⟩
  have hm : boost D.x k ≤ t := boost_mono (by linarith [h.large])
    ((le_max_left _ _).trans (Nat.le_succ _))
  have hg' := graph_mono hg (one_div_le_one_div_of_le (boost_pos _ _) hm)
  obtain ⟨φ,b,hb,σ,E',hs,hg'',hr'⟩ :=
    h.room.select (v := vx) (w := zx) G.model.basis le_rfl hg' hU
      (by positivity : 0 < 100*(D.h:ℝ)) h₂
  obtain ⟨⟨hφ,hψ⟩,hb,hb'⟩ := mem_palette.mp hb
  have hu : t ≤ boost D.x (projectionCost k l) :=
    boost_mono (by linarith [h.large]) (Nat.le_succ J)
  have hl := log_le_log (boost_pos ..) hu
  refine ⟨φ,fun i j => (hφ i j).trans hl,fun i j => (hψ i j).trans hl,b,hb,
    hb'.trans ((exp_log (boost_pos ..)).le.trans hu),σ,E',hs,hg'',?_⟩
  intro i n p q pq
  exact hr' pq

/-- Projection of a single linked edge, before the color is fixed. -/
def LocalProjection (s d : ℕ) : Prop :=
  ∀ {h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ},
  Linked G h u v p q A T (MarkedGraph.width h Q) r →
  ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis r →
  0 < h → 0 < Q → Q ≤ q → 2 ≤ s → (s:ℝ) ≤ r → (d:ℝ) ≤ r →
  Projected F h u p q A T Q r

theorem projected_of_local {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) (hlocal : LocalProjection s d) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (boost D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/boost D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) := by
  filter_upwards [window,large_x.eventually (projection_space s d k hl)] with D hw h
  intro G α _ E z f T F hF hg he hU
  have hh : 0 < D.h :=
    (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  refine h.combine F hg hU hh ?_
  intro i n p q pq
  exact hlocal (he pq) F hF hh hg.positions.qpos
    (hg.positions.band q (hg.positions.labels pq).2).1 hs h.step h.rank

/-- Subsequent boost enlargements preserve both sides of the comparison. -/
theorem Symmetric.mono {F : Subdirect.Frame G.L d}
    (h : Symmetric D G z f T E F k) (ht : boost D.x k ≤ boost D.x l) :
    Symmetric D G z f T E F l := by
  obtain ⟨φ,h₁,h₂,b,hb,hb',σ,E',hs,hg,hr⟩ := h
  have hl := log_le_log (boost_pos ..) ht
  refine ⟨φ,fun i j => (h₁ i j).trans hl,fun i j => (h₂ i j).trans hl,b,hb,hb'.trans ht,
    σ,E',hs,graph_mono hg (one_div_le_one_div_of_le (boost_pos ..) ht),?_⟩
  intro i n p q he
  obtain ⟨c,W,⟨e⟩⟩ := hr he
  exact ⟨c,W,⟨e.weaken ht⟩⟩

end ArrayChowla.Terminal
end
end

-- Chowla.Vertical.Abelian
/-! # The scalar polynomial in an abelian central mode -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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
    D.Many (exp q) (fun u f => ∃ P, ArrayChowla.Abelian.Test s D.h u (exp q) P f) := by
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

end ArrayChowla.Vertical
end
end

-- Chowla.Vertical.Reduction
/-! # Uniform vertical reduction at polynomial logarithmic cost -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end
