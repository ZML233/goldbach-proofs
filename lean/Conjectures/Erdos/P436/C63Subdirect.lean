import Mathlib
import Conjectures.Erdos.P436.C62Terminal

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

-- Chowla.Subdirect.Projected
/-! # Projected two-step edge before choosing a common automorphism -/

noncomputable section

noncomputable section

namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Subdirect
open scoped TensorProduct Classical

variable {s d : ℕ} {G : Geometry s d}

def horiz (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → Fin F.k → ℝ :=
  orbitV F φ A.orbit.log

def vertical (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → ℝ :=
  orbitZ F φ A.orbit.log

/-- This is a single edge. The frame is fixed before selecting the edge. -/
def Projected (F : Frame G.L d) (h u p q : ℕ) (A T : Nil G) (Q r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8) ∧
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀:ℝ) ≤ exp ((r+2)^120) ∧ ∃ c D,
      Nonempty (Lift.Poly.RawEdge F.bracket (2*s) b₀ (horiz F .refl A) (horiz F φ T)
        (vertical F .refl A) (vertical F φ T) p q c D
        (exp ((r+2)^120)) ((u:ℝ)/q) ((h:ℝ)/Q))

end Chowla.Terminal
end
end

-- Chowla.Subdirect.QEval
/-! # Evaluation at a rational cofactor -/

noncomputable section

noncomputable section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

variable {s d b q : ℕ} {G : Geometry s d}

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {M : Type*}
  [LieRing M] [LieAlgebra ℚ M] {A : NilpotentLieFiltration L s}

def qval (g : PolyGroup A) (t : ℚ) : L := eval (fun _ => t) g.coord.val

theorem qval_mul (g h : PolyGroup A) (t : ℚ) :
    qval (g*h) t = lieBCH s (qval g t) (qval h t) := by
  let f := (evalLie (fun _ : Unit => t) (L := L)).comp (A.adaptedLieSubalgebra wt).incl
  exact map_lieBCH f s g.coord h.coord

theorem qval_pull (g : PolyGroup A) (b q : ℕ) (t : ℚ) :
    qval (pull A (↑(q*b) : ℚ) q g) (t-b) = qval g (q*t) := by
  rw [qval, pull_log, eval_substitute, qval]
  have he (i : Unit) :
      MvPolynomial.aeval (R := ℚ) (fun _ : Unit => t-b) (lin (q*b) q i) = (q:ℚ)*t := by
    simp [lin]
    ring
  push_cast
  simp_rw [he]

theorem qval_degree (g : PolyGroup A) :
    DegreeLE wt s g.coord.val :=
  ((A.polynomialOrbitCoordinates wt).symm g).degreeLE

variable (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- The first projection is unchanged and the second is postcomposed with φ. -/
def select (i : Bool) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] G.L) :=
  (realificationLieHom (transport φ i).toLieHom).comp (realificationLieHom (evaluate G.L i))

def atTime (i : Bool) (g : JointPath G) (t : ℚ) := select φ i (qval g t)

theorem atTime_mul (i : Bool) (g h : JointPath G) (t : ℚ) :
    atTime φ i (g*h) t = lieBCH s (atTime φ i g t) (atTime φ i h t) := by
  rw [atTime,qval_mul]
  exact map_lieBCH (realLieHomToRat (select φ i)) s _ _

theorem atTime_middle {K : LieSubalgebra ℚ (Bool → G.L)} (hid : Identifies K φ)
    {g : JointPath G} (hg : Inside (square G) K g) (t : ℚ) :
    atTime φ false g t = atTime φ true g t := by
  have hx : qval g t ∈ realificationLieSubalgebra K := by
    rw [qval,Chowla.OrbitNet.univariate_sum _ (qval_degree g), map_sum]
    apply (realificationLieSubalgebra K).toSubmodule.sum_mem
    intro j _
    rw [eval_monomial, ← Rat.cast_smul_eq_qsmul ℝ]
    exact (realificationLieSubalgebra K).smul_mem _ (hg _)
  have hi (x : ℝ ⊗[ℚ] G.L) :
      realificationLieHom (transport φ false).toLieHom x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t x => rfl
    | add x y hx hy => rw [map_add,hx,hy]
  exact (hi _).trans (hid _ hx)

theorem atTime_aligned {g : JointPath G} {i : Bool} {T : Nil G}
    (ha : Aligned G g i b q T) (t : ℚ) :
    atTime φ i g (t-b) =
      realificationLieHom (transport φ i).toLieHom
        (eval (fun _ => q*t) T.orbit.log) := by
  have he := congrArg (eval (fun _ : Unit => t-b)) ha
  rw [eval_map] at he
  exact congrArg (realificationLieHom (transport φ i).toLieHom)
    (he.trans (qval_pull (traj G.model T) b q t))

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Factors
/-! # Polynomial left and right factors of a linked comparison -/

noncomputable section

noncomputable section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

variable {s d b m : ℕ} {G : Geometry s d} {H r : ℝ}
  (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- Each row is evaluated on the untransformed endpoint. Its rational
matrix already incorporates the selected automorphism. -/
def observation (i : Bool) (j : Option (Fin F.k)) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ[ℝ] ℝ :=
  (realForm (F.probe (transport φ i) j)).comp (realificationLieHom (evaluate G.L i)).toLinearMap

def values (i : Bool) (g : JointPath G) (j : Option (Fin F.k)) (n : ℕ) :=
  observation F φ i j (coefficients g.coord.val (Finsupp.single () n))

def block {ι R : Type*} [CommRing R] (s b : ℕ) (v : Option ι → ℕ → R) : Factors ι R s where
  u j := shifted s b (v (some j))
  z := shifted s b (v none)
  hu _ := shifted_degree _ _ _
  hz := shifted_degree _ _ _

theorem eval_some (i : Bool) (g : JointPath G) (j : Fin F.k) (t : ℚ) :
    coeffEval s (values F φ i g (some j)) t = F.realHorizontal (atTime φ i g t) j := by
  exact (coeffEval_apply (observation F φ i (some j)) _ (qval_degree g) t).trans
    (F.real_probe_some (transport φ i) j (realificationLieHom (evaluate G.L i) (qval g t)))

theorem eval_none (i : Bool) (g : JointPath G) (t : ℚ) :
    coeffEval s (values F φ i g none) t = F.realScalar (atTime φ i g t) := by
  exact (coeffEval_apply (observation F φ i none) _ (qval_degree g) t).trans
    (F.real_probe_none (transport φ i) (realificationLieHom (evaluate G.L i) (qval g t)))

def slow (i : Bool) (g : JointPath G) (b : ℕ) :=
  block s b (values F φ i g)

theorem slow_v (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).v t = F.realHorizontal (atTime φ i g (t-b)) := by
  funext j
  refine (shifted_eval s b (values F φ i g (some j)) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_some F φ i g j (t-b)

theorem slow_w (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).w t = F.realScalar (atTime φ i g (t-b)) := by
  refine (shifted_eval s b (values F φ i g none) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_none F φ i g (t-b)

variable {F φ}

theorem slow_bounded {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 0 ≤ r) (hd : (d:ℝ) ≤ r) (hF : F.Bounds G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8)
    (i : Bool) {t : ℝ} (ht : |t-b| ≤ 2*H) :
    (slow F φ i g b).SmallAt t (windowCost s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H^n ≤ slowCost d r :=
    realForm_scaled _ (F.probe_bound _ hr hd hF (transport_bound hr hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ windowCost s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (slowCost_nonneg _ _) (h j) ht
  exact ⟨fun j => hv (some j),hv none⟩

theorem integer_eval {v : ℕ → ℝ} {z : ℕ → ℤ} (hz : ∀ n, v n = (z n:ℝ)/m) (t : ℚ) :
    (shifted s b z).eval₂ (Int.castRingHom ℝ) (t:ℝ) / m = coeffEval s v ((t-b:ℚ):ℝ) := by
  rw [shifted_eval, Rat.cast_sub, Rat.cast_natCast, coeffEval, coeffEval, Finset.sum_div]
  simp only [hz, div_mul_eq_mul_div, Int.coe_castRingHom]

variable (F φ)

/-- Shift by an integer before multiplying the rational factors. This
preserves the common denominator of the projected coefficients. -/
theorem right_factors (b : ℕ) (i : Bool) {g : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m g) :
    ∃ P : Factors (Fin F.k) ℤ s, ∀ t : ℚ,
      P.rv (m*F.common φ G.model.basis) t = F.realHorizontal (atTime φ i g (t-b)) ∧
      P.rwz (m*F.common φ G.model.basis) t = F.realScalar (atTime φ i g (t-b)) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      ∃ a : ℤ, values F φ i g j n = (a:ℝ)/(m*F.common φ G.model.basis : ℕ) :=
    F.probe_grid φ i j hm (fun a => proj_grid hm hV i a n)
  choose z hz using h
  refine ⟨block s b z, fun t => ⟨?_,?_⟩⟩
  · funext j
    exact (integer_eval (s := s) (b := b) (hz (some j)) t).trans
      (eval_some F φ i g j (t-b))
  · exact (integer_eval (s := s) (b := b) (hz none) t).trans
      (eval_none F φ i g (t-b))

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Linked
/-! # Projection of a linked comparison to an explicit two-step edge -/

noncomputable section

noncomputable section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Chowla.Direct Chowla.StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

namespace Chowla.Subdirect

variable {s d b m q : ℕ} {G : Geometry s d} {E g R : JointPath G}
  {F : Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L} {T : Nil G} {i : Bool}

/-- Read a factorized orbit from one endpoint at a rational cofactor.
The shift b sits inside the affine pullback. The resulting endpoint
therefore uses the original time q t in both projected coordinates. -/
theorem endpoint (hs : 2 ≤ s) (ha : Aligned G (E*g*R) i b q T)
    {P : Factors (Fin F.k) ℤ s}
    (hP : ∀ t : ℚ, P.rv m t = F.realHorizontal (atTime φ i R (t-b)) ∧
      P.rwz m t = F.realScalar (atTime φ i R (t-b))) (t : ℚ) :
    let X := slow F φ i E b
    let u := F.realHorizontal (atTime φ i g (t-b))
    let a := F.realScalar (atTime φ i g (t-b))
    vectorEval (2*s) (horiz F (transport φ i) T) (q*(t:ℝ)) = X.v t + u + P.rv m t ∧
    coeffEval (2*s) (vertical F (transport φ i) T) (q*(t:ℝ)) =
      X.w t + a + F.bracket.apply (X.v t) u + P.rwz m t +
      F.bracket.apply (X.v t + u) (P.rv m t) := by
  have hd : DegreeLE wt (2*s) T.orbit.log :=
    fun α h => T.orbit.degreeLE α ((show s ≤ 2*s by omega).trans_lt h)
  have he : realificationLieHom (transport φ i).toLieHom
      (eval (fun _ => q*t) T.orbit.log) =
      lieBCH s (lieBCH s (atTime φ i E (t-b)) (atTime φ i g (t-b)))
        (atTime φ i R (t-b)) := by
    rw [← atTime_aligned φ ha,atTime_mul,atTime_mul]
  dsimp only
  rw [horiz, vertical, show (q:ℝ)*t = ((q*t:ℚ):ℝ) by simp,
    orbitV_eval _ _ _ hd,orbitZ_eval _ _ _ hd,he]
  simp only [F.realHorizontal_BCH (show 1 ≤ s by omega), F.realScalar_BCH hs,
    (hP t).1,(hP t).2,slow_v,slow_w, and_self]

end Chowla.Subdirect

namespace Chowla.Terminal
open Subdirect

variable {s d h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ}

/-- The automorphism and the single right denominator are the only
    parameters left to select before the graph partition. -/
theorem Linked.raw (hl : Linked G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : F.Bounds G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) : Projected F h u p q A T Q r := by
  obtain ⟨b,hb,hb',_,_,K,g,hsplit,hA,hT,φ,hid,hφ,hψ⟩ := hl
  obtain ⟨E,w,R,m,rfl,hE,hm,hm',hR,hw⟩ := hsplit
  have hr := (Nat.cast_nonneg s).trans hsr
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  refine ⟨φ,hφ,hψ,n^2,pow_pos hn _,denom_bound hr hm' (F.common_bound φ hr hd hF hφ),?_⟩
  obtain ⟨P,hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P',hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hw] at h₁
    exact ⟨_,_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t-b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_bounded hH hE hr hd hF hφ false ht'
  have h₂ := slow_bounded hH hE hr hd hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (windowCost_nonneg s d r) h₁ h₂
  have hbnd := final_bound hr hsr hd F.hk.le
  exact ⟨fun i => (h₃.1 i).trans hbnd,h₃.2.trans hbnd⟩

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Symmetric
noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal


open Levels Direct MarkedGraph OAI.Erdos3 Real

def projectionCost (k l : ℕ) : ℕ := max k ((l+1)*120) + 2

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

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Projected
noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Terminal


open Levels Direct MarkedGraph OAI.Erdos3 Real Ladder Bipartition

def projectionIndex (k l : ℕ) := max k ((l+1)*120) + 1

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

end Chowla.Terminal
end
end

-- Chowla.Bipartition.Final
noncomputable section
noncomputable section
open Filter

namespace Chowla.Terminal


open Levels Direct MarkedGraph Real

theorem localProjection (s d : ℕ) : LocalProjection s d := by
  intro h u v p q G A T Q r he F hF hh hq hp hs hsr hd
  exact he.raw F hF hh hq hp hs hsr hd

theorem eventually_projected {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (boost D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/boost D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) :=
  projected_of_local s d k l hs hl (localProjection s d)

end Chowla.Terminal
end
end

-- Chowla.Waves.Budget
/-! # A uniform entropy budget at fixed accuracy -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Entropy.Row Real

/-- A fixed-width subband, bounded away from both the smallest primes
and the detection scale. -/
structure Strip (D H : ℕ) (P : Finset ℕ) (δ κ : ℝ) : Prop where
  pos : 0 < D
  prime : ∀ p ∈ P, p.Prime
  nonempty : P.Nonempty
  range : ∀ p ∈ P, D < p ∧ (p:ℝ) < D*(2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime (D*H)
  small : (↑(2*D):ℝ) ≤ root H
  count : (D:ℝ) ≤ 8*log D*(primes D).card
  dense : ((primes D).card:ℝ) ≤ κ*P.card
  cap : ∀ p ∈ P, weight P p * (primes D).card ≤ κ

variable {D H A : ℕ} {P : Finset ℕ} {δ κ X : ℝ}

def stage (D H : ℕ) (P : Finset ℕ) (X δ : ℝ) : Stage := ⟨P,D,H,X,width δ⟩
def trials (H : ℕ) := ⌈(log H)^2⌉₊
def degree (A : ℕ) := 2*(A+4)+2

theorem Strip.twice (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    2*D ≤ H := by
  have hr := le_self_pow₀ (n:=100) h (by decide)
  rw [root_pow] at hr
  exact_mod_cast s.small.trans hr

theorem Strip.card (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hA : log H ^ degree A ≤ (D:ℝ)) (hl : 1 ≤ log H) (hk : 8*κ ≤ log H) :
    (log H ^ (A+4))^2 ≤ (P.card:ℝ) := by
  have hd := s.pos
  have hp : 0 < log H := by linarith
  have hu := Real.log_le_log (show (0:ℝ) < D by positivity)
    (show (D:ℝ) ≤ H by exact_mod_cast (show D ≤ H by have := s.twice h; omega))
  have ht : (0:ℝ) ≤ log D := Real.log_nonneg (by exact_mod_cast hd)
  have hdens := mul_le_mul_of_nonneg_left s.dense (show 0 ≤ 8*log H by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < log H ^ 2 by positivity)
  calc
    _ = log H ^ degree A := by rw [degree, ← pow_mul, ← pow_add, mul_comm (A+4) 2, add_comm 2]
    _ ≤ _ := hA
    _ ≤ _ := s.count
    _ ≤ 8*log H*(primes D).card := by gcongr
    _ ≤ _ := hdens
    _ = (8*κ)*log H*P.card := by ring
    _ ≤ _ := by rw [sq]; gcongr

theorem trials_range (hl : 1 ≤ log H) :
    (log H)^2 ≤ (trials H:ℝ) ∧ (trials H:ℝ) ≤ 2*log H^2 := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold trials
  linarith [Nat.ceil_lt_add_one (sq_nonneg (log H)),one_le_pow₀ (n := 2) hl]

theorem Strip.cap_bound (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hl : 1 ≤ log H) (A : ℕ) :
    let M := (stage D H P X δ).messageCap (trials H * log H ^ A)
    1 ≤ M ∧ M ≤ 3*log H^(A+2) := by
  have hp := s.pos
  have hu : 2*(D:ℝ) ≤ H := by exact_mod_cast s.twice h
  have hl' := Real.log_le_log (by positivity) hu
  have h₁ : 1 ≤ (trials H:ℝ) := (one_le_pow₀ hl).trans (trials_range hl).1
  have h₂ : 1 ≤ (D:ℝ) := by exact_mod_cast hp
  have h₃ := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*D)
  dsimp only [stage, Stage.messageCap]
  refine ⟨le_add_of_nonneg_of_le h₃ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hl)),?_⟩

  have h₄ := mul_le_mul_of_nonneg_right (trials_range hl).2
    (pow_nonneg (show 0 ≤ log H by linarith) A)
  have h₅ := le_self_pow₀ hl (show A+2 ≠ 0 by omega)
  rw [pow_add] at h₅ ⊢
  linarith

theorem Strip.overlap (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    overlapCap (D*H) D ≤ 5 := by
  have hd := s.pos
  have hu := s.twice h
  have hH : 0 < H := by omega
  have h₁ : (D:ℝ) ≤ H := by exact_mod_cast (show D ≤ H by omega)
  unfold overlapCap
  push_cast
  refine add_le_of_le_sub_left ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Strip.info (s : Strip D H P δ κ) (h : 1 ≤ root H) (hl : 1 ≤ log H)
    (hc : (log H ^ (A+4))^2 ≤ (P.card:ℝ)) :
    (stage D H P X δ).infoError ((stage D H P X δ).messageCap
      (trials H * log H ^ A)) ≤ 9 / log H ^ 2 := by
  have hp : 0 < log H := by linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < (log H ^ (A+4))^2) hc
  have ho := s.overlap h
  have hb : Real.sqrt (overlapCap (D*H) D / P.card) ≤ 3/(log H^(A+4)) := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [div_pow]
    exact (div_le_div_of_nonneg_right ho hpos.le).trans (by gcongr; norm_num)
  let T := stage D H P X δ
  have h₁ := (s.cap_bound (X:=X) h hl A).2
  change T.messageCap _ * Real.sqrt (overlapCap (D*H) D / P.card) + 0 ≤ _
  rw [add_zero]
  refine (mul_le_mul h₁ hb (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show A+4 = A+2+2 by omega,pow_add _ (A+2) 2]
  field_simp
  exact le_of_eq (by ring)

/-- Approximation at a fixed accuracy is needed only for sufficiently
dense subbands at the admissible auxiliary sizes. -/
def SmallApprox (W : Waves) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ D : ℕ, log H ^ L ≤ (D:ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
      Approximation W P (D*H) (exp (-z δ))

variable {W : Waves} {t : ℝ}

theorem strip_drift (s : Strip D H P δ κ) (hd : Small δ) (hH : 0 < H) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (stage D H P X δ).Valid ∧
      (stage D H P X δ).drift * D^2 ≤ t := by
  have hξ : 0 < (2:ℝ) ^ (width δ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (pow_pos hd.pos _))
  have hD := s.pos
  let C := 32 * (↑((stage D H P 0 δ).span):ℝ)
  have hlim := (tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))).div_atTop
    (tendsto_id.const_mul_atTop (by positivity : 0 < (D:ℝ)))
  have hh : Tendsto (fun X : ℝ => (stage D H P X δ).drift) atTop (𝓝 0) := hlim
  have hh' := hh.mul_const ((D:ℝ)^2)
  rw [zero_mul] at hh'
  filter_upwards [hh.eventually (gt_mem_nhds hξ), hh'.eventually (gt_mem_nhds ht),
    eventually_gt_atTop 0] with X hx hx' hx₀

  exact ⟨⟨s.prime,s.nonempty,s.pos,hH,hx₀,width_nonneg δ,hd.width_one,
    fun p hp => (s.range p hp).1.le,fun p hp => (s.range p hp).2.le,s.coprime,hx.le⟩,hx'.le⟩

theorem least_trials (hH : 4 ≤ H) (hl : 1 ≤ log H) (hb : 9 ≤ log H * t^2) :
    log (4 * H) ≤ trials H * t^2 ∧ 9 / log H^2 ≤ t^2 := by
  have hl' : 0 < log H := by linarith
  have hx := Real.log_le_log (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ H by exact_mod_cast hH)
  constructor
  · rw [Real.log_mul (by norm_num) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (trials_range hl).1 (sq_nonneg t))
    linarith only [hx,hl',mul_le_mul_of_nonneg_left hb hl'.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hb,hl,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log H * t^2)]

theorem strip_budget (s : Strip D H P δ κ) (hd : Small δ)
    (h : 1 ≤ root H) (hH : 4 ≤ H) (hl : 1 ≤ log H)
    (hk : 8*κ ≤ log H) (hA : log H ^ degree A ≤ (D:ℝ))
    (hb : 9 ≤ log H * exp (-z δ)^2)
    (hg : (stage D H P X δ).drift * D^2 ≤ exp (-z δ)) :
    (stage D H P X δ).Budget (z δ) (trials H) (exp (-z δ)) (log H^A) (exp (-z δ)) := by
  have hz : 100 ≤ z δ := by
    unfold z
    linarith [hd.inv_sq_large (by decide : 2 ≤ 100)]
  have hn : 0 < trials H := by
    have ht := lt_of_lt_of_le (zero_lt_one.trans_le hl) (le_self_pow₀ hl (by decide : 2 ≠ 0))
    exact_mod_cast (ht.trans_le (trials_range hl).1)
  have hc := s.card h hA hl hk
  have hh := least_trials hH hl hb
  refine Stage.Budget.of_bounds hz hn (exp_pos _).le le_rfl hh.1
    (s.cap_bound h hl A).1 ((s.info h hl hc).trans hh.2) hg ?_

  have hp := lt_of_lt_of_le (by linarith : 0 < log H) (le_self_pow₀ hl
    (show A+4 ≠ 0 by omega))
  have hc' := lt_of_lt_of_le (by positivity) hc
  have hu := Real.exp_le_one_iff.mpr (show -z δ ≤ 0 by linarith)
  have he := exp_pos (-z δ)
  have h₁ : exp (-z δ)^2 ≤ exp (-z δ) := by
    rw [sq]
    exact mul_le_of_le_one_right he.le hu
  have h₂ : log H ≤ (P.card:ℝ) := by
    exact (le_self_pow₀ hl (show A+4 ≠ 0 by omega)).trans
      ((le_self_pow₀ (one_le_pow₀ hl) (by decide : 2 ≠ 0)).trans hc)
  change (P.card:ℝ)⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hc']
  linarith [mul_le_mul h₂ h₁ (sq_nonneg _) hc'.le]

end Chowla.Wave
end
end

-- Chowla.Minimax.Small
/-! # The long-row regime with a small prime scale

Here the constants may depend on a fixed target accuracy and density cap.
The input length only has to be large relative to the prime scale. The
order of the witness is independent of the requested accuracy.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Topology

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Wave Law Ladder

abbrev TestFamily := ℕ → ℝ → (ℤ → ℂ) → Prop

/-- The interval inverse theorem in the convention used by intrinsic niltests. -/
structure InverseFamily (G : TestFamily) : Prop where
  bound : ∀ s q u, G s q u → ∀ i, ‖u i‖ ≤ 1
  inverse : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
    ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s+1) M (exp (-p)) (exp (-((p+C)^C))) (G s ((p+C)^C))

/-- Geometric comparison at fixed complexity. These hypotheses only
involve complete dyadic prime bands, independently of the strip weights. -/
def SmallLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D:ℝ) →
      (↑(2*D):ℝ) ≤ root H →
      LiftPairing W (primes D) (D*H) (tests (D*H) (G s q))
        (sparseSize (exp (-q))) (exp (-q)/20) (exp (-q)/(40*κ))

variable {A : Source} {s D H : ℕ} {P : Finset ℕ} {δ κ ρ η : ℝ} {G : TestFamily}

theorem strip_sub (hδ : Small δ) (h : Strip D H P δ κ) : P ⊆ primes D := by
  intro p hp
  obtain ⟨hl,hu⟩ := h.range _ hp
  refine mem_primes.mpr ⟨⟨hl.le,?_⟩,h.prime _ hp⟩
  have hh := hu.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hδ.width_one)
    (Nat.cast_nonneg D))
  rw [Real.rpow_one, mul_comm] at hh
  exact_mod_cast hh

theorem strip_length (h : Strip D H P δ κ) : D^2 ≤ H := by
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast h.pos
  have h' : (D:ℝ) ≤ root H :=
    (Nat.cast_le.mpr (show D ≤ 2*D by omega)).trans h.small
  have he := (pow_le_pow_left₀ (Nat.cast_nonneg D) h' 2).trans
    (pow_le_pow_right₀ (hD.trans h') (by decide : 2 ≤ 100))
  rw [root_pow] at he
  exact_mod_cast he

theorem fixed_direct (hA : Direct.SourceBounds s A) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 0 < m →
      Extract.Direct A.integer (s+1) m (η^2/(16*κ)) t := by
  obtain ⟨C,_,hd⟩ := hA.direct
  let d := η^2/(16*κ)
  let p := max (C:ℝ) (-log d)
  have he : exp (-p) ≤ d :=
    (exp_le_exp.mpr (neg_le.mp (le_max_right (C:ℝ) (-log d)))).trans_eq
      (exp_log (by unfold d; positivity))
  exact ⟨_, exp_pos _, fun m hm F U hF hU hc =>
    hd p (le_max_left _ _) m hm F U hF hU (he.trans hc)⟩

theorem InverseFamily.fixed (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) (hρ : 0 < ρ) :
    ∃ q : ℝ, 2 ≤ q ∧ ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (ρ/2) (exp (-q)) (G (k-1) q) := by
  obtain ⟨C,hC,hi⟩ := h.inverse (k-1) (by omega)
  let p := max 2 (-log (ρ/2))
  have hp : 2 ≤ p := le_max_left _ _
  have hq : 2 ≤ (p+C)^C :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by omega))
  have he : exp (-p) ≤ ρ/2 := by
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by positivity))
    have hh : -log (ρ/2) ≤ p := le_max_right _ _
    linarith
  refine ⟨_,hq,?_⟩
  intro N hN f hf hg
  have hu := hi p hp N hN
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  exact hu f hf (he.trans_lt hg)

/-- The uniform threshold for D from high-order extraction is absorbed
by increasing the logarithmic exponent by one. -/
theorem small_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G) (hlift : SmallLift A.system G) :
    SmallApprox A.system := by
  intro δ hδ κ hκ
  let η := exp (-z δ)
  have hη : 0 < η := exp_pos _
  obtain ⟨t,ht,hd⟩ := fixed_direct hA hκ hη
  obtain ⟨ρ,C,hρ,hC,hhigh⟩ := Chowla.Witness.eventual_long (Nat.succ_pos s) hκ hη ht
  have hk := Chowla.Witness.joinOrder_ge_two (show 2 ≤ s + 1 by omega)
  obtain ⟨q,hq,hi⟩ := hinv.fixed hk hρ
  obtain ⟨L,hl⟩ := hlift (Chowla.Witness.joinOrder (s+1)-1) (by omega) q hq κ hκ
  refine ⟨L+1,?_⟩
  have htend : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl,htend.eventually_ge_atTop C] with H hH hh hlog
  intro D hD P hP
  have hC' : (1:ℝ) ≤ log H := (show 1 ≤ (C:ℝ) by exact_mod_cast hC).trans hlog
  have hp : C ≤ D := Nat.cast_le.mp <|
    hlog.trans ((le_self_pow₀ hC' (Nat.succ_ne_zero L)).trans hD)
  have hsub := strip_sub hδ hP
  have hcap (p : P) : ((primes D).card:ℝ) * reciprocal P p ≤ κ :=
    (mul_comm _ _).trans_le (hP.cap p p.property)
  have hhigh' := hhigh D H hp (strip_length hP) A.integer hd P hsub (reciprocal P)
    (fun _ => Band.weight_nonneg _ _) hcap
  have hN : 0 < D*H := Nat.mul_pos hP.pos (by omega)
  intro K hK
  refine calibrated hP.nonempty hsub hP.prime ?_ A.relative hcap hκ (exp_pos (-q))
    (tests_bound (hinv.bound (Chowla.Witness.joinOrder (s+1)-1) q)) (hhigh'.witness ?_) ?_ hK
  · intro p hp
    exact (mem_primes.mp (hsub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  · exact fun f hf hg => hi _ hN f hf ((half_lt_self hρ).trans_le hg)
  · exact hh D ((pow_le_pow_right₀ hC' (Nat.le_succ L)).trans hD) hP.small

end Chowla.Minimax
end
end

-- Chowla.Witness.Source
/-! # Full-interval witnesses with a fixed source of local tests

Both detection orders are selected before the stage. The resulting
complexity bound is uniform in the number of completed stages.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s : ℕ} {A : Wave.Source} {G : TestFamily}

private theorem inverse_order (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (exp (-t)) (exp (-((t+b)^b))) (G (k-1) ((t+b)^b)) := by
  obtain ⟨b,hb,hi⟩ := h.inverse (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  exact ⟨b,hb,hi⟩

private theorem inverse_stages (hs : 1 ≤ s) (h : InverseFamily G) :
    ∃ b : ℕ, ∀ j : ℕ, ∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧
      ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
        Sieve.InverseOn (stageOrder (s+1) j) N (exp (-t)) (exp (-((t+d)^d)))
          (G (stageOrder (s+1) j-1) ((t+d)^d)) := by
  obtain ⟨b₀,h₀,i₀⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 0)
  obtain ⟨b₁,h₁,i₁⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 1)
  refine ⟨b₀+b₁,?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    exact ⟨b₀,h₀,by omega,i₀⟩
  · refine ⟨b₁,h₁,by omega,?_⟩
    have he : stageOrder (s+1) j = stageOrder (s+1) 1 := by simp [stageOrder,hj]
    rw [he]
    exact i₁

/-- A full-interval witness of bounded complexity, with an arbitrary positive
    stage count or the first stage, for the reciprocal weights. -/
theorem source (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      ∃ q : ℝ, 2 ≤ q ∧ q ≤ (z+C)^C ∧
        Minimax.Witness A.system P (B*H) (reciprocal P)
          (tests (B*H) (G (stageOrder (s+1) j - 1) q)) (exp (-z)) (exp (-q)) := by
  obtain ⟨c,hc,hd⟩ := hA.direct
  obtain ⟨a,ha,hf⟩ := high_family (Nat.succ_pos s) hc
  obtain ⟨b,hb⟩ := inverse_stages hs hi
  obtain ⟨C,hC,hscale⟩ := source_scale c b ha
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh h₀ hB hP hcap
  obtain ⟨d,hd₀,hdb,hinv⟩ := hb j
  obtain ⟨ht,ht',hq,hq'⟩ := hscale hz hd₀ hdb
  let p := 5*z+c
  let t := (p+a)^a
  let q := (t+1+d)^d
  have hp : (c:ℝ) ≤ p := by unfold p; linarith
  have hp' : 0 ≤ p := (Nat.cast_nonneg c).trans hp
  have he : exp t ≤ H₀ := (exp_le_exp.mpr ht').trans h₀
  have hhigh : High A.integer P (B*H) (reciprocal P) (stageOrder (s+1) j)
      (exp (-z)) (exp (-t)) :=
    hf hp' hh he hB hP (exp_pos (2*z)) (fun _ => Levels.Band.weight_nonneg _ _)
      hcap (hd p hp) (exp_pairing_budget c hz)
  have hH₀ : 0 < H₀ := Nat.cast_pos.mp ((exp_pos t).trans_le he)
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN : 0 < B*H := by rw [hh]; positivity
  refine ⟨q,hq,hq', hhigh.witness ?_⟩
  intro f hfu hn
  refine hinv (t+1) (by change 2 ≤ t at ht; linarith) (B*H) hN f hfu ?_
  exact lt_of_lt_of_le (exp_lt_exp.mpr (by linarith : -(t+1) < -t)) hn

/-- When the test family is nested in its complexity parameter, a single
    prescribed complexity suffices. -/
theorem source_mono (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      Minimax.Witness A.system P (B*H) (reciprocal P)
        (tests (B*H) (G (stageOrder (s+1) j - 1) ((z+C)^C))) (exp (-z)) (exp (-((z+C)^C))) := by
  obtain ⟨C,hC,h⟩ := source hA hs hi
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh hh₀ hB hP hcap
  obtain ⟨q,hq,hq',hw⟩ := h hz hh hh₀ hB hP hcap
  intro v hv f hfu hp
  obtain ⟨g,⟨u,hu,hgu⟩,hg⟩ := hw v hv f hfu hp
  exact ⟨g,⟨u,hmono _ hq hq' u hu,hgu⟩, (exp_le_exp.mpr (neg_le_neg hq')).trans hg⟩

end Chowla.Witness
end
end

-- Chowla.Pair.Center
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ} (G : Geometry s d)

/-- Project a lifted group element before reduction modulo the lattice. -/
def see (i : Bool) : (square G).RealGroup →* G.model.RealGroup :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (square G).filtration.lowerCentralSeries_eq_bot)
    (hM := G.model.filtration.lowerCentralSeries_eq_bot)
    (liePiEval (M := fun _ : Bool => G.L) i)

/-- Lift a central translation on just one coordinate. -/
def put (i : Bool) (z : G.model.RealGroup) : (square G).RealGroup :=
  ⟨(LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord⟩

theorem see_put (i : Bool) (z : G.model.RealGroup) : see G i (put G i z) = z := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = z.coord
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem see_other {i j : Bool} (hij : j ≠ i) (z : G.model.RealGroup) :
    see G j (put G i z) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) j)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = 0
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) j) = 0
    rw [Pi.single_eq_of_ne hij,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem coordinate_ext {g g' : (square G).RealGroup}
    (h : ∀ i, see G i g = see G i g') : g = g' := by
  have proj (v : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) :
      TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L) v i =
        realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply NilpotentLieBCHGroup.ext
  apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L)).injective
  funext i
  rw [proj,proj]
  exact congrArg (fun x : G.model.RealGroup => x.coord) (h i)

theorem put_commute (i : Bool) (z : G.model.RealGroup) (hz : ∀ x, Commute z x)
    (x : (square G).RealGroup) : Commute (put G i z) x := by
  apply coordinate_ext G
  intro j
  rw [map_mul,map_mul]
  by_cases h : j = i
  · subst j
    rw [see_put]
    exact hz _
  · rw [see_other G h,one_mul,mul_one]

theorem put_mem (i : Bool) (K : LieSubalgebra ℚ (Bool → G.L))
    (hK : ∀ x : G.L, x ∈ LieAlgebra.center ℚ G.L → (Pi.single i x : Bool → G.L) ∈ K)
    (z : G.model.RealGroup)
    (hz : z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ) :
    (put G i z).coord ∈ realificationLieSubalgebra K := by
  have hm : (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ≤
      (K.toSubmodule.baseChange ℝ).comap
        ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (show Pi.single i x ∈ K.toSubmodule from hK x hx)
  exact hm hz

/-- The nontrivial vertical character at either endpoint rules out the
corresponding rational coordinate center in the comparison subgroup.
No relation is needed between the two characters. -/
theorem central_excludes {A D : Nil G} (hA : VerticalTest A) (hD : VerticalTest D)
    (K : LieSubalgebra ℚ (Bool → G.L))
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = A.observable (view false x) * star (D.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Excludes K := by
  intro i hK
  cases i with
  | false =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hA
    apply hc
    apply hAvoid (put G false z) (put_mem G false K hK z hz) (put_commute G false z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : true ≠ false),one_smul,he,mul_assoc]
  | true =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hD
    have hc' : star c ≠ 1 := by
      intro h
      exact hc (by simpa using congrArg star h)
    apply hc'
    apply hAvoid (put G true z) (put_mem G true K hK z hz) (put_commute G true z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : false ≠ true),one_smul,he,star_mul]
    ring

end Chowla.Pair
end
end

-- Chowla.Pair.Reduction
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ}

/-- The fixed product topology; the rational basis is the product
basis used for Small and Split. -/
def doubled (G : Geometry s d) : Geometry s (Fintype.card (Σ _ : Bool, Fin d)) := by
  let : FiniteDimensional ℚ (Bool → G.L) := (square G).basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → G.L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → G.L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → G.L)) := by
    let B := (square G).basis.baseChange ℝ
    have hc : Continuous B.equivFun :=
      IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
    exact T2Space.of_injective_continuous B.equivFun.injective hc
  exact { L := Bool → G.L, model := square G }

/-- The part of product formation used here. In particular, the orbit
identity is coefficientwise, and the observable identity holds at all
points of the product space. -/
def Products (s a : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Geometry s d) {r : ℝ} (A D : Nil G), 2 ≤ r →
  A.ComplexityLE r → D.ComplexityLE r → A.normBound ≤ 1 → D.normBound ≤ 1 →
  ∃ (T : Nil (doubled G)) (view : Bool → (square G).Space → G.model.Space),
    T.ComplexityLE ((r+a)^a) ∧
    (∀ i z x, view i (z • x) = see G i z • view i x) ∧
    (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
    (∀ x, T.eval x = A.eval x * star (D.eval x)) ∧
    (∀ i, VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      T.orbit.log = (if i then D.orbit else A.orbit).log)

/-- In the range of the product theorem, this budget also dominates
both periods and the density loss from the residue-class selection. -/
theorem period_budget {r : ℝ} {a : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a) :
    4*r ≤ (r+a)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  exact (show 4*r ≤ (r+a)^2 by nlinarith [sq_nonneg r]).trans
    (pow_le_pow_right₀ (by linarith) ha)

def sample {G : Geometry s d} (A : Nil G) (n : ℕ) : ℂ := A.eval (fun _ => n)

theorem sample_bound {G : Geometry s d} (A : Nil G) (hA : A.normBound ≤ 1) (n : ℕ) :
    ‖sample A n‖ ≤ 1 :=
  (A.norm_eval_le _).trans (by exact_mod_cast hA)

theorem sample_progression {G : Geometry s d} (A : Nil G) (b q t : ℕ) :
    (StepDrop.restrict G.model A (↑(q*b)) q).eval (fun _ => t) = sample A (q*(b+t)) := by
  rw [restrict_eval]
  simp [sample,mul_add]

theorem path_aligned {G : Geometry s d} (g : JointPath G) (i : Bool) (A : Nil G)
    (b q : ℕ)
    (he : VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
        g.coord.val = (StepDrop.restrict G.model A (↑(q*b)) q).orbit.log) :
    Aligned G g i b q A := by
  unfold Aligned
  rw [he]
  change (pull G.model.filtration.realification (((q*b : ℕ) : ℤ) : ℚ)
    q (traj G.model A)).coord.val = _
  rw [Int.cast_natCast]

/-- The full output before assuming either endpoint has a vertical
character.  We keep the biased progression and the precise test on
which the central-direction criterion was applied. -/
def Factored (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (T : Nil (doubled G))
      (view : Bool → (square G).Space → G.model.Space),
      Small (square G) K R ∧ Avoids (doubled G).model T K ∧
      Split (square G) (traj (doubled G).model T) K H R ∧
      Aligned G (traj (doubled G).model T) false b q A ∧
      Aligned G (traj (doubled G).model T) true b p D ∧
      (∀ i z x, view i (z • x) = see G i z • view i x) ∧
      (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
      ∃ (ρ : ℝ) (m n : ℕ), ρ ≤ R ∧ T.ComplexityLE ρ ∧ 0 < m ∧ (m:ℝ) ≤ exp ρ ∧
        exp (-ρ)*H ≤ n ∧ (n:ℝ) ≤ exp ρ*H ∧ Bias (doubled G).model T 0 m n ρ

theorem Factored.compared {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R : ℝ}
    (hf : Factored G h u v p q A D H R) (hA : VerticalTest A) (hD : VerticalTest D) :
    Compared G h u v p q A D H R := by
  obtain ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK,hAvoid,hS,hL,hU,hview,hobs,_⟩ := hf
  have hE := central_excludes G hA hD K view hview T.observable hobs hAvoid
  exact ⟨b,h₁,h₂,h₃,h₄,K,_,hK,hE,hS,hL,hU⟩

def Factorization (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r+C)^C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Factored G h u v p q A D (width h Q) ((r+C)^C)

theorem Factorization.comparison {C : ℕ} (h : Factorization s C) : Comparison s C := by
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hA hD hQ hq hr hδ hH he
  exact (h w hw hf hg hQ hq hr hδ hH he).compared hA hD

/-- The one-edge comparison from a product construction and the
univariate central-direction criterion. -/
theorem factor_of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨C,hC,hcost⟩ := StepDrop.compose a c
  refine ⟨C,hC,?_⟩
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hQ hq hr hδ hH he
  let R := (r+a)^a
  let H := width h₀ Q
  have hr₀ : 0 ≤ r := by linarith
  have hR : 4*r ≤ R := period_budget hr ha
  have hR₁ : 1 ≤ R := by linarith
  have hcost' : (R+c)^c ≤ (r+C)^C := hcost r hr₀
  have hH' : exp ((R+c)^c) ≤ H := (exp_le_exp.mpr hcost').trans hH
  have hH₁ : 1 ≤ H := (one_le_exp_iff.mpr (show 0 ≤ (R+c)^c from
    (zero_le_one.trans hR₁).trans (StepDrop.growth hc (zero_le_one.trans hR₁)))).trans hH'
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hδ₀ : 0 < δ := (exp_pos _).trans_le hδ
  obtain ⟨b,m,n,h₁,h₂,h₃,h₄,hm,hm',hn,hn',hs⟩ :=
    cofactor (A := sample A) (D := sample D) (r := r) (u := u) (v := v)
      hf.data hg.data hQ hq hH₁ (mul_pos hδ₀ hH₀) he
  have hb (i : ℕ) : ‖pair (sample A) (sample D) p q (b+m*i)‖ ≤ 1 := by
    rw [MarkedGraph.pair,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sample_bound A hf.norm _)).trans
      (sample_bound D hg.norm _)
  obtain ⟨hmR,hnL,hnR,hbias⟩ := density (by linarith : 1 ≤ r) hR hδ hH₀ hm' hn hn' hb hs
  let A' := StepDrop.restrict G.model A (↑(q*b)) q
  let D' := StepDrop.restrict G.model D (↑(p*b)) p
  obtain ⟨T,view,hT,hview,hobs,hev,horb⟩ := product G A' D' hr
    hf.complexity hg.complexity hf.norm hg.norm
  have hB : Bias (doubled G).model T 0 m n R := by
    have heq (i : ℕ) : T.eval (fun _ => (0:ℤ)+m*i) =
        pair (sample A) (sample D) p q (b+m*i) := by
      rw [hev,zero_add,← Nat.cast_mul]
      unfold A' D'
      rw [sample_progression,sample_progression]
      rfl
    unfold Bias
    simp_rw [heq]
    exact hbias
  obtain ⟨W,hW⟩ := adapted (fun _ : Bool => G.model) (fun _ => w) (fun _ => hw)
  obtain ⟨K,hK,hAvoid,hS⟩ := h (doubled G).model W hW T 0 m n R H hR₁ hT hH'
    (by simpa using (mul_pos (exp_pos R) hH₀).le) hm hmR hnL hnR hB
  let y := traj (doubled G).model T
  have hL : Aligned G y false b q A := path_aligned (G:=G) y false A b q (horb false)
  have hU : Aligned G y true b p D := path_aligned (G:=G) y true D b p (horb true)
  exact ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK.mono _ hcost',hAvoid,hS.mono _ hH₀ hcost',hL,hU,
    hview,hobs,R,m,n,(StepDrop.growth hc (zero_le_one.trans hR₁)).trans hcost',
    hT,hm,hmR,hnL,hnR,hB⟩

theorem of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨C,hC,hr⟩ := factor_of_products ha product hc h
  exact ⟨C,hC,hr.comparison⟩

end Chowla.Pair
end
end

-- Chowla.Pair.Comparison
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

/-- The conjugated product construction has all the quantitative and
equivariance properties required by the comparison. -/
theorem products (s : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ Products s a := by
  obtain ⟨a,ha,hcost⟩ := exists_productNiltestBudget_bound
  refine ⟨a,ha,?_⟩
  intro d G r A D hr hA hD hA' hD'
  obtain ⟨T,hT,_,horb,hev,hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  refine ⟨T,Joint.view (fun _ : Bool => G),hT.mono (hcost r (by linarith)),?_,hobs,hev,?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

/-- Full smallness, avoidance and splitting before using verticality. -/
theorem factorization {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact factor_of_products ha hprod hc h

/-- Nonabelian comparison on one edge with prescribed subgroup criterion. -/
theorem comparison {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact of_products ha hprod hc h

end Chowla.Pair
end
end

-- Chowla.Raising.Appendix
/-! # Raising for the full range of levels in Appendix A.5

We use the one-hundredth power of the base length as a scale parameter.
The estimates are uniform for current lengths `H * B^j` as long as the
level and the logarithmic net constant are below this scale.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic

def scale (H : ℕ) := (H:ℝ)^(1/100:ℝ)

/-- Common data for all levels above a base length `H`. The prime count
condition follows either from the upper weight cap and the dyadic count,
or from a direct lower bound in a narrow multiplicative interval. -/
structure Large (H B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ) : Prop where
  pos : 0 < H
  base : 0 < B
  large : 100 ≤ scale H
  height : 100 ≤ z
  cost : exp z ≤ scale H
  lower : (H:ℝ)^(1/20:ℝ) ≤ log B
  upper : log B ≤ (H:ℝ)^(1/10:ℝ)
  width : exp (-z) ≤ ξ
  narrow : ξ ≤ 1
  center : 0 < Z
  fit : (B:ℝ) ≤ Real.sqrt (log Z)
  prime : ∀ p ∈ P, Nat.Prime p
  left : ∀ p ∈ P, B < p
  right : ∀ p ∈ P, (p:ℝ) ≤ B * (2:ℝ)^ξ
  count : (B:ℝ) ≤ 32 * exp z * log B * P.card

variable {H B j J : ℕ} {P : Finset ℕ} {Z ξ z δ C : ℝ} {W : Waves}

lemma scale_pow (H : ℕ) : scale H ^ 100 = H := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_fifth (H : ℕ) : scale H ^ 5 = (H:ℝ)^(1/20:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_tenth (H : ℕ) : scale H ^ 10 = (H:ℝ)^(1/10:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

/-- The stage at level `j` in the walk. -/
def atLevel (H B : ℕ) (P : Finset ℕ) (Z ξ : ℝ) (j : ℕ) : Stage :=
  ⟨P, B, H * B^j, Z * (B:ℝ)^j, ξ⟩

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma nonempty : P.Nonempty := by
  by_contra hn
  have hb := h.count
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  exact (Nat.cast_pos.mpr h.base : (0:ℝ) < B).not_ge hb

lemma scale_one : 1 ≤ scale H := by linarith [h.large]

lemma scale_lower : scale H ^ 5 ≤ log B := (scale_fifth H).trans_le h.lower

lemma log_one : 1 ≤ log B := (one_le_pow₀ h.scale_one).trans h.scale_lower

lemma base_large : H ≤ B := by
  have hu := zero_lt_one.trans_le h.scale_one
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hr : (H:ℝ) ≤ B := by
    rw [← scale_pow H]
    apply (Real.log_le_log_iff (pow_pos hu _) hB).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    calc
      _ ≤ 100 * scale H := mul_le_mul_of_nonneg_left (Real.log_le_self hu.le) (by norm_num)
      _ ≤ scale H ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h.large hu.le
      _ ≤ scale H ^ 5 := pow_le_pow_right₀ h.scale_one (by decide : 2 ≤ 5)
      _ ≤ _ := h.scale_lower
  exact_mod_cast hr

lemma length_large (j : ℕ) : H ≤ H * B^j := Nat.le_mul_of_pos_right _ (pow_pos h.base _)

lemma log_length (hj : (j:ℝ)+4 ≤ scale H) :
    log (4 * ((H*B^j:ℕ):ℝ)) ≤ scale H ^ 11 := by
  have hH : (0:ℝ) < H := by exact_mod_cast h.pos
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hg := Real.log_le_log hH (show (H:ℝ) ≤ B by exact_mod_cast h.base_large)
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ := h.upper.trans_eq (scale_tenth H).symm
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hH.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ (j + 4 : ℝ) * log B := by linarith [h.log_one]
    _ ≤ scale H * scale H ^ 10 := mul_le_mul hj h₂ (zero_le_one.trans h.log_one)
      (zero_le_one.trans h.scale_one)
    _ = _ := by ring

lemma room (hj : (j:ℝ)+4 ≤ scale H) :
    (atLevel H B P Z ξ j).Room (scale H) z where
  large := h.large
  height := h.height
  cost := h.cost
  base := by rw [scale_pow]; exact_mod_cast h.base_large
  length := by rw [scale_pow]; exact_mod_cast h.length_large j
  logB := h.log_one
  logBase := h.upper.trans_eq (scale_tenth H).symm
  logLength := h.log_length hj
  count := h.count

lemma coprime (j : ℕ) (p : ℕ) (hp : p ∈ P) :
    Nat.Coprime p (B*(H*B^j)) := by
  have hn (m : ℕ) (hm : 0 < m) (hb : m ≤ B) : Nat.Coprime p m :=
    (h.prime _ hp).coprime_iff_not_dvd.mpr fun hd =>
      ((h.left p hp).not_ge ((Nat.le_of_dvd hm hd).trans hb))
  have hB := hn B h.base le_rfl
  exact hB.mul_right ((hn H h.pos h.base_large).mul_right (hB.pow_right j))

lemma center_fit (j : ℕ) : (B:ℝ)^2 ≤ log (Z * (B:ℝ)^j) := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr h.base
  have hf := (Real.le_sqrt' hb).mp h.fit
  rw [Real.log_mul h.center.ne' (by positivity), Real.log_pow]
  exact le_add_of_le_of_nonneg hf (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.log_one))

/-- Uniform in the center, prime set, and current level. -/
lemma parameters (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H) :
    (atLevel H B P Z ξ j).Valid ∧
    (atLevel H B P Z ξ j).Budget z (samples (scale H)) (((H*B^j:ℕ):ℝ)⁻¹)
      (C * log (4 * ((H*B^j:ℕ):ℝ))) (exp (-z)) :=
  (h.room hj).valid_and_budget h.prime h.nonempty (fun _ hp => (h.left _ hp).le)
    h.right (h.coprime j) h.width h.narrow
    (mul_pos h.center (pow_pos (Nat.cast_pos.mpr h.base) _)) (h.center_fit j) hC hCu

/-- One level of the large-prime raising lemma. -/
theorem raised (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H)
    (hW : Relative W)
    (hnet : AtomNet W (H*B^j) (((H*B^j:ℕ):ℝ)⁻¹) (C * log (4 * ((H*B^j:ℕ):ℝ))))
    (happ : Approximation W P (H*B^(j+1)) (exp (-z))) :
    Ladder.Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1))
      (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨hv,hb⟩ := h.parameters hj hC hCu
  have hN : (atLevel H B P Z ξ j).N = H*B^(j+1) := by
    change B*(H*B^j) = _
    ring
  have hY : (atLevel H B P Z ξ j).Y = Z * (B:ℝ)^(j+1) := by
    change (B:ℝ)*(Z*(B:ℝ)^j) = _
    ring
  rw [← hN] at happ
  rw [← hY, ← hN]
  intros r k a hr hr₁ hk hk₁ ha hc
  exact hv.raised hW hb hnet happ hr hr₁ hk hk₁ ha hc

end Large

/-- Polynomials in the block length have logarithms linear in its log. -/
structure WaveNets (W : Waves) : Prop where
  relative : Relative W
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℕ in Filter.atTop,
    AtomNet W h (h:ℝ)⁻¹ (C * log (4 * (h:ℝ)))

end Chowla.Raise
end
end
