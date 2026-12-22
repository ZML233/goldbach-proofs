import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A076Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A078Terminal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A089CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A090Subdirect

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Subdirect.Projected
/-! # Projected two-step edge before choosing a common automorphism -/

noncomputable section

noncomputable section

namespace ArrayChowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair Subdirect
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

end ArrayChowla.Terminal
end
end

-- Chowla.Subdirect.QEval
/-! # Evaluation at a rational cofactor -/

noncomputable section

noncomputable section

namespace ArrayChowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair ArrayChowla.Terminal ArrayChowla.PrimeTwist.Spectrum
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
    rw [qval,ArrayChowla.OrbitNet.univariate_sum _ (qval_degree g), map_sum]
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

end ArrayChowla.Subdirect
end
end

-- Chowla.PrimeTwist.Palette
/-! # A common integral form after deleting exceptional vertices -/

noncomputable section
open Finset ArrayChowla.Lift
namespace ArrayChowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι] {E : Edges α} {P : Finset ℕ} {S : Finset α}
  {Y T : ℝ}

private theorem palette_bound (ι : Type*) [Fintype ι] (k : ℕ) (ht : 2 ≤ T) :
    ((CentralLift.box (T^k) (0 : ι → ℝ)).card:ℝ) ≤ T^((k+3) * Fintype.card ι) := by
  rw [CentralLift.box_card,CentralLift.paletteSize,Nat.cast_pow,pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have ht₁ : 1 ≤ T := by linarith
  have hk : 1 ≤ T^k := one_le_pow₀ ht₁
  have hh : (CentralLift.digits (T^k):ℝ) < T^k+1+1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₃ : (8:ℝ) ≤ T^3 := by
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ht 3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_add]
  linarith only [hh,hk,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hk)]

/-- Extract a single nonzero bounded form whose property holds simultaneously
on many vertices. Both the vertex fraction and the coefficient bound are
explicit powers of the same parameter. -/
theorem common_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (k : ℕ) (H : α → (ι → ℤ) → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m) :
    ∃ (U : Finset α) (m : ι → ℤ), U ⊆ S ∧
      Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card ∧
      m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ ∀ i ∈ U, H i m := by
  classical
  let f := fun i => ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m
  obtain ⟨V,hV,hsize,hf⟩ := many_of_supported hl hb ht hm f hs
  have hY : 0 < Y := by
    have hpos : 0 < Y * (P.card:ℝ)^2 := by
      by_contra! h
      obtain ⟨i,hi,_⟩ := hs ∅ (empty_subset _) (by simpa [countEdges] using h)
      exact notMem_empty _ hi
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have ht₀ : 0 < T := by linarith
  have hV' : 0 < (V.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hsize) (by positivity)
  unfold f at hf
  choose! m hm₀ hmt hmH using hf
  let A := CentralLift.box (T^k) (0 : ι → ℝ)
  have ha : ∀ i ∈ V, m i ∈ A := by
    intro i hi
    exact CentralLift.mem_box (fun t => by simpa using hmt i hi t)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hV')
  have hc : A.card • (Y / T^(3 + (k+3) * Fintype.card ι)) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
    calc
      _ ≤ T^((k+3) * Fintype.card ι) * (T^3 * (V.card:ℝ)) :=
        mul_le_mul (palette_bound ι k ht) hsize hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to ha ⟨_,ha i hi⟩ hc
  let U := V.filter fun i => m i = w
  have hu : Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hw
  have hu' : 0 < (U.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hu) (by positivity)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp hu')
  obtain ⟨hj',hw'⟩ := mem_filter.mp hj
  refine ⟨U,w,(filter_subset _ _).trans hV,hu,hw' ▸ hm₀ j hj',hw' ▸ hmt j hj',?_⟩
  intro l h
  obtain ⟨hl',he⟩ := mem_filter.mp h
  exact he ▸ hmH l hl'

end ArrayChowla.PrimeTwist.Spectrum
end
