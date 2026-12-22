import Mathlib
import Conjectures.Erdos.P436.C52LocalSieve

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

-- Chowla.Minimax.Native
/-! # The track of a intrinsic rational filtered nilmanifold -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct NNReal

namespace Chowla.Minimax
open Direct

variable {s d : ℕ} (D : Geometry s d)

/-- Trajectories are the original one-variable polynomial orbit group. -/
def track : Track :=
  letI := D.model.metricSpace
  polynomial D.model.filtration.realification D.model.realLattice

theorem track_eval (p : ℕ) (b : Fin p) (g : D.Orbit) (n : ℤ) :
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => n) ((track D).L p b g) =
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem track_log (p : ℕ) (b : Fin p) (g : D.Orbit) :
    ((track D).L p b g : D.Orbit).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

theorem track_word {q : ℝ} (a : D.Observable q) (g : D.Orbit) (n : ℕ) :
    a.val.observable ((track D).read g n) = Geometry.word a g n := rfl

theorem track_regular {q : ℝ} (a : D.Observable q) :
    Regular (track D).d (Real.exp q) a.val.observable := by
  let := D.model.metricSpace
  have hbound : (a.val.lipBound:ℝ) ≤ Real.exp q := by
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    linarith only [hb, a.val.normBound.coe_nonneg]
  refine ⟨fun x => (a.val.norm_le x).trans (by exact_mod_cast a.property.2),?_⟩
  intro x y
  change D.model.Space at x y
  change ‖a.val.observable x - a.val.observable y‖ ≤ Real.exp q * dist x y
  rw [← dist_eq_norm]
  exact (a.val.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right hbound dist_nonneg)

/-- Only the geometry belongs to the admitted class. No orbit or
observable is fixed by this condition. -/
def admitted (s : ℕ) (q : ℝ) (R : Track) : Prop :=
  ∃ d, ∃ D : Geometry s d, D.model.GeometryComplexityLE q ∧ R = track D

theorem track_tests (s : ℕ) (q : ℝ) :
    Track.Tests (admitted s q) (Real.exp q) (NativeWord s q) := by
  rintro _ ⟨d,D,T,hT,hb,rfl⟩
  let a : D.Observable q := ⟨T,hT,hb⟩
  exact ⟨track D,⟨d,D,hT.1,rfl⟩,T.orbit,T.observable,track_regular D a,fun _ => rfl⟩

end Chowla.Minimax
end
end

-- Chowla.Direct.Target
/-! # Required comparison for the bundle of sparse witnesses -/

noncomputable section
noncomputable section

open Real
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track admitted track)

/-- At the indicated input precision, the base can contain exponentially
many factors. The extra fiber has bounded dimension independently of
that precision. -/
def BundleComparison (s s₀ k C : ℕ) (q₀ : ℝ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+C)^C) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, admitted s q (R i)) →
      ∀ {k' : ℕ}, k' ≤ k → ∀ F : Geometry s₀ k', F.model.GeometryComplexityLE q₀ →
        (Track.bundle R).Comparison (track F) (Law.primes P) (P*H)
          (exp q) (exp q₀) (1/T) (1/T)

end Chowla.Direct
end
end

-- Chowla.Direct.Joint
/-! # Product manifold for a finite tuple of tracks

The product lifts tuples of polynomial trajectories simultaneously.
Each coordinate projection is a filtered Lie map and its value agrees
before as well as after passage to the lattice quotient.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Real (exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (track)
open NilpotentLieFiltration (piRealOrbit_eval)

namespace Joint

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

theorem bound {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) :
    (space D).model.GeometryComplexityLE ((p+2)^2) :=
  pi_geometry (factors D) hp hι hD

def view (i : ι) : (space D).model.Space → (D i).model.Space :=
  productProjection (factors D) i

theorem height (i : ι) {p : ℝ} (hp : 0 ≤ p) (k : Fin (d i))
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight ((D i).model.basis.repr (projection D i ((space D).model.basis j)) k) ≤ p :=
  rationalLogHeight_le_of_height (productProjection_matrix_height (factors D) i j k)
    (by simpa using Real.one_le_exp_iff.mpr hp)

theorem view_read (i : ι) (g : (space D).Orbit) (n : ℕ) :
    view D i ((track (space D)).read g n) = (track (D i)).read (project D i g) n :=
  congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
    (projectOrbit_eval (space D).model.filtration (D i).model.filtration
      (projection D i) (layers D i) g (fun _ => n)).symm

theorem view_combine (i : ι) (g : ∀ i, (D i).Orbit) (n : ℕ) :
    view D i ((track (space D)).read (combine D g) n) = (track (D i)).read (g i) n := by
  rw [view_read,project_combine]

theorem lip {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) (i : ι)
    (x y : (space D).model.Space) :
    (track (D i)).d (view D i x) (view D i y) ≤
      exp ((p^2+p+3)^2) * (track (space D)).d x y := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let := (pi (factors D)).metricSpace
  let := (D i).model.metricSpace
  exact ((productProjection_lipschitz (factors D) i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (productProjection_lipschitz_bound (factors D) hp hι hD i)
      ((track (space D)).nonneg x y))

/-- Product observable evaluated along the simultaneous trajectory. -/
def test {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) : (space D).Observable (productNiltestBudget p) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let T := fun i => (a i).val
  have hc (i : ι) : (T i).ComplexityLE p := (a i).property.1
  have hb (i : ι) : (T i).normBound ≤ 1 := (a i).property.2
  exact ⟨unitBoundedPiNiltest (factors D) T hp hι hc hb,
    unitBoundedPiNiltest_complexity (factors D) T hp hι hc hb,le_rfl⟩

theorem test_orbit {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) :
    (test D hp hι a).val.orbit = combine D (fun i => (a i).val.orbit) := rfl

theorem test_observable {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (z : (space D).model.Space) :
    (test D hp hι a).val.observable z = ∏ i, (a i).val.observable (view D i z) := rfl

theorem test_eval {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (x : Unit → ℤ) :
    (test D hp hι a).val.eval x = ∏ i, (a i).val.eval x := by
  rw [Niltest.eval,test_observable,test_orbit]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (a i).val.observable
    (congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
      (piRealOrbit_eval (fun j => (D j).model.filtration) (fun j => (a j).val.orbit) x i))

end Joint
end Chowla.Direct
end
end

-- Chowla.Direct.Cross
/-! # A test on the product with its conjugate partner -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct.Joint

theorem exists_cross {s d : ℕ} (G : Geometry s d) {p : ℝ} (hp : 2 ≤ p)
    (A B : G.model.Niltest (fun _ : Unit => 1))
    (hA : A.ComplexityLE p) (hB : B.ComplexityLE p)
    (hA' : A.normBound ≤ 1) (hB' : B.normBound ≤ 1) :
    ∃ T : (space (fun _ : Bool => G)).model.Niltest (fun _ : Unit => 1),
      T.ComplexityLE (productNiltestBudget p) ∧ T.normBound ≤ 1 ∧
      T.orbit = combine (fun _ : Bool => G) (fun i => if i then B.orbit else A.orbit) ∧
      (∀ x, T.eval x = A.eval x * star (B.eval x)) ∧
      (∀ z, T.observable z = A.observable (view (fun _ : Bool => G) false z) *
        star (B.observable (view (fun _ : Bool => G) true z))) := by
  let D := fun _ : Bool => G
  let a : Bool → G.Observable p
    | false => ⟨A,hA,hA'⟩
    | true => ⟨B.conjugate,hB,hB'⟩
  have h₀ : 0 ≤ p := by linarith
  have hι : (Fintype.card Bool:ℝ) ≤ p := by simpa using hp
  let S := test D h₀ hι a
  refine ⟨S.val,S.property.1,S.property.2,?_,?_,?_⟩
  · refine (test_orbit D h₀ hι a).trans (congrArg (combine D) ?_)
    funext i
    cases i <;> rfl
  · intro x
    dsimp only [S]
    rw [test_eval D h₀ hι a,Fintype.prod_bool]
    exact mul_comm _ _
  · intro z
    dsimp only [S]
    rw [test_observable D h₀ hι a,Fintype.prod_bool]
    exact mul_comm _ _

end Chowla.Direct.Joint
end
end

-- Chowla.Direct.Product
/-! # Products and constants as intrinsic words on the product nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

namespace Chowla.Direct.NativeWord

/-- The unit observable bound is retained, even when the number of
factors grows with the budget. -/
theorem prod {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ} (hι : (Fintype.card ι : ℝ) ≤ p)
    (u : ι → ℤ → ℂ) (hu : ∀ i, NativeWord s p (u i)) :
    NativeWord s (productNiltestBudget p) (fun x => ∏ i, u i x) := by
  classical
  have hp := (Nat.cast_nonneg _).trans hι
  unfold NativeWord at hu
  choose d D T hT using hu
  let a : ∀ i, (D i).Observable p := fun i => ⟨T i,(hT i).1,(hT i).2.1⟩
  let S := Joint.test D hp hι a
  refine ⟨_,Joint.space D,S.val,S.property.1,S.property.2,?_⟩
  funext x
  refine (Joint.test_eval D hp hι a (fun _ => x)).trans ?_
  exact Finset.prod_congr rfl (fun i _ => congrFun (hT i).2.2 x)

theorem exists_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ, (∀ i, NativeWord s p (u i)) →
        NativeWord s ((p+C)^C) (fun x => ∏ i, u i x) := by
  obtain ⟨C,hC,hbound⟩ := exists_productNiltestBudget_bound
  refine ⟨C,hC,?_⟩
  intro ι _ s p hι u hu
  exact (prod hι u hu).mono (hbound p ((Nat.cast_nonneg _).trans hι))

theorem exists_mul :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s : ℕ} {p : ℝ}, 2 ≤ p → ∀ u v : ℤ → ℂ,
      NativeWord s p u → NativeWord s p v →
        NativeWord s ((p+C)^C) (fun x => u x * v x) := by
  obtain ⟨C,hC,hprod⟩ := exists_prod
  refine ⟨C,hC,?_⟩
  intro s p hp u v hu hv
  have h : ∀ i : Fin 2, NativeWord s p (![u,v] i) := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  simpa [Fin.prod_univ_two] using hprod (by simpa using hp) ![u,v] h

/-- The empty product of model spaces realizes constant tests, so the
zero word in the source requires no nonemptiness hypothesis. -/
theorem const (s : ℕ) {p : ℝ} (hp : 4 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun _ => z) := by
  let d := fun _ : Empty => 0
  let D : ∀ i, Geometry s (d i) := fun i => nomatch i
  let G := Joint.space D
  have hgeom : G.model.GeometryComplexityLE p :=
    (Joint.bound D (p := 0) le_rfl (by simp) (fun i => nomatch i)).mono G.model
      (by norm_num; exact hp)
  let T := RationalFilteredNilmanifold.Niltest.const G.model (fun _ : Unit => 1) z
  have hb : T.normBound ≤ 1 := by
    change ‖z‖₊ ≤ 1
    exact_mod_cast hz
  refine ⟨_,G,T,⟨hgeom,?_⟩,hb,rfl⟩
  change Real.log (2 + ‖z‖ + 0) ≤ p
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + ‖z‖ + 0)]

end Chowla.Direct.NativeWord
end
end

-- Chowla.Direct.Degree
/-! # Putting products of different degrees under one detector -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Direct.NativeWord

theorem raiseStep {s t : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u)
    (hst : s ≤ t) : NativeWord t (raisedNiltestBudget p) u := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let E : Geometry t d := { L := D.L, model := D.model.raiseStep hst }
  have hp := (Nat.cast_nonneg d).trans hT.1.1
  exact ⟨d,E,T.raiseStep hst,T.raiseStep_complexity hst hp hT,hb,
    funext fun x => T.raiseStep_eval hst (fun _ => x)⟩

theorem exists_mixed_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ,
      (∀ i, ∃ d ≤ s, NativeWord d p (u i)) →
      NativeWord s ((p+C)^C) (fun x => ∏ i, u i x) := by
  obtain ⟨c,_,hprod⟩ := exists_prod
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + 2)^2 + 3
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c)^c)
  refine ⟨C,hC,?_⟩
  intro ι _ s p hι u hu
  have hp := (Nat.cast_nonneg _).trans hι
  have h (i : ι) : NativeWord s (raisedNiltestBudget p) (u i) := by
    obtain ⟨d,hd,hi⟩ := hu i
    exact hi.raiseStep hd
  refine (hprod (hι.trans (le_raisedNiltestBudget p)) u h).mono ?_
  simpa [Q,X,raisedNiltestBudget,Polynomial.eval₂_pow] using hbudget p hp

end Chowla.Direct.NativeWord
end

-- Chowla.Direct.Readout
/-! # Transporting a lift comparison to products of tracks

Only comparison of the observations is used. Parameterizations of
the two trajectory groups may differ and no coordinates need be
selected in the quotient.
-/

noncomputable section

noncomputable section
open Real (exp exp_add exp_pos exp_le_exp)
open Finset
open scoped BigOperators

namespace Chowla.Direct

open Minimax (Track)
open LocalLift

/-- Every trajectory on one side reads as a trajectory on the other
side, and conversely. -/
structure Readout (D A : Track) (p : ℝ) where
  view : D.X → A.X
  lip : ∀ x y, A.d (view x) (view y) ≤ exp p * D.d x y
  lift : ∀ a : A.G, ∃ g : D.G, ∀ n, view (D.read g n) = A.read a n
  down : ∀ g : D.G, ∃ a : A.G, ∀ n, view (D.read g n) = A.read a n

namespace Readout

variable {D E A : Track} {p r : ℝ}

def mono (R : Readout D A p) (h : p ≤ r) : Readout D A r :=
  { R with lip := fun x y =>
    (R.lip x y).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (D.nonneg _ _)) }

def comp (R : Readout D A p) (S : Readout E D r) : Readout E A (p + r) where
  view := R.view ∘ S.view
  lip x y := by
    rw [exp_add,mul_assoc]
    exact (R.lip _ _).trans (mul_le_mul_of_nonneg_left (S.lip _ _) (exp_pos _).le)
  lift a := by
    obtain ⟨g,hg⟩ := R.lift a
    obtain ⟨j,hj⟩ := S.lift g
    exact ⟨j,fun n => (congrArg _ (hj n)).trans (hg n)⟩
  down j := by
    obtain ⟨g,hg⟩ := S.down j
    obtain ⟨a,ha⟩ := R.down g
    exact ⟨a,fun n => (congrArg _ (hg n)).trans (ha n)⟩

end Readout

/-- The readout for a genuine two-factor product, with the first
projection marked. It supplies exactly the two directions needed to
compare the fibers. -/
structure ProductReadout (J D E : Track) (π : J.G →* D.G) (p : ℝ) where
  view : J.X → D.X × E.X
  lip : ∀ x y, (D.product E).d (view x) (view y) ≤ exp p * J.d x y
  lift : ∀ g h, ∃ j, π j = g ∧ ∀ n, view (J.read j n) = (D.read g n,E.read h n)
  down : ∀ j, ∃ h, ∀ n, view (J.read j n) = (D.read (π j) n,E.read h n)

def trackOrbit (J D : Track) (π : J.G →* D.G) : Orbit D.G J.G J.X where
  π := π
  read := J.read
  d := J.d
  nonneg := J.nonneg

namespace ProductReadout

variable {J D E A B : Track} {π : J.G →* D.G} {p r : ℝ}

theorem surjective (V : ProductReadout J D E π p) : Function.Surjective π := by
  intro g
  obtain ⟨j,hj,_⟩ := V.lift g 1
  exact ⟨j,hj⟩

def observe (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x : J.X) : A.X × B.X :=
  (R.view (V.view x).1,S.view (V.view x).2)

theorem observe_lip (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    (x y : J.X) :
    (A.product B).d (V.observe R S x) (V.observe R S y) ≤ exp (r+p) * J.d x y := by
  rw [exp_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (V.lip x y) (exp_pos r).le)
  exact max_le ((R.lip _ _).trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (exp_pos r).le))
    ((S.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos r).le))

/-- The enlarged comparison must hold only over the image of the
projection. A global lift supplies that membership automatically. -/
theorem transfer (V : ProductReadout J D E π p) (R : Readout D A r) (S : Readout E B r)
    {N Q K : ℕ} {P : Finset ℕ} {ε δ : ℝ}
    (hK : Q * (⌈exp (r+p)⌉₊ + 1) ≤ K)
    (h : ∀ g ∈ π.range, ((trackOrbit J D π).problem D.L g N K).Holds P N ε δ)
    (a : A.G) : ((A.product B).problem A.L a N Q).Holds P N ε δ := by
  obtain ⟨g,hg⟩ := R.lift a
  obtain ⟨j,hj⟩ := V.surjective g
  obtain ⟨X,hX,hgood⟩ := h g ⟨j,hj⟩
  refine ⟨X,hX,?_⟩
  rintro ℓ b hb F hF - ⟨⟨a',b'⟩,ha',rfl⟩ U hU
  change a' = A.L ℓ.val b a at ha'
  subst a'
  obtain ⟨y,hy⟩ := S.lift b'
  obtain ⟨j',hπj,hj'⟩ := V.lift (D.L ℓ.val b g) y
  let φ := V.observe R S
  have hd : Distortion N 1 ⌈exp (r+p)⌉₊ (A.product B).d J.d (fun _ => φ) := by
    intro n _ m _ _ x y
    exact (V.observe_lip R S x y).trans
      (mul_le_mul (Nat.le_ceil _) (le_add_of_nonneg_left (abs_nonneg _))
        (J.nonneg _ _) (Nat.cast_nonneg _))
  have hQ : Q * 1 ≤ K := (Nat.mul_le_mul_left Q (Nat.le_add_left _ _)).trans hK
  have hF' := pullback hF (fun _ => φ) (by decide : 0 < 1) J.nonneg hd hQ hK
  have hh : ∀ i, φ (J.read j' i) = (A.read (A.L ℓ.val b a) i,B.read b' i) := by
    intro i
    change (R.view (V.view _).1,S.view (V.view _).2) = _
    rw [hj']
    simp only [D.sample,A.sample,hg,hy]
  have he : ∀ t ∈ ((trackOrbit J D π).problem D.L g N K).globalLifts,
      (𝔼 n ∈ range N, (F n (φ (t n))).re) ≤ U := by
    rintro _ ⟨z,hz,rfl⟩
    change π z = g at hz
    obtain ⟨w,hw⟩ := V.down z
    obtain ⟨l,hl⟩ := S.down w
    refine le_trans (le_of_eq ?_) (hU _ ⟨(a,l),rfl,rfl⟩)
    refine expect_congr rfl (fun i _ => ?_)
    change (F i (φ (J.read z i))).re = (F i (A.read a i,B.read l i)).re
    unfold φ observe
    rw [hw,hz]
    simp only [hg,hl]
  refine le_trans (le_of_eq ?_)
    (hgood ℓ b hb _ hF' _ ⟨j',hπj,rfl⟩ U he)
  apply expect_congr rfl
  intro i _
  change _ = (F _ (φ (J.read j' i))).re
  rw [hh]
  rfl

end ProductReadout
end Chowla.Direct
end
end

-- Chowla.Minimax.Precision
/-! # Explicit integer tolerances for a product comparison -/

noncomputable section
noncomputable section
open Real

namespace Chowla.Minimax

/-- The period, number of intervals, and Lipschitz bound required of the comparison. -/
def testSize (q L : ℝ) : ℕ := ⌈exp q + L + 3⌉₊

/-- Simultaneous inverse tolerance for a list of M source manifolds. -/
def tolerance (q κ : ℝ) (M : ℕ) : ℕ := ⌈40 * (1+κ) * (M+1) * exp q⌉₊

variable {q κ L : ℝ} {M : ℕ}

theorem testSize_bounds (q : ℝ) (hL : 0 ≤ L) :
    3 ≤ testSize q L ∧ exp q + L ≤ testSize q L ∧ (testSize q L : ℝ) ≤ exp q + L + 4 := by
  have hi : exp q + L + 3 ≤ (testSize q L : ℝ) := Nat.le_ceil _
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp q + L + 3)
  unfold testSize at *
  have h₃ : (3:ℝ) ≤ ⌈exp q + L + 3⌉₊ := by linarith only [hi,hL, exp_pos q]
  exact ⟨by exact_mod_cast h₃, by linarith only [hi], by linarith only [hu]⟩

theorem sparseSize_exp (hq : 0 ≤ q) :
    (sparseSize (exp (-q)) : ℝ) ≤ 5 * exp (2*q) := by
  have hs := sparseSize_upper (exp_pos (-q)) (exp_le_one_iff.mpr (by linarith))
  rw [exp_neg, inv_pow, div_inv_eq_mul, ← exp_nat_mul, Nat.cast_ofNat] at hs
  rwa [exp_neg]

theorem tolerance_pos (q : ℝ) (hκ : 0 < κ) (M : ℕ) : 0 < tolerance q κ M :=
  Nat.ceil_pos.mpr (by positivity)

theorem tolerance_error (q : ℝ) (hκ : 0 < κ) (M : ℕ) :
    (1:ℝ) / tolerance q κ M ≤ exp (-q) / 20 ∧
      (1:ℝ) / tolerance q κ M ≤ exp (-q) / (40*κ) / (M+1) := by
  have hT : 0 < (tolerance q κ M:ℝ) := Nat.cast_pos.mpr (tolerance_pos q hκ M)
  have hi : 40 * (1+κ) * (M+1) * exp q ≤ (tolerance q κ M : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ (M:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hκ.le) hm
  have hy := mul_le_mul_of_nonneg_right hx (exp_pos q).le
  have hz := mul_le_mul_of_nonneg_right hm (exp_pos q).le
  rw [exp_neg]
  constructor
  · field_simp
    linarith only [hi,hy,exp_pos q]
  · field_simp
    linarith only [hi,hz,exp_pos q]

theorem tolerance_large (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ (80*((M:ℝ)+1)+1)*exp (3*q) := by
  have hu := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 40 * (1+exp (2*q)) * (M+1) * exp q)
  have hh : exp q ≤ exp (3*q) := exp_le_exp.mpr (by linarith)
  have h₁ : 1 ≤ exp (3*q) := one_le_exp_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ M+1)
  have he : exp (2*q)*exp q = exp (3*q) := by rw [← exp_add]; congr 1; ring
  have he' : (M+1:ℝ)*(exp (2*q)*exp q) = (M+1:ℝ)*exp (3*q) :=
    congrArg (fun z => (M+1:ℝ)*z) he
  unfold tolerance
  linarith only [hu,h₁,hm,he']

/-- It suffices to establish the single inverse tolerance in both slots. -/
theorem comparison_of_uniform {A B : Track} {S : Finset ℕ} {N : ℕ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (h : ∀ g : A.G, ((A.product B).problem A.L g N (testSize q L)).Holds S N
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨h₁,h₂,_⟩ := testSize_bounds q hL
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨_,h₁,h₂,(h g).mono he hd⟩

theorem comparison_reduce {A B : Track} {S : Finset ℕ} {N : ℕ} {r : ℝ}
    (hκ : 0 < κ) (hqr : q ≤ r)
    (h : A.Comparison B S N (exp r) L
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨Q,hQ,hKL,hc⟩ := h g
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨Q,hQ,(add_le_add (exp_le_exp.mpr hqr) le_rfl).trans hKL,hc.mono he hd⟩

theorem tolerance_exp (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ exp (80*((M:ℝ)+1)+1 + 3*q) := by
  rw [exp_add]
  exact (tolerance_large hq M).trans
    (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (exp_pos _).le)

theorem enlarge_size {r : ℝ} {d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    r ≤ exp ((r + d)^d) := by
  have hh : 1 ≤ r+d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans
    (le_self_pow₀ hh (by omega))).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))

end Chowla.Minimax
end
end

-- Chowla.Direct.ProductScale
/-! # Complexity of a product of exponentially many factors

One application of growth covers the product geometry and the Lipschitz
loss of taking the coordinate observations. The second application
adjoins the fixed fiber. All these quantities are *logarithmic* budgets.
-/

noncomputable section

noncomputable section
open Real OAI.Erdos3

namespace Chowla.Direct.ProductScale

def growth (x : ℝ) : ℝ := x + (x+2)^2 + (x^2+x+3)^2

theorem le_growth (x : ℝ) : x ≤ growth x :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem geometry {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 ≤ growth x :=
  (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem readout {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 + (x^2+x+3)^2 ≤ growth x := by
  unfold growth
  rw [add_assoc x]
  exact le_add_of_nonneg_left hx

theorem projection {x : ℝ} (hx : 0 ≤ x) : (x^2+x+3)^2 ≤ growth x :=
  le_add_of_nonneg_left (add_nonneg hx (sq_nonneg _))

def initial (q q₀ : ℝ) (m : ℕ) := q + q₀ + m + 2

def total (x : ℝ) := x + growth x + growth (growth x) + 10

def liftedSize (q q₀ x : ℝ) : ℕ :=
  Minimax.testSize q (exp q₀) * (⌈exp (growth x + growth (growth x))⌉₊ + 1)

theorem initial_bounds {q q₀ : ℝ} (hq : 2 ≤ q) (h₀ : 0 ≤ q₀) (m : ℕ) :
    let x := initial q q₀ m
    2 ≤ x ∧ q ≤ x ∧ q₀ ≤ x ∧ (m:ℝ) ≤ x := by
  dsimp only [initial]
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem total_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ total x ∧ growth (growth x) ≤ total x := by
  have h := le_growth x
  have h' := le_growth (growth x)
  unfold total
  exact ⟨by linarith,by linarith⟩

theorem liftedSize_bounds {x q q₀ : ℝ} (hx : 0 ≤ x) (hq : q ≤ x) (h₀ : q₀ ≤ x) :
    1 ≤ liftedSize q q₀ x ∧ (liftedSize q q₀ x:ℝ) ≤ exp (total x) := by
  obtain ⟨hQ,_,hu⟩ := Minimax.testSize_bounds q (exp_pos q₀).le
  unfold liftedSize
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  let y := growth x + growth (growth x)
  have h₁ : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have h₂ : 1 ≤ exp y := one_le_exp_iff.mpr
    (add_nonneg (hx.trans (le_growth x)) (hx.trans ((le_growth x).trans (le_growth _))))
  have hQ' : (Minimax.testSize q (exp q₀):ℝ) ≤ exp (x+6) := by
    rw [exp_add x 6]
    have h6 : (6:ℝ) ≤ exp 6 := by linarith [add_one_le_exp (6:ℝ)]
    linarith only [hu,exp_le_exp.mpr hq,exp_le_exp.mpr h₀,h₁,
      mul_le_mul_of_nonneg_left h6 (exp_pos x).le]
  have hR : (⌈exp y⌉₊:ℝ) + 1 ≤ exp (y+4) := by
    rw [exp_add y 4]
    have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp (4:ℝ)]
    linarith only [h₂,Nat.ceil_lt_add_one (exp_pos y).le,
      mul_le_mul_of_nonneg_left h4 (exp_pos y).le]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hQ' hR (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  unfold y total
  ring

/-- One exponent depending only on the original precision q₀ covers
both the model parameters and the enlarged testing size. -/
theorem bound (q₀ : ℝ) (h₀ : 0 ≤ q₀) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ}, 2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
      total (initial q q₀ m) ≤ exp ((q+d)^d) := by
  let X : Polynomial ℕ := Polynomial.X
  let G (Y : Polynomial ℕ) := Y + (Y+2)^2 + (Y^2+Y+3)^2
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (X + G X + G (G X) + 10)
  let d := 3*C + ⌈q₀⌉₊ + 10
  have hd : 2 ≤ d := by unfold d; omega
  refine ⟨d,hd,?_⟩
  intro q m hq hm
  let x := initial q q₀ m
  have hx : 0 ≤ x := by unfold x initial; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : total x ≤ (x + C)^C := by
    simpa [total,growth,X,G,Polynomial.eval₂_pow] using hbudget x hx
  have h₂ : x + C ≤ exp (3*q+q₀+C+7) := by
    have he : 1 ≤ exp (2*q) := one_le_exp_iff.mpr (by linarith)
    have hQ : 0 ≤ q + q₀ + C + 2 := by linarith [Nat.cast_nonneg (α:=ℝ) C]
    rw [show 3*q+q₀+C+7 = q+q₀+C+7 + 2*q by ring,exp_add]
    unfold x initial
    linarith only [hm,le_mul_of_one_le_right hQ he,
      mul_le_mul_of_nonneg_right (add_one_le_exp (q+q₀+C+7)) (exp_pos (2*q)).le,
      exp_pos (2*q)]
  have h₃ : (C:ℝ)*(3*q+q₀+C+7) ≤ (q+d)^d := by
    have hd' : 3*(C:ℝ) + q₀ + 10 ≤ d := by
      unfold d
      push_cast
      linarith [Nat.le_ceil q₀]
    have hc : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
    have hy : 1 ≤ q + d := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ hy hd)
    calc
      _ ≤ (C:ℝ)*(3*(q+d)) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = (3*C)*(q+d) := by ring
      _ ≤ (q+d)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ C).trans ?_)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr h₃

end Chowla.Direct.ProductScale
end
end

-- Chowla.Direct.Fiber
/-! # The projection with a fixed-dimensional fiber

The two factors are a single base model for all the sparse witnesses
and the original source model. The kernel dimension is controlled by
the latter alone. Boolean product indexing keeps both coordinate
projections on the original rational bases.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Module
open Real (exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct.Fiber

open Minimax (track)
open ProductScale

variable {s d e : ℕ} (D : Geometry s d) (E : Geometry s e)

def dim (d e : ℕ) : Bool → ℕ
  | false => d
  | true => e

def pair : ∀ i, Geometry s (dim d e i)
  | false => D
  | true => E

abbrev space := Joint.space (pair D E)

abbrev projection : (space D E).L →ₗ⁅ℚ⁆ D.L :=
  Joint.projection (pair D E) false

/-- An element in the kernel is determined entirely by its fiber
coordinate. -/
theorem kernel :
    finrank ℚ (LinearMap.ker (projection D E).toLinearMap) ≤ e := by
  let K := LinearMap.ker (projection D E).toLinearMap
  let j : K →ₗ[ℚ] E.L :=
    (Joint.projection (pair D E) true).toLinearMap.comp K.subtype
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    funext b
    cases b with
    | false =>
      exact (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
    | true => exact h
  let : FiniteDimensional ℚ E.L := E.model.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis E.model.basis,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hj

theorem pair_bound {r : ℝ} (hD : D.model.GeometryComplexityLE r)
    (hE : E.model.GeometryComplexityLE r) (i : Bool) :
    (pair D E i).model.GeometryComplexityLE r := by
  cases i
  · exact hD
  · exact hE

theorem data {r p : ℝ} {k : ℕ} (hr : 2 ≤ r) (hp : growth r ≤ p) (hk : e ≤ k)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    LocalLift.Data (space D E).model D.model (projection D E) k p := by
  have hr0 : 0 ≤ r := by linarith
  have hrp := (le_growth r).trans hp
  refine ⟨?_,hD.mono D.model hrp,?_,Joint.layers (pair D E) false,(kernel D E).trans hk⟩
  · exact (Joint.bound (pair D E) hr0 (by simpa using hr) (pair_bound D E hD hE)).mono _
      ((geometry hr0).trans hp)
  · exact Joint.height (pair D E) false (hr0.trans hrp)

def combine (g : D.Orbit) (h : E.Orbit) : ∀ i, (pair D E i).Orbit
  | false => g
  | true => h

/-- Every prescribed pair lifts, and every possible global lift reads
as the same base trajectory with an arbitrary fiber trajectory. -/
def productReadout {r : ℝ} (hr : 2 ≤ r)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    ProductReadout (track (space D E)) (track D) (track E)
      (Joint.project (pair D E) false) (growth r) where
  view x := (Joint.view (pair D E) false x,Joint.view (pair D E) true x)
  lip x y := by
    have hr0 : 0 ≤ r := by linarith
    have hι : (Fintype.card Bool:ℝ) ≤ r := by simpa using hr
    have h (i : Bool) := (Joint.lip (pair D E) hr0 hι (pair_bound D E hD hE) i x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ProductScale.projection hr0))
        ((track (space D E)).nonneg x y))
    exact max_le (h false) (h true)
  lift g h := by
    let u := combine D E g h
    exact ⟨Joint.combine (pair D E) u,Joint.project_combine _ false u,fun n =>
      Prod.ext (Joint.view_combine _ false u n) (Joint.view_combine _ true u n)⟩
  down j := ⟨Joint.project (pair D E) true j,fun n =>
    Prod.ext (Joint.view_read _ false j n) (Joint.view_read _ true j n)⟩

end Chowla.Direct.Fiber
end
end

-- Chowla.Direct.Assemble
/-! # A common degree and one model for a bundle of intrinsic tracks -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_add exp_pos)
open scoped TensorProduct Classical

namespace Chowla.Direct

open Minimax (Track track admitted)
open ProductScale

namespace Geometry

variable {s t d : ℕ} (D : Geometry s d) (hst : s ≤ t)

def raise : Geometry t d := { L := D.L, model := D.model.raiseStep hst }

theorem raise_bound {x : ℝ} (hD : D.model.GeometryComplexityLE x) :
    (D.raise hst).model.GeometryComplexityLE x :=
  D.model.raiseStep_geometry hst hD

/-- The higher layers are already zero. Every trajectory in the
raised group still reads as a trajectory of the original degree. -/
def raisedReadout {x : ℝ} (hx : 0 ≤ x) (hD : D.model.GeometryComplexityLE x) :
    Readout (track (D.raise hst)) (track D) ((x+2)^2) where
  view := D.model.raiseStepProjection hst
  lip a b := by
    let := (D.model.raiseStep hst).metricSpace
    let := D.model.metricSpace
    have hle := coordinateLipschitzBound_le_exp d d 1 hx hD.1 hD.1
      (by simpa using Real.one_le_exp_iff.mpr hx)
    exact ((D.model.raiseStepProjection_lipschitz hst).dist_le_mul a b).trans
      (mul_le_mul_of_nonneg_right hle ((track (D.raise hst)).nonneg a b))
  lift g := ⟨D.model.raiseStepRealOrbit hst g,
    fun n => D.model.raiseStepProjection_orbit hst g (fun _ => n)⟩
  down g := by
    change (D.raise hst).Orbit at g
    let h : D.Orbit := NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted
    exact ⟨h,fun n => D.model.raiseStepProjection_orbit hst h (fun _ => n)⟩

end Geometry

/-- Taking the sup of the coordinate distances introduces no factor
depending on the number of coordinates, even for an empty product. -/
def jointReadout {m s : ℕ} {d : Fin m → ℕ} (D : ∀ i, Geometry s (d i))
    (A : Fin m → Track) {x : ℝ} (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x)
    (hD : ∀ i, (D i).model.GeometryComplexityLE x)
    (R : ∀ i, Readout (track (D i)) (A i) ((x+2)^2)) :
    Readout (track (Joint.space D)) (Track.bundle A) (growth x) where
  view z i := (R i).view (Joint.view D i z)
  lip a b := by
    refine Real.iSup_le ?_ (mul_nonneg (exp_pos _).le ((track (Joint.space D)).nonneg a b))
    intro i
    have hι : (Fintype.card (Fin m):ℝ) ≤ x := by simpa using hm
    refine ((R i).lip _ _).trans
      ((mul_le_mul_of_nonneg_left (Joint.lip D hx hι hD i a b) (exp_pos _).le).trans ?_)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (readout hx))
      ((track (Joint.space D)).nonneg _ _)
  lift a := by
    choose g hg using fun i => (R i).lift (a i)
    refine ⟨Joint.combine D g, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_combine D i g n)).trans (hg i n)
  down g := by
    choose a ha using fun i => (R i).down (Joint.project D i g)
    refine ⟨a, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_read D i g n)).trans (ha i n)

/-- The bundle of all witness tracks can be represented on one intrinsic
base manifold of any larger prescribed degree. -/
theorem assemble {m s t : ℕ} (hst : s ≤ t) {q x : ℝ}
    (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x) (hq : q ≤ x)
    (A : Fin m → Track) (hA : ∀ i, admitted s q (A i)) :
    ∃ d, ∃ D : Geometry t d, D.model.GeometryComplexityLE (growth x) ∧
      Nonempty (Readout (track D) (Track.bundle A) (growth x)) := by
  unfold Minimax.admitted at hA
  choose d D hD hEq using hA
  let E := fun i => (D i).raise hst
  have hc (i) := (hD i).mono (D i).model hq
  have he (i) : (E i).model.GeometryComplexityLE x :=
    (D i).raise_bound hst (hc i)
  have R (i) : Nonempty (Readout (track (E i)) (A i) ((x+2)^2)) := by
    rw [hEq i]
    exact ⟨(D i).raisedReadout hst hx (hc i)⟩
  refine ⟨_,Joint.space E,?_,⟨jointReadout E A hx hm he (fun i => (R i).some)⟩⟩
  exact (Joint.bound E hx (by simpa using hm) he).mono _ (geometry hx)

end Chowla.Direct
end
end

-- Chowla.Direct.Comparison
/-! # Local comparison for the complete bundle of sparse witnesses -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (log exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track track testSize testSize_bounds)
open ProductScale

/-- The intrinsic local comparison for fixed degree and kernel dimension
controls the product tracks with an explicit logarithmic budget. -/
theorem bundle_comparison {s s₀ k C : ℕ}
    (hc : LocalLift.Comparison (max s s₀) k C) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    BundleComparison s s₀ k C q₀ := by
  obtain ⟨d,hd,hbudget⟩ := ProductScale.bound q₀ hq₀
  refine ⟨d,hd,?_⟩
  intro q m hq hm p P H₀ H T hP hH hT hTp hL hL' hscale R hR k' hk F hF
  let x := initial q q₀ m
  let r := growth x
  have hb : total x ≤ p := hbudget hq hm
  obtain ⟨hx,hqx,h₀x,hmx⟩ := initial_bounds hq hq₀ m
  have hx0 : 0 ≤ x := by change 2 ≤ x at hx; linarith
  have hr : 2 ≤ r := hx.trans (le_growth x)
  obtain ⟨ht,hg⟩ := total_bounds hx
  have hp : 2 ≤ p := ht.trans hb
  obtain ⟨e,D,hD,⟨V⟩⟩ := assemble (le_max_left s s₀) hx0 hmx hqx R hR
  let E := F.raise (le_max_right s s₀)
  have hFx := hF.mono F.model h₀x
  have hE : E.model.GeometryComplexityLE r :=
    (F.raise_bound (le_max_right s s₀) hFx).mono _ (le_growth x)
  let W : Readout (track E) (track F) r :=
    (F.raisedReadout (le_max_right s s₀) hx0 hFx).mono (geometry hx0)
  let data := Fiber.data D E hr (hg.trans hb) hk hD hE
  let U := Fiber.productReadout D E hr hD hE
  obtain ⟨hK,hK'⟩ := liftedSize_bounds hx0 hqx h₀x
  have hprobe := hc (Fiber.space D E).model D.model (Fiber.projection D E) p hp data
    P H₀ H (liftedSize q q₀ x) T hP hH hK hT (hK'.trans (exp_le_exp.mpr hb))
    hTp hL hL' hscale
  obtain ⟨hQ,hQ',_⟩ := testSize_bounds q (exp_pos q₀).le
  intro g
  exact ⟨testSize q (exp q₀),hQ,hQ',
    U.transfer V W (K := liftedSize q q₀ x) le_rfl hprobe g⟩

end Chowla.Direct
end
end

-- Chowla.Minimax.Rebase
/-! # Starting a lift step in a basis adapted to the filtration

Changing the basis leaves the lattice and polynomial trajectories
unchanged. We estimate the new matrix of the projection in the source
coordinates and enlarge the allowed Lipschitz constant and test budget
once. The target model and the child list stay exactly the same.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add one_le_exp_iff add_one_le_exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Law
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {d e s k Q : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

private theorem adapted_height (A : Data D B π k p) (hp : 2 ≤ p)
    (R : Adapted.Control D p d) (i : Fin e) (j : Fin d) :
    rationalLogHeight (B.basis.repr (π (R.model.basis j)) i) ≤ (p+3)^14 := by
  have h : p ≤ p+1 := by linarith
  have hb := linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap
    (by linarith : 0 ≤ p+1) (by rw [Fintype.card_fin]; exact A.source.1.trans h)
    (fun j i => (A.height i j).trans h) (R.model.basis j) (R.forward_height j) i
  rw [show p+1+2 = p+3 by ring] at hb
  exact hb.trans (pow_le_pow_right₀ (by linarith) (by decide))

private theorem budget_cost (hp : 2 ≤ p) (hq : (Q:ℝ) ≤ exp p) :
    ((Q * (⌈exp ((p+3)^11)⌉₊ + 1) : ℕ):ℝ) ≤ exp ((p+3)^14) := by
  have h : 1 ≤ p+3 := by linarith
  have h₀ : 0 ≤ (p+3)^11 := by positivity
  have h₁ : 1 ≤ exp ((p+3)^11+1) := one_le_exp_iff.mpr (by linarith)
  have h₂ : (⌈exp ((p+3)^11)⌉₊:ℝ) + 1 ≤ exp ((p+3)^11+2) := by
    rw [show (p+3)^11+2 = (p+3)^11+1+1 by ring,exp_add _ 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le)
    linarith only [h₁, ceil_exp_le_exp_add_one h₀]
  push_cast
  refine (mul_le_mul hq h₂ (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  have hz : p+3 ≤ (p+3)^11 := le_self_pow₀ h (by decide)
  apply exp_le_exp.mpr
  calc
    _ ≤ 2*(p+3)^11 := by linarith
    _ ≤ (p+3)*(p+3)^11 := mul_le_mul_of_nonneg_right (by linarith) h₀
    _ = (p+3)^12 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by decide)

private theorem step_dist {G : Type*} {J : Type*} {X : Type*} [Group G] [Group J] (Z : Orbit G J X)
    (d' : X → X → ℝ) (nn : ∀ x y, 0 ≤ d' x y)
    (K : ℕ) (hd : ∀ x y, Z.d x y ≤ K * d' x y)
    (l : Transport.Action G) (g : G) (P N Q : ℕ) :
    let Z' : Orbit G J X := {Z with d := d', nonneg := nn}
    ∀ gap loss m A₁,
      (Z'.problem l g N (Q*(K+1))).Step (primes P) N gap loss m A₁ →
      (Z.problem l g N Q).Step (primes P) N gap loss m A₁ := by
  intro Z'
  rintro gap loss m A₁ ⟨E,hE,S,hS,hA,htr⟩
  refine ⟨E,hE,S,hS,hA,?_⟩
  intro q b hb F hF u hu
  have hd' : Distortion N 1 K Z.d d' (fun _ x => x) := by
    intro n _ j _ _ x y
    exact (hd x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _))
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  have hF' : LocalSieve.Allowed N (Q * (K+1)) d' F :=
    pullback (d:=Z.d) hF (fun _ x => x) Nat.one_pos nn hd'
      ((Nat.mul_one _).trans_le hK) le_rfl
  exact htr q b hb F hF' u hu

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem rebase (A : Data D B π k p) (hp : 2 ≤ p) {g} (hg : g ∈ A.orbit.π.range)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (P H : ℕ) :
    ∃ D' : RationalFilteredNilmanifold L s d, ∃ w : Fin d → ℕ,
      (∀ j, D'.filtration.layer j = Submodule.span ℚ (D'.basis '' {i | j ≤ w i})) ∧
      ∃ A' : Data D' B π k ((p+3)^14), ∃ Q' : ℕ, 1 ≤ Q' ∧
        (Q':ℝ) ≤ exp ((p+3)^14) ∧ g ∈ A'.orbit.π.range ∧
        ∀ gap loss m A₁,
          (A'.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q').Step (primes P) (P*H) gap loss m A₁ →
          (A.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q).Step (primes P) (P*H) gap loss m A₁ := by
  obtain ⟨R⟩ := Adapted.exists_control D (by linarith) A.source
  have h : 1 ≤ p+3 := by linarith
  have h₀ : p ≤ (p+3)^14 := (by linarith : p ≤ p+3).trans (le_self_pow₀ h (by decide))
  let A' : Data R.model B π k ((p+3)^14) :=
    ⟨R.geometry.mono _ (pow_le_pow_right₀ h (by decide)), A.target.mono _ h₀,
      adapted_height A hp R, A.layers, A.kernel⟩
  let K := ⌈exp ((p+3)^11)⌉₊
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  refine ⟨R.model,R.weight,R.model_layers,A',Q * (K+1),hQ.trans hK,
    budget_cost hp hq,hg,?_⟩
  have hd (x y : D.Space) : A.orbit.d x y ≤ K * A'.orbit.d x y :=
    (R.original_dist_le x y).trans (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (A'.orbit.nonneg x y))
  exact step_dist A.orbit A'.orbit.d A'.orbit.nonneg K hd
    (Transport.progression B.filtration.realification) g P (P*H) Q

end Chowla.Minimax
end
end

-- Chowla.Minimax.Factors
/-! # From the subgroup criterion to local factors

Membership of the middle polynomial in a rational subgroup is used
coefficient by coefficient. On the restricted subgroup the image of
each layer is exactly the intersection with the original layer.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Real (exp)
open scoped TensorProduct
namespace Chowla.Minimax
open LocalLift
open Transport (Quality deg wrap)
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p H u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem subgroup_layers (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :
    ∀ j, ∀ x ∈ (F.restrictLieSubalgebra K).layer j, K.incl x ∈ F.layer j :=
  fun _ _ hx => hx

abbrev subgroupOrbit (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :=
  Direct.projectOrbit (F.restrictLieSubalgebra K) F K.incl (subgroup_layers F K)

theorem inside_range {K : LieSubalgebra ℚ L}
    (y : Transport.Orbit D.filtration.realification)
    (hy : StepDrop.Inside D K (wrap D.filtration y)) :
    y ∈ (subgroupOrbit D.filtration K).range := by
  have hl (j : ℕ) :
      ((D.filtration.restrictLieSubalgebra K).layer j).map K.incl.toLinearMap =
        D.filtration.layer j ⊓ K.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx'⟩,hx,rfl⟩
  rw [subgroupOrbit,projection_range (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (subgroup_layers D.filtration K),Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ (((D.filtration.restrictLieSubalgebra K).layer
    (deg a)).map K.incl.toLinearMap).baseChange ℝ
  rw [hl,realification_inf]
  exact ⟨(D.filtration.realification.adapted_iff_coefficients _ _).mp y.adapted a,hy a⟩

theorem split_quality {K : LieSubalgebra ℚ L} (hH : 0 < H)
    {x : Transport.Orbit D.filtration.realification}
    (hs : StepDrop.Split D (wrap D.filtration x) K H u) :
    ∃ a y r, Quality D.filtration D.basis H ⌈exp u⌉₊ a r ∧
      a * subgroupOrbit D.filtration K y * r = x := by
  obtain ⟨a,y,r,m,he,ha,hm,hm',hr,hy⟩ := hs
  let W := wrap D.filtration
  obtain ⟨z,hz⟩ := inside_range (D:=D) (K:=K) (W.symm y) hy
  refine ⟨W.symm a,z,W.symm r,⟨?_,m,hm,Nat.cast_le.mp (hm'.trans (Nat.le_ceil _)),
    Transport.wrapped_grid.mpr hr⟩,?_⟩
  · exact (Transport.wrapped_slow hH).mpr
      (D.filtration.polynomialSlowBound_mono D.basis StepDrop.wt
        (fun _ => H) (fun _ => hH) (Nat.le_ceil _) a ha)
  · rw [hz,← map_mul,← map_mul,he]
    exact W.symm_apply_apply x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem factors_of_split (A : Data D B π k p) {N Q r : ℕ} (hH : 0 < H)
    {K : LieSubalgebra ℚ L} {b : Fin r} {x : Transport.Orbit D.filtration.realification}
    {g : Transport.Orbit B.filtration.realification}
    (hs : StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates
      StepDrop.wt x) K H u)
    (hx : A.orbit.π x = Transport.progression B.filtration.realification r b g)
    (F : ℕ → D.Space → ℂ) :
    (A.orbit.factors (Transport.progression B.filtration.realification) g N Q
      (subgroupOrbit D.filtration K) (Quality D.filtration D.basis H ⌈exp u⌉₊))
        r b F (A.orbit.read x) := by
  obtain ⟨a,y,z,hq,he⟩ := split_quality (D:=D) (x:=x) hH hs
  exact ⟨a,y,z,hq,(congrArg A.orbit.π he).trans hx,congrArg A.orbit.read he⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Dichotomy
/-! # The dichotomy for a local lift

Each lift either has an admissible central average or factors through
one of the small rational subgroups missing the central direction.
This is the covering hypothesis for subgroup_step.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Vertical Law

universe u
variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k P H Q : ℕ} {u T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]


theorem dichotomy {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (a : Data D B π (k+1) u) (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    (hu : 2 ≤ u) (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q:ℝ) ≤ exp u) (hT : 1 ≤ T) (ht : T ≤ exp u)
    (hroom : exp ((verticalSize u+C)^C) ≤ H) (hH : 2 ≤ H)
    (g : Transport.Orbit B.filtration.realification) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    let Z := a.orbit.problem l g (P*H) Q
    let z := (verticalSize u+C)^C
    ∀ p ∈ primes P, ∀ (b : Fin p) F, Z.allowed F → ∀ y ∈ Z.localLifts p b,
      a.orbit.averaged l g (P*H) Q (Central.action D v hz) (1/(2*T)) p b F y ∨
        ∃ K, StepDrop.Small D K z ∧ v ∉ K ∧
          a.orbit.factors l g (P*H) Q (subgroupOrbit D.filtration K)
            (Transport.Quality D.filtration D.basis H ⌈exp z⌉₊) p b F y := by
  intro _ l Z z
  rintro p hp b F hF _ ⟨x,hx,rfl⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  unfold Orbit.averaged at h
  obtain ⟨K,hK,hvK,hs⟩ := LocalLift.split crit D w hw v hz hu a.source hv hQ hT ht hroom hH
    hp b x F hF (lt_of_not_ge h)
  have hpos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  exact ⟨K,hK,hvK,factors_of_split (N:=P*H) (Q:=Q) (b:=b) (g:=g) (x:=x) a hpos hs hx F⟩

end Chowla.Minimax
end
end

-- Chowla.CentralLift.Iterate
/-! # Iteration with one fixed geometry and one fixed marking -/

noncomputable section
noncomputable section
open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι} {S : Separation F} {N d J Y : ℝ}

def seed (d J : ℝ) := testCut arithmeticConst cutFraction d J
def sideSize (d : ℝ) := side arithmeticConst d / 2
def floorSize (d J : ℝ) := floorDeg arithmeticConst d (seed d J) / 2
def budget (d J : ℝ) := beta arithmeticConst d (seed d J) / 2
def Params (N d J : ℝ) :=
  24*(1+J)*seed d J ≤ (sideSize d)^3 ∧
    Round N (sideSize d) (floorSize d J) (seed d J) (budget d J) ∧
    N^(-(1:ℝ)/10) ≤ floorSize d J

theorem eventually_params :
    ∀ᶠ N : ℝ in atTop, ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 →
      N^(-densityGap) ≤ 8*d → Params N d J := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := (bound_floorDeg hA 29 arithmeticConst_pos).div (by norm_num : (0:ℝ) < 2)
  have hl : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [eventually_central_stage arith_ge cut_pos cut_small.1 hg,
    hp.absorb hl] with N hstage hmin
  intro d J hd hd' hj hj' hlo
  obtain ⟨h₁,h₂⟩ := hstage d J hd hd' hj hj' hlo
  refine ⟨h₁,h₂,?_⟩
  have hm := hmin d _ (h d J hd hd' hj hj') hlo
  simpa only [neg_div,floorSize,seed] using hm

/-- Fixed geometric margins. All reference the original data. -/
structure Fits (S : Separation F) : Prop where
  hN : 1 ≤ F.pos.N
  hbig : 2 ≤ F.pos.N^((3:ℝ)/10000)
  hsmall : F.start.Small (F.grow (F.start.outer (F.start.radii F.start.initial 11)))
  hwidth : (Chowla.Clusters.width F.limit : ℝ) ≤ F.pos.N^((4:ℝ)/100)
  hj : (F.J : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hpacking : (F.start.packConst (F.start.radii F.start.initial 11) : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hmovement : 2*(F.start.moveConst (F.start.outer (F.start.radii F.start.initial 11)) : ℝ) ≤
    F.pos.N^((9:ℝ)/10)
  hbad : ∀ x, ((S.bad x).card : ℝ) ≤ F.pos.N^((9:ℝ)/10) / 2

variable [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α} {V : ℕ → Finset α}

/-- The geometric costs enter only through a single size check. -/
theorem iterate (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (n : ℕ) (hn : (n:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F.Progress n G ∧
      ∃ U' W' V', Paths.Ready Y F.pos.P G d (seed d F.J₀) U' W' V' := by
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp (zero_lt_one.trans_le h.hN)
  have hs := testCut_small arith_ge hd hd' cut_pos cut_small.2 (Nat.cast_nonneg F.J₀)
  have hb := beta_pos arithmeticConst_pos hd hs.1
  have hsize : Sized F.start (seed d F.J₀) (supply (sideSize d) (budget d F.J₀)) := by
    have hr := hp.2.1
    unfold Round at hr
    exact StageParams.central_sized (F := F.start) hr h.hN h.hbig h.hsmall
      h.hwidth h.hj h.hpacking h.hmovement
  have hroom := central_room (S.marks 1 one_pos 0) h.hN h.hbig h.hwidth h.hbad
  have hfew : (S.marks 1 one_pos 0).Few := by
    intro x
    change 2 * ((S.bad x).card:ℝ) ≤ F.pos.N^((9:ℝ)/10)
    linarith [h.hbad x]
  apply hprep.iterate hpos hsym hP F.Progress (Geometry.Progress.initial F E)
    (fun _ _ _ hi hg => Geometry.Progress.sub hi hg) n hn
  intro j hj G hG hs' ht U' W' V' hr
  exact ht.advance S (he.sub hG) hsize hfew hroom hs' (hpos.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hp.1 hp.2.1

end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Terminal
/-! # A terminal graph with a large central modulus

All retained edges satisfy the corrected congruence, with rich
collision-free walks available at every retained vertex.
-/

noncomputable section
noncomputable section
open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype α] [DecidableEq α] {F : Geometry α ι}
  {E G : Edges α} {U W Z : Finset α} {V : ℕ → Finset α} {Y d : ℝ}

/-- Consequences needed for rational splitting and the last graph comparison. -/
structure Terminal (F : Geometry α ι) (Y d : ℝ) (E G : Edges α) (Z : Finset α)
    (m : ℕ) (τ : α → Coeff) : Prop where
  sub : G ≤ E
  symm : Balanced G
  labels : Positions G F.pos.X F.pos.P Y F.pos.Q
  support : ∀ ⦃x y p q⦄, (p,q) ∈ G x y → x ∈ Z ∧ y ∈ Z
  graph : ∃ U W V, Paths.Ready Y F.pos.P G d (seed d F.J₀) U W V ∧ Z = V 4
  mass : (sideSize d)^2 * (Y * F.pos.N^2) ≤ countEdges G univ univ
  degree : ∀ x ∈ Z, floorSize d F.J₀ * F.pos.N^2 ≤ (row G Z x).card
  walks : ∀ x ∈ Z, Lift.capacity (length Y F.pos.P.card) F.pos.P.card ≤ (row G Z x).card
  small : Z.card < F.pos.P.card ^ length Y F.pos.P.card
  large : F.pos.Q^(rounds Y) ≤ m
  correction : F.Corrects G m τ

theorem terminate {S : Separation F} (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (hs : Scale Y F.pos.Q F.pos.P.card)
    (hn : (rounds Y:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  obtain ⟨G,hG,hb,⟨m,τ,hm,hτ⟩,U',W',V',hr⟩ :=
    iterate h hd hd' he hpos hsym _ hn hp hprep
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp hs.npos
  have hy := hpos.ypos
  have hdeg := design_minimum hy hP hr.design
  refine ⟨G,V' 4,m,τ,hG,hb,hpos.sub hG,?_,⟨U',W',V',hr,rfl⟩,?_,hdeg,
    (fun x hx => hs.degree hp.2.2 (hdeg x hx)),hs.walk_size _ (hpos.card_bound _),hm,hτ⟩
  · intro x y p q hx
    exact hr.design.support x y ((kernel_pos hy hP).mpr ⟨_,hx⟩)
  have hm := hr.design.edge_mass
  rw [kernel_edges hy, le_div_iff₀ (by positivity)] at hm
  exact hm

open ErdosGRH
universe u v

/-- Uniformly in the initial palette, the whole lift uses only the fixed
analytic band, density and polynomial-size margins. -/
theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ (α : Type u) (ι : Type v) [Fintype α] [DecidableEq α] [Nonempty α]
      (F : Geometry α ι) (S : Separation F) (E : Edges α) (d : ℝ),
    F.pos.P = dyadicPrimes F.pos.Q → Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
    Fits S → 0 < d → d ≤ 1 → (1+F.J₀)*d ≤ 1 → F.pos.N^(-densityGap) ≤ 8*d →
    F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
    8*d*(Fintype.card α : ℝ)*F.pos.N^2 ≤ countEdges E univ univ →
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [Paths.eventually_ready.{u} hGRH cut_pos hg, eventually_scale hGRH,
    eventually_counts hGRH eventually_params] with Y hprep hscale hparams
  intro α ι inst dec ne F S E d hpr hlo hup hfit hd hd' hj hl he hpos hsym hdens
  have hs := hscale F.pos.Q hlo hup
  have hp := hparams F.pos.Q hlo hup
  have hr := hprep F.pos.Q hlo hup
  rw [← hpr] at hs hp
  dsimp only at hr
  rw [← hpr] at hr
  obtain ⟨hP,hn,h₀⟩ := hr
  obtain ⟨U,W,V,hV⟩ := h₀ hpos hsym hd hd' (Nat.cast_nonneg F.J₀) hj hl hdens
  exact terminate hfit hd hd' he hpos hsym hs hn
    (hp d F.J₀ hd hd' (Nat.cast_nonneg F.J₀) hj hl) hV

end Chowla.CentralLift
end
end
