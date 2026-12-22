import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A096Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A101Freeze
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A102MarkedGraph

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Pair.Realize
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def affineExponent (s : ℕ) : ℕ := Classical.choose (affine_extension s)

lemma affineExponent_two (s : ℕ) : 2 ≤ affineExponent s :=
  (Classical.choose_spec (affine_extension s)).1

/-- A projected row can only realize a trajectory in the actual
projected image, since affine substitution on trajectories is invertible. -/
theorem Data.row_range (A : Data D B π k u) {p : ℕ} (b : Fin p)
    (a : Paths D.filtration) (x : Paths B.filtration)
    (ha : A.orbit.π a = progression B.filtration.realification p b x) :
    x ∈ A.orbit.π.range := by
  let y := Transport.reverse D.filtration.realification p b a
  refine ⟨y, Transport.progression_injective B.filtration.realification p b ?_⟩
  rw [← A.affine.proj_line]
  have hy : A.affine.line b y = a := Transport.progression_reverse b a
  rw [hy]
  exact ha

/-- Lift the global projected pair, then extend the particular local
row. The right-hand factor only needs to match the cosets rowwise. -/
theorem realizes_global {X Y : ℕ} {l x : ℝ}
    (A : Data D B π (k+1) u) (hu : 1 ≤ u) (hul : u ≤ l) (hl : liftHeight s u ≤ l)
    (ha : power (affineExponent s) l ≤ x) (hlx : l ≤ x)
    (hH : 0 < H) (hP : Real.exp x < P)
    (hX : (X:ℝ) ≤ Real.exp u) (hY : (Y:ℝ) ≤ Real.exp l)
    (z : Paths B.filtration × Paths B.filtration)
    (hz : Quality B.filtration B.basis ((P:ℝ)*H) X z.1 z.2) :
    Realizes (A.mono le_rfl (hul.trans hlx)) P H (Quality D.filtration D.basis H Y) z := by
  intro p hp b a r har h₁ h₂
  obtain ⟨_,r₀,_,hr₀,_,m,hm,hm',hg⟩ :=
    A.quality_lift (by positivity) hX (A.row_range b a z.1 h₁) (A.row_range b r z.2 h₂) hz
  have hu₀ := zero_le_one.trans hu
  have hm₁ : (m:ℝ) ≤ Real.exp (liftHeight s u) :=
    (Nat.cast_le.mpr hm').trans (Transport.cap_upper (mapExponent s)
      (hu₀.trans (sectionHeight_ge hu₀)))
  have hg₀ : Transport.SmallGrid D.filtration D.basis l r₀ :=
    ⟨m,hm,hm₁.trans (Real.exp_le_exp.mpr hl),hg⟩
  have hp' : Real.exp (power (affineExponent s) l) < P :=
    (Real.exp_le_exp.mpr ha).trans_lt hP
  obtain ⟨a',r',ha',hr',hrow,hread,Z,hZ,hquality⟩ :=
    (Classical.choose_spec (affine_extension s)).2 (hu.trans hul) (A.mono le_rfl hul)
      P H p hH hp' hp b a r Y hY har z.1 z.2 h₁ h₂ r₀ hr₀ hg₀
  exact ⟨a',r',ha',hr',hrow,hread,Z,hZ.trans (Real.exp_le_exp.mpr ha),hquality⟩

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Subgroup
/-! # One finite branch for a subgroup avoiding the kernel line

The subgroup is given by a small rational spanning family. The fixed
intrinsic model it determines supplies simultaneous projection bounds
and the initial lattice for every subsequent refinement. The global
pair list is selected before the local factorization is known.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace ArrayChowla.LocalLift

open Transport (progression Quality cap cap_upper)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q t C : ℕ} {p q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def latticeExponent (s : ℕ) := Classical.choose (lattice_children s)

lemma latticeExponent_two (s : ℕ) : 2 ≤ latticeExponent s :=
  (Classical.choose_spec (lattice_children s)).1

abbrev Table (hs : 1 ≤ s) (C : ℕ) (p q : ℝ) :=
  Limits s C (moveExponent hs) (affineExponent s) (latticeExponent s) p q

variable {hs : 1 ≤ s}

lemma Table.wy' (b : Table hs C p q) : b.w ≤ b.y :=
  (le_add_of_nonneg_right zero_le_one).trans b.wy

lemma Table.uz (b : Table hs C p q) : b.u ≤ b.z :=
  ((b.uw.trans (Table.wy' b)).trans b.yz)

lemma Table.uf (b : Table hs C p q) : b.u ≤ b.f :=
  ((Table.uz b).trans b.zj).trans b.jf

lemma Table.ux (b : Table hs C p q) : b.u ≤ b.x :=
  ((Table.uf b).trans b.fl).trans b.lx

lemma Table.wq (b : Table hs C p q) : b.w ≤ q :=
  (((((((Table.wy' b).trans b.yz).trans b.zj).trans b.jf).trans b.fl).trans b.lx).trans b.xq.le)

lemma Table.scales (b : Table hs C p q) (sc : Scales P H₀ H p) (hr : exp q ≤ H₀) :
    2 ≤ H ∧ 0 < P ∧ exp b.x < P := by
  have h₂ := (sc.ge.trans b.start).trans (Table.ux b)
  have h₀ : (2:ℝ) ≤ H₀ := by linarith [Real.add_one_le_exp q,b.xq]
  have hm : 2 ≤ H₀ := by exact_mod_cast h₀
  have hn : H₀ ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans sc.prime
  exact ⟨hm.trans sc.length,by omega,((exp_lt_exp.mpr b.xq).trans_le hr).trans_le
    (Nat.cast_le.mpr hn)⟩

theorem subgroup_branch (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (ht : (t:ℝ) ≤ exp b.z)
    (hε : 0 ≤ ε) (g : Paths B.filtration)
    (K : LieSubalgebra ℚ L) {v : L} (hK : StepDrop.Small D K b.w)
    (hv : v ∉ K) (hπ : π v = 0) :
    let l := progression B.filtration.realification
    (A.orbit.problem l g (P*H) Q).Branch P (P*H) ε t 1
      (cap (moveExponent hs) b.j * ⌈exp b.x⌉₊) (Ranked s k P H q)
      (A.orbit.factors l g (P*H) Q (subgroupPaths D K)
        (Quality D.filtration D.basis H ⌈exp b.w⌉₊)) := by
  have hu := sc.ge.trans b.start
  have hu₁ : 1 ≤ b.u := by linarith
  have hu₀ := zero_le_one.trans hu₁
  have hw := hu₀.trans b.uw
  have hy := hw.trans (Table.wy' b)
  have hz := hy.trans b.yz
  have hj := hz.trans b.zj
  have hf := hj.trans b.jf
  have hx := hf.trans (b.fl.trans b.lx)
  have hzf := b.zj.trans b.jf
  have hyf := b.yz.trans hzf
  have hfx := b.fl.trans b.lx
  have hyx := hyf.trans hfx
  obtain ⟨hH,hP,hroom⟩ := Table.scales b sc hr
  have hH' : 0 < H := by omega
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH'
  have hX : (⌈exp b.w⌉₊:ℝ) ≤ exp b.z :=
    (ceil_exp_le_exp_add_one hw).trans (exp_le_exp.mpr (b.wy.trans b.yz))
  have hbase : (cap (mapExponent s) b.z : ℝ) ≤ exp b.j :=
    (cap_upper (mapExponent s) hz).trans (exp_le_exp.mpr b.image)
  have hmove : (cap (moveExponent hs) b.j : ℝ) ≤ exp b.f :=
    (cap_upper (moveExponent hs) hj).trans (exp_le_exp.mpr b.move)
  have hadj : (cap (productExponent s) (pushedHeight s b.f) : ℝ) ≤ exp b.l :=
    (cap_upper (productExponent s) (hf.trans (pushedHeight_ge s hf))).trans
      (exp_le_exp.mpr b.correction)
  have hc : exp (power (moveExponent hs) b.j) ≤ H₀ :=
    (exp_le_exp.mpr ((((le_add_of_nonneg_right zero_le_one).trans b.move).trans
      hfx).trans b.xq.le)).trans hr
  obtain ⟨w,hs',hw'⟩ := hK
  obtain ⟨E,hfil,_,hE,he⟩ := Freeze.restricted_model D K w hs' hw
    (A.source.mono _ b.uw) hw'
  obtain ⟨F,eb,el,eg,em,ep,ei,eo⟩ := E
  change F = _ at hfil
  subst F
  let E : RationalFilteredNilmanifold K s (Module.finrank ℚ K) :=
    ⟨D.filtration.restrictLieSubalgebra K,eb,el,eg,em,ep,ei,eo⟩
  have hE' : E.GeometryComplexityLE b.y := hE.mono _ b.model
  have he' (i j) : rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ b.y :=
    (he i j).trans b.wy
  let A₀ := A.mono le_rfl (b.uw.trans (Table.wy' b))
  let A' := (A₀.restrict hy K hv hπ E rfl hE' he').mono le_rfl b.restriction
  let A₁ := A.mono le_rfl (Table.uz b)
  let A₂ := A₁.mono le_rfl hzf
  have hi : ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j :=
    fun _ _ h => h
  have comp : A.orbit.π.comp (subgroupPaths D K) =
      Direct.projectOrbit E.filtration B.filtration (π.comp K.incl) A'.layers :=
    projection_comp E.filtration D.filtration B.filtration K.incl π hi A.layers A'.layers
      (fun _ => rfl)
  have hctrl := Data.controlled hs (A'.mono le_rfl b.zj) sc.length sc.lower hc
    (ht.trans (exp_le_exp.mpr b.zj)) hbase
  rw [← comp] at hctrl
  have hcorrect := A₂.adjusts (A'.mono le_rfl hzf) (fun i j => (he' i j).trans hyf)
    hi hh (hX.trans (exp_le_exp.mpr hzf)) hmove
  refine Orbit.factor_branch (D := A.orbit) (ι := subgroupPaths D K) hctrl
    (fun _ _ h => quality_project A₁.source A₁.target (fun i j => A₁.height j i)
      A.layers hh.le hX h) hcorrect ?_
  intro z hout hz'
  have hrz := realizes_global A₂ (hu₁.trans (Table.uf b)) b.fl b.lift b.extend b.lx
    hH' hroom hmove hadj z hout
  exact (Classical.choose_spec (lattice_children s)).2 (A₂.mono le_rfl hfx)
    (hu₁.trans (Table.ux b)) hP hH' hQ (hq.trans (exp_le_exp.mpr (Table.ux b))) hε
    K hv hπ E rfl (hE'.mono _ hyx) (fun i j => (he' i j).trans hyx) g z hz'
    _ hrz q b.lattice

end ArrayChowla.LocalLift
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

namespace ArrayChowla.Direct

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
end ArrayChowla.Direct
end
end

-- Chowla.Direct.Product
/-! # Products and constants as intrinsic words on the product nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

namespace ArrayChowla.Direct.NativeWord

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

end ArrayChowla.Direct.NativeWord
end
end

-- Chowla.Direct.Cross
/-! # A test on the product with its conjugate partner -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct.Joint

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

end ArrayChowla.Direct.Joint
end
end

-- Chowla.MarkedGraph.Native
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Uniform graph estimates for intrinsic orbit tests -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open Direct


theorem intrinsic_detector (s : ℕ) : NativeDetector s := by
  obtain ⟨c,_,hdet⟩ := Direct.exists_cyclic_intrinsic s
  obtain ⟨A,hA,hprod⟩ := NativeWord.exists_mul
  refine ⟨c,A,hA,?_⟩
  intro p q hp hpq u v hu hv a b x
  have hp' : 0 ≤ p := by linarith only [hp]
  exact hdet q ((show 0 ≤ (p+A)^A by positivity).trans hpq) _
    ((hprod hp _ _ (hu.affine b (b*x:ℕ)).conj (hv.affine a (a*x:ℕ))).mono hpq)

theorem intrinsic_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (boost D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) :=
  intrinsic_graph_of ha hb hB hC j s k t hs hk (intrinsic_detector s)

theorem intrinsic_graphical (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x t))) →
        D.Graphical (boost D.x k) (1 / boost D.x (k+2))
          (NativeTest G D.h (log (boost D.x t))) := by
  filter_upwards [intrinsic_graph ha hb hB hC j s k t hs hk] with D hg
  intro d G h
  exact h.graphical (hg (G:=G))

theorem intrinsic_comparisons (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) :=
  intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc (intrinsic_detector s)

end ArrayChowla.Terminal
end
end

-- Chowla.Direct.Degree
/-! # Putting products of different degrees under one detector -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.Direct.NativeWord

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

end ArrayChowla.Direct.NativeWord
end

-- Chowla.Direct.Piece
/-! # Native tests for interval pieces of a source -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped Classical

namespace ArrayChowla.Direct.NativeSource

variable {s : ℕ} {q p : ℝ} {A : Wave.Source}

theorem intrinsic (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : NativeWord s p u := by
  rcases hA.mem hu with rfl | h
  · exact NativeWord.const s hp (z := 0) (by simp)
  · exact h.mono hqp

theorem piece (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.integer.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℤ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,z,hz,I,hI,h⟩ := hu
  exact ⟨_,(hA.intrinsic hp hqp hw).phase hz.le,I,hI,h⟩

theorem atom (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℕ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  have hm : Monotone (fun x : ℕ => (x:ℤ)) := fun _ _ he => Int.ofNat_le.mpr he
  refine ⟨v,hv,_,hI.preimage_mono hm,fun x => ?_⟩
  simpa using h x

theorem atom_on_window (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) (M : ℕ) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      ∀ x : ℕ, x < M → u x =
        v x * finiteIndicator (Finset.Ico (a:ℤ) (b:ℤ)) (x:ℤ) := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  obtain ⟨a,b,hab,hb,he⟩ := cut_on_window M I hI
  refine ⟨v,hv,a,b,hab,hb,fun x hx => ?_⟩
  change w (x:ℤ) = _
  rw [h,he (x:ℤ) (Finset.mem_Ico.mpr (by omega))]
  simp [finiteIndicator,mul_ite]

end ArrayChowla.Direct.NativeSource
end
end

-- Chowla.Direct.Main
/-! # A simultaneous intrinsic witness and detector

The source below may be chosen once for the required inverse threshold.
Its witnesses, dictionaries and direct estimates then work at every
positive interval length.
-/

noncomputable section

open OAI.Erdos3 Real

namespace ArrayChowla.Direct

theorem exists_source (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A :=
  source_of_intrinsic s hs δ hδ (exists_intrinsic_inverse s hs) (exists_roster s) (exists_cyclic_intrinsic s)

end ArrayChowla.Direct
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

namespace ArrayChowla.Direct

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
end ArrayChowla.Direct
end
end

-- Chowla.Direct.Assemble
/-! # A common degree and one model for a bundle of intrinsic tracks -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_add exp_pos)
open scoped TensorProduct Classical

namespace ArrayChowla.Direct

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

end ArrayChowla.Direct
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

namespace ArrayChowla.Direct.Fiber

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

end ArrayChowla.Direct.Fiber
end
end

-- Chowla.Direct.Comparison
/-! # Local comparison for the complete bundle of sparse witnesses -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (log exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace ArrayChowla.Direct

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

end ArrayChowla.Direct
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
end
end

-- Chowla.LocalLift.Positive
/-! # Positive-kernel induction for the intrinsic lift comparison

For a fixed ambient trajectory, the induction creates at most one
central quotient child and a finite family of children indexed by
small rational subgroups, projected pairs and lattice refinements.
Their exceptional sets are fixed before any row or test is specified.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace ArrayChowla.LocalLift

open Transport (progression Quality cap)
open Law (primes)
open Minimax (subgroupBudget subgroup_step)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q C t : ℕ} {p q T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {hs : 1 ≤ s} {g : Paths B.filtration}

theorem adapted_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hne : v ≠ 0) (hv : π v = 0) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (hT : 1 ≤ T) (ht : T ≤ exp b.u)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  let := D.metricSpace
  have hu := sc.ge.trans b.start
  have hu₀ : 0 ≤ b.u := by linarith
  have hj := hu₀.trans ((Table.uz b).trans b.zj)
  have hx := hu₀.trans (Table.ux b)
  have hsmall : (verticalSize b.u+C)^C = b.w := b.small
  have hroom : exp ((verticalSize b.u+C)^C) ≤ H := by
    rw [hsmall]
    exact ((exp_le_exp.mpr (Table.wq b)).trans hr).trans (Nat.cast_le.mpr sc.length)
  obtain ⟨hH,_,_⟩ := Table.scales b sc hr
  obtain ⟨t,ht₀,he,hbound,hcount⟩ :=
    charging (c := moveExponent hs) (w := b.w) hu₀ hj hx hT ht
  refine ⟨_,hcount.trans (exp_le_exp.mpr b.count),?_⟩
  have hT' := zero_lt_one.trans_le hT
  have hT₀ : 0 ≤ 1/(2*T) := by positivity
  have hmean := A.mean_branch (P := P) (H := H) (ε := 1/(2*T)) (T := t) hu₀
    hz hne hv hsize hQ hq hg b.mean
  let R (K : LieSubalgebra ℚ L) :=
    A.orbit.factors (progression B.filtration.realification) g (P*H) Q
      (subgroupPaths D K) (Quality D.filtration D.basis H ⌈exp b.w⌉₊)
  have hall := Minimax.dichotomy (P := P) crit A w hw v hz hu hsize hq hT ht hroom hH g
  dsimp only at hall
  rw [hsmall] at hall
  exact subgroup_step D v (hu.trans b.uw) (A.source.1.trans b.uw) R hmean
    (fun K hK hvK => subgroup_branch b sc hr A hQ hq
      (hbound.trans (exp_le_exp.mpr b.prime)) hT₀ g K hK hvK hv)
    hT' ht₀ he hall

theorem positive_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) p) (hinj : ¬Function.Injective π)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (hT : 1 ≤ T) (ht : T ≤ exp p)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  obtain ⟨D',w,hw,A',Q',hQ',hq',hg',hstep⟩ := Minimax.rebase A sc.ge hg hQ hq P H
  have hp : 0 ≤ p := by linarith [sc.ge]
  obtain ⟨v,hne,hv,hz,hsize⟩ := A'.central (by positivity) hinj
  obtain ⟨m,hm,hm'⟩ := adapted_node crit b sc hr (A'.mono le_rfl b.basis)
    w hw v hne hv hz (fun i => (hsize i).trans b.line) hQ'
    (hq'.trans (exp_le_exp.mpr b.basis)) hT (ht.trans (exp_le_exp.mpr b.start)) hg'
  exact ⟨m,hm,hstep _ _ _ _ hm'⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.rank_zero (A : Data D B π k p) (hi : Function.Injective π) :
    Data D B π 0 p := by
  refine ⟨A.source,A.target,A.height,A.layers,?_⟩
  rw [LinearMap.ker_eq_bot.mpr (show Function.Injective π.toLinearMap from hi)]
  simp

theorem reduction (hs : 1 ≤ s) (hC : 2 ≤ C) (crit : StepDrop.Criterion.{0} s C)
    (k : ℕ) : ∃ m, 2 ≤ m ∧ Reduces s k m := by
  obtain ⟨t,ht,hzero⟩ := Comparison.zero s
  obtain ⟨m,hm,hbudget⟩ := limits s t C (moveExponent hs) (affineExponent s)
    (latticeExponent s) ht hC (moveExponent_two hs) (affineExponent_two s)
    (latticeExponent_two s)
  refine ⟨m,hm,?_⟩
  intro P H₀ H p T sc hT hT' hr E hE
  obtain ⟨hle,⟨b⟩⟩ := hbudget p sc.ge
  cases hE with
  | @intrinsic L M _ _ _ _ _ _ _ _ d e D B π A Q hQ hq g hg =>
    by_cases hi : Function.Injective π
    · exact Or.inl (Ranked.holds (.intrinsic (A.rank_zero hi) hQ hq hg) hzero sc hT hT'
        ((exp_le_exp.mpr hle).trans hr))
    exact Or.inr (positive_node crit b sc hr A hi hQ hq hT hT' hg)

theorem comparison_degree_zero (k : ℕ) :
    ∃ m, 2 ≤ m ∧ Comparison 0 k m := by
  obtain ⟨m,hm,h⟩ := Comparison.zero 0
  refine ⟨m,hm,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  have hzero (x : L) : x = 0 := by
    have hx : x ∈ D.filtration.layer 1 := by rw [D.filtration.one_eq_top]; exact Submodule.mem_top
    rw [show D.filtration.layer 1 = ⊥ from D.filtration.terminal] at hx
    simpa using hx
  have hπ : Function.Injective π := fun x y _ => (hzero x).trans (hzero y).symm
  exact h D B π p hp (A.rank_zero hπ) P H₀ H Q T hP hH hQ hT hq ht hi lo hroom g hg

theorem comparison_of_criterion (s k : ℕ)
    (h : ∃ C, 2 ≤ C ∧ StepDrop.Criterion.{0} s C) :
    ∃ m, 2 ≤ m ∧ Comparison s k m := by
  obtain ⟨C,hC,crit⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact comparison_degree_zero k
  exact kernel_induction s (reduction hs hC crit) k

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Theorem
/-! # Simultaneous comparison of actual residue averages with global lifts

The base trajectory is fixed in the image of a filtered homomorphism.
The simultaneous exceptions are uniform over the admissible tests,
the residue-wise polynomial lifts and the upper bound on the global
average. The exponent depends only on the step and a bound for the
dimension of the kernel.
-/

noncomputable section

namespace ArrayChowla.LocalLift

theorem comparison (s k : ℕ) : ∃ m, 2 ≤ m ∧ Comparison s k m :=
  comparison_of_criterion s k (StepDrop.criterion.{0} s)

end ArrayChowla.LocalLift
end
