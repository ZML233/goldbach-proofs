import Conjectures.Erdos.Oai14OrderTriple.Ledger2
import Conjectures.Erdos.Oai14OrderTriple.LocalLines
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous approximation at one embedding in each complex pair.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open InfinitePlace.Completion
lemma dense_at_places (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    DenseRange (fun x : K => fun v : InfinitePlace K => v.embedding x) := by
  have he : (fun x : K => fun v : InfinitePlace K => v.embedding x) =
      (Pi.map fun v => ⇑(extensionEmbedding v)) ∘ algebraMap K (InfiniteAdeleRing K) := by
    funext x v
    simp [Pi.map,InfiniteAdeleRing.algebraMap_apply]
  rw [he]
  exact (DenseRange.piMap (fun v =>
    (surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex v)).denseRange)).comp
    (InfiniteAdeleRing.denseRange_algebraMap K)
    (.piMap fun v => (isometry_extensionEmbedding v).continuous)

lemma approximate_point [IsTotallyComplex K] (y : InfinitePlace K → ℂ) :
    ∃ a : ℕ → K, ∀ v : InfinitePlace K, Tendsto (fun k => v.embedding (a k)) atTop (𝓝 (y v)) := by
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp (dense_at_places K y)
  choose a ha using hb
  refine ⟨a,fun v => ?_⟩
  have he := tendsto_pi_nhds.mp ht v
  simpa only [← ha] using he

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Approximate upper triangular changes of basis without disturbing their zero pattern.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
lemma approximate_upper [IsTotallyComplex K]
    (Y : InfinitePlace K → Matrix (N n) (N n) ℂ) (hy : ∀ v, (Y v).IsUpperTriangular) :
    ∃ M : ℕ → Matrix (N n) (N n) K, (∀ k, (M k).IsUpperTriangular) ∧
      ∀ v, Tendsto (fun k => (M k).map v.embedding) atTop (𝓝 (Y v)) := by
  choose a ha using fun i j : N n => approximate_point (fun v => Y v i j)
  let M := fun k => of fun i j => if j < i then 0 else a i j k
  refine ⟨M,?_,?_⟩
  · exact fun _ _ _ h => ite_eq_left h
  intro v
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  by_cases hh : j < i
  · simp [M,hh,hy v hh]
  simpa [M,hh] using ha i j v

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A bounded matrix and inverse remain bounded with slack near the target.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
def Good (U : Matrix I I ℂ) (w : ℝ) :=
  IsUnit U.det ∧ Controls U w ∧ Controls U⁻¹ w

lemma good_limit {Y : ℕ → Matrix I I ℂ} {U : Matrix I I ℂ}
    (hy : Tendsto Y atTop (𝓝 U)) (hu : Good U 1) : ∀ᶠ k in atTop, Good (Y k) 2 := by
  have hne := isUnit_iff_ne_zero.mp hu.1
  have he : ContinuousAt Ring.inverse U.det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hne
  have ht : Tendsto (fun k => (Y k)⁻¹) atTop (𝓝 U⁻¹) :=
    (continuousAt_matrix_inv U he).tendsto.comp hy
  have hc {Z : ℕ → Matrix I I ℂ} {V : Matrix I I ℂ}
      (hz : Tendsto Z atTop (𝓝 V)) (h : Controls V 1) : ∀ᶠ k in atTop, Controls (Z k) 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hh : ‖V i j‖ < exp 2 := lt_of_le_of_lt (h i j) (exp_lt_exp.mpr (by norm_num))
    have hi : Tendsto (fun k => Z k i j) atTop (𝓝 (V i j)) :=
      ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp hz)
    exact (hi.norm.eventually (gt_mem_nhds hh)).mono fun _ hq => le_of_lt hq
  have hd : Tendsto (fun k => (Y k).det) atTop (𝓝 U.det) :=
    (continuous_id.matrix_det.tendsto _).comp hy
  filter_upwards [hd.eventually_ne hne,hc hy hu.2.1,hc ht hu.2.2] with k h₁ h₂ h₃
  exact ⟨isUnit_iff_ne_zero.mpr h₁,h₂,h₃⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A fixed expansion ensures pointwise upper bounds on the inverse diagonal.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
lemma axis_good {V : Matrix I I ℂ} (hV : V * Vᴴ = 1) :
    Good (scale (fun _ : I => 1) * V) 1 := by
  let u : I → ℝ := fun _ => 1
  have he : scale u * V * (Vᴴ * scale (-u)) = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ V,hV,Matrix.mul_one,← scale_add, add_neg_cancel,scale_zero]
  change Good (scale u * V) 1
  refine ⟨?_,?_,?_⟩
  · have h := congrArg Matrix.det he
    rw [det_mul,det_one] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (h.trans_ne one_ne_zero))
  · intro i j
    rw [scale,diagonal_mul,norm_mul,gain_norm]
    exact mul_le_of_le_one_right (exp_pos _).le (norm_unity hV _ _)
  rw [Matrix.inv_eq_right_inv he]
  intro i j
  rw [scale,mul_diagonal,norm_mul,gain_norm,conjTranspose_apply]
  have hn : ‖star (V j i)‖ ≤ 1 := by simpa using norm_unity hV j i
  exact (mul_le_of_le_one_left (exp_pos _).le hn).trans
    (exp_le_exp.mpr (show (-1:ℝ) ≤ 1 by norm_num))

def Good.asRegular {U : Matrix I I ℂ} (h : Good U w) : Regular U w :=
  ⟨U⁻¹,Matrix.nonsing_inv_mul _ h.1,Matrix.mul_nonsing_inv _ h.1,h.2.1,h.2.2⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Complex realization of a monic mark and its radial logarithm.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def radial (φ : K →+* ℂ) (z : K) := log (Bridge.size .hex φ (monic z))/2

omit [NumberField K] in
lemma pole_radial (φ : K →+* ℂ) (z : K) :
    radial φ z = log (Shape.hex.Q ((poleMatrix (φ z)) 0))/2 := by
  have he : (fun i => φ (monic z i)) = (poleMatrix (φ z)) 0 := by
    funext i; fin_cases i <;> simp [monic,poleMatrix]
  simp only [radial,Bridge.size,he]

lemma route_at (φ : K →+* ℂ) (z : K) (n : ℕ) :
    (route n z 1).map φ = rep n (poleMatrix (φ z)) := by
  rw [route,rep_map]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [poleMatrix]

omit [NumberField K] in
lemma radial_conj (φ : K →+* ℂ) (z : K) :
    radial (ComplexEmbedding.conjugate φ) z = radial φ z := by
  rw [pole_radial,pole_radial]
  have hn : ‖2 * conj (φ z) + (Shape.hex.e:ℂ)‖ = ‖2 * φ z + (Shape.hex.e:ℂ)‖ := by
    simpa [map_ofNat] using Complex.norm_conj (2 * φ z + (Shape.hex.e:ℂ))
  simp [Shape.Q,poleMatrix,hn]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
An ideal triangular change with strict diagonal margin and unitary normalization up to a fixed scalar.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma ideal_frame (φ : K →+* ℂ) (z : K) (n : ℕ) :
    ∃ U : Square n, U.IsUpperTriangular ∧
      (∀ i, exp (-logsize (radial φ z) i) < ‖U i i‖) ∧
      Good (U * (route n z 1).map φ * lens .hex n) 1 := by
  rw [route_at,pole_radial]
  let M := poleMatrix (φ z)
  let r := log (Shape.hex.Q (M 0))/2
  obtain ⟨A⟩ := orthogonalize Shape.hex n (M:=M) (by simp [M,poleMatrix,det_fin_two])
  let c : N n → ℝ := fun _ => 1
  let y := c-logsize r
  refine ⟨scale y * A.changeRow,?_,?_,?_⟩
  · intro i j hj
    rw [scale,diagonal_mul,A.vanishes i j hj,mul_zero]
  · intro i
    rw [scale,diagonal_mul,A.leading,mul_one,gain_norm]
    exact exp_lt_exp.mpr (show -logsize r i < 1-logsize r i by linarith)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A.changeRow,A.eq,← Matrix.mul_assoc,← scale_add,
    show y + logsize r = c from sub_add_cancel ..]
  exact axis_good A.unity

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The metric inequalities pass to the other complex embedding.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
lemma Good.conj {M : Matrix I I ℂ} (h : Good M w) : Good (M.map (starRingEnd ℂ)) w := by
  let c := starRingEnd ℂ
  have he : (M.map c)⁻¹ = M⁻¹.map c := by
    apply inv_eq_right_inv
    rw [← mapped_mul,Matrix.mul_nonsing_inv _ h.1,Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨?_,?_,?_⟩
  · change IsUnit (c.mapMatrix M).det
    rw [← RingHom.map_det]
    exact h.1.map c
  · exact fun i j => by simpa using h.2.1 i j
  rw [he]
  exact fun i j => by simpa [c] using h.2.2 i j

lemma lens_conj (n : ℕ) :
    (lens .hex n).map (starRingEnd ℂ) = lens .hex n := by
  have he : (plane .hex).map (starRingEnd ℂ) = plane .hex := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [plane,map_ofNat]
  have hf : (scale (baseLog (n:=n))).map (starRingEnd ℂ) = scale (baseLog (n:=n)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp only [scale,map_apply,diagonal_apply_eq,gain,Complex.conj_ofReal]
    simp [scale,h]
  rw [lens,mapped_mul,rep_map,he,hf]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A strict lower bound on the triangular diagonal and a common bound of two in logarithmic scale.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def Aim (z : K) (φ : K →+* ℂ) (M : Matrix (N n) (N n) K) :=
  (∀ i, exp (-logsize (radial φ z) i) < ‖φ (M i i)‖) ∧
  Good ((M * route n z 1).map φ * lens .hex n) 2

lemma Aim.conj {M : Matrix (N n) (N n) K} (h : Aim z φ M) :
    Aim z (ComplexEmbedding.conjugate φ) M := by
  constructor
  · intro i; rw [radial_conj]
    simpa using h.1 i
  have he := h.2.conj
  rw [mapped_mul,lens_conj] at he
  exact he

lemma aim_all {M : Matrix (N n) (N n) K}
    (h : ∀ v : InfinitePlace K, Aim z v.embedding M) (φ : K →+* ℂ) : Aim z φ M := by
  rcases InfinitePlace.embedding_mk_eq φ with he|he
  · rw [← he]; exact h _
  have ht := (h (InfinitePlace.mk φ)).conj
  have hh : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by ext x; simp
  rw [he,hh] at ht
  exact ht

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Choose one triangular matrix over the number field satisfying all metric constraints.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma approximate_frame [IsTotallyComplex K] (z : K) (n : ℕ) :
    ∃ M : Matrix (N n) (N n) K, M.IsUpperTriangular ∧ ∀ φ, Aim z φ M := by
  choose U hU hdiag hu using fun v : InfinitePlace K => ideal_frame v.embedding z n
  obtain ⟨M,hM,hv⟩ := approximate_upper U hU
  have he (v : InfinitePlace K) : ∀ᶠ k in atTop, Aim z v.embedding (M k) := by
    have ha : ∀ᶠ k in atTop, ∀ i,
        exp (-logsize (radial v.embedding z) i) < ‖v.embedding (M k i i)‖ := by
      refine eventually_all.mpr fun i => ?_
      have ht : Tendsto (fun k => v.embedding (M k i i)) atTop (𝓝 (U v i i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hv v) i) i
      exact ht.norm.eventually (lt_mem_nhds (hdiag v i))
    have hg : Continuous (fun T : Square n => T * (route n z 1).map v.embedding * lens .hex n) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_const
    have hb := good_limit ((hg.tendsto _).comp (hv v)) (hu v)
    filter_upwards [ha,hb] with k hk hk'
    refine ⟨hk,?_⟩
    rw [mapped_mul]
    exact hk'
  obtain ⟨k,hk⟩ := (eventually_all.mpr he).exists
  exact ⟨M k,hM k,aim_all hk⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Galois transport of coordinates and invariance of the archimedean determinant.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def acted (σ : Gal(K/ℚ)) (M : Matrix I J K) := M.map σ.toRingEquiv.toRingHom
def pre (σ : Gal(K/ℚ)) : Equiv.Perm (K →+* ℂ) where
  toFun φ := φ.comp σ.toRingEquiv.toRingHom
  invFun φ := φ.comp σ.symm.toRingEquiv.toRingHom
  left_inv φ := by ext x; simp
  right_inv φ := by ext x; simp

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma acted_apply (σ : Gal(K/ℚ)) (M : Matrix I J K) (i : I) (j : J) :
    acted σ M i j = σ (M i j) := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma pre_apply (σ : Gal(K/ℚ)) (φ : K →+* ℂ) (x : K) : pre σ φ x = φ (σ x) := rfl

lemma acted_det (σ : Gal(K/ℚ)) (M : Matrix I I K) :
    (acted σ M).det = σ M.det := (σ.toRingEquiv.toRingHom.map_det M).symm

omit [Fintype I] in
lemma acted_one (σ : Gal(K/ℚ)) : acted σ (1 : Matrix I I K) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma at_invariant (σ : Gal(K/ℚ)) (x : K) : atInfinity (σ x) = atInfinity x := by
  unfold atInfinity
  exact Fintype.expect_equiv (pre σ) _ _ (fun _ => rfl)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Recover invertibility and compare two normalized bases over the field.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
variable {M B : Matrix I I K} {L : Matrix I I ℂ}

omit [NumberField K] in
lemma good_unit (φ : K →+* ℂ) (h : Good (M.map φ * L) w) : IsUnit M.det := by
  have he := isUnit_iff_ne_zero.mp h.1
  rw [det_mul] at he
  have hm : (φ.mapMatrix M).det ≠ 0 := left_ne_zero_of_mul he
  rw [← RingHom.map_det] at hm
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mp hm)

omit [NumberField K] in
lemma ratio_modest (hM : ∀ φ : K →+* ℂ, Good (M.map φ * L) 2)
    (hB : ∀ φ : K →+* ℂ, Good (B.map φ * L) 2) {u : ℝ}
    (hc : (Fintype.card I:ℝ) ≤ exp u) :
    Modest (M*B⁻¹) (2+2+u) := by
  intro φ
  have he : (M*B⁻¹).map φ * (B.map φ * L) = M.map φ * L := by
    rw [← Matrix.mul_assoc,← mapped_mul,Matrix.mul_assoc M,
        Matrix.nonsing_inv_mul _ (good_unit φ (hB φ)),Matrix.mul_one]
  have hh := (hM φ).2.1.mul (hB φ).2.2 hc
  rw [← he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hB φ).1,Matrix.mul_one] at hh
  exact hh

lemma good_acted (M : Matrix I I K) (hM : ∀ φ : K →+* ℂ, Good (M.map φ * L) w)
    (σ : Gal(K/ℚ)) (φ : K →+* ℂ) : Good ((acted σ M).map φ * L) w :=
  hM (pre σ φ)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniformly bounded Galois changes of basis with exact unit averaged volumes.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
variable {B : Matrix I I K} {L : Matrix I I ℂ}

def orbitBases (h : ∀ φ : K →+* ℂ, Good (B.map φ * L) 2)
    (hc : (Fintype.card I:ℝ) ≤ exp (w-4)) : Bases K Gal(K/ℚ) I w where
  mat σ := acted σ B * B⁻¹
  nice σ := by
    let φ := Classical.arbitrary (K →+* ℂ)
    have hm := good_acted B h σ
    refine ⟨B*(acted σ B)⁻¹,?_,?_,(ratio_modest hm h hc).mono (by linarith),
      (ratio_modest h hm hc).mono (by linarith)⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc B,Matrix.nonsing_inv_mul _ (good_unit φ (hm φ)),
        Matrix.mul_one,Matrix.mul_nonsing_inv _ (good_unit φ (h φ))]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (acted σ B),Matrix.nonsing_inv_mul _ (good_unit φ (h φ)),
        Matrix.mul_one,Matrix.mul_nonsing_inv _ (good_unit φ (hm φ))]
  pure σ := by
    have hb := good_unit _ (h (Classical.arbitrary _))
    have he := congrArg Matrix.det (Matrix.mul_nonsing_inv B hb)
    rw [det_mul,det_one] at he
    have hu := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
    rw [det_mul,acted_det,times_log ((map_ne_zero σ).mpr (isUnit_iff_ne_zero.mp hb)) hu,
       at_invariant,← times_log (isUnit_iff_ne_zero.mp hb) hu,he,unit_log]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The number-field reference basis and the exact correction of the leading rows.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
structure Reference (z : K) (n : ℕ) where
  A : Matrix (N n) (N n) K
  upper : A.IsUpperTriangular
  aim : ∀ φ, Aim z φ A

def chooseRef [IsTotallyComplex K] (z : K) (n : ℕ) : Reference z n :=
  let he := approximate_frame z n
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

namespace Reference
variable (R : Reference z n)
def raw := R.A * route n z 1
lemma normalized (φ : K →+* ℂ) : Good (R.raw.map φ * lens .hex n) 2 := (R.aim φ).2
lemma unit : IsUnit R.A.det := by
  have he := good_unit _ (R.normalized (Classical.arbitrary _))
  rw [raw,det_mul] at he
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp he))

def bases (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) : Bases K Gal(K/ℚ) (N n) w :=
  orbitBases R.normalized hc

lemma correct (σ : Gal(K/ℚ)) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) :
    acted σ R.A⁻¹ * (R.bases hc).mat σ * R.raw = route n z σ := by
  change acted σ R.A⁻¹ * (acted σ R.raw * R.raw⁻¹) * R.raw = _
  have hu := good_unit _ (R.normalized (Classical.arbitrary _))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  unfold acted
  rw [← mapped_mul,raw,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ R.unit,Matrix.one_mul]
  ext i j
  exact (route_apply z σ 1 i j).trans (by rw [mul_one])
end Reference

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Galois action on rectangular products and normalized flags.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
variable {U : Type}
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma acted_mul_action (σ τ : Gal(K/ℚ)) (M : Matrix I J K) :
    acted σ (acted τ M) = acted (σ*τ) M := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma acted_refl (M : Matrix I J K) : acted (1:Gal(K/ℚ)) M = M := by
  ext i j; rw [acted_apply]; rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma acted_mul (σ : Gal(K/ℚ)) (M : Matrix I J K) (U' : Matrix J U K) :
    acted σ (M*U') = acted σ M * acted σ U' :=
  mapped_mul _ _ _

omit [Fintype I] [DecidableEq I] in
lemma acted_upper [LinearOrder I] (σ : Gal(K/ℚ)) {M : Matrix I I K}
    (h : M.IsUpperTriangular) : (acted σ M).IsUpperTriangular := by
  intro i j hij
  rw [acted_apply,h hij,map_zero]

lemma acted_route (σ τ : Gal(K/ℚ)) (n : ℕ) (z : K) :
    acted σ (route n z τ) = route n z (σ*τ) :=
  Matrix.ext (route_apply z σ τ)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Conjugation preserves all size and volume conditions on a lift.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
def Hinge.applyAut (h : Hinge M D) : Hinge (acted g M) D where
  back := acted g h.back
  left := by rw [← acted_mul,h.left,acted_one]
  right := by rw [← acted_mul,h.right,acted_one]
  small φ := h.small (pre g φ)
  small' φ := h.small' (pre g φ)

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma trim_acted (e : I ≃ J) (l : ℕ) (b : I → ℕ) :
    trim b l (acted g M) e = acted g (trim b l M e) := by
  ext i j
  rw [trim_apply,acted_apply,acted_apply,trim_apply]
  split
  · rfl
  simp [Matrix.one_apply]

def Lift.applyAut (h : Lift K b q) : Lift K b q where
  via := acted g h.via
  rev := acted g h.rev
  right := by rw [← acted_mul,h.right,acted_one]
  left := by rw [← acted_mul,h.left,acted_one]
  support i j hn := h.support i j ((map_ne_zero g).mp hn)
  reverse j i hn := h.reverse j i ((map_ne_zero g).mp hn)
  tag := h.tag
  aligned := h.aligned
  clean l := by rw [trim_acted,acted_det,at_invariant,h.clean]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Translate the slot family and conjugate the coordinate change.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
def Space.move (twist : Ω → Ω) (X : Space K Ω I) : Space K Ω I :=
  ⟨fun ω => X.ord (twist ω), fun ω => acted g (X.face (twist ω))⟩

def Step.move (twist : Ω → Ω) (A : Step X Y y D) :
    Step (X.move g twist) (Y.move g twist) y D where
  coord := acted g A.coord
  tame := A.tame.applyAut g
  link ω := (A.link (twist ω)).applyAut g
  lead ω i j h := by
    change (acted g (A.link (twist ω)).via * acted g (X.face (twist ω)) * acted g A.coord) i j =
      acted g (Y.face (twist ω)) i j
    rw [← acted_mul,← acted_mul,acted_apply,acted_apply,A.lead _ _ _ h]

def Same.plainMove (twist : Ω → Ω) (q : Ω → I → ℕ) :
    Same (Space.plain K (q ∘ twist)) ((Space.plain K q).move g twist) where
  e := Equiv.refl _
  ord _ _ := rfl
  face _ i j := congrArg (fun M : Matrix I I K => M i j) (acted_one g).symm

def Same.plusMove (twist : Ω → Ω) (X : Space K Ω I) (Y : Space K Ω J) :
    Same ((X.move g twist).plus (Y.move g twist)) ((X.plus Y).move g twist) where
  e := Equiv.refl _
  ord := by rintro _ (_|_) <;> rfl
  face := by
    rintro ω (i|i) (j|j) <;> simp [Space.plus,Space.move,acted_apply]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Swap the two indices in a family of plain rows.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
def flat (K : Type) [Field K] (f : Ω → I → J → ℕ) :=
  Space.family fun i => Space.plain K (fun ω j => f ω i j)

def flipSheets (I J : Type) : (Σ _ : I, J) ≃ (Σ _ : J, I) where
  toFun p := ⟨p.snd,p.fst⟩
  invFun p := ⟨p.snd,p.fst⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Same.flatPlain (K : Type) [Field K] (f : Ω → I → J → ℕ) :
    Same (Space.plain K (fun ω (i : Σ _ : I, J) => f ω i.fst i.snd)) (flat K f) where
  e := Equiv.refl _
  ord _ _ := rfl
  face _ i j := congrArg (fun A : Matrix (Σ _ : I, J) (Σ _ : I, J) K => A i j)
    (blockDiagonal'_one (m':=fun _ : I => J)).symm

def Same.transposeFlat (K : Type) [Field K] (f : Ω → I → J → ℕ) :
    Same (flat K f) (flat K (fun ω j i => f ω i j)) :=
  (Same.flatPlain K f).symm.trans ((Same.plain K (flipSheets I J) (fun _ _ => rfl)).trans
    (Same.flatPlain K (fun ω j i => f ω i j)))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
One translated copy of a program, with ordinary packet and residual inputs.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {α : Type} {ι₀ ρ : ((α × Gal(K/ℚ)) → ℕ) → ℝ → Prop}
  {p c : ℝ} {V : Space K (α × Gal(K/ℚ)) J}
  (A : Program ι₀ ρ (empty K (α × Gal(K/ℚ))) V p c D)
def changeSlot (ω : α × Gal(K/ℚ)) := (ω.1,g*ω.2)

def Deck.moved (P : Deck ι₀) := Space.plain K (fun ω i => P.ord i (changeSlot g ω))

def shifted (V : Space K (α × Gal(K/ℚ)) J) := V.move g⁻¹ (changeSlot g)

def Program.openStep :
    Step (A.P.rows K) (V.plus (A.R.rows K)) (label J A.stamp) D :=
  A.act.pull (Same.zero _) (Same.refl _) (fun _ _ h => h)

def Program.shift :
    Step (A.P.moved g) ((shifted g V).plus (A.R.moved g)) (label J A.stamp) D := by
  let W := A.openStep.move g⁻¹ (changeSlot g)
  let a : Same (A.P.moved g) (shifted g (A.P.rows K)) := Same.plainMove g⁻¹ (changeSlot g) (fun ω i => A.P.ord i ω)
  let b : Same (A.R.moved g) (shifted g (A.R.rows K)) := Same.plainMove g⁻¹ (changeSlot g) (fun ω i => A.R.ord i ω)
  let d := ((Same.refl (shifted g V)).pair b).trans
    (Same.plusMove g⁻¹ (changeSlot g) V (A.R.rows K))
  exact W.pull a d (by rintro (i|i) (j|j) h <;> exact h)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Take the full set of translates and regroup the scalar rows by their original index.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {α : Type} {ι₀ ρ : ((α × Gal(K/ℚ)) → ℕ) → ℝ → Prop}
  {p c : ℝ} {V : Space K (α × Gal(K/ℚ)) J}
  (A : Program ι₀ ρ (empty K (α × Gal(K/ℚ))) V p c D)
def shiftedFamily (V : Space K (α × Gal(K/ℚ)) J) :=
  Space.family (fun g : Gal(K/ℚ) => shifted g V)

def Deck.copies (P : Deck ι₀) :=
  flat K (fun ω i g => P.ord i (changeSlot g ω))

def Deck.flatten (P : Deck ι₀) :
    Same P.copies (Space.family fun g : Gal(K/ℚ) => P.moved g) :=
  Same.transposeFlat K (fun ω i g => P.ord i (changeSlot g ω))

def original {I J U : Type} (s : I → ℤ) : ((Σ _ : U, J) ⊕ (Σ _ : I, U)) → ℤ :=
  Sum.elim (fun _ => 0) (fun j => s j.fst)

def Program.allShifts :
    Step A.P.copies ((shiftedFamily V).plus A.R.copies) (original A.stamp) D := by
  let W := Step.many (fun g : Gal(K/ℚ) => A.shift g)
  let d := ((Same.refl (shiftedFamily V)).pair A.R.flatten).trans
    (Same.weaveRows (fun g : Gal(K/ℚ) => shifted g V) (fun g => A.R.moved g))
  exact W.pull A.P.flatten d (by rintro (⟨_,_⟩|⟨_,_⟩) (⟨_,_⟩|⟨_,_⟩) h <;> exact h)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Refining an integer label within every terminal copy preserves all older comparisons.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
def divider (t : I → U → ℤ) := 2*radius (whole t)

def fine (s : I → ℤ) (t : I → U → ℤ) (i : I) (g : U) := divider t * s i + t i g

def detailed {I J U : Type} [Fintype I] [Fintype U] (s : I → ℤ) (t : I → U → ℤ) :
    ((Σ _ : U, J) ⊕ (Σ _ : I, U)) → ℤ :=
  label _ (whole (fine s t))

omit [DecidableEq J] [Fintype J] [DecidableEq I] [DecidableEq U] in
lemma detailed_le (s : I → ℤ) (t : I → U → ℤ)
    (i j : (Σ _ : U, J) ⊕ (Σ _ : I, U)) (h : detailed s t i ≤ detailed s t j) :
    original s i ≤ original s j := by
  let x : (Σ _ : U, J) ⊕ (Σ _ : I, U) → ℤ := label _ (whole t)
  have hx (k) : |x k| < radius (whole t) := by
    rcases k with k|k
    · change |(0:ℤ)| < _
      rw [abs_zero]; exact radius_pos _
    exact radius_gt _ k
  have hh (k) : detailed s t k = divider t * original s k + x k := by
    rcases k with k|k
    · simp [detailed,label,original,x]
    rfl
  rw [hh,hh] at h
  by_contra! he
  have hd := mul_le_mul_of_nonneg_left (show original s j + 1 ≤ original s i by omega)
    (show 0 ≤ divider t from mul_nonneg (by norm_num) (radius_pos _).le)
  rw [mul_add,mul_one] at hd
  unfold divider at hd h
  have h₁ := abs_lt.mp (hx i)
  have h₂ := abs_lt.mp (hx j)
  omega

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
All nonzero matrix elements of a parallel continuation stay within the old stamp.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {P : Type} [Fintype P] [DecidableEq P]
    {s : I → ℤ} {t : I → U → ℤ} {f f' : Ω → I → U → ℕ} 
    {V : Space K Ω (Σ _ : U, J)} {W : Space K Ω P}
omit [Fintype I] [Fintype U] [Fintype J] [DecidableEq J] [DecidableEq U]
    [NumberField K] in
lemma original_eq (s : I → ℤ) (A : Matrix (Σ _ : U, J) (Σ _ : U, J) K)
    (B : I → Matrix U U K)
    (i j : (Σ _ : U, J) ⊕ (Σ _ : I, U))
    (h : fromBlocks A 0 0 (blockDiagonal' B) i j ≠ 0) :
    original s i = original s j := by
  rcases i with i|⟨i,g⟩ <;> rcases j with j|⟨j,k⟩
  · rfl
  · exact (h rfl).elim
  · exact (h rfl).elim
  by_cases he : i = j
  · subst j; rfl
  exact (h (blockDiagonal'_apply_ne B _ _ he)).elim

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Attach the terminal transformations in parallel at arbitrarily refined stamps.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {P : Type} [Fintype P] [DecidableEq P]
    {s : I → ℤ} {t : I → U → ℤ} {f f' : Ω → I → U → ℕ} 
    {V : Space K Ω (Σ _ : U, J)} {W : Space K Ω P}
variable (B : ∀ i, Step (Space.plain K (fun ω => f ω i))
    (Space.plain K (fun ω => f' ω i)) (t i) E)
def continueRows (B : ∀ i, Step (Space.plain K (fun ω => f ω i))
    (Space.plain K (fun ω => f' ω i)) (t i) E) (V : Space K Ω (Σ _ : U, J)) (s : I → ℤ) (he : 0 ≤ E) :
    Step (V.plus (flat K f)) (V.plus (flat K f')) (detailed s t) E :=
  (Step.refl V 0 he).pair (Step.many (fun i =>
    (B i).stamp (fine s t i) (fun _ _ h => le_of_add_le_add_left h)))

def Step.closeRows (B : ∀ i, Step (Space.plain K (fun ω => f ω i))
    (Space.plain K (fun ω => f' ω i)) (t i) E) (A : Step W (V.plus (flat K f)) (original s) D)
    (he : 0 ≤ E) (hc : (Fintype.card ((Σ _ : U, J) ⊕ (Σ _ : I, U)):ℝ) ≤ exp w) :
    Step W (V.plus (flat K f')) (detailed s t) (D+E+w) := by
  refine A.refine (continueRows B V s he) hc ?_
  intro ω i j k l hij hk hl
  have hi := original_eq s (1 : Matrix (Σ _ : U, J) (Σ _ : U, J) K)
    (fun a => ((B a).link ω).via) i k hk
  have hj := original_eq s (1 : Matrix (Σ _ : U, J) (Σ _ : U, J) K)
    (fun a => (B a).coord) l j hl
  rw [← hi,hj]
  exact detailed_le _ _ i j hij

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Cyclotomic terminal data for each full family of translated orders.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {α : Type} {ι₀ ρ : ((α × Gal(K/ℚ)) → ℕ) → ℝ → Prop}
  {p c : ℝ} {V : Space K (α × Gal(K/ℚ)) J}
  (A : Program ι₀ ρ (empty K (α × Gal(K/ℚ))) V p c D)
variable {S : Type}
def translated (x : α × Gal(K/ℚ) → ℕ) :=
  Space.plain K (fun ω g => x (changeSlot g ω))

def decoded (χ : Gal(K/ℚ) → S) (o : Gal(K/ℚ) → S → α → ℕ) :=
  Space.plain K (fun (ω : α × Gal(K/ℚ)) g => o g (χ ω.2) ω.1)

structure Terminal (χ : Gal(K/ℚ) → S) (x : α × Gal(K/ℚ) → ℕ) (E : ℝ) where
  value : Gal(K/ℚ) → S → α → ℕ
  stamp : Gal(K/ℚ) → ℤ
  act : Step (translated x) (decoded χ value) stamp E

def finalRows {I : Type} [DecidableEq I] (χ : Gal(K/ℚ) → S) (o : I → Gal(K/ℚ) → S → α → ℕ) :=
  Space.family fun i => decoded χ (o i)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Size accounting with a whole set of Galois copies.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {α : Type} {ι₀ ρ : ((α × Gal(K/ℚ)) → ℕ) → ℝ → Prop}
  {p c : ℝ} {V : Space K (α × Gal(K/ℚ)) J}
  (A : Program ι₀ ρ (empty K (α × Gal(K/ℚ))) V p c D)
abbrev Copies (P : Deck ι₀) := Σ _ : P.I, Gal(K/ℚ)

lemma card_copies (P : Deck ι₀) :
    (Fintype.card (Copies (K:=K) P):ℝ) = Fintype.card Gal(K/ℚ) * P.count := by
  simp [Copies,Fintype.card_sigma,Deck.count,mul_comm]

lemma Program.inputBound (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp w) :
    (Fintype.card (Copies A.P):ℝ) ≤ exp (D+w) := by
  rw [card_copies,add_comm D,exp_add]
  exact mul_le_mul hw (by simpa using A.size) (Nat.cast_nonneg _) (exp_pos _).le

lemma Program.middleBound [Nonempty α] (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp w) :
    (Fintype.card ((Σ _ : Gal(K/ℚ), J) ⊕ Copies A.R):ℝ) ≤ exp (D+w) := by
  rw [Fintype.card_congr (A.allShifts.link (Classical.arbitrary α,1)).tag]
  exact A.inputBound hw

lemma Program.hasPackets [Nonempty α] [Nonempty J] : Nonempty (Copies A.P) :=
  ⟨(A.allShifts.link (Classical.arbitrary α,1)).tag (.inl ⟨1,Classical.arbitrary J⟩)⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A simultaneous refinement of all translated terminal families.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ} {M : Matrix I J K}
    {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
    {x : I → ℤ} {y : J → ℤ} {z : U → ℤ} (g : Gal(K/ℚ)) 
variable {α : Type} {ι₀ ρ : ((α × Gal(K/ℚ)) → ℕ) → ℝ → Prop}
  {p c : ℝ} {V : Space K (α × Gal(K/ℚ)) J}
  (A : Program ι₀ ρ (empty K (α × Gal(K/ℚ))) V p c D)
variable [Nonempty α] {S : Type} {χ : Gal(K/ℚ) → S}

def Program.finished (L : ∀ i, Terminal χ (A.R.ord i) E) (he : 0 ≤ E)
    (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp w) :
    Step A.P.copies ((shiftedFamily V).plus (finalRows χ (fun i => (L i).value)))
      (detailed A.stamp (fun i => (L i).stamp)) (D+E+(D+w)) :=
  Step.closeRows
    (f:=fun ω i g => A.R.ord i (changeSlot g ω))
    (f':=fun (ω : α × Gal(K/ℚ)) i g => (L i).value g (χ ω.2) ω.1)
    (t:=fun i => (L i).stamp) (fun i => (L i).act) A.allShifts he (A.middleBound hw)

end OrderTriple.Exchange
end
