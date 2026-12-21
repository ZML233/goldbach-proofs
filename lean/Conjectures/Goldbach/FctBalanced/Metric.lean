import Conjectures.Goldbach.FctBalanced.Base

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
def radialGP (φ : K →+* ℂ) (z : K) := log (Bridge.size .square φ (monic z))/2

omit [NumberField K] in
lemma pole_radialGP (φ : K →+* ℂ) (z : K) :
    radialGP φ z = log (Shape.square.Q ((poleMatrix (φ z)) 0))/2 := by
  have he : (fun i => φ (monic z i)) = (poleMatrix (φ z)) 0 := by
    funext i; fin_cases i <;> simp [monic,poleMatrix]
  simp only [radialGP,Bridge.size,he]

omit [NumberField K] in
lemma radial_conjGP (φ : K →+* ℂ) (z : K) :
    radialGP (ComplexEmbedding.conjugate φ) z = radialGP φ z := by
  rw [pole_radialGP,pole_radialGP]
  have hn : ‖2 * conj (φ z) + (Shape.square.e:ℂ)‖ = ‖2 * φ z + (Shape.square.e:ℂ)‖ := by
    simpa [map_ofNat] using Complex.norm_conj (2 * φ z + (Shape.square.e:ℂ))
  simp [Shape.Q,poleMatrix,hn]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma ideal_frameGP (φ : K →+* ℂ) (z : K) (n : ℕ) :
    ∃ U : Square n, U.IsUpperTriangular ∧
      (∀ i, exp (-logsize (radialGP φ z) i) < ‖U i i‖) ∧
      Good (U * (route n z 1).map φ * lens .square n) 1 := by
  rw [route_at,pole_radialGP]
  let M := poleMatrix (φ z)
  let r := log (Shape.square.Q (M 0))/2
  obtain ⟨A⟩ := orthogonalize Shape.square n (M:=M) (by simp [M,poleMatrix,det_fin_two])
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

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}

lemma lens_conjGP (n : ℕ) :
    (lens .square n).map (starRingEnd ℂ) = lens .square n := by
  have he : (plane .square).map (starRingEnd ℂ) = plane .square := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [plane,map_ofNat]
  have hf : (scale (baseLog (n:=n))).map (starRingEnd ℂ) = scale (baseLog (n:=n)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp only [scale,map_apply,diagonal_apply_eq,gain,Complex.conj_ofReal]
    simp [scale,h]
  rw [lens,mapped_mul,rep_map,he,hf]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def AimGP (z : K) (φ : K →+* ℂ) (M : Matrix (N n) (N n) K) :=
  (∀ i, exp (-logsize (radialGP φ z) i) < ‖φ (M i i)‖) ∧
  Good ((M * route n z 1).map φ * lens .square n) 2

lemma AimGP.conj {M : Matrix (N n) (N n) K} (h : AimGP z φ M) :
    AimGP z (ComplexEmbedding.conjugate φ) M := by
  constructor
  · intro i; rw [radial_conjGP]
    simpa using h.1 i
  have he := h.2.conj
  rw [mapped_mul,lens_conjGP] at he
  exact he

lemma aim_allGP {M : Matrix (N n) (N n) K}
    (h : ∀ v : InfinitePlace K, AimGP z v.embedding M) (φ : K →+* ℂ) : AimGP z φ M := by
  rcases InfinitePlace.embedding_mk_eq φ with he|he
  · rw [← he]; exact h _
  have ht := (h (InfinitePlace.mk φ)).conj
  have hh : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by ext x; simp
  rw [he,hh] at ht
  exact ht

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma approximate_frameGP [IsTotallyComplex K] (z : K) (n : ℕ) :
    ∃ M : Matrix (N n) (N n) K, M.IsUpperTriangular ∧ ∀ φ, AimGP z φ M := by
  choose U hU hdiag hu using fun v : InfinitePlace K => ideal_frameGP v.embedding z n
  obtain ⟨M,hM,hv⟩ := approximate_upper U hU
  have he (v : InfinitePlace K) : ∀ᶠ k in atTop, AimGP z v.embedding (M k) := by
    have ha : ∀ᶠ k in atTop, ∀ i,
        exp (-logsize (radialGP v.embedding z) i) < ‖v.embedding (M k i i)‖ := by
      refine eventually_all.mpr fun i => ?_
      have ht : Tendsto (fun k => v.embedding (M k i i)) atTop (𝓝 (U v i i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hv v) i) i
      exact ht.norm.eventually (lt_mem_nhds (hdiag v i))
    have hg : Continuous (fun T : Square n => T * (route n z 1).map v.embedding * lens .square n) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_const
    have hb := good_limit ((hg.tendsto _).comp (hv v)) (hu v)
    filter_upwards [ha,hb] with k hk hk'
    refine ⟨hk,?_⟩
    rw [mapped_mul]
    exact hk'
  obtain ⟨k,hk⟩ := (eventually_all.mpr he).exists
  exact ⟨M k,hM k,aim_allGP hk⟩

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
structure ReferenceGP (z : K) (n : ℕ) where
  A : Matrix (N n) (N n) K
  upper : A.IsUpperTriangular
  aim : ∀ φ, AimGP z φ A

def chooseRefGP [IsTotallyComplex K] (z : K) (n : ℕ) : ReferenceGP z n :=
  let he := approximate_frameGP z n
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

namespace ReferenceGP
variable (R : ReferenceGP z n)
def raw := R.A * route n z 1
lemma normalized (φ : K →+* ℂ) : Good (R.raw.map φ * lens .square n) 2 := (R.aim φ).2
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
end ReferenceGP

end OrderTriple.Exchange
end
