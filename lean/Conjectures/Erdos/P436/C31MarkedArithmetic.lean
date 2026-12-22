import Mathlib
import Conjectures.Erdos.P436.C24Lift
import Conjectures.Erdos.P436.C25Divisors
import Conjectures.Erdos.P436.C29PrimeTwist
import Conjectures.Erdos.P436.C30StepDrop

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

-- Chowla.Ascent.Divide
/-! # The first multiple and the positions along a divisor row

On the positive integers the first multiple at or after n has quotient
one plus the integer quotient of n−1. Under an ordinary cutoff each
lower sample is therefore repeated d times exactly.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

/-- Quotient at the first multiple in the upper block. -/
def base (d n : ℕ) := (n-1)/d + 1

variable {d n v H N : ℕ}

theorem hit_position (hd : 0 < d) (hn : 0 < n) (hh : d ∣ n+v) :
    n+v = d * (base d n + v/d) := by
  let r := (n-1) % d + 1 + v % d
  have hr : n+v = r + d*((n-1)/d + v/d) := by
    rw [mul_add]
    unfold r
    have h₁ := Nat.mod_add_div (n-1) d
    have h₂ := Nat.mod_add_div v d
    omega
  have hrd : d ∣ r := (Nat.dvd_add_left (dvd_mul_right d _)).mp (hr ▸ hh)
  have hrlo : d ≤ r := Nat.le_of_dvd (by unfold r; omega) hrd
  have hrhi : r < d+d := by
    unfold r
    have := Nat.mod_lt (n-1) hd
    have := Nat.mod_lt v hd
    omega
  have hr' : r = d := by
    by_contra h
    have hx := Nat.le_of_dvd (show 0 < r-d by omega) (Nat.dvd_sub hrd (dvd_refl _))
    omega
  rw [hr, hr', base]
  ring

/-- Position in the preceding word read at a hit. -/
def index (hd : 0 < d) (hsize : N ≤ d*H) (v : Fin N) : Fin H :=
  ⟨v.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]
    exact v.isLt.trans_le hsize)⟩

theorem sum_hits_le (hd : 0 < d) (hn : 0 < n) (hsize : N ≤ d*H)
    (w : Fin N → ℝ) (g : Fin H → ℝ)
    (hmiss : ∀ v : Fin N, ¬ d ∣ n + v.val → w v = 0)
    (hhit : ∀ v : Fin N, d ∣ n + v.val → w v = g (index hd hsize v))
    (hg : ∀ i, 0 ≤ g i) :
    ∑ v, w v ≤ ∑ i, g i := by
  let S := univ.filter fun v : Fin N => d ∣ n + v.val
  have hinj : Set.InjOn (index hd hsize) S := by
    intro v hv u hu he
    have h₁ := hit_position hd hn (mem_filter.mp hv).2
    have h₂ := hit_position hd hn (mem_filter.mp hu).2
    have he' : v.val / d = u.val / d := congrArg Fin.val he
    rw [he'] at h₁
    exact Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))
  rw [← sum_subset (subset_univ S) (fun v hv h => hmiss v
    (fun hd' => h (mem_filter.mpr ⟨hv,hd'⟩)))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (index hd hsize))) (fun i _ _ => hg i))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun v hv => hhit v (mem_filter.mp hv).2)

theorem sum_base (hd : 0 < d) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (d*N), g (base d (i+1))) = d * ∑ j ∈ range N, g (j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have he (i : ℕ) (hi : i ∈ range d) : g (base d (d*N+i+1)) = g (N+1) := by
      simp only [base, Nat.add_sub_cancel, Nat.mul_add_div hd,
        Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem I_base (u : Cut) (t : ℕ) (hd : 0 < d) {g : Obs} (hg : Bdd g) :
    I u (d*t) (fun X n => g X (base d n)) = d * I u t g := by
  rw [← I_const_mul u t _ hg]
  have he : raw (d*t) (fun X n => g X (base d n)) =
      raw t (fun X n => (d : ℝ) * g X n) := by
    funext X
    rw [raw, raw, Nat.mul_assoc, sum_base hd (g X), ← mul_sum]
  unfold I
  rw [he]

end Chowla.Ascent
end
end

-- Chowla.Subdirect.Orbit
/-! # The projected logarithm of a polynomial orbit -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Chowla.StepDrop Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m N : ℕ}

theorem coeffEval_apply (χ : M →ₗ[ℝ] ℝ) (g : VectorPolynomial Unit ℚ M)
    (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (fun n => χ (coefficients g (Finsupp.single () n))) t =
      χ (eval (fun _ => t) g) := by
  conv_rhs => rw [Chowla.OrbitNet.univariate_sum _ hd]
  rw [coeffEval, ← Fin.sum_univ_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_single_index (by simp),map_rat_smul,
    Rat.smul_def,Rat.cast_pow,mul_comm]

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L) (g : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

def orbitV (n : ℕ) : Fin F.k → ℝ :=
  F.realHorizontal (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

def orbitZ (n : ℕ) : ℝ :=
  F.realScalar (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

theorem orbitV_eval (hd : DegreeLE wt N g) (t : ℚ) :
    vectorEval N (orbitV F φ g) t =
      F.realHorizontal (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) := by
  funext i
  exact coeffEval_apply
    (((LinearMap.proj i).comp F.realHorizontal).comp (realificationLieHom φ.toLieHom).toLinearMap)
    g hd t

theorem orbitZ_eval (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (orbitZ F φ g) t =
      F.realScalar (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) :=
  coeffEval_apply (F.realScalar.comp (realificationLieHom φ.toLieHom).toLinearMap) g hd t

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Pull
/-! # Coordinates after an automorphism and horizontal obstructions -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem refl_bound (e : Basis (Fin m) ℚ L) (hp : 0 ≤ p) :
    ∀ i j, rationalLogHeight (e.repr ((LieEquiv.refl : L ≃ₗ⁅ℚ⁆ L) (e i)) j) ≤ (p+2)^8 := by
  intro i j
  have h : RationalHeightLE (e.repr (e i) j) 1 := by
    by_cases hij : i = j
    · subst j
      simp [RationalHeightLE]
    · simp [RationalHeightLE, hij]
  exact logHeight_le h (by simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p+2)^8 by positivity))

theorem log_sum_prod {x y : Fin k → ℚ} (hp : 0 ≤ p)
    (hk : (k:ℝ) ≤ p) {a : ℕ} (hx : ∀ i, rationalLogHeight (x i) ≤ (p+2)^a)
    (hy : ∀ i, rationalLogHeight (y i) ≤ (p+2)^a) :
    rationalLogHeight (∑ i, x i * y i) ≤ (p+2)^(a+3) := by
  have h := rationalHeightLE_sum (fun i => x i * y i) (fun i =>
    ((height_floor_exp _ _).mpr (hx i)).mul ((height_floor_exp _ _).mpr (hy i)))
  rw [Fintype.card_fin] at h
  have hc := Nat.floor_le (exp_pos ((p+2)^a)).le
  exact logHeight_le h (rational_sum_cost_le_exp k _ hp (a+1) 1 (cost_product hp hc hc)
    (by rw [pow_one]; linarith))

theorem log_apply (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) {a : ℕ}
    (f : L →ₗ[ℚ] ℚ) (hf : ∀ i, rationalLogHeight (f (e i)) ≤ (p+2)^a)
    {x : L} (hx : ∀ i, rationalLogHeight (e.repr x i) ≤ (p+2)^a) :
    rationalLogHeight (f x) ≤ (p+2)^(a+3) := by
  rw [← e.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact log_sum_prod hp hm hx hf

namespace Frame

variable (F : Frame L m) (c : Fin F.k → ℤ) (φ : L ≃ₗ⁅ℚ⁆ L)

def pullAlong : L →ₗ[ℚ] ℚ :=
  ∑ i, (c i : ℚ) • (((LinearMap.proj i).comp F.horizontal).comp φ.toLieHom.toLinearMap)

theorem pullAlong_apply (x : L) :
    F.pullAlong c φ x = ∑ i, (c i : ℚ) * F.horizontal (φ x) i := by
  simp [pullAlong, LinearMap.sum_apply]

theorem pullAlong_horizontal : Horizontal (F.pullAlong c φ) := by
  intro x y
  simp [F.pullAlong_apply, LieEquiv.map_lie, F.horizontal_bracket]

theorem pullAlong_ne (hc : c ≠ 0) : F.pullAlong c φ ≠ 0 := by
  intro hz
  apply hc
  funext i
  have he := DFunLike.congr_fun hz (φ.symm (F.lift (Pi.single i 1)))
  simpa [F.pullAlong_apply, F.horizontal_lift, Pi.single_apply] using he

theorem pullAlong_real (x : ℝ ⊗[ℚ] L) :
    realForm (F.pullAlong c φ) x =
      ∑ i, (c i : ℝ) * F.realHorizontal (realificationLieHom φ.toLieHom x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [realForm_tmul, F.pullAlong_apply, realificationLieHom_tmul, F.realHorizontal_tmul]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [mul_left_comm])
  | add x y hx hy =>
    simp only [map_add, hx, hy, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The rows of the projection and its conjugate have the same
    uniform log-height. The optional index selects the scalar row. -/
def component (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  match i with
  | none => F.scalar
  | some i => (LinearMap.proj i).comp F.horizontal

def probe (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  (F.component i).comp φ.toLieHom.toLinearMap

theorem real_probe (i : Option (Fin F.k)) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ i) x = realForm (F.component i) (realificationLieHom φ.toLieHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t x => rw [realificationLieHom_tmul, realForm_tmul, realForm_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem real_probe_some (i : Fin F.k) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ (some i)) x = F.realHorizontal (realificationLieHom φ.toLieHom x) i :=
  F.real_probe φ (some i) x

theorem real_probe_none (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ none) x = F.realScalar (realificationLieHom φ.toLieHom x) :=
  F.real_probe φ none x

theorem probe_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    (i : Option (Fin F.k)) (j : Fin m) :
    rationalLogHeight (F.probe φ i (e j)) ≤ (p+2)^106 := by
  have h (u : Fin m) : rationalLogHeight (F.component i (e u)) ≤ (p+2)^103 := by
    cases i with
    | none => exact hF.scalar u
    | some a => exact (hF.horizontal u a).trans (pow_le_pow_right₀
        (by linarith) (by decide : 45 ≤ 103))
  exact log_apply hp hm _ h (x := φ (e j)) (fun k =>
    (hφ j k).trans (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 103)))

theorem pullAlong_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    {a : ℕ} (ha : 106 ≤ a) (hc : ∀ i, |(c i : ℝ)| ≤ exp ((p+2)^a))
    (j : Fin m) :
    rationalLogHeight (F.pullAlong c φ (e j)) ≤ (p+2)^(a+3) := by
  rw [F.pullAlong_apply]
  have hk : (F.k:ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  refine log_sum_prod hp hk (a := a) ?_ (fun i =>
    (F.probe_bound φ hp hm hF hφ (some i) j).trans (pow_le_pow_right₀ (by linarith) ha))
  intro i
  have hi : (c i).natAbs ≤ ⌊exp ((p+2)^a)⌋₊ :=
    Nat.le_floor (by simpa using hc i)
  have ho : 1 ≤ ⌊exp ((p+2)^a)⌋₊ := Nat.le_floor (by
    simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p+2)^a by positivity))
  apply (height_floor_exp _ _).mp
  simpa only [RationalHeightLE,Rat.num_intCast,Rat.den_intCast] using And.intro hi ho

end Frame

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Samples
/-! # Smooth and rational projections with a common denominator -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct Classical
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k b D : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem realForm_expand (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L) :
    realForm χ x = ∑ i, ((e.baseChange ℝ).repr x i) * (χ (e i) : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp [map_sum, Basis.baseChange_apply,realForm_tmul]

theorem realForm_scaled (χ : L →ₗ[ℚ] ℚ) (hχ : ∀ i, rationalLogHeight (χ (e i)) ≤ p)
    {x : ℝ ⊗[ℚ] L} {w K : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, |(e.baseChange ℝ).repr x i| * w ≤ K) :
    |realForm χ x| * w ≤ (m:ℝ) * (K * exp p) := by
  rw [realForm_expand e]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hw).trans
  rw [Finset.sum_mul]
  have hb (i) : |(χ (e i) : ℝ)| ≤ exp p :=
    ((height_floor_exp _ _).mpr (hχ i)).abs_real_le.trans (Nat.floor_le (exp_pos p).le)
  calc
    _ ≤ ∑ _ : Fin m, K * exp p := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) hw).trans (hx i))
    _ = _ := by simp

theorem realForm_grid (χ : L →ₗ[ℚ] ℚ)
    (hχ : ∀ i, ∃ z : ℤ, (z:ℚ) = D * χ (e i))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b) (hD : 0 < D)
    (hx : ∀ i, ∃ z : ℤ, (e.baseChange ℝ).repr x i = (z:ℝ)/b) :
    ∃ z : ℤ, realForm χ x = (z:ℝ)/(b*D : ℕ) := by
  choose u hu using hx
  choose v hv using hχ
  have hv' (i) : (v i:ℝ) = D * (χ (e i) : ℝ) := by exact_mod_cast hv i
  refine ⟨∑ i, u i * v i,?_⟩
  rw [realForm_expand e]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu,hv']
  field_simp

/-- Only the second endpoint is changed. -/
def transport (φ : L ≃ₗ⁅ℚ⁆ L) (i : Bool) : L ≃ₗ⁅ℚ⁆ L := if i then φ else .refl

theorem transport_bound {φ : L ≃ₗ⁅ℚ⁆ L} (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    (i : Bool) :
    ∀ a b, rationalLogHeight (e.repr (transport φ i (e a)) b) ≤ (p+2)^8 := by
  cases i
  · exact refl_bound e hp
  · exact hφ

namespace Frame

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L)

/-- Clear the rows of the two projections once for the entire edge,
    independently of the number of coefficients of the right factor. -/
def allEntries (e : Basis (Fin m) ℚ L) (u : Bool × Option (Fin F.k) × Fin m) : ℚ :=
  F.probe (transport φ u.1) u.2.1 (e u.2.2)

def common (e : Basis (Fin m) ℚ L) := arrayDenominator (F.allEntries φ e)

theorem common_pos (e : Basis (Fin m) ℚ L) : 0 < F.common φ e :=
  arrayDenominator_pos _

theorem common_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8) :
    (F.common φ e:ℝ) ≤ exp ((p+2)^109) := by
  have hb := arrayDenominator_le (F.allEntries φ e) (H := ⌊exp ((p+2)^106)⌋₊)
    (fun i => ((height_floor_exp _ _).mpr
      (F.probe_bound _ hp hm hF (transport_bound hp hφ i.1) i.2.1 i.2.2)).2)
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_pow,Fintype.card_prod,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) _).trans
  rw [← exp_nat_mul,exp_le_exp,show 109 = 3+106 by decide,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  have hk : (F.k:ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  rw [pow_succ, pow_two]
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    (by linarith) (by positivity) (by positivity)

theorem probe_grid (i : Bool) (j : Option (Fin F.k))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b)
    (hx : ∀ a, ∃ z : ℤ, (e.baseChange ℝ).repr x a = (z:ℝ)/b) :
    ∃ z : ℤ, realForm (F.probe (transport φ i) j) x = (z:ℝ)/(b*F.common φ e : ℕ) :=
  realForm_grid _ (fun a => ⟨_,clearedArray_cast (F.allEntries φ e) (i,j,a)⟩)
    hb (F.common_pos φ e) hx

end Frame

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Window
/-! # Bounds on a shifted cofactor window -/

noncomputable section

noncomputable section

open Real Finset
open Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {r Q H K : ℝ} {s d b m q u h : ℕ}

/-- The comparison center is less than one cofactor length from the
    origin used in the factorization. -/
theorem shifted_near (hQ : 0 < Q) (hq : Q ≤ q) (hb : u ≤ q*b) (hb' : q*b < u+h)
    {t : ℝ} (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) :
    |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' := hQ.trans_le hq
  have h₁ : (u:ℝ)/q ≤ b := (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast hb)
  have h₂ : (b:ℝ) ≤ (u:ℝ)/q + h/q := by
    rw [← add_div, le_div_iff₀ hq',mul_comm]
    exact_mod_cast hb'.le
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQ hq
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

theorem shifted_value_bound {v : ℕ → ℝ} (_hH : 0 < H) (hK : 0 ≤ K)
    (hv : ∀ n, |v n| * H^n ≤ K) {z : ℝ} (hz : |z| ≤ 2*H) :
    |coeffEval s v z| ≤ ((s:ℝ)+1) * (K * 2^s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s+1), K * 2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n)
        (abs_nonneg _)).trans ?_
      rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc]
      exact mul_le_mul (hv n) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity) hK
    _ = _ := by simp

def slowCost (d : ℕ) (r : ℝ) := (d:ℝ) * (exp r * exp ((r+2)^106))
def windowCost (s d : ℕ) (r : ℝ) :=
  ((s:ℝ)+1) * (slowCost d r * 2^s)

theorem slowCost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ slowCost d r := by
  unfold slowCost
  positivity

theorem windowCost_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ windowCost s d r := by
  unfold windowCost slowCost
  positivity

def cap (r : ℝ) (a : ℕ) := exp ((r+2)^a)

theorem cap_mono (hr : 0 ≤ r) {a c : ℕ} (hac : a ≤ c) : cap r a ≤ cap r c :=
  exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hac)

theorem cap_small (hr : 0 ≤ r) {a : ℕ} (ha : 1 ≤ a) : exp r ≤ cap r a :=
  exp_le_exp.mpr ((show r ≤ r+2 by linarith).trans (poly_ge hr ha))

theorem cap_two (hr : 0 ≤ r) (a : ℕ) : 2 ≤ cap r a :=
  (show (2:ℝ) ≤ (r+2)^a + 1 by
    linarith [one_le_pow₀ (show 1 ≤ r+2 by linarith) (n := a)]).trans (add_one_le_exp _)

theorem cap_mul (hr : 0 ≤ r) {a : ℕ} {x y : ℝ} (hy₀ : 0 ≤ y)
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x*y ≤ cap r (a+1) := by
  apply (mul_le_mul hx hy hy₀ (exp_pos _).le).trans
  unfold cap
  rw [← exp_add,exp_le_exp,pow_succ]
  have ht : 0 ≤ (r+2)^a := by positivity
  nlinarith [mul_nonneg ht hr]

theorem cap_add (hr : 0 ≤ r) {a : ℕ} {x y : ℝ}
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x+y ≤ cap r (a+1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (cap_mul hr (exp_pos _).le (cap_two hr a) le_rfl))

theorem window_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) :
    windowCost s d r ≤ cap r 110 := by
  have h := add_one_le_exp r
  have h₂ : (2:ℝ)^s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
      (by linarith [add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ exp 1) s).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr hs
  have hw : slowCost d r ≤ cap r 108 :=
    cap_mul hr (by positivity : 0 ≤ exp r * exp ((r+2)^106))
      ((show (d:ℝ) ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 107)))
      (cap_mul hr (exp_pos _).le (cap_small hr (by decide : 1 ≤ 106)) le_rfl)
  exact cap_mul hr (mul_nonneg (slowCost_nonneg _ _) (by positivity))
    ((show (s:ℝ)+1 ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 109)))
    (cap_mul hr (by positivity) hw (h₂.trans (cap_small hr (by decide : 1 ≤ 108))))

theorem final_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    2*windowCost s d r + (Fintype.card (Fin k):ℝ)^2 * exp ((r+2)^101) *
      (windowCost s d r)^2 ≤ exp ((r+2)^120) := by
  have hK := window_bound hr hs hd
  have hk' : (Fintype.card (Fin k):ℝ) ≤ cap r 110 := by
    rw [Fintype.card_fin]
    have h₁ := (Nat.cast_le.mpr hk).trans hd
    exact (show (k:ℝ) ≤ exp r by linarith [add_one_le_exp r]).trans
      (cap_small hr (by decide))
  rw [pow_two,pow_two]
  have hx := cap_mul hr (windowCost_nonneg _ _ _) (cap_two hr _) hK
  have h₁ := cap_mul hr (by positivity) hk' hk'
  have h₂ := cap_mul hr (windowCost_nonneg _ _ _) hK hK
  have h₃ := cap_mul hr (exp_pos _).le h₁ (cap_mono hr (by decide : 101 ≤ 111))
  have h₄ := cap_mul hr (mul_nonneg (windowCost_nonneg _ _ _) (windowCost_nonneg _ _ _)) h₃
    (h₂.trans (cap_mono hr (by decide : 111 ≤ 112)))
  exact (cap_add hr (hx.trans (cap_mono hr (by decide : 111 ≤ 113))) h₄).trans
    (cap_mono hr (by decide : 114 ≤ 120))

theorem denom_bound (hr : 0 ≤ r) {D : ℕ}
    (hm : (m:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp ((r+2)^109)) :
    (((m*D)^2 : ℕ):ℝ) ≤ exp ((r+2)^120) := by
  push_cast
  rw [pow_two]
  have ht := cap_mul hr (Nat.cast_nonneg D) (hm.trans
    (cap_small hr (by decide : 1 ≤ 109))) hD
  exact (cap_mul hr (by positivity) ht ht).trans (cap_mono hr (by decide : 111 ≤ 120))

end Chowla.Subdirect
end
end

-- Chowla.PeriodicTwists.Moments
/-! # Positive initial segments of powers of the mark

The zero-shift system of congruences always contains zero. Including it
first, then subtracting it for each tuple, pays for the unit error in
the congruence count. No relation between the length of the interval
and the product of the prime band endpoints is needed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → Finset ℕ} {P U H N : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem event_positive (h : Data A P U H N)
    (w : Tuple (rows κ A)) (n : ℕ) :
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) (fun _ => 0) (1+t) ≤
      ((n:ℝ)+1)*cost ∅ (primes w) := by
  have hsol (x : ℤ) (_ : ∀ k, (row ((flatten κ A).symm w) k:ℤ) ∣ x+(0:ℤ)) :
      (rad (primes (flatten κ A ((flatten κ A).symm w))):ℝ)⁻¹ ≤ cost ∅ (primes w) := by
    rw [Equiv.apply_symm_apply]
    exact cost_bound _ _ fun p hp => ((h.matrix κ).mem _ hp).1
  have hu := h.event_upper ((flatten κ A).symm w) (fun _ => 0) 0 (n+1)
    (cost_nonneg ∅ (primes w)) hsol
  rw [sum_range_succ'] at hu
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at hu
  have h0 : event (row ((flatten κ A).symm w)) (fun _ => 0) 0 = 1 :=
    event_yes (fun _ => dvd_zero _)
  rw [h0,add_comm (1:ℝ)] at hu
  simpa only [add_comm (1:ℤ)] using (le_of_add_le_add_right hu)

theorem moment_positive (h : Data A P U H N) (n : ℕ) :
    moment A (fun _ : κ => 0) 1 n ≤
      ((n:ℝ)+1)*(H*(U+Fintype.card (κ × ι)))^Fintype.card (κ × ι) := by
  have hm := h.matrix κ
  have hh := zero_le_one.trans h.hpos
  have hu := h.upos
  have he : raw A (fun _ : κ => 0) 1 n ≤ ((n:ℝ)+1) *
      (U+Fintype.card (κ × ι))^Fintype.card (κ × ι) := by
    refine (sum_le_sum (s := univ) (fun w _ => event_positive (κ := κ) h w n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [card_empty,Nat.cast_zero,add_zero] using
      sum_cost ∅ (rows κ A) h.upos hm.massLe
  rw [moment_eq]
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hm.combined_pos.le)).trans
  refine (mul_le_mul_of_nonneg_right hm.combined_inv_le (by positivity :
    0 ≤ ((n:ℝ)+1)*(U+Fintype.card (κ × ι))^Fintype.card (κ × ι))).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem second_segment (h : Data A P U H N) (n : ℕ) :
    ∑ m ∈ Icc 1 n, ρ A (m:ℤ)^2 ≤
      ((n:ℝ)+1)*((H*(U+2*Fintype.card ι))^Fintype.card ι)^2 := by
  have hu := moment_positive (κ := Fin 2) h n
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [moment,add_zero,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [← pow_mul, Nat.mul_comm _ 2]
  simpa only [Nat.cast_add,Nat.cast_one] using hu

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Second
/-! # Second moments for the Mellin windows -/

noncomputable section

noncomputable section
open Finset

namespace Chowla.PeriodicTwists
open MarkedArithmetic Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Finset ℕ} {P H N c X U : ℝ}

theorem second_window (h : Data A P 2 H N) (hX : 1 ≤ X) (hc : 0 ≤ c) (hc8 : c ≤ 8)
    (hU : 3*(H*(2+2*Fintype.card ι))^Fintype.card ι ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊c*X⌋₊, ρ A (n:ℤ)^2 ≤ X*U^2 := by
  have hx := zero_lt_one.trans_le hX
  have hh := zero_lt_one.trans_le h.hpos
  have h1 : 1 ≤ ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : (⌊c*X⌋₊:ℝ)+1 ≤ 9*X := by
    linarith [Nat.floor_le (mul_nonneg hc hx.le), mul_le_mul_of_nonneg_right hc8 hx.le]
  have hs : Icc ⌈X / 4⌉₊ ⌊c*X⌋₊ ⊆ Icc 1 ⌊c*X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨h1.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (second_segment h _).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU 2) hx.le)
  apply le_of_eq
  ring

variable {S T : Finset ℕ} {Y Z : ℝ} {j : ℕ}

theorem second_nu (hS : BandBounds S P Y H) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*(j:ℝ)))^j ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊4*X⌋₊, Band.ν S j n ^ 2 ≤ X*U^2 := by
  have hu := second_window (hS.repeat j) hX (c := 4) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_fin] using hU)
  simpa only [ρ_repeat] using hu

theorem second_joint (hS : BandBounds S P Y H) (hT : BandBounds T P Z H)
    (hd : Disjoint S T) (hYZ : Y ≤ Z) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊8*X⌋₊, (Band.ν S j n * Band.mark T n)^2 ≤ X*U^2 := by
  have hu := second_window (hS.pair hT hYZ j 1) hX (c := 8) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hU)
  simpa only [ρ_joint hS.prime hT.prime hd] using hu

end Chowla.PeriodicTwists
end
end

-- Chowla.MarkedArithmetic.Cube
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators
variable {s D M : ℕ} [NeZero D]

lemma conj_real (j : ℕ) (x : ℝ) : conjugationPower j x = (x:ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower,ih]

lemma gowers_real (s : ℕ) (f : ZMod D → ℝ) :
    gowersNorm (s+1) (fun x => (f x:ℂ)) ^ (2^(s+1)) =
      𝔼 h : Fin (s+1) → ZMod D, 𝔼 x, ∏ ω : Vertex (s+1), f (x + cubeShift h ω) := by
  rw [gowersNorm_pow,← mixedGowersMoment_const,mixedGowersMoment_eq_expect_cube]
  simp only [mixedCubeProduct,conj_real,← Complex.ofReal_prod,expect_re,Complex.ofReal_re]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ}

def v (A : ι → Finset ℕ) (a : ℤ) (x : ℤ) : ℂ := centered A (a+x)

def pad (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) (x : ZMod D) : ℝ :=
  if x.val < M then centered A (a+x.val) else 0

lemma padded_v (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) :
    Direct.padded D M (v A a) = (fun x : ZMod D => (pad A M a x:ℂ)) := by
  funext x
  unfold Direct.padded pad v
  split <;> simp

def cubeCost (s K n : ℕ) (U H N L d : ℝ) :=
  2^(2^s) * budget (2^s) K n U H N L d

omit [Fintype ι] [DecidableEq ι] in
lemma Data.cube_nonneg (h : Data A P U H N) (s K n : ℕ) (hL : 0 ≤ L)
    {d : ℝ} (hd : 0 ≤ d) : 0 ≤ cubeCost s K n U H N L d :=
  mul_nonneg (by positivity) (h.budget_nonneg _ _ _ hL hd)

omit [NeZero D] in
lemma val_diff (x y : ZMod D) (M : ℕ) (hx : x.val < M) (hy : y.val < M)
    (hM : (M:ℝ) ≤ Real.exp L) :
    (((x.val:ℤ)-y.val).natAbs:ℝ) ≤ Real.exp L :=
  le_trans (Nat.cast_le.mpr (show ((x.val:ℤ)-y.val).natAbs ≤ M by omega)) hM

lemma Data.cube_sum (h : Data A P U H N) {K : ℕ} (hK : 2^s*Fintype.card ι ≤ K) (hL : 0 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) (g : Fin s → ZMod D) (x : ZMod D) :
    (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) ≤
      cubeCost s K n U H N L P⁻¹ + collisions g * cubeCost s K n U H N L 1 := by
  have h0 := h.cube_nonneg s K n hL zero_le_one
  have h1 := h.cube_nonneg s K n hL (inv_nonneg.mpr (zero_le_one.trans h.ppos))
  have h2 := mul_nonneg (collisions_nonneg g) h0
  by_cases hall : ∀ ω : Vertex s, (x + cubeShift g ω).val < M
  · let z (ω : Vertex s) : ℤ := (x + cubeShift g ω).val
    have he : (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) =
        centeredSum A z a n := by simp only [pad,hall,↓reduceIte,centeredSum,z]
    rw [he]
    apply (le_abs_self _).trans
    have hK' : Fintype.card (Vertex s × ι) ≤ K := by simpa using hK
    by_cases hi : Function.Injective (cubeShift g)
    · have hz : Function.Injective z := by
        intro i j hij
        apply hi
        apply add_left_cancel (a:=x)
        exact ZMod.val_injective _ (Int.ofNat_inj.mp hij)
      have hu := h.centered_distinct (card_vertex s).le hK' hL z hz
        (fun i j => val_diff _ _ M (hall i) (hall j) hM) a n
      rw [card_vertex] at hu
      exact hu.trans (le_add_of_nonneg_right h2)
    · have hu := h.centered_upper (R:=2^s) hK' hL z a n
      rw [card_vertex] at hu
      exact hu.trans ((le_mul_of_one_le_left h0 (collision_one hi)).trans
        (le_add_of_nonneg_left h1))
  · push Not at hall
    obtain ⟨ω,hω⟩ := hall
    have he (t : ℕ) : (∏ i : Vertex s, pad A M (a+t) (x + cubeShift g i)) = 0 :=
      prod_eq_zero (mem_univ ω) (ite_eq_right (not_lt.mpr hω))
    simp only [he,sum_const_zero]
    exact add_nonneg h1 h2

/-- Expected power on a cyclic group. The exceptional term costs at most
the number of ordered vertex pairs divided by the group size. -/
def powerCost (s K n D : ℕ) (P U H N L : ℝ) :=
  cubeCost s K n U H N L P⁻¹ +
    ((2:ℝ)^s * (2^s * (D:ℝ)⁻¹)) * cubeCost s K n U H N L 1

theorem Data.gowers_sum (h : Data A P U H N) {K : ℕ}
    (hK : 2^(s+1)*Fintype.card ι ≤ K) (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L)
    (a : ℤ) (n D : ℕ) [NeZero D] :
    (∑ t ∈ range n, gowersNorm (s+1) (Direct.padded D M (v A (a+t))) ^ (2^(s+1))) ≤
      powerCost (s+1) K n D P U H N L := by
  simp only [padded_v,gowers_real,← expect_sum_comm]
  let F (g : Fin (s+1) → ZMod D) := cubeCost (s+1) K n U H N L P⁻¹ +
    collisions g * cubeCost (s+1) K n U H N L 1
  apply le_trans (b:=𝔼 g : Fin (s+1) → ZMod D, F g)
  · apply expect_le_expect
    intro g _
    apply expect_le univ_nonempty
    intro x _
    exact h.cube_sum hK hL hM a n g x
  · unfold F powerCost
    rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (expect_collisions _ _) (h.cube_nonneg _ _ _ hL zero_le_one))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Sliding
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

/-- Local moment on one translated test interval. -/
def power (M k : ℕ) (v : ℤ → ℂ) : ℝ :=
  𝔼 x ∈ Ico 0 (M:ℤ), ‖v x‖^k

def corr (M : ℕ) (v f : ℤ → ℂ) : ℝ :=
  ‖finiteCorrelation (Ico 0 (M:ℤ)) v f‖

lemma corr_le {M : ℕ} [NeZero M] (v f : ℤ → ℂ)
    (hf : ∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    corr M v f ≤ θ * power M 2 v + θ⁻¹ := by
  have hs : (Ico 0 (M:ℤ)).Nonempty :=
    ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  unfold corr power finiteCorrelation
  rw [mul_expect,← expect_const hs θ⁻¹,← expect_add_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  apply expect_le_expect
  intro x hx
  rw [norm_mul,norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hf x hx)).trans ?_
  apply le_of_mul_le_mul_left _ hθ
  rw [mul_add,mul_inv_cancel₀ hθ.ne']
  nlinarith only [sq_nonneg (θ*‖v x‖-1/2)]

lemma scalar_markov {x b y z θ t r w : ℝ} (k : ℕ)
    (hb : 0 ≤ b) (ht : 0 < t) (hr : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hθ : 0 < θ) (h : x ≤ θ*w+θ⁻¹)
    (hdet : y ≤ t → b ≤ x → r ≤ z) :
    x ≤ b + θ*w + θ⁻¹ * (t⁻¹*y + (r^k)⁻¹*z^k) := by
  have ht' : 0 ≤ t⁻¹*y := by positivity
  have hr' : 0 ≤ (r^k)⁻¹*z^k := by positivity
  by_cases hbx : x ≤ b
  · exact hbx.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hone : 1 ≤ t⁻¹*y + (r^k)⁻¹*z^k := by
    by_cases hyt : y ≤ t
    · apply le_add_of_nonneg_of_le ht'
      rw [le_inv_mul_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ hr.le (hdet hyt (not_le.mp hbx).le) _
    · apply le_add_of_le_of_nonneg _ hr'
      rw [le_inv_mul_iff₀ ht,mul_one]
      exact (not_le.mp hyt).le
  exact h.trans (add_le_add (le_add_of_nonneg_left hb)
    (le_mul_of_one_le_right (by positivity) hone))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ} {M D s K n k : ℕ}

lemma power_nonneg (M k : ℕ) (f : ℤ → ℂ) : 0 ≤ power M k f :=
  expect_nonneg (fun _ _ => by positivity)

def inputCost (i n k : ℕ) (U H N : ℝ) :=
  budget k (k*i) n U H N 0 1 + n

lemma Data.power_sum (h : Data A P U H N) (M : ℕ) [NeZero M]
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, power M k (v A (a+t))) ≤ inputCost (Fintype.card ι) n k U H N := by
  unfold power
  rw [← expect_sum_comm]
  apply expect_le ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  intro x hx
  simp only [v,Complex.norm_real,Real.norm_eq_abs,add_right_comm a _ x]
  exact h.centered_pow k n (a+x)

/-- Detector implication required at one sliding interval. -/
def Detected (s D M k : ℕ) [NeZero D] (b t r : ℝ) (w f : ℤ → ℂ) : Prop :=
  (∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) ∧
    (power M k w ≤ t → b ≤ corr M w f → r ≤ gowersNorm (s+1) (Direct.padded D M w))

def slideCost (s K i n D k : ℕ) (P U H N L b t r θ : ℝ) : ℝ :=
  n*b + θ*inputCost i n 2 U H N +
    θ⁻¹ * (t⁻¹*inputCost i n k U H N +
      (r^(2^(s+1)))⁻¹ * powerCost (s+1) K n D P U H N L)

variable [NeZero D] [NeZero M] {b t r θ : ℝ}

theorem Data.sliding (h : Data A P U H N) (hK : 2^(s+1)*Fintype.card ι ≤ K)
    (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L) (hb : 0 ≤ b) (ht : 0 < t)
    (hr : 0 < r) (hθ : 0 < θ) (a : ℤ) (f : ℕ → ℤ → ℂ)
    (hf : ∀ j ∈ range n, Detected s D M k b t r (v A (a+j)) (f j)) :
    (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤
      slideCost s K (Fintype.card ι) n D k P U H N L b t r θ := by
  have hv (j : ℕ) (hj : j ∈ range n) := scalar_markov (2^(s+1)) hb ht hr
    (power_nonneg M k (v A (a+j))) (gowersNorm_nonneg s (Direct.padded D M (v A (a+j))))
    (power_nonneg M 2 (v A (a+j))) hθ (corr_le _ _ (hf j hj).1 hθ) (hf j hj).2
  apply (sum_le_sum hv).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.power_sum M 2 n a) hθ.le))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h.power_sum M k n a) (by positivity))
        (mul_le_mul_of_nonneg_left (h.gowers_sum hK hL hM a n D) (by positivity)))
      (by positivity))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Detector
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

def Allowed (d c M : ℕ) (p B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ u : ℤ → ℂ, Direct.CyclicWitness d c p u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
  ∃ q : ℕ, ∃ _h : NeZero q, ∃ w : ZMod q → ℂ,
    (∀ j, ‖w j‖ ≤ 1) ∧ (∑ j, ‖w j‖) ≤ Real.exp B ∧
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      f = fun x => u x * finiteIndicator (Ico (a:ℤ) (b:ℤ)) x * w (x:ZMod q)

lemma detector (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p B : ℝ, 0 ≤ p →
      ∀ D M : ℕ, ∀ [NeZero D] [NeZero M], 2*M ≤ D →
      ∀ A ε : ℝ, 1 ≤ A → 0 ≤ ε → ∀ k : ℕ,
      ∀ v f : ℤ → ℂ, Allowed d c M p B f →
      Detected d D M (2^(d+1)+k) (A * Real.exp (-p) + ε^(2^(d+1)))
        (ε^(2^(d+1)) * A^k) ((M:ℝ)/D*(A * Real.exp (-((p+C)^C+B))-2*ε)) v f := by
  obtain ⟨C,hC,hdet⟩ := Direct.exists_weighted_cyclic_transfer d hd c
  refine ⟨C,hC,?_⟩
  intro p B hp D M _ _ hMD A ε hA hε k v f hf
  obtain ⟨u,hu,hu',q,hq,w,hw,hw',a,b,hab,hb,rfl⟩ := hf
  refine ⟨?_,hdet p hp u hu hu' q w B hw hw' D M a b hMD hab hb v A ε k hA hε⟩
  intro x _
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hu' x))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Direct
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real
open scoped BigOperators

/-- All quantitative assumptions in one finite, readily checked predicate.
The truncation cap is exp(p/2); the higher moment index k may grow. -/
structure Feasible (d C i K M D n k : ℕ) (p B P U H N L : ℝ) : Prop where
  dimension : 2^(d+1)*i ≤ K
  length : 2*M ≤ D
  width : 0 ≤ L
  span : (M:ℝ) ≤ exp L
  sizes : Scales M D (2^(d+1)) k p ((p+C)^C+B)
  second : inputCost i n 2 U H N ≤ n*exp (p/16)
  high : inputCost i n (2^(d+1)+k) U H N ≤ n*exp (p*k/8)
  cube : powerCost (d+1) K n D P U H N L ≤ n*exp (-4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N : ℝ}

theorem Data.direct (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L Hf a f hf
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le D M Hf.length _ (exp (-q)) hA (exp_pos _).le k
      (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Range
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- Small arithmetic parameters at r = log log log X. The location of the
averaging interval is unrestricted. Its integer length is n. -/
structure Range (i n : ℕ) (P U H N L r : ℝ) : Prop where
  large : 100 ≤ r
  slots : (i:ℝ) ≤ 2*r
  pmin : 1 ≤ P
  pmax : P ≤ exp (exp (4*r))
  umin : 0 ≤ U
  umax : U ≤ 2
  hmin : 1 ≤ H
  hmax : H ≤ exp (6*r)
  nmin : 1 ≤ N
  nmax : N ≤ exp (exp (4*r))
  lmin : 0 ≤ L
  lmax : L ≤ exp (4*r)
  wide : exp (exp (7*r)) ≤ n

variable {r U H L N P p : ℝ} {i T n : ℕ}

lemma exp_twice (hr : 100 ≤ r) : 2*r ≤ exp r := by
  have h := add_one_le_exp (r/2)
  have h0 : 0 < r := by linarith
  have hh := mul_le_mul h h (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at hh
  nlinarith only [hh,hr]

lemma perSlot_bound (hr : 100 ≤ r) (hT : (T:ℝ) ≤ exp r) (hi : (i:ℝ) ≤ 2*r)
    (hu : U ≤ 2) (hh0 : 0 ≤ H) (hh : H ≤ exp (6*r))
    (hl : L ≤ exp (4*r)) :
    perSlot T i U H L ≤ exp (14*r) := by
  have hpos : 0 < r := by linarith
  have ht := mul_le_mul hT (hi.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  rw [← exp_add] at ht
  have h1 : (↑(T*i:ℕ):ℝ) ≤ exp (6*r) := by
    rw [Nat.cast_mul]
    exact ht.trans (exp_le_exp.mpr (by linarith only [hpos]))
  have h2 : (T:ℝ)^2 * L ≤ exp (6*r) := by
    rw [show 6*r=r+r+4*r by ring,exp_add,exp_add]
    apply le_trans (b := T^2*exp (4*r)) (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hT) (by positivity)
  have h3 := one_le_exp_iff.mpr (show 0 ≤ 6*r by positivity)
  have h4 : 6 ≤ exp (2*r) := by linarith only [add_one_le_exp (2*r),hr]
  have h5 : 1+U+(↑(T*i:ℕ):ℝ)+(T:ℝ)^2*(2*L) ≤ exp (8*r) := by
    rw [show 8*r=2*r+6*r by ring,exp_add]
    linarith only [h1,h2,h3,hu,mul_le_mul_of_nonneg_right h4 (exp_pos (6*r)).le]
  unfold perSlot
  rw [show 14*r=6*r+8*r by ring,exp_add]
  exact (mul_le_mul_of_nonneg_left h5 hh0).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

lemma Range.rounding (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r) :
    P * (H*N)^(T*i) ≤ n := by
  have hr := w.large
  have hpos : 0 < r := by linarith
  have h4 : 6*r ≤ exp (4*r) := by
    have he := exp_twice (show 100 ≤ 4*r by linarith)
    linarith only [he,hpos]
  have hn := zero_le_one.trans w.nmin
  have hh := zero_le_one.trans w.hmin
  have h5 := mul_le_mul (w.hmax.trans (exp_le_exp.mpr h4)) w.nmax hn (exp_pos _).le
  rw [← exp_add] at h5
  have h6 := mul_le_mul hT (w.slots.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  have h7 : exp (4*r) ≤ exp (6*r) := exp_le_exp.mpr (by linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (exp_pos (4*r)).le
  rw [← exp_add,← exp_add, show r+r+4*r=6*r by ring] at h8
  have h9 : 3 ≤ exp r := by linarith only [add_one_le_exp r,hr]
  have hw := mul_le_mul_of_nonneg_right h9 (exp_pos (6*r)).le
  rw [← exp_add,show r+6*r=7*r by ring] at hw
  apply le_trans _ w.wide
  apply (mul_le_mul w.pmax (pow_le_pow_left₀ (by positivity) h5 (T*i))
    (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_mul]
  linarith only [h7,h8,hw]

lemma Range.envelope (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    (hp : 64 ≤ p) (hi : 1792*r*i ≤ p) :
    Envelope T i n P U H N L p := by
  refine ⟨w.pmin,w.umin,w.hmin,w.nmin,w.lmin,w.rounding hT,?_,hp⟩
  have h := perSlot_bound w.large hT w.slots w.umax (zero_le_one.trans w.hmin) w.hmax w.lmax
  have hr0 : 0 ≤ perSlot T i U H L := by
    have := zero_le_one.trans w.hmin
    have := w.umin
    have := w.lmin
    unfold perSlot
    positivity
  apply (pow_le_pow_left₀ hr0 h _).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hi]

/-- The dependence on the number i of slots is linear in the exponent. -/
lemma Range.budget_le (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    {d : ℝ} (hd : P⁻¹ ≤ d) :
    budget T (T*i) n U H N L d ≤
      2*n*d*exp (14*r*((i:ℝ)+1)*T) := by
  let p := 1792*r*((i:ℝ)+1)
  have hp : 64 ≤ p := by
    unfold p
    linarith only [w.large,mul_nonneg (show 0 ≤ r by linarith only [w.large])
      (Nat.cast_nonneg i)]
  have h' := w.envelope hT hp (by unfold p; linarith only [w.large])
  rw [show 14*r*((i:ℝ)+1)=p/128 by unfold p; ring]
  exact h'.raw le_rfl w.lmin le_rfl hd

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : ι → Finset ℕ}

theorem Range.shifted (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L) (a : ℤ) :
    |moment A z a n - n| ≤
      2*n*P⁻¹*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  exact (h.moment_distinct le_rfl (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z hz hz' a n).trans
    (w.budget_le hκ le_rfl)

theorem Range.repeated (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (a : ℤ) :
    moment A z a n ≤
      2*n*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  have he := w.budget_le hκ (inv_le_one_of_one_le₀ w.pmin)
  rw [mul_one] at he
  exact (h.moment_upper (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z a n).trans he

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Tests
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- The window detector only needs a low power of log log X as its log budget.
In particular p can be any sufficiently large fixed power of r. -/
structure Tests (R C : ℕ) (p B r : ℝ) : Prop where
  large : 100 ≤ r
  exponent : 2 ≤ C
  vertices : 1 ≤ R
  logBound : 4096*r^2 ≤ p
  maxLog : p+C ≤ exp (r/(16*C))
  maxPeriod : B ≤ exp (r/16)
  period : 0 ≤ B
  size : (R:ℝ) ≤ exp (r/16)

variable {R C : ℕ} {p B r : ℝ}

def highOrder (R C : ℕ) (p B : ℝ) := ⌈4*(R:ℝ)*((p+C)^C+B)⌉₊

lemma Tests.p_lower (h : Tests R C p B r) : 64 ≤ p := by
  nlinarith only [h.large,h.logBound]

lemma Tests.loss (h : Tests R C p B r) :
    (p+C)^C+B ≤ 2 * exp (r/16) := by
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by have := h.exponent; omega)
  have hp : 0 ≤ p+C := by linarith only [h.p_lower,hc]
  have he := pow_le_pow_left₀ hp h.maxLog C
  rw [← exp_nat_mul,show (C:ℝ)*(r/(16*C))=r/16 by field_simp] at he
  linarith only [he,h.maxPeriod]

lemma Tests.power (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ 10*exp (r/8) := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have := h.period
  have he := mul_le_mul h.size h.loss (by positivity) (exp_pos _).le
  rw [show r/8 = r/16+r/16 by ring,exp_add]
  linarith only [he]

lemma ten_mul (hr : 100 ≤ r) : 10*exp (r/8) * r ≤ exp r := by
  have h0 : 0 ≤ r := by linarith
  have he := add_one_le_exp (7*r/16)
  have h1 := mul_self_le_mul_self (by positivity) he
  rw [← exp_add,show 7*r/16+7*r/16=7*r/8 by ring] at h1
  have h2 : 10*r ≤ exp (7*r/8) := by nlinarith only [hr,h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (r/8)).le
  rw [← exp_add,show 7*r/8+r/8 = r by ring] at h3
  linarith only [h3]

lemma Tests.power_bound (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ exp r/r := by
  rw [le_div_iff₀ (by linarith only [h.large])]
  exact (mul_le_mul_of_nonneg_right h.power (show 0 ≤ r by linarith only [h.large])).trans
    (ten_mul h.large)

lemma Tests.slots (h : Tests R C p B r) :
    (↑(R+highOrder R C p B:ℕ):ℝ) ≤ exp r := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have h0 := h.period
  have hpos : 0 ≤ 4*(R:ℝ)*((p+C)^C+B) := by positivity
  have he := Nat.ceil_lt_add_one hpos
  have h1 : (R:ℝ) ≤ exp (r/8) := h.size.trans
    (exp_le_exp.mpr (by linarith only [h.large]))
  have h2 := ten_mul h.large
  have h3 := mul_le_mul_of_nonneg_right h.large (exp_pos (r/8)).le
  unfold highOrder
  rw [Nat.cast_add]
  linarith only [h1,h2,h3,he,h.power,add_one_le_exp (r/8),h.large]

lemma Tests.high (h : Tests R C p B r) :
    4*(R:ℝ)*((p+C)^C+B) ≤ p * (highOrder R C p B:ℝ) := by
  apply (Nat.le_ceil _).trans
  exact le_mul_of_one_le_left (by positivity) (by linarith only [h.p_lower])

variable {i n : ℕ} {P U H N L : ℝ}

lemma Range.test_envelope (w : Range i n P U H N L r) (h : Tests R C p B r) :
    Envelope (R+highOrder R C p B) i n P U H N L p := by
  apply w.envelope h.slots h.p_lower
  have hr : 0 ≤ r := by linarith only [w.large]
  linarith only [h.logBound,mul_le_mul_of_nonneg_left w.slots hr,sq_nonneg r]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Powers
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter

lemma tests_pow (W C k : ℕ) (hW : 1 ≤ W) (hC : 2 ≤ C) (hk : 3 ≤ k) :
    ∀ᶠ r : ℝ in atTop, Tests W C (r^k) (r^k) r := by
  have hC0 : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0 < (16*(C:ℝ))⁻¹ := by positivity
  have he := tendsto_exp_mul_div_rpow_atTop (k:ℝ) _ hb
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (C:ℝ),
    eventually_ge_atTop (16*(W:ℝ)),he.eventually_ge_atTop 2] with r hr hrC hrW hlim
  have hr0 : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hk' : r ≤ r^k := le_self_pow₀ hr0 (by omega)
  have h₁ : 2*r^k ≤ exp (r/(16*C)) := by
    change 2 ≤ exp ((16*(C:ℝ))⁻¹ * r) / r ^ (k:ℝ) at hlim
    rw [rpow_natCast,mul_comm,← div_eq_mul_inv] at hlim
    exact (le_div_iff₀ (by positivity)).mp hlim
  have h₂ : r^k ≤ exp (r/(16*C)) := by linarith only [h₁,hk',hr']
  refine ⟨by linarith,hC,hW,?_,by linarith only [h₁,hk',hrC],?_,by positivity,?_⟩
  · apply le_trans _ (pow_le_pow_right₀ hr0 hk)
    rw [pow_succ]
    exact (by linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r)])
  · apply h₂.trans
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hr'.le (by norm_num) (by linarith only [hC'])
  · linarith only [hrW,add_one_le_exp (r/16)]

lemma Tests.zero_period {W C : ℕ} {p B r : ℝ} (h : Tests W C p B r) : Tests W C p 0 r :=
  { h with period := le_rfl, maxPeriod := (exp_pos _).le }

/-- The detector saving dominates each fixed negative power of R=exp r. -/
lemma exp_saving (r : ℝ) (hr : 100 ≤ r) :
    5*exp (-(r^3)/16) ≤ 1/(exp r)^2 /8 := by
  have h₁ : 40 ≤ exp r := by linarith only [add_one_le_exp r,hr]
  have h₂ : 3*r ≤ r^3/16 := by
    have hpos : 0 < r := by linarith
    have he : 48 ≤ r^2 := by nlinarith only [hr]
    linarith only [mul_le_mul_of_nonneg_right he hpos.le]
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  calc
    _ = 40 * exp (-r^3/16+2*r) := by
      rw [exp_add,two_mul,exp_add]
      ring
    _ ≤ exp r * exp (-r^3/16+2*r) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; linarith only [h₂]

end Chowla.MarkedArithmetic
end
end

-- Chowla.AdaptiveStep.Refilter
/-! # Refiltration of one biased vertical test -/

noncomputable section

open OAI.Erdos3

namespace Chowla.AdaptiveStep

universe u

theorem refilter (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C :=
  refilter_of_inputs
    (exists_lattice_normalized_niltest_factorization (s+1) (Nat.succ_pos s))
    RationalFilteredNilmanifold.exists_controlled_refiltration_model

end Chowla.AdaptiveStep
end

-- Chowla.StepDrop.Native
/-! # A biased polynomial orbit factors through a rational subgroup

The middle polynomial has all logarithmic coefficients in a rational
Lie subalgebra of controlled height. No element of its realification
that is central in the ambient group can act on the observable with
a nontrivial scalar multiplier.

The proof descends the degree after freezing the two outer factors.
At each descent the new observable is a pullback identity on the whole
intermediate group. The return uses a filtered rational linear section
for both outer factors and solves the group identity for the middle.
Consequently the induction depth is independent of the dimension.
-/

noncomputable section

namespace Chowla.StepDrop

universe u

theorem criterion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C :=
  criterion_of_inputs Chowla.Vertical.top_frequency Chowla.AdaptiveStep.refilter s

end Chowla.StepDrop
end

-- Chowla.Horizontal.Component
/-! # Freezing and descending a single time cell and residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum Real

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A a : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {D : RationalFilteredNilmanifold L s d} {p q : ℝ}
  {hc : Subdirect.Horizontal χ}

/-- All image and complexity hypotheses hold on the same quotient
for the entire family of orbits. -/
structure Common (D : RationalFilteredNilmanifold L s d) (p : ℝ)
    (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e) : Prop where
  dim : e < d
  lattice : E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel hc).incl)
  geometry : E.GeometryComplexityLE (kernelCost p)
  height : ∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ 4*(p+1)+1

variable {E : RationalFilteredNilmanifold (kernel hc) s e}

theorem Common.comap (h : Common D p hc E) (r : ℕ) :
    (slowModel E r).lattice ≤ D.lattice.comap (mapOfSteps
      (hL := (slowModel E r).filtration.lowerCentralSeries_eq_bot) (kernel hc).incl) := by
  intro x hx
  exact h.lattice (slowModel_lattice E r hx)

theorem period_bound (hD : D.GeometryComplexityLE p)
    (hk : (k:ℝ) ≤ exp (p+1)) (hm : (m:ℝ) ≤ exp p) :
    ((D.grid*k*m:ℕ):ℝ) ≤ exp (3*(p+1)) := by
  push_cast
  apply (mul_le_mul (mul_le_mul hD.2.1 hk (Nat.cast_nonneg _) (exp_pos _).le)
    hm (Nat.cast_nonneg _) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

theorem component (hE : Common D p hc E) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (hU : χ U = 1) (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (hk : 0 < k)
    (hm : 0 < m) (hM : ((D.grid*k*m:ℕ):ℝ) ≤ exp (3*(p+1)))
    (R : ℕ → ℤ) {P : Polynomial ℝ} (hP : P.natDegree ≤ s+A)
    (he : ∀ n : ℕ, P.eval (n:ℝ) =
      Subdirect.realForm χ (atN T.orbit n).coord - rightEval A R n / m)
    (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ exp p)
    (i : ℕ × ℕ) :
    ∃ S : (slowModel E (s*(s+A+1))).Niltest wt,
      S.ComplexityLE q ∧ S.normBound = T.normBound ∧
      ∀ n ∈ Ico u (u+h), bucket u h (parts (s+A) p) n = i.1 →
        n % (D.grid*k*m) = i.2 → ‖T.eval (fun _ => n) - S.eval (fun _ => n)‖ ≤ err p := by
  obtain ⟨c,hc',hfreeze⟩ := freeze hP (exp_pos p).le hv (exp_pos _) (parts_bound (s+A) p) i.1
  obtain ⟨b,hb,v,hv'⟩ := class_orbit hc E hU hg hk T.orbit R hm he i.2
  let r := s*(s+A+1)
  let g := line D.filtration U (c+b)
  have hb' : |b| ≤ exp (3*(p+1)) := hb.trans hM
  obtain ⟨S,hS,hn,he'⟩ := pull_test (kernel hc).incl hp (hE.comap r)
    (slowModel_geometry E r hE.geometry) hE.dim.le hE.height hL T hT g
    (shift_bound hp hu hc' hb') v
  refine ⟨S,hS.mono (cost_lower hp hq).1,hn,fun n hmem hi hres => ?_⟩
  let z := inclusion D.filtration hc (slowModel E r).filtration (atN v n)
  rw [he']
  change ‖T.observable (QuotientGroup.mk (atN T.orbit n)) -
    T.observable (QuotientGroup.mk (g*z))‖ ≤ _
  rw [hv' n hres]
  refine (line_observable hp hT hu (P.eval (n:ℝ)+b) (c+b) z).trans ?_
  rw [add_sub_add_right_eq_sub,← err_eq]
  exact mul_le_mul_of_nonneg_left (hfreeze n hmem hi) (exp_pos _).le

end Chowla.Horizontal
end
