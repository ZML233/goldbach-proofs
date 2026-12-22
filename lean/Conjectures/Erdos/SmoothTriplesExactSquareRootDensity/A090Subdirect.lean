import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A010MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A032Horizontal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A071PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Subdirect.Quotient
/-! # A two-step quotient with an integral alternating form

The section, determinant clearing and factor of two use logarithmic
coordinates. In the group law the central cross term is exactly the
integral alternating form.
-/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 ArrayChowla.PrimeTwist.Spectrum

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

def array (ij : Fin F.k × Fin F.k) : ℚ := F.coeff ij.1 ij.2

def den : ℕ := arrayDenominator F.array

theorem den_pos : 0 < F.den := arrayDenominator_pos _

def entry (i j : Fin F.k) : ℤ := clearedArray F.array (i,j)

theorem entry_cast (i j : Fin F.k) :
    (F.entry i j : ℚ) = (F.den : ℚ) * F.coeff i j :=
  clearedArray_cast F.array (i,j)

def bracket : ArrayChowla.PrimeTwist.Spectrum.Bracket (Fin F.k) where
  M := F.entry
  skew := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, F.entry_cast, F.entry_cast, F.coeff_skew i j, mul_neg]
  nonzero := by
    obtain ⟨i,j,h⟩ := F.coeff_nonzero
    refine ⟨i,j,?_⟩
    have h₀ : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
    intro he
    exact mul_ne_zero h₀ h ((F.entry_cast i j).symm.trans (by rw [he,Int.cast_zero]))

def scalar : L →ₗ[ℚ] ℚ := (2 * (F.den : ℚ)) • F.vertical

def quotient : L →ₗ[ℚ] (Fin F.k → ℚ) × ℚ := F.horizontal.prod F.scalar

theorem scalar_apply (x : L) : F.scalar x = 2 * (F.den : ℚ) * F.vertical x := rfl

theorem scalar_bracket (x y : L) :
    F.scalar ⁅x,y⁆ =
      2 * ∑ j, (∑ i, (F.bracket.M i j : ℚ) * F.horizontal x i) * F.horizontal y j := by
  rw [F.scalar_apply, F.coeff_formula]
  simp only [bracket, F.entry_cast, mul_assoc, ← Finset.mul_sum]

theorem scalar_layer {x : L} (hx : x ∈ layer L 2) : F.scalar x = 0 := by
  rw [F.scalar_apply, F.vertical_on_layer hx, mul_zero]

theorem quotient_kills_third : (layer L 2).toSubmodule ≤ LinearMap.ker F.quotient := by
  intro x hx
  have hu := antitone_lowerCentralSeries ℚ L L (by decide : 1 ≤ 2) hx
  have hh : F.horizontal x = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact hu
  exact Prod.ext hh (F.scalar_layer hx)

theorem quotient_surjective : Function.Surjective F.quotient := by
  rintro ⟨x,t⟩
  let z := F.b F.central
  have hz : F.horizontal z = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact F.vertical_mem
  have hd : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  let r : ℚ := t / (2 * F.den)
  refine ⟨F.lift x + r • z, Prod.ext ?_ ?_⟩
  · change F.horizontal (F.lift x + r • z) = x
    rw [map_add, F.horizontal_lift, map_smul, hz, smul_zero, add_zero]
  · change F.scalar (F.lift x + r • z) = t
    rw [F.scalar_apply, map_add, F.vertical_lift, map_smul, zero_add, smul_eq_mul]
    unfold z r
    rw [F.vertical_self, mul_one, mul_div_cancel₀ _ (by positivity : (2:ℚ) * F.den ≠ 0)]

end Frame
end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Projection
/-! # Log-height of the two-step projection -/

noncomputable section

noncomputable section

open scoped Classical
open Module OAI.Erdos3 Real

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

lemma array_budget {k T : ℕ} (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ exp ((p+2)^99)) :
    ((T ^ Fintype.card (Fin k × Fin k) : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hT (k*k)).trans
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_mul, show 101 = 2+99 by decide, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (Nat.cast_nonneg k) (by linarith)) (by positivity)

lemma scalar_budget {d D : ℕ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ exp ((p+2)^101)) (hD : (D : ℝ) ≤ exp ((p+2)^45)) :
    ((2*d*D : ℕ) : ℝ) ≤ exp ((p+2)^103) := by
  have h₂ : ((2 : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
    apply le_trans _ (add_one_le_exp _)
    have hp' := poly_ge hp (show 1 ≤ 101 by decide)
    norm_num
    linarith
  exact cost_product hp (cost_product hp h₂ hd) (hD.trans (exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith) (by decide : 45 ≤ 102))))

/-- The splitting, alternating matrix, and projection all have a single
    bound determined solely by dimension and input structure constants. -/
structure Frame.Bounds (F : Frame L m) (e : Basis (Fin m) ℚ L) (p : ℝ) : Prop where
  basis : ∀ i j, rationalLogHeight (e.repr (F.b i) j) ≤ (p+2)^8
  inverse : ∀ i j, rationalLogHeight (F.b.repr (e i) j) ≤ (p+2)^45
  horizontal : ∀ i j, rationalLogHeight (F.horizontal (e i) j) ≤ (p+2)^45
  scalar : ∀ i, rationalLogHeight (F.scalar (e i)) ≤ (p+2)^103
  denominator : (F.den : ℝ) ≤ exp ((p+2)^101)
  bracket : F.bracket.Bounded (exp ((p+2)^101))

theorem two_step (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ F : Frame L m, F.Bounds e p := by
  let H := ⌊exp p⌋₊
  let J := lieCoordinateHeight m H 2
  let D := rationalSolveHeight m J
  let T := rationalLieStructureHeight m (max J D)
  have h₀ : (m : ℝ) ≤ (p+2)^8 := by linarith [poly_ge hp (show 1 ≤ 8 by decide)]
  have hJ : (J:ℝ) ≤ exp ((p+2)^8) :=
    lieCoordinateHeight_le_exp m H 2 hp hm (Nat.floor_le (exp_pos p).le)
  have hD : (D:ℝ) ≤ exp ((p+2)^45) :=
    (rationalSolveHeight_le_budget _ _ (by positivity) h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 5))
  have hT : (T:ℝ) ≤ exp ((p+2)^99) :=
    (rationalLieStructureHeight_inverse_budget _ _ _ (by positivity) h₀ h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 11))
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  obtain ⟨F,hb⟩ := frame_exists hnil hna hc'
  have hJ₀ : 1 ≤ J := lieCoordinateHeight_pos _ _ _
  have hi := inverse_basis_entries_height e F.b hJ₀ hb
  have ht := basis_change_structure_height e F.b hJ₀ hb
    (fun i j k => (hc' i j k).mono (input_le_layer_cost m H 2))
  rw [Fintype.card_fin] at hi ht
  have ha : ∀ i, RationalHeightLE (F.array i) T :=
    fun i => ht (F.index i.1) (F.index i.2) F.central
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  have hA := array_budget hp hk hT
  have hd : (F.den : ℝ) ≤ exp ((p+2)^101) :=
    (Nat.cast_le.mpr (arrayDenominator_le F.array (fun i => (ha i).2))).trans hA
  refine ⟨F,⟨fun i j => logHeight_le (hb i j) hJ,fun i j => logHeight_le (hi i j) hD,
    fun i j => logHeight_le (hi i (F.index j)) hD,?_,hd,?_⟩⟩
  · intro i
    have hu : RationalHeightLE ((2 * F.den : ℕ) : ℚ) (2 * F.den) := by
      have hn (n : ℕ) (hn : 0 < n) : RationalHeightLE (n : ℚ) n := by
        simpa [RationalHeightLE] using (show 1 ≤ n from hn)
      exact hn _ (Nat.mul_pos (by decide) F.den_pos)
    push_cast at hu
    exact logHeight_le (hu.mul (hi i F.central)) (scalar_budget hp hd hD)
  · intro i j
    have hM : (((F.bracket.M i j).natAbs : ℕ) : ℝ) ≤ exp ((p+2)^101) :=
      (Nat.cast_le.mpr (clearedArray_natAbs_le F.array ha (i,j))).trans hA
    simpa using hM

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.RealQuotient
/-! # Real BCH laws in horizontal and scalar coordinates -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lieBCH_quadratic_mod (hs : 2 ≤ s) (x y : L) :
    lieBCH s x y - (x+y+(1/2:ℚ) • ⁅x,y⁆) ∈ layer L 2 := by
  let I := layer L 2
  have h₂ : LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) 2 = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq 2 (lieQuotientMap_surjective I),
      LieIdeal.map_eq_bot_iff]
    exact fun z hz => (lieQuotientMap_eq_zero I z).mpr hz
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, lieBCH_eq_quadratic_of_step_two hs h₂,
    map_add, map_add, map_smul, LieHom.map_lie, sub_self]

theorem linearMap_quadratic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : L →ₗ[ℚ] V) (hf : ∀ x y z : L, f ⁅x,⁅y,z⁆⁆ = 0)
    (hs : 2 ≤ s) (x y : L) :
    f (lieBCH s x y) = f x + f y + (1/2 : ℚ) • f ⁅x,y⁆ := by
  have h : (layer L 2).toSubmodule ≤ LinearMap.ker f := by
    refine layer_le (n := 1) ?_
    intro a b hb
    have hu : comm L ≤ LinearMap.ker (f.comp (LieAlgebra.ad ℚ L a)) :=
      comm_le (fun y z => hf a y z)
    exact hu hb
  have he := LinearMap.mem_ker.mp (h (lieBCH_quadratic_mod hs x y))
  rwa [map_sub, sub_eq_zero, map_add, map_add, map_smul] at he

end ArrayChowla.Subdirect

namespace ArrayChowla.Subdirect.Frame

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} (F : Frame L m)

def realHorizontal : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (Fin F.k → ℝ) :=
  LinearMap.pi fun i => realForm ((LinearMap.proj i).comp F.horizontal)

def realScalar : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ := realForm F.scalar

@[simp] theorem realHorizontal_tmul (r : ℝ) (x : L) :
    F.realHorizontal (r ⊗ₜ[ℚ] x) = r • fun i => (F.horizontal x i : ℝ) := by
  funext i
  exact realForm_tmul _ _ _

@[simp] theorem realScalar_tmul (r : ℝ) (x : L) :
    F.realScalar (r ⊗ₜ[ℚ] x) = r * F.scalar x :=
  realForm_tmul _ _ _

theorem realHorizontal_bracket (x y : ℝ ⊗[ℚ] L) : F.realHorizontal ⁅x,y⁆ = 0 := by
  funext i
  exact realForm_lie (χ := (LinearMap.proj i).comp F.horizontal)
    (fun a b => congrFun (F.horizontal_bracket a b) i) x y

theorem realScalar_bracket (x y : ℝ ⊗[ℚ] L) :
    F.realScalar ⁅x,y⁆ =
      2 * F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, F.realScalar_tmul, F.scalar_bracket,
        F.realHorizontal_tmul, F.realHorizontal_tmul,
        F.bracket.smul_left, F.bracket.smul_right]
      unfold ArrayChowla.PrimeTwist.Spectrum.Bracket.apply
      push_cast
      ring
    | add x y hx hy =>
      rw [lie_add, map_add, map_add, F.bracket.add_right, hx, hy, mul_add]
  | add x y hx hy =>
    rw [add_lie, map_add, map_add, F.bracket.add_left, hx, hy, mul_add]

theorem realHorizontal_BCH (hs : 1 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realHorizontal (lieBCH s x y) = F.realHorizontal x + F.realHorizontal y :=
  linearMap_lieBCH_eq_add (F.realHorizontal.restrictScalars ℚ)
    F.realHorizontal_bracket hs x y

theorem realScalar_BCH (hs : 2 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realScalar (lieBCH s x y) = F.realScalar x + F.realScalar y +
      F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  have hz (a b c : ℝ ⊗[ℚ] L) : F.realScalar ⁅a,⁅b,c⁆⁆ = 0 := by
    rw [F.realScalar_bracket, F.realHorizontal_bracket]
    simp [ArrayChowla.PrimeTwist.Spectrum.Bracket.apply]
  refine (linearMap_quadratic (F.realScalar.restrictScalars ℚ) hz hs x y).trans ?_
  simp only [LinearMap.restrictScalars_apply, F.realScalar_bracket, Rat.smul_def]
  push_cast
  ring

/-- The real quotient remains onto the entire product. -/
theorem real_surjective : Function.Surjective (F.realHorizontal.prod F.realScalar) := by
  classical
  rintro ⟨x,t⟩
  choose u hu using F.quotient_surjective
  let v (i : Fin F.k) := u (Pi.single i 1,0)
  let z := u (0,1)
  have hv (i) : F.horizontal (v i) = Pi.single i 1 :=
    congrArg Prod.fst (hu (Pi.single i 1,0))
  have hw (i) : F.scalar (v i) = 0 := congrArg Prod.snd (hu (Pi.single i 1,0))
  have hz : F.horizontal z = 0 := congrArg Prod.fst (hu (0,1))
  have ht : F.scalar z = 1 := congrArg Prod.snd (hu (0,1))
  refine ⟨(∑ i, x i ⊗ₜ[ℚ] v i) + t ⊗ₜ[ℚ] z, Prod.ext ?_ ?_⟩
  · change F.realHorizontal _ = x
    funext j
    simp [map_sum,hv,hz,Finset.sum_apply,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · change F.realScalar _ = t
    simp [map_sum,hw,ht]

end ArrayChowla.Subdirect.Frame
end
end

-- Chowla.Subdirect.Pull
/-! # Coordinates after an automorphism and horizontal obstructions -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct
namespace ArrayChowla.Subdirect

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

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Samples
/-! # Smooth and rational projections with a common denominator -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct Classical
namespace ArrayChowla.Subdirect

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

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Orbit
/-! # The projected logarithm of a polynomial orbit -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open ArrayChowla.StepDrop ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.Subdirect

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m N : ℕ}

theorem coeffEval_apply (χ : M →ₗ[ℝ] ℝ) (g : VectorPolynomial Unit ℚ M)
    (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (fun n => χ (coefficients g (Finsupp.single () n))) t =
      χ (eval (fun _ => t) g) := by
  conv_rhs => rw [ArrayChowla.OrbitNet.univariate_sum _ hd]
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

end ArrayChowla.Subdirect
end
end

-- Chowla.Horizontal.Period
/-! # The lattice correction on each integer residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace ArrayChowla.Horizontal
open PrimeTwist.Spectrum

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def intVal (A : ℕ) (D : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (A+1), D j * (n:ℤ)^j

theorem intVal_cast (A : ℕ) (D : ℕ → ℤ) (n : ℕ) :
    (intVal A D n : ℝ) = rightEval A D n := by
  simp [intVal,rightEval,coeffEval]

def rep (A : ℕ) (D : ℕ → ℤ) (m M b : ℕ) : ℝ :=
  ((intVal A D b % (M:ℤ) : ℤ) : ℝ) / m

theorem rep_le (A : ℕ) (D : ℕ → ℤ) {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (b : ℕ) : |rep A D m M b| ≤ M := by
  have h : 0 < (M:ℤ) := by exact_mod_cast hM
  have hp : (0:ℝ) ≤ ((intVal A D b % (M:ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (intVal A D b) h.ne'
  have hb : ((intVal A D b % (M:ℤ) : ℤ) : ℝ) < M := by
    exact_mod_cast Int.emod_lt_of_pos (intVal A D b) h
  rw [rep,abs_of_nonneg (by positivity)]
  exact (div_le_self hp (by exact_mod_cast hm)).trans hb.le

theorem rep_diff (A : ℕ) (D : ℕ → ℤ) {m w n b : ℕ} (hm : 0 < m)
    (hb : n % (w*m) = b) :
    ∃ z : ℤ, rep A D m (w*m) b - rightEval A D n / m = (w:ℝ)*z := by
  let M := w*m
  have he : (n:ℤ) ≡ b [ZMOD (M:ℤ)] := by
    rw [Int.natCast_modEq_iff]
    rw [← hb]
    exact (Nat.mod_modEq n M).symm
  have hd : intVal A D n ≡ intVal A D b [ZMOD (M:ℤ)] :=
    Int.ModEq.sum (fun j _ => (he.pow j).mul_left (D j))
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (hd.trans (Int.mod_modEq _ _).symm)
  have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hz'
  refine ⟨z,?_⟩
  rw [rep,← intVal_cast,← sub_div,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  refine hz'.trans ?_
  unfold M
  push_cast
  ring

theorem line_mem (D : RationalFilteredNilmanifold L s d) {U : L} {k : ℕ}
    (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (z : ℤ) :
    line D.filtration U ((↑(D.grid*k):ℝ)*z) ∈ D.realLattice := by
  obtain ⟨w,hw⟩ := hu
  let c : ℚ := (↑(D.grid*k):ℚ)*z
  let x : D.filtration.Group := ⟨c • U⟩
  have hx : D.basis.equivFun x.coord ∈ scaledIntegerGrid D.grid := by
    refine ⟨fun i => z * w i, ?_⟩
    funext i
    change D.basis.repr (c • U) i = (D.grid:ℚ)*↑(z*w i)
    have hw' : (k:ℚ)*D.basis.repr U i = w i := hw i
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,Int.cast_mul,← hw']
    unfold c
    push_cast
    ring
  have hx' := D.inner_grid hx
  change (⟨D.basis.equivFun.symm (D.basis.equivFun x.coord)⟩ : D.filtration.Group) ∈
    D.lattice at hx'
  rw [LinearEquiv.symm_apply_apply] at hx'
  refine Subgroup.mem_map.mpr ⟨x,hx',?_⟩
  apply NilpotentLieBCHGroup.ext
  change (1:ℝ) ⊗ₜ[ℚ] (c • U) = (↑(D.grid*k)*z:ℝ) • ((1:ℝ) ⊗ₜ[ℚ] U)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Rat.smul_def,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,mul_one]
  simp [c]

/-- The rational term in the logarithm is the only residue-dependent
correction on the right. -/
theorem right_log (A : ℕ) (D : ℕ → ℤ) (m : ℕ) (b : ℝ) (U : L) :
    ∃ r : Log (ℝ ⊗[ℚ] L), Degree A r ∧ ∀ n, valAt r n =
      (b - rightEval A D n / m) • ((1:ℝ) ⊗ₜ[ℚ] U) := by
  let V := (1:ℝ) ⊗ₜ[ℚ] U
  let a : ℕ → ℝ ⊗[ℚ] L := fun i => ((D i:ℝ)/m) • V
  let c : ℕ → ℝ ⊗[ℚ] L := fun _ => b • V
  refine ⟨polyLog 0 c - polyLog A a,
    degree_sub (degree_mono (degree_polyLog 0 c) (Nat.zero_le _)) (degree_polyLog A a),
    fun n => ?_⟩
  change VectorPolynomial.eval (fun _ => (n:ℚ)) (_-_) = _
  rw [map_sub]
  change valAt (polyLog 0 c) n - valAt (polyLog A a) n = _ • V
  rw [valAt_polyLog,valAt_polyLog,sub_smul]
  congr 1
  · simp [c]
  · rw [rightEval,coeffEval,sum_div,Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast]
    dsimp only [a]
    rw [smul_smul]
    congr 1
    ring

theorem scalar_log {f : Log (ℝ ⊗[ℚ] L)} {t : ℕ} (hf : Degree t f) (χ : L →ₗ[ℚ] ℚ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ t ∧ ∀ n : ℕ,
      P.eval (n:ℝ) = Subdirect.realForm χ (valAt f n) := by
  let a := fun i => VectorPolynomial.coefficients f (Finsupp.single () i)
  let c := fun i => Subdirect.realForm χ (a i)
  refine ⟨∑ i ∈ range (t+1), Polynomial.C (c i) * Polynomial.X^i,?_,fun n => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [show f = polyLog t a from eq_polyLog hf,valAt_polyLog,map_sum,Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      ← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast,map_smul,smul_eq_mul,mul_comm]

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Residue
/-! # The polynomial family on one common quotient

The horizontal component is split into an integral monomial polynomial
divided by m and one scalar error polynomial. The latter is independent
of the residue class.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace ArrayChowla.Horizontal
open PrimeTwist.Spectrum
open Subdirect (realForm)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {F : NilpotentLieFiltration L s} {D : RationalFilteredNilmanifold L s d} {V : ℝ}

theorem residual (hU : χ U = 1) (g : F.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    (he : ∀ n ∈ Ico u (u+h), |(m:ℝ)*realForm χ (atN g n).coord - rightEval A R n| ≤ V) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s+A ∧
      (∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m) ∧
      ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V := by
  obtain ⟨r,hr,he'⟩ := right_log A R m 0 U
  have hf := degree_add (degree_mono g.degreeLE (Nat.le_add_right s A))
    (degree_mono hr (Nat.le_add_left A s))
  obtain ⟨P,hP,hp⟩ := scalar_log hf χ
  have hp' (n : ℕ) : P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m := by
    rw [hp,atN_coord,show valAt (g.log+r) n = valAt g.log n + valAt r n from map_add _ _ _,
      map_add,he',map_smul,Subdirect.realForm_tmul,hU]
    simp [sub_eq_add_neg]
  refine ⟨P,hP,hp',fun n hn => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [hp',show realForm χ (atN g n).coord - rightEval A R n / m =
      ((m:ℝ)*realForm χ (atN g n).coord - rightEval A R n)/m by field_simp,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (div_le_self (abs_nonneg _) hm').trans (he n hn)

theorem class_orbit (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e)
    (hU : χ U = 1) (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k)
    (hk : 0 < k) (g : D.filtration.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m)
    (b : ℕ) :
    let M := D.grid*k*m
    let E' := slowModel E (s*(s+A+1))
    ∃ c : ℝ, |c| ≤ M ∧ ∃ v : E'.filtration.realification.PolynomialOrbit wt,
      ∀ n : ℕ, n % M = b → (QuotientGroup.mk (atN g n) : D.Space) =
        QuotientGroup.mk (line D.filtration U (P.eval (n:ℝ) + c) *
          inclusion D.filtration hc E'.filtration (atN v n)) := by
  let M := D.grid*k*m
  let c := rep A R m M b
  obtain ⟨r,hr,he⟩ := right_log A R m c U
  have hM := Nat.mul_pos (Nat.mul_pos D.grid_pos hk) hm
  obtain ⟨v,hv⟩ := factor D.filtration hc E.filtration hU g (Nat.le_add_right s A)
    (degree_mono hr (Nat.le_add_left A s)) he
  refine ⟨c,rep_le A R hm hM b,v,fun n hn => ?_⟩
  have heq : P.eval (n:ℝ) + c = realForm χ (atN g n).coord + (c - rightEval A R n / m) := by
    rw [hP]
    ring
  have hb : line D.filtration U (c-rightEval A R n/m) ∈ D.realLattice := by
    obtain ⟨z,hz⟩ := rep_diff A R hm hn
    change rep A R m (D.grid*k*m) b - rightEval A R n/m = _ at hz
    exact (congrArg (line D.filtration U) hz).symm ▸ line_mem D hu z
  have hv' := hv n
  rw [heq]
  refine (QuotientGroup.mk_mul_of_mem (atN g n) hb).symm.trans ?_
  exact congrArg (fun z : D.RealGroup => (QuotientGroup.mk z : D.Space)) hv'.symm

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Component
/-! # Freezing and descending a single time cell and residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace ArrayChowla.Horizontal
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

end ArrayChowla.Horizontal
end
