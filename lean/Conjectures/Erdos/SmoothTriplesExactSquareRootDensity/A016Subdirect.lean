import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A009Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Subdirect.Choices
/-! # Height-controlled subdirect product choices -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem Graph.left_top (h : Graph K φ) : (left K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨(x,φ.symm x),(h _ _).mpr (φ.apply_symm_apply x).symm⟩,rfl⟩

theorem Graph.right_top (h : Graph K φ) : (right K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨⟨(φ y,y),(h _ _).mpr rfl⟩,rfl⟩

theorem Graph.bounded (hg : Graph K φ) (hH : 1 ≤ H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
      MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  have he (i : ι) : (v i).1 = φ (v i).2 := by
    apply (hg _ _).mp
    change v i ∈ K.toSubmodule
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hL : Submodule.span ℚ (Set.range (fun i => (v i).1)) = ⊤ :=
    (span_projection v h (LieHom.fst ℚ L L)).trans hg.left_top
  have hR : Submodule.span ℚ (Set.range (fun i => (v i).2)) = ⊤ :=
    (span_projection v h (LieHom.snd ℚ L L)).trans hg.right_top
  constructor
  · apply map_height_of_span e hH _ hR hr
    intro i
    change φ (v i).2 ∈ small e H
    rw [← he i]
    exact hl i
  · apply map_height_of_span e hH _ hL hl
    intro i
    change φ.symm (v i).1 ∈ small e H
    rw [he i, φ.symm_apply_apply]
    exact hr i

theorem input_le_layer_cost (m H n : ℕ) : H ≤ lieCoordinateHeight m H n := by
  refine le_trans ?_ (lieCoordinateHeight_mono_length m H (Nat.zero_le n))
  simp only [lieCoordinateHeight, pow_zero, pow_one]
  omega

def formCost (m H : ℕ) : ℕ := rationalSolveHeight m (lieCoordinateHeight m H 1)

theorem bounded_horizontal (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (h : Generated e U H) (hu : U ⊔ comm L ≠ ⊤) :
    ∃ χ, χ ≠ 0 ∧ Horizontal χ ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (formCost m H) := by
  have hg := (h.mono (input_le_layer_cost m H 1)).sup (layer_generated e hc 1)
  obtain ⟨χ,hχ,hker,hh⟩ := bounded_annihilator (lieCoordinateHeight_pos _ _ _) hg hu
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,h₁,hh⟩

/-- The horizontal obstructions and both directions of the graph have
    bounds independent of the size of the supplied spanning family. -/
theorem bounded_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    (∃ χ, Obstruction K χ ∧ FormHeight e χ (formCost m H)) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
        MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases h₁ : LeftCenter K
      · exact Or.inl h₁
      right
      by_cases h₂ : RightCenter K
      · exact Or.inl h₂
      obtain ⟨φ,hg⟩ := graph_of_abelianization hnil hd hL hR h₁ h₂
      exact Or.inr ⟨φ,hg,hg.bounded hH v h hl hr⟩
    have hgen : Generated e (right K).range.toSubmodule H :=
      Generated.of_span _ (span_projection v h (LieHom.snd ℚ L L)) hr
    obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hR
    exact Or.inl ⟨χ,⟨hχ,hh,Or.inr
      (fun x y hxy => hker ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩
  have hgen : Generated e (left K).range.toSubmodule H :=
    Generated.of_span _ (span_projection v h (LieHom.fst ℚ L L)) hl
  obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hL
  exact Or.inl ⟨χ,⟨hχ,hh,Or.inl
    (fun x y hxy => hker ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Frame
/-! # Bounded splitting at the first two commutator layers -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- In a nonabelian nilpotent Lie algebra the first two commutator
    layers are distinct. -/
theorem comm_not_le_next (hnil : layer L s = ⊥)
    (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0) :
    ¬ comm L ≤ (layer L 2).toSubmodule := by
  intro he
  have hstep : layer L 1 ≤ layer L 2 := he
  have hle (n : ℕ) : layer L 1 ≤ layer L n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      refine hstep.trans ?_
      change layer L (1+1) ≤ layer L (n+1)
      rw [layer, layer, lowerCentralSeries_succ, lowerCentralSeries_succ _ _ _ n]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨x,y,hxy⟩ := hna
  have h := hle s (show ⁅x,y⁆ ∈ layer L 1 from mem_comm _ _)
  rw [hnil, LieSubmodule.mem_bot] at h
  exact hxy h

/-- In the basis b the first k coordinates describe the abelianization,
    and coordinate k vanishes on the third term of the lower central series. -/
structure Frame (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) where
  b : Basis (Fin m) ℚ L
  k : ℕ
  hk : k < m
  first : comm L = basisTail b k
  second : (layer L 2).toSubmodule ≤ basisTail b (k+1)

theorem frame_exists (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ F : Frame L m, ∀ i, F.b i ∈ small e (lieCoordinateHeight m H 2) := by
  let P := fun i : Fin 2 => (layer L (i.val+1)).toSubmodule
  have hP : Antitone P := by
    intro i j hij
    exact antitone_lowerCentralSeries ℚ L L (Nat.succ_le_succ hij)
  have hgen (i : Fin 2) : Generated e (P i) (lieCoordinateHeight m H 2) :=
    (layer_generated e hc (i.val+1)).mono (lieCoordinateHeight_mono_length _ _ (by omega))
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e (lieCoordinateHeight_pos _ _ _) P hP hgen
  have h₀ : comm L = basisTail b (k 0) := he 0
  have h₁ : (layer L 2).toSubmodule = basisTail b (k 1) := he 1
  have hlt : k 0 < k 1 := by
    by_contra! hn
    apply comm_not_le_next hnil hna
    rw [h₀,h₁]
    exact basisTail_antitone b hn
  refine ⟨⟨b,k 0,hlt.trans_le (hk 1),h₀,?_⟩,hb⟩
  rw [h₁]
  exact basisTail_antitone b hlt

namespace Frame

variable (F : Frame L m)

/-- Index of the chosen commutator coordinate. -/
def central : Fin m := ⟨F.k,F.hk⟩

/-- Initial coordinates in the adapted basis. -/
def index (i : Fin F.k) : Fin m := i.castLE F.hk.le

def horizontal : L →ₗ[ℚ] (Fin F.k → ℚ) :=
  LinearMap.pi fun i => F.b.coord (F.index i)

def vertical : L →ₗ[ℚ] ℚ := F.b.coord F.central

theorem horizontal_kernel : LinearMap.ker F.horizontal = comm L := by
  rw [F.first]
  ext x
  constructor
  · intro h i hi
    exact congrFun (show F.horizontal x = 0 from h) ⟨i.val,hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ i.isLt

theorem horizontal_bracket (x y : L) : F.horizontal ⁅x,y⁆ = 0 := by
  rw [← LinearMap.mem_ker, F.horizontal_kernel]
  exact mem_comm _ _

theorem vertical_on_layer {x : L} (hx : x ∈ layer L 2) : F.vertical x = 0 :=
  F.second hx F.central (Nat.lt_succ_self _)

theorem vertical_mem : F.b F.central ∈ comm L := by
  rw [F.first]
  exact basis_mem_tail _ _ le_rfl

theorem vertical_self : F.vertical (F.b F.central) = 1 := by simp [vertical]

end Frame
end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Form
/-! # The alternating form through the abelianization -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Linear section of the horizontal projection. -/
def lift (x : Fin F.k → ℚ) : L := ∑ i, x i • F.b (F.index i)

theorem index_ne_central (i : Fin F.k) : F.index i ≠ F.central :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem index_injective : Function.Injective F.index :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)

theorem horizontal_lift (x : Fin F.k → ℚ) : F.horizontal (F.lift x) = x := by
  funext j
  change F.b.coord (F.index j) (F.lift x) = x j
  simp only [lift, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, F.index_injective.eq_iff, smul_eq_mul]
  simp

theorem vertical_lift (x : Fin F.k → ℚ) : F.vertical (F.lift x) = 0 := by
  simp [lift, vertical, F.index_ne_central]

theorem remainder_mem (x : L) : x - F.lift (F.horizontal x) ∈ comm L := by
  rw [← F.horizontal_kernel, LinearMap.mem_ker, map_sub, horizontal_lift, sub_self]

theorem bracket_right (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅x,F.lift (F.horizontal y)⁆ := by
  have h := F.vertical_on_layer (bracket_mem (n := 1) x (F.remainder_mem y))
  rw [lie_sub, map_sub, sub_eq_zero] at h
  exact h

theorem bracket_left (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅F.lift (F.horizontal x),y⁆ := by
  rw [← lie_skew x y, ← lie_skew (F.lift _) y, map_neg, map_neg, F.bracket_right y x]

/-- The rational array before the single common denominator is cleared. -/
def coeff (i j : Fin F.k) : ℚ := F.vertical ⁅F.b (F.index i), F.b (F.index j)⁆

theorem coeff_skew (i j : Fin F.k) : F.coeff i j = - F.coeff j i := by
  unfold coeff
  rw [← map_neg, lie_skew]

theorem coeff_formula (x y : L) :
    F.vertical ⁅x,y⁆ =
      ∑ j, (∑ i, F.coeff i j * F.horizontal x i) * F.horizontal y j := by
  rw [F.bracket_left x y, F.bracket_right _ y]
  simp only [lift, lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_nonzero : ∃ i j, F.coeff i j ≠ 0 := by
  by_contra! hn
  have h : comm L ≤ LinearMap.ker F.vertical := by
    apply comm_le
    intro x y
    rw [LinearMap.mem_ker, F.coeff_formula]
    simp [hn]
  have he : F.vertical (F.b F.central) = 0 := h F.vertical_mem
  exact one_ne_zero (F.vertical_self.symm.trans he)

end Frame
end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Budget
/-! # Polynomial log-height bounds for the rational graph and obstructions -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Real

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

variable {p : ℝ}

lemma height_floor_exp (q : ℚ) (p : ℝ) :
    RationalHeightLE q ⌊exp p⌋₊ ↔ rationalLogHeight q ≤ p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [RationalHeightLE, rationalLogHeight, log_le_iff_le_exp (hd.trans_le (le_max_right _ _)),
    max_le_iff, Nat.le_floor_iff (exp_pos p).le, Nat.le_floor_iff (exp_pos p).le]

lemma logHeight_le {q : ℚ} (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ exp p) :
    rationalLogHeight q ≤ p :=
  (height_floor_exp _ _).mp (hq.mono (Nat.le_floor hH))

lemma poly_ge (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) : p + 2 ≤ (p + 2)^a :=
  le_self_pow₀ (by linarith) (by omega)

lemma poly_step (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    (p+2)^a + 2 ≤ (p+2)^(a+1) := by
  have ht := poly_ge hp ha
  rw [pow_succ]
  nlinarith

lemma poly_iterate (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((p+2)^a + 2)^b ≤ (p+2)^((a+1)*b) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (poly_step hp ha) b

lemma cost_product (hp : 0 ≤ p) {a : ℕ} {U V : ℕ}
    (hu : (U : ℝ) ≤ exp ((p+2)^a)) (hv : (V : ℝ) ≤ exp ((p+2)^a)) :
    ((U*V : ℕ) : ℝ) ≤ exp ((p+2)^(a+1)) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans
  rw [← exp_add, exp_le_exp, pow_succ]
  nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ p+2) a) hp]

lemma mapCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (mapCost m H : ℝ) ≤ exp ((p+2)^8) := by
  have h₁ := rationalSolveHeight_le_budget m H hp hm hH
  have h₂ : (H : ℝ) ≤ exp ((p+2)^5) :=
    hH.trans (exp_le_exp.mpr (by linarith [poly_ge hp (show 1 ≤ 5 by decide)]))
  exact rational_sum_cost_le_exp _ _ hp 6 1 (cost_product hp h₁ h₂)
    (by rw [pow_one]; linarith)

lemma formCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (formCost m H : ℝ) ≤ exp ((p+2)^30) := by
  have h₀ : (m : ℝ) ≤ (p+2)^5 := by linarith [poly_ge hp (show 1 ≤ 5 by decide)]
  have h₁ : (lieCoordinateHeight m H 1 : ℝ) ≤ exp ((p+2)^5) :=
    lieCoordinateHeight_le_exp _ _ _ hp hm hH
  exact (rationalSolveHeight_le_budget _ _ (by positivity) h₀ h₁).trans
    (exp_le_exp.mpr (poly_iterate hp (by decide : 1 ≤ 5) 5))

/-- Uniform bounds in the logarithmic normalization of the nilmanifold
    model. The cardinality of the spanning family plays no role. -/
theorem log_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i j, rationalLogHeight (e.repr (v i).1 j) ≤ p)
    (hr : ∀ i j, rationalLogHeight (e.repr (v i).2 j) ≤ p) :
    (∃ χ, Obstruction K χ ∧ ∀ i, rationalLogHeight (χ (e i)) ≤ (p+2)^30) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8) ∧
        (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ (p+2)^8) := by
  let H := ⌊exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hp)
  have hU : (H : ℝ) ≤ exp p := Nat.floor_le (exp_pos p).le
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  rcases bounded_choices hnil hd hH hc' v h
      (fun i j => (height_floor_exp _ _).mpr (hl i j))
      (fun i j => (height_floor_exp _ _).mpr (hr i j)) with
      ⟨χ,hχ,hb⟩ | hl' | hr' | ⟨φ,hφ,h₁,h₂⟩
  · exact Or.inl ⟨χ,hχ,fun i => logHeight_le (hb i) (formCost_bound hp hm hU)⟩
  · exact Or.inr (Or.inl hl')
  · exact Or.inr (Or.inr (Or.inl hr'))
  · exact Or.inr (Or.inr (Or.inr ⟨φ,hφ,fun i j => logHeight_le (h₁ i j) (mapCost_bound hp hm hU),
      fun i j => logHeight_le (h₂ i j) (mapCost_bound hp hm hU)⟩))

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.RealForm
/-! # Real extension of horizontal functionals -/

noncomputable section

noncomputable section

open scoped TensorProduct
namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Real-linear extension of a rational functional. -/
def realForm (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp (χ.baseChange ℝ)

@[simp] theorem realForm_tmul (χ : L →ₗ[ℚ] ℚ) (r : ℝ) (x : L) :
    realForm χ (r ⊗ₜ[ℚ] x) = r * χ x := by
  change χ x • r = _
  rw [Rat.smul_def, mul_comm]

theorem realForm_lie {χ : L →ₗ[ℚ] ℚ} (h : Horizontal χ) (x y : ℝ ⊗[ℚ] L) :
    realForm χ ⁅x,y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, realForm_tmul, h, Rat.cast_zero, mul_zero]
    | add y z hy hz => rw [lie_add, map_add, hy, hz, add_zero]
  | add x y hx hy => rw [add_lie, map_add, hx, hy, add_zero]

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.RealGraph
/-! # Rational choices after extending scalars to the real numbers -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3
namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (L × L)}
  {χ : L →ₗ[ℚ] ℚ} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem LeftCenter.real_mem (h : LeftCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion (z,(0:L)) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem RightCenter.real_mem (h : RightCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion ((0:L),z) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem realForm_zero_of_zero (π : L × L →ₗ⁅ℚ⁆ L) (h : ∀ x ∈ K, χ (π x) = 0)
    (x : ℝ ⊗[ℚ] (L × L)) (hx : x ∈ realificationLieSubalgebra K) :
    realForm χ (realificationLieHom π x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] π x.val) = 0
    rw [realForm_tmul, h _ x.property, Rat.cast_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem Obstruction.real_zero (h : Obstruction K χ) :
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.fst ℚ L L) x) = 0) ∨
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.snd ℚ L L) x) = 0) := by
  rcases h.2.2 with hl | hr
  · exact Or.inl (realForm_zero_of_zero _ (fun x hx => hl _ _ hx))
  · exact Or.inr (realForm_zero_of_zero _ (fun x hx => hr _ _ hx))

theorem Graph.real_eq (h : Graph K φ) {x : ℝ ⊗[ℚ] (L × L)}
    (hx : x ∈ realificationLieSubalgebra K) :
    realificationLieHom (LieHom.fst ℚ L L) x =
      realificationLieHom φ.toLieHom (realificationLieHom (LieHom.snd ℚ L L) x) := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z) ((h x.val.1 x.val.2).mp x.property)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {s t : ℕ} {hnil : layer L s = ⊥} {hnil₂ : layer (L × L) t = ⊥}

open NilpotentLieBCHGroup

theorem Graph.group_eq (h : Graph K φ)
    {x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂)}
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L) x =
      realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
        (realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L) x) :=
  NilpotentLieBCHGroup.ext (h.real_eq (x := x.coord) hx)

/-- After comparison on the subgroup, all dependence on the original
    factors can be absorbed into a single left and right error. -/
theorem graph_factorization {G : Type*} [Group G] (ψ : G →* G) (u v : G) (h : G)
    (u' v' : G) :
    u * ψ h * v = (u * ψ u'⁻¹) * ψ (u' * h * v') * (ψ v'⁻¹ * v) := by
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem Graph.factor (h : Graph K φ)
    (u x v : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂))
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    let l := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L)
    let r := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L)
    let ψ := realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
    l (u*x*v) = (l u * ψ (r u)⁻¹) * ψ (r (u*x*v)) * (ψ (r v)⁻¹ * l v) := by
  intro l r ψ
  have he : l x = ψ (r x) := h.group_eq hx
  rw [map_mul l, map_mul l, he, map_mul r, map_mul r]
  exact graph_factorization ψ _ _ _ _ _

end ArrayChowla.Subdirect
end
end

-- Chowla.Forbidden.Forms
/-! # Counting possible horizontal forms and denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 ArrayChowla.Subdirect
open scoped Classical
namespace ArrayChowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def formBound (m H : ℕ) := ((2 * H + 1) * (H + 1)) ^ m

def candidates (e : Basis (Fin m) ℚ L) (H : ℕ) : Set (L →ₗ[ℚ] ℚ) :=
  {χ | χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H}

lemma count (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (candidates e H).Finite ∧ (candidates e H).ncard ≤ formBound m H := by
  let f : candidates e H → (Fin m → ↥(boundedRationalCandidates H)) :=
    fun χ i => ⟨χ.val (e i),mem_boundedRationalCandidates (χ.property.2.2 i)⟩
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    apply e.ext
    intro i
    exact congrArg Subtype.val (congrFun he i)
  let : Finite (candidates e H) := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨Set.toFinite _,?_⟩
  have ht : (candidates e H).ncard ≤ (boundedRationalCandidates H).card ^ m := by
    simpa only [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hc
  exact ht.trans (Nat.pow_le_pow_left (boundedRationalCandidates_card H) m)

/-- Actual nonzero horizontal rational characters in the coefficient box. -/
def forms (e : Basis (Fin m) ℚ L) (H : ℕ) : Finset (L →ₗ[ℚ] ℚ) :=
  (count e H).1.toFinset

variable {e : Basis (Fin m) ℚ L} {H : ℕ} {χ : L →ₗ[ℚ] ℚ}

@[simp] theorem mem_forms :
    χ ∈ forms e H ↔ χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H := by
  rw [forms,Set.Finite.mem_toFinset]
  rfl

theorem card_forms (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (forms e H).card ≤ formBound m H := by
  rw [forms,← Set.ncard_eq_toFinset_card _ (count e H).1]
  exact (count e H).2

theorem mem_forms_exp {p : ℝ} :
    χ ∈ forms e ⌊Real.exp p⌋₊ ↔ χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j, rationalLogHeight (χ (e j)) ≤ p := by
  simp only [mem_forms,FormHeight,height_floor_exp]

/-- Explicit polynomial bound for the number of labels deleted at a vertex,
including all denominators between 1 and H. -/
def labelBound (m H : ℕ) := 2 * (formBound m H * H)

theorem formBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (formBound m H : ℝ) ≤ T^(3*m) := by
  have h0 : 0 ≤ T := by linarith
  rw [formBound,Nat.cast_pow,pow_mul]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3*T*(2*T) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]

theorem labelBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (labelBound m H : ℝ) ≤ T^(3*m+2) := by
  have h0 : 0 ≤ T := by linarith
  rw [labelBound,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
  calc
    _ ≤ T * (T^(3*m) * T) := mul_le_mul (by linarith)
      (mul_le_mul (formBound_le hT hH) hH (by positivity) (by positivity))
      (by positivity) h0
    _ = _ := by rw [pow_add]; ring

end ArrayChowla.Forbidden
end
end

-- Chowla.Bipartition.Palette
/-! # Counting rational automorphisms and common denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 ArrayChowla.Subdirect
open scoped Classical

namespace ArrayChowla.Bipartition
open Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def maps (e : Basis (Fin m) ℚ L) (p : ℝ) : Set (L ≃ₗ⁅ℚ⁆ L) :=
  {φ | (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)}

theorem count_maps (e : Basis (Fin m) ℚ L) (p : ℝ) :
    (maps e p).Finite ∧ (maps e p).ncard ≤ formBound (m*m) ⌊Real.exp p⌋₊ := by
  let T : Set (Fin m × Fin m → ℚ) := {c | ∀ x, rationalLogHeight (c x) ≤ p}
  obtain ⟨ht,hc⟩ := finite_card_bounded_height_arrays T ⌊Real.exp p⌋₊
    (fun _ h x => (Subdirect.height_floor_exp _ _).mpr (h x))
  let f (φ : L ≃ₗ⁅ℚ⁆ L) := fun x : Fin m × Fin m => e.repr (φ (e x.1)) x.2
  have hf : Function.Injective f := by
    intro φ ψ he
    have hl : φ.toLinearEquiv.toLinearMap = ψ.toLinearEquiv.toLinearMap := by
      apply e.ext
      intro i
      apply e.repr.injective
      ext j
      exact congrFun he (i,j)
    ext x
    exact DFunLike.congr_fun hl x
  have hm : Set.MapsTo f (maps e p) T := fun _ h x => h.1 x.1 x.2
  refine ⟨Set.Finite.of_injOn hm hf.injOn ht,?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hm hf.injOn ht).trans
    (by simpa only [formBound,Fintype.card_prod,Fintype.card_fin] using hc)

/-- The palette also controls the inverse, which is needed when
returning a horizontal obstruction to the original vertex. -/
def palette (e : Basis (Fin m) ℚ L) (p : ℝ) : Finset ((L ≃ₗ⁅ℚ⁆ L) × ℕ) :=
  (count_maps e p).1.toFinset ×ˢ Ioc 0 ⌊Real.exp p⌋₊

theorem mem_palette {e : Basis (Fin m) ℚ L} {p : ℝ} {φ : L ≃ₗ⁅ℚ⁆ L} {b : ℕ} :
    (φ,b) ∈ palette e p ↔
      ((∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)) ∧
        0 < b ∧ (b:ℝ) ≤ Real.exp p := by
  rw [palette,mem_product,Set.Finite.mem_toFinset,mem_Ioc,
    Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

/-- The factor 2 pays for the subsequent directed cut and its mirror. -/
theorem palette_cost (e : Basis (Fin m) ℚ L) {p T : ℝ}
    (hT : 6 ≤ T) (hp : Real.exp p ≤ T) :
    2*((palette e p).card:ℝ) ≤ T^(3*(m*m)+2) := by
  have hu : 2*(palette e p).card ≤ labelBound (m*m) ⌊Real.exp p⌋₊ := by
    rw [palette,card_product,← Set.ncard_eq_toFinset_card _ (count_maps e p).1,
      Nat.card_Ioc,Nat.sub_zero,labelBound]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count_maps e p).2)
  have h₁ := labelBound_le (m := m*m) hT
    ((Nat.floor_le (Real.exp_pos _).le).trans hp)
  exact le_trans (by exact_mod_cast hu) h₁

theorem palette_exp (e : Basis (Fin m) ℚ L) {p : ℝ}
    (hp : 0 ≤ p) :
    2*((palette e p).card:ℝ) ≤ Real.exp (((3*(m*m)+2:ℕ):ℝ)*(p+5)) := by
  have hm : 6 ≤ Real.exp (p+5) := by linarith [Real.add_one_le_exp (p+5)]
  rw [Real.exp_nat_mul]
  exact palette_cost e hm (Real.exp_le_exp.mpr (by linarith))

end ArrayChowla.Bipartition
end
end

-- Chowla.Forbidden.Coordinates
/-! # A horizontal functional on slow and rational coefficient arrays -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Real ArrayChowla.Subdirect
open scoped TensorProduct
namespace ArrayChowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ} {p r W B : ℝ}
  (e : Basis (Fin d) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L)

theorem repr_form :
    realForm χ x = ∑ j, (e.baseChange ℝ).repr x j * (χ (e j):ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.baseChange_apply,realForm_tmul,one_mul]

theorem denominator (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r) :
    (arrayDenominator (fun j => χ (e j)):ℝ) ≤ exp (d*r) := by
  rw [arrayDenominator,Nat.cast_prod,Real.exp_nat_mul]
  calc
    _ ≤ ∏ _j : Fin d, exp r := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
      ((rationalLogHeight_le_iff _ _).mp (hr j)).2
    _ = _ := by simp

theorem form_grid (hm : 0 < m)
    (hx : ∀ j, ∃ a : ℤ, (e.baseChange ℝ).repr x j = (a:ℝ) / m) :
    ∃ a : ℤ, ((m * arrayDenominator (fun j => χ (e j)) : ℕ) : ℝ) * realForm χ x = a := by
  choose z hz using hx
  let v (j : Fin d) := χ (e j)
  refine ⟨∑ j, z j * clearedArray v j,?_⟩
  rw [repr_form e,Nat.cast_mul,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (clearedArray v j : ℝ) = (arrayDenominator v : ℝ) * (v j:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (clearedArray_cast v j)
  rw [Int.cast_mul,he,hz]
  dsimp only [v]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem form_slow (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r)
    (hw : 0 ≤ W)
    (hx : ∀ j, |(e.baseChange ℝ).repr x j| * W ≤ exp p) :
    |realForm χ x| * W ≤ d * (exp p * exp r) := by
  rw [repr_form e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin d, exp p * exp r := by
      refine sum_le_sum fun j _ => ?_
      have hc : |(χ (e j):ℝ)| ≤ exp r := by
        let q := χ (e j)
        have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
        have hnum : |(q.num:ℝ)| ≤ exp r := by
          simpa using ((rationalLogHeight_le_iff _ _).mp (hr j)).1
        change |(q:ℝ)| ≤ exp r
        rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
        exact (div_le_self (abs_nonneg _) hden).trans hnum
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx j) hc (abs_nonneg _) (exp_nonneg _)
    _ = _ := by simp

def terms (s : ℕ) : ℕ := (s+1)*2^s

def loss (s : ℕ) (p : ℝ) : ℝ :=
  (p + p*(p+2)^30) + (terms s + p + p + (p+2)^30)

theorem loss_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → loss s p ≤ (p+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + Polynomial.C 2)^30
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((X + X*R) + (Polynomial.C (terms s) + X + X + R))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [loss,X,R,Polynomial.eval₂_pow] using h p hp

lemma loss_controls {p : ℝ} {d : ℕ} {M : ℝ} (s : ℕ) (hp : 0 ≤ p)
    (hd : (d:ℝ) ≤ p)
    (hm : M ≤ exp p * exp (d*(p+2)^30)) :
    M ≤ exp (loss s p) ∧
    M * (terms s * (d*(exp p * exp ((p+2)^30)))) ≤ exp (loss s p) := by
  have hr : 0 ≤ (p+2)^30 := by positivity
  have hM' : M ≤ exp (p+p*(p+2)^30) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd hr)) (exp_nonneg _))
  have ht : (terms s:ℝ) ≤ exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hd' : (d:ℝ) ≤ exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  constructor
  · exact hM'.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  rw [loss,exp_add]
  refine mul_le_mul hM' ?_ (by positivity) (exp_nonneg _)
  calc
    _ ≤ exp (terms s) * (exp p * (exp p * exp ((p+2)^30))) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity) (exp_nonneg _)
    _ = _ := by simp only [exp_add,mul_assoc]

lemma doubled {Q t : ℝ} {q b u h : ℕ} (hQ : 0 < Q) (hq : Q ≤ (q:ℝ))
    (hb : u ≤ q*b) (hu : q*b < u+h)
    (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) : |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' : 0 < (q:ℝ) := hQ.trans_le hq
  have hb' : (u:ℝ) ≤ (q:ℝ)*b := by exact_mod_cast hb
  have hu' : (q:ℝ)*b < (u:ℝ)+h := by exact_mod_cast hu
  have hs : |(u:ℝ)/q - b| ≤ (h:ℝ)/Q := by
    rw [show (u:ℝ)/q - b = ((u:ℝ)-(q:ℝ)*b)/q by field_simp,
      abs_div,abs_of_pos hq',abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (div_le_div_of_nonneg_right (by linarith : -((u:ℝ)-(q:ℝ)*b) ≤ h) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hq)
  rw [two_mul]
  exact (abs_sub_le t ((u:ℝ)/q) b).trans (add_le_add ht hs)

end ArrayChowla.Forbidden
end
end
