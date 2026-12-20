import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack018

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianHashFar.lean
section
open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace Green17
namespace GaussianHash

open ProbabilityTheory

theorem pdf_le_peak (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

 
theorem gaussian_interval_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (hab : a ≤ b) :
    gaussianReal μ v (Icc a b) ≤ ENNReal.ofReal ((b-a) / √(2 * Real.pi * (v : ℝ))) := by
  let s := Icc a b
  let C := (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [gaussianReal_apply_eq_integral _ hv]
  apply ENNReal.ofReal_le_ofReal
  have hint : IntegrableOn (fun _ : ℝ => C) s :=
    integrableOn_const (by simp [s, Real.volume_Icc])
  calc
    _ ≤ ∫ _ : ℝ in s, C :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict hint (pdf_le_peak μ v)
    _ = _ := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ]
      simp only [s, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, C, div_eq_mul_inv]

theorem gaussian_abs_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    gaussianReal μ v {x | |x| ≤ W} ≤
      ENNReal.ofReal (2*W / √(2 * Real.pi * (v : ℝ))) := by
  have hset : {x : ℝ | |x| ≤ W} = Icc (-W) W := by
    ext x
    change |x| ≤ W ↔ -W ≤ x ∧ x ≤ W
    exact abs_le
  rw [hset]
  have eq : W - -W = 2*W := by ring
  simpa only [eq] using gaussian_interval_le μ hv (show -W ≤ W by linarith)

 
theorem same_floor_abs_sub_lt_one {a b off : ℝ}
    (h : ⌊a+off⌋ = ⌊b+off⌋) : |a-b| < 1 := by
  have ha₁ := Int.floor_le (a+off)
  have ha₂ := Int.lt_floor_add_one (a+off)
  have hb₁ := Int.floor_le (b+off)
  have hb₂ := Int.lt_floor_add_one (b+off)
  rw [h] at ha₁ ha₂
  rw [abs_lt]
  constructor <;> linarith

 
theorem same_floor_scaled_abs_sub_lt {a b off W : ℝ} (hW : 0 < W)
    (h : ⌊a/W+off⌋ = ⌊b/W+off⌋) : |a-b| < W := by
  have h' := same_floor_abs_sub_lt_one h
  rw [← sub_div, abs_div, abs_of_pos hW, div_lt_iff₀ hW, one_mul] at h'
  exact h'

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

 
theorem map_stdGaussian_inner (x : E) :
    (stdGaussian E).map (innerSL ℝ x) = gaussianReal 0 (‖x‖^2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

theorem stdGaussian_abs_inner_le (x : E) (hx : x ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    stdGaussian E {g | |(innerSL ℝ x) g| ≤ W} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x‖)) := by
  let L := innerSL ℝ x
  let s : Set ℝ := {y | |y| ≤ W}
  have hs : MeasurableSet s := by
    change MeasurableSet ((fun y : ℝ => |y|) ⁻¹' Iic W)
    exact continuous_abs.measurable measurableSet_Iic
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  have hv : (‖x‖^2).toNNReal ≠ 0 := by
    intro he
    have e := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    simp [hp.le] at e
    exact hx e
  have hmap : (stdGaussian E).map L s = stdGaussian E {g | |L g| ≤ W} :=
    Measure.map_apply L.continuous.measurable hs
  rw [← hmap, map_stdGaussian_inner x]
  have H := gaussian_abs_le 0 hv W hW
  rw [Real.coe_toNNReal _ hp.le, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at H
  exact H

 
theorem stdGaussian_hash_collision_le (x y : E) (W off : ℝ)
    (hW : 0 < W) (hxy : x ≠ y) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x-y‖)) := by
  refine (measure_mono ?_).trans (stdGaussian_abs_inner_le (x-y) (sub_ne_zero.mpr hxy) W hW.le)
  intro g hg
  change ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋ at hg
  change |(innerSL ℝ (x-y)) g| ≤ W
  rw [map_sub, sub_apply]
  exact (same_floor_scaled_abs_sub_lt hW hg).le

 
theorem stdGaussian_hash_far_collision_le (x y : E) (W off R : ℝ)
    (hW : 0 < W) (hR : 0 < R) (hxy : R ≤ ‖x-y‖) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * R)) := by
  have hne : x ≠ y := by
    intro h
    simp [h] at hxy
    exact hR.not_ge hxy
  refine (stdGaussian_hash_collision_le x y W off hW hne).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

end Projection

end GaussianHash
end Green17
end

-- Green17/FloorGridCluster.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def floorGridIndex {X J : Type*}
    (F : X → J → ℝ) (D : ℝ) (x : X) : J → ℤ :=
  fun i => ⌊F x i / D⌋

noncomputable def floorGridCell {X J : Type*}
    [Fintype X] [Fintype J] (F : X → J → ℝ) (D : ℝ) (z : J → ℤ) : Finset X :=
  Finset.univ.filter fun x => ∀ i, floorGridIndex F D x i ∈ Finset.Icc (z i-1) (z i+1)

theorem mem_floorGridCell {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (z : J → ℤ) (x : X) :
    x ∈ floorGridCell F D z ↔ ∀ i, z i-1 ≤ floorGridIndex F D x i ∧
      floorGridIndex F D x i ≤ z i+1 := by
  simp [floorGridCell]

theorem floorGrid_close_pair {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (hD : 0 < D) (x y : X)
    (h : ∑ i, (F x i-F y i)^2 ≤ D^2) :
    x ∈ floorGridCell F D (floorGridIndex F D x) ∧
      y ∈ floorGridCell F D (floorGridIndex F D x) := by
  rw [mem_floorGridCell,mem_floorGridCell]
  refine ⟨fun i => ⟨by omega,by omega⟩,?_⟩
  intro i
  have hsq : (F x i-F y i)^2 ≤ D^2 :=
    (Finset.single_le_sum (f := fun j => (F x j-F y j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  have ha : |F x i-F y i| ≤ D := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hD.le
    rwa [sq_abs]
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have h1 : F x i / D ≤ F y i / D + 1 := by
    apply (div_le_iff₀ hD).2
    rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul]
    linarith
  have h2 : F y i / D ≤ F x i / D + 1 := by
    apply (div_le_iff₀ hD).2
    rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul]
    linarith
  have h3 := Int.floor_mono h1
  have h4 := Int.floor_mono h2
  rw [Int.floor_add_one] at h3 h4
  change ⌊F x i / D⌋ - 1 ≤ ⌊F y i / D⌋ ∧ ⌊F y i / D⌋ ≤ ⌊F x i / D⌋ + 1
  omega

theorem floorGrid_cover_multiplicity {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (T : Finset (J → ℤ)) (x : X) :
    (T.filter fun z => x ∈ floorGridCell F D z).card ≤ 3^Fintype.card J := by
  let b := floorGridIndex F D x
  let V (i : J) : Finset ℤ := Finset.Icc (b i-1) (b i+1)
  let U := T.filter fun z => x ∈ floorGridCell F D z
  let e (z : ↥U) : (i : J) → ↥(V i) := fun i => ⟨z.val i,by
    have hx := (Finset.mem_filter.mp z.property).2
    obtain ⟨h1,h2⟩ := (mem_floorGridCell F D z.val x).mp hx i
    change z.val i ∈ Finset.Icc (b i-1) (b i+1)
    rw [Finset.mem_Icc]
    change z.val i-1 ≤ b i at h1
    change b i ≤ z.val i+1 at h2
    omega⟩
  have hi : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  have hh (i : J) : Fintype.card (↥(V i)) = 3 := by
    rw [Fintype.card_coe,Int.card_Icc]
    have h : (b i+1+1-(b i-1)) = 3 := by omega
    rw [h]
    rfl
  simpa [hh] using hc

theorem floorGrid_diameter {X J : Type*} [Fintype X] [Fintype J]
    (F : X → J → ℝ) (D : ℝ) (hD : 0 < D) (z : J → ℤ)
    (x y : X) (hx : x ∈ floorGridCell F D z) (hy : y ∈ floorGridCell F D z) :
    (∑ i, (F x i-F y i)^2) ≤ (Fintype.card J:ℝ)*(3*D)^2 := by
  calc
    _ ≤ ∑ _ : J, (3*D)^2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h1,h2⟩ := (mem_floorGridCell F D z x).mp hx i
      obtain ⟨h3,h4⟩ := (mem_floorGridCell F D z y).mp hy i
      change z i-1 ≤ ⌊F x i / D⌋ at h1
      change ⌊F x i / D⌋ ≤ z i+1 at h2
      change z i-1 ≤ ⌊F y i / D⌋ at h3
      change ⌊F y i / D⌋ ≤ z i+1 at h4
      have h1' : (z i : ℝ)-1 ≤ (⌊F x i/D⌋ : ℝ) := by exact_mod_cast h1
      have h2' : (⌊F x i/D⌋ : ℝ) ≤ (z i:ℝ)+1 := by exact_mod_cast h2
      have h3' : (z i : ℝ)-1 ≤ (⌊F y i/D⌋ : ℝ) := by exact_mod_cast h3
      have h4' : (⌊F y i/D⌋ : ℝ) ≤ (z i:ℝ)+1 := by exact_mod_cast h4
      have hxlo := h1'.trans (Int.floor_le (F x i/D))
      have hylo := h3'.trans (Int.floor_le (F y i/D))
      have hxhi : F x i/D ≤ (z i:ℝ)+2 := by linarith [Int.lt_floor_add_one (F x i/D)]
      have hyhi : F y i/D ≤ (z i:ℝ)+2 := by linarith [Int.lt_floor_add_one (F y i/D)]
      have hd : |F x i-F y i| ≤ 3*D := by
        apply abs_le.mpr
        have hxy : (F x i-F y i)/D ≤ 3 := by rw [sub_div]; linarith
        have hyx : (F y i-F x i)/D ≤ 3 := by rw [sub_div]; linarith
        constructor <;> linarith [(div_le_iff₀ hD).mp hxy,(div_le_iff₀ hD).mp hyx]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = _ := by simp [nsmul_eq_mul]

theorem near_pair_floorGrid_cluster {X J : Type*}
    [Fintype X] [DecidableEq X] [Fintype J]
    (μ : X → ℝ) (ν : X × X → ℝ) (F : X → J → ℝ) (D c ε : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (hD : 0 < D) (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ∀ A : Finset X, finitePairEventMass ν (fun x => x.1 ∈ A ∧ x.2 ∈ A) ≤
      (finiteSubsetMass μ A)^(1+c))
    (hnear : ε ≤ finitePairEventMass ν (fun x => (∑ i, (F x.1 i-F x.2 i)^2) ≤ D^2)) :
    ∃ A : Finset X, (ε/(3:ℝ)^Fintype.card J)^(1/c) ≤ finiteSubsetMass μ A ∧
      ∀ x ∈ A, ∀ y ∈ A, (∑ i, (F x i-F y i)^2) ≤ (Fintype.card J:ℝ)*(3*D)^2 := by
  let T := Finset.univ.image (floorGridIndex F D)
  obtain ⟨z,_,hz⟩ := finite_cluster_mass_of_cover μ ν hμ hμ1 hν T (floorGridCell F D)
    (fun x => (∑ i, (F x.1 i-F x.2 i)^2) ≤ D^2) (3^Fintype.card J) c ε
    (by positivity) hc hε (fun x => by
      have H := floorGrid_cover_multiplicity F D T x
      have HR := (Nat.cast_le (α := ℝ)).mpr H
      push_cast at HR
      convert HR using 2
      congr 1
      ext z
      simp only [Finset.mem_filter])
    (fun x hx => ⟨floorGridIndex F D x.1,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      floorGrid_close_pair F D hD x.1 x.2 hx⟩)
    (fun z _ => hsmall (floorGridCell F D z)) hnear
  exact ⟨floorGridCell F D z,hz,fun x hx y hy => floorGrid_diameter F D hD z x y hx hy⟩

end Green17
end

-- Green17/NoiseCollisionBound.lean
section
open scoped BigOperators
namespace Green17

theorem noisy_collision_le_independent {K : Type*} [Fintype K]
    (p P : K → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k ≤ 1)
    (hlocal : ∀ k, P k ≤ C*p k*√(p k)+r*p k) :
    ∑ k, P k ≤ C*√(√(∑ k, (p k)^2))+r := by
  let Q := ∑ k, (p k)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmax (k : K) : p k ≤ √Q := by
    apply (Real.le_sqrt (hp k) hQ).2
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ k)
  calc
    _ ≤ ∑ k, (C*p k*√(√Q)+r*p k) := by
      exact Finset.sum_le_sum fun k _ => (hlocal k).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax k))
          (mul_nonneg hC (hp k))) le_rfl)
    _ = (C*√(√Q)+r)*(∑ k, p k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_of_le_one_right (add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hr) hs

end Green17
end

-- Green17/ShiftedFloorHash.lean
section
namespace Green17
namespace ShiftedFloorHash

private theorem near_floor_pair_of_le (a b : ℝ) (hab : a ≤ b) (hnear : b - a ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  let k : ℤ := ⌊a⌋
  have ha₀ : (k : ℝ) ≤ a := Int.floor_le a
  have ha₁ : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  by_cases hb : b < (k : ℝ) + 1
  · left
    exact (Int.floor_eq_iff.mpr ⟨ha₀.trans hab, hb⟩ : ⌊b⌋ = k).symm
  · right
    have hb₀ : (k : ℝ) + 1 ≤ b := le_of_not_gt hb
    have hleft : ⌊a + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have hright : ⌊b + 1/2⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hleft, hright]

 
theorem near_floor_pair (a b : ℝ) (h : |a - b| ≤ 1/4) :
    ⌊a⌋ = ⌊b⌋ ∨ ⌊a + 1/2⌋ = ⌊b + 1/2⌋ := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  rcases le_total a b with hab | hba
  · exact near_floor_pair_of_le a b hab (by linarith)
  · exact (near_floor_pair_of_le b a hba hhi).imp Eq.symm Eq.symm

 
theorem dist_lt_of_floor_eq (a b t : ℝ) (h : ⌊a + t⌋ = ⌊b + t⌋) :
    |a - b| < 1 := by
  have ha₀ := Int.floor_le (a + t)
  have ha₁ := Int.lt_floor_add_one (a + t)
  have hb₀ := Int.floor_le (b + t)
  have hb₁ := Int.lt_floor_add_one (b + t)
  rw [h] at ha₀ ha₁
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

noncomputable def hash (width : ℝ) (shift : Bool) (a : ℝ) : ℤ :=
  ⌊a / width + if shift then 1/2 else 0⌋

theorem exists_hash_eq_of_dist_le (W a b : ℝ) (hW : 0 < W)
    (h : |a - b| ≤ W / 4) : ∃ s, hash W s a = hash W s b := by
  have hab : |a / W - b / W| ≤ 1/4 := by
    rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    linarith
  exact (near_floor_pair _ _ hab).elim
    (fun hh => ⟨false, by simpa [hash] using hh⟩)
    (fun hh => ⟨true, by simpa [hash] using hh⟩)

theorem dist_lt_of_hash_eq (W a b : ℝ) (hW : 0 < W) (s : Bool)
    (h : hash W s a = hash W s b) : |a - b| < W := by
  have hh := dist_lt_of_floor_eq (a / W) (b / W) (if s then 1/2 else 0) h
  rw [← sub_div, abs_div, abs_of_pos hW, div_lt_iff₀ hW, one_mul] at hh
  exact hh

end ShiftedFloorHash
end Green17
end

-- Green17/HashBucketPartition.lean
section
open scoped BigOperators
namespace Green17
namespace HashBucketPartition
open Classical

variable {X K : Type*} [Fintype X] [DecidableEq K]

noncomputable def bucket (f : X → K) (k : K) : Finset X :=
  Finset.univ.filter (fun x => f x = k)

theorem bucket_mass_sum (μ : X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f, finiteSubsetMass μ (bucket f k)) = ∑ x, μ x := by
  simp only [finiteSubsetMass, bucket, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem pair_collision_mass_sum (ν : X × X → ℝ) (f : X → K) :
    (∑ k ∈ Finset.univ.image f,
      finitePairEventMass ν (fun q => q.1 ∈ bucket f k ∧ q.2 ∈ bucket f k)) =
      finitePairEventMass ν (fun q => f q.1 = f q.2) := by
  simp only [finitePairEventMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : f q.1 = f q.2
  · rw [ite_eq_left h, Finset.sum_eq_single (f q.1)]
    · simp [bucket,h]
    · intro k _ hk
      simp [bucket, Ne.symm hk]
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro k _
    have hh : ¬ (f q.1 = k ∧ f q.2 = k) := fun ⟨h1,h2⟩ => h (h1.trans h2.symm)
    simp [bucket,hh]

theorem independent_bucket_mass (μ : X → ℝ) (A : Finset X) :
    finitePairEventMass (fun q : X × X => μ q.1 * μ q.2) (fun q => q.1 ∈ A ∧ q.2 ∈ A) =
      (finiteSubsetMass μ A)^2 := by
  simp only [finitePairEventMass, Fintype.sum_prod_type, finiteSubsetMass, pow_two,
    Finset.sum_mul_sum]
  have hh (x y : X) : (if x ∈ A ∧ y ∈ A then μ x * μ y else 0) =
      (if x ∈ A then μ x else 0) * (if y ∈ A then μ y else 0) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy]
  simp_rw [hh]
  rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_mul_sum]
  simp

 
theorem collision_bound_of_bucket_bound (μ : X → ℝ) (ν : X × X → ℝ)
    (f : X → K) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1)
    (hlocal : ∀ A : Finset X,
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) :
    finitePairEventMass ν (fun q => f q.1 = f q.2) ≤
      C * √(√(finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
        (fun q => f q.1 = f q.2))) + r := by
  let T := Finset.univ.image f
  let p (k : K) := finiteSubsetMass μ (bucket f k)
  let q (k : K) := finitePairEventMass ν (fun x => x.1 ∈ bucket f k ∧ x.2 ∈ bucket f k)
  have hp : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg fun x _ => hμ x
  have hsum : ∑ k : ↥T, p k ≤ 1 := by
    rw [Finset.sum_coe_sort]
    exact (bucket_mass_sum μ f).le.trans hμ1
  have h := noisy_collision_le_independent (fun k : ↥T => p k) (fun k : ↥T => q k)
    C r hC hr (fun k => hp k) hsum (fun k => hlocal (bucket f k))
  have htc : (∑ k : ↥T, (p k)^2) = ∑ k ∈ T, (p k)^2 := Finset.sum_coe_sort T (fun k => (p k)^2)
  rw [Finset.sum_coe_sort, htc] at h
  change (∑ k ∈ T, q k) ≤ C * √(√(∑ k ∈ T, (p k)^2)) + r at h
  have hq : (∑ k ∈ T, q k) = _ := pair_collision_mass_sum ν f
  have hps : (∑ k ∈ T, (p k)^2) =
      finitePairEventMass (fun x : X × X => μ x.1 * μ x.2) (fun x => f x.1 = f x.2) := by
    simp_rw [p, ← independent_bucket_mass μ]
    exact pair_collision_mass_sum _ f
  rwa [hq,hps] at h

end HashBucketPartition
end Green17
end

-- Green17/HashCollisionIntegration.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace HashCollisionIntegration
open Classical

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

noncomputable def massAt (ν : X × X → ℝ) (event : X × X → Set Ω) (g : Ω) : ℝ :=
  ∑ x, (event x).indicator (fun _ => ν x) g

theorem integrable_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) : Integrable (massAt ν event) P := by
  unfold massAt
  exact integrable_finsetSum _ fun x _ => (integrable_const (ν x)).indicator (hmeas x)

theorem integral_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) :
    (∫ z, massAt ν event z ∂P) = ∑ x, ν x * P.real (event x) := by
  unfold massAt
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_indicator_const _ (hmeas x), smul_eq_mul, mul_comm]
  · exact fun x _ => (integrable_const (ν x)).indicator (hmeas x)

 
theorem sqrt_sqrt_le_affine (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    √(√q) ≤ t + q / t^3 := by
  let u := √(√q)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu4 : u^4 = q := by
    calc
      u^4 = (u^2)^2 := by ring
      _ = q := by rw [show u^2 = √q from Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  by_cases h : u ≤ t
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hh : t^3 ≤ u^3 := pow_le_pow_left₀ ht.le (le_of_lt (lt_of_not_ge h)) 3
    have hmul := mul_le_mul_of_nonneg_left hh hu
    have H : u * t^3 ≤ q := hmul.trans (by rw [← hu4]; exact Eq.le (by ring))
    exact ((le_div_iff₀ (pow_pos ht _)).2 H).trans (le_add_of_nonneg_left ht.le)

theorem integral_collision_affine
    (ν μ : X × X → ℝ) (event : X × X → Set Ω) (hmeas : ∀ x, MeasurableSet (event x))
    (C r t : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (hμ : ∀ x, 0 ≤ μ x)
    (hpoint : ∀ g, massAt ν event g ≤ C * √(√(massAt μ event g)) + r) :
    (∑ x, ν x * P.real (event x)) ≤
      C * t + r + (C / t^3) * (∑ x, μ x * P.real (event x)) := by
  have hnon (g : Ω) : 0 ≤ massAt μ event g := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : g ∈ event x <;> simp [Set.indicator,hx,hμ]
  have hpt (g : Ω) : massAt ν event g ≤ (C*t+r) + (C/t^3) * massAt μ event g := by
    have hh := mul_le_mul_of_nonneg_left (sqrt_sqrt_le_affine _ _ (hnon g) ht) hC
    apply (hpoint g).trans
    calc
      _ ≤ C * (t + massAt μ event g / t^3) + r := add_le_add_left hh r
      _ = _ := by ring
  have hiν := integrable_massAt P ν event hmeas
  have hiμ := integrable_massAt P μ event hmeas
  have h := integral_mono hiν ((integrable_const (C*t+r)).add (hiμ.const_mul (C/t^3))) hpt
  change (∫ z, massAt ν event z ∂P) ≤ (∫ z, (C*t+r) + (C/t^3) * massAt μ event z ∂P) at h
  rw [integral_add (integrable_const _) (hiμ.const_mul _), integral_const_mul,
    integral_const, integral_massAt P ν event hmeas,
    integral_massAt P μ event hmeas] at h
  simpa [Measure.real, measure_univ] using h

end HashCollisionIntegration
end Green17
end

-- Green17/GaussianHashNear.lean
section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Real
namespace Green17
namespace GaussianHash

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

 
theorem stdGaussian_inner_tail (x : E) (c : ℝ) (hc : 0 < c) :
    stdGaussian E {g | c ≤ |(innerSL ℝ x) g|} ≤
      ENNReal.ofReal (‖x‖^2 / c^2) := by
  have h := meas_ge_le_variance_div_sq
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ x) 2 (by simp)) hc
  rw [variance_dual_stdGaussian, innerSL_apply_norm, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero] using h

 
theorem stdGaussian_inner_near (x : E) (D : ℝ) (hx : ‖x‖ ≤ D) :
    ENNReal.ofReal (3/4 : ℝ) ≤
      stdGaussian E {g | |(innerSL ℝ x) g| ≤ 2 * max 1 D} := by
  let c := 2 * max 1 D
  let s : Set E := {g | |(innerSL ℝ x) g| ≤ c}
  have hM : 0 < max 1 D := zero_lt_one.trans_le (le_max_left ..)
  have hc : 0 < c := mul_pos (by norm_num) hM
  have htail : stdGaussian E sᶜ ≤ ENNReal.ofReal (1/4 : ℝ) := by
    refine (measure_mono ?_).trans ((stdGaussian_inner_tail x c hc).trans ?_)
    · intro g hg
      change ¬ |(innerSL ℝ x) g| ≤ c at hg
      exact (lt_of_not_ge hg).le
    · apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hc)).2
      have hnorm := pow_le_pow_left₀ (norm_nonneg x) (hx.trans (le_max_right (1 : ℝ) D)) 2
      dsimp only [c]
      nlinarith
  have havg : (1 : ℝ≥0∞) ≤ stdGaussian E s + ENNReal.ofReal (1/4 : ℝ) := by
    calc
      _ = stdGaussian E (s ∪ sᶜ) := by simp
      _ ≤ stdGaussian E s + stdGaussian E sᶜ := measure_union_le _ _
      _ ≤ _ := add_le_add_right htail _
  change ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E s
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1/4 : ℝ)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  convert havg using 1
  norm_num

 
theorem stdGaussian_near_collision_sum (x y : E) (D : ℝ) (hxy : ‖x-y‖ ≤ D) :
    let W := 8 * max 1 D
    let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
        ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
    ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E (C false) + stdGaussian E (C true) := by
  dsimp only
  let W := 8 * max 1 D
  let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
    ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  refine (stdGaussian_inner_near (x-y) D hxy).trans
    ((measure_mono (t := C false ∪ C true) ?_).trans (measure_union_le _ _))
  intro g hg
  change |(innerSL ℝ (x-y)) g| ≤ _ at hg
  rw [map_sub, sub_apply] at hg
  have hd : |(innerSL ℝ x) g - (innerSL ℝ y) g| ≤ W / 4 := by
    rw [show W / 4 = 2 * max 1 D by dsimp only [W]; ring]
    exact hg
  obtain ⟨b,hb⟩ := ShiftedFloorHash.exists_hash_eq_of_dist_le W _ _ hW hd
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

omit [FiniteDimensional ℝ E] in
theorem measurable_projected_hash (x : E) (W : ℝ) (b : Bool) :
    Measurable (fun g => ShiftedFloorHash.hash W b ((innerSL ℝ x) g)) := by
  have floorMeas : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun z => by
      simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact floorMeas.comp (by
    change Measurable fun g => (innerSL ℝ x) g / W + (if b then 1/2 else 0)
    exact ((innerSL ℝ x).continuous.measurable.div_const W).add_const _)

omit [FiniteDimensional ℝ E] in
theorem measurableSet_projected_collision (x y : E) (W : ℝ) (b : Bool) :
    MeasurableSet {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
      ShiftedFloorHash.hash W b ((innerSL ℝ y) g)} :=
  measurableSet_eq_fun (measurable_projected_hash x W b) (measurable_projected_hash y W b)

theorem stdGaussian_near_collision_average (x y : E) (D : ℝ) (hxy : ‖x-y‖ ≤ D) :
    let W := 8 * max 1 D
    let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
        ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
    ENNReal.ofReal (3/8 : ℝ) ≤
      ENNReal.ofReal (1/2 : ℝ) * (stdGaussian E (C false) + stdGaussian E (C true)) := by
  dsimp only
  calc
    _ = ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (3/4 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := by
      gcongr
      exact stdGaussian_near_collision_sum x y D hxy

end GaussianHash
end Green17
end

-- Green17/GaussianHashCluster.lean
section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace Green17
namespace GaussianHash
open Classical

theorem near_pairs_of_noisy_pairs_of_bucket_bound
    (D C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (f : X → E) (μ : X → ℝ) (ν : X × X → ℝ) (r : ℝ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x ≤ 1) → (∀ x, 0 ≤ ν x) →
        0 ≤ r → r ≤ ε / 16 →
        (∀ A : Finset X, finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
          C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A) →
        ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (fun q : X × X => μ q.1 * μ q.2)
          (fun q => ‖f q.1 - f q.2‖ ≤ R) := by
  let t := ε / (16 * (C+1))
  have ht : 0 < t := div_pos hε (by positivity)
  let K := C / t^3
  have hK : 0 ≤ K := div_nonneg hC (by positivity)
  let W := 8 * max 1 D
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  let u := ε / (16 * (K+1))
  have hu : 0 < u := div_pos hε (by positivity)
  let R := (2*W)/(√(2*Real.pi)*u)
  have hR : 0 < R := by
    dsimp only [R]
    exact div_pos (by positivity) (by positivity [Real.pi_pos])
  refine ⟨R, hR, u, hu, ?_⟩
  intro X E _ _ _ _ _ _ f μ ν r hμ hμ1 hν hr hrε hlocal hnear
  let P := stdGaussian E
  let qμ (x : X × X) := μ x.1 * μ x.2
  have hqμ (x : X × X) : 0 ≤ qμ x := mul_nonneg (hμ _) (hμ _)
  let fhash (s : Bool) (g : E) (x : X) := ShiftedFloorHash.hash W s ((innerSL ℝ (f x)) g)
  let ev (s : Bool) (x : X × X) : Set E := {g | fhash s g x.1 = fhash s g x.2}
  have hmeas (s : Bool) (x : X × X) : MeasurableSet (ev s x) :=
    measurableSet_projected_collision _ _ W s
  let avg (μ' : X × X → ℝ) (s : Bool) : ℝ := ∑ x, μ' x * P.real (ev s x)
  have heq (s : Bool) (g : E) (m : X × X → ℝ) :
      HashCollisionIntegration.massAt m (ev s) g =
        finitePairEventMass m (fun x => fhash s g x.1 = fhash s g x.2) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : fhash s g x.1 = fhash s g x.2 <;> simp [Set.indicator, ev, hx]
  have hpoint (s : Bool) (g : E) :
      HashCollisionIntegration.massAt ν (ev s) g ≤
        C * √(√(HashCollisionIntegration.massAt qμ (ev s) g)) + r := by
    rw [heq, heq]
    exact HashBucketPartition.collision_bound_of_bucket_bound μ ν (fhash s g) C r hC hr hμ hμ1 hlocal
  have hupper (s : Bool) : avg ν s ≤ C*t+r+K*(avg qμ s) :=
    HashCollisionIntegration.integral_collision_affine P ν qμ (ev s) (hmeas s)
      C r t hC ht hqμ (hpoint s)
  have hnear' (x : X × X) (hx : ‖f x.1 - f x.2‖ ≤ D) :
      (3/4 : ℝ) ≤ P.real (ev false x) + P.real (ev true x) := by
    have hh := stdGaussian_near_collision_sum (f x.1) (f x.2) D hx
    dsimp only at hh
    change ENNReal.ofReal (3/4 : ℝ) ≤ P (ev false x) + P (ev true x) at hh
    have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hh
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh'
    exact hh'
  have hfar (s : Bool) (x : X × X) (hx : R ≤ ‖f x.1 - f x.2‖) :
      P.real (ev s x) ≤ u := by
    have hh := stdGaussian_hash_far_collision_le (f x.1) (f x.2) W
      (if s then 1/2 else 0) R hW hR hx
    change P (ev s x) ≤ _ at hh
    have hden : 0 < √(2*Real.pi) := Real.sqrt_pos.2 (by positivity [Real.pi_pos])
    have hval : (2*W)/(√(2*Real.pi)*R) = u := by
      dsimp only [R]
      field_simp [hden.ne', hW.ne', hu.ne']
    rw [hval] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hu.le)
  have Hnear : ε * (3/4) ≤ avg ν false + avg ν true := by
    apply (mul_le_mul_of_nonneg_right hnear (by norm_num)).trans
    unfold finitePairEventMass avg
    rw [Finset.sum_add_distrib |>.symm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ‖f x.1 - f x.2‖ ≤ D
    · simp only [hx, ite_true, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hnear' x hx) (hν x)
    · simp only [hx, ite_false, zero_mul]
      exact add_nonneg (mul_nonneg (hν x) ENNReal.toReal_nonneg)
        (mul_nonneg (hν x) ENNReal.toReal_nonneg)
  let M := finitePairEventMass qμ (fun x => ‖f x.1 - f x.2‖ ≤ R)
  have hqsum : ∑ x, qμ x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [qμ, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 : 0 ≤ ∑ x, μ x := Finset.sum_nonneg fun x _ => hμ x
    exact (mul_le_of_le_one_right h0 hμ1).trans hμ1
  have Hfar (s : Bool) : avg qμ s ≤ M+u := by
    calc
      _ ≤ ∑ x, ((if ‖f x.1 - f x.2‖ ≤ R then qμ x else 0) + qμ x * u) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : ‖f x.1 - f x.2‖ ≤ R
        · have hp : P.real (ev s x) ≤ 1 := by
            simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
              (prob_le_one (μ := P) (s := ev s x))
          exact (mul_le_of_le_one_right (hqμ x) hp).trans (by simpa [hx] using mul_nonneg (hqμ x) hu.le)
        · simp only [hx, ite_false, zero_add]
          exact mul_le_mul_of_nonneg_left (hfar s x (le_of_not_ge hx)) (hqμ x)
      _ ≤ M+u := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        apply add_le_add_right
        exact (mul_le_mul_of_nonneg_right hqsum hu.le).trans_eq (one_mul _)
  have hCt : C*t ≤ ε/16 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (C + 1))]
    nlinarith
  have hKu : K*u ≤ ε/16 := by
    dsimp only [u]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (K + 1))]
    nlinarith
  have H (s : Bool) : avg ν s ≤ C*t+r+K*(M+u) :=
    (hupper s).trans (by gcongr; exact Hfar s)
  by_contra! hfail
  change M < u at hfail
  have hmul := mul_le_mul_of_nonneg_left hfail.le hK
  nlinarith [H false,H true]

end GaussianHash
end Green17
end

-- Green17/BiasedBitNoiseModes.lean
section
open scoped BigOperators
namespace Green17

noncomputable def biasedBitScore (p : ℝ) (k x : Bool) : ℝ :=
  if k then (realBit x-p)/√(p*(1-p)) else 1

theorem biasedBitScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (k l : Bool) :
    (∑ x, bernoulliBitMass p x * (biasedBitScore p k x * biasedBitScore p l x)) =
      if k=l then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : (√(p*(1-p)))^2 = p*(1-p) := Real.sq_sqrt hpq.le
  cases k <;> cases l
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,one_mul,mul_one, Bool.true_eq_false]
  · ring
  · field_simp; ring
  · field_simp; ring
  · rw [← pow_two,← pow_two,div_pow,div_pow,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring

theorem biasedBitScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) (k x : Bool) :
    (∑ y, bitNoiseKernel p θ x y * biasedBitScore p k y) =
      (if k then θ else 1)*biasedBitScore p k x := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  cases k <;> cases x <;>
    simp [biasedBitScore,bitNoiseKernel,bernoulliBitMass,realBit] <;>
    field_simp <;> ring

noncomputable def biasedWordScore (p : ℝ) {n : ℕ}
    (k x : Fin n → Bool) : ℝ := ∏ i, biasedBitScore p (k i) (x i)

def biasedWordDegree {n : ℕ} (k : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => k i = true).card

theorem biasedWordScore_orthogonal (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    {n : ℕ} (k l : Fin n → Bool) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (biasedWordScore p k x * biasedWordScore p l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bernoulliBitMass p x *
    (biasedBitScore p (k i) x * biasedBitScore p (l i) x))]
  simp only [biasedBitScore_orthogonal p hp hp1]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem biasedWordScore_noise (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (k x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * biasedWordScore p k y) =
      θ^biasedWordDegree k * biasedWordScore p k x := by
  simp only [tensorWordNoise,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => bitNoiseKernel p θ (x i) y * biasedBitScore p (k i) y)]
  simp only [biasedBitScore_noise p θ hp hp1,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = true then θ else 1) = _
  rw [Finset.prod_ite]
  simp [biasedWordDegree]

theorem biasedBitScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (x y : Bool) :
    (∑ k, bernoulliBitMass p y*(biasedBitScore p k x * biasedBitScore p k y)) =
      if x=y then 1 else 0 := by
  have hpq : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : √(p*(1-p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  have hs2 : √(p*(1-p))*√(p*(1-p)) = p*(1-p) := Real.mul_self_sqrt hpq.le
  cases x <;> cases y
  all_goals
    simp only [Fintype.sum_bool,biasedBitScore,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,
      ite_false,zero_sub,mul_one, Bool.true_eq_false]
    rw [div_mul_div_comm,hs2]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring

theorem biasedWordScore_complete (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (x y : Fin n → Bool) :
    (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,biasedWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => bernoulliBitMass p (y i) *
    (biasedBitScore p k (x i) * biasedBitScore p k (y i)))]
  simp only [biasedBitScore_complete p hp hp1]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def biasedWordCoeff (p : ℝ) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (k : Fin n → Bool) : ℝ :=
  ∑ x, tensorWordMass (bernoulliBitMass p) x * f x * biasedWordScore p k x

theorem biasedWordScore_expansion (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ k, biasedWordCoeff p f k * biasedWordScore p k x := by
  classical
  symm
  unfold biasedWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (bernoulliBitMass p) y *
      (biasedWordScore p k x * biasedWordScore p k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [biasedWordScore_complete p hp hp1]

theorem biasedWordCoeff_parseval (p : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2) = ∑ k, (biasedWordCoeff p f k)^2 := by
  classical
  let c := biasedWordCoeff p f
  let u := tensorWordMass (n := n) (bernoulliBitMass p)
  let φ := biasedWordScore (n := n) p
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← biasedWordScore_expansion p hp hp1 f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl

theorem biasedWordNoise_expansion (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y) =
      ∑ k, (θ^biasedWordDegree k * biasedWordCoeff p f k) * biasedWordScore p k x := by
  let c := biasedWordCoeff p f
  let K := tensorWordNoise (n := n) (bitNoiseKernel p θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * biasedWordScore p k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← biasedWordScore_expansion p hp hp1 f y]
    _ = ∑ k, c k * ∑ y, K x y * biasedWordScore p k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,biasedWordScore_noise p θ hp hp1]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring

theorem biasedWordNoise_bilinear (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f g : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x * f x *
      (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * g y)) =
      ∑ k, θ^biasedWordDegree k * biasedWordCoeff p f k * biasedWordCoeff p g k := by
  simp_rw [biasedWordNoise_expansion p θ hp hp1 g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold biasedWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Green17
end

-- Green17/BiasedBitSmallSet.lean
section
open scoped BigOperators
namespace Green17
open Classical

private theorem weighted_indicator_fourth {X : Type*} [Fintype X]
    (w : X → ℝ) (A : X → Prop) (h : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let μ := ∑ x, if A x then w x else 0
    |∑ x, (if A x then w x else 0) * h x|^4 ≤ μ^3 * ∑ x, w x * (h x)^4 := by
  dsimp only
  let v (x : X) := if A x then w x else 0
  let μ := ∑ x, v x
  let H₂ := ∑ x, v x*(h x)^2
  let H₄ := ∑ x, w x*(h x)^4
  let H := ∑ x, v x*|h x|
  have hv (x : X) : 0 ≤ v x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hva (x : X) : v x ≤ w x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => hv x
  have h₂n : 0 ≤ H₂ := Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sq_nonneg _)
  have h₁ : H^2 ≤ H₂*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => |h x|)
      (fun x => (h x)^2) (fun _ => 1) (fun x _ => hv x) (fun _ _ => abs_nonneg _)
      (fun _ _ => sq_nonneg _) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [sq_abs,mul_one])
    simpa only [H,H₂,μ,mul_one] using hcs
  have h₂ : H₂^2 ≤ H₄*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => (h x)^2)
      (fun x => (h x)^4) (fun _ => 1) (fun x _ => hv x) (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [← pow_mul,mul_one])
    simp only [mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hva x) (by positivity)) hμ)
  have habs : |∑ x, v x * h x| ≤ H := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)])
  calc
    _ ≤ H^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = (H^2)^2 := by ring
    _ ≤ (H₂*μ)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = H₂^2*μ^2 := by ring
    _ ≤ (H₄*μ)*μ^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

private theorem smoothedBool_indicator_energy (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hQ : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∑ x, tensorWordMass (bernoulliBitMass p) x *
        (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2)^2)
    {n : ℕ} (A : (Fin n → Bool) → Prop) :
    let w := tensorWordMass (n := n) (bernoulliBitMass p)
    let μ := ∑ x, if A x then w x else 0
    let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
    (∑ x, w x * (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^2) ≤ μ*√μ := by
  dsimp only
  let w := tensorWordMass (n := n) (bernoulliBitMass p)
  let μ := ∑ x, if A x then w x else 0
  let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
  let T (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :=
    ∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * g y
  let g := T f
  let E := ∑ x, w x * (g x)^2
  have hw (x : Fin n → Bool) : 0 ≤ w x := by
    apply Finset.prod_nonneg
    intro i _
    cases x i with
    | false => exact sub_nonneg.mpr hp1.le
    | true => exact hp.le
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl
  have hEq : E = ∑ x, (if A x then w x else 0) * T g x := by
    have hg := biasedWordNoise_bilinear p θ hp hp1 g f
    have hf := biasedWordNoise_bilinear p θ hp hp1 f g
    change (∑ x, w x*g x*g x) = _ at hg
    change (∑ x, w x*f x*T g x) = _ at hf
    calc
      _ = ∑ x, w x*g x*g x := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, θ^biasedWordDegree k * biasedWordCoeff p g k * biasedWordCoeff p f k := hg
      _ = ∑ x, w x*f x*T g x := by
        rw [hf]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : A x <;> simp [f,hx,w]
  have h := weighted_indicator_fourth w A (T g) hw
  change |∑ x, (if A x then w x else 0) * T g x|^4 ≤ μ^3 * _ at h
  rw [← hEq] at h
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [abs_of_nonneg hE] at h
  have hh : E^4 ≤ μ^3*E^2 := h.trans
    (mul_le_mul_of_nonneg_left (hQ n g) (pow_nonneg hμ _))
  change E ≤ μ*√μ
  by_cases hE0 : E = 0
  · rw [hE0]
    exact mul_nonneg hμ (Real.sqrt_nonneg _)
  · have hE2 : 0 < E^2 := sq_pos_of_pos (lt_of_le_of_ne hE (Ne.symm hE0))
    have h₂ : E^2 ≤ μ^3 := (mul_le_mul_iff_left₀ hE2).mp (by nlinarith only [hh])
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hμ (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hμ]
    nlinarith only [h₂]

theorem biasedWordNoise_coeff (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (k : Fin n → Bool) :
    biasedWordCoeff p (fun x => ∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y) k =
      θ^biasedWordDegree k * biasedWordCoeff p f k := by
  classical
  let u := tensorWordMass (n := n) (bernoulliBitMass p)
  let φ := biasedWordScore (n := n) p
  let c := biasedWordCoeff p f
  unfold biasedWordCoeff
  simp_rw [biasedWordNoise_expansion p θ hp hp1 f]
  change (∑ x, u x * (∑ j, (θ^biasedWordDegree j*c j)*φ j x)*φ k x) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (θ^biasedWordDegree j*c j)*(∑ x, u x*(φ j x*φ k x)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [u,φ,c,biasedWordScore_orthogonal p hp hp1]
      rw [← Finset.mul_sum]
      rfl

private theorem biasedWordNoise_energy (p θ : ℝ) (hp : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, tensorWordMass (bernoulliBitMass p) x *
      (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^2) =
      ∑ k, (θ^biasedWordDegree k)^2 * (biasedWordCoeff p f k)^2 := by
  rw [biasedWordCoeff_parseval p hp hp1]
  simp only [biasedWordNoise_coeff p θ hp hp1, mul_pow]

 
theorem exists_biasedBit_bucket_bound (p ell r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hell : 0 ≤ ell) (hell1 : ell < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : (Fin n → Bool) → Prop),
      let w := tensorWordMass (n := n) (bernoulliBitMass p)
      let μ := ∑ x, if A x then w x else 0
      (∑ x, ∑ y, if A x ∧ A y then
        w x * tensorWordNoise (bitNoiseKernel p ell) x y else 0) ≤ C*μ*√μ+r*μ := by
  classical
  obtain ⟨θ,hθ,hθ1,Hθ⟩ := exists_biasedBit_tensorQuartic p hp hp1
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ell^d < r := exists_pow_lt_of_lt_one hr hell1
  let C := ((θ^d)^2)⁻¹
  have hθd : 0 < (θ^d)^2 := sq_pos_of_pos (pow_pos hθ _)
  have hC : 0 < C := inv_pos.mpr hθd
  refine ⟨C,hC,?_⟩
  intro n A
  dsimp only
  let w := tensorWordMass (n := n) (bernoulliBitMass p)
  let f (x : Fin n → Bool) : ℝ := if A x then 1 else 0
  let μ := ∑ x, if A x then w x else 0
  let c := biasedWordCoeff p f
  have hP : (∑ k, (c k)^2) = μ := by
    rw [← biasedWordCoeff_parseval p hp hp1 f]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [f,hx,w]
  have hθE := smoothedBool_indicator_energy p θ hp hp1 Hθ A
  dsimp only at hθE
  rw [biasedWordNoise_energy p θ hp hp1] at hθE
  have hlower (k : Fin n → Bool) (hk : biasedWordDegree k ≤ d) :
      1 ≤ C*(θ^biasedWordDegree k)^2 := by
    have H := pow_le_pow_of_le_one hθ.le hθ1.le hk
    have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) H 2
    exact (show 1 = C*(θ^d)^2 by exact (inv_mul_cancel₀ hθd.ne').symm).le.trans
      (mul_le_mul_of_nonneg_left hsq hC.le)
  have hhigh (k : Fin n → Bool) (hk : ¬ biasedWordDegree k ≤ d) :
      ell^biasedWordDegree k ≤ r :=
    (pow_le_pow_of_le_one hell hell1.le (by omega : d ≤ biasedWordDegree k)).trans hd.le
  have hsum : (∑ k, ell^biasedWordDegree k*(c k)^2) ≤
      C*(∑ k, (θ^biasedWordDegree k)^2*(c k)^2)+r*(∑ k, (c k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : biasedWordDegree k ≤ d
    · have hg := (pow_le_one₀ hell hell1.le (n := biasedWordDegree k)).trans (hlower k hk)
      have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg (c k))
      nlinarith [mul_nonneg hr.le (sq_nonneg (c k))]
    · have hb := mul_le_mul_of_nonneg_right (hhigh k hk) (sq_nonneg (c k))
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (θ^biasedWordDegree k)) (sq_nonneg (c k)))]
  calc
    _ = ∑ x, w x*f x*(∑ y, tensorWordNoise (bitNoiseKernel p ell) x y*f y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : A x <;> by_cases hy : A y <;> simp [f,hx,hy,w]
    _ = ∑ k, ell^biasedWordDegree k*(c k)^2 := by
      rw [biasedWordNoise_bilinear p ell hp hp1]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    _ ≤ _ := hsum.trans (by
      rw [hP]
      exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθE hC.le) le_rfl)

end Green17
end

-- Green17/BiasedNearPairTransfer.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

noncomputable def biasedWordPairMass (p ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * tensorWordNoise (bitNoiseKernel p ℓ) q.1 q.2

noncomputable def independentWordPairMass (p : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * bernoulliWordMass p q.2

theorem bernoulliWordMass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (x : Fin n → Bool) : 0 ≤ bernoulliWordMass p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [bernoulliBitMass,hp,hp1]

theorem biasedWordPairMass_nonneg (p ℓ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ} (q : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ biasedWordPairMass p ℓ q := by
  apply mul_nonneg (bernoulliWordMass_nonneg p hp hp1 _)
  apply Finset.prod_nonneg
  intro i _
  unfold bitNoiseKernel
  apply add_nonneg
  · split <;> simp [hℓ]
  · apply mul_nonneg (sub_nonneg.mpr hℓ1)
    cases q.2 i <;> simp [bernoulliBitMass,hp,hp1]

 
theorem qualitative_biased_near_pair_transfer
    (p ℓ D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Bool) → E),
        ε ≤ finitePairEventMass (biasedWordPairMass p ℓ) (fun q => ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentWordPairMass p) (fun q => ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨C,hC,hsmall⟩ := exists_biasedBit_bucket_bound p ℓ r hp hp1 hℓ hℓ1 hr
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f hnear
  refine H f (bernoulliWordMass p) (biasedWordPairMass p ℓ) r
    (bernoulliWordMass_nonneg p hp.le hp1.le) (bernoulliWordMass_total p).le
    (biasedWordPairMass_nonneg p ℓ hp.le hp1.le hℓ hℓ1.le) hr.le le_rfl ?_ hnear
  intro A
  have H' := hsmall n (fun x => x ∈ A)
  dsimp only at H'
  have hwd : ∀ x : Fin n → Bool, tensorWordMass (bernoulliBitMass p) x = bernoulliWordMass p x :=
    fun _ => rfl
  simp only [hwd] at H'
  have hm : (∑ x, if x ∈ A then bernoulliWordMass p x else 0) =
      finiteSubsetMass (bernoulliWordMass p) A := by
    rw [← Finset.sum_filter]
    unfold finiteSubsetMass
    congr 1
    ext x
    simp
  rw [hm] at H'
  convert H' using 1
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hh : x ∈ A ∧ y ∈ A <;> simp [hh,biasedWordPairMass]

end Green17
end

-- Green17/BiasedVotePath.lean
section
open scoped BigOperators
namespace Green17

theorem biasedBit_detailed_balance (p ℓ : ℝ) (x y : Bool) :
    bernoulliBitMass p x * bitNoiseKernel p ℓ x y =
      bernoulliBitMass p y * bitNoiseKernel p ℓ y x := by
  cases x <;> cases y <;> simp [bernoulliBitMass,bitNoiseKernel] <;> ring

theorem biasedWord_detailed_balance (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    bernoulliWordMass p x * tensorWordNoise (bitNoiseKernel p ℓ) x y =
      bernoulliWordMass p y * tensorWordNoise (bitNoiseKernel p ℓ) y x := by
  simp only [bernoulliWordMass,tensorWordNoise,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => biasedBit_detailed_balance p ℓ _ _)

theorem biasedBit_kernel_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) : 0 < bitNoiseKernel p ℓ x y := by
  apply add_pos_of_nonneg_of_pos
  · split <;> simp [hℓ]
  · apply mul_pos (sub_pos.mpr hℓ1)
    cases y <;> simp [bernoulliBitMass,hp,hp1]

theorem biasedBit_kernel_total (p ℓ : ℝ) (x : Bool) :
    (∑ y, bitNoiseKernel p ℓ x y) = 1 := by
  cases x <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

theorem biasedWord_kernel_total (p ℓ : ℝ) {n : ℕ} (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) = 1 := by
  rw [show (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) =
    ∑ y : Fin n → Bool, ∏ i, bitNoiseKernel p ℓ (x i) (y i) from rfl]
  rw [← Fintype.prod_sum]
  simp only [biasedBit_kernel_total, Finset.prod_const_one]

theorem biasedWord_two_edges_reorient (p ℓ : ℝ) {n : ℕ} (a b c : Fin n → Bool) :
    bernoulliWordMass p a * tensorWordNoise (bitNoiseKernel p ℓ) a b *
        tensorWordNoise (bitNoiseKernel p ℓ) a c =
      bernoulliWordMass p b * tensorWordNoise (bitNoiseKernel p ℓ) b a *
        tensorWordNoise (bitNoiseKernel p ℓ) a c := by rw [biasedWord_detailed_balance p ℓ a b]

theorem biasedWord_three_edges_reorient (p ℓ : ℝ) {n : ℕ} (a a' b b' : Fin n → Bool) :
    bernoulliWordMass p a * tensorWordNoise (bitNoiseKernel p ℓ) a a' *
        tensorWordNoise (bitNoiseKernel p ℓ) a b *
        tensorWordNoise (bitNoiseKernel p ℓ) a' b' =
      bernoulliWordMass p b * tensorWordNoise (bitNoiseKernel p ℓ) b a *
        tensorWordNoise (bitNoiseKernel p ℓ) a a' *
        tensorWordNoise (bitNoiseKernel p ℓ) a' b' := by
  rw [mul_assoc (bernoulliWordMass p a), mul_comm (tensorWordNoise (bitNoiseKernel p ℓ) a a'),
    ← mul_assoc, biasedWord_detailed_balance p ℓ a b]

end Green17
end

-- Green17/BiasedVoteBridge.lean
section
open scoped BigOperators
namespace Green17
namespace VoteBridge

noncomputable def localTwo (p ℓ : ℝ) (x a y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a * bitNoiseKernel p ℓ a y

noncomputable def localThree (p ℓ : ℝ) (x : Bool) (a : Bool × Bool) (y : Bool) : ℝ :=
  bitNoiseKernel p ℓ x a.1 * bitNoiseKernel p ℓ a.1 a.2 * bitNoiseKernel p ℓ a.2 y

theorem localTwo_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localTwo p ℓ x a y) = bitNoiseKernel p (ℓ^2) x y := by
  cases x <;> cases y <;> simp [localTwo, bitNoiseKernel, bernoulliBitMass] <;> ring

theorem localThree_total (p ℓ : ℝ) (x y : Bool) :
    (∑ a, localThree p ℓ x a y) = bitNoiseKernel p (ℓ^3) x y := by
  rw [Fintype.sum_prod_type]
  cases x <;> cases y <;> simp [localThree, bitNoiseKernel, bernoulliBitMass] <;> ring

noncomputable def localCond {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x : Bool) (a : S) (y : Bool) : ℝ :=
  F x a y / ∑ u, F x u y

noncomputable def wordRaw {S : Type*} {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  ∏ i, F (x i) (a i) (y i)

noncomputable def wordCond {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x : Fin n → Bool) (a : Fin n → S) (y : Fin n → Bool) : ℝ :=
  wordRaw F x a y / ∑ u, wordRaw F x u y

 
theorem wordRaw_total {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) :
    (∑ a, wordRaw F x a y) = ∏ i, ∑ a, F (x i) a (y i) := by
  exact (Fintype.prod_sum (fun i a => F (x i) a (y i))).symm

 
theorem wordCond_eq_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (a : Fin n → S) :
    wordCond F x a y = ∏ i, localCond F (x i) (a i) (y i) := by
  unfold wordCond
  rw [wordRaw_total]
  unfold wordRaw localCond
  rw [Finset.prod_div_distrib]

theorem localCond_total {S : Type*} [Fintype S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (h : (∑ a, F x a y) ≠ 0) :
    (∑ a, localCond F x a y) = 1 := by
  unfold localCond
  rw [← Finset.sum_div, div_self h]

theorem wordCond_total {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (h : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a, wordCond F x a y) = 1 := by
  simp_rw [wordCond_eq_prod]
  rw [← Fintype.prod_sum (fun i a => localCond F (x i) a (y i))]
  simp only [localCond_total _ _ _ (h _), Finset.prod_const_one]

 
theorem wordRaw_two {n : ℕ} (p ℓ : ℝ) (x a y : Fin n → Bool) :
    wordRaw (localTwo p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x a *
        tensorWordNoise (bitNoiseKernel p ℓ) a y := by
  simp [wordRaw, localTwo, tensorWordNoise, Finset.prod_mul_distrib]

 
theorem wordRaw_three {n : ℕ} (p ℓ : ℝ) (x y : Fin n → Bool) (a : Fin n → Bool × Bool) :
    wordRaw (localThree p ℓ) x a y =
      tensorWordNoise (bitNoiseKernel p ℓ) x (fun i => (a i).1) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).1) (fun i => (a i).2) *
        tensorWordNoise (bitNoiseKernel p ℓ) (fun i => (a i).2) y := by
  simp [wordRaw, localThree, tensorWordNoise, Finset.prod_mul_distrib]

theorem localTwo_on (p ℓ : ℝ) :
    localCond (localTwo p ℓ) true true true =
      (ℓ + (1-ℓ)*p)^2 / (ℓ^2 + (1-ℓ^2)*p) := by
  rw [localCond, localTwo_total]
  simp [localTwo, bitNoiseKernel, bernoulliBitMass, pow_two]

theorem localThree_on (p ℓ : ℝ) :
    localCond (localThree p ℓ) true (true,true) true =
      (ℓ + (1-ℓ)*p)^3 / (ℓ^3 + (1-ℓ^3)*p) := by
  rw [localCond, localThree_total]
  simp [localThree, bitNoiseKernel, bernoulliBitMass, pow_succ]

theorem localTwo_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localTwo p ℓ x a y := by
  rw [localTwo_total]
  exact biasedBit_kernel_pos p _ hp hp1 (sq_nonneg _) (by nlinarith) x y

theorem localThree_endpoint_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) :
    0 < ∑ a, localThree p ℓ x a y := by
  rw [localThree_total]
  exact biasedBit_kernel_pos p _ hp hp1 (pow_nonneg hℓ _) (pow_lt_one₀ hℓ hℓ1 (by decide)) x y

 
theorem wordCond_cancel_initial {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (a : Fin n → S)
    (c : ℝ) (hc : c ≠ 0) :
    (c * wordRaw F x a y) / (∑ u, c * wordRaw F x u y) =
      wordCond F x a y := by
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc, wordCond]

 
theorem wordCond_event_prod {S : Type*} [Fintype S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool)
    (test : Fin n → S → Prop) [∀ i u, Decidable (test i u)] :
    (∑ a : Fin n → S, if ∀ i, test i (a i) then wordCond F x a y else 0) =
      ∏ i : Fin n, ∑ u : S, if test i u then localCond F (x i) u (y i) else 0 := by
  let f (i : Fin n) (u : S) := if test i u then localCond F (x i) u (y i) else 0
  rw [Fintype.prod_sum f]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : ∀ i, test i (a i)
  · rw [ite_eq_left he, wordCond_eq_prod]
    simp [f, he]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right (fun h => hi (h i))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, hi]

 
theorem wordCond_selected_choice {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (J : Finset (Fin n)) (u : S)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if ∀ i ∈ J, a i = u then wordCond F x a y else 0) =
      (localCond F true u true)^J.card := by
  rw [wordCond_event_prod F x y (fun i z => i ∈ J → z = u)]
  have h (i : Fin n) :
      (∑ a : S, if i ∈ J → a = u then localCond F (x i) a (y i) else 0) =
        if i ∈ J then localCond F true u true else 1 := by
    by_cases hi : i ∈ J
    · obtain ⟨hx,hy⟩ := hend i hi
      simp [hi,hx,hy,Finset.sum_ite_eq']
    · simp [hi, localCond_total _ _ _ (ht i)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  have eq : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
  rw [eq, Finset.prod_const]

theorem localCond_not_eq {S : Type*} [Fintype S] [DecidableEq S]
    (F : Bool → S → Bool → ℝ) (x y : Bool) (u : S) (ht : (∑ a, F x a y) ≠ 0) :
    (∑ a : S, if a ≠ u then localCond F x a y else 0) = 1 - localCond F x u y := by
  have h : (∑ a : S, ((if a ≠ u then localCond F x a y else 0) +
      (if a = u then localCond F x a y else 0))) = 1 := by
    rw [← localCond_total F x y ht]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = u <;> simp [ha]
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith

 
theorem wordCond_selected_pattern {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (F : Bool → S → Bool → ℝ) (x y : Fin n → Bool) (J : Finset (Fin n)) (u : S)
    (pattern : Fin n → Bool)
    (hend : ∀ i ∈ J, x i = true ∧ y i = true)
    (ht : ∀ i, (∑ a, F (x i) a (y i)) ≠ 0) :
    (∑ a : Fin n → S, if ∀ i ∈ J, decide (a i = u) = pattern i then wordCond F x a y else 0) =
      ∏ i ∈ J, if pattern i then localCond F true u true else 1 - localCond F true u true := by
  rw [wordCond_event_prod F x y (fun i z => i ∈ J → decide (z = u) = pattern i)]
  have h (i : Fin n) :
      (∑ a : S, if i ∈ J → decide (a = u) = pattern i then localCond F (x i) a (y i) else 0) =
        if i ∈ J then
          (if pattern i then localCond F true u true else 1 - localCond F true u true)
        else 1 := by
    by_cases hi : i ∈ J
    · obtain ⟨hx,hy⟩ := hend i hi
      cases pattern i
      · simp only [hi, true_implies, hx, hy, decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false]
        exact localCond_not_eq F true true u (by simpa [hx,hy] using ht i)
      · simp [hi,hx,hy,Finset.sum_ite_eq']
    · simp [hi, localCond_total _ _ _ (ht i)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  have eq : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
  rw [eq]

theorem localTwo_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localTwo p ℓ) true true true := by
  apply div_pos _ (localTwo_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localTwo
  exact mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)

theorem localThree_on_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    0 < localCond (localThree p ℓ) true (true,true) true := by
  apply div_pos _ (localThree_endpoint_pos p ℓ hp hp1 hℓ hℓ1 true true)
  unfold localThree
  exact mul_pos (mul_pos (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _))
    (biasedBit_kernel_pos p ℓ hp hp1 hℓ hℓ1 _ _)

theorem wordRaw_two_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localTwo p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^2)) x y := by
  rw [wordRaw_total]
  simp only [localTwo_total, tensorWordNoise]

theorem wordRaw_three_endpoint (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    (∑ a, wordRaw (localThree p ℓ) x a y) =
      tensorWordNoise (bitNoiseKernel p (ℓ^3)) x y := by
  rw [wordRaw_total]
  simp only [localThree_total, tensorWordNoise]

end VoteBridge
end Green17
end
