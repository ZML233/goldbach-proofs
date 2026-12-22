import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Matrix
/-!
The rectangle sum for a real matrix controls the complex bilinear norm.
See Du, Wang and Shen, §6, https://hexagonmath.org/2612.02853v1 .
-/
namespace ShiftFactor
open Finset
noncomputable section

variable {ι κ : Type*}

def row (J : Finset κ) (M : ι → κ → ℝ) (a b : ι) := ∑ j ∈ J, M a j * M b j

def rect (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :=
  ∑ i ∈ I, ∑ a ∈ I, (row J M i a)^2

def pairing (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) (v : κ → ℂ) :=
  ∑ i ∈ I, ∑ j ∈ J, star (u i) * (M i j : ℂ) * v j

def mass (I : Finset ι) (u : ι → ℂ) := ∑ i ∈ I, ‖u i‖^2

lemma mass_nonneg (I : Finset ι) (u : ι → ℂ) : 0 ≤ mass I u :=
  sum_nonneg fun _ _ => sq_nonneg _

def normBound (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (B : ℝ) :=
  ∀ u v, ‖pairing I J M u v‖ ≤ B * Real.sqrt (mass I u) * Real.sqrt (mass J v)

def col (I : Finset ι) (M : ι → κ → ℝ) (u : ι → ℂ) (j : κ) :=
  ∑ i ∈ I, star (u i) * (M i j : ℂ)

lemma pairing_cs (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) (v : κ → ℂ) :
    ‖pairing I J M u v‖^2 ≤ mass J (col I M u) * mass J v := by
  have he : pairing I J M u v = ∑ j ∈ J, col I M u j * v j := by
    unfold pairing col
    rw [sum_comm]
    simp only [sum_mul]
  rw [he]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq J (fun i => ‖col I M u i‖) (fun i => ‖v i‖)

lemma col_expand (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) :
    (mass J (col I M u) : ℂ) = ∑ i ∈ I, ∑ a ∈ I, star (u i) * u a * (row J M i a : ℂ) := by
  unfold mass
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ j ∈ J, ∑ i ∈ I, ∑ a ∈ I, star (u i) * u a * (M i j : ℂ) * (M a j : ℂ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_pow,←Complex.mul_conj',starRingEnd_apply]
      unfold col
      rw [star_sum,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [star_mul',star_star,Complex.star_def,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      unfold row
      rw [Complex.ofReal_sum,mul_sum]
      exact sum_congr rfl fun j _ => by rw [Complex.ofReal_mul,mul_assoc]

lemma col_major (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) :
    mass J (col I M u) ≤
      ∑ i ∈ I, ∑ a ∈ I, (‖u i‖ * ‖u a‖) * |row J M i a| := by
  rw [←Real.norm_of_nonneg (mass_nonneg J (col I M u)),←Complex.norm_real,col_expand]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,le_refl]

lemma col_bound (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) :
    (mass J (col I M u))^2 ≤ (mass I u)^2 * rect I J M := by
  have hg := sum_mul_sq_le_sq_mul_sq (I ×ˢ I) (fun z => ‖u z.1‖ * ‖u z.2‖)
    (fun z => |row J M z.1 z.2|)
  simp only [sum_product,mul_pow,sq_abs] at hg
  refine (pow_le_pow_left₀ (mass_nonneg _ _) (col_major I J M u) 2).trans (hg.trans ?_)
  have he : (mass I u)^2 = ∑ i ∈ I, ∑ a ∈ I, ‖u i‖^2 * ‖u a‖^2 := by
    unfold mass
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  rw [he]
  exact le_rfl

theorem matrix_four (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℂ) (v : κ → ℂ) :
    ‖pairing I J M u v‖^4 ≤ rect I J M * (mass I u)^2 * (mass J v)^2 := by
  have hp := pow_le_pow_left₀ (sq_nonneg _) (pairing_cs I J M u v) 2
  rw [mul_pow,←pow_mul] at hp
  rw [mul_comm (rect I J M)]
  exact hp.trans (mul_le_mul_of_nonneg_right (col_bound I J M u) (sq_nonneg _))

theorem normBound_of_rect {I : Finset ι} {J : Finset κ} {M : ι → κ → ℝ}
    {B : ℝ} (hb : 0 ≤ B) (h : rect I J M ≤ B^4) : normBound I J M B := by
  intro u v
  have hu := mass_nonneg I u
  have hv := mass_nonneg J v
  have h1 := matrix_four I J M u v
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow,mul_pow,show 4 = 2*2 by rfl] at ht
  rw [pow_mul (Real.sqrt _),pow_mul (Real.sqrt _),Real.sq_sqrt hu,Real.sq_sqrt hv] at ht
  exact (not_lt.mpr (h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (sq_nonneg _)))) ht

end
end ShiftFactor

-- Rect
namespace ShiftFactor
open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type*}

def off (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :=
  ∑ i ∈ I, ∑ a ∈ I.filter (· ≠ i), (row J M i a)^2

lemma split_rect (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :
    rect I J M = off I J M + ∑ i ∈ I, (row J M i i)^2 := by
  unfold rect off
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_ne',sum_erase_add _ _ hi]

lemma off_le (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :
    off I J M ≤ rect I J M := by
  rw [split_rect]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma real_cost_bound (J : Finset κ) (m : κ → ℝ) (hm : ∀ j ∈ J, |m j| ≤ 1) :
    ∑ j ∈ J, m j ^ 2 ≤ (J.card : ℝ) := by
  have he : (J.card : ℝ) = ∑ _j ∈ J, (1:ℝ) := by simp
  rw [he]
  exact sum_le_sum fun i hi => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hm i hi) 2

lemma rect_le (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (hm : ∀ i ∈ I, ∀ j ∈ J, |M i j| ≤ 1) :
    rect I J M ≤ off I J M + (I.card : ℝ)*(J.card : ℝ)^2 := by
  rw [split_rect]
  apply add_le_add le_rfl
  have he : (I.card : ℝ)*(J.card : ℝ)^2 = ∑ _i ∈ I, (J.card : ℝ)^2 := by simp
  rw [he]
  apply sum_le_sum
  intro i hi
  unfold row
  simp only [←sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (real_cost_bound J _ (hm i hi)) 2

lemma rect_abs (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :
    (∑ i ∈ I, ∑ a ∈ I, |row J M i a| ^ 2) = rect I J M := by
  simp only [sq_abs,rect]

lemma real_pair (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    pairing I J M (fun i => (u i : ℂ)) (fun j => (v j : ℂ)) =
    ↑(∑ i ∈ I, u i * ∑ j ∈ J, M i j * v j) := by
  simp only [pairing,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum,mul_assoc]

lemma mass_real (I : Finset ι) (v : ι → ℝ) :
    mass I (fun i => (v i : ℂ)) = ∑ i ∈ I, (v i)^2 := by
  simp only [mass,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma divide_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b * Real.sqrt a) :
    a ≤ b^2 := by
  by_cases h0 : a = 0
  · rw [h0]
    exact sq_nonneg _
  have hp : 0 < Real.sqrt a := Real.sqrt_pos.2 (lt_of_le_of_ne ha (Ne.symm h0))
  have hl : Real.sqrt a ≤ b := by
    apply le_of_mul_le_mul_right _ hp
    rwa [Real.mul_self_sqrt ha]
  simpa only [Real.sq_sqrt ha] using pow_le_pow_left₀ hp.le hl 2

lemma image_bound {I : Finset ι} {J : Finset κ} {M : ι → κ → ℝ} {B : ℝ}
    (h : normBound I J M B) (v : κ → ℝ) :
    ∑ i ∈ I, (∑ j ∈ J, M i j * v j)^2 ≤ B^2 * ∑ j ∈ J, (v j)^2 := by
  let u := fun i => ∑ j ∈ J, M i j * v j
  have hv := h (fun i => (u i : ℂ)) (fun j => (v j : ℂ))
  rw [real_pair I J M u v,Complex.norm_real,Real.norm_eq_abs,mass_real,mass_real] at hv
  change |∑ i ∈ I, u i * u i| ≤ _ at hv
  simp only [←sq] at hv
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),mul_right_comm] at hv
  have hx := divide_sq (sum_nonneg fun _ _ => sq_nonneg _) hv
  rwa [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hx

lemma row_mix {I : Finset ι} {J : Finset κ} {M L : ι → κ → ℝ} {B : ℝ}
    (h : normBound I J M B) (hl : ∀ i ∈ I, ∀ j ∈ J, |L i j| ≤ 1) :
    ∑ i ∈ I, ∑ a ∈ I, (∑ j ∈ J, M i j * L a j)^2 ≤ B^2 * I.card * J.card := by
  rw [sum_comm]
  have he : B^2 * I.card * J.card = ∑ _a ∈ I, B^2 * J.card := by simp; ring
  rw [he]
  exact sum_le_sum fun a ha => (image_bound h (L a)).trans
    (mul_le_mul_of_nonneg_left (real_cost_bound J _ (hl a ha)) (sq_nonneg _))

end
end ShiftFactor

-- Split
namespace ShiftFactor
open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type*}

theorem rect_sum {I : Finset ι} {J : Finset κ} {M L H : ι → κ → ℝ} {B : ℝ}
    (h : normBound I J H B) (hm : ∀ i ∈ I, ∀ j ∈ J, |M i j| ≤ 1)
    (hl : ∀ i ∈ I, ∀ j ∈ J, |L i j| ≤ 1) (he : ∀ i j, M i j = H i j + L i j) :
    rect I J M ≤ 3*rect I J L + 6*B^2 * I.card * J.card := by
  let X (N : ι → κ → ℝ) (i a : ι) := ∑ j ∈ J, H i j * N a j
  have hc : ∀ i a, row J M i a = row J L i a + X M i a + X L a i := by
    intro i a
    unfold row X
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [he i j,he a j]; ring
  have hw :
      rect I J M ≤ 3*rect I J L + 3*(∑ i ∈ I, ∑ a ∈ I, X M i a ^ 2) +
        3*(∑ i ∈ I, ∑ a ∈ I, X L a i ^ 2) := by
    unfold rect
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro a _
    rw [hc]
    nlinarith only [sq_nonneg (row J L i a - X M i a),sq_nonneg (row J L i a - X L a i),
      sq_nonneg (X M i a - X L a i)]
  have hx : (∑ i ∈ I, ∑ a ∈ I, X M i a ^ 2) ≤ B^2 * I.card * J.card := row_mix h hm
  have hy : (∑ i ∈ I, ∑ a ∈ I, X L a i ^ 2) ≤ B^2 * I.card * J.card := by
    rw [sum_comm]
    exact row_mix h hl
  linarith only [hw,hx,hy]

def mask (A : ι → κ → Prop) (M : ι → κ → ℝ) (i : ι) (j : κ) :=
  if A i j then M i j else 0

lemma mask_pair (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) (A : ι → κ → Prop)
    (u : ι → ℂ) (v : κ → ℂ) :
    pairing I J (mask A M) u v =
      ∑ i ∈ I, ∑ j ∈ J, if A i j then star (u i)*(M i j : ℂ)*v j else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ha : A i j <;> simp [mask,ha]

theorem split_bound {I : Finset ι} {J : Finset κ} {M : ι → κ → ℝ} {A : ι → κ → Prop}
    {B R : ℝ} (hm : ∀ i ∈ I, ∀ j ∈ J, |M i j| ≤ 1)
    (hh : normBound I J (mask A M) B)
    (hl : rect I J (mask (fun i j => ¬A i j) M) ≤ R) :
    rect I J M ≤ 3*R + 6*B^2 * I.card * J.card := by
  have he : ∀ i j, M i j = mask A M i j + mask (fun i j => ¬A i j) M i j := by
    intro i j
    by_cases ha : A i j <;> simp [mask,ha]
  have h1 : ∀ i ∈ I, ∀ j ∈ J, |mask (fun i j => ¬A i j) M i j| ≤ 1 := by
    intro i hi j hj
    by_cases ha : A i j
    · simp [mask,ha]
    simpa [mask,ha] using hm i hi j hj
  linarith only [rect_sum hh hm h1 he,hl]

end
end ShiftFactor

-- Family
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

def polynomial (K : Type) [Field K] (d : ℕ) (c : Fin d → K) :=
  (X : Polynomial K)^d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

lemma polynomial_inj (K : Type) [Field K] (d : ℕ) :
    Function.Injective (polynomial K d) := by
  intro x y hh
  unfold polynomial at hh
  simp only [C_mul_X_pow_eq_monomial] at hh
  apply (degreeLTEquiv K d).symm.injective
  exact Subtype.ext (add_left_cancel hh)

def signs (lam : Bool) [DecidableEq K] (P : K[X]) : ℝ :=
  if lam then (if ¬P.Monic then 0 else
    if (UniqueFactorizationMonoid.normalizedFactors P).card % 2 = 0 then 1 else -1)
  else if ¬P.Monic then 0 else if ¬Squarefree P then 0
  else if (UniqueFactorizationMonoid.normalizedFactors P).card % 2 = 0 then 1 else -1

def kernel (lam : Bool) [DecidableEq K] (s : K) (h : K[X]) (A B : K[X]) :=
  signs lam (C s * (A*B) + h)

lemma kernel_small (lam : Bool) [DecidableEq K] (s : K) (h A B : K[X]) :
    |kernel lam s h A B| ≤ 1 := by
  unfold kernel signs
  split_ifs <;> norm_num

def monics (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polynomial K d) univ

lemma monics_card (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    (monics K d).card = (Fintype.card K)^d := by
  unfold monics
  have hc : (@Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polynomial K d) univ).card = #(univ : Finset (Fin d → K)) := by
    let _ := Classical.decEq (Polynomial K)
    exact card_image_of_injective _ (polynomial_inj K d)
  rw [hc,card_univ]
  simp

variable [Fintype K] [DecidableEq K]

def full (lam : Bool) (n a : ℕ) (s : K) (h : K[X]) :=
  rect (monics K a) (monics K (n-a)) (kernel lam s h)

def partialSum (lam : Bool) (n a : ℕ) (s : K) (h : K[X]) :=
  off (monics K a) (monics K (n-a)) (kernel lam s h)

def shape (c : ℝ) (n a : ℕ) (s : K) (h : K[X]) : Prop :=
  c*n ≤ a ∧ (a : ℝ) ≤ ((1:ℝ)/2-c)*n ∧ s ≠ 0 ∧
  ((s = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨
    (s ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - s))

def goodScale (q n : ℕ) (ε : ℝ) := (q:ℝ)^((n:ℝ)/2) * (n:ℝ)^(-(1:ℝ)/2+ε)

def rectScale (q n : ℕ) (ε : ℝ) := (q:ℝ)^(2*n) * (n:ℝ)^((-2:ℝ)+ε)

def Estimate (K : Type) [Field K] [Fintype K] [DecidableEq K] (c ε : ℝ) (lam : Bool) :=
  ∃ D > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n a : ℕ) (s : K) (h : K[X]),
    n₀ ≤ n → shape c n a s h →
    full lam n a s h ≤ D * rectScale (Fintype.card K) n ε

def RectangleGoal :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c ε : ℝ) (lam : Bool),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 → 0 < ε → Estimate K c ε lam

end
end ShiftFactor
