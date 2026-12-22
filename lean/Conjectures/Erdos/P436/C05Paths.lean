import Mathlib
import Conjectures.Erdos.P436.C04Lift
import Conjectures.Erdos.P436.Lattice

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

-- Chowla.Witness.Directions
/-! # Independent directions and one Cauchy–Schwarz step

Each direction is the difference of two independent uniform samples
from a nonempty finite set. Keeping the pairs, even when differences
coincide, retains the exact multiplicities.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

section Means

variable {X Y Z : Type*}

theorem re_avg (A : Finset X) (F : X → ℂ) :
    (𝔼 x ∈ A, F x).re = 𝔼 x ∈ A, (F x).re := by
  simp [Finset.expect_eq_sum_div_card]

theorem star_avg (A : Finset X) (F : X → ℂ) :
    star (𝔼 x ∈ A, F x) = 𝔼 x ∈ A, star (F x) := by
  simp [Finset.expect_eq_sum_div_card]

theorem avg_norm_sq (A : Finset X) (F : X → ℂ) :
    ‖𝔼 x ∈ A, F x‖ ^ 2 = 𝔼 x ∈ A, 𝔼 y ∈ A, (F x * star (F y)).re := by
  rw [← mul_star_re_eq_norm_sq, star_avg, Finset.expect_mul_expect]
  simp only [re_avg]

theorem avg_sq (A : Finset X) (ha : A.Nonempty) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
  simpa [Finset.expect_const ha] using h

/-- Signed Jensen for exponents 1, 2, 4, ... -/
theorem avg_pow (A : Finset X) (ha : A.Nonempty) (n : ℕ) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ A, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq A ha f) _).trans (ih fun x => f x ^ 2)

theorem avg_cycle {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A : Finset X) (B : Finset Y) (C : Finset Z) (F : X → Y → Z → M) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 z ∈ C, F x y z) =
      𝔼 y ∈ B, 𝔼 z ∈ C, 𝔼 x ∈ A, F x y z := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

theorem sq_re_le_sq_norm (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Means

/-- Sample a direction from a nonempty finite set. -/
abbrev Dir (G : Type*) := {Q : Finset G // Q.Nonempty}

variable {G : Type*}

def pairs (Q : Dir G) : Finset (G × G) := Q.val ×ˢ Q.val

theorem pairs_ne (Q : Dir G) : (pairs Q).Nonempty :=
  Q.property.product Q.property

def draws : List (Dir G) → Finset (List (G × G))
  | [] => {[]}
  | Q :: A => (pairs Q ×ˢ draws A).image (fun p => p.1 :: p.2)

theorem draws_ne (A : List (Dir G)) : (draws A).Nonempty := by
  induction A with
  | nil => exact ⟨[], by simp [draws]⟩
  | cons Q A ih =>
    rw [draws]
    exact ((pairs_ne Q).product ih).image _

variable [AddCommGroup G]

def step (p : G × G) : G := p.2 - p.1

def steps (ps : List (G × G)) : List G := ps.map step

theorem avg_draws_cons {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (Q : Dir G) (A : List (Dir G)) (F : List G → M) :
    (𝔼 d ∈ draws (Q :: A), F (steps d)) =
      𝔼 p ∈ pairs Q, 𝔼 d ∈ draws A, F (step p :: steps d) := by
  have hin : Function.Injective (fun p : (G × G) × List (G × G) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  rw [draws, Finset.expect_image hin.injOn, Finset.expect_product]
  rfl

variable [Fintype G]

/-- The law of a sampled difference can be represented by two independent
    translates of a common uniform origin. -/
theorem re_shift (Q : Dir G) (A B : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) =
      (𝔼 x, (𝔼 a ∈ Q.val, A (x + a)) * star (𝔼 b ∈ Q.val, B (x + b))).re := by
  simp only [star_avg, Finset.expect_mul_expect, re_avg]
  rw [pairs, Finset.expect_product, avg_cycle Finset.univ Q.val Q.val]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  symm
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  simp only [Equiv.coe_addRight, step]
  rw [show x + a + (b - a) = x + b by abel]

theorem re_square (Q : Dir G) (A : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re) =
      𝔼 x, ‖𝔼 a ∈ Q.val, A (x + a)‖ ^ 2 := by
  unfold multiplicativeDerivative
  rw [re_shift Q A A]
  simp only [re_avg, mul_star_re_eq_norm_sq]

/-- Remove the bounded side of one direction. -/
theorem drop_side (Q : Dir G) (A B : G → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re := by
  rw [re_shift, re_square]
  refine (sq_re_le_sq_norm _).trans ?_
  refine (norm_expect_mul_star_sq_le _ _).trans ?_
  apply mul_le_of_le_one_right (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  apply pow_le_one₀ (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Q.property fun _ _ => hB _)

end Chowla.Witness
end
end

-- Chowla.Witness.Box
/-! # Alternating box averages and uniform directions -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating cube average with independent difference directions.
    The empty cube has value the real part of the ordinary mean. -/
def box (A : List (Dir G)) (f : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 x, (cubeProduct f (steps r) x).re

@[simp] theorem box_nil (f : G → ℂ) : box [] f = 𝔼 x, (f x).re := by
  simp [box, draws, steps]

theorem box_cons (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f = 𝔼 p ∈ pairs Q, box A (multiplicativeDerivative f (step p)) := by
  unfold box
  rw [avg_draws_cons Q A (fun hs => 𝔼 x, (cubeProduct f hs x).re)]
  simp only [cubeProduct_cons_eq_derivative]

theorem box_append (A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ B) f = 𝔼 r ∈ draws A, box B (cubeProduct f (steps r)) := by
  induction A generalizing f with
  | nil =>
    have he : cubeProduct f [] = f := funext (cubeProduct_nil f)
    simp [draws, steps, he]
  | cons Q A ih =>
    rw [List.cons_append, box_cons,
      avg_draws_cons Q A (fun hs => box B (cubeProduct f hs))]
    apply Finset.expect_congr rfl
    intro p _
    rw [ih]
    apply Finset.expect_congr rfl
    intro r _
    exact congrArg (box B) (funext (cubeProduct_cons_eq_derivative f _ _)).symm

theorem box_perm {A B : List (Dir G)} (h : A.Perm B) (f : G → ℂ) :
    box A f = box B f := by
  induction h generalizing f with
  | nil => rfl
  | cons Q _ ih => simp only [box_cons, ih]
  | swap Q R A =>
    simp only [box_cons]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    rw [multiplicativeDerivative_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem box_singleton (Q : Dir G) (f : G → ℂ) :
    box [Q] f = 𝔼 x, ‖𝔼 a ∈ Q.val, f (x + a)‖ ^ 2 := by
  simp only [box_cons, box_nil]
  exact re_square Q f

theorem box_nonneg {A : List (Dir G)} (hA : A ≠ []) (f : G → ℂ) :
    0 ≤ box A f := by
  cases A with
  | nil => exact absurd rfl hA
  | cons Q A =>
    have he : (Q :: A).Perm (A ++ [Q]) := List.perm_append_comm (l₁ := [Q])
    rw [box_perm he, box_append]
    apply Finset.expect_nonneg
    intro r _
    rw [box_singleton]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem box_le_one (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    box A f ≤ 1 := by
  apply Finset.expect_le (draws_ne A)
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Complex.re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

theorem box_star (A : List (Dir G)) (f : G → ℂ) :
    box A (fun x => star (f x)) = box A f := by
  simp only [box, cubeProduct_star]
  simp only [Complex.star_def, Complex.conj_re]

omit [Fintype G] in
theorem cube_translate (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    cubeProduct (fun y => f (y + t)) hs x = cubeProduct f hs (x + t) := by
  induction hs generalizing x with
  | nil => simp
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih]
    rw [add_right_comm x h t]

theorem box_translate (A : List (Dir G)) (f : G → ℂ) (t : G) :
    box A (fun x => f (x + t)) = box A f := by
  simp only [box, cube_translate]
  apply Finset.expect_congr rfl
  intro r _
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem box_cross (A : List (Dir G)) (f : G → ℂ) (h k : G) :
    box A (fun x => star (f (x + h)) * f (x + k)) =
      box A (multiplicativeDerivative f (k - h)) := by
  have he : (fun x => star (f (x + h)) * f (x + k)) =
      (fun x => star (multiplicativeDerivative f (k - h) (x + h))) := by
    funext x
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [show x + h + (k - h) = x + k by abel, mul_comm]
  rw [he, box_star, box_translate]

/-- A uniform direction. -/
def full (G : Type*) [Fintype G] [Nonempty G] : Dir G := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem box_full (A : List (Dir G)) (f : G → ℂ) :
    box (full G :: A) f = 𝔼 t, box A (multiplicativeDerivative f t) := by
  rw [box_cons, pairs, Finset.expect_product, Finset.expect_comm]
  change (𝔼 a, 𝔼 b, box A (multiplicativeDerivative f (a - b))) = _
  exact expect_pair_sub_real (fun t => box A (multiplicativeDerivative f t))

theorem box_uniform (n : ℕ) (f : G → ℂ) :
    box (List.replicate n (full G)) f = (gowersMoment n f).re := by
  induction n generalizing f with
  | zero => simp [gowersMoment]
  | succ n ih =>
    rw [List.replicate_succ, box_full, gowersMoment, expect_re]
    simp only [ih]

theorem box_uniform_pow (n : ℕ) (hn : 0 < n) (f : G → ℂ) :
    box (List.replicate n (full G)) f = gowersNorm n f ^ (2 ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [box_uniform, gowersNorm_pow]

end Chowla.Witness
end
end

-- Chowla.Witness.Mixed
/-! # One distinguished vertex in a pair of boxes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating product over all vertices except the origin. -/
def puncture (f : G → ℂ) : List G → G → ℂ
  | [], _ => 1
  | h :: hs, x => puncture f hs x * star (cubeProduct f hs (x + h))

omit [Fintype G] in
theorem cube_puncture (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct f hs x = f x * puncture f hs x := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih => rw [cubeProduct_cons, ih, puncture, mul_assoc]

omit [Fintype G] in
theorem puncture_derivative (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture (multiplicativeDerivative f t) hs x =
      puncture f hs x * star (puncture f hs (x + t)) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_derivative, puncture, puncture, add_right_comm x t h]
    simp only [star_mul, star_star]
    ring

omit [Fintype G] in
theorem puncture_star (f : G → ℂ) (hs : List G) (x : G) :
    puncture (fun y => star (f y)) hs x = star (puncture f hs x) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_star, puncture, star_mul, mul_comm]

omit [Fintype G] in
theorem puncture_cons (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture f (t :: hs) x =
      star (f (x + t)) * puncture (multiplicativeDerivative f t) hs x := by
  rw [puncture, puncture_derivative, cube_puncture, star_mul]
  ring

/-- The two independent families of directions share exactly one vertex.
    Its function is z, and off that vertex the families carry f and g. -/
def mixed (A B : List (Dir G)) (z f g : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 s ∈ draws B,
    𝔼 x, (z x * puncture f (steps r) x * puncture g (steps s) x).re

theorem mixed_swap (A B : List (Dir G)) (z f g : G → ℂ) :
    mixed A B z f g = mixed B A z g f := by
  unfold mixed
  rw [Finset.expect_comm]
  simp only [mul_right_comm (z _) (puncture f _ _) (puncture g _ _)]

theorem mixed_step_fixed (Q : Dir G) (u v : List G) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (z x * puncture f (step p :: u) x * puncture g v x).re)^2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x,
        (multiplicativeDerivative z (step p) x *
          puncture (multiplicativeDerivative f (step p)) u x *
          puncture (multiplicativeDerivative g (step p)) v x).re := by
  let A := fun x => z x * puncture f u x * puncture g v x
  have he (p : G × G) (x : G) : z x * puncture f (step p :: u) x * puncture g v x =
      A x * star (cubeProduct f u (x + step p)) := by
    rw [puncture]
    unfold A
    ring
  simp only [he]
  refine (drop_side Q A (cubeProduct f u) (cubeProduct_norm_le_one f hf u)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro x _
  rw [puncture_derivative, puncture_derivative]
  congr 1
  simp only [multiplicativeDerivative, A, star_mul]
  ring

/-- Remove one bounded face, with all other directions held fixed. -/
theorem mixed_step (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    mixed (Q :: A) B z f g ^ 2 ≤
      𝔼 p ∈ pairs Q, mixed A B (multiplicativeDerivative z (step p))
        (multiplicativeDerivative f (step p)) (multiplicativeDerivative g (step p)) := by
  unfold mixed
  rw [avg_draws_cons Q A (fun hs =>
    𝔼 s ∈ draws B, 𝔼 x, (z x * puncture f hs x * puncture g (steps s) x).re)]
  rw [avg_cycle (pairs Q) (draws A) (draws B), avg_cycle (pairs Q) (draws A) (draws B)]
  refine (avg_sq _ (draws_ne A) _).trans ?_
  apply Finset.expect_le_expect
  intro r _
  refine (avg_sq _ (draws_ne B) _).trans ?_
  exact Finset.expect_le_expect fun s _ => mixed_step_fixed Q (steps r) (steps s) z f g hf

theorem mixed_cons (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (ih : ∀ t : G, (mixed A B (multiplicativeDerivative z t)
        (multiplicativeDerivative f t) (multiplicativeDerivative g t)) ^
          (2 ^ (A.length + B.length)) ≤ box (A ++ B) (multiplicativeDerivative z t)) :
    mixed (Q :: A) B z f g ^ (2 ^ ((Q :: A).length + B.length)) ≤ box ((Q :: A) ++ B) z := by
  rw [List.length_cons, Nat.add_right_comm A.length 1 B.length,
    pow_succ', pow_mul, List.cons_append, box_cons]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mixed_step Q A B z f g hf) _).trans ?_
  refine (avg_pow _ (pairs_ne Q) _ _).trans ?_
  exact Finset.expect_le_expect fun p _ => ih (step p)

/-- One-vertex Gowers–Cauchy–Schwarz for the two independent families.
    The result includes the empty family case, where both sides are signed. -/
theorem mixed_bound (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    mixed A B z f g ^ (2 ^ (A.length + B.length)) ≤ box (A ++ B) z := by
  induction A generalizing z f g with
  | nil =>
    induction B generalizing z f g with
    | nil => simp [mixed, draws, steps, puncture]
    | cons Q B ih =>
      rw [mixed_swap, Nat.add_comm ([] : List (Dir G)).length, List.nil_append]
      have hstep (t : G) := ih (multiplicativeDerivative z t) (multiplicativeDerivative f t)
        (multiplicativeDerivative g t) (multiplicativeDerivative_norm_le_one f hf t)
        (multiplicativeDerivative_norm_le_one g hg t)
      have hswap (t : G) : mixed B [] (multiplicativeDerivative z t)
          (multiplicativeDerivative g t) (multiplicativeDerivative f t) ^
          (2 ^ (B.length + ([] : List (Dir G)).length)) ≤
          box (B ++ []) (multiplicativeDerivative z t) := by
        rw [mixed_swap]
        simpa only [List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
          using hstep t
      simpa only [List.append_nil] using mixed_cons Q B [] z g f hg hswap
  | cons Q A ih =>
    apply mixed_cons Q A B z f g hf
    intro t
    exact ih _ _ _ (multiplicativeDerivative_norm_le_one f hf t)
      (multiplicativeDerivative_norm_le_one g hg t)

end Chowla.Witness
end
end

-- Chowla.Witness.Origin
/-! # Duplicating the label and removing the common origin -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A punctured face after the first step has been fixed. -/
def leaf (A : List (Dir G)) (f : G → ℂ) (h x : G) : ℂ :=
  𝔼 r ∈ draws A, star (f (x + h)) * puncture (multiplicativeDerivative f h) (steps r) x

theorem box_origin (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f =
      (𝔼 x, f x * (𝔼 a ∈ pairs Q, leaf A f (step a) x)).re := by
  rw [box_cons]
  simp only [leaf, Finset.mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs Q) (draws A)]
  apply Finset.expect_congr rfl
  intro a _
  unfold box
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro x _
  rw [cube_puncture, multiplicativeDerivative, mul_assoc]

/-- The two families after the original common vertex is removed. -/
def corner (A B : List (Dir G)) (f : G → ℂ) (h k : G) : ℝ :=
  mixed A B (fun x => star (f (x + h)) * f (x + k))
    (multiplicativeDerivative f h) (fun x => star (multiplicativeDerivative f k x))

theorem leaf_cross (A B : List (Dir G)) (f : G → ℂ) (h k : G) :
    (𝔼 x, (leaf A f h x * star (leaf B f k x)).re) = corner A B f h k := by
  simp only [leaf, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (draws A) (draws B)]
  unfold corner mixed
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  simp only [puncture_star, star_mul, star_star]
  congr 1
  ring

theorem corner_bound (A B : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h k : G) :
    corner A B f h k ^ (2 ^ (A.length + B.length)) ≤
      box (A ++ B) (multiplicativeDerivative f (k - h)) := by
  rw [← box_cross]
  exact mixed_bound A B _ _ _ (multiplicativeDerivative_norm_le_one f hf h)
    (fun x => by rw [norm_star]; exact multiplicativeDerivative_norm_le_one f hf k x)

variable {I : Type*}

/-- Cauchy–Schwarz at the original common vertex. The label and all
    its sampled directions are independently duplicated. -/
theorem drop_origin (S : Finset I) (Q : I → Dir G) (A : I → List (Dir G))
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (Q i :: A i) f) ^ 2 ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        corner (A i) (A j) f (step a) (step b) := by
  let V := fun (i : I) (x : G) => 𝔼 a ∈ pairs (Q i), leaf (A i) f (step a) x
  have he : (𝔼 i ∈ S, box (Q i :: A i) f) =
      (𝔼 x, f x * (𝔼 i ∈ S, V i x)).re := by
    rw [re_avg]
    simp_rw [Finset.mul_expect S, re_avg S]
    rw [Finset.expect_comm Finset.univ S]
    apply Finset.expect_congr rfl
    intro i _
    rw [box_origin, re_avg]
  have hcs := norm_expect_mul_star_sq_le f (fun x => star (𝔼 i ∈ S, V i x))
  simp only [star_star, norm_star] at hcs
  have hmax : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he]
  refine (sq_re_le_sq_norm _).trans (hcs.trans ?_)
  refine (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hmax).trans_eq ?_
  simp only [avg_norm_sq]
  rw [avg_cycle Finset.univ S S]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  simp only [V, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs (Q i)) (pairs (Q j))]
  simp only [leaf_cross]

/-- Before invoking coprimality, the new direction is the difference
    of an independent step from each of the two labels. -/
theorem merge_difference (S : Finset I) (hS : S.Nonempty) (Q : I → Dir G)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 * 2 ^ (t + t)) ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a)) := by
  let A : I → List (Dir G) := fun i => List.replicate t (Q i)
  simp only [List.replicate_succ (n := t)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_origin S Q A hf) _).trans ?_
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro i _
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro j _
  refine (avg_pow _ (pairs_ne (Q i)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro a _
  refine (avg_pow _ (pairs_ne (Q j)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro b _
  simpa only [A, List.length_replicate] using
    corner_bound (A i) (A j) hf (step a) (step b)

end Chowla.Witness
end
end

-- Chowla.Witness.Merge
/-! # One replacement with a uniform direction -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {I : Type*}

/-- The only mixing property needed of a family of directions. -/
def Mixing (S : Finset I) (Q : I → Dir G) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j), F (step b - step a)) ≤
      (𝔼 t, F t) + ε

theorem abs_box_le (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    |box A f| ≤ 1 := by
  unfold box
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le (draws_ne A) ?_)
  intro r _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  exact (Complex.abs_re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

variable {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replace the difference of two sampled directions at distinct labels
    by a uniform direction. On the diagonal the whole cost is at most one. -/
theorem Mixing.one (hm : Mixing S Q ε) (hε : 0 ≤ ε)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (A : List (Dir G)) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
      box A (multiplicativeDerivative f (step b - step a))) ≤
      box (full G :: A) f + (ε + if j = i then 1 else 0) := by
  by_cases he : j = i
  · rw [ite_eq_left he]
    have h0 := box_nonneg (A := full G :: A) (by simp) f
    refine le_trans (b := 1) ?_ (by linarith)
    apply Finset.expect_le (pairs_ne _)
    intro a _
    apply Finset.expect_le (pairs_ne _)
    intro b _
    exact box_le_one A (multiplicativeDerivative_norm_le_one f hf _)
  · rw [ite_eq_right he, add_zero, box_full]
    exact hm i hi j hj (Ne.symm he) (fun t => box A (multiplicativeDerivative f t))
      (fun t => abs_box_le A (multiplicativeDerivative_norm_le_one f hf t))

/-- One replacement, with the powers and diagonal cost explicit. -/
theorem Mixing.merge (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
  rw [pow_succ' (2 : ℕ)]
  refine (merge_difference S hS Q t hf).trans ?_
  have hdiag (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, (ε + if j = i then (1 : ℝ) else 0)) = ε + 1 / S.card := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS]
    simp [Finset.expect_eq_sum_div_card, hi]
  have hstep (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a))) ≤
      (𝔼 j ∈ S, box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
    rw [← hdiag i hi, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun j hj => hm.one hε hi hj _ hf
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const hS]

theorem box_suffix (R A : List (Dir G)) (f : G → ℂ) :
    box (A ++ R) f = 𝔼 r ∈ draws R, box A (cubeProduct f (steps r)) := by
  rw [box_perm (List.perm_append_comm (l₁ := A) (l₂ := R)), box_append]

theorem box_splice (R A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ (B ++ (full G :: R))) f =
      𝔼 r ∈ draws R, box (full G :: (A ++ B)) (cubeProduct f (steps r)) := by
  rw [← List.append_assoc, box_perm List.perm_middle]
  rw [← List.cons_append, box_suffix R]

/-- Retain all additional directions and average them back after Jensen. -/
theorem Mixing.merge_suffix (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i) ++ R) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (List.replicate t (Q i) ++ (List.replicate t (Q j) ++ (full G :: R))) f) +
      (ε + 1 / S.card) := by
  simp only [box_splice R, box_suffix R]
  rw [Finset.expect_comm S (draws R), ← avg_cycle (draws R) S S]
  refine (avg_pow _ (draws_ne R) _ _).trans ?_
  have hstep (r : List (G × G)) (_ : r ∈ draws R) :=
    hm.merge hε hS t (cubeProduct_norm_le_one f hf (steps r))
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const (draws_ne R)]

end Chowla.Witness
end
end

-- Chowla.Gram.Core
/-! # A weighted Gram bound with simultaneous selection

Only the finite Cauchy inequality for linear combinations is required.
This applies to harmonic sums and to weighted laws, including degenerate
pairings. A failed uniform estimate supplies a single violating vector.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

private lemma weighted_sq (hw : ∀ i ∈ s, 0 ≤ w i) (e : ι → ℝ) :
    (∑ i ∈ s, w i * e i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * e i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

private lemma quadratic_bound {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (e : ι → ℝ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = w i * e i) :
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖ ≤
      (U + δ * ∑ i ∈ s, w i) * ∑ i ∈ s, w i * e i ^ 2 := by
  classical
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖c i * conj (c j) * G i j‖ ≤
        (if i = j then U * (w i * e i^2) else 0) + δ * (‖c i‖ * ‖c j‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [hc i hi]
      calc
        _ = w i * ‖G i i‖ * (w i * e i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd i hi)
          (mul_nonneg (hw i hi) (sq_nonneg _))
    · rw [ite_eq_right he, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (ho i hi j hj he) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then U * (w i * e i^2) else 0) +
        δ * (‖c i‖ * ‖c j‖)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm i hi)
    _ = U * (∑ i ∈ s, w i * e i ^ 2) + δ * (∑ i ∈ s, w i * e i)^2 := by
      simp only [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [← sum_congr rfl hc, sq, sum_mul_sum]
        simp only [mul_sum]
    _ ≤ _ := by
      rw [add_mul, mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_sq hw e) hδ)

/-- The weighted Bessel estimate. Diagonal entries may grow like the
reciprocal of the corresponding individual weight. -/
theorem bessel {g : ι → ℂ} {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (hs : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * g i‖ ^ 2 ≤
      F * ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖) :
    (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  let c : ι → ℂ := fun i => w i * conj (g i)
  have hnorm (i) (hi : i ∈ s) : ‖c i‖ = w i * ‖g i‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hw i hi)]
  let A := ∑ i ∈ s, w i * ‖g i‖^2
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : ∑ i ∈ s, c i * g i = (A:ℂ) := by
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hq := quadratic_bound hw hδ hd ho (fun i => ‖g i‖) c hnorm
  have hb := (hs c).trans (mul_le_mul_of_nonneg_left hq hF)
  rw [hsum, Complex.norm_of_nonneg ha, ← mul_assoc F] at hb
  rcases ha.eq_or_lt with hz|hz
  · rw [show (∑ i ∈ s, w i * ‖g i‖^2) = 0 from hz.symm]
    exact mul_nonneg hF (add_nonneg hU (mul_nonneg hδ (sum_nonneg hw)))
  · rw [sq A] at hb
    exact le_of_mul_le_mul_right hb hz

/-- A witness to a small exceptional set, usable without assuming suprema
are attained. -/
def Control (s : Finset ι) (w : ι → ℝ) (ε B : ℝ) (Good : ι → Prop) : Prop :=
  ∃ e : ι → ℝ, (∀ i ∈ s, ¬Good i → ε ≤ e i) ∧ (∑ i ∈ s, w i * e i^2) ≤ B

/-- Select one index where four uniform statements hold simultaneously. -/
theorem select_four {P Q R T : ι → Prop} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : 0 ≤ ε)
    (hP : Control s w ε B P) (hQ : Control s w ε B Q)
    (hR : Control s w ε B R) (hT : Control s w ε B T)
    (h : 4 * B < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, P i ∧ Q i ∧ R i ∧ T i := by
  obtain ⟨p,hp,hp'⟩ := hP
  obtain ⟨q,hq,hq'⟩ := hQ
  obtain ⟨r,hr,hr'⟩ := hR
  obtain ⟨t,ht,ht'⟩ := hT
  by_contra hn
  have he (i) (hi : i ∈ s) :
      ε^2 ≤ p i^2 + q i^2 + r i^2 + t i^2 := by
    have a : ¬(P i ∧ Q i ∧ R i ∧ T i) := fun hh => hn ⟨i,hi,hh⟩
    rw [not_and_or, not_and_or, not_and_or] at a
    rcases a with h|h|h|h
    · linarith only [pow_le_pow_left₀ hε (hp i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hq i hi h) 2, sq_nonneg (p i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hr i hi h) 2, sq_nonneg (q i),
        sq_nonneg (p i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (ht i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (p i)]
  have hb := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hb
  linarith only [hb,hp',hq',hr',ht',h]

end Chowla.Gram
end
end

-- Chowla.Gram.Pairing
/-! # Application of the Gram bound with finite arbitrary positive weights -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {α ι : Type*} {S : Finset α} {μ : α → ℝ}

/-- A finite sesquilinear pairing, linear in the first variable. -/
def pair (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ n ∈ S, (μ n : ℂ) * a n * conj (b n)

lemma pair_symm (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) :
    pair S μ a b = conj (pair S μ b a) := by
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun n _ => by ring

lemma norm_pair_self (hμ : ∀ n ∈ S, 0 ≤ μ n) (a : α → ℂ) :
    ‖pair S μ a a‖ = ∑ n ∈ S, μ n * ‖a n‖^2 := by
  have he : pair S μ a a = ((∑ n ∈ S, μ n * ‖a n‖^2 : ℝ) : ℂ) := by
    rw [pair, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [he, Complex.norm_of_nonneg (sum_nonneg fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))]

lemma pair_sq (hμ : ∀ n ∈ S, 0 ≤ μ n) (a b : α → ℂ) :
    ‖pair S μ a b‖^2 ≤ ‖pair S μ b b‖ * ‖pair S μ a a‖ := by
  rw [norm_pair_self hμ, norm_pair_self hμ, pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _)) ?_
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hμ n hn)]
  exact le_of_eq (by ring)

private lemma pair_sum (s : Finset ι) (c : ι → ℂ) (a : ι → α → ℂ) (b : α → ℂ) :
    pair S μ (fun n => ∑ i ∈ s, c i * a i n) b =
      ∑ i ∈ s, c i * pair S μ (a i) b := by
  simp only [pair, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

/-- Synthesis for finite weights, valid even if some weights vanish. -/
theorem pair_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ} {a : ι → α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, w i * ‖pair S μ (a i) (a i)‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖pair S μ (a i) (a j)‖ ≤ δ) :
    (∑ i ∈ s, w i * ‖pair S μ f (a i)‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  have he (i : ι) : ‖pair S μ f (a i)‖ = ‖pair S μ (a i) f‖ := by
    rw [pair_symm, Complex.norm_conj]
  simp_rw [he]
  refine bessel (G := fun i j => pair S μ (a i) (a j)) hw hδ hF hU hd ho ?_
  intro c
  let v := fun n => ∑ i ∈ s, c i * a i n
  have hexp : pair S μ v v = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * pair S μ (a i) (a j) := by
    rw [show pair S μ v v = _ from pair_sum s c a v]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm, show pair S μ v (a i) = _ from pair_sum s c a (a i), map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← pair_symm, mul_assoc]
  rw [← pair_sum, ← hexp]
  refine (pair_sq hμ v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [norm_pair_self hμ]

/-- A normalized test class can vary with the index. -/
theorem control_of_pair {Good : ι → Prop} {Valid : ι → (α → ℂ) → Prop}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, ∀ a, Valid i a → w i * ‖pair S μ a a‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, Valid i a → Valid j b → ‖pair S μ a b‖ ≤ δ)
    (hwit : ∀ i ∈ s, ∃ a, Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖)) :
    Control s w ε (F * (U + δ * ∑ i ∈ s, w i)) Good := by
  classical
  have hall (i : ι) : ∃ a, i ∈ s → Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖) := by
    by_cases h : i ∈ s
    · obtain ⟨a,ha⟩ := hwit i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose a ha using hall
  exact ⟨fun i => ‖pair S μ f (a i)‖, fun i hi => (ha i hi).2,
    pair_bessel hw hδ hF hU hμ hf (fun i hi => hd i hi _ (ha i hi).1)
      (fun i hi j hj h => ho i hi j hj h _ _ (ha i hi).1 (ha j hj).1)⟩

end Chowla.Gram
end
end

-- Chowla.Paths.Detect
/-! # Detection of four-step paths by the normalized square of a truncated kernel -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] {w r C ε h κ L : ℝ}
  {T : α → α → ℝ} (F : Frame w T)

/-- This normalization avoids a bound on the largest diagonal entry. -/
def ratio (r : ℝ) (x y : α) : ℝ :=
  F.K r x y ^ 2 / (F.a r x * F.a r y)

theorem ratio_nn (r : ℝ) (x y : α) : 0 ≤ F.ratio r x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (F.a_pos _ _).le (F.a_pos _ _).le)

theorem ratio_le (r : ℝ) (x y : α) : F.ratio r x y ≤ 1 :=
  (div_le_one (mul_pos (F.a_pos _ _) (F.a_pos _ _))).mpr (F.K_sq _ _ _)

theorem ratio_symm (r : ℝ) (x y : α) : F.ratio r x y = F.ratio r y x := by
  rw [ratio, ratio, F.K_symm r x y, mul_comm (F.a r x)]

def threshold (r h : ℝ) (A : Finset α) (x y : α) : ℝ :=
  if x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y then 1 else 0

theorem relation (r h : ℝ) (A : Finset α) : Relation (F.threshold r h A) A where
  symm x y := by
    simp only [threshold, F.ratio_symm r x y, and_left_comm]
  bits x y := by unfold threshold; split <;> simp
  support x y hxy := by
    unfold threshold at hxy
    split at hxy
    · exact (by assumption : x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y).1
    · simp at hxy

theorem detects (ht : Bounds w T) (r h : ℝ) (A : Finset α) :
    Detects w T (F.threshold r h A) h (r ^ 2 * F.energy r) := by
  intro s t
  have hd (x y : α) : h * F.threshold r h A x y ≤ F.ratio r x y := by
    unfold threshold
    split
    · rename_i hi
      simpa using hi.2.2
    · simpa using F.ratio_nn r x y
  have hr (x y : α) : F.ratio r x y ≤ two w T x y +
      (F.K r x y - two w T x y) * (F.K r x y / (F.a r x * F.a r y)) := by
    have hl : F.K r x y / (F.a r x * F.a r y) ≤ 1 :=
      (div_le_one (mul_pos (F.a_pos r x) (F.a_pos r y))).mpr (F.K_le r x y)
    have hc := mul_le_of_le_one_right (ht.two.nonneg x y) hl
    rw [ratio, sq, mul_div_assoc, sub_mul]
    linarith
  change h * total w (F.threshold r h A) s t ≤ total w (two w T) s t + _
  rw [← mul_total]
  refine le_trans ?_ (add_le_add le_rfl (F.tail_weighted ht.hw r s t))
  rw [← total_add]
  exact edges_le ht.hw fun x _ y _ => (hd x y).trans (hr x y)

theorem ratio_cauchy (hw : 0 ≤ w) (r : ℝ) (A : Finset α) :
    edges w (F.K r) A A ^ 2 ≤ edges w (F.ratio r) A A * (avg w A (F.a r)) ^ 2 := by
  rw [sq (avg _ _ _), ← total_prod]
  apply total_cauchy hw
  · exact fun _ _ _ _ => F.ratio_nn _ _ _
  · exact fun _ _ _ _ => (mul_pos (F.a_pos _ _) (F.a_pos _ _)).le
  · intro x _ y _
    rw [ratio, div_mul_cancel₀ _ (mul_pos (F.a_pos r x) (F.a_pos r y)).ne']

theorem ratio_threshold (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (r : ℝ) (hh : 0 ≤ h) (A : Finset α) :
    edges w (F.ratio r) A A ≤ edges w (F.threshold r h A) univ univ + 4 * h := by
  have h1 : total w (F.ratio r) A A ≤
      total w (fun x y => F.threshold r h A x y + h) A A := by
    apply edges_le hw
    intro x hx y hy
    unfold threshold
    split
    · exact (F.ratio_le r x y).trans (le_add_of_nonneg_right hh)
    · rename_i hn
      have hh' : ¬ h ≤ F.ratio r x y := fun hh' => hn ⟨hx, hy, hh'⟩
      simpa using (lt_of_not_ge hh').le
  rw [total_add w A A _ (fun _ _ => h), total_const] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have hd := F.relation r h A
    exact (avg_mono hw (subset_univ A) fun _ _ => hd.deg_nn hw _ A).trans
      (avg_le hw fun x _ => avg_mono hw (subset_univ A) fun _ _ => hd.nonneg _ _)
  · have hA := (mass_mono hw (subset_univ A)).trans hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mass_nonneg hw A]) hh

theorem threshold_dense (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (hc : 1 ≤ C) (hh : 0 ≤ h) (hE : F.energy r ≤ 4 * C) (A : Finset α)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2) :
    4 * κ ≤ edges w (F.threshold r h A) univ univ := by
  have hc' := hL.trans (F.K_mass r A)
  have hl' := (pow_le_pow_left₀ hl hc' 2).trans (F.ratio_cauchy hw r A)
  have ha : avg w A (F.a r) ≤ 2 + 4 * C := by
    refine (avg_mono hw (subset_univ A) (fun x _ => (F.a_pos r x).le)).trans ?_
    rw [F.mean_a]
    exact add_le_add hm hE
  have hb := pow_le_pow_left₀ (avg_nonneg hw fun x _ => (F.a_pos r x).le) ha 2
  have hd := mul_le_mul (F.ratio_threshold hw hm r hh A) hb (sq_nonneg _)
    ((total_nonneg (T := F.ratio r) (s := A) (t := A) hw fun _ _ _ _ => F.ratio_nn _ _ _).trans
      (F.ratio_threshold hw hm r hh A))
  have hf := le_of_mul_le_mul_right ((hk.trans hl').trans hd)
    (sq_pos_of_pos (by linarith : 0 < 2 + 4 * C))
  linarith

include F in
/-- The spectral estimate and the column argument combined, including explicit
numerical requirements on the comparison and rectangle errors. -/
theorem paths (ht : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (A : Finset α)
    (hr : 0 < r) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2)
    {σ v : ℝ} (hs : 0 < σ) (hv : 0 ≤ v) (hvs : 100 * v ≤ κ * σ ^ 2)
    (he'' : 64 * C * r ^ 2 ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  have hE := F.energy_le ht hcomp hm hr he he'
  have he3 : 16 * (r ^ 2 * F.energy r) ≤ h * v * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg r)]
  exact four_step_of_detects ht hm (F.relation r h A) (F.detects ht r h A)
    (F.threshold_dense ht.hw hm hcomp.Cpos hh hE A hl hL hd) hk hs hv hh hvs he3

end Chowla.Paths.Frame
end
end

-- Chowla.Paths.Eigen
/-! # A normalized eigenbasis for finite kernels -/

noncomputable section
noncomputable section

open Finset Matrix
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w : ℝ} {T : α → α → ℝ}

omit [DecidableEq α] in
theorem basis_scale {f g : α → ℝ} (hw : 0 < w) :
    w * (∑ x, f x / Real.sqrt w * (g x / Real.sqrt w)) = ∑ x, f x * g x := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']

set_option maxRecDepth 4096 in
/-- Rescale the columns of the orthogonal matrix of the real symmetric
matrix with entries wT(x,y). -/
def frameOfSymmetric (hw : 0 < w) (hs : ∀ x y, T x y = T y x) : Frame w T := by
  let A : Matrix α α ℝ := Matrix.of (fun x y => w * T x y)
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro x y
    simp [A, hs y x]
  let U := hA.eigenvectorUnitary
  let u : α → α → ℝ := fun i x => (U : Matrix α α ℝ) x i
  refine ⟨fun i x => u i x / Real.sqrt w, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    unfold dot avg
    rw [basis_scale hw]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i j
    rw [basis_scale hw (f := fun k => u k i) (g := fun k => u k j)]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_mul_star_self U)
    change ((U : Matrix α α ℝ) * star (U : Matrix α α ℝ)) i j = (1 : Matrix α α ℝ) i j at h
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i x
    have he : (∑ y, w * T x y * u i y) = hA.eigenvalues i * u i x :=
      congrFun (hA.mulVec_eigenvectorBasis i) x
    unfold step avg
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc, he]

end Chowla.Paths
end
end

-- Chowla.Paths.Four
/-! # The four-step path lemma for the original graph

The retained high-degree set is used as the set of permitted endpoints.
Intermediate vertices can run over the original graph, since the later
layer restriction controls exactly the paths that leave the selected layers.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {T : α → α → ℝ} {w d C ε r κ σ v h : ℝ}

theorem edges_two_rect (h : Bounds w T) (s t : Finset α) :
    edges w (two w T) s t = avg w univ (fun z => deg w T z s * deg w T z t) := by
  unfold edges
  simp_rw [deg_two h]
  unfold step
  rw [avg_comm w s univ (fun x z => T x z * deg w T z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w T z t) (h.symm x z)).trans (avg_mul _ _ _ _)

theorem two_mass_lower (ht : Bounds w T) (hm : 0 < mass w (univ : Finset α))
    {A : Finset α} (hd : 0 ≤ d)
    (he : 2 * d * mass w (univ : Finset α) ≤ edges w T A A) :
    4 * d ^ 2 * mass w (univ : Finset α) ≤ edges w (two w T) A A := by
  have he' := he.trans (ht.edges_mono (subset_univ A) (Subset.refl _))
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hm.le) he' 2
  have hc := hs.trans (avg_sq_le w univ (fun x => deg w T x A))
  rw [edges_two_rect ht]
  simp only [sq] at hc
  exact le_of_mul_le_mul_left (by linarith) hm

theorem dense_endpoint (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm : 0 < mass w (univ : Finset α)) (hd : 0 < d) (he : ε ≤ d)
    (hr : r ^ 2 ≤ d ^ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ) :
    ∃ A : Finset α, d ^ 3 / C ≤ edges w (two w T) A A - r ^ 2 * mass w A ∧
      ∀ x ∈ A, d ≤ deg w T x A := by
  obtain ⟨A, _, hA, hdeg⟩ := prune ht hw hd.le univ
  have hm' : d ≤ C * mass w (univ : Finset α) := by
    apply le_of_mul_le_mul_right _ hm
    linarith [hcomp.square ht.hw univ, mul_le_mul_of_nonneg_right he hm.le, mul_pos hd hm]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hl : d ^ 3 / C ≤ d ^ 2 * mass w (univ : Finset α) := by
    rw [div_le_iff₀ hC]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg d)]
  have hl' := two_mass_lower (A := A) ht hm hd.le (by linarith [mul_pos hd hm])
  refine ⟨A, ?_, hdeg⟩
  have hr' := mul_le_mul hr (mass_mono ht.hw (subset_univ A)) (mass_nonneg ht.hw _) (sq_nonneg _)
  linarith [mul_nonneg (sq_nonneg d) hm.le]

/-- Explicit forms of the two thresholds in the path lemma. The first is
independent of the test-set threshold σ. -/
def kappa (C d : ℝ) := (d ^ 3 / C) ^ 2 / (8 * (2 + 4 * C) ^ 2)

def pairThreshold (κ σ : ℝ) := κ * σ ^ 2 / 100

def pathThreshold (κ σ : ℝ) := (κ * pairThreshold κ σ * σ ^ 2 / 8) ^ 2 / 2

theorem kappa_pos (hc : 0 < C) (hd : 0 < d) : 0 < kappa C d := by
  unfold kappa; positivity

theorem pairThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pairThreshold κ σ := by
  unfold pairThreshold; positivity

theorem pathThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pathThreshold κ σ := by
  unfold pathThreshold
  have := pairThreshold_pos hk hs
  positivity

theorem kappa_eq (hc : 0 < C) (d : ℝ) :
    (4 * kappa C d + 4 * kappa C d) * (2 + 4 * C) ^ 2 = (d ^ 3 / C) ^ 2 := by
  unfold kappa
  have hp : 8 * (2 + 4 * C) ^ 2 ≠ 0 := by positivity
  linarith [div_mul_cancel₀ ((d ^ 3 / C) ^ 2) hp]

/-- A.25. Every vertex of the returned set also has degree at least d.
Taking d = δ/8 gives the density normalization of the manuscript. -/
theorem four_step (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hr : 0 < r) (hrd : r ^ 2 ≤ d ^ 2) (he : ε ≤ d)
    (he₁ : 2 * ε ≤ r ^ 2) (he₂ : 8 * C * ε ≤ r ^ 4) (hs : 0 < σ)
    (he₃ : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2) :
    ∃ U : Finset α, kappa C d ≤ mass w U ∧ (∀ x ∈ U, d ≤ deg w T x univ) ∧
      PathBound w T U σ (pathThreshold (kappa C d) σ) := by
  classical
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hk := kappa_pos hc hd
  obtain ⟨A, hA, hdeg⟩ := dense_endpoint ht hw hcomp hm0 hd he hrd hdens
  let F := frameOfSymmetric hw ht.symm
  have hvs : 100 * pairThreshold (kappa C d) σ ≤ kappa C d * σ ^ 2 := by
    unfold pairThreshold; linarith
  obtain ⟨U,hU,hU',hp⟩ := F.paths ht hcomp hm A hr he₁ he₂ (by positivity) hA
    hk hk.le (kappa_eq hc d).le hs (pairThreshold_pos hk hs).le hvs he₃
  exact ⟨U, hU', fun x hx => (hdeg x (hU hx)).trans (ht.deg_mono x (subset_univ A)), hp⟩

end Chowla.Paths
end
end

-- Chowla.Paths.Prepare
/-! # Finite construction of the subgraph for polynomial and central lifting -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

/-- The pruning threshold between the two distinguished sides. -/
def side (C d : ℝ) := d * kappa C d / 100

/-- Normalized four-step path bound. -/
def beta (C d σ : ℝ) := pathThreshold (kappa C d) σ

/-- The threshold for each successive layer. -/
def floorDeg (C d σ : ℝ) := min (side C d) (beta C d σ / 1000)

/-- The upper endpoint of the small region in the initial segment argument. -/
def width (C d σ : ℝ) := floorDeg C d σ / (8 * C)

/-- Numerical input to the finite construction. -/
structure Admissible (w C ε d σ r B : ℝ) : Prop where
  dpos : 0 < d
  sigpos : 0 < σ
  rpos : 0 < r
  small : r ^ 2 ≤ d ^ 2
  base : ε ≤ d
  noise : 2 * ε ≤ r ^ 2
  trace : 8 * C * ε ≤ r ^ 4
  cutError : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2
  atom : w ≤ width C d σ
  pruneNoise : 8 * ε ≤ floorDeg C d σ
  cap : 8 * B ≤ floorDeg C d σ * width C d σ
  loss : B ≤ floorDeg C d σ

variable {w C ε d σ r B : ℝ}

theorem side_pos (hc : 0 < C) (hd : 0 < d) : 0 < side C d :=
  div_pos (mul_pos hd (kappa_pos hc hd)) (by norm_num)

theorem beta_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) : 0 < beta C d σ :=
  pathThreshold_pos (kappa_pos hc hd) hs

theorem floorDeg_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < floorDeg C d σ :=
  lt_min (side_pos hc hd) (div_pos (beta_pos hc hd hs) (by norm_num))

theorem width_mul (hc : 0 < C) (d σ : ℝ) : 8 * C * width C d σ = floorDeg C d σ := by
  exact mul_div_cancel₀ _ (by positivity : 8 * C ≠ 0)

theorem floorDeg_beta (C d σ : ℝ) : 1000 * floorDeg C d σ ≤ beta C d σ := by
  have h : floorDeg C d σ ≤ beta C d σ / 1000 := min_le_right _ _
  linarith

theorem Admissible.budget (h : Admissible w C ε d σ r B) (hc : 0 < C) :
    Budget w C ε (floorDeg C d σ) (width C d σ) B := by
  have hd := floorDeg_pos hc h.dpos h.sigpos
  have hw : 0 < width C d σ := div_pos hd (by positivity)
  exact ⟨hd, hw.le, h.atom, (width_mul hc d σ).le, h.pruneNoise, h.cap⟩

/-- A.25–A.26. Build all distinguished sets and the fixed induced graph
before any outer deletions. Stable.iterate accepts adaptive choices of
the subsequent subgraphs, with the single total budget B. -/
theorem prepare {α : Type*} [Fintype α] [DecidableEq α] {T : α → α → ℝ}
    (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hs : Admissible w C ε d σ r B) :
    ∃ U W : Finset α, let V := layer w T (floorDeg C d σ) (U ∪ W)
      Stable w C ε (side C d) (floorDeg C d σ) (width C d σ) B σ (beta C d σ)
        (cut T (V 4)) U W V := by
  obtain ⟨A,ha,hdeg,hpaths⟩ := four_step ht hw hcomp hm0 hm hs.dpos hdens
    hs.rpos hs.small hs.base hs.noise hs.trace hs.sigpos hs.cutError
  have hc : 0 < C := zero_lt_one.trans_le hcomp.Cpos
  have ht0 := side_pos hc hs.dpos
  have hsmall : 5 * side C d ≤ d * kappa C d := by unfold side at ht0 ⊢; linarith
  obtain ⟨U,hU,W,_,hu,hw',huw,hwu⟩ := bipartite ht hw hm hs.dpos.le ht0.le ha hdeg hsmall
  have hp : PathBound w T U σ (beta C d σ) :=
    fun s hs' t ht' => hpaths s (hs'.trans hU) t (ht'.trans hU)
  have hb := hs.budget hc
  have hdb : 32 * floorDeg C d σ ≤ beta C d σ := by
    linarith [floorDeg_beta C d σ,hb.dpos]
  have hdt : floorDeg C d σ ≤ side C d := min_le_left _ _
  refine ⟨U, W, build_design ht hm hb.dpos hdt hdb hu hw' huw hwu hp,
    hcomp.mono (cut_le ht _), hb, ?_⟩
  linarith [hb.small hcomp.Cpos, hb.dpos, hs.loss, floorDeg_beta C d σ]

end Chowla.Paths
end
end

-- Chowla.Paths.Powers
/-! # Polynomial dependence on the input density

For a cutoff σ ≥ A dᵏ the graph gives a path lower bound of order
d^(24 + 8k), and the common error budget may be taken of order
d^(48 + 16k). Constants here are independent of d, σ and the graph.
-/

noncomputable section
noncomputable section
namespace Chowla.Paths

/-- The density and lower bound on the two test-set masses. -/
structure Range (A : ℝ) (k : ℕ) (d σ : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  sig : A * d ^ k ≤ σ

/-- A uniform lower bound, indexed by its exponent in d. -/
def PowerBound (A : ℝ) (k n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d σ, Range A k d σ → a * d ^ n ≤ f d σ

namespace PowerBound

variable {A : ℝ} {k m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem nonneg (h : PowerBound A k n f) {d σ : ℝ} (hR : Range A k d σ) :
    0 ≤ f d σ := by
  obtain ⟨a,ha,h⟩ := h
  exact (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)).trans (h _ _ hR)

theorem base (A : ℝ) (k : ℕ) : PowerBound A k 1 (fun d _ => d) :=
  ⟨1, zero_lt_one, fun d _ _ => by simp⟩

theorem sigma (hA : 0 < A) (k : ℕ) : PowerBound A k k (fun _ σ => σ) :=
  ⟨A,hA,fun _ _ hR => hR.sig⟩

theorem weaken {m : ℕ} (h : PowerBound A k n f) (hn : n ≤ m) :
    PowerBound A k m f := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro d σ hR
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.dpos.le hR.dle hn) ha.le).trans
    (h d σ hR)

theorem mul (hf : PowerBound A k m f) (hg : PowerBound A k n g) :
    PowerBound A k (m + n) (fun d σ => f d σ * g d σ) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro d σ hR
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ d σ hR) (h₂ d σ hR) (mul_nonneg hb.le (pow_nonneg hR.dpos.le n))
    ((mul_nonneg ha.le (pow_nonneg hR.dpos.le m)).trans (h₁ d σ hR))

theorem pow (hf : PowerBound A k m f) (n : ℕ) :
    PowerBound A k (m * n) (fun d σ => f d σ ^ n) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a ^ n,pow_pos ha n,?_⟩
  intro d σ hR
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)) (h d σ hR) _

theorem div (hf : PowerBound A k m f) {b : ℝ} (hb : 0 < b) :
    PowerBound A k m (fun d σ => f d σ / b) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a / b,div_pos ha hb,?_⟩
  intro d σ hR
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h d σ hR) hb.le

theorem min (hf : PowerBound A k n f) (hg : PowerBound A k n g) :
    PowerBound A k n (fun d σ => Min.min (f d σ) (g d σ)) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨Min.min a b,lt_min ha hb,?_⟩
  intro d σ hR
  have hp := pow_nonneg hR.dpos.le n
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left a b) hp).trans (h₁ d σ hR))
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hp).trans (h₂ d σ hR))

theorem cast (hf : PowerBound A k m f) (he : m = n) : PowerBound A k n f := he ▸ hf

end PowerBound

variable {A C : ℝ} {k : ℕ}

theorem bound_kappa (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 6 (fun d _ => kappa C d) :=
  ((((PowerBound.base A k).pow 3).div hc).pow 2).div
    (show 0 < 8 * (2 + 4 * C) ^ 2 by positivity)

theorem bound_side (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 7 (fun d _ => side C d) :=
  ((PowerBound.base A k).mul (bound_kappa A k hc)).div (show (0:ℝ) < 100 by norm_num)

def reachScale (C d σ : ℝ) := kappa C d * pairThreshold (kappa C d) σ * σ ^ 2

theorem bound_reach (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (12 + 4*k) (reachScale C) := by
  have hk := bound_kappa A k hc
  have hs := (PowerBound.sigma hA k).pow 2
  exact ((hk.mul ((hk.mul hs).div (show (0:ℝ) < 100 by norm_num))).mul hs).cast (by ring)

theorem bound_beta (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (beta C) :=
  ((((bound_reach hA k hc).div (show (0:ℝ) < 8 by norm_num)).pow 2).div
    (show (0:ℝ) < 2 by norm_num)).cast (by ring)

theorem bound_floorDeg (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (floorDeg C) :=
  ((bound_side A k hc).weaken (show 7 ≤ 24 + 8*k by omega)).min
    ((bound_beta hA k hc).div (show (0:ℝ) < 1000 by norm_num))

theorem bound_width (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (width C) :=
  (bound_floorDeg hA k hc).div (show 0 < 8 * C by positivity)

/-- A simultaneous lower bound for every density-dependent budget. -/
def capacity (C d σ : ℝ) :=
  min (d ^ 2)
    (min (reachScale C d σ / (64*C))
      (min (width C d σ)
        (min (floorDeg C d σ / 8) (floorDeg C d σ * width C d σ / 8))))

theorem bound_capacity (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (48 + 16*k) (capacity C) := by
  have hf := bound_floorDeg hA k hc
  have hw := bound_width hA k hc
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hd := ((PowerBound.base A k).pow 2).weaken (show 1 * 2 ≤ 48 + 16*k by omega)
  have hr := ((bound_reach hA k hc).div (show 0 < 64*C by positivity)).weaken
    (show 12 + 4*k ≤ 48 + 16*k by omega)
  have hn : 24 + 8*k ≤ 48 + 16*k := by omega
  have he := (((hf.mul hw).div h₈).cast
    (show (24 + 8*k) + (24 + 8*k) = 48 + 16*k by ring))
  exact hd.min (hr.min ((hw.weaken hn).min (((hf.div h₈).weaken hn).min he)))

end Chowla.Paths
end
end

-- Chowla.Paths.Choices
/-! # Scalar and central choices for the endpoint-size threshold -/

noncomputable section
noncomputable section
namespace Chowla.Paths

variable {C d c J : ℝ}

/-- J = 0 gives the scalar threshold. In the central case J bounds the
number of sums of right horizontal constants for a pair of endpoints. -/
def testCut (C c d J : ℝ) := c * side C d ^ 4 / (1 + J)

theorem kappa_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : kappa C d ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have h1 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have h2 : d ^ 3 / C ≤ 1 := (div_le_one hc').mpr (h1.trans hc)
  have h3 := pow_le_one₀ (by positivity : 0 ≤ d ^ 3 / C) h2 (n := 2)
  refine (div_le_one (by positivity : 0 < 8 * (2 + 4 * C) ^ 2)).mpr (h3.trans ?_)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ 2 + 4 * C) (n := 2)
  linarith

theorem side_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : side C d ≤ 1 := by
  have h1 := mul_le_of_le_one_right hd.le (kappa_le_one hc hd hd1)
  unfold side
  linarith

theorem testCut_small (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc₀ : 0 < c) (hsmall : 4 * C * c ≤ 1) (hj : 0 ≤ J) :
    0 < testCut C c d J ∧ C * testCut C c d J ≤ side C d / 2 / 2 := by
  have hc' := zero_lt_one.trans_le hc
  have hp := side_pos hc' hd
  have h1 : side C d ^ 4 ≤ side C d := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (side_le_one hc hd hd1)
      (show 1 ≤ 4 by decide)
  have h2 : testCut C c d J ≤ c * side C d :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hc₀.le)
  refine ⟨by unfold testCut; positivity,?_⟩
  linarith [mul_le_mul_of_nonneg_left h2 hc'.le, mul_le_mul_of_nonneg_right hsmall hp.le]

/-- One fixed power and one fixed constant work for both applications.
In particular no constant depends on the number of central lifting steps. -/
theorem testCut_range (hc : 0 < C) (hc₀ : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J) * d ≤ 1 →
      Range A 29 d (testCut C c d J) := by
  obtain ⟨a,ha,h⟩ := bound_side 1 1 hc
  refine ⟨c * a ^ 4, by positivity,?_⟩
  intro d J hd hd1 hj hj'
  have h1 : a * d ^ 7 ≤ side C d :=
    h d d ⟨hd,hd1,by simp⟩
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ a * d ^ 7) h1 4
  refine ⟨hd, hd1, ?_⟩
  rw [testCut, le_div_iff₀ (by positivity)]
  calc
    _ = c * (a * d ^ 7) ^ 4 * ((1+J)*d) := by ring
    _ ≤ c * (a * d ^ 7) ^ 4 := mul_le_of_le_one_right (by positivity) hj'
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc₀.le

end Chowla.Paths
end
end

-- Chowla.Paths.Scale
/-! # Uniform numerical choices for both applications of the path lemma -/

noncomputable section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C N w d σ r ε B a γ : ℝ} {m k : ℕ}

/-- A fixed power gap absorbs every fixed constant. -/
theorem absorb {p q : ℝ} (hpq : p < q) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, a * N ^ p ≤ N ^ q := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually (eventually_ge_atTop a)] with N hN h
  change a ≤ N ^ (q-p) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ p)).trans ?_
  rw [← Real.rpow_add hN, sub_add_cancel]

/-- Uniformity in d and σ, including parameters that depend on N. -/
theorem PowerBound.absorb {f : ℝ → ℝ → ℝ} (h : PowerBound A k m f)
    (hg : a * m < γ) :
    ∀ᶠ N : ℝ in atTop, ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d → N ^ (-γ) ≤ f d σ := by
  obtain ⟨b,hb,hf⟩ := h
  have he : -γ < -a * (m:ℝ) := by linarith
  filter_upwards [eventually_gt_atTop 0,
    Chowla.Paths.absorb he ((8:ℝ)^m / b)] with N hN h
  intro d σ hR hd
  rw [Real.rpow_mul_natCast hN.le] at h
  have hh := h.trans (pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (-a)) hd m)
  rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_pow] at hh
  refine le_trans ?_ (hf _ _ hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℝ) ^ m)
  linarith

theorem admissible_of_capacity (hc : 0 < C) (hA : 0 < A) (hR : Range A k d σ)
    (hr : 0 < r) (hε : 0 ≤ ε) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hw : w ≤ B) (hb : r ^ 2 ≤ B) (hcap : B ≤ capacity C d σ) :
    Admissible w C ε d σ r B := by
  simp only [capacity, le_min_iff] at hcap
  obtain ⟨h1,h2,h3,h4,h5⟩ := hcap
  have hh : 0 < σ := (mul_pos hA (pow_pos hR.dpos k)).trans_le hR.sig
  have hd : d ^ 2 ≤ d := by nlinarith [hR.dle, hR.dpos]
  have h6 := (le_div_iff₀ (show 0 < 64 * C by positivity)).mp h2
  have h7 := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp h5
  have h8 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 64 * C by positivity)
  refine ⟨hR.dpos, hh, hr, hb.trans h1, ?_, he, he', ?_, hw.trans h3, ?_, ?_, ?_⟩
  · linarith
  · unfold reachScale at h6
    linarith
  · linarith
  · linarith
  · linarith

/-- The spectral, per-stage and cumulative error scales. -/
def spectralError (N : ℝ) := N ^ (-(1:ℝ)/3)
def spectralCut (N : ℝ) := N ^ (-(1:ℝ)/24)
def stageLoss (N : ℝ) := N ^ (-(1:ℝ)/20000)
def totalLoss (N : ℝ) := N ^ (-(1:ℝ)/40000)

theorem eventually_admissible (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ N : ℝ in atTop, ∀ w d σ, w ≤ N⁻¹ → Range A k d σ → N ^ (-a) ≤ 8*d →
      Admissible w C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  have hcap := (bound_capacity hA k hc).absorb ha
  have h₁ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (2:ℕ) by norm_num) 2
  have h₂ := absorb (show -(1:ℝ)/3 < -(1:ℝ)/24 * (4:ℕ) by norm_num) (8*C)
  filter_upwards [eventually_ge_atTop 1, hcap, h₁, h₂] with N hN hcap' h₁' h₂'
  intro w d σ hw hR hd
  have hp : 0 < N := zero_lt_one.trans_le hN
  rw [Real.rpow_mul_natCast hp.le] at h₁' h₂'
  have hw' : N⁻¹ ≤ totalLoss N := by
    unfold totalLoss
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hb : spectralCut N ^ 2 ≤ totalLoss N := by
    unfold spectralCut totalLoss
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact admissible_of_capacity hc hA hR (by unfold spectralCut; positivity)
    (by unfold spectralError; positivity) h₁' h₂' (hw.trans hw') hb (by simpa only [totalLoss, neg_div] using hcap' d σ hR hd)

/-- The number of lifts is the integer part of (log Y)^10. A power
400000 lower bound for the cardinality suffices. -/
theorem lift_count {Y : ℝ} (hN : 0 < N) (hY : 0 ≤ Real.log Y)
    (hl : Real.log Y ^ 400000 ≤ N) :
    (⌊Real.log Y ^ 10⌋₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hh : Real.log Y ^ 10 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg hY 400000) hl (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul hY, show ((400000:ℕ):ℝ) * (1/40000) = (10:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have h := (Nat.floor_le (pow_nonneg hY 10)).trans hh
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

end Chowla.Paths
end
end
