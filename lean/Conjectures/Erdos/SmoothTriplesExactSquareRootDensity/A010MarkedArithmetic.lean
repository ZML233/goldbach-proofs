import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C001ErdosGRH
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedArithmetic.Collisions
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

variable {s D : ℕ} [NeZero D]

abbrev Vertex (s : ℕ) := Fin s → Bool

@[simp] lemma card_vertex (s : ℕ) : Fintype.card (Vertex s) = 2^s := by
  simp [Vertex]

lemma cube_add {G : Type} [AddCommGroup G] (h k : Fin s → G) (ω : Vertex s) :
    cubeShift (h+k) ω = cubeShift h ω + cubeShift k ω := by
  unfold cubeShift
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> simp

lemma cube_one {G : Type} [AddCommGroup G] (i : Fin s) (t : G) (ω : Vertex s) :
    cubeShift (Pi.single i t) ω = if ω i then t else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def clash (ω η : Vertex s) (h : Fin s → ZMod D) : ℝ :=
  if ω ≠ η ∧ cubeShift h ω = cubeShift h η then 1 else 0

lemma shift_clash {ω η : Vertex s} {i : Fin s} (hi : ω i ≠ η i) (h : Fin s → ZMod D) :
    (𝔼 t : ZMod D, clash ω η (h + Pi.single i t)) = (D:ℝ)⁻¹ := by
  have hn : ω ≠ η := fun he => hi (congrFun he i)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [clash,hn,ne_eq,not_false_eq_true,true_and,cube_add,cube_one]
  cases hω : ω i <;> cases hη : η i
  · exact (hi (hω.trans hη.symm)).elim
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← sub_eq_iff_eq_add']
    simp [one_div]
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← eq_sub_iff_add_eq']
    simp [one_div]
  · exact (hi (hω.trans hη.symm)).elim

lemma mean_translate {G B : Type} [AddCommGroup G] [Fintype G] [Fintype B] [Nonempty B]
    (f : G → ℝ) (v : B → G) (c : ℝ) (h : ∀ x, (𝔼 b, f (x + v b)) = c) :
    (𝔼 x, f x) = c := by
  have he (b : B) : (𝔼 x, f (x+v b)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (v b)) (fun x => f (x+v b)) f (fun _ => rfl)
  have he' : (𝔼 b, 𝔼 x, f (x+v b)) = c := by
    rw [expect_comm]
    simp only [h,Fintype.expect_const]
  simpa only [he,Fintype.expect_const] using he'

lemma expect_clash (ω η : Vertex s) :
    (𝔼 h : Fin s → ZMod D, clash ω η h) ≤ (D:ℝ)⁻¹ := by
  by_cases he : ω = η
  · subst η
    simp [clash]
  · obtain ⟨i,hi⟩ : ∃ i, ω i ≠ η i := by
      by_contra! h
      exact he (funext h)
    exact (mean_translate (fun h : Fin s → ZMod D => clash ω η h)
      (fun t : ZMod D => Pi.single i t) _ (shift_clash hi)).le

def collisions (h : Fin s → ZMod D) : ℝ :=
  ∑ ω : Vertex s, ∑ η : Vertex s, clash ω η h

omit [NeZero D] in
lemma collisions_nonneg (h : Fin s → ZMod D) : 0 ≤ collisions h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold clash; split <;> simp

omit [NeZero D] in
lemma collision_one {h : Fin s → ZMod D} (hbad : ¬ Function.Injective (cubeShift h)) :
    1 ≤ collisions h := by
  unfold Function.Injective at hbad
  push Not at hbad
  obtain ⟨ω,η,he,hn⟩ := hbad
  have hc (ω η : Vertex s) : 0 ≤ clash ω η h := by unfold clash; split <;> simp
  exact (show 1 ≤ clash ω η h by simp [clash,hn,he]).trans
    ((single_le_sum (fun η _ => hc ω η) (mem_univ η)).trans
      (single_le_sum (fun ω _ => sum_nonneg fun η _ => hc ω η) (mem_univ ω)))

lemma expect_collisions (s D : ℕ) [NeZero D] :
    (𝔼 h : Fin s → ZMod D, collisions h) ≤ (2:ℝ)^s * (2^s * (D:ℝ)⁻¹) := by
  unfold collisions
  simp only [expect_sum_comm]
  apply (sum_le_sum (fun ω _ => sum_le_sum (fun η _ => expect_clash (D:=D) ω η))).trans
  simp

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Scales
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open Real

/-- A high moment can absorb the detector loss before taking any limit.
Here r is the number of cube vertices and q bounds the log detector cost. -/
structure Scales (M D r k : ℕ) (p q : ℝ) : Prop where
  pbig : 8 ≤ p
  qbig : p ≤ q
  vertex : 1 ≤ r
  moment : 4*(r:ℝ)*q ≤ p*k
  group : 0 < D
  ratio : (D:ℝ) ≤ M * exp q

variable {M D r k : ℕ} {p q : ℝ}

lemma Scales.p_pos (h : Scales M D r k p q) : 0 < p := by linarith only [h.pbig]
lemma Scales.q_pos (h : Scales M D r k p q) : 0 < q := h.p_pos.trans_le h.qbig
lemma Scales.pq (h : Scales M D r k p q) : p ≤ (r:ℝ)*q :=
  h.qbig.trans (le_mul_of_one_le_left h.q_pos.le (by exact_mod_cast h.vertex))

lemma Scales.low (h : Scales M D r k p q) :
    exp (p/2)*exp (-p) + (exp (-q))^r ≤ 2*exp (-p/16) := by
  rw [← exp_add,← exp_nat_mul,two_mul]
  exact add_le_add (exp_le_exp.mpr (by linarith only [h.p_pos]))
    (exp_le_exp.mpr (by linarith only [h.pq,h.p_pos]))

lemma Scales.tail (h : Scales M D r k p q) :
    exp (p*k/4) ≤ (exp (-q))^r * (exp (p/2))^k := by
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h.moment]

lemma Scales.detector (h : Scales M D r k p q) :
    exp (-2*q) ≤ ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := by
  have hD := h.group
  have hA : 3 ≤ exp (p/2) := by linarith only [h.pbig,add_one_le_exp (p/2)]
  have hM : exp (-q) ≤ (M:ℝ)/D := by
    rw [exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h.ratio
  rw [show -2*q = -q + -q by ring,exp_add]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hA (exp_pos (-q)).le]

lemma Scales.rpos (h : Scales M D r k p q) :
    0 < ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := (exp_pos _).trans_le h.detector

lemma Scales.recombine (h : Scales M D r k p q) {n W Y G : ℝ} (hn : 0 ≤ n)
    (hw : W ≤ n * exp (p/16)) (hy : Y ≤ n * exp (p*k/8))
    (hg : G ≤ n * exp (-4*r*q)) :
    n*(exp (p/2)*exp (-p) + (exp (-q))^r) + exp (-p/8)*W +
      (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y +
      ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤
      5*n*exp (-p/16) := by
  have h₁ := mul_le_mul_of_nonneg_left h.low hn
  have h₂ : exp (-p/8)*W ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add,show -p/8+p/16 = -p/16 by ring]
  have h₃ : (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y) ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ ((exp (-q))^r * (exp (p/2))^k)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) h.tail)
        (show 0 ≤ n * exp (p*k/8) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n, mul_left_comm _ n,← exp_neg,← exp_neg,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.moment,h.pq,h.p_pos])) hn
  have h₄ : (exp (-p/8))⁻¹ *
      (((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤ n*exp (-p/16) := by
    have hp := h.rpos
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    have hstep := pow_le_pow_left₀ (exp_pos _).le h.detector r
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hstep)
        (show 0 ≤ n * exp (-4*r*q) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n,mul_left_comm _ n,← exp_nat_mul,← exp_neg,← exp_neg,
      ← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.pq,h.p_pos])) hn
  rw [mul_add (exp (-p/8))⁻¹]
  linarith only [h₁,h₂,h₃,h₄]

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.OrbitNet.Grid
/-! # Covering a polynomially sensitive family of sequences

A bounded finite array of real parameters can be rounded simultaneously.
Polynomial growth of the coordinate sensitivity up to time h then costs
only logarithmically many bits in h and the target accuracy. -/

noncomputable section

noncomputable section
open Real
open scoped Classical

namespace ArrayChowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M δ : ℝ}

omit [Fintype ι] in
private theorem scalar_labels (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) :
    ∃ code : X → Fin (⌊2*M/δ⌋₊+1), ∀ x y, code x = code y → |f x - f y| ≤ δ := by
  let r (x : X) := (f x + M) / δ
  have hr (x : X) : 0 ≤ r x := div_nonneg (by linarith [(abs_le.mp (hf x)).1]) hδ.le
  have hu (x : X) : r x ≤ 2*M/δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    linarith [(abs_le.mp (hf x)).2]
  let c (x : X) : Fin (⌊2*M/δ⌋₊+1) := ⟨⌊r x⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu x))⟩
  have hd (x y : X) (h : c x = c y) : f x - f y ≤ δ := by
    have he : ⌊r x⌋₊ = ⌊r y⌋₊ := congrArg Fin.val h
    have hh := Nat.lt_floor_add_one (r x)
    rw [he] at hh
    have ht : r x - r y ≤ 1 := by linarith [Nat.floor_le (hr y)]
    rw [show r x - r y = (f x - f y)/δ by unfold r; rw [← sub_div]; ring,
      div_le_one hδ] at ht
    exact ht
  exact ⟨c,fun x y h => abs_le.mpr ⟨by linarith [hd y x h.symm], hd x y h⟩⟩

theorem array_labels (hM : 0 < M) (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x i, |f x i| ≤ M) :
    ∃ n : ℕ, log n ≤ Fintype.card ι * log (2*M/δ+1) ∧
      ∃ code : X → Fin n, ∀ x y, code x = code y → ∀ i, |f x i - f y i| ≤ δ := by
  choose c hc using fun i => scalar_labels hδ (fun x => f x i) (fun x => hf x i)
  let N := ⌊2*M/δ⌋₊+1
  let tag (x : X) : ι → Fin N := fun i => c i x
  refine ⟨Fintype.card (ι → Fin N),?_,(Fintype.equivFin _) ∘ tag,?_⟩
  · have hn : 0 < N := Nat.succ_pos _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro x y h i
    have ht : tag x = tag y := (Fintype.equivFin _).injective h
    exact hc i x y (congrFun ht i)

/-- Parameter differences at scale δ permit an error A h^k δ in each
of the first h observations. -/
theorem polynomial_labels (v : X → ℤ → ℂ) (f : X → ι → ℝ)
    (hM : 0 < M) (hf : ∀ x i, |f x i| ≤ M) {A : ℝ} (hA : 1 ≤ A) (k : ℕ)
    (hs : ∀ (h : ℕ), 2 ≤ h → ∀ δ : ℝ, 0 < δ → ∀ x y,
      (∀ i, |f x i - f y i| ≤ δ) →
      ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ A * (h:ℝ)^k * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let B := 2*M*A+1
  have ha := zero_lt_one.trans_le hA
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hbl := log_nonneg hb
  let d := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*(log B + k + 1)+1,by positivity,?_⟩
  intro h hh η hη hη1
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh' := zero_lt_one.trans_le h1
  have hh1 : 1 ≤ 1/η := (one_le_div hη).mpr hη1
  let δ := η/(A*h^k)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 2*M/δ+1 ≤ B*h^k*(1/η) := by
    calc
      _ ≤ 2*M/δ + (h:ℝ)^k*(1/η) := add_le_add le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hh1)
      _ = _ := by unfold B δ; field_simp
  obtain ⟨n,hn,c,hc⟩ := array_labels hM hδ f hf
  refine ⟨n,hn.trans ?_,c,?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hd).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have hhl := log_nonneg h1
    have hηl := log_nonneg hh1
    have he : log B + (k:ℝ) * log h + log (1/η) ≤
        (log B + k + 1) * (1 + log h + log (1/η)) := by
      nlinarith [mul_nonneg hbl hhl, mul_nonneg hbl hηl,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hηl]
    exact (mul_le_mul_of_nonneg_left he hd).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · intro x y he t ht'
    refine (hs _ hh δ hδ x y (hc _ _ he) t ht').trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)

end ArrayChowla.OrbitNet
end
end

-- Chowla.OrbitNet.Trajectory
/-! # Polynomial trajectories in real coordinates

Here the dependence of the observable on the radius of the coordinate
box is allowed to be polynomial. This accommodates the BCH metric. -/

noncomputable section

noncomputable section
open Real Finset
open scoped BigOperators

namespace ArrayChowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M : ℝ} {s h t : ℕ}

def trajectory (f : Fin (s+1) × ι → ℝ) (t : ℕ) (i : ι) :=
  ∑ j : Fin (s+1), (t:ℝ)^j.val * f (j,i)

omit [Fintype ι] in
theorem trajectory_bound (hh : 2 ≤ h) (ht : t < h)
    {f : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |trajectory f t i| ≤ (s+1:ℝ)*(h:ℝ)^s*M := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), (h:ℝ)^s*M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j.val)]
      have hj : j.val ≤ s := by omega
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ hh' hj)) (hf _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
theorem trajectory_close (hh : 2 ≤ h) (ht : t < h) {δ : ℝ}
    {f g : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j - g j| ≤ δ) (i : ι) :
    |trajectory f t i - trajectory g t i| ≤ (s+1:ℝ)*(h:ℝ)^s*δ := by
  have hfg := trajectory_bound hh ht (f := fun j => f j - g j) hf i
  simpa only [trajectory,mul_sub,sum_sub_distrib] using hfg

/-- A box of radius B contributes a factor of at most A B^r to the
observable error. Both the dimension and the degree are fixed. -/
theorem trajectory_labels (v : X → ℤ → ℂ) (f : X → Fin (s+1) × ι → ℝ)
    (hM : 0 < M) (hf : ∀ x j, |f x j| ≤ M) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hv : ∀ x y (t : ℕ) (B ε : ℝ), 1 ≤ B → 0 < ε →
      (∀ i, |trajectory (f x) t i| ≤ B) → (∀ i, |trajectory (f y) t i| ≤ B) →
      (∀ i, |trajectory (f x) t i - trajectory (f y) t i| ≤ ε) →
      ‖v x t - v y t‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let L : ℝ := (s+1:ℝ)*M + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let A' := A*L^r*(s+1)
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ A' := by unfold A'; positivity
  refine polynomial_labels v f hM hf (A := A'+1)
    (le_add_of_nonneg_left ha) (s*r+s) ?_
  intro h hh δ hδ x y hxy t ht
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ := zero_lt_one.trans_le hh'
  have hb : 1 ≤ L*(h:ℝ)^s := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hh')
  have hu (z : X) (i : ι) : |trajectory (f z) t i| ≤ L*(h:ℝ)^s := by
    refine (trajectory_bound hh ht (hf z) i).trans ?_
    unfold L
    linarith only [pow_nonneg hh₀.le s]
  refine (hv x y t _ _ hb (by positivity : 0 < (s+1:ℝ) * (h:ℝ)^s * δ)
    (hu x) (hu y) (trajectory_close hh ht hxy)).trans ?_
  calc
    _ = A' * (h:ℝ)^(s*r+s) * δ := by
      unfold A'
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hδ.le

end ArrayChowla.OrbitNet
end
end

-- Chowla.OrbitNet.Coefficient
/-! # The real coordinate array of a vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped BigOperators Classical

namespace ArrayChowla.OrbitNet

variable {V ι X : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

private theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem univariate_sum (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) :
    p = ∑ j : Fin (s+1), monomial (R := ℚ) (Finsupp.single () j.val)
      (coefficients p (Finsupp.single () j.val)) := by
  apply coefficients.injective
  rw [map_sum]
  ext α
  simp only [coefficients_monomial, Finsupp.finsetSum_apply]
  have hne (j : Fin (s+1)) (hj : j.val ≠ α ()) : Finsupp.single () j.val ≠ α := by
    intro h
    exact hj (by simpa using DFunLike.congr_fun h ())
  by_cases h : α () ≤ s
  · let i : Fin (s+1) := ⟨α (),by omega⟩
    rw [sum_eq_single i]
    · change coefficients p α = Finsupp.single (Finsupp.single () (α ()))
        (coefficients p (Finsupp.single () (α ()))) α
      rw [unit_single, Finsupp.single_eq_same]
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hne j (fun e => hj (Fin.ext e))).symm
    · simp
  · have hw : s < Finsupp.weight (fun _ : Unit => 1) α := by
      conv_rhs => rw [← unit_single α, Finsupp.weight_single]
      simpa using lt_of_not_ge h
    rw [hp _ hw]
    symm
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j (by omega)).symm

variable [Module ℝ V]

def coeffArray (s : ℕ) (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (j : Fin (s+1) × ι) : ℝ :=
  e.repr (coefficients p (Finsupp.single () j.1.val)) j.2

theorem eval_coordinates (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) (t : ℕ) (i : ι) :
    e.repr (eval (fun _ => ((t:ℤ):ℚ)) p) i = trajectory (coeffArray s e p) t i := by
  conv_lhs => rw [univariate_sum p hp]
  simp only [map_sum,Finsupp.finsetSum_apply,trajectory,coeffArray]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow, Rat.cast_intCast, Int.cast_natCast]

/-- Sequence families represented by one polynomially Lipschitz
observable and uniformly bounded univariate vector polynomials. The
representatives can be chosen separately for every parameter. -/
theorem labels_of_representatives [Fintype ι] (e : Module.Basis ι ℝ V)
    (v : X → ℤ → ℂ) (F : V → ℂ) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) → ‖F x - F y‖ ≤ A * B^r * ε)
    {M : ℝ} (hM : 0 < M)
    (hp : ∀ x : X, ∃ p : VectorPolynomial Unit ℚ V,
      DegreeLE (fun _ => 1) s p ∧ (∀ t : ℤ, v x t = F (eval (fun _ => (t:ℚ)) p)) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients p α) i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  choose p hdeg hval hcoeff using hp
  refine trajectory_labels v (fun x => coeffArray s e (p x)) hM
    (fun x j => hcoeff x _ _) hA r ?_
  intro x y t B ε hB hε hx hy hxy
  rw [hval, hval]
  refine hF _ _ _ _ hB hε ?_ ?_ ?_
  · intro i
    rw [eval_coordinates _ _ (hdeg x)]
    exact hx i
  · intro i
    rw [eval_coordinates _ _ (hdeg y)]
    exact hy i
  · intro i
    rw [eval_coordinates _ _ (hdeg x), eval_coordinates _ _ (hdeg y)]
    exact hxy i

end ArrayChowla.OrbitNet
end
end

-- Chowla.OrbitNet.Orbit
/-! # Polynomial sequences on an arbitrary fixed filtered quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace ArrayChowla.OrbitNet

variable {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Module ℝ V] {s : ℕ}
  (G : NilpotentLieFiltration V s) (Γ : Subgroup G.Group)

abbrev Orbit := G.PolynomialOrbit (fun _ : Unit => 1)

def point (g : Orbit G) (t : ℤ) : G.Group ⧸ Γ :=
  QuotientGroup.mk (G.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => t) g)

/-- The quotient has a bounded representative in polynomial coefficient
coordinates, with the same values at all integer times. -/
def Reduction (e : Module.Basis ι ℝ V) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ g : Orbit G, ∃ g' : Orbit G,
      (∀ t : ℤ, point G Γ g' t = point G Γ g t) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients g'.log α) i| ≤ M

/-- Pullback of the observable along the exponential chart followed by
the quotient projection. -/
def chart (F : G.Group ⧸ Γ → ℂ) (x : V) : ℂ :=
  F (QuotientGroup.mk (⟨x⟩ : G.Group))

theorem chart_labels [Fintype ι] (e : Module.Basis ι ℝ V) (F : G.Group ⧸ Γ → ℂ)
    (hr : Reduction G Γ e) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) →
      ‖chart G Γ F x - chart G Γ F y‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖F (point G Γ x t) - F (point G Γ y t)‖ ≤ η := by
  obtain ⟨M,hM,hrep⟩ := hr
  refine labels_of_representatives (s := s) e (fun g t => F (point G Γ g t))
    (chart G Γ F) hA r hF hM ?_
  intro g
  obtain ⟨g',he,hcoeff⟩ := hrep g
  refine ⟨g'.log,g'.degreeLE,?_,hcoeff⟩
  intro t
  exact congrArg F (he t).symm

end ArrayChowla.OrbitNet
end
end

-- Chowla.OrbitNet.Coordinates
/-! # Polynomial sensitivity on a rational BCH quotient

Right translation reduces the distance estimate to the group identity.
The degree of the bound in the size of the coordinate box is fixed, so
it contributes linearly to the logarithm of the number of labels. -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct Classical

namespace ArrayChowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

private lemma finite_height (c : ι → ι → ι → ℚ) :
    ∃ H : ℕ, ∀ i j k, RationalHeightLE (c i j k) H := by
  let h (a : ι × ι × ι) := max (c a.1 a.2.1 a.2.2).num.natAbs (c a.1 a.2.1 a.2.2).den
  refine ⟨univ.sup h,?_⟩
  intro i j k
  exact max_le_iff.mp (le_sup (f := h) (mem_univ (i,j,k)))

variable (G : NilpotentLieFiltration L s) (Γ : Subgroup G.realification.Group)
  (e : Module.Basis ι ℚ L)

def relativeSize (a b : G.realification.Group) : ℝ :=
  coordinateL2Norm ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)

private theorem size_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : G.realification.Group, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |(e.baseChange ℝ).repr a.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr b.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr a.coord i - (e.baseChange ℝ).repr b.coord i| ≤ ε) →
      relativeSize G e a b ≤ C * B^(s*(2*Fintype.card ι+1)) * ε := by
  obtain ⟨H,hH⟩ := finite_height (lieStructureConstants e)
  let d := Fintype.card ι
  refine ⟨(d + 1:ℝ) * bchBoxCoordinateBound s d H 1,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg _ _ _ zero_le_one),?_⟩
  intro a b B ε hB hε ha hb hab
  have hcoord := lieBCH_sub_coordinates_bound (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hH
    G.realification.lowerCentralSeries_eq_bot a.coord b.coord hB hε.le ha hb hab
  refine (coordinateL2Norm_le_card_bound ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)
    (mul_nonneg (bchBoxCoordinateBound_nonneg s d H (zero_le_one.trans hB)) hε.le)
    hcoord).trans_eq ?_
  simp only [bchBoxCoordinateBound, one_pow, mul_one, mul_assoc, d]

/-- The only metric input is the bound at the identity for the
right-translated difference of two points. -/
theorem coordinate_labels (F : G.realification.Group ⧸ Γ → ℂ)
    (hr : Reduction G.realification Γ (e.baseChange ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η := by
  obtain ⟨C,hC,hbound⟩ := size_control G e
  refine chart_labels G.realification Γ (e.baseChange ℝ) F hr
    (mul_nonneg hK hC) (s*(2*Fintype.card ι+1)) ?_
  intro x y B ε hB hε hx hy hxy
  refine (hF ⟨x⟩ ⟨y⟩).trans ?_
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hB hε hx hy hxy) hK

end ArrayChowla.OrbitNet
end
end

-- Chowla.LocalLift.Data
/-! # Geometric bounds for lift comparisons

The target can remain fixed throughout the induction. The source
projection need only preserve filtration layers, as long as the
specified trajectory belongs to the actual projected image.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 Module

namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

/-- The dimensions, grids, structure constants and layer bases use
the intrinsic logarithmic complexity convention. A basis adapted to all
layers is unnecessary at the input. -/
structure Data (D : RationalFilteredNilmanifold L s d)
    (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (k : ℕ) (p : ℝ) : Prop where
  source : D.GeometryComplexityLE p
  target : B.GeometryComplexityLE p
  height : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis j)) i) ≤ p
  layers : ∀ j x, x ∈ D.filtration.layer j → π x ∈ B.filtration.layer j
  kernel : finrank ℚ (LinearMap.ker π.toLinearMap) ≤ k

theorem Data.mono {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
    {π : L →ₗ⁅ℚ⁆ M} (h : Data D B π k p) {k' : ℕ} {p' : ℝ}
    (hk : k ≤ k') (hp : p ≤ p') : Data D B π k' p' :=
  ⟨h.source.mono _ hp,h.target.mono _ hp,fun i j => (h.height i j).trans hp,
    h.layers,h.kernel.trans hk⟩

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Kernel
/-! # A bounded central rational direction in a nonzero kernel

The filtration produces a nonzero central vector. For the height
bound, impose the projection equations and centrality equations in
a single rational matrix. This avoids any height loss from iterating
brackets or extracting bases.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e H : ℕ}

theorem central_in_kernel (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ M)
    (hker : ∃ x ≠ (0:L), π x = 0) :
    ∃ z ≠ (0:L), π z = 0 ∧ ∀ y : L, ⁅z,y⁆ = 0 := by
  classical
  by_contra h
  have hx (i : ℕ) : ∃ x ≠ (0:L), π x = 0 ∧ x ∈ F.layer (i+1) := by
    induction i with
    | zero =>
      obtain ⟨x,hne,hx⟩ := hker
      exact ⟨x,hne,hx,by simp [F.one_eq_top]⟩
    | succ i ih =>
      obtain ⟨x,hne,hx,hmem⟩ := ih
      have hh : ¬ ∀ y : L, ⁅x,y⁆ = 0 := fun h' => h ⟨x,hne,hx,h'⟩
      obtain ⟨y,hy⟩ := not_forall.mp hh
      have hym : y ∈ F.layer 1 := by simp [F.one_eq_top]
      exact ⟨⁅x,y⁆,hy,by rw [LieHom.map_lie,hx,zero_lie],F.lie_mem hmem hym⟩
  obtain ⟨x,hne,_,hx⟩ := hx s
  exact hne (by simpa [F.terminal] using hx)

section Equations
variable (b : Basis (Fin d) ℚ L) (c : Basis (Fin e) ℚ M) (π : L →ₗ⁅ℚ⁆ M)

private def equations : L →ₗ[ℚ] ((Fin e ⊕ Fin d × Fin d) → ℚ) where
  toFun x := Sum.elim (fun i => c.repr (π x) i) (fun jk => b.repr ⁅x,b jk.1⁆ jk.2)
  map_add' x y := by
    ext i
    cases i <;> simp [add_lie]
  map_smul' a x := by
    ext i
    cases i <;> simp [smul_lie]

private theorem equations_eq (x : L) :
    equations b c π x = 0 ↔ π x = 0 ∧ ∀ y : L, ⁅x,y⁆ = 0 := by
  constructor
  · intro h
    have h₁ : π x = 0 := by
      apply c.repr.injective
      rw [map_zero]
      ext i
      exact congrFun h (.inl i)
    have h₂ (i : Fin d) : ⁅x,b i⁆ = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext j
      exact congrFun h (.inr (i,j))
    refine ⟨h₁,fun y => ?_⟩
    rw [← b.sum_repr y,lie_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [lie_smul,h₂,smul_zero]
  · rintro ⟨hp,hz⟩
    ext i
    cases i <;> simp [equations,hp,hz]

private theorem bounded_equations {H : ℕ}
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∀ i j, RationalHeightLE
      (LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap) i j) H := by
  intro i j
  have h : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext k
    simp [Pi.single_apply,Basis.equivFun_self,eq_comm]
  rw [LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,h]
  cases i with
  | inl i => exact hπ _ _
  | inr ik => exact hb j ik.1 ik.2

theorem bounded_central_in_kernel (F : NilpotentLieFiltration L s)
    (hker : ∃ x ≠ (0:L), π x = 0) (hH : 1 ≤ H)
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∃ r ≤ e+d*d, ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, RationalHeightLE (b.repr z i) (rationalKernelHeight r H) := by
  classical
  let A := LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap)
  have he (u : Fin d → ℚ) :
      u ∈ LinearMap.ker A.mulVecLin ↔
        π (b.equivFun.symm u) = 0 ∧ ∀ y : L, ⁅b.equivFun.symm u,y⁆ = 0 := by
    rw [← equations_eq b c π,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    simp only [A,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe]
  obtain ⟨x,hx,hπx,hz⟩ := central_in_kernel F π hker
  obtain ⟨r,hr,v,_,hv,hh⟩ := exists_bounded_rational_kernel_family A hH
    (bounded_equations b c π hπ hb)
  have exists_ne : ∃ i, v i ≠ 0 := by
    by_contra hn
    have hzero : Submodule.span ℚ (Set.range v) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      have h : v i = 0 := Classical.byContradiction fun hn' => hn ⟨i,hn'⟩
      simp [h]
    rw [hv] at hzero
    have hmem : b.equivFun x ∈ LinearMap.ker A.mulVecLin :=
      (he _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact ⟨hπx,hz⟩)
    exact hx (b.equivFun.map_eq_zero_iff.mp (by simpa using hzero hmem))
  obtain ⟨i,hi⟩ := exists_ne
  have hm : v i ∈ LinearMap.ker A.mulVecLin := by
    rw [← hv]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hp,hz'⟩ := (he _).mp hm
  refine ⟨r,by simpa using hr,b.equivFun.symm (v i),?_,hp,hz',fun j => ?_⟩
  · exact fun h => hi (b.equivFun.symm.map_eq_zero_iff.mp h)
  · rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
    exact hh i j

end Equations
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Line
/-! # The central line and the two strict decreases in kernel dimension -/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def centralIdeal (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) : LieIdeal ℚ L :=
  { Submodule.span ℚ {v} with
    lie_mem := by
      intro x y hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul,← lie_skew,hv,neg_zero,smul_zero]
      exact Submodule.zero_mem _ }

theorem central_mem (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) :
    v ∈ centralIdeal v hv := Submodule.subset_span (Set.mem_singleton _)

theorem central_vanish {v : L} (hv : ∀ w : L, ⁅v,w⁆ = 0)
    (hp : π v = 0) : ∀ x ∈ centralIdeal v hv, π x = 0 := by
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℚ {v} from hx)
  rw [map_smul,hp,smul_zero]

theorem Data.central (h : Data D B π k p) (hp : 0 ≤ p)
    (hne : ¬ Function.Injective π) :
    ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, rationalLogHeight (D.basis.repr z i) ≤ ((p+1)^2 + 2)^7 := by
  classical
  have hker : ∃ x ≠ (0:L), π x = 0 := by
    contrapose! hne
    intro a b hab
    by_contra hn
    exact hne (a-b) (sub_ne_zero.mpr hn) (by rw [map_sub,hab,sub_self])
  obtain ⟨r,hr,z,hz,hzπ,hc,hh⟩ :=
    bounded_central_in_kernel D.basis B.basis π D.filtration hker (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (h.height i j))
      (fun i j k => rationalHeightLE_ceil_exp (h.source.2.2.1 i j k))
  have hrp : (r:ℝ) ≤ (p+1)^2 := by
    calc
      _ ≤ (e:ℝ)+d*d := by exact_mod_cast hr
      _ ≤ p+p*p := add_le_add h.target.1
        (mul_le_mul h.source.1 h.source.1 (Nat.cast_nonneg _) hp)
      _ ≤ _ := by nlinarith
  have hc' : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p+1)^2) :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨z,hz,hzπ,hc,fun i => rationalLogHeight_le_of_height (hh i)
    (rationalKernelHeight_le_budget _ _ (sq_nonneg _) hrp hc')⟩

theorem Data.quotient_drop (h : Data D B π (k+1) p)
    (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0) {v : L} (hv : v ∈ I) (hne : v ≠ 0) :
    finrank ℚ (LinearMap.ker (lieQuotientDescend I π hI).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let φ := lieQuotientDescend I π hI
  have hq : LinearMap.range φ.toLinearMap = LinearMap.range π.toLinearMap := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨u,rfl⟩ := lieQuotientMap_surjective I u
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨lieQuotientMap I u,rfl⟩
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := hv
    rw [he] at hm
    exact hne (by simpa using hm)
  have hr := φ.toLinearMap.finrank_range_add_finrank_ker
  rw [hq] at hr
  have hq' : finrank ℚ (L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ L :=
    I.toSubmodule.finrank_quotient_add_finrank
  change finrank ℚ (LinearMap.ker φ.toLinearMap) ≤ k
  have hh := π.toLinearMap.finrank_range_add_finrank_ker
  have hb := h.kernel
  omega

theorem Data.restrict_drop (h : Data D B π (k+1) p)
    (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0) :
    finrank ℚ (LinearMap.ker (π.comp K.incl).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let S : Submodule ℚ K.toSubmodule := LinearMap.ker (π.comp K.incl).toLinearMap
  have hlt : S.map K.toSubmodule.subtype < LinearMap.ker π.toLinearMap := by
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · rintro x ⟨u,hu,rfl⟩
      exact hu
    · intro he
      obtain ⟨u,_,hu⟩ := he (show v ∈ LinearMap.ker π.toLinearMap from hπ)
      exact hv (hu ▸ u.property)
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  rw [Submodule.finrank_map_subtype_eq] at hlt'
  exact Nat.le_of_lt_succ (hlt'.trans_le h.kernel)

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.QuotientModel
/-! # A intrinsic quotient by a central line of arbitrary filtration weight

We use the matrix presentation of a rational Lie quotient and push
each layer basis forward separately. No change of the original basis
or of the degree is required.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

private theorem basis_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} {U : Submodule ℚ V} (h : Submodule.span ℚ S = U)
    [FiniteDimensional ℚ V] :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U, ∀ i, (b i : V) ∈ S := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [h] at hex
  obtain ⟨w,hw,hspan,hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan),?_⟩
  intro i
  simpa only [Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.coe_span_apply] using hw i

/-- The quotient convention fixes the degree even when a whole top
layer is killed. -/
def quotientFiltration (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L) :=
  F.quotientLie (t := s) I (by rw [F.terminal]; exact bot_le)

def quotientHeight (p : ℝ) : ℝ := ((p+3)^51+2)^9

theorem quotientHeight_ge (hp : 0 ≤ p) : p ≤ quotientHeight p := by
  have h := le_power_budget (by linarith : 0 ≤ p+1) (by decide : 1 ≤ 51)
  rw [show p+1+2 = p+3 by ring] at h
  exact ((le_add_of_nonneg_right zero_le_one).trans h).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 9))

theorem quotient_model (D : RationalFilteredNilmanifold L s d)
    (v : L) (I : LieIdeal ℚ L) (hI : I.toSubmodule = Submodule.span ℚ {v})
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    ∃ n ≤ d, ∃ E : RationalFilteredNilmanifold (L ⧸ I) s n,
      E.filtration = quotientFiltration D.filtration I ∧
      E.lattice = D.lattice.map (NilpotentLieBCHGroup.mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) ∧
      E.GeometryComplexityLE (quotientHeight p) ∧
      ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤
        quotientHeight p := by
  classical
  let q := (p+3)^51
  let H := ⌈Real.exp p⌉₊
  let G := quotientFiltration D.filtration I
  let φ := lieQuotientMap I
  have hp₁ : 0 ≤ p+1 := by positivity
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hpq : p+1 ≤ q := by
    simpa only [show p+1+2 = p+3 by ring,q] using
      le_power_budget hp₁ (by decide : 1 ≤ 51)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; exact hD.1.trans (by linarith)
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit => v)) = I.toSubmodule := by
    rw [hI]; simp
  obtain ⟨t,ht,n,hn,b,D₀,S,hmat,_,hmat',_,hstr⟩ :=
    exists_bounded_lie_quotient_with_structure D.basis I (fun _ : Unit => v) hspan hH
      (fun i _ => rationalHeightLE_ceil_exp (hv i))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have ht' : (t:ℝ) ≤ p+1 := (Nat.cast_le.mpr ht).trans (by simp [hp])
  have hn' := (Nat.cast_le.mpr hn : (n:ℝ) ≤ Fintype.card (Fin d)).trans hd
  have hproj (i j) :
      RationalHeightLE (LinearMap.toMatrix D.basis b φ.toLinearMap i j) (rationalKernelHeight t H) := by
    rw [hmat]; exact hmat' i j
  have hden : (rationalKernelHeight t H : ℝ) ≤ Real.exp q := by
    refine (rationalKernelHeight_le_budget _ _ hp₁ ht' (ceil_exp_le_exp_add_one hp)).trans ?_
    rw [show p+1+2 = p+3 by ring]
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p+3) (by decide : 7 ≤ 51))
  have hφ (i j) : rationalLogHeight (b.repr (φ (D.basis i)) j) ≤ q := by
    have h := hproj j i
    rw [LinearMap.toMatrix_apply] at h
    exact rationalLogHeight_le_of_height h hden
  have hp' : p ≤ q := (le_add_of_nonneg_right zero_le_one).trans hpq
  have hqn : (Fintype.card (Fin n) : ℝ) ≤ q := by rw [Fintype.card_fin]; exact hn'.trans hpq
  obtain ⟨l,hl,hlq,hin,hout⟩ := exists_bchSubgroup_map_grid_exp_bound
    (hM := G.lowerCentralSeries_eq_bot) D.basis b φ (lieQuotientMap_surjective I)
    D.lattice (rationalKernelHeight_pos _ hH) D.grid_pos hproj D.inner_grid D.outer_grid
    hq₀ (hd.trans hpq) hqn hden (hD.2.1.trans (Real.exp_le_exp.mpr hp'))
  have hq : q ≤ quotientHeight p := le_power_budget hq₀ (by decide : 1 ≤ 9)
  have : Module.Finite ℚ (L ⧸ I) := Module.Finite.of_basis b
  have layer (i : Fin (s+1)) :
      ∃ f : Basis (Fin (finrank ℚ (G.layer (i.val+1)))) ℚ (G.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (f j : L ⧸ I) k) ≤ quotientHeight p := by
    let U := D.filtration.layer (i.val+1)
    let m := φ.toLinearMap.comp U.subtype
    have hs : Submodule.span ℚ (m '' Set.range (D.layerBasis i)) = G.layer (i.val+1) := by
      rw [← Submodule.map_span,(D.layerBasis i).span_eq]
      rw [show m = _ from (rfl : m = φ.toLinearMap.comp U.subtype),
        Submodule.map_comp,Submodule.map_top,Submodule.range_subtype]
      rfl
    obtain ⟨f,hf⟩ := basis_of_span hs
    refine ⟨f,fun j k => ?_⟩
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hf j
    rw [← ha]
    exact (linearMap_coordinate_logHeight D.basis b φ.toLinearMap hq₀ (hd.trans hpq)
      hφ (D.layerBasis i a) (fun l => (hD.2.2.2 i a l).trans hp') k).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ q+2) (by decide : 4 ≤ 9))
  choose f hf using layer
  let E : RationalFilteredNilmanifold (L ⧸ I) s n :=
    ⟨G,b,f,D.lattice.map (NilpotentLieBCHGroup.map φ),l,hl,hin,hout⟩
  refine ⟨n,by simpa using hn,E,rfl,rfl,
    ⟨hn'.trans (hpq.trans hq),hlq,?_,hf⟩,fun i j => (hφ i j).trans hq⟩
  intro i j k
  have hm := rationalLieQuotientStructureHeight_le_exp _ _ _ _ hp₁ hd ht' hn'
    (ceil_exp_le_exp_add_one hp)
  rw [show p+1+2 = p+3 by ring] at hm
  exact (rationalLogHeight_le_of_height (hstr i j k) hm).trans hq

end ArrayChowla.LocalLift
end
end

-- Chowla.Ladder.Theta
/-! # A prime count uniform in shrinking relative widths -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder

/-- The sole prime number theorem input for short multiplicative bands. -/
def Theta : Prop :=
  ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / (Real.log x)^2

theorem pow_lower {ξ : ℝ} (h : 0 ≤ ξ) : 1+ξ/2 ≤ (2:ℝ)^ξ := by
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hlog h,Real.add_one_le_exp (Real.log 2 * ξ)]

/-- Strict containment suffices, so integer endpoints may be excluded.
The test set P may also contain arbitrary additional integers. -/
theorem Theta.count (h : Theta) :
    ∀ᶠ X : ℝ in atTop, ∀ (ξ : ℝ) (P : Finset ℕ),
      100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
      (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
      X * ξ ≤ 32 * (P.card:ℝ) * Real.log X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℝ)] with X hx hx'
  intro ξ P hl hu hm
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (by linarith : 1 < X)
  have hξ : 0 < ξ := (by positivity : 0 < 100/(Real.log X)^2).trans_le hl
  let Y := X + X*ξ/4
  have hxy : X ≤ Y := by unfold Y; linarith [mul_pos hX hξ]
  have hy : Y ≤ 2*X := by unfold Y; nlinarith
  have ht : Y < X * (2:ℝ)^ξ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_lower hξ.le) hX.le)
    unfold Y
    nlinarith
  have hlo : X*ξ/8 ≤ Chebyshev.theta Y - Chebyshev.theta X := by
    have h₁ := (abs_le.mp (hN X hx)).2
    have h₂ := (abs_le.mp (hN Y (hx.trans hxy))).1
    have he : X/(Real.log X)^2 ≤ X*ξ/100 := by
      have hv := mul_le_mul_of_nonneg_left hl hX.le
      rw [← mul_div_assoc] at hv
      rw [← mul_one_div]
      linarith [show X * (1 / Real.log X ^ 2) = (X * 100 / Real.log X ^ 2) / 100 by ring]
    have hf : Y/(Real.log Y)^2 ≤ 2 * (X*ξ/100) := by
      calc
        _ ≤ 2*X/(Real.log X)^2 := div_le_div₀ (by positivity) hy
          (by positivity) (pow_le_pow_left₀ hlog.le (Real.log_le_log hX hxy) _)
        _ ≤ _ := by rw [mul_div_assoc]; linarith
    unfold Y at *
    linarith [mul_pos hX hξ]
  let S := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊Y⌋₊).filter Nat.Prime
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃,h₄.trans (Nat.floor_mono hxy)⟩,h₂⟩
  have hmem (p : ℕ) (hp : p ∈ T \ S) : p ∈ P ∧ Real.log p ≤ 2*Real.log X := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
    have h₇ : ⌊X⌋₊ < p := lt_of_not_ge (fun hh =>
      h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,hh⟩,h₄⟩))
    have h₈ := (Nat.le_floor_iff (hX.le.trans hxy)).mp h₆
    refine ⟨hm p h₄ ((Nat.floor_lt hX.le).mp h₇) (h₈.trans_lt ht),?_⟩
    have h₉ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (h₈.trans (hy.trans (show 2*X ≤ X^2 by nlinarith)))
    rw [Real.log_pow] at h₉
    simpa using h₉
  have hc : (T\S).card ≤ P.card := card_le_card (fun p hp => (hmem p hp).1)
  have hhi : Chebyshev.theta Y - Chebyshev.theta X ≤ (P.card:ℝ) * (2*Real.log X) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ _ ∈ T\S, 2*Real.log X := sum_le_sum fun p hp => (hmem p hp).2
      _ = ((T\S).card:ℝ) * (2*Real.log X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  linarith [mul_pos hX hξ]

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.ThetaGRH
/-! # Supplying the prime number theorem input from the zeta estimate -/

noncomputable section
noncomputable section
open Filter ErdosGRH

namespace ArrayChowla.Ladder

theorem theta_of_zeta (hζ : ZetaNonvanishingRightOfHalf) : Theta := by
  obtain ⟨C,hC⟩ := chebyshev_psi_of_zeta hζ
  have ho := isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ) < 1/2)
  have hp : 0 < 2 + |C| := by positivity
  have hs := ho.def (show 0 < (2 + |C|)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hs]
    with x hx hl h
  have hx' : 0 < x := by linarith
  have hl' : 0 < Real.log x := by linarith
  change ‖Real.log x ^ (6:ℝ)‖ ≤ _ * ‖x ^ ((1:ℝ) / 2)‖ at h
  rw [← Real.sqrt_eq_rpow, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h₁ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  have h₂ : Real.log x ≤ Real.log x ^ 4 := le_self_pow₀ hl (by decide)
  have h₃ : |Chebyshev.theta x - x| ≤ (2+|C|)*Real.sqrt x*Real.log x^4 := by
    calc
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
      _ ≤ 2*Real.sqrt x*Real.log x^4 + |C| * Real.sqrt x*Real.log x^4 := by
        rw [abs_sub_comm (Chebyshev.theta x)]
        exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2+|C|)*Real.sqrt x*Real.log x^4 * Real.log x^2 :=
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = (2+|C|)*Real.sqrt x*Real.log x^6 := by ring
    _ ≤ (2+|C|)*Real.sqrt x*((2+|C|)⁻¹ * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = x := by
      field_simp
      exact Real.sq_sqrt hx'.le

theorem theta_of_grh (h : DirichletLNonvanishingRightOfHalf) : Theta :=
  theta_of_zeta (zetaNonvanishing_of_GRH h)

end ArrayChowla.Ladder
end
end

-- Chowla.Freeze.Progression
/-! # Retention of complex correlation along a short progression

The residue classes modulo the fixed step are split into comparable
subprogressions. The last fragment is merged in each residue class.
-/

noncomputable section

noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Freeze

variable {N m L : ℕ} {f g : ℕ → ℂ} {δ ε : ℝ}

private theorem sum_partition {α : Type} [AddCommMonoid α]
    (P : FiniteProgressionPartition N) (u : ℕ → α) :
    ∑ j ∈ range N, u j =
      ∑ i : P.Label, ∑ j ∈ range (P.length i), u (P.start i + P.step i * j) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp P.equiv, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u (P.start i + P.step i * j))]
  simp only [P.equiv_val]

private theorem norm_card (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ = (n:ℝ) * ‖𝔼 i ∈ range n, f i‖ := by
  rw [← card_mul_expect, norm_mul, card_range, Complex.norm_natCast]

theorem progression (hm : 0 < m) (hL : 0 < L) (hfit : m*L ≤ N)
    (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, L ≤ n ∧ n < 2*L ∧ a + m*(n-1) < N ∧
      δ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖ := by
  obtain ⟨P,hstep,hlen⟩ :=
    FiniteProgressionPartition.exists_comparable_residue_partition N m L hm hL hfit
  have hN := (Nat.mul_pos hm hL).trans_le hfit
  have he : ∑ i : P.Label, (P.length i:ℝ) = N := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_partition P (fun _ => (1:ℝ))).symm
  have : Nonempty P.Label := ⟨(P.equiv.symm ⟨0,hN⟩).1⟩
  by_contra! hno
  have hlt : ‖∑ j ∈ range N, f j‖ < (N:ℝ)*δ := by
    rw [sum_partition P f, ← he,sum_mul]
    refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_))
    have hpos := hL.trans_le (hlen i).1
    have hpt := P.point_lt i (show P.length i-1 < P.length i by omega)
    rw [hstep i] at hpt ⊢
    rw [norm_card (fun j => f (P.start i + m*j))]
    exact mul_lt_mul_of_pos_left (hno (P.start i) (P.length i) (hlen i).1 (hlen i).2 hpt)
      (Nat.cast_pos.mpr hpos)
  rw [norm_card] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N))) hlt

theorem retain (hN : 0 < N) (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖)
    (hg : ∀ j < N, ‖f j - g j‖ ≤ ε) :
    δ - ε ≤ ‖𝔼 j ∈ range N, g j‖ := by
  have he : ‖𝔼 j ∈ range N, f j‖ - ‖𝔼 j ∈ range N, g j‖ ≤ ε := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le ⟨0,mem_range.mpr hN⟩ (fun i hi => hg _ (mem_range.mp hi)))
  linarith only [hf, he]

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Cell
/-! # Freezing a slowly varying approximation on one residue class -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Freeze
variable {N m a n : ℕ} {H R V : ℝ} {f g : ℕ → ℂ}

structure Cell (N m : ℕ) (H R V : ℝ) (f : ℕ → ℂ) (a n : ℕ) : Prop where
  pos : 0 < n
  long : H / V ≤ n
  last : a + m*(n-1) < N
  width : ∀ j < n, (m:ℝ)*j ≤ N * (1/(2*R^2))
  signal : R⁻¹ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖

lemma Cell.lt (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    a + m*j < N :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left m (show j ≤ n-1 by omega)) a).trans_lt h.last

lemma Cell.start (h : Cell N m H R V f a n) : a < N :=
  (Nat.le_add_right _ _).trans_lt h.last

lemma Cell.distance (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    |((a+m*j:ℕ):ℝ)-a| ≤ N * (1/(2*R^2)) := by
  rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact h.width j hj

lemma Cell.retain (h : Cell N m H R V f a n) (hR : 1 ≤ R) (hV : 2*R ≤ V)
    (hfg : ∀ j < n, ‖f (a + m*j) - g j‖ ≤ R * (1/(2*R^2))) :
    V⁻¹ ≤ ‖𝔼 j ∈ range n, g j‖ := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (Freeze.retain h.pos h.signal hfg)
  rw [← one_div V]
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  field_simp
  ring

lemma big (hR : 1 ≤ R) (hV : 8*R^4 ≤ V) : 2*R ≤ V := by
  have hr : R ≤ R^4 := le_self_pow₀ hR (by decide)
  linarith

theorem exists_cell (hm : 0 < m) (hmb : (m:ℝ) ≤ R) (hR : 1 ≤ R)
    (hV : 8*R^4 ≤ V) (hH : V ≤ H) (hN : H ≤ N*R)
    (hf : R⁻¹ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, Cell N m H R V f a n := by
  have hr := zero_lt_one.trans_le hR
  have hv := lt_of_lt_of_le (by positivity : 0 < 8*R^4) hV
  have hh := hv.trans_le hH
  let L := ⌈H / V⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L:ℝ) ≤ 2*(H / V) := by
    have h1 := (one_le_div hv).mpr hH
    have h2 : (L:ℝ) < H / V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1,h2]
  have hw : (m:ℝ) * (2*L) ≤ N * (1/(2*R^2)) := by
    calc
      _ ≤ R * (2*(2*(H/V))) :=
        mul_le_mul hmb (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity) hr.le
      _ ≤ R * (2*(2*((N*R)/(8*R^4)))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hfit : m*L ≤ N := by
    have h1 : 1/(2*R^2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [one_le_pow₀ hR (n := 2)])
    have h2 := hw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) h1)
    exact_mod_cast (show (m:ℝ)*L ≤ N from (mul_le_mul_of_nonneg_left
      (show (L:ℝ) ≤ 2*L by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)).trans h2)
  obtain ⟨a,n,hn,hn',hl,hs⟩ := progression hm hL hfit hf
  refine ⟨a,n,hL.trans_le hn,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn),hl,?_,hs⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2*L by exact_mod_cast (hj.trans hn').le)
    (Nat.cast_nonneg m)).trans hw

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Basic
/-! # Univariate polynomial orbits and frozen samples -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct BigOperators

namespace ArrayChowla.Freeze

abbrev wt (_i : Unit) : ℕ := 1

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

abbrev Poly := (D.filtration.realification.adaptedPolynomialFiltration wt).Group

/-- Integer values, viewed as a homomorphism on adapted logarithms. -/
def valAt (i : ℕ) : Poly D →* D.RealGroup :=
  (D.filtration.realification.polynomialOrbitEval wt (fun _ => (i:ℤ))).comp
    (D.filtration.realification.polynomialOrbitCoordinates wt).symm.toMonoidHom

def Bounded (a : D.RealGroup) (V : ℝ) : Prop :=
  ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ V

def Rational (r : D.RealGroup) (V : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ V ∧
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q

def sample (Φ : D.Space → ℂ) (b : Poly D) (a₀ r₀ : D.RealGroup) (i : ℕ) : ℂ :=
  Φ (QuotientGroup.mk (a₀ * valAt D i b * r₀))

def Weighted (Φ : D.Space → ℂ) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, w (a + t*j) * sample D Φ b a₀ r₀ (a + t*j)‖

variable {D}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Conclusion (T : D.Niltest wt) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, sample D T.observable b a₀ r₀ (a + t*j)‖

theorem unweighted {T : D.Niltest wt} {b : Poly D} {H V : ℝ} {ℓ : ℕ}
    (hw : Weighted D T.observable b H ℓ V (fun _ => 1)) :
    Conclusion T b H ℓ V := by
  simpa only [Weighted,Conclusion,one_mul] using hw

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Coordinates
/-! # Scalar coordinates on a long observation interval

When a polynomial is slow at scale H, passing to an observation window
of length up to exp(p) H costs one exponential factor per degree.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace ArrayChowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def coord (g : Poly D) (k : Fin d) : MvPolynomial Unit ℝ :=
  coordinate (((D.basis.baseChange ℝ).coord k).toAddMonoidHom)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

lemma coord_degree (g : Poly D) (k : Fin d) : (coord D g k).totalDegree ≤ s :=
  (degreeLE_one_iff_basis_totalDegree (D.basis.baseChange ℝ) s _).mp
    ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE k

lemma coord_value (g : Poly D) (k : Fin d) (x : ℕ) :
    (D.basis.baseChange ℝ).repr (valAt D x g).coord k =
      MvPolynomial.eval (fun _ => (x:ℝ)) (coord D g k) := by
  let G : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L) := g.coord.val
  have he : eval₂ (fun _ : Unit => (x:ℝ)) G = eval (fun _ => ((x:ℤ):ℚ)) G := by
    simpa only [map_natCast,Int.cast_natCast] using
      eval₂_algebraMap (S := ℝ) (fun _ => ((x:ℤ):ℚ)) G
  change (D.basis.baseChange ℝ).coord k (eval (fun _ => ((x:ℤ):ℚ)) G) = _
  rw [← he,coordinate_eval₂]
  rfl

def terms (s : ℕ) : ℕ := (s+1) * 2^s

lemma coord_count (g : Poly D) (k : Fin d) : (coord D g k).support.card ≤ terms s := by
  simpa only [Fintype.card_unit,terms,one_add_one_eq_two] using
    polynomial_support_card_le _ (coord_degree D g k)

private lemma scale (a : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ => a) α = a ^ Finsupp.weight wt α := by
  classical
  simp only [monomialScale, Finsupp.prod,prod_pow_eq_pow_sum,
    Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,wt,mul_one]

variable {D} {H N p δ : ℝ} {g : Poly D}

lemma rescale (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    (α : Unit →₀ ℕ) (k : Fin d) :
    |(coord D g k).coeff α| ≤
      Real.exp (p + s * p) / monomialScale (fun _ => N) α := by
  rw [coord, coeff_coordinate]
  by_cases h : s < Finsupp.weight wt α
  · have hz : coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α = 0 :=
      ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE α h
    rw [hz,map_zero,abs_zero,scale]
    positivity
  apply (hg α k).trans
  apply (div_le_div_iff₀
    (monomialScale_pos (fun _ => H) (fun _ => hH) α)
    (monomialScale_pos (fun _ => N) (fun _ => hN) α)).mpr
  rw [scale,scale,Real.exp_add,Real.exp_nat_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hN.le hNH _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hp)
    (le_of_not_gt h)) (by positivity)

lemma slow_size (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x : ℕ} (hx : (x:ℝ) ≤ N) :
    Bounded D (valAt D x g) (terms s * Real.exp (p + s*p)) := by
  intro k
  rw [coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  exact (abs_eval_le_scaled_box_bound _ _ _ (fun _ => hN) (Real.exp_pos _).le
    (fun α => rescale hp hH hN hNH hg α k) hv).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)

lemma slow_difference (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x y : ℕ} (hx : (x:ℝ) ≤ N) (hy : (y:ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hxy : |(x:ℝ)-y| ≤ N*δ) (k : Fin d) :
    |(D.basis.baseChange ℝ).repr (valAt D x g).coord k -
      (D.basis.baseChange ℝ).repr (valAt D y g).coord k| ≤
      terms s * Real.exp (p+s*p) * s * δ := by
  rw [coord_value,coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  have hw : ∀ _i : Unit, |(y:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg y)).trans_le hy
  have hu := abs_eval_sub_eval_scaled_box_bound _ _ _ _ (fun _ => hN) (Real.exp_pos _).le hδ
    (fun α => rescale hp hH hN hNH hg α k) hv hw (fun _ => hxy) (coord_degree D g k)
  rw [Fintype.card_unit,Nat.cast_one,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)
    (Nat.cast_nonneg s)) hδ)

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Maps
/-! # Quantitative maps on the common lattice cover -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace ArrayChowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

abbrev incl : E.RealGroup →* D.RealGroup :=
  realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι

def Compatible (q : ℕ) : Prop :=
  ∀ r : D.RealGroup, (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
    ∀ x ∈ E.realLattice, r⁻¹ * incl E D ι x * r ∈ D.realLattice

def Maps (q : ℕ) (U V : ℝ) : Prop :=
  ∀ a r : D.RealGroup, Bounded D a U →
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
      ∃ f : E.Space → D.Space,
        (let := E.metricSpace
         let := D.metricSpace
         ∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
        ∀ x : E.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk (a * incl E D ι x * r)

theorem exists_maps (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ), 0 ≤ p → (e:ℝ) ≤ p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, Compatible E D ι q →
      Maps E D ι q (Real.exp ((p+k)^k)) (Real.exp ((p+C)^C)) := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let T : Polynomial ℕ := Polynomial.X + 1 + Polynomial.C k
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C a)^a + (T+2)^2)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e E D ι p hp he hD hι q hq
  let t := p + 1 + k
  have ht1 : p+1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hpt : p ≤ t := (le_add_of_nonneg_right zero_le_one).trans ht1
  have ht := hp.trans hpt
  have hs : (t+a)^a + (t+2)^2 ≤ (p+C)^C := by
    simpa [T,t,Polynomial.eval₂_pow] using hbudget p hp
  have hH := (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr ht1)
  have he' : (Fintype.card (Fin e):ℝ) ≤ t := by simpa only [Fintype.card_fin] using he.trans hpt
  have hd' : (Fintype.card (Fin d):ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
    (E.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨A,_,ha,hA⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈Real.exp p⌉₊ t D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    ht hd' hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  obtain ⟨B,_,hb,hB⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
    E.basis D.basis ι ⌈Real.exp p⌉₊ ht he' hd' hH (fun i j => rationalHeightLE_ceil_exp (hι i j))
  have hAB : ((A*B:ℝ≥0):ℝ) ≤ Real.exp ((p+C)^C) := by
    refine (mul_le_mul ha hb B.coe_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hs
  intro x r hx hr
  have hx' := hA x (fun i => (hx i).trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by unfold t; linarith) _)))
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] K) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace_isIsometricSMul
    (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let f := frozenCosetMap E.realLattice D.realLattice (incl E D ι) x r (hq r hr)
  let := E.metricSpace
  let := D.metricSpace
  have hf : LipschitzWith (A*B) f :=
    lipschitz_frozenCosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
      D.realLattice_closed_discrete.1 _ x r (hq r hr) hB hx'
  exact ⟨f,fun y z => (hf.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right hAB dist_nonneg),
    fun _ => rfl⟩

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Grid
/-! # Integer arguments of a rational vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace ArrayChowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  {D : RationalFilteredNilmanifold L s d} {g : Poly D}

lemma grid_coeff (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) (α : Unit →₀ ℕ) :
    ∃ u : ℤ, (u:ℝ) = (q:ℝ)*(coord D g k).coeff α := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨a (α,k),?_⟩
  rw [coord,coeff_coordinate]
  exact congrFun ha (α,k)

lemma grid_value (hg : D.filtration.PolynomialRationalGrid D.basis wt q g) (x : ℕ) :
    (D.basis.baseChange ℝ).equivFun (valAt D x g).coord ∈ realDenominatorGrid q := by
  classical
  choose a ha using grid_coeff hg
  refine ⟨fun k => ∑ α ∈ (coord D g k).support, a k α * (x:ℤ) ^ α (),?_⟩
  funext k
  change (((∑ α ∈ (coord D g k).support, a k α * (x:ℤ)^α ()):ℤ):ℝ) =
    (q:ℝ)*(D.basis.baseChange ℝ).repr (valAt D x g).coord k
  rw [coord_value,MvPolynomial.eval_eq',mul_sum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Fintype.prod_unique]
  refine sum_congr rfl (fun α _ => ?_)
  rw [ha k α]
  ring

lemma coord_rational (hq : 0 < q) (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) :
    ∃ P : MvPolynomial Unit ℚ, P.totalDegree ≤ s ∧ (∀ α, (P.coeff α).den ∣ q) ∧
      P.map (algebraMap ℚ ℝ) = coord D g k := by
  classical
  choose u hu using grid_coeff hg k
  let P := ∑ α ∈ (coord D g k).support, MvPolynomial.monomial α ((u α : ℚ) / q)
  have hcoeff (α : Unit →₀ ℕ) :
      P.coeff α = if α ∈ (coord D g k).support then (u α:ℚ)/q else 0 := by
    simp [P,MvPolynomial.coeff_monomial]
  have heq : P.map (algebraMap ℚ ℝ) = coord D g k := by
    ext α
    rw [MvPolynomial.coeff_map,hcoeff]
    split_ifs with h
    · rw [map_div₀,map_intCast,map_natCast]
      exact (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mpr
        ((hu α).trans (mul_comm _ _))
    · rw [map_zero,MvPolynomial.notMem_support_iff.mp h]
  refine ⟨P,?_,?_,heq⟩
  · have ht := coord_degree D g k
    rw [← heq,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℝ).injective] at ht
    exact ht
  intro α
  rw [hcoeff]
  split_ifs
  · have hd := Rat.den_dvd (u α) (q:ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast] at hd
    exact Int.natCast_dvd_natCast.mp hd
  · simp

end ArrayChowla.Freeze
end
end
