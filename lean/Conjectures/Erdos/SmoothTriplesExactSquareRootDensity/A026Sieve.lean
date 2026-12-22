import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A005PrimeTwist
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

-- Chowla.Sieve.Independent
/-! # Finite independence over distinct prime moduli -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {κ ι Ω V J : Type*} [Fintype Ω] [Nonempty Ω]

/-- Independence of arbitrary functions on disjoint blocks of primes. -/
def Independent (X : Ω → κ → V) : Prop :=
  ∀ (S T : Finset κ), Disjoint S T → ∀ (f g : (κ → V) → ℝ), Reads S f → Reads T g →
    (𝔼 x, f (X x) * g (X x)) = (𝔼 x, f (X x)) * (𝔼 x, g (X x))

lemma Independent.prod {X : Ω → κ → V} (hX : Independent X)
    (S : Finset J) (B : J → Finset κ) (f : J → (κ → V) → ℝ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hf : ∀ i, Reads (B i) (f i)) :
    (𝔼 x, ∏ i ∈ S, f i (X x)) = ∏ i ∈ S, 𝔼 x, f i (X x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (B i) (S.biUnion B) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp'
      exact disjoint_left.mp (hdis i j fun h => hi (h.symm ▸ hj)) hp hjp
    have hr : Reads (S.biUnion B) (fun x => ∏ j ∈ S, f j x) :=
      fun x y h => prod_congr rfl fun j hj =>
        hf j x y fun p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)
    simp only [prod_insert hi]
    exact (hX _ _ hd _ _ (hf i) hr).trans (congrArg ((𝔼 x, f i (X x)) * ·) ih)

lemma Independent.coord_prod {X : Ω → κ → V} (hX : Independent X)
    (B : Finset κ) (f : κ → V → ℝ) :
    (𝔼 x, ∏ p ∈ B, f p (X x p)) = ∏ p ∈ B, 𝔼 x, f p (X x p) := by
  classical
  exact hX.prod B (fun p => {p}) (fun p y => f p (y p))
    (fun i j hij => by simp [hij]) (fun p x y h => congrArg _ (h p (by simp)))

/-- Unit-size factors allow an additive telescoping error. -/
lemma prod_diff_le_sum (S : Finset J) (f g a : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i, |f i - g i| ≤ a i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hf' : |∏ i ∈ S, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have he (u v x y : ℝ) : u*x-v*y = (u-v)*x + v*(x-y) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hf').trans (h i))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

/-- For factors close to one, the error is multiplicative. -/
lemma prod_diff_one (S : Finset J) (f a : J → ℝ)
    (h : ∀ i, |f i - 1| ≤ a i) :
    |(∏ i ∈ S, f i) - 1| ≤ (∏ i ∈ S, (1 + a i)) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hf : |∏ i ∈ S, f i| ≤ ∏ i ∈ S, (1 + a i) := by
      have ht := abs_add_le (∏ i ∈ S, f i - 1) 1
      rw [sub_add_cancel, abs_one] at ht
      linarith
    have he (u x : ℝ) : u*x-1 = (u-1)*x + (x-1) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht := mul_le_mul (h i) hf (abs_nonneg _) ((abs_nonneg _).trans (h i))
    linarith

variable [DecidableEq ι]

lemma block_reads (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Reads B (block q B r S) := by
  intro x y h
  unfold block
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have he : hits B x i = hits B y i := by
    unfold hits
    rw [filter_congr (show ∀ p ∈ B, i ∈ x p ↔ i ∈ y p from fun p hp => by rw [h p hp])]
  rw [he]

lemma total_hits (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    ∑ i ∈ S, hits B x i = ∑ p ∈ B, number S (x p) := by
  simp only [hits, number, card_filter]
  rw [sum_comm]

lemma no_hit_prod (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    (if ∑ i ∈ S, hits B x i = 0 then (1 : ℝ) else 0) = ∏ p ∈ B, miss S (x p) := by
  rw [total_hits]
  split
  next h =>
    symm
    refine prod_eq_one fun p hp => ?_
    have hz := (single_le_sum (f := fun p => number S (x p)) (fun _ _ => Nat.zero_le _) hp)
    simp [miss, Nat.eq_zero_of_le_zero (hz.trans h.le)]
  next h =>
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero h
    symm
    exact prod_eq_zero hp (by simp [miss, hp'])

/-- The first two moments at each prime, and independence over different primes. -/
structure ResidueLaw (q : κ → ℕ) (S : Finset ι) (X : Ω → κ → Finset ι) : Prop where
  indep : Independent X
  single : ∀ p, ∀ i ∈ S, (𝔼 x, hit i (X x p)) = (q p : ℝ)⁻¹
  pair : ∀ p, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x p) * hit j (X x p)) = ((q p : ℝ)⁻¹) ^ 2

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Bounds
/-! # Quantitative moments of the sieve

All constants are explicit. The comparison theorem takes as input a
cylinder discrepancy between the true sample and a residue experiment.
It allows one common cutoff independent of the tested cylinder. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {κ ι Ω J Δ : Type*} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Error for one block and t distinct forms. -/
def blockError (q : κ → ℕ) (B : Finset κ) (r t : ℕ) : ℝ :=
  (density q B ^ t)⁻¹ *
    ((∏ p ∈ B, (1 + (4 : ℝ)^t * (t * (q p : ℝ)⁻¹))) / 2 ^ (2 * r) +
      ∑ p ∈ B, (t : ℝ)^2 * ((q p : ℝ)⁻¹)^2)

variable {q : κ → ℕ} {S : Finset ι} {X : Ω → κ → Finset ι}

lemma ResidueLaw.no_hit (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    |(𝔼 x, ∏ p ∈ B, miss S (X x p)) - density q B ^ S.card| ≤
      ∑ p ∈ B, (S.card : ℝ)^2 * ((q p : ℝ)⁻¹)^2 := by
  have hu (p : κ) : (q p : ℝ)⁻¹ ≤ 1 :=
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast show 1 < q p from hq p)).le
  rw [hX.indep.coord_prod B (fun _ => miss S), density, ← prod_pow]
  refine prod_diff_le_sum B _ _ _ ?_ ?_ ?_
  · intro p
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro x _
    unfold miss
    split <;> simp
  · intro p
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hu p)) _)]
    exact pow_le_one₀ (sub_nonneg.mpr (hu p)) (sub_le_self _ (by positivity))
  · intro p
    exact miss_error (X := fun x => X x p) (by positivity) (hu p)
      (hX.single p) (hX.pair p)

lemma ResidueLaw.moment (hX : ResidueLaw q S X) (B : Finset κ) :
    (𝔼 x, (4 : ℝ) ^ (∑ i ∈ S, hits B (X x) i)) ≤
      ∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹)) := by
  simp only [total_hits, ← prod_pow_eq_pow_sum]
  rw [hX.indep.coord_prod B (fun _ A => (4 : ℝ) ^ number S A)]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by positivity)
    fun p _ => exponential_moment (X := fun x => X x p) (hX.single p)

lemma ResidueLaw.truncation (hX : ResidueLaw q S X) (B : Finset κ) (r : ℕ) :
    |(𝔼 x, ∏ i ∈ S, trunc r (hits B (X x) i)) - (𝔼 x, ∏ p ∈ B, miss S (X x p))| ≤
      (∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹))) / 2 ^ (2*r) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hX.moment B) (by positivity : 0 ≤ (2 : ℝ)^(2*r)))
  rw [div_eq_mul_inv, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [← no_hit_prod, ← div_eq_mul_inv]
  exact trunc_prod_error S (hits B (X x)) r

theorem ResidueLaw.error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) :
    |(𝔼 x, block q B r S (X x)) - 1| ≤ blockError q B r S.card := by
  have hd : 0 < density q B ^ S.card := pow_pos (density_pos hq B) _
  simp only [block, blockError]
  conv_lhs => rw [← mul_expect, ← inv_mul_cancel₀ hd.ne', ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hd)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hd).le
  exact (abs_sub_le _ _ _).trans (add_le_add (hX.truncation B r) (hX.no_hit hq B))

variable [Fintype J]

/-- Error coming from the independent residue model. -/
def modelError (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  (∏ j, (1 + blockError q (B j) (r j) t)) - 1

/-- Sum of the absolute coefficients of the expansion weighted by modulus. -/
def expansionCost (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  ∏ j, (density q (B j) ^ t)⁻¹ * cost q (B j) (r j) ^ t

theorem ResidueLaw.mixed_error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    |(𝔼 x, ∏ j, block q (B j) (r j) S (X x)) - 1| ≤ modelError q B r S.card := by
  rw [hX.indep.prod univ B (fun j => block q (B j) (r j) S) hdis
    (fun j => block_reads q (B j) (r j) S)]
  exact prod_diff_one univ _ _ (fun j => hX.error hq (B j) (r j))

variable [Fintype Δ]

/-- A weighted observation of the actual divisibility table agrees
with the ideal model on every cylinder, to error δ times the modulus. -/
def Discrepancy (q : κ → ℕ) (Y : Δ → κ → Finset ι) (w : Δ → ℝ)
    (X : Δ → Ω → κ → Finset ι) (δ : ℝ) : Prop :=
  ∀ T f, Reads T f → (∀ x, |f x| ≤ 1) →
    |(𝔼 y, w y * f (Y y)) - (𝔼 y, w y * (𝔼 x, f (X y x)))| ≤
      δ * ∏ p ∈ T, (q p : ℝ)

theorem mixed_moment {X : Δ → Ω → κ → Finset ι} (hX : ∀ y, ResidueLaw q S (X y)) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (n : Δ → ι → ℕ) (w : Δ → ℝ) (hw : ∀ y, |w y| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    [Nonempty Δ] (h : Discrepancy q (fun y p => S.filter fun i => q p ∣ n y i) w X δ) :
    |(𝔼 y, w y * ∏ i ∈ S, majorant q B r (n y i)) - (𝔼 y, w y)| ≤
      δ * expansionCost q B r S.card + modelError q B r S.card := by
  let Y : Δ → κ → Finset ι := fun y p => S.filter fun i => q p ∣ n y i
  let A : ((κ → Finset ι) → ℝ) → ℝ := fun f => 𝔼 y, w y * f (Y y)
  let C : ((κ → Finset ι) → ℝ) → ℝ := fun f => (𝔼 y, w y * (𝔼 x, f (X y x)))
  let F : (κ → Finset ι) → ℝ := fun x => ∏ j, block q (B j) (r j) S x
  have hex : Expansion q F (expansionCost q B r S.card) :=
    Expansion.prod (fun p => (show 1 ≤ 2 by decide).trans (hq p)) univ
      (fun j => block q (B j) (r j) S) _ (fun j _ => expansion_block hq _ _ _)
  have hcomp : |A F - C F| ≤ δ * expansionCost q B r S.card := by
    apply hex.compare A C _ _ _ _ hδ h
    · intro f g
      simp only [A, mul_add, expect_add_distrib]
    · intro f g
      simp only [C, expect_add_distrib, mul_add]
    · intro c f
      simp only [A, mul_left_comm _ c, mul_expect]
    · intro c f
      simp only [C, ← mul_expect, mul_left_comm _ c]
  have hid : |C F - (𝔼 y, w y)| ≤ modelError q B r S.card := by
    unfold C
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro y _
    rw [← mul_sub_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw y)).trans
      ((hX y).mixed_error hq B r hdis)
  simp only [prod_majorant_eq]
  exact (abs_sub_le _ (C F) _).trans (add_le_add hcomp hid)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.CRT
/-! # The full-modulus residue model

A CRT idempotent permits one to translate the first block of residues
independently of a disjoint second block. For a system of additive
forms, surjectivity of each pair then identifies the local moments.
The ambient modulus may be arbitrarily large. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

variable {G H κ ι : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma expect_translate (f : G → ℝ) (y : G) :
    (𝔼 x, f (x + y)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

lemma expect_hom (L : G →+ H) (hL : Function.Surjective L) (f : H → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have h (y : H) : (𝔼 x, f (L x + y)) = 𝔼 x, f (L x) := by
    obtain ⟨z, rfl⟩ := hL y
    simp only [← map_add]
    exact expect_translate (fun x => f (L x)) z
  calc
    _ = 𝔼 y, 𝔼 x, f (L x + y) := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (L x + y) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (L x + y)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
      simp only [ht, Fintype.expect_const]

lemma expect_hom_value [DecidableEq H] (L : G →+ H) (hL : Function.Surjective L) (b : H) :
    (𝔼 x, if L x = b then (1 : ℝ) else 0) = (Fintype.card H : ℝ)⁻¹ := by
  rw [expect_hom L hL (fun y => if y = b then (1 : ℝ) else 0)]
  simp

/-- A coordinate switch equal to 1 on S and 0 on T. -/
lemma crt_switch {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (S T : Finset κ) (hd : Disjoint S T) :
    ∃ d : ℕ, (∀ p ∈ S, (d : ZMod (q p)) = 1) ∧
      (∀ p ∈ T, (d : ZMod (q p)) = 0) := by
  have h : (∏ p ∈ S, q p).Coprime (∏ p ∈ T, q p) := by
    refine Nat.coprime_prod_left_iff.mpr fun i hi => Nat.coprime_prod_right_iff.mpr fun j hj =>
      hc i j (fun h => disjoint_left.mp hd hi (h.symm ▸ hj))
  obtain ⟨d, hd1, hd0⟩ := Nat.chineseRemainder h 1 0
  refine ⟨d, fun p hp => ?_, fun p hp => ?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff d 1 (q p)).mpr
      (hd1.of_dvd (dvd_prod_of_mem q hp))
  · simpa using (ZMod.natCast_eq_natCast_iff d 0 (q p)).mpr
      (hd0.of_dvd (dvd_prod_of_mem q hp))

variable [DecidableEq ι]

/-- Recording a zero set separately at each prime. -/
def record {q : κ → ℕ} (S : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p))
    (b : ∀ p, ι → ZMod (q p)) (x : G) (p : κ) : Finset ι :=
  S.filter fun i => L p i x = b p i

omit [DecidableEq ι] in
lemma record_independent {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (V : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p)) :
    Independent (record V L b) := by
  intro S T hd f g hf hg
  obtain ⟨d, h1, h0⟩ := crt_switch hc S T hd
  have hf' (x y : G) : f (record V L b (x + d • y)) = f (record V L b (x + y)) := by
    apply hf
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h1 p hp, one_mul]
  have hg' (x y : G) : g (record V L b (x + d • y)) = g (record V L b x) := by
    apply hg
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h0 p hp, zero_mul, add_zero]
  have h (y : G) :
      (𝔼 x, f (record V L b (x + y)) * g (record V L b x)) =
        𝔼 x, f (record V L b x) * g (record V L b x) := by
    have hh := expect_translate (fun x => f (record V L b x) * g (record V L b x)) (d • y)
    simpa only [hf', hg'] using hh
  calc
    _ = 𝔼 y, 𝔼 x, f (record V L b (x + y)) * g (record V L b x) := by
      simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (record V L b (x + y)) * g (record V L b x) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (record V L b (x + y))) = 𝔼 y, f (record V L b y) :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

theorem record_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (V : Finset ι)
    (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p))
    (hs : ∀ p, ∀ i ∈ V, Function.Surjective (L p i))
    (hp : ∀ p, ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L p i).prod (L p j))) :
    ResidueLaw q V (record V L b) := by
  refine ⟨record_independent hc V L b, ?_, ?_⟩
  · intro p i hi
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    simpa only [record, hit, mem_filter, hi, true_and, ZMod.card] using!
      expect_hom_value (L p i) (hs p i hi) (b p i)
  · intro p i hi j hj hij
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    have he (x : G) : hit i (record V L b x p) * hit j (record V L b x p) =
        if ((L p i).prod (L p j)) x = (b p i, b p j) then (1 : ℝ) else 0 := by
      simp only [record, hit, mem_filter, hi, hj, true_and, AddMonoidHom.prod_apply,
        Prod.mk.injEq]
      by_cases hi' : L p i x = b p i <;> simp [hi']
    simp only [he, expect_hom_value _ (hp p i hi j hj hij), Fintype.card_prod, ZMod.card,
      Nat.cast_mul, mul_inv, sq]

variable {Q : ℕ} [NeZero Q]

/-- A full residue experiment on a group projecting onto every residue pair. -/
theorem residue_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (hd : ∀ p, q p ∣ Q)
    (V : Finset ι) (L : ι → G →+ ZMod Q) (a : ι → ℕ)
    (hs : ∀ i ∈ V, Function.Surjective (L i))
    (hp : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L i).prod (L j))) :
    ResidueLaw q V (fun x p => V.filter fun i => q p ∣ (L i x).val + a i) := by
  let C (p : κ) := ZMod.castHom (hd p) (ZMod (q p))
  let A (p : κ) (i : ι) := (C p).toAddMonoidHom.comp (L i)
  let b (p : κ) (i : ι) := -(a i : ZMod (q p))
  have h (x : G) (p : κ) : V.filter (fun i => q p ∣ (L i x).val + a i) = record V A b x p := by
    refine filter_congr fun i _ => ?_
    change q p ∣ (L i x).val + a i ↔ C p (L i x) = -(a i : ZMod (q p))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← eq_neg_iff_add_eq_zero]
    simp only [C, ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [h]
  apply record_law hq hc V A b
  · intro p i hi
    exact (ZMod.castHom_surjective (hd p)).comp (hs i hi)
  · intro p i hi j hj hij z
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective (hd p) z.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (hd p) z.2
    obtain ⟨x, hx⟩ := hp i hi j hj hij (a, b)
    simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at hx
    exact ⟨x, Prod.ext (by change C p (L i x) = z.1; rw [hx.1]; exact ha)
      (by change C p (L j x) = z.2; rw [hx.2]; exact hb)⟩

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Boundary
/-! # Boundary cost for a bounded translation

Each coordinate of a cube is uniform. Moving it forward by at most
D can cross either endpoint of the support or the cyclic wrap point
only within D residues of that point. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {N : ℕ} [NeZero N] {ι G : Type*} [AddCommGroup G] [Fintype G]

def crossing (u D z : ℕ) : ℝ := if z ∈ Ico (u-D) u then 1 else 0

lemma crossing_nonneg (u D z : ℕ) : 0 ≤ crossing u D z := by
  unfold crossing
  split <;> simp

lemma crossing_bound (u D : ℕ) :
    (𝔼 z : ZMod N, crossing u D z.val) ≤ (D : ℝ) / N := by
  let R := univ.filter fun z : ZMod N => z.val ∈ Ico (u-D) u
  have h : R.card ≤ D := by
    calc
      _ = (R.image ZMod.val).card := (card_image_of_injective _ (ZMod.val_injective N)).symm
      _ ≤ (Ico (u-D) u).card := by
        apply card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ha).2
      _ ≤ D := by rw [Nat.card_Ico]; omega
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold crossing
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

def boundary (N A B D z : ℕ) : ℝ :=
  crossing N D z + crossing A D z + crossing B D z

lemma boundary_nonneg (A B D N z : ℕ) : 0 ≤ boundary N A B D z :=
  (add_nonneg) (add_nonneg (crossing_nonneg _ _ _) (crossing_nonneg _ _ _))
    (crossing_nonneg _ _ _)

lemma boundary_bound (A B D : ℕ) (L : G →+ ZMod N) (hs : Function.Surjective L) :
    (𝔼 x, boundary N A B D (L x).val) ≤ 3 * ((D : ℝ) / N) := by
  rw [expect_hom L hs (fun z => boundary N A B D z.val)]
  simp only [boundary, expect_add_distrib]
  linarith [crossing_bound (N := N) N D, crossing_bound (N := N) A D,
    crossing_bound (N := N) B D]

lemma safe_add {D A B a : ℕ} (z : ZMod N) (ha : a ≤ D)
    (hs : boundary N A B D z.val < 1) :
    (z + a).val = z.val + a ∧
      ((z + a).val ∈ Ico A B ↔ z.val ∈ Ico A B) := by
  have hs' : z.val ∉ Ico (N-D) N ∧ z.val ∉ Ico (A-D) A ∧ z.val ∉ Ico (B-D) B := by
    unfold boundary crossing at hs
    split_ifs at hs <;> first | linarith | tauto
  simp only [mem_Ico] at hs' ⊢
  have hN := z.val_lt
  have han : a < N := by omega
  have hl : z.val + (a : ZMod N).val < N := by rw [ZMod.val_natCast_of_lt han]; omega
  rw [ZMod.val_add_of_lt hl, ZMod.val_natCast_of_lt han]
  omega

def window (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) : ℝ :=
  if ∀ i ∈ U, (L i x).val ∈ Ico A B then 1 else 0

omit [Fintype G] [NeZero N] in
lemma abs_window_le (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) :
    |window U A B L x| ≤ 1 := by
  unfold window
  split <;> simp

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Transfer
/-! # Transferring joint moments from a full residue experiment

Every cylinder is tested by moving the starting point by a small
representative of an ideal residue vector. Affine offsets at the ideal
vertices depend on the starting point. This accounts for wraparound
already present in the original cube before it is translated. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {κ ι G H J : Type*} [DecidableEq ι] [AddCommGroup G] [AddCommGroup H]
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Every ideal shift lifts on the tested cylinder with small integer increments. -/
def SmallLifts (q : κ → ℕ) (U : Finset ι) (L : ι → G →+ ZMod N)
    (M : ι → H →+ ZMod Q) (d : ℕ) : Prop :=
  ∀ (T : Finset κ) (y : H), ∃ t : G, ∀ i ∈ U, ∃ a : ℕ, a ≤ d * ∏ p ∈ T, q p ∧
    L i t = a ∧ ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))

variable {q : κ → ℕ} {U S : Finset ι} {L : ι → G →+ ZMod N} {M : ι → H →+ ZMod Q}

/- Discrepancy of the test at one sample, allowing for a possible boundary crossing. -/
omit [NeZero Q] [DecidableEq ι] in
lemma translation_error (A B D : ℕ) (hsub : S ⊆ U) (T : Finset κ)
    (f : (κ → Finset ι) → ℝ) (hf : Reads T f) (hf' : ∀ x, |f x| ≤ 1)
    (x t : G) (y : H) (ht : ∀ i ∈ U, ∃ a : ℕ, a ≤ D ∧ L i t = a ∧
      ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))) :
    |window U A B L (x+t) * f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) -
      window U A B L x * f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)|
      ≤ 2 * ∑ i ∈ U, boundary N A B D (L i x).val := by
  by_cases h : ∀ i ∈ U, boundary N A B D (L i x).val < 1
  · have hw : window U A B L (x+t) = window U A B L x := by
      have hw' (i) (hi : i ∈ U) : (L i (x+t)).val ∈ Ico A B ↔ (L i x).val ∈ Ico A B := by
        obtain ⟨a, ha, he, _⟩ := ht i hi
        rw [map_add, he]
        exact (safe_add (L i x) ha (h i hi)).2
      unfold window
      simp only [show (∀ i ∈ U, (L i (x+t)).val ∈ Ico A B) ↔ ∀ i ∈ U, (L i x).val ∈ Ico A B
        from forall_congr' fun i => forall_congr' fun hi => hw' i hi]
    have he : f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) =
        f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val) := by
      apply hf
      intro p hp
      refine filter_congr fun i hi => ?_
      obtain ⟨a, ha, he, hres⟩ := ht i (hsub hi)
      rw [map_add, he, (safe_add (L i x) ha (h i (hsub hi))).1, add_comm (L i x).val,
        ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_add, hres p hp]
    rw [hw, he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => boundary_nonneg _ _ _ _ _)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    have hsum : 1 ≤ ∑ i ∈ U, boundary N A B D (L i x).val :=
      h.trans (single_le_sum (f := fun i => boundary N A B D (L i x).val)
        (fun _ _ => boundary_nonneg _ _ _ _ _) hi)
    have hterm (z : G) (u) : |window U A B L z * f u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_window_le _ _ _ _ _)).trans (hf' _)
    refine (abs_sub _ _).trans ((add_le_add (hterm _ _) (hterm _ _)).trans ?_)
    linarith

variable [Fintype G] [Fintype H]

omit [NeZero Q] [DecidableEq ι] in
theorem SmallLifts.discrepancy {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i)) (hsub : S ⊆ U) (A B : ℕ) :
    Discrepancy q (fun x p => S.filter fun i => q p ∣ (L i x).val) (window U A B L)
      (fun x y p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
      (6 * U.card * d / (N : ℝ)) := by
  intro T f hf hf'
  let g (x : G) := window U A B L x * f (fun p => S.filter fun i => q p ∣ (L i x).val)
  let k (x : G) (y : H) := window U A B L x *
    f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
  let D := d * ∏ p ∈ T, q p
  have hy (y : H) : |(𝔼 x, g x) - (𝔼 x, k x y)| ≤
      6 * U.card * d / (N : ℝ) * ∏ p ∈ T, (q p : ℝ) := by
    obtain ⟨t, ht⟩ := hl T y
    rw [← expect_translate g t, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 x, 2 * ∑ i ∈ U, boundary N A B D (L i x).val :=
        expect_le_expect fun x _ => translation_error A B D hsub T f hf hf' x t y ht
      _ = 2 * ∑ i ∈ U, 𝔼 x, boundary N A B D (L i x).val := by
        rw [← mul_expect, expect_sum_comm]
      _ ≤ 2 * ∑ _i ∈ U, 3 * ((D : ℝ) / N) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
          boundary_bound A B D (L i) (hs i hi)) (by norm_num)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp only [D, Nat.cast_mul, Nat.cast_prod]
        ring
  have hc := (abs_expect_le univ (fun y => (𝔼 x, g x) - (𝔼 x, k x y))).trans
    (expect_le univ_nonempty (fun y _ => hy y))
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm] at hc
  simp only [k, ← mul_expect] at hc
  exact hc

variable [Fintype J]

theorem SmallLifts.mixed {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i))
    (hs' : ∀ i ∈ U, Function.Surjective (M i))
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Function.Surjective ((M i).prod (M j)))
    (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hd : ∀ p, q p ∣ Q) (hsub : S ⊆ U) (A B : ℕ)
    (bands : J → Finset κ) (r : J → ℕ)
    (hdis : ∀ i j, i ≠ j → Disjoint (bands i) (bands j)) :
    |(𝔼 x, window U A B L x * ∏ i ∈ S, majorant q bands r (L i x).val) -
      (𝔼 x, window U A B L x)| ≤
      6 * U.card * d / (N : ℝ) * expansionCost q bands r S.card +
        modelError q bands r S.card := by
  exact mixed_moment (fun x => residue_law hq hc hd S M (fun i => (L i x).val)
    (fun i hi => hs' i (hsub hi))
    (fun i hi j hj => hp i (hsub hi) j (hsub hj))) hq bands r hdis
    (fun x i => (L i x).val) _ (abs_window_le U A B L) (by positivity)
    (hl.discrepancy hs hsub A B)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Cubes
/-! # Mixed moments of the block sieve on cyclic cubes -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve

abbrev Vertex (s : ℕ) := Fin s → Bool

abbrev Cube (N s : ℕ) := (Fin s → ZMod N) × ZMod N

variable {N Q s : ℕ}

/-- Evaluation at a cube vertex, as an additive homomorphism. -/
def vertex (N : ℕ) (ω : Vertex s) : Cube N s →+ ZMod N where
  toFun x := x.2 + cubeShift x.1 ω
  map_zero' := by simp [cubeShift]
  map_add' x y := by
    have h (i : Fin s) : (if ω i then x.1 i + y.1 i else 0) =
        (if ω i then x.1 i else 0) + (if ω i then y.1 i else 0) := by split <;> simp
    simp only [cubeShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib]
    abel

lemma vertex_apply (ω : Vertex s) (x : Cube N s) :
    vertex N ω x = x.2 + cubeShift x.1 ω := rfl

lemma vertex_surj (ω : Vertex s) : Function.Surjective (vertex N ω) := by
  intro x
  exact ⟨(0, x), by simp [vertex_apply, cubeShift]⟩

private lemma step_one (i : Fin s) (a : ZMod N) (ω : Vertex s) :
    cubeShift (fun j => if j = i then a else 0) ω = if ω i then a else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma vertex_pair_surj (ω τ : Vertex s) (h : ω ≠ τ) :
    Function.Surjective ((vertex N ω).prod (vertex N τ)) := by
  intro z
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ τ i := not_forall.mp (fun h' => h (funext h'))
  cases ha : ω i <;> cases hb : τ i
  · exact (hi (ha.trans hb.symm)).elim
  · exact ⟨((fun j => if j = i then z.2 - z.1 else 0), z.1), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact ⟨((fun j => if j = i then z.1 - z.2 else 0), z.2), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact (hi (ha.trans hb.symm)).elim

variable {κ J : Type*} {q : κ → ℕ}

/-- The cylinder modulus only needs to bound each *step*. The loss
in shifting a vertex is at most the number of coordinates. -/
theorem cube_small_lifts [NeZero Q] (hq : ∀ p, 2 ≤ q p) (hd : ∀ p, q p ∣ Q)
    (N s : ℕ) : SmallLifts q univ (vertex (s := s) N) (vertex Q) (s+1) := by
  intro T y
  let D := ∏ p ∈ T, q p
  have hD : 0 < D := prod_pos fun p _ => by have := hq p; omega
  let u (a : ZMod Q) := a.val % D
  have hu (a : ZMod Q) : u a ≤ D := (Nat.mod_lt _ hD).le
  let t : Cube N s := (fun i => (u (y.1 i) : ZMod N), (u y.2 : ZMod N))
  refine ⟨t, fun ω _ => ?_⟩
  let a := u y.2 + ∑ i, if ω i then u (y.1 i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · have hb : (∑ i, if ω i then u (y.1 i) else 0) ≤ s * D := by
      calc
        _ ≤ ∑ _ : Fin s, D := sum_le_sum fun i _ => by split; exact hu _; exact Nat.zero_le _
        _ = _ := by simp
    change u y.2 + _ ≤ (s + 1) * D
    rw [add_mul, one_mul]
    have := hu y.2
    omega
  · simp [a, vertex_apply, cubeShift, t]
  · intro p hp
    let C := ZMod.castHom (hd p) (ZMod (q p))
    have hres (z : ZMod Q) : (u z : ZMod (q p)) = C z := by
      simp only [u, C, ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd z.val (dvd_prod_of_mem q hp)
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hd p)]
    change _ = C (vertex Q ω y)
    simp [a, vertex_apply, cubeShift, hres]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

/-- Error at a subset of t vertices of an s-cube. -/
def cubeError [Fintype J] (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (N s t : ℕ) : ℝ :=
  6 * (2 : ℝ)^s * (s+1) / N * expansionCost q B r t + modelError q B r t

variable [Fintype κ] [Fintype J] [NeZero N]

theorem cube_mixed (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (S : Finset (Vertex s)) (lo hi : ℕ) :
    |(𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω ∈ S, majorant q B r (vertex N ω x).val) -
      (𝔼 x : Cube N s, window univ lo hi (vertex N) x)| ≤ cubeError q B r N s S.card := by
  let Q := ∏ p, q p
  have : NeZero Q := ⟨(show 0 < Q from prod_pos fun p _ => by have := hq p; omega).ne'⟩
  have hd (p : κ) : q p ∣ Q := dvd_prod_of_mem q (mem_univ p)
  have h := (cube_small_lifts hq hd N s).mixed
    (fun i _ => vertex_surj i) (fun i _ => vertex_surj i)
    (fun i _ j _ => vertex_pair_surj i j) hq hc hd (subset_univ S) lo hi B r hdis
  simpa [cubeError, Vertex, Fintype.card_fun] using h

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Gowers
/-! # Gowers bounds for the centered sieve on an interval -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve

/-- Inclusion-exclusion on the set of tested forms. -/
theorem centered_moment {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    (U : Finset ι) (hu : U.Nonempty) (w : Ω → ℝ) (f : Ω → ι → ℝ)
    {ε : ℝ} (h : ∀ S ⊆ U, |(𝔼 x, w x * ∏ i ∈ S, f x i) - 𝔼 x, w x| ≤ ε) :
    |𝔼 x, w x * ∏ i ∈ U, (f x i - 1)| ≤ (2 : ℝ)^U.card * ε := by
  have hz : (∑ T ∈ U.powerset, (-1 : ℝ)^T.card) = 0 := by
    have he := congrArg (fun z : ℤ => (z : ℝ))
      (sum_powerset_neg_one_pow_card_of_nonempty hu)
    push_cast at he
    exact he
  have he (x : Ω) :
      w x * ∏ i ∈ U, (f x i - 1) =
      ∑ T ∈ U.powerset, (-1 : ℝ)^T.card * (w x * ∏ i ∈ U \ T, f x i - w x) := by
    rw [prod_sub (f x) (fun _ => 1) U]
    simp only [prod_const_one, mul_one, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hz, zero_mul, sub_zero, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp only [he]
  rw [expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ U.powerset, ε := by
      refine sum_le_sum fun T _ => ?_
      rw [← mul_expect, expect_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact h _ sdiff_subset
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

variable {κ J : Type*} [Fintype J]

/-- The discrepancy is supported on the half-open interval in canonical
representatives. No comparison between its endpoints and N is required. -/
def centered (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then ((majorant q B r z.val - 1 : ℝ) : ℂ) else 0

private lemma conjugation_real (j : ℕ) (a : ℝ) :
    conjugationPower j (a : ℂ) = (a : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower, ih]

variable {N s : ℕ}

lemma centered_product (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (x : Cube N s) :
    mixedCubeProduct (fun _ : Vertex s => centered q B r lo hi) x.1 x.2 =
      ((window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) : ℝ) : ℂ) := by
  unfold mixedCubeProduct window
  split
  next h =>
    rw [one_mul, Complex.ofReal_prod]
    refine prod_congr rfl fun ω hω => ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_left (h ω hω), conjugation_real]
  next h =>
    rw [zero_mul, Complex.ofReal_zero]
    push Not at h
    obtain ⟨ω, hω, hn⟩ := h
    refine prod_eq_zero hω ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_right hn, map_zero]

variable [NeZero N]

lemma centered_gowersMoment (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (s N : ℕ) [NeZero N] :
    (gowersMoment s (centered q B r lo hi (N := N))).re =
      𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) := by
  let f (x : Cube N s) := mixedCubeProduct
    (fun _ : Vertex s => centered q B r lo hi) x.1 x.2
  have he : gowersMoment s (centered q B r lo hi (N := N)) = 𝔼 x, f x := by
    rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
    symm
    simpa using (Finset.expect_product' (univ : Finset (Fin s → ZMod N))
      (univ : Finset (ZMod N)) (fun h z => f (h,z)))
  rw [he, expect_re]
  exact expect_congr rfl fun x _ => by rw [show f x = _ from centered_product q B r lo hi x,
    Complex.ofReal_re]

variable [Fintype κ] {q : κ → ℕ}

/-- The only analytic parameter is an explicit upper bound for the
mixed-moment errors at the finitely many sizes t ≤ 2^s. -/
theorem gowers_bound (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lo hi : ℕ) (hs : 0 < s)
    {ε : ℝ} (he : ∀ t ≤ 2^s, cubeError q B r N s t ≤ ε) :
    gowersNorm s (centered q B r lo hi (N := N)) ^ (2^s) ≤ (2 : ℝ)^(2^s : ℕ) * ε := by
  cases s with
  | zero => omega
  | succ s =>
    rw [gowersNorm_pow, centered_gowersMoment]
    have hcV : (univ : Finset (Vertex (s+1))).card = 2^(s+1) := by
      simp [Vertex]
    refine (le_abs_self _).trans ?_
    conv_rhs => rw [← hcV]
    refine centered_moment univ univ_nonempty _
      (fun (x : Cube N (s+1)) ω => majorant q B r (vertex N ω x).val) ?_
    intro S hS
    exact (cube_mixed (N := N) hq hc B r hdis S lo hi).trans
      (he S.card ((card_le_card hS).trans hcV.le))

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Euler
/-! # Finite Euler-product lower bounds

Remove multiples of one prime at a time from the harmonic sum.
Division by that prime injects the removed integers into the preceding
sifted set, with an exact change of their reciprocal weights.
No infinite product or asymptotic prime distribution is involved. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

def survivors (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a => ∀ p ∈ T, ¬ p ∣ a

lemma mem_survivors {n a : ℕ} {T : Finset ℕ} :
    a ∈ survivors n T ↔ (1 ≤ a ∧ a ≤ n) ∧ ∀ p ∈ T, ¬ p ∣ a := by
  simp [survivors]

lemma removed_sum (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (∑ a ∈ survivors n T with p ∣ a, (a : ℝ)⁻¹) ≤
      (p : ℝ)⁻¹ * ∑ a ∈ survivors n T, (a : ℝ)⁻¹ := by
  let M := (survivors n T).filter fun a => p ∣ a
  have he (a : ℕ) (ha : a ∈ M) : p * (a / p) = a :=
    Nat.mul_div_cancel' (mem_filter.mp ha).2
  have hin : Set.InjOn (fun a => a / p) M := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hsub : M.image (fun a => a / p) ⊆ survivors n T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha1, ha2⟩ := mem_survivors.mp (mem_filter.mp ha).1
    refine mem_survivors.mpr ⟨⟨?_, (Nat.div_le_self _ _).trans ha1.2⟩, ?_⟩
    · by_contra! h
      have hz : a / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      have := he a ha
      rw [hz, mul_zero] at this
      omega
    · intro q hq hd
      apply ha2 q hq
      exact (he a ha) ▸ dvd_mul_of_dvd_right hd p
  calc
    _ = (p : ℝ)⁻¹ * ∑ b ∈ M.image (fun a => a / p), (b : ℝ)⁻¹ := by
      rw [sum_image hin, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_inv, ← Nat.cast_mul, he a ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

def siftMass (n : ℕ) (T : Finset ℕ) : ℝ := ∑ a ∈ survivors n T, (a : ℝ)⁻¹

lemma sift_insert (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (1 - (p : ℝ)⁻¹) * siftMass n T ≤ siftMass n (insert p T) := by
  have h : survivors n (insert p T) = (survivors n T).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_survivors, mem_filter, forall_mem_insert]
    tauto
  have hsplit := sum_filter_add_sum_filter_not (survivors n T) (fun a => p ∣ a)
    (fun a => (a : ℝ)⁻¹)
  have hrem := removed_sum n p hp T
  unfold siftMass
  rw [h]
  linarith

lemma sift_density (n : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    density id T * (harmonic n : ℝ) ≤ siftMass n T := by
  induction T using Finset.induction_on with
  | empty =>
    simp [density, siftMass, survivors, harmonic_eq_sum_Icc]
  | @insert p T hpt ih =>
    have h := hp p (mem_insert_self _ _)
    have h1 : (p : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
    unfold density
    rw [prod_insert hpt, id_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => hp q (mem_insert_of_mem hq))
      (sub_nonneg.mpr h1)).trans (sift_insert n p (by omega) T)

theorem euler_lower (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ (density id (Nat.primesLE n))⁻¹ := by
  have h2 : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
  have hd : 0 < density id (Nat.primesLE n) :=
    prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast show 1 < id p from h2 p hp))
  have h : survivors n (Nat.primesLE n) = {1} := by
    ext a
    rw [mem_survivors, mem_singleton]
    constructor
    · rintro ⟨⟨ha, ha'⟩, h⟩
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hd).trans ha', hp⟩) hd
    · rintro rfl
      refine ⟨⟨le_rfl, hn⟩, fun p hp hdiv => ?_⟩
      exact (Nat.prime_of_mem_primesLE hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
  have hmass := sift_density n (Nat.primesLE n) h2
  rw [siftMass, h, sum_singleton, Nat.cast_one, inv_one] at hmass
  have hh : Real.log n ≤ (harmonic n : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr hn) ?_).trans (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  rw [← one_div, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans hmass

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Dyadic
/-! # A uniform reciprocal-prime bound on a band from x to its square -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

def recip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma recip_sub {a b : ℕ} (h : a ≤ b) :
    recip b - recip a = ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (p : ℝ)⁻¹ := by
  unfold recip
  rw [← sum_sdiff (Nat.primesLE_mono h), add_sub_cancel_right]

lemma dyadic_recip {m : ℕ} (hm : 0 < m) :
    recip (2^(m+1)) - recip (2^m) ≤ 4 / m := by
  let T := Nat.primesLE (2^(m+1)) \ Nat.primesLE (2^m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2 : (0 : ℝ) < 2^m := by positivity
  rw [recip_sub (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ m))]
  rw [← mul_le_mul_iff_right₀ (mul_pos (mul_pos h2 hm') hlog), mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
      have hlt : 2^m < p := lt_of_not_ge (fun hle =>
        hp2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp1⟩))
      have hle : (2 : ℝ)^m ≤ p := by exact_mod_cast hlt.le
      have hpl : (0 : ℝ) < p := h2.trans_le hle
      calc
        _ ≤ (p : ℝ) * m * Real.log 2 * (p : ℝ)⁻¹ := by gcongr
        _ = Real.log ((2 : ℝ)^m) := by rw [Real.log_pow]; field_simp
        _ ≤ _ := Real.log_le_log h2 hle
    _ ≤ ∑ p ∈ Nat.primesLE (2^(m+1)), Real.log p := by
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    _ = Chebyshev.theta ((2^(m+1) : ℕ) : ℝ) :=
      (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * ((2^(m+1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      push_cast
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, pow_succ]
      push_cast
      field_simp

lemma recip_band_aux {m : ℕ} (hm : 0 < m) (d : ℕ) :
    recip (2^(m+d)) - recip (2^m) ≤ d * (4 / (m : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := dyadic_recip (m := m+d) (by omega)
    have h' : (4 : ℝ) / (↑(m+d) : ℝ) ≤ 4 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.le_add_right m d)
    rw [← add_assoc, Nat.cast_succ]
    linarith

theorem recip_band {m : ℕ} (hm : 0 < m) :
    recip (2^(2*m)) - recip (2^m) ≤ 4 := by
  rw [two_mul]
  refine (recip_band_aux hm m).trans ?_
  field_simp
  exact le_rfl

lemma recip_prefix (m : ℕ) :
    recip (2^(m+1)) ≤ 1 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [recip, h]
  | succ m ih =>
    have h := dyadic_recip (m := m+1) (Nat.succ_pos m)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [div_eq_mul_inv] at h
    linarith

lemma inv_density_bound {κ : Type*} (q : κ → ℕ) (B : Finset κ)
    (hq : ∀ p ∈ B, 2 ≤ q p) :
    (density q B)⁻¹ ≤ Real.exp (2 * ∑ p ∈ B, (q p : ℝ)⁻¹) := by
  rw [density, ← prod_inv_distrib, mul_sum]
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum B
    (f := fun p => 2 * (q p : ℝ)⁻¹) (fun _ => by positivity))
  have hhalf (p : κ) (hp : p ∈ B) : (q p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
         (show (2 : ℝ) ≤ q p by exact_mod_cast hq p hp)
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h := hhalf p hp
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have h := hhalf p hp
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (q p : ℝ)⁻¹)]
    nlinarith [show (0 : ℝ) ≤ (q p : ℝ)⁻¹ by positivity]

theorem inv_density_prefix {R : ℕ} (hR : 0 < R) :
    (density id (Nat.primesLE (2^R)))⁻¹ ≤ Real.exp 10 * (R : ℝ)^8 := by
  have h1 := recip_prefix R
  have h2 : recip (2^R) ≤ recip (2^(R+1)) :=
    sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ R)))
      (fun _ _ _ => by positivity)
  refine (inv_density_bound id _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).two_le)).trans ?_
  change Real.exp (2 * recip (2^R)) ≤ _
  calc
    _ ≤ Real.exp (10 + (8 : ℕ) * Real.log (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [harmonic_le_one_add_log R]
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Bands
/-! # Disjoint prime bands, increasing by repeated squaring -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

def edge (R j : ℕ) : ℕ := 2 ^ (R * 2^j)

lemma edge_pos (R j : ℕ) : 0 < edge R j := by unfold edge; positivity

lemma edge_mono (R : ℕ) : Monotone (edge R) := by
  intro a b hab
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R (Nat.pow_le_pow_right
    (by decide) hab))

@[simp] lemma edge_zero (R : ℕ) : edge R 0 = 2^R := by simp [edge]

lemma edge_succ (R j : ℕ) : edge R (j+1) = 2 ^ (2 * (R * 2^j)) := by
  unfold edge
  rw [pow_succ]
  congr 1
  ring

abbrev PrimesTo (z : ℕ) := ↥(Nat.primesLE z)

variable {R k j z : ℕ}

lemma index_prime (p : PrimesTo z) : Nat.Prime p.val := Nat.prime_of_mem_primesLE p.property

lemma index_coprime (p q : PrimesTo z) (h : p ≠ q) : p.val.Coprime q.val :=
  (Nat.coprime_primes (index_prime p) (index_prime q)).mpr (fun h' => h (Subtype.ext h'))

def band (R z j : ℕ) : Finset (PrimesTo z) :=
  univ.filter fun p => edge R j < p.val ∧ p.val ≤ edge R (j+1)

lemma mem_band (p : PrimesTo z) :
    p ∈ band R z j ↔ edge R j < p.val ∧ p.val ≤ edge R (j+1) := by simp [band]

lemma image_band (h : edge R (j+1) ≤ z) :
    (band R z j).image Subtype.val =
    Nat.primesLE (edge R (j+1)) \ Nat.primesLE (edge R j) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hl, hr⟩ := (mem_band _).mp ha
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hr, index_prime a⟩,
      fun h' => hl.not_ge (Nat.mem_primesLE.mp h').1⟩
  · intro hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp h₁
    let a : PrimesTo z := ⟨p, Nat.mem_primesLE.mpr ⟨hle.trans h, hp'⟩⟩
    refine mem_image.mpr ⟨a, (mem_band _).mpr ⟨?_, hle⟩, rfl⟩
    exact lt_of_not_ge fun ha => h₂ (Nat.mem_primesLE.mpr ⟨ha, hp'⟩)

lemma band_disjoint {a b : ℕ} (R z : ℕ) (h : a ≠ b) :
    Disjoint (band R z a) (band R z b) := by
  refine disjoint_left.mpr fun p ha hb => ?_
  obtain ⟨hal, har⟩ := (mem_band _).mp ha
  obtain ⟨hbl, hbr⟩ := (mem_band _).mp hb
  rcases lt_or_gt_of_ne h with hab | hba
  · exact hbl.not_ge (har.trans (edge_mono R hab))
  · exact hal.not_ge (hbr.trans (edge_mono R hba))

lemma card_band_le (R z j : ℕ) : (band R z j).card ≤ edge R (j+1) := by
  calc
    _ = ((band R z j).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Icc 1 (edge R (j+1))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact mem_Icc.mpr ⟨(index_prime a).one_le, ((mem_band _).mp ha).2⟩
    _ = _ := by simp

lemma band_recip (hR : 0 < R) (h : edge R (j+1) ≤ z) :
    (∑ p ∈ band R z j, (p.val : ℝ)⁻¹) ≤ 4 := by
  rw [← sum_image (f := fun p : ℕ => (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h,
    ← recip_sub (edge_mono R (Nat.le_succ j)), edge_succ]
  exact recip_band (m := R * 2^j) (by positivity)

lemma band_density (h : edge R (j+1) ≤ z) :
    density Subtype.val (band R z j) * density id (Nat.primesLE (edge R j)) =
      density id (Nat.primesLE (edge R (j+1))) := by
  unfold density
  rw [← prod_image (f := fun p : ℕ => 1 - (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h]
  exact prod_sdiff (Nat.primesLE_mono (edge_mono R (Nat.le_succ j)))

lemma band_density_prod (h : edge R k ≤ z) :
    (∏ j ∈ range k, density Subtype.val (band R z j)) * density id (Nat.primesLE (2^R)) =
      density id (Nat.primesLE (edge R k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm _ (density _ (band R z k)), mul_assoc,
      ih ((edge_mono R (Nat.le_succ k)).trans h), band_density h]

/-- The blocks are indexed upwards from the small-prime end. -/
def bands (R k : ℕ) (i : Fin k) : Finset (PrimesTo (edge R k)) := band R (edge R k) i.val

def depth (R k : ℕ) (i : Fin k) : ℕ := R + (k - 1 - i.val)

def sieve (R k : ℕ) : ℕ → ℝ := majorant Subtype.val (bands R k) (depth R k)

lemma bands_disjoint (R k : ℕ) (i j : Fin k) (h : i ≠ j) :
    Disjoint (bands R k i) (bands R k j) :=
  band_disjoint _ _ (fun he => h (Fin.ext he))

lemma sieve_nonneg (R k n : ℕ) : 0 ≤ sieve R k n :=
  majorant_nonneg (fun p => (index_prime p).two_le) _ _ _

/-- Explicit domination in terms of the top prime cut-off. -/
theorem sieve_prime {n : ℕ} (hR : 0 < R) (hp : n.Prime) (hn : edge R k < n) :
    Real.log (edge R k) ≤ sieve R k n * (Real.exp 10 * (R : ℝ)^8) := by
  have he : sieve R k n = (∏ i : Fin k, density Subtype.val (bands R k i))⁻¹ :=
    majorant_prime _ (fun p => (index_prime p).two_le) hp
      (fun _ p _ => (Nat.le_of_mem_primesLE p.property).trans_lt hn)
  have hd : (∏ i : Fin k, density Subtype.val (bands R k i)) *
      density id (Nat.primesLE (2^R)) = density id (Nat.primesLE (edge R k)) := by
    unfold bands
    rw [Fin.prod_univ_eq_prod_range (fun i => density Subtype.val (band R (edge R k) i))]
    exact band_density_prod le_rfl
  refine (euler_lower _ (edge_pos R k)).trans ?_
  rw [← hd, mul_inv, ← he]
  exact mul_le_mul_of_nonneg_left (inv_density_prefix hR) (sieve_nonneg R k n)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.BandError
/-! # Summing the model error over all bands

The truncation depth grows towards the smaller primes. Its error
and the local two-form errors give two geometric series in opposite
orders. The resulting bound is uniform in the number of bands. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {R k m t : ℕ}

lemma bands_recip (hR : 0 < R) (i : Fin k) :
    (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) ≤ 4 :=
  band_recip hR (edge_mono R i.isLt)

lemma bands_inv_density (hR : 0 < R) (i : Fin k) :
    (density Subtype.val (bands R k i))⁻¹ ≤ (2 : ℝ)^16 := by
  refine (inv_density_bound Subtype.val _ (fun p _ => (index_prime p).two_le)).trans ?_
  calc
    _ ≤ Real.exp ((8 : ℕ) * (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [bands_recip hR i]
    _ = Real.exp 1 ^ 8 := Real.exp_nat_mul _ _
    _ ≤ (4 : ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by norm_num

lemma bands_mgf (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∏ p ∈ bands R k i, (1 + (4 : ℝ)^t * (t * (p.val : ℝ)⁻¹))) ≤
      Real.exp (4^m * (m * (4 : ℝ))) := by
  refine (Real.prod_one_add_le_exp_sum _ (f := fun p : PrimesTo (edge R k) => (4 : ℝ)^t *
    (t * (p.val : ℝ)⁻¹)) (fun p => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← mul_sum, ← mul_sum]
  have hs := bands_recip hR i
  have hns : 0 ≤ ∑ p ∈ bands R k i, (p.val : ℝ)⁻¹ :=
    sum_nonneg (fun _ _ => by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
    (mul_le_mul (by exact_mod_cast ht) hs hns (by positivity)) (by positivity) (by positivity)

lemma exp_index (hR : 0 < R) (j : ℕ) : R + j ≤ R * 2^j := by
  have h := Nat.mul_le_mul_left R (show j+1 ≤ 2^j from j.lt_two_pow_self)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : j ≤ R * j := Nat.le_mul_of_pos_left _ hR
  omega

lemma bands_second (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∑ p ∈ bands R k i, (t : ℝ)^2 * ((p.val : ℝ)⁻¹)^2) ≤
      (m : ℝ)^2 * 4 * (2⁻¹ : ℝ)^(R+i.val) := by
  have hhalf (p) (hp : p ∈ bands R k i) :
      (p.val : ℝ)⁻¹ ≤ (2⁻¹ : ℝ)^(R+i.val) := by
    rw [inv_pow]
    apply (inv_le_inv₀ (by have := (index_prime p).pos; positivity) (by positivity)).mpr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (exp_index hR i.val)).trans ((mem_band p).mp hp).1.le
  calc
    _ ≤ ∑ p ∈ bands R k i, (m : ℝ)^2 * (p.val : ℝ)⁻¹ * (2⁻¹ : ℝ)^(R+i.val) := by
      refine sum_le_sum fun p hp => ?_
      rw [sq ((p.val : ℝ)⁻¹), ← mul_assoc]
      gcongr
      exact hhalf p hp
    _ = (m : ℝ)^2 * (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) * (2⁻¹ : ℝ)^(R+i.val) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by gcongr; exact bands_recip hR i

/-- A constant depending only on the number of vertices. -/
def localConstant (m : ℕ) : ℝ :=
  (2 : ℝ)^(16*m) * (Real.exp (4^m * (m * (4 : ℝ))) + m^2 * 4)

lemma localConstant_nonneg (m : ℕ) : 0 ≤ localConstant m := by unfold localConstant; positivity

lemma bands_error (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    blockError Subtype.val (bands R k i) (depth R k i) t ≤
      localConstant m * ((2⁻¹ : ℝ)^(depth R k i) + (2⁻¹ : ℝ)^(R+i.val)) := by
  let D := density Subtype.val (bands R k i)
  have hD : 0 < D := density_pos (fun p => (index_prime p).two_le) _
  have hpow : (D ^ t)⁻¹ ≤ (2 : ℝ)^(16*m) := by
    rw [← inv_pow, pow_mul]
    exact (pow_le_pow_left₀ (inv_pos.mpr hD).le (bands_inv_density hR i) t).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  unfold blockError localConstant
  rw [mul_assoc ((2 : ℝ)^(16*m))]
  refine mul_le_mul hpow ?_ ?_ (by positivity)
  · rw [div_eq_mul_inv, ← inv_pow]
    have hhalf : (2⁻¹ : ℝ)^(2*depth R k i) ≤ (2⁻¹ : ℝ)^(depth R k i) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have he := mul_le_mul (bands_mgf hR ht i) hhalf (by positivity) (Real.exp_pos _).le
    refine (add_le_add he (bands_second hR ht i)).trans ?_
    rw [add_mul, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  · exact add_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
      (sum_nonneg fun _ _ => by positivity)

lemma half_sum (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(R+i.val)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  simp only [pow_add]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (2⁻¹ : ℝ)^j), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [geom_sum_mul_neg (2⁻¹ : ℝ) k, show 0 ≤ (2⁻¹ : ℝ)^k by positivity]

lemma half_sum_rev (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(depth R k i)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  have he := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k))
    (fun i => (2⁻¹ : ℝ)^(R+i.val))
  have hd (i : Fin k) : depth R k i = R + (Fin.revPerm i).val := by
    show R + (k - 1 - i.val) = R + (Fin.rev i).val
    rw [Fin.val_rev]
    omega
  simp only [hd]
  exact he.le.trans (half_sum R k)

lemma total_error (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    (∑ i : Fin k, blockError Subtype.val (bands R k i) (depth R k i) t) ≤
      4 * localConstant m * (2⁻¹ : ℝ)^R := by
  refine (sum_le_sum (fun i _ => bands_error hR ht i)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (half_sum_rev R k) (half_sum R k))
    (localConstant_nonneg m)
  linarith

lemma blockError_nonneg {κ : Type*} {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r t : ℕ) : 0 ≤ blockError q B r t := by
  unfold blockError
  have := density_pos hq B
  exact mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
    (sum_nonneg fun _ _ => by positivity))

def modelConstant (m : ℕ) : ℝ := 4 * localConstant m * Real.exp (4 * localConstant m)

theorem model_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    modelError Subtype.val (bands R k) (depth R k) t ≤ modelConstant m * (2⁻¹ : ℝ)^R := by
  let C := 4 * localConstant m
  let a := (2⁻¹ : ℝ)^R
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (localConstant_nonneg _)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1 := Real.prod_one_add_le_exp_sum univ
    (fun i : Fin k => blockError_nonneg (fun p => (index_prime p).two_le)
      (bands R k i) (depth R k i) t)
  have h2 := h1.trans (Real.exp_le_exp.mpr (total_error hR ht k))
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C*a))) (Real.exp_pos (C*a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ha')) (mul_nonneg hC ha)
  unfold modelError
  change _ ≤ C * Real.exp C * a
  change _ ≤ Real.exp (C*a) at h2
  linarith

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.BandCost
/-! # Quantitative cost of the CRT comparison

A truncation of degree 2r at a band ending at 2^(2L) costs
at most 2^(10 L r), including the modulus factor. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {R k m t : ℕ}

lemma bands_cost (hR : 0 < R) (i : Fin k) :
    cost Subtype.val (bands R k i) (depth R k i) ≤
      (2 : ℝ) ^ (10 * (R * 2^i.val) * depth R k i) := by
  let L := R * 2^i.val
  let x := (2 : ℝ) ^ (2 * L)
  have hL : 1 ≤ L := show 0 < L by unfold L; positivity
  have he : (edge R (i.val+1) : ℝ) = x := by rw [edge_succ]; push_cast; rfl
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hcard : ((bands R k i).card : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast card_band_le _ _ _
  have hp (p) (hp : p ∈ bands R k i) : (p.val : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast ((mem_band p).mp hp).2
  have hb : 1 + (bands R k i).card * x ≤ (2 : ℝ) ^ (5 * L) := by
    calc
      _ ≤ x*x + x*x := add_le_add (one_le_mul_of_one_le_of_one_le hx hx)
        (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hx))
      _ = (2 : ℝ) ^ (2*L + 2*L + 1) := by
        unfold x
        rw [pow_succ, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (1 + (bands R k i).card * x) ^ (2 * depth R k i) :=
      cost_le (zero_le_one.trans hx) hp _
    _ ≤ ((2 : ℝ)^(5*L)) ^ (2 * depth R k i) :=
      pow_le_pow_left₀ (by unfold x; positivity) hb _
    _ = _ := by rw [← pow_mul]; congr 1; unfold L; ring

lemma bands_cost_normalized (hR : 0 < R) (i : Fin k) (t : ℕ) :
    (density Subtype.val (bands R k i) ^ t)⁻¹ *
        cost Subtype.val (bands R k i) (depth R k i) ^ t ≤
      (2 : ℝ) ^ ((16 + 10 * (R * 2^i.val) * depth R k i) * t) := by
  rw [← inv_pow, ← mul_pow, pow_mul, pow_add]
  have hD := density_pos (fun p => (index_prime p).two_le) (bands R k i)
  have hc := cost_nonneg Subtype.val (bands R k i) (depth R k i)
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le hc)
    (mul_le_mul (bands_inv_density hR i) (bands_cost hR i) hc (by positivity)) t

lemma geom_two (k : ℕ) : ∑ i ∈ range k, 2^i ≤ (2:ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma weighted_depth_range (R k : ℕ) :
    (∑ i ∈ range k, 2^i * (R + (k - 1 - i))) ≤ 2^k * (R+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) (hi : i ∈ range k) :
        2^i * (R + (k + 1 - 1 - i)) = 2^i * (R + (k - 1 - i)) + 2^i := by
      rw [← Nat.mul_succ]
      congr 1
      have := mem_range.mp hi
      omega
    rw [sum_range_succ, sum_congr rfl he, sum_add_distrib]
    calc
      _ ≤ 2^k * (R+1) + 2^k + 2^k * (R + (k+1-1-k)) :=
        Nat.add_le_add_right (add_le_add ih (geom_two k)) _
      _ = _ := by simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]; ring

lemma total_depth (hR : 0 < R) (k : ℕ) :
    (∑ i : Fin k, (16 + 10 * (R * 2^i.val) * depth R k i)) ≤
      (R * 2^k) * (26 * (R+1)) := by
  have hsum : (∑ i : Fin k, 2^i.val * depth R k i) ≤ 2^k * (R+1) := by
    unfold depth
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j * (R + (k - 1 - j)))]
    exact weighted_depth_range R k
  have hle : k ≤ R * 2^k * (R+1) :=
    k.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left _ hR).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  calc
    _ = k * 16 + 10 * R * (∑ i : Fin k, 2^i.val * depth R k i) := by
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ (R * 2^k * (R+1)) * 16 + 10 * R * (2^k * (R+1)) := by gcongr
    _ = _ := by ring

theorem expansion_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    expansionCost Subtype.val (bands R k) (depth R k) t ≤
      (edge R k : ℝ) ^ (26 * (R+1) * m) := by
  have hd (i : Fin k) : 0 < density Subtype.val (bands R k i) :=
    density_pos (fun p => (index_prime p).two_le) _
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr (pow_pos (hd i) t)).le
    (pow_nonneg (cost_nonneg _ _ _) t)) (fun i _ => bands_cost_normalized hR i t)).trans ?_
  rw [prod_pow_eq_pow_sum, ← sum_mul, edge, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (total_depth hR k) ht)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Scale
/-! # Choosing the sieve scale

Use the largest endpoint z obtained by repeated squaring from 2^R
with z to the power 26(R+1)2^s + 1 at most P. The exponent exceeds
the expense of the mixed divisor expansion by one. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

def level (s R : ℕ) : ℕ := 26 * (R+1) * 2^s + 1

def threshold (s R : ℕ) : ℕ := 2 ^ (R * level s R)

/-- Number of candidate bands used at scale P. -/
def height (s R P : ℕ) : ℕ := Nat.log 2 (Nat.log (threshold s R) P)

/-- The weight used at order s and truncation parameter R. -/
def weight (s R P : ℕ) : ℕ → ℝ := sieve R (height s R P)

/-- Loss in comparing the logarithmic prime weight to the nonnegative weight. -/
def loss (s R : ℕ) : ℝ := 2 * level s R * (Real.exp 10 * (R : ℝ)^8)

variable {s R P N t : ℕ}

lemma level_gt (s R : ℕ) : 1 < level s R := by
  unfold level
  have : 0 < 26 * (R+1) * 2^s := by positivity
  omega

lemma threshold_gt (s : ℕ) (hR : 0 < R) : 1 < threshold s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  exact one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma edge_gt (hR : 0 < R) (k : ℕ) : 1 < edge R k :=
  one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma threshold_pow (s R k : ℕ) :
    threshold s R ^ (2^k) = edge R k ^ level s R := by
  rw [threshold, edge, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma in_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) ^ level s R ≤ P ∧ P < edge R (height s R P) ^ (2 * level s R) := by
  let a := threshold s R
  let n := Nat.log a P
  let k := Nat.log 2 n
  have ha : 1 < a := threshold_gt s hR
  have hn : 0 < n := Nat.log_pos ha hP
  have hP' : 0 < P := (Nat.zero_lt_one.trans ha).trans_le hP
  constructor
  · rw [← threshold_pow]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
      (Nat.pow_log_le_self 2 hn.ne')).trans (Nat.pow_log_le_self a hP'.ne')
  · have h : P < a ^ (2 ^ (k+1)) :=
      (Nat.lt_pow_succ_log_self ha P).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
        (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) n))
    have he : a ^ (2 ^ (k+1)) = edge R k ^ (2 * level s R) := by
      rw [pow_succ, pow_mul, show a = threshold s R from rfl, threshold_pow, ← pow_mul,
        mul_comm (level s R) 2]
    rw [he] at h
    exact h

lemma edge_lt_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) < P := by
  have h := pow_lt_pow_right₀ (edge_gt hR (height s R P)) (level_gt s R)
  rw [pow_one] at h
  exact h.trans_le (in_scale hR hP).1

lemma weight_nonneg (s R P n : ℕ) : 0 ≤ weight s R P n := sieve_nonneg _ _ _

lemma loss_pos (s : ℕ) (hR : 0 < R) : 0 < loss s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  unfold loss
  positivity

/-- Domination at every prime above P. -/
theorem prime_le_weight (hR : 0 < R) (hP : threshold s R ≤ P) {n : ℕ}
    (hp : n.Prime) (hn : P ≤ n) :
    Real.log P ≤ loss s R * weight s R P n := by
  have he := edge_lt_scale hR hP
  have htop := (in_scale hR hP).2
  have hP0 : 0 < P := (edge_pos _ _).trans he
  have hp' := sieve_prime hR hp (he.trans_le hn)
  calc
    _ ≤ Real.log (((edge R (height s R P) ^ (2*level s R) : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hP0) (by exact_mod_cast htop.le)
    _ = 2 * level s R * Real.log (edge R (height s R P)) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
    _ ≤ 2 * level s R * (sieve R (height s R P) n * (Real.exp 10 * (R : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by unfold weight loss; ring

theorem cost_at_scale (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (ht : t ≤ 2^s) :
    expansionCost Subtype.val (bands R (height s R P)) (depth R (height s R P)) t
      ≤ (N : ℝ) * (2⁻¹ : ℝ)^R := by
  let k := height s R P
  let e := 26 * (R+1) * 2^s
  refine (expansion_bound hR ht k).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : edge R k ^ e * 2^R ≤ N := by
    have hz : 2^R ≤ edge R k := by simpa using edge_mono R (Nat.zero_le k)
    refine (Nat.mul_le_mul_left (edge R k ^ e) hz).trans ?_
    rw [← pow_succ]
    exact (in_scale hR hP).1.trans hN
  exact_mod_cast he

end ArrayChowla.Sieve
end
end
