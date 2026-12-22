import Mathlib
import Conjectures.Erdos.P436.C02Clusters
import Conjectures.Erdos.P436.Lattice
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C006Sieve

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

-- Chowla.CentralLift.Congruence
/-! # Simultaneous central congruences at a lifting prime

A coefficient in this file is an integer in the variable Mt. The
constant term is unrestricted. Passing to Mp therefore asks precisely
for divisibility of the i-th coefficient by p^i in positive degrees.
-/

noncomputable section
namespace Chowla.CentralLift

abbrev Coeff := ℕ → ℤ

def shift (a : ℕ) (D : Coeff) : Coeff := fun i => (a : ℤ)^i * D i

def Level (d p : ℕ) (D : Coeff) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → (p : ℤ)^i ∣ D i

def Degree (d : ℕ) (D : Coeff) : Prop := ∀ i, d < i → D i = 0

variable {p q r s d : ℕ} {A B D : Coeff}

lemma Level.add (h : Level d p A) (h' : Level d p B) : Level d p (A+B) :=
  fun i hi hd => dvd_add (h i hi hd) (h' i hi hd)

lemma Level.sub (h : Level d p A) (h' : Level d p B) : Level d p (A-B) :=
  fun i hi hd => dvd_sub (h i hi hd) (h' i hi hd)

lemma Level.scale (h : Level d p A) (r : ℕ) : Level d p (shift r A) :=
  fun i hi hd => dvd_mul_of_dvd_right (h i hi hd) _

lemma Level.cancel (h : Level d p (shift r A)) (hcop : Nat.Coprime r p) :
    Level d p A := by
  intro i hi hd
  obtain ⟨k,hk⟩ := h i hi hd
  change (r : ℤ)^i * A i = (p : ℤ)^i * k at hk
  let a := (r^i).gcdA (p^i)
  let b := (r^i).gcdB (p^i)
  have hbez : (r : ℤ)^i * a + (p : ℤ)^i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a*k + b*A i, ?_⟩
  linear_combination a * hk - A i * hbez

/-- A single right correction for every admissible branch. Repeated labels
and even distinct comparisons at the same branch are allowed. -/
theorem simultaneous (d p : ℕ) (R : ℕ → Coeff → Prop)
    (hcop : ∀ r A, R r A → Nat.Coprime r p)
    (hcompat : ∀ r A, R r A → ∀ s B, R s B →
      Level d p (shift r B - shift s A)) :
    ∃ τ : Coeff, Degree d τ ∧ ∀ r A, R r A → Level d p (A + shift r τ) := by
  classical
  by_cases h : ∃ r A, R r A
  · obtain ⟨r,A,hA⟩ := h
    let inv (i : ℕ) := (r^i).gcdA (p^i)
    let τ : Coeff := fun i => if i ≤ d then -(inv i) * A i else 0
    have hτ : Level d p (A + shift r τ) := by
      intro i hi hd
      have hbez : (r : ℤ)^i * inv i + (p : ℤ)^i * (r^i).gcdB (p^i) = 1 := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
          ((hcop r A hA).pow i i).gcd_eq_one, Int.natCast_one]
      refine ⟨(r^i).gcdB (p^i) * A i, ?_⟩
      simp only [Pi.add_apply, shift, τ, ite_eq_left hd]
      linear_combination -A i * hbez
    refine ⟨τ,fun i hi => ite_eq_right (not_le.mpr hi),?_⟩
    intro s B hB
    apply Level.cancel (r := r) _ (hcop r A hA)
    have he : shift r (B + shift s τ) =
        (shift r B - shift s A) + shift s (A + shift r τ) := by
      funext i
      simp only [shift, Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (hcompat r A hA s B hB).add (hτ.scale s)
  · exact ⟨fun _ => 0,fun _ _ => rfl,fun r A hA => (h ⟨r,A,hA⟩).elim⟩

/-- The three-link comparison promotes a prescribed edge to the next level. -/
theorem correct_edge {k : ℕ} {τ σ : Coeff} (hcop : Nat.Coprime r k)
    (h : Level d k (shift r D - shift q A + shift p B))
    (hx : Level d k (A + shift r τ)) (hy : Level d k (B + shift r σ)) :
    Level d k (D + shift q τ - shift p σ) := by
  apply Level.cancel (r := r) _ hcop
  have he : shift r (D + shift q τ - shift p σ) =
      (shift r D - shift q A + shift p B) + shift q (A + shift r τ) -
        shift p (B + shift r σ) := by
    funext i
    simp only [shift, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact (h.add (hx.scale q)).sub (hy.scale p)

end Chowla.CentralLift
end

-- Chowla.Sieve.Cubes
/-! # Mixed moments of the block sieve on cyclic cubes -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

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

end Chowla.Sieve
end
end

-- Chowla.Sieve.Gowers
/-! # Gowers bounds for the centered sieve on an interval -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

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

end Chowla.Sieve
end
end

-- Chowla.Sieve
/-! # An elementary prime majorant uniform in Gowers norms

For s,R > 0 take P ≥ 2^(R (26(R+1)2^s + 1)). The nonnegative
weight dominates log P at every prime above P after a polynomial
loss in R. Its centered restriction to any interval of canonical
representatives has s-th Gowers moment at most C(s) 2^(-R)
on every cyclic group of order N ≥ P.

All constants and thresholds are explicit. In applications one
squares a progression average before applying the majorant.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

def uniformityConstant (s : ℕ) : ℝ :=
  (2 : ℝ)^(2^s : ℕ) *
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s))

def fluctuation (s R P lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then (weight s R P z.val : ℂ) - 1 else 0

variable {s R P N t : ℕ}

lemma fluctuation_eq (s R P lo hi : ℕ) {N : ℕ} :
    fluctuation s R P lo hi (N := N) =
    centered Subtype.val (bands R (height s R P)) (depth R (height s R P)) lo hi := by
  funext z
  simp [fluctuation, centered, weight, sieve]

lemma cubeError_le (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) (ht : t ≤ 2^s) :
    cubeError Subtype.val (bands R (height s R P)) (depth R (height s R P)) N s t ≤
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s)) * (2⁻¹ : ℝ)^R := by
  have hN' : 0 < N := lt_of_lt_of_le ((Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le
    hP) hN
  unfold cubeError
  rw [add_mul]
  refine add_le_add ?_ (model_bound hR ht _)
  refine (mul_le_mul_of_nonneg_left (cost_at_scale hR hP hN ht) (by positivity)).trans ?_
  field_simp
  exact le_rfl

variable [NeZero N]

/-- Gowers uniformity with all parameters displayed. -/
theorem uniformity (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R := by
  rw [fluctuation_eq, uniformityConstant, mul_assoc]
  exact gowers_bound (fun p => (index_prime p).two_le) index_coprime _ _
    (bands_disjoint R (height s R P)) lo hi hs (fun _ ht => cubeError_le hR hP hN ht)

/-- A convenient threshold form without taking real roots. -/
theorem uniformity_le (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : uniformityConstant s ≤ (2 : ℝ)^R * ε^(2^s : ℕ)) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε
    ((uniformity hs hR hP hN lo hi).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact herr

/-- The full comparison certificate. The degree and constants are independent
of P, the ambient finite group, and the interval endpoints. -/
theorem prime_majorant (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) :
    (∀ n, 0 ≤ weight s R P n) ∧
    (∀ n, n.Prime → P ≤ n → Real.log P ≤ loss s R * weight s R P n) ∧
    (∀ lo hi, gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R) :=
  ⟨weight_nonneg s R P, fun _ hp hn => prime_le_weight hR hP hp hn,
    uniformity hs hR hP hN⟩

end Chowla.Sieve
end
end

-- Chowla.Sieve.Limit
/-! # Absorbing fixed powers of the prime majorization loss

The truncation parameter can be chosen before P, uniformly for all
larger scales, cyclic groups, and interval endpoints. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

def lossConstant (s : ℕ) : ℝ :=
  2 * (52 * (2 : ℝ)^s + 1) * Real.exp 10

lemma lossConstant_pos (s : ℕ) : 0 < lossConstant s := by unfold lossConstant; positivity

lemma uniformityConstant_nonneg (s : ℕ) : 0 ≤ uniformityConstant s := by
  have := localConstant_nonneg (2^s)
  unfold uniformityConstant modelConstant
  positivity

lemma loss_le (s : ℕ) {R : ℕ} (hR : 0 < R) :
    loss s R ≤ lossConstant s * (R : ℝ)^9 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : (level s R : ℝ) ≤ (52 * (2 : ℝ)^s + 1) * R := by
    unfold level
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ (2 : ℝ)^s)]
  unfold loss lossConstant
  calc
    _ ≤ 2 * ((52 * (2 : ℝ)^s + 1) * R) * (Real.exp 10 * (R : ℝ)^8) := by gcongr
    _ = _ := by ring

variable {s R P N : ℕ}

/-- An explicit estimate after multiplying by any prescribed power of the loss. -/
theorem power_uniformity [NeZero N] (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hN : P ≤ N) (a lo hi : ℕ) :
    (loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N))) ^ (2^s) ≤
      (lossConstant s ^ (a * 2^s) * uniformityConstant s) *
        ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R) := by
  rw [mul_pow, ← pow_mul]
  have hn : 0 ≤ gowersNorm s (fluctuation s R P lo hi (N := N)) := by
    cases s with
    | zero => omega
    | succ s => exact gowersNorm_nonneg _ _
  have hc := lossConstant_pos s
  refine (mul_le_mul (pow_le_pow_left₀ (loss_pos s hR).le (loss_le s hR) (a * 2^s))
    (uniformity hs hR hP hN lo hi) (pow_nonneg hn _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/-- Fixed-order asymptotic form, with a uniform quantifier over all scales. -/
theorem eventually_power_uniformity (hs : 0 < s) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  let C := lossConstant s ^ (a * 2^s) * uniformityConstant s
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (9 * (a * 2^s))
        (by positivity : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds
    (pow_pos hε (2^s : ℕ)))] with R hR he
  intro P N _ hP hN lo hi
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε.le
    ((power_uniformity hs hR hP hN a lo hi).trans he.le)

theorem eventually_loss_uniformity (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  simpa only [pow_one] using eventually_power_uniformity hs 1 hε

end Chowla.Sieve
end
end

-- Chowla.Sieve.Quantitative
/-! # Choosing the sieve depth for exponential accuracy

A depth linear in r suffices for error at most 2⁻ʳ even after an
arbitrary fixed power of the majorization loss. The depth and the
threshold do not depend on the cyclic group or the window. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

private lemma split_error {R t : ℕ} (h : 2*t ≤ R) :
    (2⁻¹ : ℝ)^R ≤ (3/4:ℝ)^R * (2⁻¹:ℝ)^t := by
  calc
    _ = (3/4:ℝ)^R * (2/3:ℝ)^R := by rw [← mul_pow]; norm_num
    _ ≤ (3/4:ℝ)^R * (2/3:ℝ)^(2*t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)

variable {s : ℕ}

theorem calibrate_uniformity (hs : 0 < s) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  let A := lossConstant s ^ (a * 2^s) * uniformityConstant s
  let d := 9 * (a * 2^s)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (lossConstant_pos s).le _)
    (uniformityConstant_nonneg s)
  have hl : Tendsto (fun R : ℕ => A * ((R:ℝ)^d * (3/4:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul A
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  let C := B + 2 * 2^s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro r R hR P N _ hP hN lo hi
  have hCR : C ≤ R := (Nat.le_mul_of_pos_right C (Nat.succ_pos r)).trans hR
  have hR' := hC.trans_le hCR
  have hb := hB R ((Nat.le_add_right B _).trans hCR)
  have hr : 2 * (r * 2^s) ≤ R := by
    refine le_trans ?_ hR
    rw [show 2 * (r * 2^s) = (2 * 2^s) * r by ring]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) (by positivity)
  refine (power_uniformity hs hR' hP hN a lo hi).trans ?_
  calc
    _ ≤ A * ((R:ℝ)^d * ((3/4:ℝ)^R * (2⁻¹:ℝ)^(r * 2^s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (split_error hr)
        (by positivity)) hA
    _ = (A * ((R:ℝ)^d * (3/4:ℝ)^R)) * (2⁻¹:ℝ)^(r * 2^s) := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_of_le_one_left (by positivity) hb.le

theorem calibrate_loss (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  simpa only [pow_one] using calibrate_uniformity hs 1

end Chowla.Sieve
end
end

-- Chowla.Entropy.ComplexAverage
/-! # Complex averages and the normalized block pairing -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Entropy.Row

section Average

variable {I J : Type*} [Fintype I] [Fintype J]
  {w u v : I → ℝ} {f g : I → ℂ} {A : ℝ}

/-- A finite complex integral with real weights. -/
def cav (w : I → ℝ) (f : I → ℂ) : ℂ := ∑ i, (w i : ℂ) * f i

lemma cav_congr (h : ∀ i, f i = g i) : cav w f = cav w g := congrArg (cav w) (funext h)

lemma cav_const (hw : ∑ i, w i = 1) (c : ℂ) : cav w (fun _ => c) = c := by
  rw [cav, ← sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]

lemma cav_ofReal (w f : I → ℝ) : cav w (fun i => (f i : ℂ)) = (avg w f : ℂ) := by
  simp only [avg, cav, Complex.ofReal_sum, Complex.ofReal_mul]

lemma cav_add (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i + g i) = cav w f + cav w g := by
  simp only [cav, mul_add, sum_add_distrib]

lemma cav_sub (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i - g i) = cav w f - cav w g := by
  simp only [cav, mul_sub, sum_sub_distrib]

lemma cav_mul (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => f i * c) = cav w f * c := by
  simp only [cav, sum_mul, mul_assoc]

lemma mul_cav (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => c * f i) = c * cav w f := by
  unfold cav
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma conj_cav (w : I → ℝ) (f : I → ℂ) : conj (cav w f) = cav w (fun i => conj (f i)) := by
  simp only [cav, map_sum, map_mul, Complex.conj_ofReal]

lemma cav_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℂ) :
    cav w (fun i => cav p (F i)) = cav p (fun j => cav w (fun i => F i j)) := by
  simp only [cav, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cav_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℂ) :
    cav (productLaw w p) F = cav w (fun i => cav p (fun j => F (i,j))) := by
  unfold cav
  rw [Fintype.sum_prod_type]
  simp only [productLaw, Complex.ofReal_mul, mul_assoc, mul_sum]

lemma cav_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℂ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    cav w (fun i => cav (prob w G A i) (F i)) = cav w (fun i => F i (A i)) := by
  apply Complex.ext
  · simpa only [avg, cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).re) hw
        (fun i j h => by rw [hF i j h]))
  · simpa only [avg, cav, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).im) hw
        (fun i j h => by rw [hF i j h]))

lemma norm_cav_le_avg (hw : ∀ i, 0 ≤ w i) (f : I → ℂ) :
    ‖cav w f‖ ≤ avg w (fun i => ‖f i‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]

lemma norm_cav_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav w f‖ ≤ A := (norm_cav_le_avg hw f).trans (avg_le hw hw1 hf)

lemma norm_cav_change (u v : I → ℝ) (f : I → ℂ) :
    ‖cav u f - cav v f‖ ≤ ∑ i, |u i - v i| * ‖f i‖ := by
  unfold cav
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_cav_change_le (u v : I → ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav u f - cav v f‖ ≤ A * ∑ i, |u i - v i| := by
  refine (norm_cav_change u v f).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

lemma norm_cav_change_weighted (u v : I → ℝ) {K : I → ℝ} (hf : ∀ i, ‖f i‖ ≤ A * K i) :
    ‖cav u f - cav v f‖ ≤ A * weightedDiff K u v := by
  refine (norm_cav_change u v f).trans ?_
  rw [weightedDiff, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (A * _)]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end Average

section Block

variable {N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform normalized complex pairing, linear in the first word. -/
def pair (f g : Fin N → ℂ) : ℂ := cav (uniformLaw _) fun x => f x * conj (g x)

/-- Squared normalized block norm. -/
def energy (f : Fin N → ℂ) : ℝ := avg (uniformLaw _) fun x => ‖f x‖ ^ 2

lemma pair_self (f : Fin N → ℂ) : pair f f = (energy f : ℂ) := by
  unfold pair energy
  rw [← cav_ofReal]
  exact cav_congr fun x => by rw [Complex.mul_conj', Complex.ofReal_pow]

lemma pair_sub (f g h : Fin N → ℂ) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, cav_sub]

lemma pair_cav_left (w : I → ℝ) (F : I → Fin N → ℂ) (g : Fin N → ℂ) :
    pair (fun x => cav w (fun i => F i x)) g = cav w (fun i => pair (F i) g) := by
  unfold pair
  simp_rw [← cav_mul]
  rw [cav_swap]

lemma pair_cav_right (f : Fin N → ℂ) (w : I → ℝ) (G : I → Fin N → ℂ) :
    pair f (fun x => cav w (fun i => G i x)) = cav w (fun i => pair f (G i)) := by
  unfold pair
  simp_rw [conj_cav, ← mul_cav]
  rw [cav_swap]

lemma pair_productLaw (w : I → ℝ) (p : J → ℝ) (F : I → Fin N → ℂ) (G : J → Fin N → ℂ) :
    cav (productLaw w p) (fun z => pair (F z.1) (G z.2)) =
      pair (fun x => cav w (fun i => F i x)) (fun x => cav p (fun j => G j x)) := by
  rw [cav_productLaw, pair_cav_left]
  exact cav_congr fun i => (pair_cav_right (F i) p G).symm

lemma norm_pair_le (f g : Fin N → ℂ) :
    ‖pair f g‖ ≤ avg (uniformLaw _) (fun x => ‖f x‖ * ‖g x‖) := by
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans_eq ?_
  exact avg_congr fun i => by rw [norm_mul, Complex.norm_conj]

lemma norm_pair_le_mul (hN : 0 < N) {f g : Fin N → ℂ} {A B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ B) : ‖pair f g‖ ≤ A * B := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (norm_pair_le _ _).trans (avg_le uniformLaw_nonneg (sum_uniformLaw _) fun x => ?_)
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

end Block
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowTest
/-! # Pairing row mixtures against a test chosen after conditioning -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Mixture formed from the observed messages. -/
def observed (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => V i (F.Y i x) n

/-- Conditional auxiliary mean of one row. -/
def meanRow (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (i : I) (x : Ω) (n : Fin N) : ℂ :=
  cav (F.aux G i x) fun y => V i y n

/-- Mixture of the auxiliary means. -/
def predicted (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => F.meanRow G V i x n

omit [Fintype I] [DecidableEq I] in
lemma aux_eq_of_eq (F : Model Ω I M B) {x y : Ω} (h : G x = G y) (i : I) :
    F.aux G i x = F.aux G i y := by
  unfold aux law
  rw [prob_eq_of_eq (p := F.p) (A := F.Y i) h]

namespace Hyp

section Finite

variable [Fintype S] [DecidableEq S]

lemma test_identity (h : F.Hyp) (G : Ω → R) (Z : Ω → S) (i : I) (f : M i × S → ℂ) :
    cav F.p (fun x => f (F.Y i x, Z x) - cav (F.aux G i x) (fun y => f (y, Z x))) =
      cav F.p (fun x => cav (prob F.p G (joint (F.Y i) Z) x) f -
        cav (productLaw (F.aux G i x) (prob F.p G Z x)) f) := by
  let g := fun x z => cav (F.aux G i x) (fun y => f (y,z))
  have hg : ∀ x y, G x = G y → g x = g y := by
    intro x y hxy
    unfold g
    rw [F.aux_eq_of_eq hxy]
  rw [cav_sub, cav_sub, cav_prob (F := fun _ => f) h.hp (fun _ _ _ => rfl)]
  apply congrArg (fun c => cav F.p (fun x => f (F.Y i x, Z x)) - c)
  refine (cav_prob (A := Z) h.hp hg).symm.trans ?_
  exact cav_congr fun x => by
    rw [cav_productLaw, cav_swap]

/-- Comparison of a row and a bounded test, integrated over all rows. -/
lemma test_change (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D)
    (f : ∀ i, M i × S → ℂ) (hE : 0 ≤ E) (hf : ∀ i z, ‖f i z‖ ≤ E) :
    ‖cav F.w (fun i => cav F.p (fun x => f i (F.Y i x, Z x) -
      cav (F.aux G i x) (fun y => f i (y, Z x))))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.testCost_le hG hZ) hE)
  rw [testCost, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  rw [h.test_identity, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  exact norm_cav_change_le _ _ (hf i)

end Finite

/-- Only the observed values of a test word enter its entropy. Its ambient
complex alphabet may be infinite. -/
theorem block_test (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) {Z : Ω → Fin N → ℂ} (hZ : ent F.p G Z ≤ F.D)
    (hE : 0 ≤ E) (hV : ∀ i y x, ‖pair (V i y) (Z x)‖ ≤ E) :
    ‖cav F.p (fun x => pair (F.observed V x - F.predicted G V x) (Z x))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  let Z' := Set.rangeFactorization Z
  have hZ' : ent F.p G Z' ≤ F.D := by
    rw [ent_congr_letter (A := Z') (B := Z) (fun x y => by simp [Z'])]
    exact hZ
  let f := fun i (z : M i × Set.range Z) => pair (V i z.1) z.2.val
  have hf : ∀ i z, ‖f i z‖ ≤ E := by
    intro i z
    obtain ⟨x, hx⟩ := z.2.property
    unfold f
    rw [← hx]
    exact hV i z.1 x
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.test_change hG hZ' f hE hf)
  rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [pair_sub, cav_sub]
  congr 1
  · exact pair_cav_left F.w (fun i => V i (F.Y i x)) (Z x)
  · exact (pair_cav_left F.w (fun i => F.meanRow G V i x) (Z x)).trans
      (cav_congr fun i => pair_cav_left (F.aux G i x) (V i) (Z x))

end Hyp
end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowEnergy
/-! # Recovering the energy of the conditional mean from distinct rows -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Pair test supported on distinct indices. -/
def distinctPair (V : ∀ i, M i → Fin N → ℂ) (i j : I) (z : M i × M j) : ℂ :=
  if i = j then 0 else pair (V i z.1) (V j z.2)

/-- The actual off-diagonal sum of the expected pairings. -/
def offDiag (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    distinctPair V i j (F.Y i x, F.Y j x)

/-- The corresponding off-diagonal sum in the auxiliary experiment. -/
def auxOffDiag (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x)

omit [Fintype I] in
lemma independent_pair (F : Model Ω I M B) (G : Ω → R)
    (V : ∀ i, M i → Fin N → ℂ) (i j : I) (x : Ω) :
    cav (F.independent G i j x) (distinctPair V i j) =
      if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x) := by
  by_cases hij : i = j
  · simp [distinctPair, hij, cav]
  unfold distinctPair
  simp only [ite_eq_right hij]
  exact pair_productLaw (F.aux G i x) (F.aux G j x) (V i) (V j)

omit [DecidableEq I] in
lemma full_energy (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) :
    (avg F.p (fun x => energy (F.predicted G V x)) : ℂ) =
      cav F.w (fun j => cav F.w (fun i => cav F.p (fun x =>
        pair (F.meanRow G V i x) (F.meanRow G V j x)))) := by
  rw [← cav_ofReal]
  simp_rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [← pair_self]
  refine (pair_cav_right (F.predicted G V x) F.w (fun j => F.meanRow G V j x)).trans ?_
  exact cav_congr fun j => pair_cav_left F.w (fun i => F.meanRow G V i x) (F.meanRow G V j x)

namespace Hyp

lemma pair_change (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z) :
    ‖F.offDiag V - F.auxOffDiag G V‖ ≤ E * (pairFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pairCost_le hG) hE)
  rw [offDiag, auxOffDiag, pairCost, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  have hact :
      cav F.p (fun x => distinctPair V i j (F.Y i x, F.Y j x)) =
      cav F.p (fun x => cav (F.actual G i j x) (distinctPair V i j)) :=
    (cav_prob (G := G) (A := joint (F.Y i) (F.Y j)) (F := fun _ => distinctPair V i j)
      h.hp (fun _ _ _ => rfl)).symm
  rw [hact, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  rw [← independent_pair F G V i j x]
  exact norm_cav_change_weighted _ _ (hV i j)

lemma diagonal_gap (h : F.Hyp) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.auxOffDiag G V‖ ≤
      (F.C / F.m) * E := by
  rw [full_energy, auxOffDiag, ← cav_sub]
  refine norm_cav_le h.hw h.hw1 fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg h.hw _).trans ?_
  refine le_trans (b := avg F.w (fun i => if i = j then E else 0)) ?_ ?_
  · refine avg_mono h.hw fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, cav_const h.hp1, sub_zero]
      exact norm_cav_le h.hp h.hp1 (hV j)
    · simp [hij]
  · simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (h.hwC j) hE

/-- Comparison of block energy with actual distinct-row pairings, including
the cost of restoring the diagonal of the conditional means. -/
theorem block_energy (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z)
    (hd : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.offDiag V‖ ≤
      E * ((pairFactor F.C + F.C) * Real.sqrt F.ε) := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hi : F.m⁻¹ ≤ Real.sqrt F.ε := (inv_le_rowError h.hm h.hA h.hD h.hχ).trans hε
  have h₁ := h.pair_change hG V hE hV
  rw [norm_sub_rev] at h₁
  rw [← sub_add_sub_cancel _ (F.auxOffDiag G V) (F.offDiag V)]
  refine (norm_add_le _ _).trans ((add_le_add (h.diagonal_gap G V hE hd) h₁).trans ?_)
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.hC) hE]

end Hyp
end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowResponse
/-! # Prime-row responses and conditional words -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Response

variable {M M' : Type*} {N q r : ℕ} {K T : ℝ}
  {b : M → Fin q} {a : M → ℕ → ℂ} {b' : M' → Fin r} {a' : M' → ℕ → ℂ}

/-- Row contribution, including the divisibility multiplier. -/
def response (b : M → Fin q) (a : M → ℕ → ℂ) (y : M) (x : Fin N) : ℂ :=
  (spike (b y) x : ℂ) * a y (x.val / q)

lemma norm_response_le (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) (x : Fin N) :
    ‖response b a y x‖ ≤ spike (b y) x * K := by
  rw [response, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (ha _ _) (spike_nonneg ..)

lemma response_test_le (hN : 0 < N) (hq : q ≤ 2 * N) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) {Z : Fin N → ℂ} (hZ : ∀ x, ‖Z x‖ ≤ T) :
    ‖pair (response b a y) Z‖ ≤ 3 * (K * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw _) (fun x : Fin N => spike (b y) x * (K * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul (norm_response_le ha y x) (hZ x) (norm_nonneg _)
      (mul_nonneg (spike_nonneg ..) hK)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hq _) (mul_nonneg hK hT)

lemma response_pair_le (ha : ∀ y k, ‖a y k‖ ≤ K) (ha' : ∀ y k, ‖a' y k‖ ≤ K)
    (y : M) (z : M') :
    ‖pair (N := N) (response b a y) (response b' a' z)‖ ≤ K ^ 2 * overlap N (b y) (b' z) := by
  refine (norm_pair_le _ _).trans ?_
  rw [overlap, ← mul_avg]
  refine avg_mono uniformLaw_nonneg fun x => ?_
  have h := norm_response_le (b := b) ha y x
  refine (mul_le_mul h (norm_response_le (b := b') ha' z x)
    (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq ?_
  ring

end Response

section Kernel

variable {M : Type*} [Fintype M] [DecidableEq M]
  {N q : ℕ} {K : ℝ} {u : M → ℝ} {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}

lemma aux_spike (hq : 0 < q) (hd : ∀ t, b (d t) = t) (u : M → ℝ) (x : Fin N) :
    avg (replaceLaw u b d (uniformLaw _)) (fun y => spike (b y) x) = 1 := by
  rw [avg_replaceLaw hd _ _ (fun t => spike t x)]
  exact uniform_spike hq x

lemma aux_response_le (hq : 0 < q) (hd : ∀ t, b (d t) = t)
    (hu : ∀ y, 0 ≤ u y) (ha : ∀ y k, ‖a y k‖ ≤ K) (x : Fin N) :
    ‖cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x)‖ ≤ K := by
  have h := replaceLaw_nonneg (b := b) (d := d) hu uniformLaw_nonneg
  refine ((norm_cav_le_avg h _).trans (avg_mono h (fun y => norm_response_le ha y x))).trans_eq ?_
  rw [avg_mul, aux_spike hq hd, one_mul]

/-- Conditional mean on the requested residue, with the zero word on a
null residue. Here `u` is the conditional distribution of the message. -/
lemma aux_response_eq (hq : 0 < q) (u : M → ℝ)
    (ha₀ : ∀ t k, a (d t) k = 0) (x : Fin N) :
    cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x) =
      cav u (fun y => if (b y).val = x.val % q then a y (x.val / q) else 0) /
        (atom u b ⟨x.val % q, Nat.mod_lt _ hq⟩ : ℂ) := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change _ = _ / (atom u b t : ℂ)
  rw [div_eq_mul_inv, ← cav_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (b y).val = x.val % q
  · have ht : b y = t := Fin.ext hy
    dsimp only
    rw [response, spike, ite_eq_left hy.symm, ite_eq_left hy]
    unfold replaceLaw fiberDensity
    rw [ht]
    by_cases hm : atom u b t = 0
    · by_cases hy' : y = d t
      · simp [hm, hy', ha₀]
      simp [hm, hy']
    rw [ite_eq_right hm, uniformLaw, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv]
    have hq'' : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
    field_simp
  · simp [response, spike, hy, Ne.symm hy]

end Kernel

section Conditional

variable {Ω R M : Type*} [Fintype Ω] [DecidableEq R] {N q : ℕ}

/-- Weights for the fibre of the common label intersected with a residue event. -/
def conditionalWeights (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (x : Ω) (n : Fin N) (y : Ω) :
    ℝ := if G y = G x ∧ (b y).val = n.val % q then p y else 0

/-- Conditional word on the requested residue. Division by zero gives zero. -/
def conditionalWord (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (a : Ω → ℕ → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav (conditionalWeights p G b x n) (fun y => a y (n.val / q)) /
    ((∑ y, conditionalWeights p G b x n y : ℝ) : ℂ)

variable [Fintype M] [DecidableEq M]

lemma cav_prob_eq_div (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (f : M → ℂ) :
    cav (prob p G Y x) f =
      cav (fun y => if G y = G x then p y else 0) (fun y => f (Y y)) / (mass p G x : ℂ) := by
  simp only [cav, prob, cond, fiber, sum_filter, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G y = G x
  · simp [hy, mul_ite, apply_ite Complex.ofReal, ite_mul]
    ring
  simp [hy]

/-- The computed conditional row is the auxiliary mean on every fibre,
including null fibres and null residue events. -/
lemma aux_response_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (G : Ω → R) (Y : Ω → M) {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}
    (hq : 0 < q) (ha₀ : ∀ t k, a (d t) k = 0) (x : Ω) (n : Fin N) :
    cav (replaceLaw (prob p G Y x) b d (uniformLaw _)) (fun y => response b a y n) =
      conditionalWord p G (b ∘ Y) (a ∘ Y) x n := by
  let w := conditionalWeights p G (b ∘ Y) x n
  let t : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hden : prob p G (b ∘ Y) x t = (∑ y, w y) / mass p G x := by
    unfold prob cond
    congr 1
    rw [fiber, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> simp [hy, w, conditionalWeights, Fin.ext_iff, t]
  have hnum : cav (fun y => if G y = G x then p y else 0)
      (fun y => if (b (Y y)).val = n.val % q then a (Y y) (n.val / q) else 0) =
      cav w (fun y => a (Y y) (n.val / q)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
      simp [hy, ht, w, conditionalWeights]
  rw [aux_response_eq hq _ ha₀, atom_prob, hden, cav_prob_eq_div, hnum, Complex.ofReal_div]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with hx | hx
  · have hw : ∑ y, w y = 0 := by
      refine le_antisymm (le_trans ?_ hx.ge) (sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl)
      rw [mass, fiber, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
        simp [w, conditionalWeights, hy, ht, hp y]
    change _ = cav w (fun y => a (Y y) (n.val / q)) / ((∑ y, w y : ℝ) : ℂ)
    simp [hw]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rfl

end Conditional
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.Bins
/-! # Prime bins and slots -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

/-- One prime bin. Finer bounds on the width will be imposed separately. -/
structure Bin where
  x : ℝ
  S : Finset ℕ
  hx : 1 ≤ x
  hm : 2 ≤ S.card
  hp : ∀ p ∈ S, Nat.Prime p
  lo : ∀ p ∈ S, x ≤ p
  hi : ∀ p ∈ S, (p : ℝ) ≤ 2*x
  small : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/2

namespace Bin

variable (b : Bin)
abbrev Letter := ↥b.S
def m : ℕ := b.S.card
def q : ℕ := Erase.modulus b.S
def cap : ℝ := 8*b.x / b.m
def mass : ℝ := b.m / b.x
end Bin

/-- A finite family of pairwise disjoint bins. -/
structure Slot where
  count : ℕ
  pos : 0 < count
  bin : Fin count → Bin
  disj : ∀ i j, i ≠ j → Disjoint (bin i).S (bin j).S

namespace Slot
variable (s : Slot)
abbrev Label := Fin s.count
def V : ℝ := ∑ i, (s.bin i).mass
def prior (i : s.Label) : ℝ := (s.bin i).mass / s.V
def S : Finset ℕ := univ.biUnion (fun i => (s.bin i).S)
def q : ℕ := ∏ i, (s.bin i).q
end Slot

end Chowla.Entropy
end
end

-- Chowla.Entropy.CutMoments
/-! # Weighted label tables for the ordinary cutoff law

The finite conditional entropy argument only needs the masses of the
joint public and private labels. The target can be any bounded observation.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable (u : Cut) (k : ℕ)

section Moments

variable {W Y : Obs}

/-- The mean of a bounded observation with a nonnegative weight. -/
def wmean (W Y : Obs) : ℝ := I u k (fun X n => W X n * Y X n) / I u k W

theorem wmean_mul (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hY : Bdd Y) :
    I u k W * wmean u k W Y = I u k (fun X n => W X n * Y X n) := by
  by_cases h : I u k W = 0
  · rw [h, zero_mul]
    obtain ⟨C, hC⟩ := hY
    have hle := (abs_I_le u k (hW.mul (show Bdd Y from ⟨C,hC⟩))).trans
      (I_mono u k (hW.mul (show Bdd Y from ⟨C,hC⟩)).abs (hW.mul (bdd_const C))
        (fun X n => by
          rw [abs_mul, abs_of_nonneg (hW₀ X n)]
          exact mul_le_mul_of_nonneg_left (hC X n) (hW₀ X n)))
    rw [I_mul_const u k hW, h, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · exact mul_div_cancel₀ _ h

theorem weighted_shift_sq (hW : Bdd W) (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k (fun X n => W X n * (Y X n)^2) -
        I u k (fun X n => W X n * Y X n) * (2*a) + I u k W * a^2 := by
  have h₁ := hW.mul hY.sq
  have h₂ := (hW.mul hY).mul (bdd_const (2*a))
  have h₃ := hW.mul (bdd_const (a^2))
  rw [← I_mul_const u k (hW.mul hY), ← I_mul_const u k hW,
    ← I_sub u k h₁ h₂, ← I_add u k (h₁.sub h₂) h₃]
  exact I_congr u k fun _ _ _ _ => by ring

theorem weighted_shift_mean (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k W * (wmean u k W Y - a)^2 +
        I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  rw [weighted_shift_sq u k hW hY, weighted_shift_sq u k hW hY,
    ← wmean_mul u k hW hW₀ hY]
  ring

variable {K : Type*} [DecidableEq K]

/-- A bounded weight restricted to one joint label. -/
def onLabel (W : Obs) (s : ℕ → ℕ → K) (j : K) : Obs :=
  fun X n => if s X n = j then W X n else 0

theorem bdd_onLabel (hW : Bdd W) (s : ℕ → ℕ → K) (j : K) : Bdd (onLabel W s j) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun X n => ?_⟩
  unfold onLabel
  split
  · exact hC X n
  · simpa using (abs_nonneg (W X n)).trans (hC X n)

theorem onLabel_nonneg (hW₀ : ∀ X n, 0 ≤ W X n) (s : ℕ → ℕ → K) (j : K) (X n : ℕ) :
    0 ≤ onLabel W s j X n := by
  unfold onLabel
  split
  · exact hW₀ X n
  · exact le_rfl

theorem I_lookup [Fintype K] (hW : Bdd W) (s : ℕ → ℕ → K) (f : K → Obs)
    (hf : ∀ j, Bdd (f j)) :
    I u k (fun X n => W X n * f (s X n) X n) =
      ∑ j, I u k (fun X n => onLabel W s j X n * f j X n) := by
  rw [← I_sum u k univ (fun j X n => onLabel W s j X n * f j X n)
    (fun j _ => (bdd_onLabel hW s j).mul (hf j))]
  refine I_congr u k fun X n _ _ => ?_
  simp [onLabel, ite_mul]

end Moments

section Labels

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]

/-- Joint masses in the ordinary cutoff law. -/
def labelMass (W : Obs) (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : ℝ :=
  I u k (onLabel W s (b,i))

/-- The target mean within each joint label. -/
def targetMean (W : Obs) (s : ℕ → ℕ → B × Ω) (Y : V → Obs) (b : B) (v : V) (i : Ω) : ℝ :=
  wmean u k (onLabel W s (b,i)) (Y v)

/-- The part of the error common to all readings determined by the two labels. -/
def residualRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs) : ℝ :=
  ∑ b, ∑ v, ∑ i, rowMass (w b v) *
    I u k (fun X n => onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2)

/-- Integrated squared error across all rows. -/
def risk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v, ∑ d,
    w (s X n).1 v d * (Y v X n - a (s X n).1 v d (s X n).2)^2)

/-- Integrated squared error of the decoder. -/
def singleRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (z : B → V → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v,
    rowMass (w (s X n).1 v) * (Y v X n - z (s X n).1 v (s X n).2)^2)

variable {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

omit [Fintype B] [Fintype Ω] in
theorem labelMass_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : 0 ≤ labelMass u k W s b i :=
  I_nonneg u k (bdd_onLabel hW s (b,i)) (onLabel_nonneg hW₀ s (b,i))

theorem residualRisk_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hw : ∀ b v d, 0 ≤ w b v d)
    (hY : ∀ v, Bdd (Y v)) : 0 ≤ residualRisk u k W s w Y :=
  sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
    mul_nonneg (rowMass_nonneg (hw b v))
      (I_nonneg u k ((bdd_onLabel hW s (b,i)).mul
        ((hY v).sub (bdd_const (targetMean u k W s Y b v i))).sq)
        (fun X n => mul_nonneg (onLabel_nonneg hW₀ s (b,i) X n) (sq_nonneg _)))

private theorem at_label {Y : Obs} (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (w a : D → ℝ) :
    I u k (fun X n => W X n * ∑ d, w d * (Y X n - a d)^2) =
        I u k W * (∑ d, w d * (wmean u k W Y - a d)^2) +
        rowMass w * I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  let f (d : D) (X n : ℕ) := W X n * (Y X n - a d)^2
  have hf (d : D) : Bdd (f d) := hW.mul (hY.sub (bdd_const _)).sq
  calc
    _ = I u k (fun X n => ∑ d, w d * f d X n) := by
      refine I_congr u k fun X n _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun d X n => w d * f d X n) (fun d _ => (bdd_const _).mul (hf d)),
        mul_sum, rowMass, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [I_const_mul u k (w d) (hf d)]
      unfold f
      rw [weighted_shift_mean u k hW hW₀ hY]
      ring

theorem risk_eq_rowMse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) :
    risk u k W s w Y a =
      rowMse (labelMass u k W s) w (targetMean u k W s Y) a + residualRisk u k W s w Y := by
  let f (j : B × Ω) (v : V) (X n : ℕ) :=
    ∑ d, w j.1 v d * (Y v X n - a j.1 v d j.2)^2
  have hf (j : B × Ω) (v : V) : Bdd (f j v) :=
    bdd_sum univ (fun d X n => w j.1 v d * (Y v X n - a j.1 v d j.2)^2)
      fun d _ => (bdd_const _).mul ((hY v).sub (bdd_const _)).sq
  have hf' (j : B × Ω) : Bdd (fun X n => ∑ v, f j v X n) :=
    bdd_sum univ (f j) fun v _ => hf j v
  unfold risk
  rw [I_lookup u k hW s (fun j X n => ∑ v, f j v X n) hf', Fintype.sum_prod_type]
  unfold rowMse residualRisk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_add_distrib]
  rw [sum_comm (f := fun v i =>
    labelMass u k W s b i * (∑ d, w b v d * (targetMean u k W s Y b v i - a b v d i)^2) +
      rowMass (w b v) * I u k (fun X n =>
        onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2))]
  refine sum_congr rfl fun i _ => ?_
  have hWi := bdd_onLabel hW s (b,i)
  calc
    _ = I u k (fun X n => ∑ v, onLabel W s (b,i) X n * f (b,i) v X n) :=
      I_congr u k fun _ _ _ _ => mul_sum _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun v X n => onLabel W s (b,i) X n * f (b,i) v X n)
        (fun v _ => hWi.mul (hf (b,i) v))]
      exact sum_congr rfl fun v _ => at_label u k hWi (onLabel_nonneg hW₀ s (b,i))
        (hY v) (w b v) (fun d => a b v d i)

end Labels
end Chowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Cut
/-! # Row entropy contraction directly on an ordinary cutoff law -/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]
  (u : Cut) (k : ℕ) {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

theorem singleRisk_eq_mse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v)) (w : B → V → D → ℝ)
    (z : B → V → Ω → ℝ) :
    singleRisk u k W s w Y z =
      mse (labelMass u k W s) w (targetMean u k W s Y) z + residualRisk u k W s w Y := by
  simpa only [singleRisk, risk, rowMse, mse, rowMass, ← sum_mul, mul_assoc] using
    (risk_eq_rowMse_add u k hW hW₀ s hY w (fun b v _ i => z b v i))

theorem sum_labelMass_mul (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (f : B → ℝ) :
    (∑ b, (∑ i, labelMass u k W s b i) * f b) =
      I u k (fun X n => W X n * f (s X n).1) := by
  rw [I_lookup u k hW s (fun j _ _ => f j.1) (fun _ => bdd_const _),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (I_mul_const u k (bdd_onLabel hW s (b,i)) (f b)).symm

theorem totalWeight_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) :
    totalWeight (labelMass u k W s) w =
      I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) := by
  rw [← sum_labelMass_mul u k hW s (fun b => ∑ v, rowMass (w b v))]
  unfold totalWeight
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

theorem charge_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (μ : B → D → ℝ) (c : D → ℝ)
    (θ : ℝ) :
    charge (labelMass u k W s) μ c θ =
      I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ :=
  congrArg (· / θ) (sum_labelMass_mul u k hW s fun b => ∑ d, μ b d * c d)

theorem transfer_risk_bound (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (hw : ∀ b v d, 0 ≤ w b v d) {a : B → V → D → Ω → ℝ}
    {z : B → V → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse (labelMass u k W s) w y z) ≤ √(rowMse (labelMass u k W s) w y a) + δ) :
    √(singleRisk u k W s w Y z) ≤ √(risk u k W s w Y a) + δ := by
  rw [singleRisk_eq_mse_add u k hW hW₀ s hY, risk_eq_rowMse_add u k hW hW₀ s hY]
  exact transfer_residual_bound (labelMass_nonneg u k hW hW₀ s) hw
    (residualRisk_nonneg u k hW hW₀ s hw hY) hδ h _

variable [DecidableEq D] {M : B → D → Type*} [∀ b d, Fintype (M b d)]
  [∀ b d, DecidableEq (M b d)]

/-- Weighted Lemma 10 in the ordinary law. The sole sample data passed to
the decoder are the public label and one retained tuple. All dependence on
the cutoff and sample in the dictionary is through those finite data. -/
theorem cut_contraction_with_overlap_bound
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows (labelMass u k W s) w A f S b r v| ≤ 1) ∧
      ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
        Fintype.card B * Real.exp (θ * ∑ d, c d) ∧
      ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
        √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
          √(risk u k W s w Y (readRows A f)) + 2*√β +
            √(√(8 * (I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ))) := by
  have hm : totalWeight (labelMass u k W s) w ≤ 1 :=
    (totalWeight_eq_I u k hW s w).le.trans hmass
  have hc' (b : B) (d : D) : Real.log (Fintype.card (M b d)) ≤ c d := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hc d
    · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)
  obtain ⟨S, hs, hbound, hfin⟩ :=
    contraction_with_overlap_bound (labelMass u k W s) w μ A f c θ β
      (labelMass_nonneg u k hW hW₀ s) hw hm hb hβ hμ hover hc hθ hc' hf
  refine ⟨S, hs, hbound, dictionary_card_le hcard hs, ?_⟩
  intro Y hY
  rw [← charge_eq_I u k hW s μ c θ, add_assoc]
  refine transfer_risk_bound u k hW hW₀ s hY hw (by positivity) (fun y => ?_)
  rw [← add_assoc]
  exact hfin y

end Chowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Stage
/-! # One step of row compression

At fixed bins the public labels determine the incidence weights.
The input readings are arbitrary functions of the row messages.
The retained subset is fixed simultaneously for all samples and targets.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

section Numerical

variable {D : Type*} [Fintype D]

/-- Control the information charge by the upper bound on the ratio dH/N.
The previous weight cap cancels the normalization of the message cost. -/
theorem charge_bound_of_window (η step : D → ℝ) {N H B₀ R β ρ θ L : ℝ}
    (hη : ∀ d, 0 ≤ η d) (hnorm : ∑ d, η d = 1)
    (hN : 0 < N) (hB : 0 < B₀)
    (hR : 0 ≤ R) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hwin : ∀ d, step d * H / N ≤ L) :
    (∑ d, η d * step d / N * B₀ * R * β * (H * ρ / B₀)) / θ ≤ L * β * ρ * R / θ := by
  refine div_le_div_of_nonneg_right ?_ hθ.le
  calc
    _ = ∑ d, η d * (step d * H / N * β * ρ * R) := by
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ ≤ ∑ d, η d * (L * β * ρ * R) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwin d) hb) hρ) hR) (hη d)
    _ = _ := by rw [← sum_mul, hnorm, one_mul]

end Numerical

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω] [DecidableEq D]
  {M : B → D → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  (u : Cut) (k : ℕ)

/-- One deterministic subset of the messages gives a bounded dictionary
and the stated root mean square error for every bounded target. -/
def StageOutput (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ) : Prop :=
  ∃ S : Finset D, (S.card : ℝ) * C ≤ θ * (Fintype.card D * C) ∧
    (∀ word ∈ dictionary (labelMass u k W s) w A f S, ∀ v, |word v| ≤ 1) ∧
    ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
      Fintype.card B * Real.exp (θ * (Fintype.card D * C)) ∧
    ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
      √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
        √(risk u k W s w Y (readRows A f)) + 2*√β + √(√(8 * J))

/-- Sparse row intersections turn pointwise weight bounds into an
information estimate. The ambient law may be a subprobability. -/
theorem sparse_contraction
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (κ : D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hs : SingleIntersections w)
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp C)
    (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (hJ : (∑ d, κ d * β * C) / θ ≤ J) :
    StageOutput u k W s w A f C θ β J := by
  obtain ⟨S, hcost, _, hd, herr⟩ :=
    cut_contraction_with_overlap_bound u k W s w (fun _ d => κ d * β) A f (fun _ => C)
      θ β hW hW₀ hw hmass hb hβ (fun _ d => mul_nonneg (hκ d) hb)
      (hs.overlap_le hκ hcap hw hb hβ) (fun _ => hC) hθ hcard hf
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcost hd
  refine ⟨S, hcost, (fun _ h => abs_le_one_of_mem_dictionary
    (labelMass_nonneg u k hW hW₀ s) hw hf h), hd, ?_⟩
  intro Y hY
  refine (herr Y hY).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  rw [I_mul_const u k hW]
  refine le_trans (div_le_div_of_nonneg_right ?_ hθ.le) hJ
  exact mul_le_of_le_one_left (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hκ d) hb) hC) hWnorm

end Chowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Ascend
/-! # Entropy bound for a fixed tuple of bins

The input assumptions are numerical caps, mass and window bounds, and
the finite alphabets of the preceding stage. Both the posterior estimate
and the bound on intersections are proved for the actual incidences.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {B Ω : Type*} [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω]
  {M : B → (∀ i, T i) → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  {N H : ℕ} (u : Cut) (k : ℕ)

/-- One application of the entropy lemma at fixed bins. Here W belongs
to the cutoff law, while a denotes the old residue weight. -/
theorem prime_stage
    (W : Obs) (s : ℕ → ℕ → B × Ω) (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, Fin N → ∀ d, M b d → ℝ)
    (B₀ L ρ θ : ℝ) (R : ι → ℝ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (hN : 0 < N) (hsize : ∀ d, N ≤ step r d * H)
    (hwin : ∀ d, (step r d : ℝ) * H / N ≤ L)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hB : 0 < B₀) (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (hmass : I u k (fun X n => W X n * ∑ v : Fin N,
      (a (s X n).1 v * ∏ i, binWeight (r i) (z (s X n).1 + v)) / N) ≤ 1)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (H * ρ / B₀))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    StageOutput u k W s (incidence r z a) A f (H * ρ / B₀) θ
      ((2 : ℝ)^Fintype.card ι)⁻¹
      (L * ((2 : ℝ)^Fintype.card ι)⁻¹ * ρ * (∏ i, R i) / θ) := by
  let η (_ : ∀ i, T i) := (Fintype.card (∀ i, T i) : ℝ)⁻¹
  have hη (d) : 0 ≤ η d := by unfold η; positivity
  have hnorm : ∑ d, η d = 1 := by
    simp only [η, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hr : 0 ≤ ∏ i, R i := by
    refine prod_nonneg fun i _ => ?_
    obtain ⟨t⟩ := ‹∀ i, Nonempty (T i)› i
    exact (extra_nonneg (hp i) 0 t).trans (hR i t 0)
  refine sparse_contraction u k W s (incidence r z a)
    (fun d => η d * step r d / N * B₀ * ∏ i, R i) A f _ _ _ _ hW hW₀ hWnorm
    (incidence_nonneg r z a hp ha) ?_ (by positivity) (incidence_post r z a hp hsep ha)
    (fun d => mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hη d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB.le) hr)
    (incidence_cap r z a hp ha hA hR) (incidence_sparse r z a hp hsep hH hinj hsize)
    (by positivity) hθ hcard hf ?_
  · simpa only [incidence_mass r z a hp hsep] using hmass
  · exact charge_bound_of_window η (fun d => step r d) hη hnorm
      (by exact_mod_cast hN) hB hr (by positivity) hρ hθ hwin

end Chowla.Entropy.Ordinary
end
end
