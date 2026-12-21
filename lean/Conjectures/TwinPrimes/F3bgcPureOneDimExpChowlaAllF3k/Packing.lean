import Mathlib
import Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.TwinPrimes.F3ChowlaLinWanLaurentTorusAndJetFourier

section
/-
SPDX-License-Identifier: Apache-2.0
Finite field parameters, axis transfer and the spectral split.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

open Polynomial Finset
open scoped Classical

abbrev MonPair (K : Type) [Field K] :=
  {p : Polynomial K // p.Monic} × {p : Polynomial K // p.Monic}

theorem card_min (K : Type) [Field K] [Fintype K] [CharP K 3] :
    3 ≤ Fintype.card K := by
  let f := ZMod.castHom (dvd_refl 3) K
  exact (ZMod.card 3).symm.le.trans (Fintype.card_le_of_injective f f.injective)

theorem card_real (K : Type) [Field K] [Fintype K] [CharP K 3] :
    (3:ℝ) ≤ Fintype.card K := by exact_mod_cast card_min K

theorem card_one (K : Type) [Field K] [Fintype K] [CharP K 3] :
    (1:ℝ) < Fintype.card K := lt_of_lt_of_le (by norm_num) (card_real K)

theorem two_eq (K : Type) [Field K] [CharP K 3] : (2 : K) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  have h := CharP.cast_eq_zero K 3
  push_cast at h
  linear_combination h

theorem size_odd (K : Type) [Field K] [Fintype K] [CharP K 3] :
    Odd (Fintype.card K) := by
  obtain ⟨r,_,he⟩ := FiniteField.card K 3
  rw [he]
  exact Odd.pow (by decide : Odd 3)

omit [DecidableEq 𝕂] in
theorem cube_exists (x : 𝕂) : ∃ y : 𝕂, y^3=x :=
  (Finite.surjective_of_injective (frobenius_inj 𝕂 3)) x

namespace Chowla02

noncomputable abbrev boxFintype (N : ℕ) : Fintype (Polynomial.degreeLT 𝕂 N) :=
  Fintype.ofEquiv (Fin N → 𝕂) (Polynomial.degreeLTEquiv 𝕂 N).toEquiv.symm

noncomputable def monicBoxEquiv {N : ℕ} {MA : Finset (Polynomial 𝕂)}
    (hMA : ∀ x, x ∈ MA ↔ Polynomial.Monic x ∧ x.natDegree = N) :
    MA ≃ Polynomial.degreeLT 𝕂 N :=
  (Equiv.subtypeEquivRight hMA).trans (Polynomial.monicEquivDegreeLT N)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem monicBoxCard {N : ℕ} {MA : Finset (Polynomial 𝕂)}
    (hMA : ∀ x, x ∈ MA ↔ Polynomial.Monic x ∧ x.natDegree = N) : MA.card = (Fintype.card 𝕂) ^ N := by
  have h := Fintype.card_congr
    ((monicBoxEquiv hMA).trans (Polynomial.degreeLTEquiv 𝕂 N).toEquiv)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end Chowla02

namespace Chowla02

open Polynomial

variable {n d e r : ℕ}
variable {M D F₁ F₂ π h : Polynomial 𝕂} {lam : 𝕂}

noncomputable def W (P F : Polynomial 𝕂) : Polynomial 𝕂 :=
  P * hasseDeriv 1 F - hasseDeriv 1 P * F

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem W_add_cube (P F w : Polynomial 𝕂) :
    W P (F + P * w ^ 3) = W P F := by
  have hw : derivative (w ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero 𝕂 3, map_zero, zero_mul, zero_mul]
  simp only [W, hasseDeriv_one, map_add, derivative_mul, hw]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem W_pair_shift (M B X a b π w : Polynomial 𝕂) :
    W (M * π) (M * (X + π * w ^ 3) + a) = W (M * π) (M * X + a) ∧
    W (B * π) (B * (X + π * w ^ 3) + b) = W (B * π) (B * X + b) := by
  constructor
  · rw [show M * (X + π * w ^ 3) + a = M * X + a + M * π * w ^ 3 by ring,
      W_add_cube]
  · rw [show B * (X + π * w ^ 3) + b = B * X + b + B * π * w ^ 3 by ring,
      W_add_cube]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_natDegree_le (P F : Polynomial 𝕂) :
    (W P F).natDegree ≤ P.natDegree + F.natDegree - 1 := by
  simp only [W, hasseDeriv_one]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases hF : F.natDegree = 0
    · simp [derivative_of_natDegree_zero hF]
    apply natDegree_mul_le.trans
    have := natDegree_derivative_lt hF
    omega
  · by_cases hP : P.natDegree = 0
    · simp [derivative_of_natDegree_zero hP]
    apply natDegree_mul_le.trans
    have := natDegree_derivative_lt hP
    omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem progression_det (X a b : Polynomial 𝕂)
    (hab : M * b = C lam * D * a + h) :
    M * (C lam * D * X + b) - C lam * D * (M * X + a) = h := by
  rw [mul_add, hab]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_pair_det (M B π F₁ F₂ : Polynomial 𝕂) :
    M ^ 2 * W (B * π) F₂ - B ^ 2 * W (M * π) F₁ =
      W (M * B * π) (M * F₂ - B * F₁) := by
  simp only [W, hasseDeriv_one, map_sub, derivative_mul]
  ring

end Chowla02

namespace Chowla02

open Polynomial

variable {n d e : ℕ} {D M a_star a_D h : Polynomial 𝕂} {lam : 𝕂}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem arrangement_coprime (hcop : IsCoprime (D * M) h)
    (hab : M * a_D = C lam * D * a_star + h) (x : Polynomial 𝕂) :
    IsCoprime (M * x + a_star) M ∧ IsCoprime (C lam * D * x + a_D) D := by
  obtain ⟨u, v, huv⟩ := hcop
  rw [← progression_det x a_star a_D hab] at huv
  constructor
  · refine ⟨-(v * C lam * D), u * D + v * (C lam * D * x + a_D), ?_⟩
    exact Eq.trans (by ring) huv
  · refine ⟨v * M, u * M - v * C lam * (M * x + a_star), ?_⟩
    exact Eq.trans (by ring) huv

end Chowla02

namespace Chowla02

open Polynomial

structure Window (n d e r : ℕ) : Prop where
  pos : 1 ≤ r
  budget : 19 * (d + e) + 6 * min d e + 1000 * r ≤ n

namespace Window

variable {η : ℝ} {n d e r : ℕ}

def m (n d e r : ℕ) := (n - d - e - r + 2) / 3
def s (n d e r : ℕ) := n - d - e - m n d e r
def Δ (d e r : ℕ) := 2 * (d + e) + 10 * r
def v (d e r : ℕ) := Δ d e r + r
def a (n d e r : ℕ) := s n d e r + Δ d e r - v d e r

theorem of_region (hr : 1 ≤ r) (hrη : 1000 * (r : ℝ) ≤ η * n)
    (h : 19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * n) :
    Window n d e r := by
  refine ⟨hr, ?_⟩
  have hb : 19 * ((d : ℝ) + e) + 6 * min (d : ℝ) (e : ℝ) + 1000 * r ≤ (n : ℝ) := by
    linarith
  exact_mod_cast hb

theorem choose_axis (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, r = ⌊η * n / 1000⌋₊ ∧ 1 ≤ r ∧
        η * n / 2000 ≤ (r : ℝ) ∧ 1000 * (r : ℝ) ≤ η * n ∧
        ∀ d e : ℕ, 19 * ((d : ℝ) + e) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * n →
          Window n d e r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2000 / η)
  refine ⟨N, ?_⟩
  intro n hn
  have hlarge : 2000 < η * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hn))
  let r := ⌊η * n / 1000⌋₊
  have hlow : η * n / 1000 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhigh : (r : ℝ) ≤ η * n / 1000 := Nat.floor_le (by linarith)
  have hr : 1 ≤ r := by
    have h : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast h
  have hrη : 1000 * (r : ℝ) ≤ η * n := by linarith
  exact ⟨r, rfl, hr, by linarith, hrη, fun _ _ => of_region hr hrη⟩

theorem degree_lt (H : Window n d e r) : d + e < n := by
  obtain ⟨hr, hb⟩ := H
  omega

theorem rounding (H : Window n d e r) :
    r < n - d - e ∧ 0 < m n d e r ∧
    n - d - e ≤ 3 * m n d e r + r ∧
    3 * m n d e r + r ≤ n - d - e + 2 ∧
    m n d e r + s n d e r = n - d - e ∧
    r + 3 * (m n d e r - 1) < n - d - e := by
  obtain ⟨hr, hb⟩ := H
  unfold s m
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shift_degree (H : Window n d e r) {π w : Polynomial 𝕂}
    (hr : π.natDegree = r) (hw : w.degree < ↑(m n d e r)) :
    (π * w ^ 3).degree < ↑(n - d - e) := by
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hw' := (natDegree_lt_iff_degree_lt hw₀).mpr hw
  have ht := H.rounding.2.2.2.2.2
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (π * w ^ 3).natDegree < n - d - e
  apply natDegree_mul_le.trans_lt
  have hp : (w ^ 3).natDegree ≤ 3 * w.natDegree := natDegree_pow_le
  omega

theorem witness (H : Window n d e r) :
    Δ d e r < v d e r ∧
    5 * v d e r + Δ d e r + 4 * min d e < s n d e r ∧
    a n d e r + v d e r = s n d e r + Δ d e r ∧
    4 * v d e r + 2 * Δ d e r + 4 * min d e < a n d e r ∧
    6 * v d e r + 4 * min d e < a n d e r := by
  obtain ⟨hr, hb⟩ := H
  unfold a v Δ s m
  omega

end Window

end Chowla02

namespace Chowla02

open Polynomial Finset

variable {r : ℕ} {I : Finset (Polynomial 𝕂)}
variable {p M B F G : Polynomial 𝕂}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_dvd_W :
    p ∣ W (M * p) F ↔ p ∣ M * derivative p * F := by
  have he : W (M * p) F = p * W M F - M * derivative p * F := by
    simp only [W, hasseDeriv_one, derivative_mul]
    ring
  rw [he, dvd_sub_right (dvd_mul_right p (W M F))]

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_dvd_W_iff_mul (hp : Irreducible p) :
    p ∣ W (M * p) F ↔ p ∣ M * F := by
  have hs : IsCoprime p (derivative p) := PerfectField.separable_of_irreducible hp
  rw [axis_dvd_W, mul_right_comm, hs.dvd_mul_right_iff]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_card_le (hr : 0 < r) (hF : F ≠ 0)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hd : ∀ p ∈ I, p ∣ F) :
    I.card ≤ F.natDegree / r := by
  have hprod : (∏ p ∈ I, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) hd
    obtain ⟨hpm, hpi, hpr⟩ := hI p hp
    obtain ⟨hqm, _, hqr⟩ := hI q hq
    apply hpi.coprime_iff_not_dvd.mpr
    intro hdvd
    exact hpq (eq_of_monic_of_dvd_of_natDegree_le hpm hqm hdvd
      (hqr.trans hpr.symm).le).symm
  apply (Nat.le_div_iff_mul_le hr).mpr
  calc
    I.card * r = ∑ _p ∈ I, r := by simp
    _ = ∑ p ∈ I, p.natDegree :=
      sum_congr rfl fun p hp => (hI p hp).2.2.symm
    _ = (∏ p ∈ I, p).natDegree :=
      (natDegree_prod I (fun p => p) (fun p hp => (hI p hp).1.ne_zero)).symm
    _ ≤ F.natDegree := Polynomial.natDegree_le_of_dvd hprod hF

noncomputable def badAxes (I : Finset (Polynomial 𝕂)) (M F : Polynomial 𝕂) :
    Finset (Polynomial 𝕂) := by
  classical
  exact I.filter fun p => p ∣ W (M * p) F

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem mem_badAxes : p ∈ badAxes I M F ↔ p ∈ I ∧ p ∣ W (M * p) F := by
  classical
  exact mem_filter

omit [CharP 𝕂 3] in
theorem badAxes_union_full_card {n : ℕ} (hr : 0 < r)
    (hMF : M * F ≠ 0) (hBG : B * G ≠ 0)
    (hdeg : (M * F).natDegree + (B * G).natDegree ≤ 2 * n)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r) :
    (badAxes I M F ∪ badAxes I B G).card ≤ 2 * n / r := by
  refine le_trans (axis_card_le hr (mul_ne_zero hMF hBG) ?_ ?_)
    (Nat.div_le_div_right (natDegree_mul_le.trans hdeg))
  · intro p hp
    rcases mem_union.mp hp with hp | hp <;> exact hI p (mem_badAxes.mp hp).1
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    exact ((axis_dvd_W_iff_mul (hI p hi).2.1).mp hw).mul_right (B * G)
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    exact ((axis_dvd_W_iff_mul (hI p hi).2.1).mp hw).mul_left (M * F)

theorem badAxes_progression_card {n d e : ℕ} (hr : 0 < r) (hne : d + e ≤ n)
    (hM : M ≠ 0) (hB : B ≠ 0) (hF : F ≠ 0) (hG : G ≠ 0)
    (hm : M.natDegree = e) (hb : B.natDegree = d)
    (hf : F.natDegree = n - d) (hg : G.natDegree = n - e)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r) :
    (badAxes I M F ∪ badAxes I B G).card ≤ 2 * n / r := by
  apply badAxes_union_full_card hr (mul_ne_zero hM hF) (mul_ne_zero hB hG) _ hI
  rw [natDegree_mul hM hF, natDegree_mul hB hG]
  omega

end Chowla02

namespace Chowla02

open Finset

theorem cover_error {α : Type*} (S : Finset α) (f A : α → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (herr : ∑ x ∈ S, ‖1 - A x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2) :
    ‖∑ x ∈ S, (1 - A x) * f x‖ ≤ (S.card : ℝ) * ε := by
  calc
    _ ≤ ∑ x ∈ S, ‖(1 - A x) * f x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ S, ‖1 - A x‖ := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf x hx)
    _ ≤ _ := by
      apply (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp
      calc
        _ ≤ (S.card : ℝ) * ∑ x ∈ S, ‖1 - A x‖ ^ 2 := by
          simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ‖1 - A x‖)
        _ ≤ (S.card : ℝ) * (S.card * ε ^ 2) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        _ = _ := by ring

theorem axis_transfer {α ι β : Type*} (S : Finset α) (I : Finset ι) (B : Finset β)
    (τ : ι → β → α → α) (w : ι → α → ℂ) (f : α → ℂ) {ε δ : ℝ}
    (hB : B.Nonempty) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (hperm : ∀ i ∈ I, ∀ b ∈ B, ∀ g : α → ℂ, ∑ x ∈ S, g (τ i b x) = ∑ x ∈ S, g x)
    (hinv : ∀ i ∈ I, ∀ b ∈ B, ∀ x ∈ S, w i (τ i b x) = w i x)
    (herr : ∑ x ∈ S, ‖1 - ∑ i ∈ I, w i x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2)
    (hlocal : ∑ i ∈ I, ∑ x ∈ S, ‖w i x‖ * ‖∑ b ∈ B, f (τ i b x)‖ ≤
      (B.card : ℝ) * (S.card * δ)) :
    ‖∑ x ∈ S, f x‖ ≤ (S.card : ℝ) * (ε + δ) := by
  let A x := ∑ i ∈ I, w i x
  have havg : (B.card : ℂ) * (∑ x ∈ S, A x * f x) =
      ∑ i ∈ I, ∑ x ∈ S, w i x * ∑ b ∈ B, f (τ i b x) := by
    unfold A
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_sum]
    rw [sum_comm (s := S) (t := B)]
    calc
      _ = ∑ _b ∈ B, ∑ x ∈ S, w i x * f x := by simp [mul_sum]
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        rw [← hperm i hi b hb (fun x => w i x * f x)]
        exact sum_congr rfl fun x hx => by rw [hinv i hi b hb x hx]
  have hweighted : ‖∑ x ∈ S, A x * f x‖ ≤ (S.card : ℝ) * δ := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (card_pos.mpr hB) : 0 < (B.card : ℝ))).mp
    rw [← Complex.norm_natCast B.card, ← norm_mul, havg, Complex.norm_natCast]
    refine (norm_sum_le _ _).trans (le_trans ?_ hlocal)
    refine sum_le_sum fun i _ => ?_
    simpa only [norm_mul] using
      norm_sum_le S (fun x => w i x * ∑ b ∈ B, f (τ i b x))
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ S, (1 - A x) * f x) + ∑ x ∈ S, A x * f x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hsplit, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (cover_error S f A hε hf herr) hweighted)

end Chowla02

namespace Chowla02
open Polynomial Finset

def IsMobius3 (mu : (Polynomial 𝕂) → ℤ) : Prop :=
  (∀ f : Polynomial 𝕂,
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0)))

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem mu_bound {mu : (Polynomial 𝕂) → ℤ} (hmu : IsMobius3 mu) (x : (Polynomial 𝕂)) : ‖(mu x : ℂ)‖ ≤ 1 := by
  by_cases h : x = 0
  · rw [(hmu x).1 h]; simp
  by_cases hs : Squarefree x
  · rw [((hmu x).2 h).1 hs]; simp
  · rw [((hmu x).2 h).2 hs]; simp

noncomputable def twist (N : ℕ) (mu : (Polynomial 𝕂) → ℤ) (M L a b : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) (x : (Polynomial 𝕂)) : ℂ :=
  ψ (x - X ^ N) * (mu (M*x+a) : ℂ) * (mu (L*x+b) : ℂ)

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem twist_bound {N : ℕ} {mu : (Polynomial 𝕂) → ℤ} {M L a b : (Polynomial 𝕂)} {ψ : (Polynomial 𝕂) → ℂ}
    (hmu : IsMobius3 mu) (hψ : ∀ u, ‖ψ u‖ = 1) (x : (Polynomial 𝕂)) :
    ‖twist N mu M L a b ψ x‖ ≤ 1 := by
  rw [twist, norm_mul, norm_mul, hψ, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem monic_translate {N : ℕ} {S : Finset (Polynomial 𝕂)}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) (u : (Polynomial 𝕂)) (hu : u.degree < N)
    (g : (Polynomial 𝕂) → ℂ) : ∑ x ∈ S, g (x + u) = ∑ x ∈ S, g x := by
  have mem (v x : (Polynomial 𝕂)) (hv : v.degree < N) (hx : x ∈ S) : x + v ∈ S := by
    obtain ⟨hm, hd⟩ := (hS x).mp hx
    have hlt : v.degree < x.degree := by rwa [degree_eq_natDegree hm.ne_zero, hd]
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  refine sum_bij (fun x _ => x + u) (fun x hx => mem u x hu hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨x + -u, mem (-u) x (by simpa using hu) hx, by simp⟩

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem normalize_box {N : ℕ} {S : Finset (Polynomial 𝕂)}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {f : (Polynomial 𝕂) → ℂ} {A : ℝ}
    (hb : ‖∑ x ∈ S, f x‖ ≤ (S.card : ℝ) * A) :
    ‖((Fintype.card 𝕂 : ℂ)^N)⁻¹ * ∑ x ∈ S, f x‖ ≤ A := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card 𝕂)^N)).mpr
  simpa only [monicBoxCard hS, Nat.cast_pow] using hb

omit [CharP 𝕂 3] in
theorem trivial_twist_bound {N : ℕ} {S : Finset (Polynomial 𝕂)} {mu : (Polynomial 𝕂) → ℤ} {M L a b : (Polynomial 𝕂)} {ψ : (Polynomial 𝕂) → ℂ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (hmu : IsMobius3 mu) (hψ : ∀ u, ‖ψ u‖ = 1) :
    ‖((Fintype.card 𝕂 : ℂ)^N)⁻¹ * ∑ x ∈ S, twist N mu M L a b ψ x‖ ≤ 1 := by
  apply normalize_box hS
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul S (fun x => ‖twist N mu M L a b ψ x‖) 1
      (fun x _ => twist_bound hmu hψ x)

noncomputable def weight (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (p x : (Polynomial 𝕂)) : ℂ :=
  ρ p (W (M*p) (M*x+a)) (W (L*p) (L*x+b))

noncomputable def shortSum (mu : (Polynomial 𝕂) → ℤ) (M L a b : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ)
    (B : Finset (Polynomial 𝕂)) (p x : (Polynomial 𝕂)) : ℂ :=
  ∑ z ∈ B, ψ (p*z^3) * (mu (M*x+a + M*p*z^3) : ℂ) * (mu (L*x+b + L*p*z^3) : ℂ)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortSum_norm (N : ℕ) (mu : (Polynomial 𝕂) → ℤ) (M L a b : (Polynomial 𝕂)) {ψ : (Polynomial 𝕂) → ℂ}
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) (hψ : ∀ u, ‖ψ u‖ = 1)
    (B : Finset (Polynomial 𝕂)) (p x : (Polynomial 𝕂)) :
    ‖∑ z ∈ B, twist N mu M L a b ψ (x + p*z^3)‖ = ‖shortSum mu M L a b ψ B p x‖ := by
  have heq : ∑ z ∈ B, twist N mu M L a b ψ (x + p*z^3) =
      ψ (x - X^N) * shortSum mu M L a b ψ B p x := by
    rw [shortSum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [twist, show x + p*z^3 - X^N = x - X^N + p*z^3 by ring, hadd,
      show M*(x+p*z^3)+a = M*x+a + M*p*z^3 by ring,
      show L*(x+p*z^3)+b = L*x+b + L*p*z^3 by ring]
    simp only [mul_assoc]
  rw [heq, norm_mul, hψ, one_mul]

def AxisEstimate (N : ℕ) (S : Finset (Polynomial 𝕂)) (mu : (Polynomial 𝕂) → ℤ)
    (M L a b : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) (ε : ℝ) : Prop :=
  ∃ (I B : Finset (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ), B.Nonempty ∧
    (∀ p ∈ I, ∀ z ∈ B, (p*z^3).degree < N) ∧
    (∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2) ∧
    (∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b ρ p x‖ * ‖shortSum mu M L a b ψ B p x‖ ≤
      (B.card : ℝ) * (S.card * ε))

theorem twist_of_axes {N : ℕ} {S : Finset (Polynomial 𝕂)} {mu : (Polynomial 𝕂) → ℤ} {M L a b : (Polynomial 𝕂)} {ψ : (Polynomial 𝕂) → ℂ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) (hmu : IsMobius3 mu)
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) (hψ : ∀ u, ‖ψ u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : AxisEstimate N S mu M L a b ψ ε) :
    ‖((Fintype.card 𝕂 : ℂ)^N)⁻¹ * ∑ x ∈ S, twist N mu M L a b ψ x‖ ≤ ε + ε := by
  obtain ⟨I, B, ρ, hB, hd, he, hs⟩ := h
  apply normalize_box hS
  refine axis_transfer S I B (fun p z x => x + p*z^3) (weight M L a b ρ)
    (twist N mu M L a b ψ) hB hε (fun x _ => twist_bound hmu hψ x) ?_ ?_ he ?_
  · exact fun p hp z hz => monic_translate hS _ (hd p hp z hz)
  · intro p _ z _ x _
    obtain ⟨h₁, h₂⟩ := W_pair_shift M L x a b p z
    simp only [weight, h₁, h₂]
  · simp only [shortSum_norm N mu M L a b hadd hψ]
    exact hs

end Chowla02

namespace Chowla02

open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem fourier_expand (f : G → ℂ) (χ : AddChar G ℂ) :
    (∑ x : G, χ x * f x) * conj (∑ x : G, χ x * f x) =
      ∑ x : G, ∑ y : G, χ (x - y) * (f x * conj (f y)) := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, χ.map_sub_eq_div, div_eq_mul_inv, χ.inv_apply_eq_conj]
  ring

theorem fourier_parseval_unscaled (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖∑ x : G, χ x * f x‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp_rw [fourier_expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

theorem fourier_parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum, fourier_parseval_unscaled, sq, mul_assoc,
    inv_mul_cancel_left₀ hn]

end Chowla02

namespace Chowla02

open Polynomial Finset

def restrictTwist (N : ℕ) (ψ : (Polynomial 𝕂) → ℂ) (h0 : ψ 0 = 1)
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) : AddChar (degreeLT 𝕂 N) ℂ :=
  ⟨fun x => ψ x.val, h0, fun x y => hadd x.val y.val⟩

end Chowla02

namespace Chowla02

open Polynomial Module

variable {r k : ℕ} {U : Type*} [AddCommGroup U] [Module 𝕂 U]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_finrank (r : ℕ) :
    finrank 𝕂 (degreeLT 𝕂 r) = r := by
  rw [(degreeLTEquiv 𝕂 r).finrank_eq, Module.finrank_pi, Fintype.card_fin]

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_index_card {α : Type*} (I : Finset α)
    (u : I → degreeLT 𝕂 r) (hu : Function.Injective u)
    (H : degreeLT 𝕂 r →ₗ[𝕂] U) (y : U)
    (hk : k ≤ finrank 𝕂 H.range) (hI : ∀ i, H (u i) = y) :
    I.card ≤ (Fintype.card 𝕂) ^ (r - k) := by
  classical
  rcases I.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  let _ := boxFintype (𝕂 := 𝕂) r
  let _ : Module.Finite 𝕂 (degreeLT 𝕂 r) :=
    Module.Finite.equiv (degreeLTEquiv 𝕂 r).symm
  let _ : Fintype H.ker := Fintype.ofFinite _
  let v : I → H.ker := fun j =>
    ⟨u j - u ⟨i, hi⟩, LinearMap.mem_ker.mpr (by rw [map_sub, hI, hI, sub_self])⟩
  have hv : Function.Injective v := by
    intro j j' he
    have he' := congrArg Subtype.val he
    exact hu (sub_left_inj.mp he')
  have hr := H.finrank_range_add_finrank_ker
  rw [axis_finrank] at hr
  calc
    I.card = Fintype.card I := (Fintype.card_coe I).symm
    _ ≤ Fintype.card H.ker := Fintype.card_le_of_injective v hv
    _ = (Fintype.card 𝕂) ^ finrank 𝕂 H.ker := by
      rw [Module.card_eq_pow_finrank (K := 𝕂)]
    _ ≤ (Fintype.card 𝕂) ^ (r - k) := Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem monic_axis_fiber_card (I : Finset (Polynomial 𝕂))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (H : degreeLT 𝕂 r →ₗ[𝕂] U) (y : U)
    (hk : k ≤ finrank 𝕂 H.range)
    (hI : ∀ p, ∀ hp : p ∈ I, H (monicEquivDegreeLT r ⟨p, hmon p hp⟩) = y) :
    I.card ≤ (Fintype.card 𝕂) ^ (r - k) := by
  refine axis_index_card I (fun p => monicEquivDegreeLT r ⟨p.val, hmon p p.property⟩)
    ?_ H y hk (fun p => hI p p.property)
  intro p q he
  have hv := congrArg Subtype.val ((monicEquivDegreeLT r).injective he)
  exact Subtype.ext hv

theorem monic_axis_system_card (I : Finset (Polynomial 𝕂))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (Φ : Polynomial 𝕂 →ₗ[𝕂] U)
    (hk : k ≤ finrank 𝕂 (Φ.comp (degreeLT 𝕂 r).subtype).range)
    (hI : ∀ p ∈ I, Φ p = 0) :
    I.card ≤ (Fintype.card 𝕂) ^ (r - k) := by
  refine monic_axis_fiber_card I hmon _ (-Φ (X ^ r)) hk ?_
  intro p hp
  let u := monicEquivDegreeLT r ⟨p, hmon p hp⟩
  have hu : X ^ r + u.val = p :=
    congrArg Subtype.val ((monicEquivDegreeLT r).symm_apply_apply ⟨p, hmon p hp⟩)
  change Φ u.val = -Φ (X ^ r)
  exact eq_neg_of_add_eq_zero_right (by rw [← map_add, hu, hI p hp])

end Chowla02

namespace Chowla02

open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {ι : Type*}

noncomputable def coeffHat (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x

theorem coeffHat_sum (I : Finset ι) (w : ι → G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => ∑ i ∈ I, w i x) χ = ∑ i ∈ I, coeffHat (w i) χ := by
  simp only [coeffHat, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem coeffHat_sub (f g : G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => f x - g x) χ = coeffHat f χ - coeffHat g χ := by
  simp only [coeffHat, mul_sub, Finset.sum_sub_distrib]

theorem coeffHat_one_of_ne_zero {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    coeffHat (fun _ : G => 1) χ = 0 := by
  simp only [coeffHat, mul_one, AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, mul_zero]

theorem sparse_sum_norm_sq (I : Finset ι) (a : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ((I.filter fun i => a i ≠ 0).card : ℝ) ≤ A) :
    ‖∑ i ∈ I, a i‖ ^ 2 ≤ A * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let J := I.filter fun i => a i ≠ 0
  have he : ∑ i ∈ J, a i = ∑ i ∈ I, a i :=
    Finset.sum_filter_of_ne (fun _ _ hn => hn)
  calc
    _ = ‖∑ i ∈ J, a i‖ ^ 2 := by rw [he]
    _ ≤ (∑ i ∈ J, ‖a i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J a) 2
    _ ≤ (J.card : ℝ) * ∑ i ∈ J, ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A * ∑ i ∈ I, ‖a i‖ ^ 2 := by
      apply mul_le_mul hs _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        sq_nonneg _

theorem spectral_split (I : Finset ι) (w : ι → G → ℂ) (L : Finset (AddChar G ℂ))
    (g : G → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hlo : ∑ χ ∈ L, ‖coeffHat g χ‖ ^ 2 ≤ B)
    (hhi : ∀ χ : AddChar G ℂ, χ ∉ L →
      ((I.filter fun i => coeffHat (w i) χ ≠ 0).card : ℝ) ≤ A)
    (heq : ∀ χ : AddChar G ℂ, χ ∉ L → ‖coeffHat g χ‖ = ‖∑ i ∈ I, coeffHat (w i) χ‖) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, ‖g x‖ ^ 2) ≤
      B + A * ∑ i ∈ I, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖w i x‖ ^ 2 := by
  rw [← fourier_parseval]
  change ∑ χ : AddChar G ℂ, ‖coeffHat g χ‖ ^ 2 ≤ _
  rw [← Finset.sum_add_sum_compl L]
  refine add_le_add hlo ?_
  calc
    _ ≤ ∑ χ ∈ Lᶜ, A * (∑ i ∈ I, ‖coeffHat (w i) χ‖ ^ 2) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have he := Finset.mem_compl.mp hχ
      rw [heq χ he]
      exact sparse_sum_norm_sq I (fun i => coeffHat (w i) χ) hA (hhi χ he)
    _ ≤ ∑ χ : AddChar G ℂ, A * (∑ i ∈ I, ‖coeffHat (w i) χ‖ ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg hA (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [coeffHat, fourier_parseval]

theorem spectral_error_bound (I : Finset ι) (w : ι → G → ℂ) (L : Finset (AddChar G ℂ))
    (hzero : 0 ∈ L) {A B : ℝ} (hA : 0 ≤ A)
    (hlo : ∑ χ ∈ L, ‖coeffHat (fun x => 1 - ∑ i ∈ I, w i x) χ‖ ^ 2 ≤ B)
    (hhi : ∀ χ : AddChar G ℂ, χ ∉ L →
      ((I.filter fun i => coeffHat (w i) χ ≠ 0).card : ℝ) ≤ A) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, ‖1 - ∑ i ∈ I, w i x‖ ^ 2) ≤
      B + A * ∑ i ∈ I, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖w i x‖ ^ 2 := by
  refine spectral_split I w L _ hA hlo hhi ?_
  intro χ hχ
  have hn : χ ≠ 0 := fun h => hχ (h.symm ▸ hzero)
  rw [coeffHat_sub, coeffHat_one_of_ne_zero hn, zero_sub, norm_neg, coeffHat_sum]

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Finite-field linear phases and the six-block annihilator.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial Finset
open scoped Classical
noncomputable section

theorem hasChar (K : Type) [Field K] [Fintype K] : ∃ e : AddChar K ℂ, e ≠ 1 := by
  let : Nontrivial (AddChar K ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    ((Fintype.one_lt_card (α := K)).trans_eq AddChar.card_eq.symm)
  exact exists_ne 1

def standard (K : Type) [Field K] [Fintype K] := (hasChar K).choose

theorem standard_ne (K : Type) [Field K] [Fintype K] : standard K ≠ 1 :=
  (hasChar K).choose_spec

def charEquiv (K : Type) [Field K] [Fintype K] : K ≃ AddChar K ℂ :=
  Equiv.ofBijective (standard K).mulShift ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one (standard_ne K)),
      AddChar.card_eq.symm⟩)

section
variable (K : Type) [Field K] [Fintype K] {G : Type} [AddCommGroup G] [Module K G]

def lineChar (χ : AddChar G ℂ) (x : G) : AddChar K ℂ :=
  ⟨fun a => χ (a • x), by simp, fun a b => by rw [add_smul, χ.map_add_eq_mul]⟩

theorem charEquiv_add (a b : K) :
    charEquiv K (a+b) = charEquiv K a * charEquiv K b :=
  ((standard K).mulShift_mul a b).symm

theorem charEquiv_mul (a b : K) :
    charEquiv K (a*b) = (charEquiv K b).mulShift a := by
  rw [mul_comm]; exact ((standard K).mulShift_mulShift b a).symm

def phase (χ : AddChar G ℂ) : G →ₗ[K] K where
  toFun x := (charEquiv K).symm (lineChar K χ x)
  map_add' x y := by
    apply (charEquiv K).injective
    rw [charEquiv_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    ext a
    exact congrArg χ (smul_add a x y) |>.trans (χ.map_add_eq_mul _ _)
  map_smul' a x := by
    apply (charEquiv K).injective
    change charEquiv K _ = charEquiv K (a * (charEquiv K).symm (lineChar K χ x))
    rw [charEquiv_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    ext b
    change χ (b • a • x) = χ ((a*b) • x)
    rw [← mul_smul,mul_comm]

theorem phase_zero (χ : AddChar G ℂ) (x : G) :
    phase K χ x = 0 ↔ ∀ a : K, χ (a • x) = 1 := by
  rw [← (charEquiv K).injective.eq_iff]
  change charEquiv K ((charEquiv K).symm (lineChar K χ x)) = (standard K).mulShift 0 ↔ _
  rw [Equiv.apply_symm_apply,AddChar.mulShift_zero,AddChar.ext_iff]
  rfl

theorem phase_ker (χ : AddChar G ℂ) (x : G) (h : phase K χ x = 0) : χ x = 1 := by
  simpa using (phase_zero K χ x).mp h 1

theorem phase_of_invariant [Fintype G] (χ : AddChar G ℂ) (w : G → ℂ) (t : G)
    (hinv : ∀ a : K, ∀ x, w (x + a • t) = w x)
    (hne : (Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * w x ≠ 0) :
    phase K χ t = 0 := by
  have hs : ∑ x : G, χ x * w x ≠ 0 := right_ne_zero_of_mul hne
  apply (phase_zero K χ t).mpr
  intro a
  apply mul_left_cancel₀ hs
  rw [mul_one, sum_mul]
  calc
    _ = ∑ x : G, χ (x + a • t) * w (x + a • t) := by
      exact sum_congr rfl fun x _ => by rw [χ.map_add_eq_mul, hinv]; ring
    _ = _ := Equiv.sum_comp (Equiv.addRight (a • t)) (fun x => χ x * w x)
end
end

noncomputable def lowPart (N : ℕ) : (Polynomial 𝕂) →ₗ[𝕂] Polynomial.degreeLT 𝕂 N :=
  (degreeLTEquiv 𝕂 N).symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin N => lcoeff 𝕂 i.val)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem lowPart_eq {N : ℕ} {u : (Polynomial 𝕂)} (hu : u.degree < N) :
    (lowPart N u).val = u := by
  let p : Polynomial.degreeLT 𝕂 N := ⟨u, mem_degreeLT.mpr hu⟩
  change ((degreeLTEquiv 𝕂 N).symm (degreeLTEquiv 𝕂 N p)).val = _
  rw [LinearEquiv.symm_apply_apply]

noncomputable def axisMap {N : ℕ} (m : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    (Polynomial 𝕂) →ₗ[𝕂] (Fin m → 𝕂) :=
  LinearMap.pi (fun j : Fin m =>
    (phase 𝕂 χ).comp ((lowPart N).comp (LinearMap.mulRight 𝕂 (((X : (Polynomial 𝕂))^j.val) ^ 3))))

noncomputable def hankel {N : ℕ} (r m : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    Polynomial.degreeLT 𝕂 r →ₗ[𝕂] (Fin m → 𝕂) :=
  (axisMap m χ).comp (degreeLT 𝕂 r).subtype

noncomputable def boxWeight (N : ℕ) (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (p : (Polynomial 𝕂)) (x : Polynomial.degreeLT 𝕂 N) : ℂ := weight M L a b ρ p (X ^ N + x.val)

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem boxWeight_translate {N : ℕ}
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (p z : (Polynomial 𝕂))
    (hdeg : (p*z^3).degree < N) (u : Polynomial.degreeLT 𝕂 N) :
    boxWeight N M L a b ρ p (u + lowPart N (p*z^3)) = boxWeight N M L a b ρ p u := by
  obtain ⟨h₁, h₂⟩ := W_pair_shift M L (X ^ N + u.val) a b p z
  unfold boxWeight
  rw [Submodule.coe_add, lowPart_eq hdeg, ← add_assoc]
  unfold weight
  rw [h₁, h₂]

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axisMap_apply {N m : ℕ} (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (p : (Polynomial 𝕂)) (j : Fin m) :
    axisMap m χ p j = phase 𝕂 χ (lowPart N (p*((X : (Polynomial 𝕂))^j.val)^3)) := rfl

theorem support_axisMap {N m : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)] (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (p : (Polynomial 𝕂))
    (hdeg : ∀ z : (Polynomial 𝕂), z.degree < m → (p * z ^ 3).degree < N)
    (hne : (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT 𝕂 N, χ x * boxWeight N M L a b ρ p x ≠ 0) :
    axisMap m χ p = 0 := by
  funext j
  rw [axisMap_apply, Pi.zero_apply]
  have hz : ((X : (Polynomial 𝕂))^j.val).degree < ↑m := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  apply phase_of_invariant 𝕂 χ (boxWeight N M L a b ρ p) _ _ hne
  intro c x
  obtain ⟨u,rfl⟩ := cube_exists c
  have hz' := (degree_smul_le u ((X : Polynomial 𝕂)^j.val)).trans_lt hz
  have he : u^3 • (p * ((X : Polynomial 𝕂)^j.val)^3) =
      p * (u • ((X : Polynomial 𝕂)^j.val))^3 := by
    rw [smul_eq_C_mul,smul_eq_C_mul,C_pow,mul_pow,mul_left_comm]
  rw [← map_smul,he]
  exact boxWeight_translate M L a b ρ p _ (hdeg _ hz') x

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {N r m k : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)]

noncomputable def lowFrequencies (N r m k : ℕ) [Fintype (Polynomial.degreeLT 𝕂 N)] :
    Finset (AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :=
  univ.filter fun χ => χ = 0 ∨ Module.finrank 𝕂 (hankel r m χ).range < k

theorem sparse_axis_support (I : Finset (Polynomial 𝕂))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : (Polynomial 𝕂), z.degree < m → (p*z^3).degree < N)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (hχ : χ ∉ lowFrequencies N r m k) :
    (I.filter fun p => coeffHat (boxWeight N M L a b ρ p) χ ≠ 0).card ≤ (Fintype.card 𝕂)^(r-k) := by
  have hk : k ≤ Module.finrank 𝕂 (hankel r m χ).range := by
    exact le_of_not_gt (fun h => hχ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩))
  apply monic_axis_system_card _ (fun p hp => hmon p (mem_filter.mp hp).1) (axisMap m χ) hk
  intro p hp
  obtain ⟨hi, hne⟩ := mem_filter.mp hp
  exact support_axisMap χ M L a b ρ p (hdeg p hi) hne

theorem high_frequency_saving (I : Finset (Polynomial 𝕂))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : (Polynomial 𝕂), z.degree < m → (p*z^3).degree < N)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (k : ℕ) :
    let w := boxWeight N M L a b ρ
    let err := fun u => 1 - ∑ p ∈ I, w p u
    (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℝ)⁻¹ * (∑ u : Polynomial.degreeLT 𝕂 N, ‖err u‖ ^ 2) ≤
      (∑ χ ∈ lowFrequencies N r m k, ‖coeffHat err χ‖ ^ 2) +
        (Fintype.card 𝕂 : ℝ)^(r-k) * ∑ p ∈ I, (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℝ)⁻¹ * ∑ u : Polynomial.degreeLT 𝕂 N, ‖w p u‖ ^ 2 := by
  intro w err
  refine spectral_error_bound I w (lowFrequencies N r m k)
    (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩) (by positivity) le_rfl ?_
  intro χ hχ
  exact_mod_cast sparse_axis_support I hmon hdeg M L a b ρ χ hχ

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem energy_monic (S : Finset (Polynomial 𝕂)) (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (f : (Polynomial 𝕂) → ℝ) :
    (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x =
      (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℝ)⁻¹ * ∑ u : Polynomial.degreeLT 𝕂 N, f (X^N + u.val) := by
  have hcard := Fintype.card_congr (monicBoxEquiv hS)
  rw [Fintype.card_coe] at hcard
  rw [← sum_coe_sort S f]
  congr 1
  · rw [hcard]
  · exact ((monicBoxEquiv hS).symm.sum_comp (fun x : S => f x.val)).symm

theorem spectrum_to_cover {S : Finset (Polynomial 𝕂)}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (I : Finset (Polynomial 𝕂)) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : (Polynomial 𝕂), z.degree < m → (p*z^3).degree < N)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (k : ℕ) {ε : ℝ}
    (hspec :
      (∑ χ ∈ lowFrequencies N r m k, ‖coeffHat
        (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ^ 2) +
        (Fintype.card 𝕂 : ℝ)^(r-k) * (∑ p ∈ I, (S.card : ℝ)⁻¹ *
          ∑ x ∈ S, ‖weight M L a b ρ p x‖ ^ 2) ≤ ε ^ 2) :
    ∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2 := by
  have hpos : (0 : ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  apply (inv_mul_le_iff₀ hpos).mp
  rw [energy_monic S hS]
  simp_rw [energy_monic S hS] at hspec
  exact (high_frequency_saving I hmon hdeg M L a b ρ k).trans hspec

end Chowla02

namespace Chowla02

theorem annihilator_card_mul {G : Type} [AddCommGroup G] [Fintype G]
    (H : Finset G) (S : Finset (AddChar G ℂ)) (hH : H.Nonempty)
    (hS : ∀ χ ∈ S, ∀ x ∈ H, χ x = 1) : S.card * H.card ≤ Fintype.card G := by
  classical
  let f : G → ℂ := fun x => if x ∈ H then 1 else 0
  have hf : ∑ x : G, ‖f x‖ ^ 2 = (H.card : ℝ) := by
    calc
      _ = ∑ x : G, if x ∈ H then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ H <;> simp [f, hx]
      _ = _ := by
        rw [Finset.sum_ite_mem_eq H (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum (χ : AddChar G ℂ) (hχ : χ ∈ S) :
      ∑ x : G, χ x * f x = (H.card : ℂ) := by
    simp only [f, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem_eq H (fun x => χ x)]
    calc
      _ = ∑ _x ∈ H, (1 : ℂ) := Finset.sum_congr rfl (hS χ hχ)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  have hle : (S.card : ℝ) * H.card * H.card ≤ (Fintype.card G : ℝ) * H.card := by
    calc
      _ = ∑ _χ ∈ S, (H.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, sq]
      _ = ∑ χ ∈ S, ‖∑ x : G, χ x * f x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        rw [hsum χ hχ, Complex.norm_natCast]
      _ ≤ ∑ χ : AddChar G ℂ, ‖∑ x : G, χ x * f x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
      _ = _ := by rw [fourier_parseval_unscaled, hf]
  exact_mod_cast (mul_le_mul_iff_left₀ hpos).mp hle

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem degreeLT_card_three (j : ℕ) [Fintype (Polynomial.degreeLT 𝕂 j)] :
    Fintype.card (Polynomial.degreeLT 𝕂 j) = (Fintype.card 𝕂) ^ j := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv 𝕂 j).toEquiv,
    Fintype.card_fun, Fintype.card_fin]

omit [CharP 𝕂 3] in
theorem low_count {N L : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)]
    {ρ : Polynomial 𝕂} (hρ : ρ ≠ 0) (hdeg : ρ.natDegree + L ≤ N)
    (S : Finset (AddChar (Polynomial.degreeLT 𝕂 N) ℂ))
    (hS : ∀ χ ∈ S, ∀ x : Polynomial.degreeLT 𝕂 N,
      (∃ v : Polynomial 𝕂, v.degree < L ∧ x.val = ρ * v) → χ x = 1) :
    S.card ≤ (Fintype.card 𝕂) ^ (N - L) := by
  classical
  let _ := boxFintype (𝕂 := 𝕂) L
  have hmem (v : Polynomial.degreeLT 𝕂 L) :
      ρ * v.val ∈ Polynomial.degreeLT 𝕂 N := by
    rw [Polynomial.mem_degreeLT]
    by_cases hv : v.val = 0
    · rw [hv, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe N
    have hvd : v.val.natDegree < L :=
      (Polynomial.natDegree_lt_iff_degree_lt hv).mpr (Polynomial.mem_degreeLT.mp v.property)
    apply (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hρ hv)).mp
    exact Polynomial.natDegree_mul_le.trans_lt (by omega)
  let ι : Polynomial.degreeLT 𝕂 L → Polynomial.degreeLT 𝕂 N :=
    fun v => ⟨ρ * v.val, hmem v⟩
  have hinj : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ hρ (congrArg Subtype.val h))
  let H := Finset.univ.image ι
  have hcard : H.card = (Fintype.card 𝕂) ^ L := by
    rw [show H = Finset.univ.image ι by rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, degreeLT_card_three]
  have hne : H.Nonempty := Finset.univ_nonempty.image ι
  have htriv : ∀ χ ∈ S, ∀ x ∈ H, χ x = 1 := by
    intro χ hχ x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact hS χ hχ _ ⟨v.val, Polynomial.mem_degreeLT.mp v.property, rfl⟩
  have hle := annihilator_card_mul H S hne htriv
  rw [hcard, degreeLT_card_three] at hle
  apply (Nat.mul_le_mul_right_iff (show 0 < (Fintype.card 𝕂) ^ L by positivity)).mp
  rw [← pow_add, Nat.sub_add_cancel (show L ≤ N by omega)]
  exact hle

omit [CharP 𝕂 3] in
theorem low_count_short {N L k : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)]
    (hdeg : k + L ≤ N) (S : Finset (AddChar (Polynomial.degreeLT 𝕂 N) ℂ))
    (hS : ∀ χ ∈ S, ∃ ρ : Polynomial 𝕂, ρ ≠ 0 ∧ ρ.natDegree ≤ k ∧
      ∀ x : Polynomial.degreeLT 𝕂 N,
        (∃ v : Polynomial 𝕂, v.degree < L ∧ x.val = ρ * v) → χ x = 1) :
    S.card ≤ (Fintype.card 𝕂) ^ (k + 1 + (N - L)) := by
  classical
  let _ := boxFintype (𝕂 := 𝕂) (k + 1)
  let R := (Finset.univ : Finset (Polynomial.degreeLT 𝕂 (k + 1))).filter
    fun ρ => ρ.val ≠ 0
  let T (ρ : Polynomial.degreeLT 𝕂 (k + 1)) :=
    S.filter fun χ => ∀ x : Polynomial.degreeLT 𝕂 N,
      (∃ v : Polynomial 𝕂, v.degree < L ∧ x.val = ρ.val * v) → χ x = 1
  have hcov : S ⊆ R.biUnion T := by
    intro χ hχ
    obtain ⟨ρ, hρ, hd, ht⟩ := hS χ hχ
    have hm : ρ ∈ Polynomial.degreeLT 𝕂 (k + 1) :=
      Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt hρ).mp
        (Nat.lt_succ_of_le hd))
    exact Finset.mem_biUnion.mpr ⟨⟨ρ, hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, Finset.mem_filter.mpr ⟨hχ, ht⟩⟩
  have hc (ρ : Polynomial.degreeLT 𝕂 (k + 1)) (hρ : ρ ∈ R) :
      (T ρ).card ≤ (Fintype.card 𝕂) ^ (N - L) := by
    have hn : ρ.val ≠ 0 := (Finset.mem_filter.mp hρ).2
    have hd : ρ.val.natDegree < k + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hn).mpr (Polynomial.mem_degreeLT.mp ρ.property)
    exact low_count hn (by omega : ρ.val.natDegree + L ≤ N) (T ρ)
      (fun _ hχ => (Finset.mem_filter.mp hχ).2)
  have hR : R.card ≤ (Fintype.card 𝕂) ^ (k + 1) := by
    rw [← degreeLT_card_three (k + 1)]
    exact Finset.card_le_univ R
  calc
    _ ≤ (R.biUnion T).card := Finset.card_le_card hcov
    _ ≤ ∑ ρ ∈ R, (T ρ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ρ ∈ R, (Fintype.card 𝕂) ^ (N - L) := Finset.sum_le_sum hc
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, pow_add]
      exact Nat.mul_le_mul_right _ hR

end Chowla02

namespace Chowla02

open Polynomial Module

variable {r d k : ℕ} {U : Type*} [AddCommGroup U] [Module 𝕂 U]

noncomputable def shortShift (a : ℕ) (ha : d + a < r) :
    degreeLT 𝕂 (d + 1) →ₗ[𝕂] degreeLT 𝕂 r :=
  LinearMap.codRestrict (degreeLT 𝕂 r)
    ((LinearMap.mulRight 𝕂 ((X : Polynomial 𝕂) ^ a)).comp
      (degreeLT 𝕂 (d + 1)).subtype) (by
        intro p
        apply mem_degreeLT.mpr
        change (p.val * X ^ a).degree < ↑r
        by_cases hp : p.val = 0
        · simp [hp]
        have hdeg : p.val.natDegree < d + 1 :=
          (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
        apply degree_le_natDegree.trans_lt
        apply WithBot.coe_lt_coe.mpr
        change (p.val * X ^ a).natDegree < r
        apply natDegree_mul_le.trans_lt
        rw [natDegree_X_pow]
        omega)

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem short_common_kernel (Φ : Polynomial 𝕂 →ₗ[𝕂] U) (A : Finset ℕ)
    (hshift : ∀ a ∈ A, d + a < r)
    (hcost : A.card * finrank 𝕂 (Φ.comp (degreeLT 𝕂 r).subtype).range ≤ d) :
    ∃ ρ : Polynomial 𝕂, ρ ≠ 0 ∧ ρ.natDegree ≤ d ∧
      ∀ a ∈ A, Φ (ρ * X ^ a) = 0 := by
  let H := Φ.comp (degreeLT 𝕂 r).subtype
  let _ : Module.Finite 𝕂 (degreeLT 𝕂 r) :=
    Module.Finite.equiv (degreeLTEquiv 𝕂 r).symm
  let _ : Module.Finite 𝕂 (degreeLT 𝕂 (d + 1)) :=
    Module.Finite.equiv (degreeLTEquiv 𝕂 (d + 1)).symm
  let T : degreeLT 𝕂 (d + 1) →ₗ[𝕂] (A → H.range) :=
    LinearMap.pi fun a : A =>
      H.rangeRestrict.comp (shortShift a.val (hshift a.val a.property))
  have hdim : finrank 𝕂 (A → H.range) <
      finrank 𝕂 (degreeLT 𝕂 (d + 1)) := by
    rw [axis_finrank, Module.finrank_pi_fintype]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      using Nat.lt_succ_of_le hcost
  obtain ⟨ρ, hρ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  have hp : ρ.val ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨ρ.val, hp, Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hp).mpr
    (mem_degreeLT.mp ρ.property)), ?_⟩
  intro a ha
  have he := congrFun (LinearMap.mem_ker.mp hρ) ⟨a, ha⟩
  exact congrArg (fun z : H.range => z.val) he

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem six_block_kernel (Φ : Polynomial 𝕂 →ₗ[𝕂] U)
    (hk : finrank 𝕂 (Φ.comp (degreeLT 𝕂 r).subtype).range < k)
    (hr : 6 * k + 3 ≤ r) :
    ∃ ρ : Polynomial 𝕂, ρ ≠ 0 ∧ ρ.natDegree ≤ 6 * k ∧
      ∀ a ∈ ({0, 1, 2, r - 6 * k - 3, r - 6 * k - 2, r - 6 * k - 1} : Finset ℕ),
        Φ (ρ * X ^ a) = 0 := by
  apply short_common_kernel (r := r)
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · exact Nat.mul_le_mul Finset.card_le_six hk.le

theorem six_block_cover {m i : ℕ} (hr : 6 * k + 3 ≤ r)
    (hq : r - 6 * k - 3 ≤ 3 * m) (hi : i < 3 * m + (r - 6 * k - 3)) :
    ∃ a ∈ ({0, 1, 2, r - 6 * k - 3, r - 6 * k - 2, r - 6 * k - 1} : Finset ℕ),
      ∃ j : Fin m, i = a + 3 * j.val := by
  by_cases h : i < 3 * m
  · refine ⟨i % 3, ?_, ⟨i / 3, by omega⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · exact (Nat.mod_add_div i 3).symm
  · let q := r - 6 * k - 3
    refine ⟨q + (i - q) % 3, ?_, ⟨(i - q) / 3, by unfold q; omega⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold q
      omega
    · change i = q + (i - q) % 3 + 3 * ((i - q) / 3)
      rw [add_assoc, Nat.mod_add_div]
      omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem short_kernel_box {m : ℕ}
    (ξ : Polynomial 𝕂 →ₗ[𝕂] U)
    (Φ : Polynomial 𝕂 →ₗ[𝕂] (Fin m → U))
    (hΦ : ∀ p (j : Fin m), Φ p j = ξ (p * (X ^ j.val) ^ 3))
    (hk : finrank 𝕂 (Φ.comp (degreeLT 𝕂 r).subtype).range < k)
    (hr : 6 * k + 3 ≤ r) (hq : r - 6 * k - 3 ≤ 3 * m) :
    ∃ ρ : Polynomial 𝕂, ρ ≠ 0 ∧ ρ.natDegree ≤ 6 * k ∧
      ∀ v : Polynomial 𝕂, v.degree < ↑(3 * m + (r - 6 * k - 3)) →
        ξ (ρ * v) = 0 := by
  obtain ⟨ρ, hρ, hd, hall⟩ := six_block_kernel Φ hk hr
  have hmono (i : ℕ) (hi : i < 3 * m + (r - 6 * k - 3)) :
      ξ (ρ * X ^ i) = 0 := by
    obtain ⟨a, ha, j, rfl⟩ := six_block_cover hr hq hi
    rw [pow_add, ← mul_assoc, Nat.mul_comm 3 j.val, pow_mul, ← hΦ, hall a ha]
    rfl
  refine ⟨ρ, hρ, hd, ?_⟩
  intro v hv
  by_cases hv₀ : v = 0
  · rw [hv₀, mul_zero, map_zero]
  have hv' : v.natDegree < 3 * m + (r - 6 * k - 3) :=
    (natDegree_lt_iff_degree_lt hv₀).mpr hv
  rw [v.as_sum_range_C_mul_X_pow' hv', Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hmono i (Finset.mem_range.mp hi), smul_zero]

end Chowla02

namespace Chowla02

open Polynomial Finset

variable {N r m k : ℕ}

def dualLength (r m k : ℕ) : ℕ := 3*m + (r-6*k-3)

theorem low_annihilator (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hk : Module.finrank 𝕂 (hankel r m χ).range < k) :
    ∃ ρ : (Polynomial 𝕂), ρ ≠ 0 ∧ ρ.natDegree ≤ 6*k ∧ ∀ x : Polynomial.degreeLT 𝕂 N,
      (∃ v : (Polynomial 𝕂), v.degree < dualLength r m k ∧ x.val = ρ*v) → χ x = 1 := by
  obtain ⟨ρ, hρ, hd, he⟩ := short_kernel_box ((phase 𝕂 χ).comp (lowPart N))
    (axisMap m χ) (fun p j => axisMap_apply χ p j) hk hr hm
  refine ⟨ρ, hρ, hd, ?_⟩
  rintro x ⟨v, hv, hx⟩
  apply phase_ker 𝕂 χ x
  have heq : lowPart N (ρ*v) = x := by
    apply Subtype.ext
    rw [← hx, lowPart_eq (mem_degreeLT.mp x.property)]
  rw [← heq]
  exact he v hv

theorem low_member [Fintype (Polynomial.degreeLT 𝕂 N)] (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (hχ : χ ∈ lowFrequencies N r m k) :
    ∃ ρ : (Polynomial 𝕂), ρ ≠ 0 ∧ ρ.natDegree ≤ 6*k ∧ ∀ x : Polynomial.degreeLT 𝕂 N,
      (∃ v : (Polynomial 𝕂), v.degree < dualLength r m k ∧ x.val = ρ*v) → χ x = 1 := by
  classical
  rcases (mem_filter.mp hχ).2 with rfl | h
  · exact ⟨1, one_ne_zero, by simp, fun _ _ => rfl⟩
  · exact low_annihilator χ hr hm h

theorem low_card [Fintype (Polynomial.degreeLT 𝕂 N)] (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hn : N ≤ 3*m+r) (hu : 3*m+r ≤ N+2) :
    (lowFrequencies (𝕂 := 𝕂) N r m k).card ≤ (Fintype.card 𝕂) ^ (12*k+4) := by
  have hd : 6*k + dualLength r m k ≤ N := by unfold dualLength; omega
  refine (low_count_short hd _ (low_member hr hm)).trans ?_
  apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
  unfold dualLength
  omega

end Chowla02

namespace Chowla02

open Finset Polynomial
open scoped Classical

variable {N n d e r m k : ℕ}

theorem cover_from_local_frequency_bounds [Fintype (Polynomial.degreeLT 𝕂 N)]
    (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hn : N ≤ 3*m+r) (hu : 3*m+r ≤ N+2)
    {S : Finset (Polynomial 𝕂)} (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (I : Finset (Polynomial 𝕂)) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : (Polynomial 𝕂), z.degree < m → (p*z^3).degree < N)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) {ε α β : ℝ}
    (hα : ∀ χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ,
      (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : Polynomial.degreeLT 𝕂 N,
        (∃ v : (Polynomial 𝕂), v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) →
      ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ≤ α)
    (hβ : ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b ρ p x‖^2 ≤ β)
    (hsave : (Fintype.card 𝕂 : ℝ)^(12*k+4) * α^2 + (Fintype.card 𝕂 : ℝ)^(r-k) * β ≤ ε^2) :
    ∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2 := by
  apply spectrum_to_cover hS I hmon hdeg M L a b ρ k
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hβ (by positivity))) hsave
  refine (sum_le_card_nsmul _ _ (α ^ 2) (fun χ hχ => ?_)).trans ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (hα χ (low_member hr hm χ hχ)) 2
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg α)
    exact_mod_cast low_card (𝕂 := 𝕂) (N := N) hr hm hn hu

theorem axis_estimate_from_spectrum
    (H : Window n d e r) (hr : 6*k+3 ≤ r)
    [Fintype (Polynomial.degreeLT 𝕂 (n-d-e))]
    {S : Finset (Polynomial 𝕂)} (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (mu : (Polynomial 𝕂) → ℤ) (M L a b : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ)
    (I B : Finset (Polynomial 𝕂)) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hB : B.Nonempty) (hshort : ∀ z ∈ B, z.degree < Window.m n d e r)
    (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) {ε α β : ℝ}
    (hα : ∀ χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ,
      (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
        (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) k ∧ x.val = q*v) → χ x = 1) →
      ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight (n-d-e) M L a b ρ p u) χ‖ ≤ α)
    (hβ : ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b ρ p x‖^2 ≤ β)
    (hsave : (Fintype.card 𝕂 : ℝ)^(12*k+4) * α^2 + (Fintype.card 𝕂 : ℝ)^(r-k) * β ≤ ε^2)
    (hlocal : ∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b ρ p x‖ * ‖shortSum mu M L a b ψ B p x‖ ≤
      (B.card : ℝ) * (S.card * ε)) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  have hd (p : (Polynomial 𝕂)) (hp : p ∈ I) (z : (Polynomial 𝕂)) (hz : z.degree < Window.m n d e r) :
      (p*z^3).degree < ↑(n-d-e) := H.shift_degree (hmon p hp).2 hz
  obtain ⟨_, _, hn, hu, _, _⟩ := H.rounding
  have hbudget := H.budget
  have hm : r - 6*k - 3 ≤ 3 * Window.m n d e r := by omega
  exact ⟨I, B, ρ, hB, fun p hp z hz => hd p hp z (hshort z hz),
    cover_from_local_frequency_bounds hr hm hn hu hS I hmon hd M L a b ρ hα hβ hsave, hlocal⟩

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Affine fibre transforms and Frobenius coordinates.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

noncomputable def normalizedHit (A : G →+ H) (b : H) (x : G) : ℂ :=
  if A x + b = 0 then (Fintype.card H : ℂ) else 0

theorem coeffHat_hit (A : G →+ H) (b : H) (χ : AddChar G ℂ) :
    coeffHat (normalizedHit A b) χ =
      ∑ η : AddChar H ℂ, if χ + η.compAddMonoidHom A = 0 then η b else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ η : AddChar H ℂ,
          (χ + η.compAddMonoidHom A) x * η b := by
      unfold coeffHat
      refine congrArg ((Fintype.card G : ℂ)⁻¹ * ·) ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      have he : normalizedHit A b x = ∑ η : AddChar H ℂ, η (A x + b) :=
        (AddChar.sum_apply_eq_ite (A x + b)).symm
      rw [he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, η.map_add_eq_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.sum_mul, AddChar.sum_eq_ite]
      split
      · rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      · rw [zero_mul, mul_zero]

end Chowla02

namespace Chowla02

open Polynomial

noncomputable def Wlinear (p : (Polynomial 𝕂)) : (Polynomial 𝕂) →ₗ[𝕂] (Polynomial 𝕂) :=
  (LinearMap.mulLeft 𝕂 p).comp (hasseDeriv 1) -
    LinearMap.mulLeft 𝕂 (hasseDeriv 1 p)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Wlinear_apply (p v : (Polynomial 𝕂)) : Wlinear p v = W p v := rfl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_variation (p M x a v : (Polynomial 𝕂)) :
    W (M * p) (M * (x + v) + a) = M ^ 2 * W p v + W (M * p) (M * x + a) := by
  simp only [W, hasseDeriv_one, map_add, derivative_mul]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem jet_derivative_cube (u : (Polynomial 𝕂)) : derivative (u ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero 𝕂 3, map_zero, zero_mul, zero_mul]

variable {N L r k ℓ : ℕ} {p ρ u w : (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem jet_mul_degree {f g : (Polynomial 𝕂)} {b c : ℕ}
    (hf : f.natDegree + b ≤ c) (hg : g.degree < b) :
    (f * g).degree < c := by
  by_cases hg₀ : g = 0
  · simp [hg₀]
  have hg' : g.natDegree < b := (natDegree_lt_iff_degree_lt hg₀).mpr hg
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (f * g).natDegree < c
  exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_left hg' _).trans_le hf)

end Chowla02

namespace Chowla02

open Polynomial
open scoped Classical

variable {N : ℕ} {Z Y : (Polynomial 𝕂)}

noncomputable def residue3 {Z : (Polynomial 𝕂)} (hZ : Z.Monic) : (Polynomial 𝕂) →ₗ[𝕂] Polynomial.degreeLT 𝕂 Z.natDegree :=
  LinearMap.codRestrict (degreeLT 𝕂 Z.natDegree) (modByMonicHom Z) (by
    intro f
    apply mem_degreeLT.mpr
    rw [← degree_eq_natDegree hZ.ne_zero]
    exact degree_modByMonic_lt f hZ)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem residue3_zero (hZ : Z.Monic) (f : (Polynomial 𝕂)) : residue3 hZ f = 0 ↔ Z ∣ f := by
  rw [← modByMonic_eq_zero_iff_dvd hZ]
  exact Subtype.ext_iff

noncomputable def witnessWeight (Z Y : (Polynomial 𝕂)) (_p C₁ C₂ : (Polynomial 𝕂)) : ℂ :=
  if Z ∣ C₁ ∧ Y ∣ C₂ then (Fintype.card 𝕂 : ℂ) ^ (Z.natDegree + Y.natDegree) else 0

noncomputable def pairTarget (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : (Polynomial 𝕂)) :
    Polynomial.degreeLT 𝕂 Z.natDegree × Polynomial.degreeLT 𝕂 Y.natDegree :=
  (residue3 hZ (W (M*p) (M*X^N+a)), residue3 hY (W (L*p) (L*X^N+b)))

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem pair_card [Fintype (Polynomial.degreeLT 𝕂 Z.natDegree)] [Fintype (Polynomial.degreeLT 𝕂 Y.natDegree)] :
    Fintype.card (Polynomial.degreeLT 𝕂 Z.natDegree × Polynomial.degreeLT 𝕂 Y.natDegree) = (Fintype.card 𝕂)^(Z.natDegree + Y.natDegree) := by
  rw [Fintype.card_prod, degreeLT_card_three, degreeLT_card_three, pow_add]

noncomputable def witnessMap (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂)) :
    Polynomial.degreeLT 𝕂 N →ₗ[𝕂] (Polynomial.degreeLT 𝕂 Z.natDegree × Polynomial.degreeLT 𝕂 Y.natDegree) :=
  let F := (Wlinear p).comp (degreeLT 𝕂 N).subtype
  ((residue3 hZ).comp ((LinearMap.mulLeft 𝕂 (M^2)).comp F)).prod
    ((residue3 hY).comp ((LinearMap.mulLeft 𝕂 (L^2)).comp F))

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem witnessMap_apply (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂)) (u : Polynomial.degreeLT 𝕂 N) :
    witnessMap N hZ hY p M L u =
      (residue3 hZ (M^2 * W p u.val), residue3 hY (L^2 * W p u.val)) := by
  rw [← Wlinear_apply]
  rfl

theorem pair_zero_iff (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : (Polynomial 𝕂)) (u : Polynomial.degreeLT 𝕂 N) :
    witnessMap N hZ hY p M L u + pairTarget N hZ hY p M L a b = 0 ↔
      Z ∣ W (M*p) (M * (X^N + u.val) + a) ∧
      Y ∣ W (L*p) (L * (X^N + u.val) + b) := by
  rw [witnessMap_apply, pairTarget, W_variation, W_variation,
    ← residue3_zero hZ, ← residue3_zero hY, map_add, map_add]
  exact Prod.ext_iff

variable [Fintype (Polynomial.degreeLT 𝕂 Z.natDegree)] [Fintype (Polynomial.degreeLT 𝕂 Y.natDegree)]

theorem boxWeight_eq_hit (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : (Polynomial 𝕂)) :
    boxWeight N M L a b (witnessWeight Z Y) p =
      normalizedHit (witnessMap N hZ hY p M L).toAddMonoidHom
        (pairTarget N hZ hY p M L a b) := by
  funext u
  unfold boxWeight weight witnessWeight normalizedHit
  simp only [LinearMap.toAddMonoidHom_coe, pair_zero_iff, pair_card, Nat.cast_pow]

end Chowla02

namespace Chowla02
open Polynomial

variable {N m n d e r : ℕ} {Z Y p : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {N n d e m r : ℕ} {Z Y p : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

noncomputable def offZero (A : G →+ H) (b : H) (χ : AddChar G ℂ) : ℂ :=
  ∑ η ∈ (univ : Finset (AddChar H ℂ)).erase 0,
    if χ + η.compAddMonoidHom A = 0 then η b else 0

theorem coeffHat_hit_split (A : G →+ H) (b : H) (χ : AddChar G ℂ) :
    coeffHat (normalizedHit A b) χ =
      coeffHat (fun _ : G => 1) χ + offZero A b χ := by
  have hmain : coeffHat (fun _ : G => 1) χ = if χ = 0 then 1 else 0 := by
    by_cases he : χ = 0
    · subst χ
      have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [coeffHat, hn]
    · rw [coeffHat_one_of_ne_zero he, ite_eq_right he]
  have hzero : (0 : AddChar H ℂ).compAddMonoidHom A = 0 :=
    AddChar.eq_zero_iff.mpr fun _ => rfl
  rw [coeffHat_hit, ← add_sum_erase _ _ (mem_univ (0 : AddChar H ℂ)), hzero, add_zero,
    AddChar.zero_apply, hmain]
  rfl

theorem coeffHat_scale (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => c * f x) χ = c * coeffHat f χ := by
  unfold coeffHat
  rw [mul_left_comm c, mul_sum _ _ c]
  congr 1
  exact sum_congr rfl fun x _ => mul_left_comm (χ x) c (f x)

noncomputable def dualRemainder {N : ℕ} (p M L a b : (Polynomial 𝕂)) (j : (MonPair 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) : ℂ :=
  let _ := boxFintype (𝕂 := 𝕂) j.1.val.natDegree
  let _ := boxFintype (𝕂 := 𝕂) j.2.val.natDegree
  offZero (witnessMap N j.1.property j.2.property p M L).toAddMonoidHom
    (pairTarget N j.1.property j.2.property p M L a b) χ

noncomputable def pairMixture (J : Finset (MonPair 𝕂)) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ)
    (p C₁ C₂ : (Polynomial 𝕂)) : ℂ :=
  ∑ j ∈ J, c p j * witnessWeight j.1.val j.2.val p C₁ C₂

theorem coeffHat_pairMixture {N : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)] (J : Finset (MonPair 𝕂))
    (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ) (p M L a b : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    coeffHat (boxWeight N M L a b (pairMixture J c) p) χ =
      (∑ j ∈ J, c p j) * coeffHat (fun _ : Polynomial.degreeLT 𝕂 N => 1) χ +
      ∑ j ∈ J, c p j * dualRemainder p M L a b j χ := by
  let w (j : (MonPair 𝕂)) := boxWeight N M L a b (witnessWeight j.1.val j.2.val) p
  change coeffHat (fun x => ∑ j ∈ J, c p j * w j x) χ = _
  rw [coeffHat_sum J (fun j x => c p j * w j x), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  let _ := boxFintype (𝕂 := 𝕂) j.1.val.natDegree
  let _ := boxFintype (𝕂 := 𝕂) j.2.val.natDegree
  rw [coeffHat_scale, ← mul_add]
  unfold w
  rw [boxWeight_eq_hit N j.1.property j.2.property, coeffHat_hit_split]
  rfl

theorem mixture_error {N : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)] (I : Finset (Polynomial 𝕂)) (J : Finset (MonPair 𝕂))
    (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ) (hc : ∑ p ∈ I, ∑ j ∈ J, c p j = 1)
    (M L a b : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u) χ =
      -(∑ p ∈ I, ∑ j ∈ J, c p j * dualRemainder p M L a b j χ) := by
  rw [coeffHat_sub, coeffHat_sum]
  simp_rw [coeffHat_pairMixture]
  rw [sum_add_distrib, ← sum_mul, hc, one_mul]
  ring

end Chowla02

namespace Chowla02
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem coeffHat_l1_bound (f : G → ℂ) (χ : AddChar G ℂ) :
    ‖coeffHat f χ‖ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖f u‖ := by
  rw [coeffHat, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul, χ.norm_apply, one_mul] using norm_sum_le univ (fun u => χ u * f u)

variable {N : ℕ} [Fintype (Polynomial.degreeLT 𝕂 N)]

theorem mixture_truncate (I : Finset (Polynomial 𝕂)) (J : Finset (MonPair 𝕂))
    (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ) (hc : ∑ p ∈ I, ∑ j ∈ J, c p j = 1)
    (M L a b : (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    {α γ : ℝ}
    (hdual : ‖∑ p ∈ I, ∑ j ∈ J, c p j * dualRemainder p M L a b j χ‖ ≤ α)
    (hcut : (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℝ)⁻¹ *
      ∑ u : Polynomial.degreeLT 𝕂 N, ‖(∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u) -
        ∑ p ∈ I, boxWeight N M L a b ρ p u‖ ≤ γ) :
    ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ≤ α + γ := by
  let f (u : Polynomial.degreeLT 𝕂 N) := ∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u
  let g (u : Polynomial.degreeLT 𝕂 N) := ∑ p ∈ I, boxWeight N M L a b ρ p u
  have h₁ : ‖coeffHat (fun u => 1 - f u) χ‖ ≤ α := by
    unfold f
    rw [mixture_error I J c hc, norm_neg]
    exact hdual
  have h₂ := (coeffHat_l1_bound (fun u => f u - g u) χ).trans hcut
  rw [coeffHat_sub] at h₁ h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coeffHat f χ) _).trans (add_le_add h₁ h₂)

end Chowla02

namespace Chowla02
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem quad_abs_le_one (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

theorem quad_remove_square (f g : F → F) (D : Finset F)
    (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| + D.card := by
  let e := fun x => (quadraticChar F (f x * (g x)^2) : ℝ) - quadraticChar F (f x)
  have he (x : F) (hx : g x ≠ 0) : e x = 0 := by
    simp only [e, map_mul, quadraticChar_sq_one' hx, mul_one, sub_self]
  have he' : ∑ x : F, e x = ∑ x ∈ D, e x :=
    (sum_subset (subset_univ D) fun x _ hx => he x fun hg => hx (hD x hg)).symm
  have hb : |∑ x : F, e x| ≤ (D.card : ℝ) := by
    rw [he']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : F) (_ : x ∈ D) : |e x| ≤ 1 := by
      by_cases hx : g x = 0
      · simpa [e, hx] using quad_abs_le_one (f x)
      simp [he x hx]
    simpa using sum_le_card_nsmul D (fun x => |e x|) 1 hpt
  have hid : ∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ) =
      (∑ x : F, (quadraticChar F (f x) : ℝ)) + ∑ x : F, e x := by
    unfold e
    rw [sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end Chowla02

namespace Chowla02
open Polynomial Finset

noncomputable def pack3 (a b c : (Polynomial 𝕂)) := a^3 + X*b^3 + X^2*c^3

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem packed_deriv (a b c : Polynomial 𝕂) :
    derivative (pack3 a b c) = b^3 + 2*X*c^3 := by
  simp only [pack3,map_add,jet_derivative_cube,derivative_mul,derivative_X]
  rw [derivative_pow,map_natCast]
  norm_num

theorem packed_W (a b c d e f : Polynomial 𝕂) :
    W (pack3 a b c) (pack3 d e f) =
      pack3 (a*e-b*d) (c*d-a*f) (b*f-c*e) := by
  have ht : (3 : Polynomial 𝕂) = 0 := by simpa using CharP.cast_eq_zero (Polynomial 𝕂) 3
  rw [W,hasseDeriv_one,packed_deriv,packed_deriv]
  simp only [pack3,sub_pow_char (p := 3),mul_pow]
  linear_combination X*(a^3*f^3-c^3*d^3)*ht

theorem primitive_pack_exists (z₀ z₁ z₂ : (Polynomial 𝕂))
    (hz : ∀ d : (Polynomial 𝕂), d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) :
    ∃ L K : (Polynomial 𝕂), W L K = pack3 z₀ z₁ z₂ := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  obtain ⟨B, _, he₀, he₁, he₂, _, _⟩ := T.2.2.2 (Polynomial 𝕂) z₀ z₁ z₂ hz
  refine ⟨pack3 (B 0 1) (B 1 1) (B 2 1), pack3 (B 0 2) (B 1 2) (B 2 2), ?_⟩
  have he := packed_W (B 0 1) (B 1 1) (B 2 1) (B 0 2) (B 1 2) (B 2 2)
  rw [he₀, he₁, he₂] at he
  exact he

end Chowla02

namespace Chowla02

open Polynomial UniqueFactorizationMonoid
open scoped Classical

omit [CharP 𝕂 3] in
theorem pellet_support_eq {f : (Polynomial 𝕂)} (hf : f ≠ 0) :
    FqtBezoutUnitsAndProgressionAvgAux.primes f = (normalizedFactors f).toFinset := by
  ext p
  rw [FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hf, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff hf]
  exact and_left_comm

variable {mu : (Polynomial 𝕂) → ℤ}

omit [CharP 𝕂 3] in
theorem mu_eq_fqtPellet_all (hmu : IsMobius3 mu) (f : (Polynomial 𝕂)) :
    mu f = FqtPellet.mu f := by
  unfold FqtPellet.mu
  by_cases hs : Squarefree f
  · have hn := hs.ne_zero
    have hd := (squarefree_iff_nodup_normalizedFactors hn).mp hs
    rw [ite_eq_left hs, ((hmu f).2 hn).1 hs, pellet_support_eq hn,
      Multiset.toFinset_card_of_nodup hd]
  · rw [ite_eq_right hs]
    by_cases hf : f = 0
    · exact (hmu f).1 hf
    · exact ((hmu f).2 hf).2 hs

theorem mu_eq_fqtPellet (hmu : IsMobius3 mu) :
    ∀ f : (Polynomial 𝕂), f.Monic → mu f = FqtPellet.mu f :=
  fun f _ => mu_eq_fqtPellet_all hmu f

end Chowla02

namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem second_linear_exact (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) :
    (∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)) =
      1 + (Fintype.card K : ℂ) * (((nz K).filter fun v => b*v^2 = -κ).card - (1:ℂ)) := by
  let z (v : K) := κ / v + b*v
  have hre (s : K) (hs : s ∈ nz K) :
      ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t) = ∑ v ∈ nz K, ψ (z v / s) := by
    have hs0 : s ≠ 0 := (mem_filter.mp hs).2
    refine sum_bij (fun t _ => s*t) ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, mul_ne_zero hs0 (mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ h => mul_left_cancel₀ hs0 h
    · intro v hv
      exact ⟨v/s, mem_filter.mpr ⟨mem_univ _, div_ne_zero (mem_filter.mp hv).2 hs0⟩,
        mul_div_cancel₀ _ hs0⟩
    · intro t ht
      have ht0 : t ≠ 0 := (mem_filter.mp ht).2
      unfold z
      congr 1
      field_simp
  have hn : ((nz K).card : ℂ) = Fintype.card K - (1:ℂ) := by
    have he : nz K = univ.erase (0 : K) := by ext; simp [nz]
    rw [he, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hpt (v : K) (hv : v ∈ nz K) : (∑ s ∈ nz K, ψ (z v / s)) =
      (if b*v^2 = -κ then (Fintype.card K : ℂ) else 0) - 1 := by
    have hv0 : v ≠ 0 := (mem_filter.mp hv).2
    have hiff : z v = 0 ↔ b*v^2 = -κ := by
      unfold z
      field_simp
      constructor <;> intro h <;> linear_combination h
    by_cases h : z v = 0
    · simp [h, hiff.mp h, hn]
    · rw [ite_eq_right (mt hiff.mpr h),
        unpunct ψ hp (fun s => z v / s) (scalInv _ h) (by simp), zero_sub]
  rw [sum_congr rfl hre, sum_comm, sum_congr rfl hpt, sum_sub_distrib, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hn]
  ring

theorem second_linear_bound (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) (hb : b ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)‖ ≤
      (Fintype.card K : ℝ) + 1 := by
  let E := (nz K).filter fun v => b*v^2 = -κ
  have hc : E.card ≤ 2 := by
    by_cases he : E.Nonempty
    · obtain ⟨v, hv⟩ := he
      have hev (u : K) (hu : u ∈ E) : b*u^2 = -κ := (mem_filter.mp hu).2
      refine le_trans (card_le_card (t := ({v,-v} : Finset K)) ?_) card_le_two
      intro u hu
      simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb
        ((hev u hu).trans (hev v hv).symm)))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hnorm : ‖(E.card : ℂ) - 1‖ ≤ 1 := by
    have hr : (E.card : ℝ) ≤ 2 := by exact_mod_cast hc
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) E.card], by linarith⟩
  rw [second_linear_exact ψ hp κ b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_natCast, add_comm (1 : ℝ)]
  exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hnorm) le_rfl

theorem torus_uniform [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a b : K) (hκ : κ ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + a*s + b*t)‖ ≤
      4 * (Fintype.card K : ℝ) := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero]
    exact (oneSide ψ hp κ a hκ).trans (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)])
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, add_zero]
    refine (second_linear_bound ψ hp κ b hb).trans ?_
    have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    linarith
  exact fullBound ψ hp κ a b hκ ha hb

end Chowla02

end PureThree
end
