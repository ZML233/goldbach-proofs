import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Differences

section
/-
SPDX-License-Identifier: Apache-2.0
A short-period estimate and the Pellet character product.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

variable {m t W d r s : ℕ}

theorem diffDegreeBudget (ht : t ≤ m) (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m) :
    W/4 + (m+(m-t)-d) + (W/8+W/8) + (d+1)/2 ≤ m+(m-t) := by
  omega

theorem diffCost (hr : 0 < r) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m)
    {K : ℝ} (hk : 0 ≤ K) (hc : ((2:ℝ)^s+1)*K ≤ (Fintype.card 𝕂)^(W/8)) :
    ((Fintype.card 𝕂 : ℝ)^(W/(8*r)))^(2*r) *
      ((Fintype.card 𝕂)^(m+(m-t)-d) * (2^s+(Fintype.card 𝕂)^(m/(4*r))) * K * Real.sqrt ((Fintype.card 𝕂)^d)) ≤
      (Fintype.card 𝕂)^m * (Fintype.card 𝕂)^(m-t) := by
  have he : m/(4*r) ≤ W/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2 * (m/(4*r) * (4*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  have hd : ((2:ℝ)^s+(Fintype.card 𝕂)^(m/(4*r))) * K ≤ (Fintype.card 𝕂)^(W/8+W/8) := by
    have hi : (1:ℝ) ≤ (Fintype.card 𝕂)^(W/8) := one_le_pow₀ (card_one 𝕂).le
    calc
      _ ≤ ((2:ℝ)^s*(Fintype.card 𝕂)^(W/8)+(Fintype.card 𝕂)^(W/8)) * K := mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (by positivity) hi)
          (pow_le_pow_right₀ (card_one 𝕂).le he)) hk
      _ = ((2:ℝ)^s+1)*K * (Fintype.card 𝕂)^(W/8) := by ring
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₁ : ((Fintype.card 𝕂 : ℝ)^(W/(8*r)))^(2*r) ≤ (Fintype.card 𝕂)^(W/4) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (card_one 𝕂).le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Nat.mul_assoc, show 2*r*4 = 8*r by ring]
    exact Nat.div_mul_le_self _ _
  have h₂ := shortSqrt (𝕂 := 𝕂) (d := d) (a := (d+1)/2) (by omega)
  rw [mul_assoc ((Fintype.card 𝕂)^(m+(m-t)-d) : ℝ) (2^s+(Fintype.card 𝕂)^(m/(4*r)))]
  refine (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (card_one 𝕂).le (by have := diffDegreeBudget ht hl hu; omega)

end Chowla02

namespace Chowla02

theorem diffNormalize {A Z U ρ C M E F N : ℝ} {p : ℕ}
    (ha : 0 < A) (hz : 0 ≤ Z) (hr : 0 ≤ ρ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hN : 0 ≤ N) (hna : N ≤ A) (hp : 2 ≤ p) (hF : 0 ≤ F) (hco : C ≤ A*F)
    (he : Z^p * (F*M) ≤ A) (he' : ρ*Z ≤ E)
    (h : (max 0 (U-ρ*N))^p ≤ N^(p-2)*C*M) : U*Z ≤ (E+1)*A := by
  have hx : max 0 (U-ρ*N)*Z ≤ A := by
    apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) ha.le
    rw [mul_pow]
    calc
      _ ≤ N^(p-2)*C*M*Z^p := mul_le_mul_of_nonneg_right h (pow_nonneg hz _)
      _ ≤ A^(p-2)*(A*F)*M*Z^p := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
        apply mul_le_mul_of_nonneg_right _ hm
        exact mul_le_mul (pow_le_pow_left₀ hN hna _) hco hc (by positivity)
      _ = A^(p-2)*A*(Z^p*(F*M)) := by ring
      _ ≤ A^(p-2)*A*A := mul_le_mul le_rfl he
        (mul_nonneg (pow_nonneg hz _) (mul_nonneg hF hm)) (by positivity)
      _ = A^p := by rw [← pow_succ, ← pow_succ, show p-2+1+1 = p by omega]
  have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (U-ρ*N)) hz).trans hx
  have hb : ρ*Z*N ≤ E*A := mul_le_mul he' hna hN ((mul_nonneg hr hz).trans he')
  linarith only [hu, hb]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def diffPairs (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 (m-t))]
    (S : Finset (Polynomial 𝕂)) : Finset ((Polynomial 𝕂) × (Polynomial 𝕂)) :=
  shortGoodPairs m t (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) S

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem diffTop_card (n : ℕ) [Fintype (Polynomial.degreeLT 𝕂 n)] :
    Fintype.card (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 n)) = (Fintype.card 𝕂)^n := by
  let e : (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 n)) ≃ Polynomial.degreeLT 𝕂 n :=
    ⟨fun x => x.val, fun x => ⟨x,Submodule.mem_top⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (degreeLT_card_three n)

theorem diffPairs_card (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 (m-t))] (S : Finset (Polynomial 𝕂)) :
    ((diffPairs m t S).card : ℝ) ≤ (Fintype.card 𝕂 : ℝ)^m * (Fintype.card 𝕂)^(m-t) := by
  have h := shortGoodPairs_card m t (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) S
  rw [diffTop_card] at h
  unfold diffPairs
  exact_mod_cast h

theorem diffPairs_collision {S : Finset (Polynomial 𝕂)} {m r : ℕ} (t : ℕ)
    [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 (m-t))]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (hr : 0 < r)
    (hn : divThreshold (𝕂 := 𝕂) 2 (4*r) ≤ m) (c : (Polynomial 𝕂)) :
    ((shortCollisions (∏ P ∈ S,P) c (diffPairs m t S)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ)^m * (Fintype.card 𝕂)^(m-t) * ((Fintype.card 𝕂)^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card + (Fintype.card 𝕂)^(m/(4*r)))) := by
  have he : 2*(2*r) = 4*r := by omega
  have h := shortMod_collision (m := m) (t := t) (r := 2*r) hS hne (by omega)
    (by rw [he]; exact hn) (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) c
  rw [diffTop_card, he, Nat.cast_pow] at h
  exact h

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {W t m r : ℕ}
  [Fintype (Polynomial.degreeLT 𝕂 W)] (S : Finset (Polynomial 𝕂))

theorem diffBad_ratio (Q : J → (Polynomial 𝕂))
    (hS : ∀ P ∈ S, Irreducible P) (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWP : ∀ P ∈ S, W ≤ P.natDegree) (r : ℕ) :
    ((diffBad S W Q).card:ℝ)/Fintype.card (J → Polynomial.degreeLT 𝕂 W) * (Fintype.card 𝕂)^(W/(8*r)) ≤
      (S.card:ℝ)*4^Fintype.card J := by
  have hh : ((diffBad S W Q).card:ℝ) * (Fintype.card 𝕂)^W ≤
      (S.card:ℝ)*(4^Fintype.card J * Fintype.card (J → Polynomial.degreeLT 𝕂 W)) := by
    unfold diffBad
    exact_mod_cast diffCollision_union W hS Q hq le_rfl hWP
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (J → Polynomial.degreeLT 𝕂 W)),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (card_one 𝕂).le
    (Nat.div_le_self _ _)) (Nat.cast_nonneg _)).trans hh

variable [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Nonempty J] [Fintype (Polynomial.degreeLT 𝕂 t)] [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 (m-t))]

theorem diffPower (Q : J → (Polynomial 𝕂))
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → (Polynomial 𝕂) → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : ((Polynomial 𝕂) × (Polynomial 𝕂)) → AddChar (Polynomial.degreeLT 𝕂 t) ℂ) (c : (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold (𝕂 := 𝕂) 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*(Fintype.card 𝕂)^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      (Fintype.card 𝕂)^(W/8)) :
    (∑ z ∈ diffPairs m t S, diffInner S t c G χ z^(2^Fintype.card J)) * (Fintype.card 𝕂)^(W/(8*r)) ≤
      (S.card*4^Fintype.card J+1:ℝ) * ((Fintype.card 𝕂)^m * (Fintype.card 𝕂)^(m-t)) := by
  let T := diffPairs m t S
  have hs (z) (hz : z ∈ T) := shortGood_unit z hz
  have hd : (∏ P ∈ S,P).natDegree ≤ 2*r*W := by rw [mul_assoc]; omega
  have h := diffPhysical S T Q hQ G hG hp χ c r hr hS hs hWt hWP hd
  have hc' := diffCost hr hm ht hl hu (by positivity) hc
  have hE := diffBad_ratio S Q (fun P hP => (hS P hP).2) hq hWP r
  refine diffNormalize (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (diffPairs_card m t S) (by omega) (by positivity)
    (diffPairs_collision t hS hne hr hn c) ?_ hE h
  simpa only [mul_assoc] using hc'

end Chowla02

namespace Chowla02
open Finset

omit [DecidableEq 𝕂] in
theorem diffRoot {X : Type} (T : Finset X) (U : X → ℝ) {N E : ℝ} {p k : ℕ}
    (hU : ∀ x ∈ T, 0 ≤ U x) (hp : 0 < p) (he : 1 ≤ E) (hn : (T.card:ℝ) ≤ N)
    (h : (∑ x ∈ T, U x^p)*(Fintype.card 𝕂 : ℝ)^k ≤ E*N) :
    (∑ x ∈ T, U x)*(Fintype.card 𝕂 : ℝ)^(k/p) ≤ E*N := by
  have hc : (T.card : ℝ) ≤ E*N :=
    hn.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hn) he)
  have hj := pow_sum_le_card_mul_sum_pow (s := T) (f := U) hU (p-1)
  rw [Nat.sub_add_cancel hp] at hj
  apply le_of_pow_le_pow_left₀ hp.ne' ((Nat.cast_nonneg _).trans hc)
  rw [mul_pow, ← pow_mul]
  have hz : (Fintype.card 𝕂 : ℝ)^(k/p*p) ≤ (Fintype.card 𝕂)^k :=
    pow_le_pow_right₀ (card_one 𝕂).le (Nat.div_mul_le_self k p)
  refine (mul_le_mul_of_nonneg_left hz (pow_nonneg (sum_nonneg hU) p)).trans ?_
  refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (Fintype.card 𝕂 : ℝ)^k)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T.card:ℝ)^(p-1))).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
    ((Nat.cast_nonneg _).trans hc)).trans_eq ?_
  rw [← pow_succ, Nat.sub_add_cancel hp]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

variable {J : Type} [Fintype J] {m t : ℕ}

noncomputable def diffTwist (t : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (z : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    AddChar (Polynomial.degreeLT 𝕂 t) ℂ :=
  if h : z.2 ∈ Polynomial.degreeLT 𝕂 (m-t) then χ.compAddMonoidHom (diffAdd m t ⟨z.2,h⟩) else 0

theorem diffTwist_apply (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (w : Polynomial.degreeLT 𝕂 m) (b : Polynomial.degreeLT 𝕂 (m-t)) (a : Polynomial.degreeLT 𝕂 t) :
    diffTwist t χ (w.val,b.val) a = χ (shortMul m t a b) := by
  rw [diffTwist, dite_eq_left b.property]
  rfl

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def diffWeighted (c : (Polynomial 𝕂)) (G : J → (Polynomial 𝕂) → ℂ)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (w : Polynomial.degreeLT 𝕂 m) : ℂ :=
  χ w * ((∏ j, G j w.val) * shortSingle S c w)

theorem diffWeighted_unit [Fintype (Polynomial.degreeLT 𝕂 m)] (c : (Polynomial 𝕂)) (G : J → (Polynomial 𝕂) → ℂ)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1) (w : Polynomial.degreeLT 𝕂 m) :
    ‖diffWeighted S c G χ w‖ ≤ 1 := by
  rw [diffWeighted, norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (shortSingle_bound S c w)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hG j _

theorem diffWeighted_shift [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)] (c : (Polynomial 𝕂)) (G : J → (Polynomial 𝕂) → ℂ)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (w : Polynomial.degreeLT 𝕂 m) (b : Polynomial.degreeLT 𝕂 (m-t)) (hb : ∀ P ∈ S, ¬P ∣ b.val) :
    ‖∑ a : Polynomial.degreeLT 𝕂 t, diffWeighted S c G χ (w + shortMul m t a b)‖ =
      (Fintype.card 𝕂 : ℝ)^t * diffInner S t c G (diffTwist t χ) (w.val,b.val) := by
  have h (P : S) : AdjoinRoot.mk P.val b.val ≠ 0 :=
    fun he => hb P.val P.property (AdjoinRoot.mk_eq_zero.mp he)
  let K : ℝ := ∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val b.val) : ℝ)
  have hk : |K| = 1 := by
    unfold K
    rw [Finset.abs_prod]
    exact prod_eq_one fun P _ => by simpa only [pow_one] using shortRatio_unit (h P) 1
  let F (a : Polynomial.degreeLT 𝕂 t) := diffTwist t χ (w.val,b.val) a *
    ((∏ j, G j (w.val+a.val*b.val)) * (diffRow S (shortResidue S c (w.val,b.val)) a : ℂ))
  have hh (a : Polynomial.degreeLT 𝕂 t) : diffWeighted S c G χ (w+shortMul m t a b) = χ w * K * F a := by
    simp only [F, diffTwist_apply, diffWeighted, χ.map_add_eq_mul,
      Submodule.coe_add, shortSingle, shortMul]
    simp_rw [fun P : S => shortRatio_term (h P) w.val a.val c, Int.cast_mul,
      prod_mul_distrib, Complex.ofReal_mul]
    unfold K diffRow shortResidue
    ac_rfl
  simp_rw [hh]
  rw [← mul_sum, norm_mul, norm_mul, χ.norm_apply, Complex.norm_real, Real.norm_eq_abs,
    hk, one_mul, one_mul]
  change ‖∑ a, F a‖ = (Fintype.card 𝕂 : ℝ)^t * ‖𝔼 a, F a‖
  rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, card_univ, degreeLT_card_three,
    Nat.cast_pow, mul_div_cancel₀ _ (by positivity : (Fintype.card 𝕂 : ℝ)^t ≠ 0)]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem diffOuter_algebra {A B M Z F U D E S : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hm : 0 ≤ M) (hz : 0 ≤ Z)
    (ht : A*B*F ≤ A*U + M*A*D) (hs : U*Z ≤ E*(M*B)) (hd : D*Z ≤ S*B) :
    F*Z ≤ (E+S)*M := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    A*B*(F*Z) = A*B*F*Z := (mul_assoc _ _ _).symm
    _ ≤ (A*U + M*A*D)*Z := mul_le_mul_of_nonneg_right ht hz
    _ = A*(U*Z) + M*A*(D*Z) := by rw [add_mul, mul_assoc, mul_assoc (M*A)]
    _ ≤ A*(E*(M*B)) + M*A*(S*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hs ha.le)
        (mul_le_mul_of_nonneg_left hd (mul_nonneg hm ha.le))
    _ = A*B*((E+S)*M) := by ring

theorem diffOuter {m t W k : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)] [Fintype (Polynomial.degreeLT 𝕂 (m-t))]
    (S : Finset (Polynomial 𝕂)) (hS : ∀ P ∈ S, P ≠ 0 ∧ W ≤ P.natDegree)
    (hw : W ≤ m-t) (hk : k ≤ W) (f : Polynomial.degreeLT 𝕂 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    (U : (Polynomial 𝕂) × (Polynomial 𝕂) → ℝ)
    (he : ∀ (w : Polynomial.degreeLT 𝕂 m) (b : Polynomial.degreeLT 𝕂 (m-t)), (∀ P ∈ S, ¬P ∣ b.val) →
      ‖∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b)‖ = (Fintype.card 𝕂 : ℝ)^t * U (w.val,b.val))
    {E : ℝ} (hs : (∑ z ∈ diffPairs m t S, U z)*(Fintype.card 𝕂 : ℝ)^k ≤ E*((Fintype.card 𝕂)^m*(Fintype.card 𝕂)^(m-t))) :
    ‖∑ w, f w‖*(Fintype.card 𝕂 : ℝ)^k ≤ (E+S.card)*(Fintype.card 𝕂)^m := by
  let B := (⊤ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t)))
  have hc : (Fintype.card B : ℝ) = (Fintype.card 𝕂)^(m-t) := by
    exact_mod_cast diffTop_card (m-t)
  have hd : ((shortBad m t B S).card:ℝ) * (Fintype.card 𝕂)^k ≤ (S.card:ℝ) * (Fintype.card 𝕂)^(m-t) := by
    have hn : (shortBad m t B S).card * (Fintype.card 𝕂)^k ≤ S.card * Fintype.card B :=
      shortBad_card (m := m-t) (t := 0) (j := k) (Nat.zero_le _) (Nat.zero_le _)
        (hk.trans hw) B (diffTop_card (m-t)).ge
        (fun P hp => ⟨(hS P hp).1, hk.trans (hS P hp).2⟩)
    rw [← hc]
    exact_mod_cast hn
  have hg : (∑ w : Polynomial.degreeLT 𝕂 m, ∑ b ∈ univ \ shortBad m t B S,
      ‖∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b.val)‖) =
      (Fintype.card 𝕂 : ℝ)^t * ∑ z ∈ diffPairs m t S, U z := by
    rw [diffPairs, shortGoodPairs_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => he w b.val ?_
    intro P hp hv
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩)
  have ht := shortTriangle (t := t) (0 : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) B
    (fun _ _ _ _ _ => rfl) f hf S
  simp only [AddChar.zero_apply, one_mul] at ht
  rw [hg, hc] at ht
  exact diffOuter_algebra (by positivity) (by positivity) (by positivity) (by positivity) ht hs hd

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (Polynomial.degreeLT 𝕂 m)]

theorem diffSave (Q : J → (Polynomial 𝕂))
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → (Polynomial 𝕂) → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c : (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold (𝕂 := 𝕂) 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*(Fintype.card 𝕂)^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      (Fintype.card 𝕂)^(W/8)) :
    ‖∑ w : Polynomial.degreeLT 𝕂 m, diffWeighted S c G χ w‖ * (Fintype.card 𝕂)^(W/(8*r)/2^Fintype.card J) ≤
      (S.card*4^Fintype.card J+1+S.card:ℝ) * (Fintype.card 𝕂)^m := by
  let _ := boxFintype (𝕂 := 𝕂) t
  let _ := boxFintype (𝕂 := 𝕂) W
  let _ := boxFintype (𝕂 := 𝕂) (m-t)
  have ht : t ≤ m := by
    by_cases hz : W = 0
    · rw [hz, mul_zero] at hm
      omega
    omega
  have h := diffPower S Q hQ G hG hp (diffTwist t χ) c hS hne hq hWt hWP hr hn hm ht hl hu hc
  have h₁ := diffRoot (diffPairs m t S) (diffInner S t c G (diffTwist t χ))
    (fun _ _ => norm_nonneg _) (by positivity)
    (by exact le_add_of_nonneg_left (by positivity)) (diffPairs_card m t S) h
  exact diffOuter S (fun P hP => ⟨(hS P hP).1.ne_zero,hWP P hP⟩) hw
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) (diffWeighted S c G χ)
    (diffWeighted_unit S c G χ hG) _ (diffWeighted_shift S c G χ) h₁

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

def diffLimit (r j : ℕ) : ℕ := max (divThreshold (𝕂 := 𝕂) 2 (4*r))
  ((2^(2*r)+1)*(2*r*(r*(Fintype.card 𝕂)^j)^(2*r)+(33*r*2^j)^(2*r)))

noncomputable def diffConstant (r j : ℕ) : ℝ :=
  (2*r:ℝ)*4^j + 1 + 2*r + (Fintype.card 𝕂)^(diffLimit (𝕂 := 𝕂) r j)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem diffConstant_pos (r j : ℕ) : 0 < diffConstant (𝕂 := 𝕂) r j := by
  unfold diffConstant
  positivity

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem diffLimit_cost {r j k s W : ℕ} (hr : 0 < r) (hk : k ≤ j) (hs : s ≤ 2*r)
    (h : diffLimit (𝕂 := 𝕂) r j ≤ W/8) :
    ((2:ℝ)^s+1)*(s*((r:ℝ)*(Fintype.card 𝕂)^k)^(2*r)+(33*(r:ℝ)*2^k)^s) ≤ (Fintype.card 𝕂)^(W/8) := by
  have hc : (2^s+1)*(s*(r*(Fintype.card 𝕂)^k)^(2*r)+(33*r*2^k)^s) ≤ (Fintype.card 𝕂 : ℕ)^(W/8) := by
    have ht : (2^(2*r)+1)*(2*r*(r*(Fintype.card 𝕂)^j)^(2*r)+(33*r*2^j)^(2*r)) ≤ W/8 :=
      (le_max_right _ _).trans h
    refine le_trans ?_ (ht.trans (Nat.lt_pow_self (Fintype.one_lt_card (α := 𝕂))).le)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hs) _)
      (Nat.add_le_add (Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) hk)) _))
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) _).trans
          (Nat.pow_le_pow_right (by positivity) hs)))
  exact_mod_cast hc

theorem diffFixedExponent {m W r : ℕ} (hr : 0 < r) (hm : 2*m ≤ r*W) :
    m/(4*r*r) ≤ W/(8*r) ∧ W/(8*r) ≤ W/8 := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*r)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2*(m/(4*r*r)*(4*r*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    exact (Nat.mul_le_mul_left _ (show 8 ≤ 8*r by omega)).trans
      (Nat.div_mul_le_self _ _)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (Polynomial.degreeLT 𝕂 m)]

theorem diffFixedBound {j : ℕ} (hj : Fintype.card J ≤ j) (Q : J → (Polynomial 𝕂))
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → (Polynomial 𝕂) → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c : (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m) :
    ‖∑ w : Polynomial.degreeLT 𝕂 m, diffWeighted S c G χ w‖ * (Fintype.card 𝕂)^(m/(4*r*r)/2^j) ≤
      diffConstant (𝕂 := 𝕂) r j * (Fintype.card 𝕂)^m := by
  by_cases h : m/(4*r*r) ≤ diffLimit (𝕂 := 𝕂) r j
  · have hu' : ‖∑ w : Polynomial.degreeLT 𝕂 m, diffWeighted S c G χ w‖ ≤ (Fintype.card 𝕂 : ℝ)^m := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun w _ => diffWeighted_unit S c G χ hG w)).trans ?_
      rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
        Nat.cast_pow]
    rw [mul_comm (diffConstant (𝕂 := 𝕂) r j)]
    refine mul_le_mul hu' ?_ (by positivity) (by positivity)
    exact (pow_le_pow_right₀ (card_one 𝕂).le ((Nat.div_le_self _ _).trans h)).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨he,he'⟩ := diffFixedExponent hr hm
  have hn : divThreshold (𝕂 := 𝕂) 2 (4*r) ≤ m :=
    (le_max_left _ _).trans ((le_of_not_ge h).trans (Nat.div_le_self _ _))
  have ht : diffLimit (𝕂 := 𝕂) r j < W/8 := (lt_of_not_ge h).trans_le (he.trans he')
  have hs : S.card ≤ 2*r := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < W)).mp
    calc
      _ = ∑ _P ∈ S, W := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => hWP P hP
      _ = (∏ P ∈ S, P).natDegree :=
        (natDegree_prod S (fun P => P) (fun P hp' => (hS P hp').1.ne_zero)).symm
      _ ≤ 2*(r*W) := by omega
      _ = 2*r*W := by ring
  have hex : m/(4*r*r)/2^j ≤ W/(8*r)/2^Fintype.card J := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^Fintype.card J)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans
      ((Nat.div_mul_le_self _ _).trans he)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (card_one 𝕂).le hex)
    (norm_nonneg _)).trans ?_
  refine (diffSave S Q hQ G hG hp χ c hS hne hq hWt hWP hr hn hm hw hl hu
    (diffLimit_cost hr hj hs ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs' : (S.card:ℝ) ≤ 2*r := by exact_mod_cast hs
  have ha : (4:ℝ)^Fintype.card J ≤ 4^j := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj
  exact (add_le_add (add_le_add_left (mul_le_mul hs' ha (by positivity) (by positivity)) 1)
    hs').trans (le_add_of_nonneg_right (by positivity))

end Chowla02
namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem diffGroup_pack {W k : ℕ} (hW : 0 < W) (T : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W) :
    ∃ C : Finset (Finset (Polynomial 𝕂)), C.Nonempty ∧ C.card ≤ k+1 ∧ C.biUnion id = T ∧
      Set.PairwiseDisjoint (↑C : Set (Finset (Polynomial 𝕂))) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*W) := by
  by_cases hT : T = ∅
  · subst T
    exact ⟨{∅}, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨C,hcov,hdis,hdeg,hcard⟩ := diffPack hW T hd
  have hn : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, biUnion_empty] at hcov
    exact hT hcov.symm
  have hk : (∑ P ∈ T, P.natDegree)/W ≤ k :=
    (Nat.div_le_div_right ht).trans_eq (Nat.mul_div_cancel _ hW)
  exact ⟨C,hn,hcard.trans (Nat.add_le_add_right hk 1),hcov,hdis,hdeg⟩

theorem diffGroup {W k : ℕ} (hW : 0 < W) (S T : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y) :
    ∃ C : Finset (Finset (Polynomial 𝕂)), C.Nonempty ∧ C.card ≤ k+1 ∧
      (∀ U : C, (∏ P ∈ U.val,P).natDegree + W ≤ 3*W) ∧
      (∀ P ∈ S, ∀ U : C, IsCoprime P (∏ Q ∈ U.val,Q)) ∧
      (∀ U : C, ∀ x, ‖∏ P ∈ U.val, F P x‖ ≤ 1) ∧
      (∀ U : C, ∀ x y, (∏ P ∈ U.val, P) ∣ x-y →
        (∏ P ∈ U.val,F P x) = ∏ P ∈ U.val,F P y) ∧
      (∀ x, (∏ U : C, ∏ P ∈ U.val, F P x) = ∏ P ∈ T, F P x) := by
  obtain ⟨C,hn,hcard,hcov,hdis,hdeg⟩ := diffGroup_pack hW T hd ht
  have hsub (U : C) : U.val ⊆ T := by
    intro P hP
    rw [← hcov]
    exact mem_biUnion.mpr ⟨U.val,U.property,hP⟩
  refine ⟨C,hn,hcard,?_,?_,?_,?_,?_⟩
  · intro U
    have h := (natDegree_prod_le U.val (fun P => P)).trans (hdeg _ U.property)
    omega
  · exact fun P hP U => IsCoprime.prod_right fun Q hQ => hcop P hP Q (hsub U hQ)
  · intro U x
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => hb P (hsub U hP) x
  · intro U x y h
    exact prod_congr rfl fun P hP =>
      hp P (hsub U hP) x y ((dvd_prod_of_mem (fun Q => Q) hP).trans h)
  · intro x
    refine (prod_coe_sort C (fun U => ∏ P ∈ U, F P x)).trans ?_
    rw [← hcov, prod_biUnion hdis]
    rfl

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W k r : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)]

noncomputable def weightedRow (T : Finset (Polynomial 𝕂)) (F : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c : (Polynomial 𝕂)) (w : Polynomial.degreeLT 𝕂 m) : ℂ :=
  χ w * ((∏ P ∈ T, F P w.val) * shortSingle S c w)

end Chowla02

namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid

variable {S : Finset (Polynomial 𝕂)} {A : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem witnessSimple (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (ha : A ≠ 0)
    (hd : (∏ P ∈ S, P) ∣ A) (hlt : A.natDegree < 2*(∏ P ∈ S, P).natDegree) :
    ∃ P ∈ S, P ∣ A ∧ ¬ P^2 ∣ A := by
  have hc (P : (Polynomial 𝕂)) (hp : P ∈ S) (Q : (Polynomial 𝕂)) (hq : Q ∈ S) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨hpm,hpi⟩ := hS P hp
    obtain ⟨hqm,hqi⟩ := hS Q hq
    apply hpi.coprime_iff_not_dvd.mpr
    exact fun h => hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
  by_contra h
  have hs : (∏ P ∈ S, P)^2 ∣ A := by
    rw [← prod_pow]
    refine Finset.prod_dvd_of_coprime (fun P hp Q hq hn =>
      (hc P hp Q hq hn).pow_left.pow_right) ?_
    intro P hp
    by_contra hp2
    exact h ⟨P,hp,(dvd_prod_of_mem (fun Q => Q) hp).trans hd,hp2⟩
  have he := natDegree_le_of_dvd hs ha
  rw [natDegree_pow] at he
  exact hlt.not_ge he

end Chowla02

namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

variable {n d e r : ℕ} {M L p f g h : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Window.wideA_twice (H : Window n d e r) (he : M.natDegree = e)
    (hr : p.natDegree = r) (hf : f.natDegree = n-d) :
    (W (M*p) f).natDegree < 2*Window.wideA n d e r := by
  have hb := H.budget
  have hp := H.pos
  have ht := W_natDegree_le (M*p) f
  have hm : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hr.le
  unfold Window.wideA Window.a Window.v Window.Δ Window.s Window.m
  omega

omit [CharP 𝕂 3] in
theorem witness_ord_one {P A : (Polynomial 𝕂)} (ha : A ≠ 0) (hm : P.Monic) (hi : Irreducible P)
    (hd : P ∣ A) (h₂ : ¬ P^2 ∣ A) : FqtPellet.ord P A = 1 := by
  have hp := (mem_primes_iff ha).mpr ⟨hm,hi,hd⟩
  rw [FqtPellet.ord_vp ha hp]
  have hle := (pow_dvd_iff_le_vp hm hi ha 1).mp (by simpa only [pow_one] using hd)
  have hlt : ¬ 2 ≤ vp P A := fun hl => h₂ ((pow_dvd_iff_le_vp hm hi ha 2).mpr hl)
  omega

theorem witness_active (H : Window n d e r) (he : M.natDegree = e)
    (hi : Irreducible p) (hr : p.natDegree = r) (hf : f.natDegree = n-d)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (S : Finset (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r)
    (ha : (∏ P ∈ S,P).natDegree = Window.wideA n d e r)
    (hdiv : (∏ P ∈ S,P) ∣ W (M*p) f)
    (hc : IsCoprime (∏ P ∈ S,P) (W (p*(M*L)) h)) :
    ∃ P ∈ S, P ∈ FqtPellet.avoid (W (M*p) f) (M*p) ∧
      FqtPellet.ord P (W (M*p) f) = 1 ∧ ¬ P ∣ W (L*p) g ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
  have hlt := H.wideA_twice he hr hf
  rw [← ha] at hlt
  obtain ⟨P,hP,h₁,h₂⟩ := witnessSimple (fun P hP => ⟨(hS P hP).1,(hS P hP).2.1⟩) hz hdiv hlt
  obtain ⟨hm,hpi,hlo,hhi⟩ := hS P hP
  have hn : ¬ P ∣ W (p*(M*L)) h := fun hp => hpi.not_isUnit
    (hc.isUnit_of_dvd' (dvd_prod_of_mem (fun Q => Q) hP) hp)
  have hM : ¬ P ∣ M := by
    intro hp
    apply hn
    rw [witness_det p hd]
    exact dvd_sub ((dvd_pow hp (by decide : 2 ≠ 0)).mul_right _) (h₁.mul_left _)
  have hpp : ¬ P ∣ p := by
    intro hv
    have eq := natDegree_le_of_dvd (hpi.associated_of_dvd hi hv).symm.dvd hm.ne_zero
    have := H.pos
    omega
  refine ⟨P,hP,?_,witness_ord_one hz hm hpi h₁ h₂,
    fun hp => hn (common_support_dvd hd h₁ hp),hlo,hhi⟩
  exact mem_sel.mpr ⟨(mem_primes_iff hz).mpr ⟨hm,hpi,h₁⟩,
    fun hp => (hpi.prime.dvd_or_dvd hp).elim hM hpp⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

theorem smoothCRT_surjective (S : Finset (Polynomial 𝕂)) [∀ P : S, Fintype (AdjoinRoot P.val)]
    {m : ℕ} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q : (Polynomial 𝕂)) (hq : ∀ P ∈ S, IsCoprime P Q) :
    Function.Surjective (fun x : Polynomial.degreeLT 𝕂 m => fun P : S => AdjoinRoot.mk P.val (Q*x.val)) := by
  let L := ∏ P ∈ S, P
  have hl : L.Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  let _ := boxFintype (𝕂 := 𝕂) L.natDegree
  let g (x : Polynomial.degreeLT 𝕂 L.natDegree) (P : S) := AdjoinRoot.mk P.val (Q*x.val)
  have hi : Function.Injective g := by
    intro x y he
    have hu : L ∣ x.val-y.val := by
      apply varShared_prod_dvd hS
      intro P hp
      have h : Q*x.val - Q*y.val = Q*(x.val-y.val) := (mul_sub _ _ _).symm
      apply (hq P hp).dvd_mul_right_iff.mp
      rw [mul_comm, ← h]
      exact AdjoinRoot.mk_eq_mk.mp (congrFun he ⟨P,hp⟩)
    apply Subtype.ext
    by_contra hn
    exact shortLock_diff hl le_rfl
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp x.property))
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp y.property)) hn hu
  have hc : Fintype.card (Polynomial.degreeLT 𝕂 L.natDegree) = Fintype.card ((P : S) → AdjoinRoot P.val) := by
    rw [degreeLT_card_three, Fintype.card_pi]
    exact_mod_cast (shortOne_volume S (fun P hp => (hS P hp).1)).symm
  intro y
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩).surjective y
  have hm : x.val ∈ Polynomial.degreeLT 𝕂 m :=
    mem_degreeLT.mpr ((mem_degreeLT.mp x.property).trans_le (Nat.cast_le.mpr hd))
  exact ⟨⟨x.val,hm⟩,hx⟩

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)]
  {m : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)]

end Chowla02

namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

theorem pelletRow {mu : (Polynomial 𝕂) → ℤ} (hmu : IsMobius3 mu) {A f : (Polynomial 𝕂)}
    (hm : A.Monic) (hx : IsCoprime f A) (hd : W A f ≠ 0) :
    ∃ (z : ℂ) (c : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ w : (Polynomial 𝕂), (f+A*w^3).Monic →
      (f+A*w^3).natDegree = f.natDegree →
      (mu (f+A*w^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        (FqtPellet.eta P (w+c P) : ℂ)^FqtPellet.ord P (W A f) := by
  have ho : Odd (Fintype.card 𝕂) := size_odd 𝕂
  obtain ⟨c,hc⟩ := FqtPellet.good_exists hd A 0 f
  let m := f.natDegree
  let u := ((-1 : 𝕂)^(m*(m-1)/2 + m*(W A f).natDegree) *
    (W A f).leadingCoeff^m) / f.resultant A
  let z : ℤ := (-1)^m * quadraticChar 𝕂 u *
    ∏ P ∈ primes (W A f), FqtPellet.eta P (FqtPellet.base A f P)^FqtPellet.ord P (W A f)
  refine ⟨(z : ℂ), c, ?_, ?_⟩
  · dsimp only [z]
    rw [Int.cast_mul, norm_mul, Int.cast_mul, norm_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (quad_abs_le_one u)).trans ?_
    rw [Int.cast_prod, norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hp => ?_
    obtain ⟨hP,hi,_⟩ := (mem_primes_iff hd).mp hp
    rw [← FqtPellet.eta_res ho hP hi, Int.cast_pow, norm_pow, Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · intro w hw he
    have hW : A * derivative (f+A*w^3) - derivative A * (f+A*w^3) = W A f := by
      simpa only [W, hasseDeriv_one] using W_add_cube A f w
    have ht := FqtPellet.deriv_nonzero ho (r := 0) (s := w) hm hx
    dsimp only at ht
    rw [ringChar.eq 𝕂 3, zero_add, mul_zero, add_zero, hW, he] at ht
    have hz : FqtPellet.mu (f+A*w^3) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        FqtPellet.eta P (w+c P)^FqtPellet.ord P (W A f) := ht hw rfl hd c hc
    rw [mu_eq_fqtPellet hmu _ hw, hz, Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_pow]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem pelletEta (P : (Polynomial 𝕂)) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (x : (Polynomial 𝕂)) :
    FqtPellet.eta P x = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x) := by
  rw [quadraticChar_apply]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

theorem pelletCRT (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
    [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) :
    ∃ c : (Polynomial 𝕂), ∀ {m : ℕ} (w : Polynomial.degreeLT 𝕂 m),
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)) = shortSingle S c w := by
  obtain ⟨c,hc⟩ := smoothCRT_surjective S hS le_rfl 1 (fun _ _ => ⟨0,1,by simp⟩)
    (fun P => AdjoinRoot.mk P.val (a P.val))
  have he (P : S) : AdjoinRoot.mk P.val c.val = AdjoinRoot.mk P.val (a P.val) := by
    simpa only [one_mul] using congrFun hc P
  refine ⟨c.val, ?_⟩
  intro m w
  rw [← prod_coe_sort S (fun P => (FqtPellet.eta P (w.val+a P) : ℂ)), shortSingle,
    Complex.ofReal_prod]
  refine prod_congr rfl fun P _ => ?_
  rw [pelletEta P.val, map_add (AdjoinRoot.mk P.val), map_add (AdjoinRoot.mk P.val), he]
  norm_cast

end Chowla02

namespace Chowla02
open Polynomial Finset

theorem witnessLargeDegree {r : ℕ} {A Z : (Polynomial 𝕂)} {S T : Finset (Polynomial 𝕂)}
    (ha : A ≠ 0) (hZ : Z = ∏ P ∈ T, P) (ht : ∀ P ∈ T, 2*P.natDegree ≤ r)
    (hd : Z ∣ A)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ A ∧ r < 2*P.natDegree) :
    (∑ P ∈ S,P.natDegree) + Z.natDegree ≤ A.natDegree := by
  have hz := ne_zero_of_dvd_ne_zero ha hd
  have hc : IsCoprime (∏ P ∈ S,P) Z := by
    rw [hZ]
    refine IsCoprime.prod_left fun P hp => IsCoprime.prod_right fun Q hq => ?_
    have hqz : Q ∣ Z := by rw [hZ]; exact dvd_prod_of_mem (fun Q => Q) hq
    obtain ⟨_,hi,_,hgt⟩ := hs P hp
    exact resSmall_irreducible (ne_zero_of_dvd_ne_zero hz hqz) hi
      (by have := ht Q hq; omega)
  have hprod : (∏ P ∈ S,P) ∣ A :=
    varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩)
      (fun P hp => (hs P hp).2.2.1)
  have he := natDegree_le_of_dvd (hc.mul_dvd hprod hd) ha
  rw [natDegree_mul (ne_zero_of_dvd_ne_zero ha hprod) hz,
    natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero)] at he
  exact he

theorem witnessUnionDegree {A B : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)} (ha : A ≠ 0) (hb : B ≠ 0)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P ∣ A ∨ P ∣ B)) :
    (∑ P ∈ S,P.natDegree) ≤ A.natDegree + B.natDegree := by
  have hprod : (∏ P ∈ S,P) ∣ A*B := by
    refine varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩) ?_
    intro P hp
    exact (hs P hp).2.2.elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)
  have he := natDegree_le_of_dvd hprod (mul_ne_zero ha hb)
  rw [natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero), natDegree_mul ha hb] at he
  exact he

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W U k r : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)]

theorem witnessGrouped (hU : 0 < U) (hWU : W ≤ U) (T : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c : (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : Polynomial.degreeLT 𝕂 m, weightedRow S T F χ c w‖ * (Fintype.card 𝕂)^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant (𝕂 := 𝕂) r (k+1) * (Fintype.card 𝕂)^m := by
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hU S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : (Polynomial 𝕂) => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have hh : ∀ X : C, (∏ P ∈ X.val,P).natDegree + W ≤ 3*U :=
    fun X => (Nat.add_le_add_left hWU _).trans (hdeg X)
  have h := diffFixedBound S hj (fun U : C => ∏ P ∈ U.val, P) hh
    (fun U : C => fun x => ∏ P ∈ U.val, F P x) hb' hp' χ c hS hne hcop' (by omega)
    hWP hr hm (by omega) hl (by omega)
  simpa only [diffWeighted, weightedRow, hprod] using h

theorem witnessShift {S : Finset (Polynomial 𝕂)} (hU : 0 < U) (hWU : W ≤ U) (T : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (a : (Polynomial 𝕂) → (Polynomial 𝕂))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : Polynomial.degreeLT 𝕂 m, χ w * ((∏ P ∈ T, F P w.val) *
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)))‖ * (Fintype.card 𝕂)^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant (𝕂 := 𝕂) r (k+1) * (Fintype.card 𝕂)^m := by
  let _ : ∀ P : S, Fact (Irreducible P.val) := fun P => ⟨(hS P.val P.property).2⟩
  let _ : ∀ P : S, Fintype (AdjoinRoot P.val) := fun P => by
    have : Module.Finite 𝕂 (AdjoinRoot P.val) :=
      (hS P.val P.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot P.val) := Module.finite_of_finite 𝕂
    exact Fintype.ofFinite _
  let _ : ∀ P : S, DecidableEq (AdjoinRoot P.val) := fun P => Classical.decEq _
  obtain ⟨c,hc⟩ := pelletCRT S hS a
  simp_rw [hc]
  exact witnessGrouped S hU hWU T hd ht hcop F hb hp χ c hS hne hWP hr hm hw hu

end Chowla02

namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

noncomputable def pelletTerm (D A : (Polynomial 𝕂)) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (P x : (Polynomial 𝕂)) : ℂ :=
  if P ∈ FqtPellet.avoid D A then
    (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D
  else 1

variable {D A P x y : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem pelletAvoid_iff (hd : D ≠ 0) :
    P ∈ FqtPellet.avoid D A ↔ P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬ P ∣ A := by
  rw [FqtPellet.avoid, mem_sel, mem_primes_iff hd, and_assoc, and_assoc]


theorem pelletTerm_unit (A : (Polynomial 𝕂)) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (P x : (Polynomial 𝕂)) (hd : D ≠ 0) :
    ‖pelletTerm D A a P x‖ ≤ 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res (size_odd 𝕂) hm hi, norm_pow,
      Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · rw [pelletTerm, ite_eq_right hp, norm_one]

theorem pelletTerm_periodic (A : (Polynomial 𝕂)) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (hd : D ≠ 0) (hxy : P ∣ x-y) :
    pelletTerm D A a P x = pelletTerm D A a P y := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    have h : P ∣ (x+a P)-(y+a P) := by rw [add_sub_add_right_eq_sub]; exact hxy
    simp only [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res (size_odd 𝕂) hm hi,
      FqtPellet.res_congr hm h]
  · simp only [pelletTerm, ite_eq_right hp]

omit [CharP 𝕂 3] in
theorem pelletTerm_prod (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (x : (Polynomial 𝕂)) (hs : FqtPellet.avoid D A ⊆ S) :
    (∏ P ∈ S, pelletTerm D A a P x) =
      ∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D := by
  have hf : (S.filter fun P => P ∈ FqtPellet.avoid D A) = FqtPellet.avoid D A := by
    ext P
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨hs hp,hp⟩⟩
  unfold pelletTerm
  rw [← prod_filter, hf]

theorem pelletTerm_odd (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (x : (Polynomial 𝕂)) (hd : D ≠ 0)
    (hp : P ∈ FqtPellet.avoid D A) (ho : Odd (FqtPellet.ord P D)) :
    pelletTerm D A a P x = (FqtPellet.eta P (x+a P) : ℂ) := by
  obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
  rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res (size_odd 𝕂) hm hi]
  by_cases hz : P.resultant (x+a P) = 0
  · have hn : FqtPellet.ord P D ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    rw [quadraticChar_eq_zero_iff.mpr hz, Int.cast_zero, zero_pow hn]
  rcases quadraticChar_dichotomy hz with h | h
  · rw [h, Int.cast_one, one_pow]
  · rw [h, Int.cast_neg, Int.cast_one, ho.neg_one_pow]

theorem pelletTerm_even (A : (Polynomial 𝕂)) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (hd : D ≠ 0)
    (he : Even (FqtPellet.ord P D)) (hx : ¬ P ∣ x+a P) :
    pelletTerm D A a P x = 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res (size_odd 𝕂) hm hi]
    have hz := resultant_ne_zero P (x+a P) (hi.coprime_iff_not_dvd.mpr hx)
    rcases quadraticChar_dichotomy hz with h | h
    · rw [h, Int.cast_one, one_pow]
    · rw [h, Int.cast_neg, Int.cast_one, he.neg_one_pow]
  · rw [pelletTerm, ite_eq_right hp]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem pelletDrop {m W : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] (E : Finset (Polynomial 𝕂))
    (hE : ∀ P ∈ E, Irreducible P ∧ W ≤ P.natDegree) (hw : W ≤ m)
    (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (f g : Polynomial.degreeLT 𝕂 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1)
    (he : ∀ w : Polynomial.degreeLT 𝕂 m, (∀ P ∈ E, ¬P ∣ w.val + a P) → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + 2*E.card*(Fintype.card 𝕂 : ℝ)^(m-W) := by
  let D (P : (Polynomial 𝕂)) := univ.filter fun w : Polynomial.degreeLT 𝕂 m =>
    AdjoinRoot.mk P w.val = -AdjoinRoot.mk P (a P)
  let B := E.biUnion D
  have hB : B.card ≤ E.card * (Fintype.card 𝕂)^(m-W) := by
    refine card_biUnion_le_card_mul E D _ fun P hp => ?_
    obtain ⟨hi,hd⟩ := hE P hp
    refine (moment_box_fiber_card m hi (-AdjoinRoot.mk P (a P))).trans ?_
    apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
    exact Nat.sub_le_iff_le_add.mpr
      ((Nat.sub_add_cancel hw).symm.le.trans (Nat.add_le_add_left hd _))
  have hdiff : (∑ w, (f w - g w)) = ∑ w ∈ B, (f w - g w) := by
    symm
    apply sum_subset (subset_univ B)
    intro w _ hw'
    refine sub_eq_zero.mpr (he w fun P hp hd => hw' ?_)
    refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [eq_neg_iff_add_eq_zero, ← map_add]
    exact AdjoinRoot.mk_eq_zero.mpr hd
  refine (norm_le_norm_add_norm_sub' _ (∑ w, g w)).trans (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib, hdiff]
  refine (norm_sum_le _ _).trans ?_
  have htwo (w : Polynomial.degreeLT 𝕂 m) (_ : w ∈ B) : ‖f w - g w‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hf w) (hg w)).trans_eq (by norm_num))
  refine (sum_le_card_nsmul _ _ _ htwo).trans ?_
  rw [nsmul_eq_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by norm_num)

omit [DecidableEq 𝕂] in
theorem pelletDrop_bound {m W u : ℕ} (hw : u ≤ W) (hm : W ≤ m)
    {X Y C : ℝ} (E : ℕ) (hb : X ≤ Y + 2*E*(Fintype.card 𝕂 : ℝ)^(m-W))
    (hs : Y*(Fintype.card 𝕂)^u ≤ C*(Fintype.card 𝕂)^m) : X*(Fintype.card 𝕂)^u ≤ (C+2*E)*(Fintype.card 𝕂)^m := by
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (Fintype.card 𝕂)^u)).trans ?_
  rw [add_mul, add_mul, mul_assoc (2*(E:ℝ)), ← pow_add]
  exact add_le_add hs (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (card_one 𝕂).le (by omega)) (by positivity))

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

def pelletOne (D A B C P : (Polynomial 𝕂)) (p : ℕ → Prop) : Prop :=
  (P ∈ FqtPellet.avoid D A ∧ P ∉ FqtPellet.avoid B C ∧ p (FqtPellet.ord P D)) ∨
  (P ∈ FqtPellet.avoid B C ∧ P ∉ FqtPellet.avoid D A ∧ p (FqtPellet.ord P B))

theorem pelletSplit {D A B C : (Polynomial 𝕂)} {S T E : Finset (Polynomial 𝕂)}
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (a b : (Polynomial 𝕂) → (Polynomial 𝕂)) :
    ∃ c : (Polynomial 𝕂) → (Polynomial 𝕂), ∀ x : (Polynomial 𝕂), (∀ P ∈ E, ¬ P ∣ x+c P) →
      (∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D) *
      (∏ P ∈ FqtPellet.avoid B C, (FqtPellet.eta P (x+b P) : ℂ)^FqtPellet.ord P B) =
      (∏ P ∈ T, pelletTerm D A a P x * pelletTerm B C b P x) *
      (∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ)) := by
  let c (P : (Polynomial 𝕂)) := if P ∈ FqtPellet.avoid D A then a P else b P
  refine ⟨c, ?_⟩
  intro x hx
  have hD : FqtPellet.avoid D A ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_left
  have hB : FqtPellet.avoid B C ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_right
  have hS : (∏ P ∈ S, pelletTerm D A a P x * pelletTerm B C b P x) =
      ∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ) := by
    refine prod_congr rfl fun P hp => ?_
    rcases hs P hp with ⟨h,hn,ho⟩ | ⟨h,hn,ho⟩
    · rw [pelletTerm_odd a x hd h ho]
      simp only [pelletTerm, ite_eq_right hn, mul_one, c, ite_eq_left h]
    · rw [pelletTerm_odd b x hb h ho]
      simp only [pelletTerm, ite_eq_right hn, one_mul, c]
  have hE : (∏ P ∈ E, pelletTerm D A a P x * pelletTerm B C b P x) = 1 := by
    refine prod_eq_one fun P hp => ?_
    have hz := hx P hp
    rcases hev P hp with ⟨h,hn,ho⟩ | ⟨_,hn,ho⟩
    · simp only [c, ite_eq_left h] at hz
      rw [pelletTerm_even A a hd ho hz, one_mul, pelletTerm, ite_eq_right hn]
    · simp only [c, ite_eq_right hn] at hz
      rw [pelletTerm_even C b hb ho hz, mul_one, pelletTerm, ite_eq_right hn]
  rw [← pelletTerm_prod a x hD, ← pelletTerm_prod b x hB, ← prod_mul_distrib,
    prod_union he, prod_union hst, hE, mul_one, hS, mul_comm]

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Character products with arbitrary leading coefficient on the second row.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {D A B C : (Polynomial 𝕂)} {S T E : Finset (Polynomial 𝕂)} {m W U k r : ℕ}

noncomputable def pelletProduct (D A : (Polynomial 𝕂)) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (x : (Polynomial 𝕂)) : ℂ :=
  ∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D

theorem pelletProduct_norm (h : D ≠ 0) (a : (Polynomial 𝕂) → (Polynomial 𝕂)) (x : (Polynomial 𝕂)) :
    ‖pelletProduct D A a x‖ ≤ 1 := by
  rw [pelletProduct, ← pelletTerm_prod a x Subset.rfl, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => pelletTerm_unit A a P x h

theorem pelletSupport (hd : D ≠ 0) (hb : B ≠ 0) {P : (Polynomial 𝕂)}
    (hp : P ∈ FqtPellet.avoid D A ∪ FqtPellet.avoid B C) :
    P.Monic ∧ Irreducible P ∧ (P ∣ D ∨ P ∣ B) := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨hm,hi,hp,_⟩ := (pelletAvoid_iff hd).mp h
    exact ⟨hm,hi,Or.inl hp⟩
  · obtain ⟨hm,hi,hp,_⟩ := (pelletAvoid_iff hb).mp h
    exact ⟨hm,hi,Or.inr hp⟩

theorem pelletSupplies (hd : D ≠ 0) (hb : B ≠ 0)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C) :
    (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧ (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧
    (∀ P ∈ E, Irreducible P) ∧
    (∑ P ∈ T, P.natDegree) ≤ D.natDegree + B.natDegree ∧
    (∑ P ∈ E, P.natDegree) ≤ D.natDegree + B.natDegree := by
  have h (P : (Polynomial 𝕂)) (hp : P ∈ (S ∪ T) ∪ E) :=
    pelletSupport hd hb (show P ∈ FqtPellet.avoid D A ∪ FqtPellet.avoid B C by rwa [← hu])
  have ht (P : (Polynomial 𝕂)) (hp : P ∈ T) := h P (mem_union_left _ (mem_union_right _ hp))
  have he (P : (Polynomial 𝕂)) (hp : P ∈ E) := h P (mem_union_right _ hp)
  refine ⟨?_,fun P hp => ⟨(ht P hp).1, (ht P hp).2.1⟩,fun P hp => (he P hp).2.1,
    witnessUnionDegree hd hb ht,witnessUnionDegree hd hb he⟩
  intro P hp
  obtain ⟨hm,hi,_⟩ := h P (mem_union_left _ (mem_union_left _ hp))
  exact ⟨hm,hi⟩

variable [Fintype (Polynomial.degreeLT 𝕂 m)]

theorem pelletShort
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (hne : S.Nonempty) (hsw : ∀ P ∈ S, W ≤ P.natDegree)
    (htU : ∀ P ∈ T, P.natDegree ≤ U) (heU : ∀ P ∈ E, U < P.natDegree)
    (hU : 0 < U) (hWU : W ≤ U) (hk : D.natDegree+B.natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hl : (∏ P ∈ S,P).natDegree + 6*U + W ≤ 4*m)
    (a b : (Polynomial 𝕂) → (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) :
    ‖∑ w : Polynomial.degreeLT 𝕂 m, χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)‖ *
      (Fintype.card 𝕂)^(m/(4*r*r)/2^(k+1)) ≤ (diffConstant (𝕂 := 𝕂) r (k+1)+2*k) * (Fintype.card 𝕂)^m := by
  obtain ⟨hS,hT,hE,ht,he'⟩ := pelletSupplies hd hb hu
  have hc : E.card ≤ k := by
    apply (Nat.mul_le_mul_right_iff hU).mp
    calc
      _ = ∑ _P ∈ E, U := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := (sum_le_sum (fun P hP => (heU P hP).le)).trans (he'.trans hk)
  have hcop (P : (Polynomial 𝕂)) (hp : P ∈ S) (Q : (Polynomial 𝕂)) (hq : Q ∈ T) : IsCoprime P Q := by
    refine (hS P hp).2.coprime_iff_not_dvd.mpr fun h => ?_
    have heq := eq_of_monic_of_associated (hS P hp).1 (hT Q hq).1
      ((hS P hp).2.associated_of_dvd (hT Q hq).2 h)
    exact disjoint_left.mp hst hp (heq.symm ▸ hq)
  obtain ⟨c,hc'⟩ := pelletSplit hd hb hst he hu hs hev a b
  let F (P x : (Polynomial 𝕂)) := pelletTerm D A a P x * pelletTerm B C b P x
  have hF (P x : (Polynomial 𝕂)) : ‖F P x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletTerm_unit A a P x hd)).trans
      (pelletTerm_unit C b P x hb)
  have hp (P : (Polynomial 𝕂)) (_ : P ∈ T) (x y : (Polynomial 𝕂)) (h : P ∣ x-y) : F P x = F P y :=
    congrArg₂ (· * ·) (pelletTerm_periodic A a hd h) (pelletTerm_periodic C b hb h)
  let f (w : Polynomial.degreeLT 𝕂 m) := χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)
  let g (w : Polynomial.degreeLT 𝕂 m) := χ w * ((∏ P ∈ T, F P w.val) *
    (∏ P ∈ S, (FqtPellet.eta P (w.val+c P) : ℂ)))
  have hf (w : Polynomial.degreeLT 𝕂 m) : ‖f w‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletProduct_norm hd a _)).trans
      (pelletProduct_norm hb b _)
  have hg (w : Polynomial.degreeLT 𝕂 m) : ‖g w‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => hF P _)).trans ?_
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    have hq : Odd (Fintype.card 𝕂) := size_odd 𝕂
    rw [← FqtPellet.eta_res hq (hS P hP).1 (hS P hP).2, Complex.norm_intCast]
    exact quad_abs_le_one _
  have hd' := pelletDrop E (fun P hP => ⟨hE P hP,(heU P hP).le⟩)
    (by omega : U ≤ m) c f g hf hg (fun w h => congrArg (χ w * ·) (hc' w.val h))
  have hl' := witnessShift hU hWU T htU (ht.trans hk) hcop F
    (fun P _ => hF P) hp χ c hS hne hsw hr hm hw hl
  have he'' : m/(4*r*r)/2^(k+1) ≤ U := by
    obtain ⟨h₁,h₂⟩ := diffFixedExponent hr hm
    exact (Nat.div_le_self _ _).trans (h₁.trans (h₂.trans ((Nat.div_le_self _ _).trans hWU)))
  refine (pelletDrop_bound he'' (by omega) E.card hd' hl').trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)) _) (by positivity)

end Chowla02

namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem pairFiber_char (m : ℕ) (p : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) (hψ₀ : ψ 0 = 1)
    (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) :
    ∃ χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ, ∀ w : Polynomial.degreeLT 𝕂 m, χ w = ψ (p*w.val^3) := by
  have hadd (u v : (Polynomial 𝕂)) : (u+v)^3 = u^3 + v^3 := map_add (frobenius (Polynomial 𝕂) 3) u v
  refine ⟨⟨fun w => ψ (p*w.val^3), ?_, ?_⟩, fun _ => rfl⟩
  · simp [hψ₀]
  · intro u v
    rw [Submodule.coe_add, hadd, mul_add, hψ]

variable {mu : (Polynomial 𝕂) → ℤ} {M L a b p x : (Polynomial 𝕂)} {m : ℕ}

private theorem pairFiber_core (hmu : IsMobius3 mu) (N : ℕ) (ψ : (Polynomial 𝕂) → ℂ)
    (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) (hu : ∀ u, ‖ψ u‖ = 1)
    (hm : (M*p).Monic)
    (hc : IsCoprime (M*x+a) (M*p))
    (hz : W (M*p) (M*x+a) ≠ 0)
    (hr : ∃ (z : ℂ) (d : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ u : (Polynomial 𝕂),
      (L*x+b+L*p*u^3).Monic → (L*x+b+L*p*u^3).natDegree = (L*x+b).natDegree →
      (mu (L*x+b+L*p*u^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
        (FqtPellet.eta P (u+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b)))
    (h₁ : ∀ w : Polynomial.degreeLT 𝕂 m, (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree)
    (h₂ : ∀ w : Polynomial.degreeLT 𝕂 m, (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) :
    ∃ (z : ℂ) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c d : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ w : Polynomial.degreeLT 𝕂 m,
      twist N mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        ((∏ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
          (FqtPellet.eta P (w.val+c P) : ℂ)^FqtPellet.ord P (W (M*p) (M*x+a))) *
         (∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
          (FqtPellet.eta P (w.val+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b))))) := by
  obtain ⟨χ,hχ⟩ := pairFiber_char m p ψ hψ₀ hψ
  obtain ⟨z,c,hz₀,hc₀⟩ := pelletRow hmu hm hc hz
  obtain ⟨y,d,hy₀,hd₀⟩ := hr
  refine ⟨ψ (x-X^N)*z*y, χ, c, d, ?_, ?_⟩
  · rw [norm_mul, norm_mul, hu, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy₀).trans hz₀
  intro w
  have hM : M*(x+p*w.val^3)+a = M*x+a+M*p*w.val^3 := by ring
  have hL : L*(x+p*w.val^3)+b = L*x+b+L*p*w.val^3 := by ring
  have h₁' := h₁ w
  have h₂' := h₂ w
  rw [hM] at h₁'
  rw [hL] at h₂'
  rw [twist, hM, hL, hc₀ _ h₁'.1 h₁'.2, hd₀ _ h₂'.1 h₂'.2, hχ,
    show x+p*w.val^3-X^N = (x-X^N)+p*w.val^3 by ring, hψ]
  ring

theorem pelletRowScaled (hmu : IsMobius3 mu) {A f : (Polynomial 𝕂)}
    (hm : A ≠ 0) (hx : IsCoprime f A) (hd : W A f ≠ 0) :
    ∃ (z : ℂ) (c : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ w : (Polynomial 𝕂), (f+A*w^3).Monic →
      (f+A*w^3).natDegree = f.natDegree →
      (mu (f+A*w^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        (FqtPellet.eta P (w+c P) : ℂ)^FqtPellet.ord P (W A f) := by
  have ho := size_odd 𝕂
  let b := A.leadingCoeff⁻¹
  have ha := leadingCoeff_ne_zero.mpr hm
  have hb : b ≠ 0 := inv_ne_zero ha
  have hu : IsUnit (C b) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
  have hm' : (C b * A).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha)
  have hc' := (isCoprime_mul_unit_left_right hu _ _).mpr hx
  have hW : W (C b * A) f = C b * W A f := by
    simp only [W, hasseDeriv_one, derivative_mul, derivative_C]
    ring
  have hd' := mul_ne_zero hu.ne_zero hd
  have hav : FqtPellet.avoid (C b * W A f) (C b * A) = FqtPellet.avoid (W A f) A := by
    ext P
    simp only [FqtPellet.avoid, mem_sel, mem_primes_iff hd', mem_primes_iff hd, hu.dvd_mul_left]
  have hord (P : Polynomial 𝕂) :
      FqtPellet.ord P (C b * W A f) = FqtPellet.ord P (W A f) := by
    unfold FqtPellet.ord
    apply congrArg Finset.card
    ext k
    simp only [mem_filter, natDegree_C_mul hb, hu.dvd_mul_left]
  obtain ⟨z,c,hz,hc⟩ := pelletRow hmu hm' hc' (by rw [hW]; exact hd')
  simp only [hW,hav,hord] at hc
  obtain ⟨y,hy⟩ := cube_exists A.leadingCoeff
  have hy₀ : y ≠ 0 := by rintro rfl; simp at hy; exact ha hy.symm
  have hi : C y * C y⁻¹ = (1 : Polynomial 𝕂) := by
    rw [← map_mul, mul_inv_cancel₀ hy₀, map_one]
  let u := ∏ P ∈ FqtPellet.avoid (W A f) A,
    (FqtPellet.eta P (C y) : ℂ)^FqtPellet.ord P (W A f)
  have hp (P : Polynomial 𝕂) (hP : P ∈ FqtPellet.avoid (W A f) A) : P.Monic ∧ Irreducible P := by
    have h := (mem_primes_iff hd).mp (mem_sel.mp hP).1
    exact ⟨h.1,h.2.1⟩
  refine ⟨z*u, fun P => C y⁻¹ * c P, ?_, ?_⟩
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hz
    unfold u
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    obtain ⟨hp₁,hp₂⟩ := hp P hP
    rw [norm_pow, Complex.norm_intCast, ← FqtPellet.eta_res ho hp₁ hp₂]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  intro w hw he
  have heq : f + (C b * A)*(C y * w)^3 = f + A*w^3 := by
    rw [mul_pow, ← map_pow, hy, mul_mul_mul_comm (C b), ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have ht := hc (C y * w)
  rw [heq] at ht
  unfold u
  rw [ht hw he, mul_assoc, ← prod_mul_distrib]
  apply congrArg (fun v : ℂ => z*v)
  refine prod_congr rfl fun P hP => ?_
  obtain ⟨hp₁,hp₂⟩ := hp P hP
  have hη : FqtPellet.eta P (C y*w+c P) =
      FqtPellet.eta P (C y) * FqtPellet.eta P (w + C y⁻¹*c P) := by
    rw [show C y*w+c P = C y * (w + C y⁻¹*c P) by rw [mul_add,← mul_assoc,hi,one_mul],
      ← FqtPellet.eta_res ho hp₁ hp₂, FqtPellet.res_mul hp₁, map_mul,
      FqtPellet.eta_res ho hp₁ hp₂, FqtPellet.eta_res ho hp₁ hp₂]
  rw [hη, Int.cast_mul, mul_pow]

theorem pairFiber (hmu : IsMobius3 mu) (N : ℕ) (ψ : (Polynomial 𝕂) → ℂ)
    (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v) (hu : ∀ u, ‖ψ u‖ = 1)
    (hm : (M*p).Monic) (hl : L*p ≠ 0)
    (hc : IsCoprime (M*x+a) (M*p)) (he : IsCoprime (L*x+b) (L*p))
    (hz : W (M*p) (M*x+a) ≠ 0) (hy : W (L*p) (L*x+b) ≠ 0)
    (h₁ : ∀ w : Polynomial.degreeLT 𝕂 m, (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree)
    (h₂ : ∀ w : Polynomial.degreeLT 𝕂 m, (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) :
    ∃ (z : ℂ) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c d : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ w : Polynomial.degreeLT 𝕂 m,
      twist N mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        ((∏ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
          (FqtPellet.eta P (w.val+c P) : ℂ)^FqtPellet.ord P (W (M*p) (M*x+a))) *
         (∏ P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p),
          (FqtPellet.eta P (w.val+d P) : ℂ)^FqtPellet.ord P (W (L*p) (L*x+b))))) := by
  exact pairFiber_core hmu N ψ hψ₀ hψ hu hm hc hz (pelletRowScaled hmu hl he hy) h₁ h₂

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

theorem pelletDegree {D B Z Y p₀ : (Polynomial 𝕂)} {I J S : Finset (Polynomial 𝕂)} {r : ℕ}
    (hd : D ≠ 0) (hb : B ≠ 0) (hz : Z = ∏ P ∈ I,P) (hy : Y = ∏ P ∈ J,P)
    (hi : ∀ P ∈ I, 2*P.natDegree ≤ r) (hj : ∀ P ∈ J, 2*P.natDegree ≤ r)
    (hzD : Z ∣ D) (hyB : Y ∣ B)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P ∣ D ∨ P ∣ B))
    (h₀ : p₀.natDegree ≤ r/2) (hl : ∀ P ∈ S, P ≠ p₀ → r/2 < P.natDegree) :
    (∏ P ∈ S,P).natDegree + (Z.natDegree + Y.natDegree) ≤
      D.natDegree + B.natDegree + r/2 := by
  let T := S.erase p₀
  let U := T.filter fun P => P ∣ D
  have hlarge (P : (Polynomial 𝕂)) (hp : P ∈ T) : r < 2*P.natDegree := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    have := hl P hm hn
    omega
  have hD : (∑ P ∈ U,P.natDegree) + Z.natDegree ≤ D.natDegree := by
    refine witnessLargeDegree hd hz hi hzD fun P hp => ?_
    obtain ⟨ht,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hmon,hirr,_⟩ := hs P (mem_of_mem_erase ht)
    exact ⟨hmon,hirr,hdiv,hlarge P ht⟩
  have hB : (∑ P ∈ T \ U,P.natDegree) + Y.natDegree ≤ B.natDegree := by
    refine witnessLargeDegree hb hy hj hyB fun P hp => ?_
    obtain ⟨ht,hout⟩ := mem_sdiff.mp hp
    obtain ⟨hmon,hirr,hdiv⟩ := hs P (mem_of_mem_erase ht)
    have hn : ¬P ∣ D := fun h => hout (mem_filter.mpr ⟨ht,h⟩)
    exact ⟨hmon,hirr,hdiv.resolve_left hn,hlarge P ht⟩
  have hsplit : (∑ P ∈ T \ U,P.natDegree) + (∑ P ∈ U,P.natDegree) =
      ∑ P ∈ T,P.natDegree := sum_sdiff (filter_subset _ _)
  have he : (∑ P ∈ S,P.natDegree) ≤ (∑ P ∈ T,P.natDegree) + r/2 := by
    unfold T
    by_cases hp : p₀ ∈ S
    · rw [← add_sum_erase S _ hp]
      omega
    · rw [erase_eq_of_notMem hp]
      exact Nat.le_add_right _ _
  rw [natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero)]
  omega

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

omit [CharP 𝕂 3] in
theorem pelletPartition {D A B C p₀ : (Polynomial 𝕂)} {U W : ℕ} (hWU : W ≤ U)
    (h₀ : pelletOne D A B C p₀ Odd) (hlo : W ≤ p₀.natDegree)
    (hhi : p₀.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid D A, P ∈ FqtPellet.avoid B C → P.natDegree ≤ U) :
    ∃ S T E : Finset (Polynomial 𝕂), Disjoint S T ∧ Disjoint (S ∪ T) E ∧
      (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C ∧
      (∀ P ∈ S, pelletOne D A B C P Odd) ∧
      (∀ P ∈ E, pelletOne D A B C P Even) ∧ S.Nonempty ∧
      (∀ P ∈ S, W ≤ P.natDegree) ∧ (∀ P ∈ T, P.natDegree ≤ U) ∧
      (∀ P ∈ E, U < P.natDegree) ∧ (∀ P ∈ S, P ≠ p₀ → U < P.natDegree) := by
  let R := FqtPellet.avoid D A ∪ FqtPellet.avoid B C
  let S := R.filter fun P =>
    (P.natDegree ≤ U ∧ P = p₀) ∨ (U < P.natDegree ∧ pelletOne D A B C P Odd)
  let T := R.filter fun P => P.natDegree ≤ U ∧ P ≠ p₀
  let E := R \ (S ∪ T)
  have hp₀ : p₀ ∈ S := by
    refine mem_filter.mpr ⟨mem_union.mpr ?_, Or.inl ⟨hhi,rfl⟩⟩
    exact h₀.imp And.left And.left
  have hs (P : (Polynomial 𝕂)) (hp : P ∈ S) : P = p₀ ∨ U < P.natDegree ∧ pelletOne D A B C P Odd :=
    (mem_filter.mp hp).2.imp And.right id
  have hst : Disjoint S T := by
    refine disjoint_left.mpr fun P hS hT => ?_
    obtain ⟨hd,hn⟩ := (mem_filter.mp hT).2
    exact (hs P hS).elim hn (fun h => h.1.not_ge hd)
  have hsub : S ∪ T ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hlarge (P : (Polynomial 𝕂)) (hp : P ∈ E) : U < P.natDegree := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    by_contra! h
    apply hn
    by_cases h₁ : P = p₀
    · exact mem_union.mpr (Or.inl (h₁.symm ▸ hp₀))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hR,h,h₁⟩))
  have heven (P : (Polynomial 𝕂)) (hp : P ∈ E) : pelletOne D A B C P Even := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    have hl := hlarge P hp
    have hno : ¬ pelletOne D A B C P Odd := fun ho =>
      hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hR, Or.inr ⟨hl,ho⟩⟩)))
    rcases mem_union.mp hR with h | h
    · have h' : P ∉ FqtPellet.avoid B C := fun hb => hl.not_ge (hdis P h hb)
      exact Or.inl ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inl ⟨h,h',ho⟩)⟩
    · have h' : P ∉ FqtPellet.avoid D A := fun hd => hl.not_ge (hdis P hd h)
      exact Or.inr ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inr ⟨h,h',ho⟩)⟩
  refine ⟨S,T,E,hst, disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h),
    union_sdiff_of_subset hsub, ?_, heven, ⟨p₀,hp₀⟩, ?_,
    fun _ hp => (mem_filter.mp hp).2.1, hlarge, ?_⟩
  · intro P hp
    exact (hs P hp).elim (fun h => h.symm ▸ h₀) And.right
  · intro P hp
    exact (hs P hp).elim (fun h => h.symm ▸ hlo) (fun h => hWU.trans h.1.le)
  · intro P hp hn
    exact ((hs P hp).resolve_left hn).1

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem sharedBad_shift (M p x a z : (Polynomial 𝕂)) :
    W (M*p) (M*(x+p*X*z^3)+a) = W (M*p) (M*x+a) + (M*p)^2*z^3 := by
  simp only [W, hasseDeriv_one, map_add, derivative_mul, derivative_X, jet_derivative_cube]
  ring

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem sharedBad_degree {p : (Polynomial 𝕂)} {u N : ℕ} (hd : p.natDegree + 3*u ≤ N) (z : Polynomial.degreeLT 𝕂 u) :
    (p*X*z.val^3).degree < ↑N := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hz : z.val = 0
  · simp [hz]
  have ht := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
  have hpx := mul_ne_zero hp (X_ne_zero (R := 𝕂))
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hpx (pow_ne_zero 3 hz)),
    natDegree_mul hpx (pow_ne_zero 3 hz), natDegree_mul hp X_ne_zero, natDegree_X, natDegree_pow]
  omega

theorem sharedBad_unique {P p M x a z y : (Polynomial 𝕂)} (hi : Irreducible P) (ha : ¬P ∣ M*p)
    (hz : P ∣ W (M*p) (M*(x+p*X*z^3)+a))
    (hy : P ∣ W (M*p) (M*(x+p*X*y^3)+a)) : AdjoinRoot.mk P z = AdjoinRoot.mk P y := by
  have h := dvd_sub hz hy
  have hc : (z-y)^3 = z^3-y^3 := map_sub (frobenius (Polynomial 𝕂) 3) z y
  rw [sharedBad_shift, sharedBad_shift, add_sub_add_left_eq_sub, ← mul_sub, ← hc] at h
  have hq : IsCoprime P ((M*p)^2) := (hi.coprime_iff_not_dvd.mpr ha).pow_right
  exact AdjoinRoot.mk_eq_mk.mpr (hi.prime.dvd_of_dvd_pow (hq.dvd_mul_left_iff.mp h))

theorem sharedBad_local {u : ℕ} [Fintype (Polynomial.degreeLT 𝕂 u)] {P p M : (Polynomial 𝕂)} (a x : (Polynomial 𝕂))
    (hi : Irreducible P) (ha : ¬P ∣ M*p) :
    (univ.filter fun z : Polynomial.degreeLT 𝕂 u => P ∣ W (M*p) (M*(x+p*X*z.val^3)+a)).card ≤
      (Fintype.card 𝕂)^(u-P.natDegree) := by
  let T := univ.filter fun z : Polynomial.degreeLT 𝕂 u => P ∣ W (M*p) (M*(x+p*X*z.val^3)+a)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  refine (card_le_card ?_).trans (moment_box_fiber_card u hi (AdjoinRoot.mk P y.val))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,sharedBad_unique hi ha (mem_filter.mp hz).2 (mem_filter.mp hy).2⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem sharedBad_translate {S : Finset (Polynomial 𝕂)} {N : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    {v : (Polynomial 𝕂)} (hv : v.degree < ↑N) (A : (Polynomial 𝕂) → Prop) :
    (S.filter fun x => A (x+v)).card = (S.filter A).card := by
  have mem (u x : (Polynomial 𝕂)) (hu : u.degree < ↑N) (hx : x ∈ S) : x+u ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : u.degree < x.degree := by rwa [degree_eq_natDegree hm.ne_zero, hd]
    exact (hS _).mpr ⟨hm.add_of_left hlt,(natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  rw [card_filter,card_filter]
  refine sum_bij (fun x _ => x+v) (fun x hx => mem v x hv hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨x + -v, mem (-v) x (by simpa using hv) hx, by simp⟩

theorem sharedBad (S : Finset (Polynomial 𝕂)) {N u : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {P p M : (Polynomial 𝕂)} (a : (Polynomial 𝕂))
    (hi : Irreducible P) (ha : ¬ P ∣ M*p) (hd : p.natDegree + 3*u ≤ N) :
    (S.filter fun x => P ∣ W (M*p) (M*x+a)).card * (Fintype.card 𝕂)^(min u P.natDegree) ≤ S.card := by
  let _ := boxFintype (𝕂 := 𝕂) u
  let A (x : (Polynomial 𝕂)) := P ∣ W (M*p) (M*x+a)
  have hc : (S.filter A).card * (Fintype.card 𝕂)^u ≤ S.card * (Fintype.card 𝕂)^(u-P.natDegree) := by
    calc
      _ = ∑ _z : Polynomial.degreeLT 𝕂 u, (S.filter A).card := by
        rw [sum_const,card_univ,degreeLT_card_three,Nat.nsmul_eq_mul,mul_comm]
      _ = ∑ z : Polynomial.degreeLT 𝕂 u, (S.filter fun x => A (x+p*X*z.val^3)).card :=
        sum_congr rfl fun z _ => (sharedBad_translate hS (sharedBad_degree hd z) A).symm
      _ = ∑ x ∈ S, (univ.filter fun z : Polynomial.degreeLT 𝕂 u => A (x+p*X*z.val^3)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ S, (Fintype.card 𝕂)^(u-P.natDegree) :=
        sum_le_sum fun x _ => sharedBad_local a x hi ha
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  apply (Nat.mul_le_mul_right_iff (show 0 < (Fintype.card 𝕂)^(u-P.natDegree) by positivity)).mp
  rw [mul_assoc, ← pow_add, show min u P.natDegree + (u-P.natDegree) = u by omega]
  exact hc

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L f g p h : (Polynomial 𝕂)} {I J : Finset (Polynomial 𝕂)}

structure FiberWitness (n d e r : ℕ) (M L p f g h : (Polynomial 𝕂)) (I J : Finset (Polynomial 𝕂)) : Prop where
  left : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r
  right : ∀ P ∈ J, 2*P.natDegree ≤ r
  degree₁ : (∏ P ∈ I,P).natDegree = Window.wideA n d e r
  degree₂ : (∏ P ∈ J,P).natDegree = Window.wideV d e r
  dvd₁ : (∏ P ∈ I,P) ∣ W (M*p) f
  dvd₂ : (∏ P ∈ J,P) ∣ W (L*p) g
  cop : IsCoprime (∏ P ∈ I,P) (W (p*(M*L)) h)

def shortGain (m k l : ℕ) := m/(4*l*l)/2^(k+1)

noncomputable def shortCostConst (k l : ℕ) : ℝ := diffConstant (𝕂 := 𝕂) l (k+1)+2*k

theorem shortCostConst_pos (k l : ℕ) : 0 < shortCostConst (𝕂 := 𝕂) k l := by
  exact add_pos_of_pos_of_nonneg (diffConstant_pos (𝕂 := 𝕂) l (k+1)) (by positivity)

theorem shortGain_le {m W : ℕ} (hl : 0 < l) (hm : 2*m ≤ l*W) :
    shortGain m k l ≤ W := by
  obtain ⟨h₁,h₂⟩ := diffFixedExponent hl hm
  exact (Nat.div_le_self _ _).trans (h₁.trans (h₂.trans (Nat.div_le_self _ _)))

theorem axisPellet (H : Window n d e r) (hr : 100 ≤ r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hi : Irreducible p)
    (hp : p.natDegree = r) (hf : f.natDegree = n-d) (hg : g.natDegree = n-e)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (hy : W (L*p) g ≠ 0)
    (hw : FiberWitness n d e r M L p f g h I J)
    (hdis : ∀ P ∈ FqtPellet.avoid (W (M*p) f) (M*p),
      P ∈ FqtPellet.avoid (W (L*p) g) (L*p) → P.natDegree ≤ r/2)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hm : 2*Window.m n d e r ≤ l*(r/10))
    [Fintype (Polynomial.degreeLT 𝕂 (Window.m n d e r))]
    (a b : (Polynomial 𝕂) → (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 (Window.m n d e r)) ℂ) :
    ‖∑ w : Polynomial.degreeLT 𝕂 (Window.m n d e r), χ w * (pelletProduct (W (M*p) f) (M*p) a w.val *
        pelletProduct (W (L*p) g) (L*p) b w.val)‖ *
      (Fintype.card 𝕂)^shortGain (Window.m n d e r) k l ≤ shortCostConst (𝕂 := 𝕂) k l * (Fintype.card 𝕂)^Window.m n d e r := by
  obtain ⟨P,hP,hact,ho,hnd,hlo,hhi⟩ :=
    witness_active H he hi hp hf hd hz I hw.left hw.degree₁ hw.dvd₁ hw.cop
  have h₀ : pelletOne (W (M*p) f) (M*p) (W (L*p) g) (L*p) P Odd :=
    Or.inl ⟨hact,fun hv => hnd ((pelletAvoid_iff hy).mp hv).2.2.1,by rw [ho]; exact odd_one⟩
  obtain ⟨S,T,E,hst,he',hu,hs,hev,hne,hsw,htU,heU,hlarge⟩ :=
    pelletPartition (by omega : r/10 ≤ r/2) h₀ (by omega) (by omega) hdis
  have hdeg : (W (M*p) f).natDegree + (W (L*p) g).natDegree + 2 ≤ 2*n+2*r := by
    have h₁ := W_natDegree_le (M*p) f
    have h₂ := W_natDegree_le (L*p) g
    have h₃ : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hp.le
    have h₄ : (L*p).natDegree ≤ d+r := natDegree_mul_le_of_le hL.le hp.le
    have := H.degree_lt
    omega
  refine pelletShort hz hy hst he' hu hs hev hne hsw htU heU (by omega) (by omega)
    (by omega : (W (M*p) f).natDegree + (W (L*p) g).natDegree ≤ k*(r/2))
    hl hm ?_ ?_ a b χ
  · have := H.budget
    unfold Window.m
    omega
  · have ha (Q : (Polynomial 𝕂)) (hq : Q ∈ S) : Q.Monic ∧ Irreducible Q ∧
        (Q ∣ W (M*p) f ∨ Q ∣ W (L*p) g) := by
      apply pelletSupport (A := M*p) (C := L*p) hz hy
      rw [← hu]
      exact mem_union_left _ (mem_union_left _ hq)
    have ht := pelletDegree hz hy rfl rfl (fun Q hq => (hw.left Q hq).2.2.2)
      hw.right hw.dvd₁ hw.dvd₂ ha (by omega : P.natDegree ≤ r/2) hlarge
    rw [hw.degree₁,hw.degree₂,H.wide_total.1,H.witness.2.2.1] at ht
    have h := H.rounding
    unfold Window.Δ at ht
    omega

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem pairInput {n d e r : ℕ} {S : Finset (Polynomial 𝕂)} {M L p a b x h : (Polynomial 𝕂)}
    (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hp : Irreducible p) (hr : p.natDegree = r)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b)) :
    IsCoprime (M*x+a) (M*p) ∧ IsCoprime (L*x+b) (L*p) ∧
    (∀ w : Polynomial.degreeLT 𝕂 (Window.m n d e r), (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree) ∧
    (∀ w : Polynomial.degreeLT 𝕂 (Window.m n d e r), (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) := by
  have hcop : IsCoprime (L*M) h := by rw [mul_comm]; exact hh
  have hdet : M*b = C (1 : 𝕂)*L*a+h := by rw [map_one,one_mul,← hab,add_sub_cancel]
  obtain ⟨hM,hL⟩ := arrangement_coprime hcop hdet x
  rw [map_one, one_mul] at hL
  have hc {Q F : (Polynomial 𝕂)} (hn : ¬p ∣ W (Q*p) F) : IsCoprime F p := by
    apply IsCoprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hF
    apply hn
    unfold W
    exact dvd_sub ((dvd_mul_left p Q).mul_right _) (hF.mul_left _)
  have hs (w : Polynomial.degreeLT 𝕂 (Window.m n d e r)) : x+p*w.val^3 ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : (p*w.val^3).degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact H.shift_degree hr (mem_degreeLT.mp w.property)
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  obtain ⟨_,dM,_,dL⟩ := hf x hx
  refine ⟨hM.mul_right (hc h₁), hL.mul_right (hc h₂), ?_, ?_⟩
  · intro w
    obtain ⟨hm,hd,_⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dM.symm⟩
  · intro w
    obtain ⟨_,_,hm,hd⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dL.symm⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

def NoLargeOverlap (M L a b p x : (Polynomial 𝕂)) (U : ℕ) : Prop :=
  ∀ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
    P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p) → P.natDegree ≤ U

theorem sharedUnion (S : Finset (Polynomial 𝕂)) {N U : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {p M L a b h : (Polynomial 𝕂)}
    (he : M*b-L*a=h) (hd : p.natDegree + 3*U ≤ N) (hn : W (p*(M*L)) h ≠ 0) :
    (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U).card * (Fintype.card 𝕂)^U ≤
      (W (p*(M*L)) h).natDegree / (U+1) * S.card := by
  let D := W (p*(M*L)) h
  let T := (FqtPellet.avoid D (M*p)).filter fun P => U+1 ≤ P.natDegree
  let B (P : (Polynomial 𝕂)) := S.filter fun x => P ∣ W (M*p) (M*x+a)
  have ht (P : (Polynomial 𝕂)) (hp : P ∈ T) :
      P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬P ∣ M*p :=
    (pelletAvoid_iff hn).mp (mem_filter.mp hp).1
  have hc : T.card ≤ D.natDegree / (U+1) := by
    have hf : (T.filter fun P => P ∣ D) = T := by
      ext P
      rw [mem_filter]
      exact and_iff_left_of_imp fun hp => (ht P hp).2.2.1
    rw [← hf]
    exact band_prime_card (Nat.succ_pos U) hn
      (fun P hp => ⟨(ht P hp).1,(ht P hp).2.1,(mem_filter.mp hp).2⟩)
  have hb (P : (Polynomial 𝕂)) (hp : P ∈ T) : (B P).card * (Fintype.card 𝕂)^U ≤ S.card := by
    obtain ⟨_,hi,_,ha⟩ := ht P hp
    have hle : U+1 ≤ P.natDegree := (mem_filter.mp hp).2
    simpa only [B, min_eq_left (Nat.le_of_succ_le hle)] using sharedBad S hS a hi ha hd
  have hs : (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U) ⊆ T.biUnion B := by
    intro x hx
    obtain ⟨hxs,h₁,h₂,hnot⟩ := mem_filter.mp hx
    by_contra hxb
    apply hnot
    intro P hm hl
    apply le_of_not_gt
    intro hlarge
    obtain ⟨hpm,hpi,hp,ha⟩ := (pelletAvoid_iff h₁).mp hm
    have hq := ((pelletAvoid_iff h₂).mp hl).2.2.1
    have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← he]; ring
    have hdvd : P ∣ D := common_support_dvd hdet hp hq
    have hpt : P ∈ T :=
      mem_filter.mpr ⟨(pelletAvoid_iff hn).mpr ⟨hpm,hpi,hdvd,ha⟩,hlarge⟩
    exact hxb (mem_biUnion.mpr ⟨P,hpt,mem_filter.mpr ⟨hxs,hp⟩⟩)
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

omit [CharP 𝕂 3] in
theorem shortTransfer {X : Type} (I : Finset X) (S : Finset (Polynomial 𝕂))
    (bad : X → Finset (Polynomial 𝕂)) (f g : X → (Polynomial 𝕂) → ℂ) {A B C L : ℝ} {u : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hf : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A) (hg : ∀ p ∈ I, ∀ x ∈ S, ‖g p x‖ ≤ B)
    (he : ∀ p ∈ I, ((bad p).card:ℝ)*(Fintype.card 𝕂)^u ≤ L*S.card)
    (hs : ∀ p ∈ I, ∀ x ∈ S, x ∉ bad p → f p x ≠ 0 → ‖g p x‖*(Fintype.card 𝕂)^u ≤ C*B) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖*‖g p x‖)*(Fintype.card 𝕂)^u ≤ B*(S.card*(I.card*A*(C+L))) := by
  have hrow (p : X) (hp : p ∈ I) :
      (∑ x ∈ S, ‖f p x‖*‖g p x‖)*(Fintype.card 𝕂)^u ≤ B*(S.card*(A*(C+L))) := by
    have hpoint (x : (Polynomial 𝕂)) (hx : x ∈ S) :
        ‖f p x‖*‖g p x‖*(Fintype.card 𝕂)^u ≤ A*(C*B) + (if x ∈ bad p then A*B*(Fintype.card 𝕂)^u else 0) := by
      by_cases h : x ∈ bad p
      · rw [ite_eq_left h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (hf p hp x hx) (hg p hp x hx) (norm_nonneg _) ha)
          (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right h, add_zero, mul_assoc]
        by_cases hz : f p x = 0
        · rw [hz, norm_zero, zero_mul]
          positivity
        exact mul_le_mul (hf p hp x hx) (hs p hp x hx h hz) (by positivity) ha
    let T := S.filter fun x => x ∈ bad p
    have hsub : T ⊆ bad p := fun _ hx => (mem_filter.mp hx).2
    have hcost : (T.card:ℝ)*(Fintype.card 𝕂)^u ≤ L*S.card :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (by positivity)).trans (he p hp)
    rw [sum_mul]
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    calc
      _ = S.card*(A*(C*B)) + ((T.card:ℝ)*(Fintype.card 𝕂)^u)*(A*B) := by unfold T; ring
      _ ≤ S.card*(A*(C*B)) + (L*S.card)*(A*B) := by
        exact add_le_add le_rfl (mul_le_mul hcost le_rfl (mul_nonneg ha hb)
          (mul_nonneg hl (Nat.cast_nonneg _)))
      _ = _ := by ring
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ hrow).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shortSum_trivial (B : Finset (Polynomial 𝕂)) (M L a b p x : (Polynomial 𝕂)) {mu : (Polynomial 𝕂) → ℤ}
    (hmu : IsMobius3 mu) {ψ : (Polynomial 𝕂) → ℂ} (hu : ∀ u, ‖ψ u‖ = 1) :
    ‖shortSum mu M L a b ψ B p x‖ ≤ (B.card:ℝ) := by
  unfold shortSum
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  intro z _
  rw [norm_mul, norm_mul, hu, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b p x h : (Polynomial 𝕂)} {S I J : Finset (Polynomial 𝕂)}
  {mu : (Polynomial 𝕂) → ℤ} {ψ : (Polynomial 𝕂) → ℂ}

def AxisSigns (M L p : (Polynomial 𝕂)) : Prop :=
  (M*p).Monic ∧ L*p ≠ 0

theorem axisShort (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : Irreducible p) (hp : p.natDegree = r) (hsign : AxisSigns M L p)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b))
    (hw : FiberWitness n d e r M L p (M*x+a) (L*x+b) h I J)
    (hdis : NoLargeOverlap M L a b p x (r/2))
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10)) :
    ‖shortSum mu M L a b ψ (basisBox (𝕂 := 𝕂) (Window.m n d e r)) p x‖ *
      (Fintype.card 𝕂)^shortGain (Window.m n d e r) k l ≤
        shortCostConst (𝕂 := 𝕂) k l * (basisBox (𝕂 := 𝕂) (Window.m n d e r)).card := by
  let m := Window.m n d e r
  let _ := boxFintype (𝕂 := 𝕂) (Window.m n d e r)
  obtain ⟨hc,he',hf₁,hf₂⟩ := pairInput H hS hx hi hp hab hh hf h₁ h₂
  have hz : W (M*p) (M*x+a) ≠ 0 := fun hz => h₁ (hz.symm ▸ dvd_zero _)
  have hy : W (L*p) (L*x+b) ≠ 0 := fun hy => h₂ (hy.symm ▸ dvd_zero _)
  have hex : ∃ (z : ℂ) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (c d' : (Polynomial 𝕂) → (Polynomial 𝕂)), ‖z‖ ≤ 1 ∧ ∀ w : Polynomial.degreeLT 𝕂 m,
      twist (n-d-e) mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val *
         pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)) := by
    exact pairFiber hmu _ ψ hψ₀ hψ hu hsign.1 hsign.2 hc he' hz hy hf₁ hf₂
  obtain ⟨z,χ,c,d',hz₀,hval⟩ := hex
  have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← hab]; ring
  have hs := axisPellet H hr he hL hi hp (hf x hx).2.1 (hf x hx).2.2.2 hdet
    hz hy hw hdis hk hl hn c d' χ
  rw [← shortSum_norm (n-d-e) mu M L a b hψ hu, basisBox_sum, basisBox_card,
    Nat.cast_pow]
  simp_rw [hval]
  rw [← mul_sum, norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hz₀)
    (by positivity)).trans hs

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b h : (Polynomial 𝕂)} {S I : Finset (Polynomial 𝕂)}
  {mu : (Polynomial 𝕂) → ℤ} {ψ : (Polynomial 𝕂) → ℂ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortDetDegree {p : (Polynomial 𝕂)} (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hp : p.natDegree = r) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) :
    (W (p*(M*L)) h).natDegree ≤ 2*n+2*r := by
  let x := (X : (Polynomial 𝕂))^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hn : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le he.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hL.le (hf x hx).2.1.le).trans (by omega)
  have := H.degree_lt
  exact (axis_det_degree p M L h).trans (by omega)

theorem axisWeighted (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) {A : ℝ} (ha : 0 ≤ A) (hw : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A)
    (hs : ∀ p ∈ I, ∀ x ∈ S, f p x ≠ 0 →
      ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖ *
      ‖shortSum mu M L a b ψ (basisBox (𝕂 := 𝕂) (Window.m n d e r)) p x‖) *
        (Fintype.card 𝕂)^shortGain (Window.m n d e r) k l ≤
    (basisBox (𝕂 := 𝕂) (Window.m n d e r)).card * (S.card*(I.card*A*(shortCostConst (𝕂 := 𝕂) k l+k))) := by
  let bad (p : (Polynomial 𝕂)) := S.filter fun x =>
    W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧ ¬NoLargeOverlap M L a b p x (r/2)
  refine shortTransfer I S bad f (shortSum mu M L a b ψ (basisBox (𝕂 := 𝕂) (Window.m n d e r)))
    ha (by positivity) (shortCostConst_pos (𝕂 := 𝕂) k l).le (by positivity) hw
    (fun p _ x _ => shortSum_trivial _ M L a b p x hmu hu) ?_ ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    have hb := H.budget
    have hd := sharedUnion S hS hab (by omega : p.natDegree + 3*(r/2) ≤ n-d-e)
      (axis_det_ne_zero hir hph)
    have hc : (W (p*(M*L)) h).natDegree/(r/2+1) ≤ k := by
      have h₀ := (shortDetDegree H hS he hL hpr hab hf).trans hk
      have h₁ := Nat.div_le_div_right (c := r/2+1) (h₀.trans (Nat.mul_le_mul_left k
        (show r/2 ≤ r/2+1 by omega)))
      rwa [Nat.mul_div_cancel _ (by omega : 0 < r/2+1)] at h₁
    have hu' : shortGain (Window.m n d e r) k l ≤ r/2 :=
      (shortGain_le hl hn).trans (by omega)
    have hbound : (bad p).card*(Fintype.card 𝕂)^shortGain (Window.m n d e r) k l ≤ k*S.card :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) hu')).trans
        (hd.trans (Nat.mul_le_mul_right _ hc))
    exact_mod_cast hbound
  · intro p hp x hx hbad hfx
    obtain ⟨hir,hpr,hmp,_⟩ := hi p hp
    obtain ⟨h₁,h₂,Z,Y,hw'⟩ := hs p hp x hx hfx
    apply axisShort H hr hS hx hmu hψ₀ hψ hu he hL hir hpr hmp hab hh hf
      h₁ h₂ hw' _ hk hl hn
    by_contra hno
    exact hbad (mem_filter.mpr ⟨hx,fun hz => h₁ (hz.symm ▸ dvd_zero _),
      fun hy => h₂ (hy.symm ▸ dvd_zero _), hno⟩)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l t : ℕ} {M L p a b h x : (Polynomial 𝕂)} {S I : Finset (Polynomial 𝕂)} {J : Finset (MonPair 𝕂)}
  {c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ} {mu : (Polynomial 𝕂) → ℤ} {ψ : (Polynomial 𝕂) → ℂ}

def ShortBands (n d e r : ℕ) (M L p h : (Polynomial 𝕂)) (z : (MonPair 𝕂)) : Prop :=
  ∃ U V : Finset (Polynomial 𝕂), z.1.val = (∏ P ∈ U,P) ∧ z.2.val = (∏ P ∈ V,P) ∧
    (∀ P ∈ U, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r) ∧
    (∀ P ∈ V, 2*P.natDegree ≤ r) ∧
    z.1.val.natDegree = Window.wideA n d e r ∧ z.2.val.natDegree = Window.wideV d e r ∧
    IsCoprime z.1.val (W (p*(M*L)) h)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem supportShort (hs : ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    (hf : weight M L a b (goodWeight (pairMixture J c)) p x ≠ 0) :
    ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y := by
  unfold weight goodWeight at hf
  split at hf
  · exact False.elim (hf rfl)
  next hn =>
    refine ⟨fun h => hn (.inl h),fun h => hn (.inr h),?_⟩
    unfold pairMixture at hf
    obtain ⟨z,hz,hv⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨U,V,h₁,h₂,hU,hV,ha,hb,hc⟩ := hs z hz (left_ne_zero_of_mul hv)
    have hw := right_ne_zero_of_mul hv
    unfold witnessWeight at hw
    split at hw
    · rename_i hd
      rw [h₁,h₂] at hd
      rw [h₁] at ha hc
      rw [h₂] at hb
      exact ⟨U,V,hU,hV,ha,hb,hd.1,hd.2,hc⟩
    · exact False.elim (hw rfl)

theorem axis_from_bands [Fintype (Polynomial.degreeLT 𝕂 (n-d-e))] (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hmon : ∀ p ∈ I, p.Monic)
    (ht : 6*t + 3 ≤ r)
    (hs : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    {A α ε : ℝ} (wc : BoxControl n r S I M L a b (pairMixture J c) A)
    (hc : ∑ p ∈ I, ∑ z ∈ J, c p z = 1)
    (hdual : ∀ χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ,
      (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*t ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
        (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) t ∧ x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α)
    (hsave : (Fintype.card 𝕂 : ℝ)^(12*t+4) * (α + ((2*n/r : ℕ) : ℝ) * A)^2 +
        (Fintype.card 𝕂 : ℝ)^(r-t) * (I.card * A^2) ≤ ε^2)
    (hbudget : (I.card:ℝ)*A*(shortCostConst (𝕂 := 𝕂) k l+k) ≤ ε*(Fintype.card 𝕂)^shortGain (Window.m n d e r) k l) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  let B := basisBox (𝕂 := 𝕂) (Window.m n d e r)
  have hB : B.Nonempty := card_pos.mp (by unfold B; rw [basisBox_card]; positivity)
  refine axis_estimate_of_mixture H ht hS mu ψ B
    (fun p hp => ⟨hmon p hp,(hi p hp).2.1⟩) hB
    (fun z hz => (basisBox_mem _ _).mp hz) wc hc hdual hsave ?_
  have hw (p : (Polynomial 𝕂)) (hp : p ∈ I) (x : (Polynomial 𝕂)) (hx : x ∈ S) :
      ‖weight M L a b (goodWeight (pairMixture J c)) p x‖ ≤ A :=
    (goodWeight_le (pairMixture J c) p _ _).trans (wc.amp x hx p hp)
  have hu' := axisWeighted H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn
    (weight M L a b (goodWeight (pairMixture J c))) wc.nonneg hw
    (fun p hp _ _ hfx => supportShort (hs p hp) hfx)
  apply le_of_mul_le_mul_right _ (by positivity :
    (0:ℝ) < (Fintype.card 𝕂)^shortGain (Window.m n d e r) k l)
  refine hu'.trans ?_
  rw [mul_assoc (B.card:ℝ), mul_assoc (S.card:ℝ) ε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Chowla02

end PureThree
end
