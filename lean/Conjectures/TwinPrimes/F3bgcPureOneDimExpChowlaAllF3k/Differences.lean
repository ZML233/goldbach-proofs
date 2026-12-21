import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Variance

/-
SPDX-License-Identifier: Apache-2.0
Differencing and the short range of the box estimate.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial Module

noncomputable def shortTwistMap (m t : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) :
    Polynomial.degreeLT 𝕂 (m-t) →ₗ[𝕂] (Polynomial.degreeLT 𝕂 t →ₗ[𝕂] 𝕂) where
  toFun b := (phase 𝕂 χ).comp ((lowPart m).comp
    ((LinearMap.mulRight 𝕂 b.val).comp (Polynomial.degreeLT 𝕂 t).subtype))
  map_add' := by
    intro b c
    apply LinearMap.ext
    intro a
    change phase 𝕂 χ (lowPart m (a.val*(b+c).val)) =
      phase 𝕂 χ (lowPart m (a.val*b.val)) + phase 𝕂 χ (lowPart m (a.val*c.val))
    rw [Submodule.coe_add, mul_add, map_add, map_add]
  map_smul' := by
    intro r b
    apply LinearMap.ext
    intro a
    change phase 𝕂 χ (lowPart m (a.val*(r • b).val)) = r • phase 𝕂 χ (lowPart m (a.val*b.val))
    rw [Submodule.coe_smul, mul_smul_comm, map_smul, map_smul]

end Chowla02

namespace Chowla02
open Polynomial Finset Module
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shortMul_degree (m t : ℕ) (a : Polynomial.degreeLT 𝕂 t) (b : Polynomial.degreeLT 𝕂 (m-t)) :
    (a.val*b.val).degree < ↑m := by
  by_cases ha : a.val = 0
  · simp [ha]
  by_cases hb : b.val = 0
  · simp [hb]
  have h₁ := (natDegree_lt_iff_degree_lt ha).mpr (mem_degreeLT.mp a.property)
  have h₂ := (natDegree_lt_iff_degree_lt hb).mpr (mem_degreeLT.mp b.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero ha hb), natDegree_mul ha hb]
  omega

noncomputable def shortMul (m t : ℕ) (a : Polynomial.degreeLT 𝕂 t) (b : Polynomial.degreeLT 𝕂 (m-t)) : Polynomial.degreeLT 𝕂 m :=
  ⟨a.val*b.val, mem_degreeLT.mpr (shortMul_degree m t a b)⟩

theorem shortMulti_identity (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : Polynomial.degreeLT 𝕂 t) (x : Polynomial.degreeLT 𝕂 m), x.val = a.val*b.val → χ x = 1)
    (f : Polynomial.degreeLT 𝕂 m → ℂ) :
    ((Fintype.card 𝕂 : ℂ)^t * Fintype.card B₀) * ∑ w : Polynomial.degreeLT 𝕂 m, χ w * f w =
      ∑ w : Polynomial.degreeLT 𝕂 m, χ w * ∑ b : B₀, ∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b.val) := by
  have hs (b : B₀) (a : Polynomial.degreeLT 𝕂 t) :
      (∑ w : Polynomial.degreeLT 𝕂 m, χ w * f (w + shortMul m t a b.val)) = ∑ w : Polynomial.degreeLT 𝕂 m, χ w * f w := by
    have he := hB b.val b.property a (shortMul m t a b.val) rfl
    calc
      _ = ∑ w : Polynomial.degreeLT 𝕂 m, χ (w + shortMul m t a b.val) * f (w + shortMul m t a b.val) := by
        simp only [χ.map_add_eq_mul, he, mul_one]
      _ = _ := Equiv.sum_comp (Equiv.addRight (shortMul m t a b.val)) (fun w => χ w * f w)
  symm
  calc
    _ = ∑ b : B₀, ∑ a : Polynomial.degreeLT 𝕂 t, ∑ w : Polynomial.degreeLT 𝕂 m, χ w * f (w + shortMul m t a b.val) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [hs, sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, Nat.cast_pow]
      ring

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def shortBad (m t : ℕ) (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t)))
    [Fintype B₀] (S : Finset (Polynomial 𝕂)) : Finset B₀ :=
  univ.filter fun b : B₀ => ∃ P ∈ S, P ∣ b.val.val

variable {m t j : ℕ} {S : Finset (Polynomial 𝕂)}

theorem shortBad_card (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀]
    (hB : (Fintype.card 𝕂)^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree) :
    (shortBad m t B₀ S).card * (Fintype.card 𝕂)^(j-t) ≤ S.card * Fintype.card B₀ := by
  let T (P : (Polynomial 𝕂)) := univ.filter fun b : B₀ => P ∣ b.val.val
  have ht (P : (Polynomial 𝕂)) (hp : P ∈ S) : (T P).card * (Fintype.card 𝕂)^(j-t) ≤ Fintype.card B₀ := by
    obtain ⟨hn,hd⟩ := hS P hp
    have hu : (T P).card ≤ (Fintype.card 𝕂)^(m-t-P.natDegree) := by
      refine le_trans ?_ (countFiber hn (m-t) 0)
      refine card_le_card_of_injOn (fun b : B₀ => b.val.val) ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp b.val.property), ?_⟩
        rw [sub_zero]
        exact (mem_filter.mp hb).2
      · exact fun _ _ _ _ he => Subtype.ext (Subtype.ext he)
    refine (Nat.mul_le_mul_right _ hu).trans (le_trans ?_ hB)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
    omega
  have hs : shortBad m t B₀ S ⊆ S.biUnion T := by
    intro b hb
    obtain ⟨P,hp,hd⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t j : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : Polynomial.degreeLT 𝕂 t) (x : Polynomial.degreeLT 𝕂 m), x.val = a.val*b.val → χ x = 1)
    (f : Polynomial.degreeLT 𝕂 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)

include hB hf

theorem shortTriangle (S : Finset (Polynomial 𝕂)) :
    (Fintype.card 𝕂 : ℝ)^t * Fintype.card B₀ * ‖∑ w : Polynomial.degreeLT 𝕂 m, χ w*f w‖ ≤
      (∑ w : Polynomial.degreeLT 𝕂 m, ∑ b ∈ univ \ shortBad m t B₀ S,
        ‖∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b.val)‖) +
      (Fintype.card 𝕂 : ℝ)^m * (Fintype.card 𝕂)^t * (shortBad m t B₀ S).card := by
  let T := shortBad m t B₀ S
  let F (w : Polynomial.degreeLT 𝕂 m) (b : B₀) := ∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b.val)
  have hF (w : Polynomial.degreeLT 𝕂 m) (b : B₀) : ‖F w b‖ ≤ (Fintype.card 𝕂 : ℝ)^t := by
    unfold F
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun a _ => hf (w + shortMul m t a b.val))).trans ?_
    rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
      Nat.cast_pow]
  have hw (w : Polynomial.degreeLT 𝕂 m) : ‖χ w * ∑ b : B₀, F w b‖ ≤
      (∑ b ∈ univ \ T, ‖F w b‖) + T.card * (Fintype.card 𝕂 : ℝ)^t := by
    rw [norm_mul, χ.norm_apply, one_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_sdiff (subset_univ T)]
    apply add_le_add le_rfl
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := T) (fun b _ => hF w b)
  have he := congrArg (fun z : ℂ => ‖z‖) (shortMulti_identity m t χ B₀ hB f)
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at he
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun w _ => hw w)).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul,
    Nat.cast_pow]
  apply add_le_add le_rfl
  unfold T
  exact le_of_eq (by ring)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t : ℕ} {S : Finset (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Finset

variable {X Y : Type*} [Fintype Y] [DecidableEq Y]

def shortMult (S : Finset X) (p : X → Y) (y : Y) : ℕ :=
  (S.filter fun x => p x = y).card

theorem shortMult_sum (S : Finset X) (p : X → Y) (F : Y → ℝ) :
    (∑ x ∈ S, F (p x)) = ∑ y, (shortMult S p y : ℝ) * F y := by
  rw [← sum_fiberwise' S p F]
  simp only [sum_const, nsmul_eq_mul, shortMult]

theorem shortHolder (S : Finset X) (p : X → Y) (F : Y → ℝ) (r : ℕ) (hr : 0 < r) :
    (∑ x ∈ S, |F (p x)|)^(2*r) ≤
      (S.card : ℝ)^(2*r-2) * (∑ y, (shortMult S p y : ℝ)^2) *
        ∑ y, |F y|^(2*r) := by
  have hj := pow_sum_le_card_mul_sum_pow
    (s := S) (f := fun x => |F (p x)|) (fun _ _ => abs_nonneg _) (r-1)
  rw [Nat.sub_add_cancel hr] at hj
  have hn : 0 ≤ ∑ x ∈ S, |F (p x)| := sum_nonneg fun _ _ => abs_nonneg _
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun y => (shortMult S p y : ℝ))
    (fun y => |F y|^r)
  rw [Nat.mul_comm 2 r, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hn r) hj 2).trans ?_
  rw [mul_pow, ← pow_mul, show (r-1)*2 = r*2-2 by omega, mul_assoc,
    shortMult_sum S p (fun y => |F y|^r)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  simpa only [pow_mul] using hc

theorem shortMult_collision (S : Finset X) (p : X → Y) :
    (∑ y, (shortMult S p y : ℝ)^2) =
      (((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) := by
  have he : ∑ x ∈ S, shortMult S p (p x) =
      ((S ×ˢ S).filter fun z => p z.1 = p z.2).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [shortMult, card_filter]
    exact sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← he, Nat.cast_sum, shortMult_sum S p (fun y => (shortMult S p y : ℝ))]
  simp only [sq]

theorem shortHolder_collision (S : Finset X) (p : X → Y) (F : Y → ℝ) (r : ℕ) (hr : 0 < r) :
    (∑ x ∈ S, |F (p x)|)^(2*r) ≤
      (S.card : ℝ)^(2*r-2) * (((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) *
        ∑ y, |F y|^(2*r) := by
  rw [← shortMult_collision]
  exact shortHolder S p F r hr

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def shortGoodPairs (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)]
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀] (S : Finset (Polynomial 𝕂)) :
    Finset ((Polynomial 𝕂) × (Polynomial 𝕂)) :=
  ((univ : Finset (Polynomial.degreeLT 𝕂 m)) ×ˢ (univ \ shortBad m t B₀ S)).image
    fun z => (z.1.val,z.2.val.val)

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shortGoodPairs_sum (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)]
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀] (S : Finset (Polynomial 𝕂))
    (G : (Polynomial 𝕂) × (Polynomial 𝕂) → ℝ) :
    (∑ z ∈ shortGoodPairs m t B₀ S, G z) =
      ∑ w : Polynomial.degreeLT 𝕂 m, ∑ b ∈ univ \ shortBad m t B₀ S, G (w.val,b.val.val) := by
  have hi : Function.Injective (fun z : Polynomial.degreeLT 𝕂 m × B₀ => (z.1.val,z.2.val.val)) := by
    intro z z' he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (Subtype.ext (congrArg Prod.snd he)))
  rw [shortGoodPairs, sum_image hi.injOn, sum_product]

omit [CharP 𝕂 3] in
theorem shortGoodPairs_card (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)]
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀] (S : Finset (Polynomial 𝕂)) :
    (shortGoodPairs m t B₀ S).card ≤ (Fintype.card 𝕂)^m * Fintype.card B₀ := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, degreeLT_card_three]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

variable {m t j : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]
    (χ : AddChar (Polynomial.degreeLT 𝕂 m) ℂ) (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : Polynomial.degreeLT 𝕂 t) (x : Polynomial.degreeLT 𝕂 m), x.val = a.val*b.val → χ x = 1)
    (f : Polynomial.degreeLT 𝕂 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    {S : Finset (Polynomial 𝕂)} (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (hc : (Fintype.card 𝕂)^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (p : (Polynomial 𝕂) × (Polynomial 𝕂) → Y) (F : Y → ℝ)
    (hF : ∀ (w : Polynomial.degreeLT 𝕂 m) (b : B₀), b ∉ shortBad m t B₀ S →
      ‖∑ a : Polynomial.degreeLT 𝕂 t, f (w + shortMul m t a b.val)‖ ≤ |F (p (w.val,b.val.val))|)
    (r : ℕ) (hr : 0 < r)

include hB hf hmt htj hjm hc hS hF hr

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {b : (Polynomial 𝕂)}

section Local
variable {P : (Polynomial 𝕂)} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
  [DecidableEq (AdjoinRoot P)]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortRatio_term (hb : AdjoinRoot.mk P b ≠ 0) (w a c : (Polynomial 𝕂)) :
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c)) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) *
        quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) := by
  rw [← map_mul, mul_add, mul_div_cancel₀ _ hb]
  apply congrArg (quadraticChar (AdjoinRoot P))
  rw [map_add, map_add, map_mul, map_add]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortRatio_unit (hb : AdjoinRoot.mk P b ≠ 0) (n : ℕ) :
    |(quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) : ℝ) ^ n| = 1 := by
  rw [abs_pow]
  rcases quadraticChar_dichotomy hb with h | h <;> simp [h]

end Local

section Product
variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

end Product
end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S T : Finset (Polynomial 𝕂)} {n K : ℕ}

theorem shortCRT_nonzero {R : (Polynomial 𝕂)} (hR : R ≠ 0) (n : ℕ) (x : (Polynomial 𝕂)) :
    ((basisBox (𝕂 := 𝕂) n).filter fun U => U ≠ 0 ∧ R ∣ U-x).card ≤ (Fintype.card 𝕂)^(n-R.natDegree) := by
  refine (card_le_card ?_).trans (countFiber hR n x)
  intro U hu
  obtain ⟨hm,_,hd⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hm,hd⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} {P b u v : (Polynomial 𝕂)} {t : ℕ}

omit [CharP 𝕂 3] in
theorem shortLock_diff (hP : P.Monic) (ht : t ≤ P.natDegree)
    {x y : (Polynomial 𝕂)} (hx : x ∈ basisBox (𝕂 := 𝕂) t) (hy : y ∈ basisBox (𝕂 := 𝕂) t) (hne : x ≠ y) :
    ¬ P ∣ x - y := by
  intro hd
  have hx' : x ∈ Polynomial.degreeLT 𝕂 t := mem_degreeLT.mpr ((basisBox_mem t x).mp hx)
  have hy' : y ∈ Polynomial.degreeLT 𝕂 t := mem_degreeLT.mpr ((basisBox_mem t y).mp hy)
  have hn := sub_ne_zero.mpr hne
  have hlo := hP.natDegree_le_of_dvd hn hd
  have hhi : (x-y).natDegree < t :=
    (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((Polynomial.degreeLT 𝕂 t).sub_mem hx' hy'))
  omega

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {P b u v : (Polynomial 𝕂)} {t : ℕ}

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {n d t K B A : ℕ}

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {ι : Type*} [Fintype ι] {S T J : Finset (Polynomial 𝕂)} {t n : ℕ}

variable (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree)
  (hT : T ⊆ basisBox (𝕂 := 𝕂) n) (hb : ∀ b ∈ T, ∀ P ∈ S, ¬P ∣ b)
  (a : ι → (Polynomial 𝕂)) (ha : ∀ i, a i ∈ basisBox (𝕂 := 𝕂) t)
  (u v : (Polynomial 𝕂) → (Polynomial 𝕂)) (huv : ∀ P ∈ S, ¬ P ∣ v P-u P)
  (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card))
include hS hT hb ha huv ho

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def shortCollisions (R c : (Polynomial 𝕂)) (T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) :=
  (T ×ˢ T).filter fun z =>
    R ∣ z.1.2*(z.2.1-z.1.1) - (z.2.2-z.1.2)*(z.1.1+c)

noncomputable def shortReps (R c : (Polynomial 𝕂)) (m n : ℕ) (w v : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  (basisBox (𝕂 := 𝕂) (m+n)).filter fun U => U ≠ 0 ∧ R ∣ U - v*(w+c)

noncomputable def shortDivs (n : ℕ) (U : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  (basisBox (𝕂 := 𝕂) n).filter fun b => b ∣ U

variable {m n H D : ℕ} {R c : (Polynomial 𝕂)} {T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))} {B : Finset (Polynomial 𝕂)}

noncomputable def shortCode (z : ((Polynomial 𝕂) × (Polynomial 𝕂)) × ((Polynomial 𝕂) × (Polynomial 𝕂))) :=
  ((z.1.1,z.2.2-z.1.2),(z.1.2*(z.2.1-z.1.1),z.1.2))

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shortCode_injOn (R c : (Polynomial 𝕂)) (T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) :
    Set.InjOn (shortCode (𝕂 := 𝕂))
      ↑((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0) := by
  rintro ⟨⟨w,b⟩,z,d⟩ hx ⟨⟨w',b'⟩,z',d'⟩ _ he
  have hb : b ≠ 0 := left_ne_zero_of_mul (mem_filter.mp hx).2
  simp only [shortCode, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hd⟩,hz,rfl⟩ := he
  have he₁ := sub_left_inj.mp hd
  have he₂ := sub_left_inj.mp (mul_left_cancel₀ hb hz)
  rw [he₁,he₂]

omit [CharP 𝕂 3] in
theorem shortReps_mem {w z b d : (Polynomial 𝕂)} (hw : w ∈ Polynomial.degreeLT 𝕂 m) (hz : z ∈ Polynomial.degreeLT 𝕂 m)
    (hb : b ∈ Polynomial.degreeLT 𝕂 n) (he : R ∣ b*(z-w) - (d-b)*(w+c)) (hne : b*(z-w) ≠ 0) :
    b*(z-w) ∈ shortReps R c m n w (d-b) := by
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hne,he⟩
  have hb' := (natDegree_lt_iff_degree_lt (left_ne_zero_of_mul hne)).mpr (mem_degreeLT.mp hb)
  have hz' := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hne)).mpr
    (mem_degreeLT.mp ((Polynomial.degreeLT 𝕂 m).sub_mem hz hw))
  exact (natDegree_lt_iff_degree_lt hne).mp (natDegree_mul_le.trans_lt (by omega))

theorem shortInject (hT : ∀ p ∈ T, p.1 ∈ Polynomial.degreeLT 𝕂 m ∧ p.2 ∈ Polynomial.degreeLT 𝕂 n)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hH : ∀ w ∈ basisBox (𝕂 := 𝕂) m, ∀ v ∈ B, (shortReps R c m n w v).card ≤ H)
    (hD : ∀ U ∈ basisBox (𝕂 := 𝕂) (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    ((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0).card ≤
      (Fintype.card 𝕂)^m * B.card * H * D := by
  let A := basisBox (𝕂 := 𝕂) m ×ˢ B
  let L (s : (Polynomial 𝕂) × (Polynomial 𝕂)) := (shortReps R c m n s.1 s.2).biUnion fun U =>
    ({U} : Finset (Polynomial 𝕂)) ×ˢ shortDivs n U
  let C := A.biUnion fun s => ({s} : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) ×ˢ L s
  have hL (s : (Polynomial 𝕂) × (Polynomial 𝕂)) (hs : s ∈ A) : (L s).card ≤ H * D := by
    obtain ⟨hw,hv⟩ := mem_product.mp hs
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _U ∈ shortReps R c m n s.1 s.2, D := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨hm,hn,_⟩ := mem_filter.mp hU
        rw [card_product, card_singleton, one_mul]
        exact hD U hm hn
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right D (hH s.1 hw s.2 hv)
  have hC : C.card ≤ (Fintype.card 𝕂)^m * B.card * H * D := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ A, H * D := by
        refine sum_le_sum fun s hs => ?_
        rw [card_product, card_singleton, one_mul]
        exact hL s hs
      _ = _ := by
        rw [sum_const, Nat.nsmul_eq_mul, show A = basisBox (𝕂 := 𝕂) m ×ˢ B by rfl,
          card_product, basisBox_card, mul_assoc _ H D]
  refine le_trans (card_le_card_of_injOn shortCode ?_ (shortCode_injOn R c T)) hC
  rintro ⟨⟨w,b⟩,z,d⟩ hx
  obtain ⟨ht,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,he⟩ := mem_filter.mp ht
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hw,hb⟩ := hT _ hp₁
  have hz := (hT _ hp₂).1
  have hv := hB _ hp₁ _ hp₂
  have hU : b*(z-w) ∈ shortReps R c m n w (d-b) :=
    shortReps_mem (d := d) hw hz hb he hne
  have ha : (w,d-b) ∈ A := mem_product.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),hv⟩
  have hu : b ∈ shortDivs n (b*(z-w)) :=
    mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hb),dvd_mul_right _ _⟩
  exact mem_biUnion.mpr ⟨(w,d-b),ha,mem_product.mpr
    ⟨mem_singleton_self _,mem_biUnion.mpr
      ⟨b*(z-w),hU,mem_product.mpr ⟨mem_singleton_self _,hu⟩⟩⟩⟩

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset (Polynomial 𝕂)} {m n : ℕ}

theorem shortZero_pairs (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : (Polynomial 𝕂)) :
    (((basisBox (𝕂 := 𝕂) m) ×ˢ (basisBox (𝕂 := 𝕂) n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)).card ≤
      2^S.card * (Fintype.card 𝕂)^(m + (n-(∏ P ∈ S, P).natDegree)) := by
  let D (J : Finset (Polynomial 𝕂)) := ∏ P ∈ J, P
  let C (J : Finset (Polynomial 𝕂)) :=
    ((basisBox (𝕂 := 𝕂) m).filter fun w => D (S \ J) ∣ w - (-c)) ×ˢ
      ((basisBox (𝕂 := 𝕂) n).filter fun v => D J ∣ v - 0)
  have hsub : (((basisBox (𝕂 := 𝕂) m) ×ˢ (basisBox (𝕂 := 𝕂) n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)) ⊆ S.powerset.biUnion C := by
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hw,hv⟩ := mem_product.mp hz
    let J := S.filter fun P => P ∣ z.2
    have hj : J ⊆ S := filter_subset _ _
    refine mem_biUnion.mpr ⟨J,mem_powerset.mpr hj,mem_product.mpr
      ⟨mem_filter.mpr ⟨hw,?_⟩,mem_filter.mpr ⟨hv,?_⟩⟩⟩
    · rw [sub_neg_eq_add]
      apply varShared_prod_dvd (fun P hp => hS P (mem_sdiff.mp hp).1)
      intro P hp
      obtain ⟨hP,hJ⟩ := mem_sdiff.mp hp
      have ha := (hS P hP).2.prime.dvd_or_dvd ((dvd_prod_of_mem (fun Q => Q) hP).trans hd)
      exact ha.resolve_left fun hh => hJ (mem_filter.mpr ⟨hP,hh⟩)
    · rw [sub_zero]
      exact varShared_prod_dvd (fun P hp => hS P (hj hp)) (fun _ hp => (mem_filter.mp hp).2)
  refine (card_le_card hsub).trans ?_
  rw [← card_powerset]
  refine card_biUnion_le_card_mul _ C _ ?_
  intro J hJ
  have hj := mem_powerset.mp hJ
  have hnz (I : Finset (Polynomial 𝕂)) (hi : I ⊆ S) : D I ≠ 0 :=
    (monic_prod_of_monic I (fun P => P) (fun P hp => (hS P (hi hp)).1)).ne_zero
  have hj' : S \ J ⊆ S := sdiff_subset
  have he : (∏ P ∈ S,P).natDegree = (D (S \ J)).natDegree + (D J).natDegree := by
    rw [← natDegree_mul (hnz _ hj') (hnz _ hj)]
    exact congrArg natDegree (prod_sdiff hj).symm
  unfold C
  rw [card_product]
  refine (Nat.mul_le_mul (countFiber (hnz _ hj') m (-c)) (countFiber (hnz _ hj) n 0)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
  omega

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n D : ℕ} {S B : Finset (Polynomial 𝕂)} {T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))}

theorem shortCollision_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : (Polynomial 𝕂))
    (hT : ∀ p ∈ T, p.1 ∈ Polynomial.degreeLT 𝕂 m ∧ p.2 ∈ Polynomial.degreeLT 𝕂 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) :
    ((shortCollisions (∏ P ∈ S, P) c T).filter fun z =>
      z.1.2*(z.2.1-z.1.1) = 0).card ≤
      2^S.card * (Fintype.card 𝕂)^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card := by
  let R := ∏ P ∈ S, P
  let Z := (shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0
  let U := (basisBox (𝕂 := 𝕂) m ×ˢ basisBox (𝕂 := 𝕂) n).filter fun s => R ∣ s.2*(s.1+c)
  let code (z : ((Polynomial 𝕂) × (Polynomial 𝕂)) × ((Polynomial 𝕂) × (Polynomial 𝕂))) := ((z.1.1,z.2.2-z.1.2),z.1.2)
  have he (z) (hz : z ∈ Z) : z.2.1 = z.1.1 := by
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    have ht := (mem_product.mp (mem_filter.mp hp).1).1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (hb z.1 ht).2)
  have hi : Set.InjOn code (↑Z : Set (((Polynomial 𝕂) × (Polynomial 𝕂)) × ((Polynomial 𝕂) × (Polynomial 𝕂)))) := by
    intro u hu v hv heq
    simp only [code, Prod.mk.injEq] at heq
    obtain ⟨⟨hw,hd⟩,hb'⟩ := heq
    rw [hb'] at hd
    exact Prod.ext (Prod.ext hw hb')
      (Prod.ext ((he u hu).trans (hw.trans (he v hv).symm)) (sub_left_inj.mp hd))
  have hm : ∀ z ∈ Z, code z ∈ U ×ˢ B := by
    intro z hz
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    rw [hz',zero_sub,dvd_neg] at hd
    obtain ⟨hw,hb'⟩ := hT _ hu
    have hdiff := (Polynomial.degreeLT 𝕂 n).sub_mem (hT _ hv).2 hb'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),
        (basisBox_mem _ _).mpr (mem_degreeLT.mp hdiff)⟩,hd⟩,(hb _ hu).1⟩
  refine (card_le_card_of_injOn code hm hi).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_right _ (shortZero_pairs hS hn c)

theorem shortCollision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : (Polynomial 𝕂))
    (hT : ∀ p ∈ T, p.1 ∈ Polynomial.degreeLT 𝕂 m ∧ p.2 ∈ Polynomial.degreeLT 𝕂 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hD : ∀ U ∈ basisBox (𝕂 := 𝕂) (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c T).card ≤
      2^S.card * (Fintype.card 𝕂)^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card +
      (Fintype.card 𝕂)^m * B.card * (Fintype.card 𝕂)^(m+n-(∏ P ∈ S, P).natDegree) * D := by
  let R := ∏ P ∈ S, P
  have hR : R ≠ 0 := prod_ne_zero_iff.mpr fun P hp => (hS P hp).1.ne_zero
  have hH : ∀ w ∈ basisBox (𝕂 := 𝕂) m, ∀ v ∈ B,
      (shortReps R c m n w v).card ≤ (Fintype.card 𝕂)^(m+n-R.natDegree) :=
    fun w _ v _ => shortCRT_nonzero hR (m+n) (v*(w+c))
  rw [← card_filter_add_card_filter_not
    (s := shortCollisions R c T) (fun z => z.1.2*(z.2.1-z.1.1) = 0)]
  exact Nat.add_le_add (shortCollision_zero hS hn c hT hb) (shortInject hT hB hH hD)

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {m n D : ℕ} {R c w z v : (Polynomial 𝕂)} {T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))} {B : Finset (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t D : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] {B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))}
    [Fintype B₀] {S : Finset (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem shortGood_unit (p : (Polynomial 𝕂) × (Polynomial 𝕂)) (hp : p ∈ shortGoodPairs m t B₀ S)
    (P : (Polynomial 𝕂)) (hP : P ∈ S) : ¬ P ∣ p.2 := by
  obtain ⟨⟨w,b⟩,ht,rfl⟩ := mem_image.mp hp
  have hb : b ∉ shortBad m t B₀ S := (mem_sdiff.mp (mem_product.mp ht).2).2
  exact fun hd => hb (mem_filter.mpr ⟨mem_univ _,P,hP,hd⟩)

theorem shortGood_data (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)]
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀] (hne : S.Nonempty) :
    let T := shortGoodPairs m t B₀ S
    ∃ B : Finset (Polynomial 𝕂), B.card = Fintype.card B₀ ∧
      (∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) ∧ (∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B) := by
  let B := univ.image (fun b : B₀ => b.val.val)
  have hc : B.card = Fintype.card B₀ := by
    have hi : Function.Injective (fun b : B₀ => b.val.val) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    unfold B
    rw [card_image_of_injective _ hi, card_univ]
  have hb (p : (Polynomial 𝕂) × (Polynomial 𝕂)) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.2 ∈ B ∧ p.2 ≠ 0 := by
    obtain ⟨P,hP⟩ := hne
    have hh := shortGood_unit p hp P hP
    refine ⟨?_,fun he => hh (by rw [he]; exact dvd_zero _)⟩
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have hB (p : (Polynomial 𝕂) × (Polynomial 𝕂)) (hp : p ∈ shortGoodPairs m t B₀ S)
      (q : (Polynomial 𝕂) × (Polynomial 𝕂)) (hq : q ∈ shortGoodPairs m t B₀ S) : q.2-p.2 ∈ B := by
    obtain ⟨b,_,eb⟩ := mem_image.mp (hb p hp).1
    obtain ⟨d,_,ed⟩ := mem_image.mp (hb q hq).1
    rw [← eb, ← ed]
    exact mem_image.mpr ⟨d-b,mem_univ _,rfl⟩
  exact ⟨B,hc,hb,hB⟩

theorem shortGood_collision (m t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)]
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (c : (Polynomial 𝕂))
    (hD : ∀ U ∈ basisBox (𝕂 := 𝕂) (m+(m-t)), U ≠ 0 → (shortDivs (m-t) U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c (shortGoodPairs m t B₀ S)).card ≤
      2^S.card * (Fintype.card 𝕂)^(m + (m-t-(∏ P ∈ S, P).natDegree)) * Fintype.card B₀ +
      (Fintype.card 𝕂)^m * Fintype.card B₀ * (Fintype.card 𝕂)^(m+(m-t)-(∏ P ∈ S, P).natDegree) * D := by
  obtain ⟨B,hc,hb,hB⟩ := shortGood_data m t B₀ hne
  have hT (p : (Polynomial 𝕂) × (Polynomial 𝕂)) (hp : p ∈ shortGoodPairs m t B₀ S) :
      p.1 ∈ Polynomial.degreeLT 𝕂 m ∧ p.2 ∈ Polynomial.degreeLT 𝕂 (m-t) := by
    obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨w.property,b.val.property⟩
  rw [← hc]
  exact shortCollision hS (Nat.sub_le _ _) c hT hb hB hD

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def shortResidue (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
    (c : (Polynomial 𝕂)) (p : (Polynomial 𝕂) × (Polynomial 𝕂)) : (P : S) → AdjoinRoot P.val :=
  fun P => AdjoinRoot.mk P.val (p.1+c) / AdjoinRoot.mk P.val p.2

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortResidue_local {P : (Polynomial 𝕂)} [Fact (Irreducible P)] {p q : (Polynomial 𝕂) × (Polynomial 𝕂)}
    (hp : ¬ P ∣ p.2) (hq : ¬ P ∣ q.2) (c : (Polynomial 𝕂)) :
    AdjoinRoot.mk P (p.1+c) / AdjoinRoot.mk P p.2 =
      AdjoinRoot.mk P (q.1+c) / AdjoinRoot.mk P q.2 ↔
    P ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have hp' : AdjoinRoot.mk P p.2 ≠ 0 := fun h => hp (AdjoinRoot.mk_eq_zero.mp h)
  have hq' : AdjoinRoot.mk P q.2 ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  rw [show p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) =
        (q.1+c)*p.2 - (p.1+c)*q.2 by ring,
    ← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_mul, sub_eq_zero, div_eq_div_iff hp' hq']
  exact eq_comm

variable {S : Finset (Polynomial 𝕂)} [∀ P : S, Fact (Irreducible P.val)]

theorem shortResidue_eq_iff {p q : (Polynomial 𝕂) × (Polynomial 𝕂)}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hp : ∀ P ∈ S, ¬ P ∣ p.2) (hq : ∀ P ∈ S, ¬ P ∣ q.2) (c : (Polynomial 𝕂)) :
    shortResidue S c p = shortResidue S c q ↔
      (∏ P ∈ S, P) ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) := by
  have he (P : S) : shortResidue S c p P = shortResidue S c q P ↔
      P.val ∣ p.2*(q.1-p.1) - (q.2-p.2)*(p.1+c) :=
    shortResidue_local (p := p) (q := q) (hp P.val P.property) (hq P.val P.property) c
  constructor
  · intro h
    exact varShared_prod_dvd hS fun P hP => (he ⟨P,hP⟩).mp (congrFun h ⟨P,hP⟩)
  · intro h
    exact funext fun P => (he P).mpr ((dvd_prod_of_mem (fun Q => Q) P.property).trans h)

theorem shortResidue_collisions [∀ P : S, DecidableEq (AdjoinRoot P.val)] {T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hb : ∀ p ∈ T, ∀ P ∈ S, ¬ P ∣ p.2) (c : (Polynomial 𝕂)) :
    ((T ×ˢ T).filter fun z => shortResidue S c z.1 = shortResidue S c z.2) =
      shortCollisions (∏ P ∈ S, P) c T := by
  ext z
  rw [shortCollisions, mem_filter, mem_filter]
  apply and_congr_right
  intro hz
  exact shortResidue_eq_iff hS (hb _ (mem_product.mp hz).1) (hb _ (mem_product.mp hz).2) c

end Chowla02

namespace Chowla02
open Polynomial Module

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n t : ℕ} {S : Finset (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem shortOne_volume (S : Finset (Polynomial 𝕂)) [∀ P : S, Fintype (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic) :
    (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) = (Fintype.card 𝕂)^(∏ P ∈ S, P).natDegree := by
  rw [natDegree_prod S _ (fun P hp => (hS P hp).ne_zero),
    ← sum_coe_sort S (fun P => P.natDegree), ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun P _ => ?_
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' (hS P.val P.property)).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def shortSingle (c : (Polynomial 𝕂)) {m : ℕ} (w : Polynomial.degreeLT 𝕂 m) : ℂ :=
  ((∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val (w.val+c)) : ℝ)) : ℝ)

theorem shortSingle_bound (c : (Polynomial 𝕂)) {m : ℕ} (w : Polynomial.degreeLT 𝕂 m) :
    ‖shortSingle S c w‖ ≤ 1 := by
  rw [shortSingle, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun P _ => ?_
  by_cases he : AdjoinRoot.mk P.val (w.val+c) = 0
  · simp [he]
  · exact le_of_eq (by simpa only [pow_one] using shortRatio_unit he 1)

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t n r D : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem diffPack_extract {r : ℕ} (hr : 0 < r) (S : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ S, P.natDegree ≤ r) (hs : r ≤ ∑ P ∈ S, P.natDegree) :
    ∃ U ⊆ S, r ≤ (∑ P ∈ U, P.natDegree) ∧ (∑ P ∈ U, P.natDegree) ≤ 2*r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty] at hs
    omega
  | @insert P S hP ih =>
    by_cases h : r ≤ ∑ Q ∈ S, Q.natDegree
    · obtain ⟨U,hu,hlo,hhi⟩ := ih (fun Q hQ => hd Q (mem_insert_of_mem hQ)) h
      exact ⟨U,hu.trans (subset_insert _ _),hlo,hhi⟩
    · refine ⟨insert P S, Subset.rfl, hs, ?_⟩
      rw [sum_insert hP]
      have := hd P (mem_insert_self _ _)
      omega

theorem diffPack_nonempty {r : ℕ} (hr : 0 < r) (S : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ S, P.natDegree ≤ r) :
    ∃ C : Finset (Finset (Polynomial 𝕂)), C.biUnion id = S ∧
      Set.PairwiseDisjoint (↑C : Set (Finset (Polynomial 𝕂))) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*r) ∧
      C.card ≤ (∑ P ∈ S, P.natDegree)/r + 1 ∧ (∀ U ∈ C, U.Nonempty) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : r ≤ ∑ P ∈ S, P.natDegree
    · obtain ⟨U,hu,hlo,hhi⟩ := diffPack_extract hr S hd hs
      have hne : U.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hlo
        omega
      obtain ⟨C,hcover,hdis,hsmall,hcard,hneC⟩ :=
        ih (S \ U) (sdiff_ssubset hu hne) (fun P h => hd P (mem_sdiff.mp h).1)
      refine ⟨insert U C, ?_, ?_, ?_, ?_, ?_⟩
      · rw [biUnion_insert, id_eq, hcover, union_sdiff_of_subset hu]
      · rw [coe_insert]
        apply hdis.insert
        intro V hv _
        apply disjoint_left.mpr
        intro P hPu hPv
        have h : P ∈ C.biUnion id := mem_biUnion.mpr ⟨V,hv,hPv⟩
        rw [hcover] at h
        exact (mem_sdiff.mp h).2 hPu
      · rw [forall_mem_insert]
        exact ⟨hhi,hsmall⟩
      · have hx : (∑ P ∈ S \ U, P.natDegree) + r ≤ ∑ P ∈ S, P.natDegree := by
          exact (Nat.add_le_add_left hlo _).trans (sum_sdiff hu).le
        have hy : (∑ P ∈ S \ U, P.natDegree)/r + 1 ≤ (∑ P ∈ S, P.natDegree)/r := by
          rw [← Nat.add_div_right _ hr]
          exact Nat.div_le_div_right hx
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (hcard.trans hy) 1)
      · rw [forall_mem_insert]
        exact ⟨hne,hneC⟩
    · by_cases he : S.Nonempty
      · refine ⟨{S}, by simp, by simp, ?_, ?_, ?_⟩
        · simpa using (show (∑ P ∈ S, P.natDegree) ≤ 2*r by omega)
        · rw [card_singleton]
          exact Nat.le_add_left 1 _
        · simpa using he
      · rw [not_nonempty_iff_eq_empty.mp he]
        exact ⟨∅, by simp⟩

theorem diffPack {r : ℕ} (hr : 0 < r) (S : Finset (Polynomial 𝕂))
    (hd : ∀ P ∈ S, P.natDegree ≤ r) :
    ∃ C : Finset (Finset (Polynomial 𝕂)), C.biUnion id = S ∧
      Set.PairwiseDisjoint (↑C : Set (Finset (Polynomial 𝕂))) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*r) ∧
      C.card ≤ (∑ P ∈ S, P.natDegree)/r + 1 := by
  obtain ⟨C,hcover,hdis,hsmall,hcard,_⟩ := diffPack_nonempty hr S hd
  exact ⟨C,hcover,hdis,hsmall,hcard⟩

end Chowla02

namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]

theorem diffStep_average (L : H →+ V) (g F : V → ℂ) (hp : ∀ v h, g (v+L h) = g v) :
    (𝔼 v : V, g v * F v) = 𝔼 v : V, g v * 𝔼 h : H, F (v+L h) := by
  have hs (h : H) : (𝔼 v : V, g v * F (v+L h)) = 𝔼 v : V, g v * F v := by
    refine Fintype.expect_equiv (Equiv.addRight (L h)) _ _ fun v => ?_
    change g v * F (v+L h) = g (v+L h) * F (v+L h)
    rw [hp]
  simp_rw [mul_expect]
  rw [expect_comm]
  simp_rw [hs]
  exact (Fintype.expect_const _).symm

theorem diffStep_energy (L : H →+ V) (F : V → ℂ) :
    ((𝔼 v : V, ‖𝔼 h : H, F (v+L h)‖^2 : ℝ) : ℂ) =
      𝔼 h : H, 𝔼 v : V, F (v+L h) * conj (F v) := by
  let A (v : V) := 𝔼 h : H, F (v+L h)
  have hA (v : V) (h : H) : A (v+L h) = A v := by
    refine Fintype.expect_equiv (Equiv.addLeft h) _ _ fun a => ?_
    change F (v+L h+L a) = F (v+L (h+a))
    rw [map_add, add_assoc]
  have hn (v : V) : (𝔼 h : H, conj (F (v+L h))) = conj (A v) := by
    simp only [A, expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  calc
    _ = 𝔼 v : V, A v * conj (A v) := by
      change ((𝔼 v : V, ‖A v‖^2 : ℝ) : ℂ) = _
      simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = 𝔼 v : V, A v * conj (F v) := by
      rw [diffStep_average L A (fun v => conj (F v)) hA]
      simp_rw [hn]
    _ = _ := by
      rw [expect_comm univ univ (fun h v => F (v+L h) * conj (F v))]
      exact expect_congr rfl fun v _ => expect_mul _ _ _

theorem diffStep (L : H →+ V) (g F : V → ℂ)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hp : ∀ v h, g (v+L h) = g v) :
    ‖𝔼 v : V, g v * F v‖^2 ≤ 𝔼 h : H, ‖𝔼 v : V, F (v+L h)*conj (F v)‖ := by
  let A (v : V) := 𝔼 h : H, F (v+L h)
  have hmean : ‖𝔼 v : V, g v * F v‖ ≤ 𝔼 v : V, ‖A v‖ := by
    rw [diffStep_average L g F hp]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg v)
  have hsq : (𝔼 v : V, ‖A v‖)^2 ≤ 𝔼 v : V, ‖A v‖^2 := by
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun v : V => ‖A v‖) (fun _ => (1 : ℝ))
  refine (pow_le_pow_left₀ (norm_nonneg _) hmean 2).trans (hsq.trans ?_)
  have he := congrArg (fun z : ℂ => ‖z‖) (diffStep_energy L F)
  have hpos : 0 ≤ 𝔼 v : V, ‖A v‖^2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hpos] at he
  exact he.trans_le (RCLike.norm_expect_le (K := ℂ))

end Chowla02

namespace Chowla02
open Finset
open scoped BigOperators

theorem diffJensen {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (n : ℕ) :
    (𝔼 x, f x)^(2^n) ≤ 𝔼 x, (f x)^(2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hsq : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hsq (2^n)).trans (ih (fun x => (f x)^2))

theorem diffReplace {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
    (i : J) (f : (J → H) → ℝ) :
    (𝔼 x : H, 𝔼 h : J → H, f (Function.update h i x)) = 𝔼 h : J → H, f h := by
  let s : H × (J → H) → H × (J → H) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have hs : Function.Involutive s := by
    rintro ⟨x,h⟩
    simp only [s, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e : H × (J → H) ≃ H × (J → H) := ⟨s,s,hs,hs⟩
  let G : H × (J → H) → ℝ := fun z => f z.2
  have hperm := Fintype.expect_equiv e (fun z => G (e z)) G (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at hperm
  have hg : (𝔼 x : H, 𝔼 h : J → H, f (Function.update h i x)) =
      𝔼 _x : H, 𝔼 h : J → H, f h := hperm
  exact hg.trans (Fintype.expect_const _)

end Chowla02

namespace Chowla02
open Finset

variable {V H J : Type} [AddCommGroup V] [AddCommGroup H]

noncomputable def diffGrid (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) : ℝ :=
  ∏ S ∈ I.powerset, f (v + ∑ j ∈ S, L j (h j))

theorem diffGrid_empty (L : J → H →+ V) (f : V → ℝ) (h : J → H) (v : V) :
    diffGrid L ∅ f h v = f v := by
  simp [diffGrid]

theorem diffGrid_congr (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h h' : J → H) (v : V) (hh : ∀ j ∈ I, h j = h' j) :
    diffGrid L I f h v = diffGrid L I f h' v := by
  refine prod_congr rfl fun S hS => ?_
  have he : ∑ j ∈ S, L j (h j) = ∑ j ∈ S, L j (h' j) :=
    sum_congr rfl fun j hj => congrArg (L j) (hh j (mem_powerset.mp hS hj))
  rw [he]

theorem diffGrid_abs_le_one (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) (hf : ∀ x, |f x| ≤ 1) : |diffGrid L I f h v| ≤ 1 := by
  rw [diffGrid, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _

variable [DecidableEq J]

theorem diffGrid_update (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) {i : J} (hi : i ∉ I) (x : H) :
    diffGrid L I f (Function.update h i x) v = diffGrid L I f h v := by
  apply diffGrid_congr
  exact fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

theorem diffGrid_insert (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) {i : J} (hi : i ∉ I) :
    diffGrid L (insert i I) f h v =
      diffGrid L I (fun x => f (x + L i (h i)) * f x) h v := by
  unfold diffGrid
  rw [prod_powerset_insert hi, mul_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun S hS => ?_
  rw [sum_insert (notMem_mono (mem_powerset.mp hS) hi), add_comm (L i (h i)), ← add_assoc]

end Chowla02

namespace Chowla02

open Finset
open scoped BigOperators ComplexConjugate

theorem diffPeel {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H]
    [Fintype H] [DecidableEq J] (L : J → H →+ V) (I : Finset J)
    (g : J → V → ℂ) (f : V → ℝ) {i : J} (hi : i ∉ I)
    (hg : ∀ v, ‖g i v‖ ≤ 1) (hp : ∀ v h, g i (v + L i h) = g i v) :
    ‖𝔼 v : V, (∏ j ∈ insert i I, g j v) * (f v : ℂ)‖ ^ 2 ≤
      𝔼 x : H, ‖𝔼 v : V, (∏ j ∈ I, (g j (v + L i x) * conj (g j v))) *
        ((f (v + L i x) * f v : ℝ) : ℂ)‖ := by
  simp only [prod_insert hi, mul_assoc]
  refine le_of_le_of_eq
    (diffStep (L i) (g i) (fun v => (∏ j ∈ I, g j v) * (f v : ℂ)) hg hp) ?_
  refine expect_congr rfl fun x _ => congrArg (fun z : ℂ => ‖z‖) ?_
  refine expect_congr rfl fun v _ => ?_
  rw [map_mul, map_prod, Complex.conj_ofReal, prod_mul_distrib, Complex.ofReal_mul]
  ac_rfl

end Chowla02

namespace Chowla02

open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V]

theorem diffTwisted_corr (χ : AddChar V ℂ) (F : V → ℂ) (x : V) :
    ‖𝔼 v : V, (χ (v + x) * F (v + x)) * conj (χ v * F v)‖ =
      ‖𝔼 v : V, F (v + x) * conj (F v)‖ := by
  have he (v : V) : (χ (v + x) * F (v + x)) * conj (χ v * F v) =
      χ x * (F (v + x) * conj (F v)) := by
    rw [χ.map_add_eq_mul, map_mul]
    calc
      _ = χ x * (F (v + x) * conj (F v)) * (χ v * conj (χ v)) := by ac_rfl
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
        one_pow, Complex.ofReal_one, mul_one]
  simp_rw [he]
  rw [← mul_expect, norm_mul, χ.norm_apply, one_mul]

theorem diffTwisted [AddCommGroup H] [Fintype H] [DecidableEq J]
    (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (χ : AddChar V ℂ) {i : J} (hi : i ∉ I) (hg : ∀ v, ‖g i v‖ ≤ 1)
    (hp : ∀ v h, g i (v + L i h) = g i v) :
    ‖𝔼 v : V, χ v * ((∏ j ∈ insert i I, g j v) * (f v : ℂ))‖ ^ 2 ≤
      𝔼 x : H, ‖𝔼 v : V, (∏ j ∈ I, (g j (v + L i x) * conj (g j v))) *
        ((f (v + L i x) * f v : ℝ) : ℂ)‖ := by
  let F (v : V) := (∏ j ∈ I, g j v) * (f v : ℂ)
  have hs (v : V) : χ v * ((∏ j ∈ insert i I, g j v) * (f v : ℂ)) =
      g i v * (χ v * F v) := by
    rw [prod_insert hi, mul_assoc, mul_left_comm (χ v) (g i v)]
  simp_rw [hs]
  refine le_of_le_of_eq (diffStep (L i) (g i) (fun v => χ v * F v) hg hp) ?_
  refine expect_congr rfl fun x _ => ?_
  rw [diffTwisted_corr]
  refine congrArg (fun z : ℂ => ‖z‖) (expect_congr rfl fun v _ => ?_)
  unfold F
  rw [map_mul, map_prod, Complex.conj_ofReal, prod_mul_distrib, Complex.ofReal_mul]
  ac_rfl

end Chowla02

namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]
  [Fintype J] [DecidableEq J]

noncomputable def diffMean (L : J → H →+ V) (I : Finset J) (f : V → ℝ) : ℝ :=
  𝔼 h : J → H, |𝔼 v : V, diffGrid L I f h v|

theorem diffMean_insert (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    {i : J} (hi : i ∉ I) :
    (𝔼 x : H, diffMean L I (fun v => f (v+L i x)*f v)) = diffMean L (insert i I) f := by
  unfold diffMean
  rw [← diffReplace i (fun h => |𝔼 v : V, diffGrid L (insert i I) f h v|)]
  refine expect_congr rfl fun x _ => expect_congr rfl fun h _ => ?_
  apply congrArg (fun z : ℝ => |z|)
  refine expect_congr rfl fun v _ => ?_
  rw [diffGrid_insert L I _ _ _ hi, Function.update_self, diffGrid_update L I _ _ _ hi]

theorem diffAdvance (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    {i : J} (hi : i ∉ I) {U : ℝ} (A : H → ℝ)
    (he : U^2 ≤ 𝔼 x, A x)
    (hn : ∀ x, (A x)^(2^I.card) ≤ diffMean L I (fun v => f (v+L i x)*f v)) :
    U^(2^(insert i I).card) ≤ diffMean L (insert i I) f := by
  rw [card_insert_of_notMem hi, pow_succ', pow_mul, ← diffMean_insert L I f hi]
  refine (pow_le_pow_left₀ (sq_nonneg U) he _).trans ((diffJensen A I.card).trans ?_)
  exact expect_le_expect fun x _ => hn x

theorem diffIter (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v x, g j (v+L j x) = g j v) :
    ‖𝔼 v : V, (∏ j ∈ I,g j v) * (f v : ℂ)‖^(2^I.card) ≤ diffMean L I f := by
  induction I using Finset.induction_on generalizing g f with
  | empty =>
    simp only [prod_empty, one_mul, card_empty, pow_zero, pow_one, diffMean,
      diffGrid_empty, Fintype.expect_const]
    rw [show (𝔼 v : V, (f v : ℂ)) = ((𝔼 v : V, f v : ℝ) : ℂ) by
      simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sum], Complex.norm_real, Real.norm_eq_abs]
  | @insert i I hi ih =>
    refine diffAdvance L I f hi _ (diffPeel L I g f hi (hg i) (hp i)) fun x => ?_
    refine ih (fun j v => g j (v+L i x)*conj (g j v)) (fun v => f (v+L i x)*f v) ?_ ?_
    · intro j v
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)
    · intro j v y
      rw [add_right_comm v, hp j, hp j]

end Chowla02

namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]
  [Fintype J] [DecidableEq J]

theorem diffFull (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (χ : AddChar V ℂ) (hne : I.Nonempty)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v x, g j (v+L j x) = g j v) :
    ‖𝔼 v : V, χ v * ((∏ j ∈ I,g j v) * (f v : ℂ))‖^(2^I.card) ≤
      diffMean L I f := by
  obtain ⟨i,hi⟩ := hne
  have hi' : i ∉ I.erase i := notMem_erase i I
  conv_lhs => rw [← insert_erase hi]
  conv_rhs => rw [← insert_erase hi]
  refine diffAdvance L _ f hi' _ (diffTwisted L _ g f χ hi' (hg i) (hp i)) fun x => ?_
  refine diffIter L (I.erase i) (fun j v => g j (v+L i x)*conj (g j v))
    (fun v => f (v+L i x)*f v) ?_ ?_
  · intro j v
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)
  · intro j v y
    rw [add_right_comm v, hp j, hp j]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P Q : (Polynomial 𝕂)} {J : Type} [Fintype J] [DecidableEq J]

theorem diffCollision (R : ℕ) [Fintype (Polynomial.degreeLT 𝕂 R)] (hp : Irreducible P)
    (Q : J → (Polynomial 𝕂)) (hq : ∀ j, IsCoprime P (Q j)) :
    (univ.filter fun h : J → Polynomial.degreeLT 𝕂 R =>
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))).card * (Fintype.card 𝕂)^min R P.natDegree ≤
      4^Fintype.card J * Fintype.card (J → Polynomial.degreeLT 𝕂 R) := by
  exact moment_collision_union_card (X := fun _ : J => Polynomial.degreeLT 𝕂 R)
    (fun j x => AdjoinRoot.mk P (Q j * x.val)) ((Fintype.card 𝕂)^min R P.natDegree)
    (fun j y => step_fiber_card R hp (Q j) (hp.coprime_iff_not_dvd.mp (hq j)) y)

theorem diffCollision_union {S : Finset (Polynomial 𝕂)} {D : ℕ} (R : ℕ) [Fintype (Polynomial.degreeLT 𝕂 R)]
    (hS : ∀ P ∈ S, Irreducible P) (Q : J → (Polynomial 𝕂))
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j)) (hR : D ≤ R)
    (hd : ∀ P ∈ S, D ≤ P.natDegree) :
    (univ.filter fun h : J → Polynomial.degreeLT 𝕂 R => ∃ P ∈ S,
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))).card * (Fintype.card 𝕂)^D ≤
      S.card * (4^Fintype.card J * Fintype.card (J → Polynomial.degreeLT 𝕂 R)) := by
  let B (P : (Polynomial 𝕂)) := univ.filter fun h : J → Polynomial.degreeLT 𝕂 R =>
    ¬ Function.Injective (fun I : Finset J => ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))
  have hb (P : (Polynomial 𝕂)) (hp : P ∈ S) :
      (B P).card * (Fintype.card 𝕂)^D ≤ 4^Fintype.card J * Fintype.card (J → Polynomial.degreeLT 𝕂 R) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
      (le_min hR (hd P hp)))).trans (diffCollision R (hS P hp) Q (hq P hp))
  have he : (univ.filter fun h : J → Polynomial.degreeLT 𝕂 R => ∃ P ∈ S,
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))) = S.biUnion B := by
    ext h
    simp [B]
  rw [he]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Nat.nsmul_eq_mul]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J : Type} [Fintype J]

noncomputable def diffMomentSum (t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 t)]
    (h : (P : S) → J → AdjoinRoot P.val) (x : (P : S) → AdjoinRoot P.val) : ℝ :=
  ∑ a : Polynomial.degreeLT 𝕂 t, ∏ P : S, ∏ I : Finset J, (quadraticChar (AdjoinRoot P.val)
    (x P + (AdjoinRoot.mk P.val a.val + ∑ j ∈ I, h P j)) : ℝ)

theorem diffMoment_normalized (t r W : ℕ) [Fintype (Polynomial.degreeLT 𝕂 t)]
    (h : (P : S) → J → AdjoinRoot P.val)
    (hs : ∀ P : S, Function.Injective (fun I : Finset J => ∑ j ∈ I, h P j))
    (hS : ∀ P ∈ S, P.Monic) (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*W) :
    (∑ x, |((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t h x|^(2*r)) ≤
      ((S.card : ℝ) * ((r : ℝ) * (Fintype.card 𝕂)^Fintype.card J)^(2*r) +
        (33 * (r : ℝ) * 2^Fintype.card J)^S.card) *
        Real.sqrt ((Fintype.card 𝕂 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have hchar (P : S) : ringChar (AdjoinRoot P.val) = 3 := by
    let _ : CharP (AdjoinRoot P.val) 3 :=
      charP_of_injective_algebraMap (algebraMap 𝕂 (AdjoinRoot P.val)).injective 3
    exact ringChar.eq (AdjoinRoot P.val) 3
  choose H hH hm using fun P : S => moment_shift_subgroup (𝕂 := 𝕂) (hchar P) (h P)
  let _ : ∀ P : S, Fintype (H P) := fun P => Fintype.ofFinite (H P)
  let φ (a : Polynomial.degreeLT 𝕂 t) (P : S) := AdjoinRoot.mk P.val a.val
  let K (P : S) := (Fintype.card 𝕂)^(t-P.val.natDegree)
  have hf (P : S) (y : AdjoinRoot P.val) :
      (univ.filter fun a => φ a P = y).card ≤ K P := by
    refine le_trans ?_ (moment_box_fiber_card t (Fact.out : Irreducible P.val) y)
    refine card_le_card fun _ ha => ?_
    simpa only [φ, mem_filter] using ha
  have ha (P : S) : (univ.image fun a => φ a P).card * K P ≤ Fintype.card (Polynomial.degreeLT 𝕂 t) := by
    refine (Nat.mul_le_mul_right _ (le_trans ?_
      (moment_box_image_card t (Fact.out : Irreducible P.val)))).trans ?_
    · refine card_le_card fun _ hu => ?_
      simpa only [φ, mem_image] using hu
    · dsimp only [K]
      rw [← pow_add, degreeLT_card_three,
        show min t P.val.natDegree + (t-P.val.natDegree) = t by omega]
  have hd (P : S) : (Fintype.card 𝕂)^W * K P ≤ Fintype.card (Polynomial.degreeLT 𝕂 t) := by
    dsimp only [K]
    rw [← pow_add, degreeLT_card_three]
    apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
    have := hWP P.val P.property
    omega
  have hh (P : S) : Fintype.card (H P) ≤ (Fintype.card 𝕂)^Fintype.card J := by
    rw [← Nat.card_eq_fintype_card]
    exact hH P
  have hq : (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) ≤ (((Fintype.card 𝕂)^W : ℕ) : ℝ)^(2*r) := by
    rw [shortOne_volume S hS, Nat.cast_pow, ← pow_mul, mul_comm W]
    exact pow_le_pow_right₀ (card_one 𝕂).le hdeg
  have hmom := shifted_sqrt_moment (I := ↥S) (X := Polynomial.degreeLT 𝕂 t) (ι := Finset J)
    (F := fun P => AdjoinRoot P.val) r hchar φ K hf H
    (fun P I => ∑ j ∈ I, h P j) hs hm ((Fintype.card 𝕂)^Fintype.card J) ((Fintype.card 𝕂)^W) ha hd hh hq
  rw [shortOne_volume S hS] at hmom
  simpa only [φ, diffMomentSum, Fintype.card_finset, Fintype.card_coe,
    degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat] using hmom

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped BigOperators Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
  {t : ℕ} [Fintype (Polynomial.degreeLT 𝕂 t)]

noncomputable def diffRow (x : (P : S) → AdjoinRoot P.val) (a : Polynomial.degreeLT 𝕂 t) : ℝ :=
  ∏ P : S, (quadraticChar (AdjoinRoot P.val) (x P + AdjoinRoot.mk P.val a.val) : ℝ)

noncomputable def diffShift (L : J → H →+ Polynomial.degreeLT 𝕂 t) (h : J → H)
    (P : S) (j : J) : AdjoinRoot P.val := AdjoinRoot.mk P.val (L j (h j)).val

omit [DecidableEq J] [Fintype H] in
theorem diffGrid_eq (L : J → H →+ Polynomial.degreeLT 𝕂 t) (h : J → H) (x : (P : S) → AdjoinRoot P.val) :
    (𝔼 a : Polynomial.degreeLT 𝕂 t, diffGrid L univ (diffRow S x) h a) =
      ((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x := by
  rw [expect_eq_sum_div_card, card_univ, degreeLT_card_three, Nat.cast_pow,
    div_eq_inv_mul]
  apply congrArg (((Fintype.card 𝕂)^t:ℝ)⁻¹ * ·)
  refine sum_congr rfl fun a _ => ?_
  rw [diffGrid, powerset_univ]
  unfold diffRow
  rw [prod_comm]
  refine prod_congr rfl fun P _ => prod_congr rfl fun I _ => ?_
  simp only [Submodule.coe_add, Submodule.coe_sum, map_add, map_sum, diffShift]

theorem diffApply [Nonempty J] (L : J → H →+ Polynomial.degreeLT 𝕂 t)
    (g : J → Polynomial.degreeLT 𝕂 t → ℂ) (χ : AddChar (Polynomial.degreeLT 𝕂 t) ℂ) (x : (P : S) → AdjoinRoot P.val)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v a, g j (v+L j a) = g j v) :
    ‖𝔼 v : Polynomial.degreeLT 𝕂 t, χ v * ((∏ j, g j v) * (diffRow S x v : ℂ))‖^(2^Fintype.card J) ≤
      𝔼 h : J → H, |((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x| := by
  have ha := diffFull L univ g (diffRow S x) χ univ_nonempty hg hp
  simpa only [card_univ, diffMean, diffGrid_eq] using ha

end Chowla02

namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem divCode_injective :
    Function.Injective (fun b : (Polynomial 𝕂) => (b.leadingCoeff, normalizedFactors b)) := by
  intro b d he
  obtain ⟨hl,hf⟩ := Prod.mk.inj he
  calc
    b = C b.leadingCoeff * (normalizedFactors b).prod :=
      (leadingCoeff_mul_prod_normalizedFactors b).symm
    _ = C d.leadingCoeff * (normalizedFactors d).prod := by rw [hl,hf]
    _ = d := leadingCoeff_mul_prod_normalizedFactors d

variable {U : (Polynomial 𝕂)}

theorem divCode_finset (hU : U ≠ 0) {A : Finset (Polynomial 𝕂)} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ Fintype.card 𝕂 * (normalizedFactors U).powerset.toFinset.card := by
  let T := (univ : Finset 𝕂) ×ˢ (normalizedFactors U).powerset.toFinset
  have hc : T.card = Fintype.card 𝕂 * (normalizedFactors U).powerset.toFinset.card := by
    unfold T
    rw [card_product, card_univ]
  rw [← hc]
  refine card_le_card_of_injOn _ ?_ divCode_injective.injOn
  intro b hb
  have hd := hA b hb
  have hn : b ≠ 0 := ne_zero_of_dvd_ne_zero hU hd
  exact mem_product.mpr ⟨mem_univ _, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
    ((dvd_iff_normalizedFactors_le_normalizedFactors hn hU).mp hd))⟩

end Chowla02

namespace Chowla02
open Polynomial UniqueFactorizationMonoid
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem divDegree_sum (U : (Polynomial 𝕂)) :
    ((normalizedFactors U).map natDegree).sum = U.natDegree :=
  Polynomial.sum_natDegree_normalizedFactors U

omit [CharP 𝕂 3] in
theorem divDegree_multiset (L : Multiset (Polynomial 𝕂)) (k : ℕ) (hL : ∀ P ∈ L, Irreducible P) :
    L.card + (L.filter fun P => P ∉ basisBox (𝕂 := 𝕂) k).card * (k-1) ≤
      (L.map natDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons P L ih =>
    have hp := hL P (Multiset.mem_cons_self _ _)
    have hd := hp.natDegree_pos
    have ht := ih (fun Q hQ => hL Q (Multiset.mem_cons.mpr (Or.inr hQ)))
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases hm : P ∉ basisBox (𝕂 := 𝕂) k
    · have hk : k ≤ P.natDegree := by
        apply le_of_not_gt
        exact fun h => hm ((basisBox_mem k P).mpr ((natDegree_lt_iff_degree_lt hp.ne_zero).mp h))
      rw [Multiset.filter_cons_of_pos (p := fun Q : (Polynomial 𝕂) => Q ∉ basisBox (𝕂 := 𝕂) k) (a := P) L hm,
        Multiset.card_cons, Nat.add_mul, one_mul]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun Q : (Polynomial 𝕂) => Q ∉ basisBox (𝕂 := 𝕂) k) (a := P) L hm]
      omega

theorem divDegree_budget {U : (Polynomial 𝕂)} (hU : U ≠ 0) (k : ℕ) :
    let L := normalizedFactors U
    L.card + (L.filter fun P => P ∉ basisBox (𝕂 := 𝕂) k).card * (k-1) ≤ U.natDegree := by
  have hi : ∀ P ∈ normalizedFactors U, Irreducible P :=
    fun _ hP => ((Polynomial.mem_normalizedFactors_iff hU).mp hP).1
  exact (divDegree_multiset _ k hi).trans_eq (divDegree_sum U)

theorem divDegree {U : (Polynomial 𝕂)} (hU : U ≠ 0) (k : ℕ) (hk : 0 < k) :
    let L := normalizedFactors U
    L.card ≤ U.natDegree ∧ (L.filter fun P => ¬ P ∈ basisBox (𝕂 := 𝕂) k).card ≤ U.natDegree / k := by
  let L := normalizedFactors U
  let E := L.filter fun P => P ∉ basisBox (𝕂 := 𝕂) k
  have hc : E.card ≤ L.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hd : L.card + E.card * (k-1) ≤ U.natDegree := divDegree_budget hU k
  change L.card ≤ U.natDegree ∧ E.card ≤ U.natDegree / k
  refine ⟨(Nat.le_add_right _ _).trans hd, (Nat.le_div_iff_mul_le hk).mpr ?_⟩
  calc
    E.card * k = E.card * ((k-1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = E.card + E.card * (k-1) := by rw [Nat.mul_add, mul_one, add_comm]
    _ ≤ U.natDegree := (Nat.add_le_add_right hc _).trans hd

end Chowla02

namespace Chowla02
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem divSmall (L : Multiset (Polynomial 𝕂)) (S : Finset (Polynomial 𝕂)) :
    (L.filter (fun P => P ∈ S)).powerset.toFinset.card ≤ (L.card+1)^S.card := by
  let T := (L.filter (fun P => P ∈ S)).powerset.toFinset
  have hsub (t : T) : t.val ≤ L.filter (fun P => P ∈ S) :=
    Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp t.property)
  have hle (t : T) : t.val ≤ L := (hsub t).trans (Multiset.filter_le _ _)
  let code (t : T) (P : S) : Fin (L.card+1) :=
    ⟨t.val.count P.val, Nat.lt_succ_of_le
      ((Multiset.count_le_of_le P.val (hle t)).trans (Multiset.count_le_card P.val L))⟩
  have hout (t : T) (P : (Polynomial 𝕂)) (hp : P ∉ S) : t.val.count P = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro h
    exact hp (Multiset.mem_filter.mp (Multiset.mem_of_le (hsub t) h)).2
  have hinj : Function.Injective code := by
    intro t u he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro P
    by_cases hp : P ∈ S
    · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
    rw [hout t P hp, hout u P hp]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem divSplit (L : Multiset (Polynomial 𝕂)) (S : Finset (Polynomial 𝕂)) :
    L.powerset.toFinset.card ≤
      (L.filter (fun P => P ∈ S)).powerset.toFinset.card *
        2^(L.filter (fun P => ¬P ∈ S)).card := by
  let p (P : (Polynomial 𝕂)) := P ∈ S
  let q (P : (Polynomial 𝕂)) := ¬P ∈ S
  let A := (L.filter p).powerset.toFinset
  let B := (L.filter q).powerset.toFinset
  have hb : B.card ≤ 2^(L.filter q).card :=
    (Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _)
  refine le_trans ?_ (Nat.mul_le_mul_left A.card hb)
  rw [← card_product]
  refine card_le_card_of_injOn (fun M : Multiset (Polynomial 𝕂) => (M.filter p,M.filter q)) ?_ ?_
  · intro M hm
    have h := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hm)
    exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.mem_powerset.mpr (Multiset.filter_le_filter p h)),
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.filter_le_filter q h))⟩
  · intro M _ N _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hx (U : Multiset (Polynomial 𝕂)) : U.filter p + U.filter q = U := Multiset.filter_add_not p U
    exact (hx M).symm.trans ((congrArg₂ (· + ·) h₁ h₂).trans (hx N))

end Chowla02

namespace Chowla02
open Polynomial Finset

theorem divPoly (C j k n : ℕ) (hk : 0 < k)
    (hn : (C+2*(k*(j+1)))*(k*(j+1)) ≤ n) :
    C*(n+1)^j ≤ (Fintype.card 𝕂)^(n/k) := by
  let L := k*(j+1)
  let w := n/L
  have hl : 0 < L := by unfold L; positivity
  have hw : C+2*L ≤ w := (Nat.le_div_iff_mul_le hl).mpr hn
  have hn' : n+1 ≤ (w+1)*L := by
    have h : n < (w+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self w)
    omega
  have hv : n+1 ≤ w*w := by
    refine hn'.trans ?_
    have h₁ : w+1 ≤ 2*w := by omega
    have h₂ : 2*L ≤ w := by omega
    refine (Nat.mul_le_mul_right L h₁).trans ?_
    rw [Nat.mul_comm 2 w, Nat.mul_assoc]
    exact Nat.mul_le_mul_left w h₂
  have hx : n+1 ≤ (Fintype.card 𝕂)^w := hv.trans (var_square_le_three_pow (by omega))
  have hc : C ≤ (Fintype.card 𝕂)^w := by
    have h₁ : w ≤ w*w := Nat.le_mul_of_pos_right w (by omega)
    exact (show C ≤ w by omega).trans (h₁.trans (var_square_le_three_pow (by omega)))
  refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx j)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [show (w+w*j)*k = w*L by unfold L; ring]
  exact Nat.div_mul_le_self n L

end Chowla02

namespace Chowla02
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

theorem divCount {U : (Polynomial 𝕂)} (hU : U ≠ 0) {A : Finset (Polynomial 𝕂)} (hA : ∀ b ∈ A, b ∣ U)
    (k : ℕ) (hk : 0 < k) :
    A.card ≤ Fintype.card 𝕂 * ((U.natDegree+1)^((Fintype.card 𝕂)^k) * 2^(U.natDegree/k)) := by
  let L := normalizedFactors U
  refine (divCode_finset hU hA).trans (Nat.mul_le_mul_left (Fintype.card 𝕂) ?_)
  refine (divSplit L (basisBox (𝕂 := 𝕂) k)).trans (Nat.mul_le_mul ?_ ?_)
  · refine (divSmall L (basisBox (𝕂 := 𝕂) k)).trans ?_
    rw [basisBox_card]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (divDegree hU k hk).1 _) _
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (divDegree hU k hk).2

def divThreshold (C k : ℕ) : ℕ :=
  let j := (Fintype.card 𝕂)^(2*k*C)
  let L := (2*k)*(j+1)
  (Fintype.card 𝕂*(C+1)^j+2*L)*L

theorem divUniform {C k n : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hn : divThreshold (𝕂 := 𝕂) C k ≤ n)
    {U : (Polynomial 𝕂)} (hU : U ≠ 0) (hd : U.natDegree ≤ C*n)
    {A : Finset (Polynomial 𝕂)} (hA : ∀ b ∈ A, b ∣ U) :
    A.card ≤ (Fintype.card 𝕂)^(n/k) := by
  let K := 2*k*C
  let j := (Fintype.card 𝕂)^K
  have hK : 0 < K := by unfold K; positivity
  have h₁ : Fintype.card 𝕂*(U.natDegree+1)^j ≤ (Fintype.card 𝕂)^(n/(2*k)) := by
    have ht := divPoly (𝕂 := 𝕂) (Fintype.card 𝕂*(C+1)^j) j (2*k) n (by omega) hn
    rw [mul_assoc, ← mul_pow] at ht
    exact (Nat.mul_le_mul_left (Fintype.card 𝕂) (Nat.pow_le_pow_left (show
        U.natDegree+1 ≤ (C+1)*(n+1) by nlinarith) j)).trans ht
  have hu : U.natDegree/K ≤ n/(2*k) := by
    refine (Nat.div_le_div_right hd).trans_eq ?_
    rw [show K = C*(2*k) by unfold K; ring, Nat.mul_div_mul_left _ _ hC]
  have h₂ : 2^(U.natDegree/K) ≤ (Fintype.card 𝕂)^(n/(2*k)) :=
    (Nat.pow_le_pow_left ((by decide : 2 ≤ 3).trans (card_min 𝕂)) _).trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) hu)
  refine (divCount hU hA K hK).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [← two_mul, mul_right_comm, mul_comm (2*k)]
  exact Nat.div_mul_le_self n (2*k)

end Chowla02

namespace Chowla02
open Finset
open scoped BigOperators

theorem diffEnergy {X Y H : Type} [Fintype H] [Nonempty H] [Fintype Y] [DecidableEq Y]
    (T : Finset X) (p : X → Y) (B : Finset H) (U : X → ℝ) (F : H → Y → ℝ)
    (j r : ℕ) (hr : 0 < r)
    (hU : ∀ x ∈ T, U x ^ (2^j) ≤ 𝔼 h, |F h (p x)|)
    (hB : ∀ h ∈ B, ∀ x ∈ T, |F h (p x)| ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ h, h ∉ B → (∑ y, |F h y|^(2*r)) ≤ M) :
    (max 0 ((∑ x ∈ T, U x ^ (2^j)) - (B.card : ℝ) / Fintype.card H * T.card))^(2*r) ≤
      (T.card : ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card : ℝ) * M := by
  classical
  let G (h : H) := if h ∈ B then 0 else ∑ x ∈ T, |F h (p x)|
  let E (h : H) := if h ∈ B then (T.card : ℝ) else 0
  have hE : (𝔼 h, E h) = (B.card : ℝ) / Fintype.card H * T.card := by
    have he : (∑ h, E h) = ∑ _h ∈ B, (T.card : ℝ) :=
      Fintype.sum_ite_mem B (fun _ => (T.card : ℝ))
    rw [Fintype.expect_eq_sum_div_card, he, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  have hmain : (∑ x ∈ T, U x ^ (2^j)) - (B.card : ℝ) / Fintype.card H * T.card ≤
      𝔼 h, G h := by
    apply sub_le_iff_le_add.mpr
    rw [← hE, ← expect_add_distrib]
    refine (sum_le_sum hU).trans ?_
    rw [← expect_sum_comm univ T (fun h x => |F h (p x)|)]
    refine expect_le_expect fun h _ => ?_
    by_cases hb : h ∈ B
    · simp only [G, E, ite_eq_left hb, zero_add]
      simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum (hB h hb)
    · simp only [G, E, ite_eq_right hb, add_zero, le_refl]
  obtain ⟨h, _, hh⟩ := exists_le_of_le_expect univ_nonempty hmain
  have hn : 0 ≤ G h := by
    dsimp only [G]
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le hn hh) (2*r)).trans ?_
  by_cases hb : h ∈ B
  · simp only [G, ite_eq_left hb, zero_pow (by omega : 2*r ≠ 0)]
    positivity
  · simp only [G, ite_eq_right hb]
    exact (shortHolder_collision T p (F h) r hr).trans
      (mul_le_mul_of_nonneg_left (hg h hb) (by positivity))

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem diffPeriod_degree (t W : ℕ) (Q : (Polynomial 𝕂)) (hQ : Q.natDegree + W ≤ t)
    (x : Polynomial.degreeLT 𝕂 W) : (Q*x.val).degree < ↑t := by
  by_cases h : Q = 0
  · simp [h]
  by_cases hx : x.val = 0
  · simp [hx]
  have hd := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero h hx), natDegree_mul h hx]
  omega

noncomputable def diffPeriod (t W : ℕ) (Q : (Polynomial 𝕂)) (hQ : Q.natDegree + W ≤ t) :
    Polynomial.degreeLT 𝕂 W →+ Polynomial.degreeLT 𝕂 t where
  toFun x := ⟨Q*x.val, mem_degreeLT.mpr (diffPeriod_degree t W Q hQ x)⟩
  map_zero' := Subtype.ext (mul_zero Q)
  map_add' x y := Subtype.ext (mul_add Q x.val y.val)

theorem diffPeriod_val (t W : ℕ) (Q : (Polynomial 𝕂)) (hQ : Q.natDegree + W ≤ t) (x : Polynomial.degreeLT 𝕂 W) :
    (diffPeriod t W Q hQ x).val = Q*x.val := rfl

theorem diffPeriod_invariant {t W : ℕ} {Q : (Polynomial 𝕂)} (hQ : Q.natDegree + W ≤ t)
    (G : (Polynomial 𝕂) → ℂ) (hG : ∀ x y, Q ∣ x-y → G x = G y)
    (w b : (Polynomial 𝕂)) (a : Polynomial.degreeLT 𝕂 t) (z : Polynomial.degreeLT 𝕂 W) :
    G (w + (a + diffPeriod t W Q hQ z).val*b) = G (w + a.val*b) := by
  apply hG
  refine ⟨z.val*b, ?_⟩
  rw [Submodule.coe_add, diffPeriod_val]
  ring

noncomputable def diffAdd (m t : ℕ) (b : Polynomial.degreeLT 𝕂 (m-t)) : Polynomial.degreeLT 𝕂 t →+ Polynomial.degreeLT 𝕂 m where
  toFun a := shortMul m t a b
  map_zero' := Subtype.ext (zero_mul b.val)
  map_add' a a' := Subtype.ext (add_mul a.val a'.val b.val)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped BigOperators Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
  {t : ℕ} [Fintype (Polynomial.degreeLT 𝕂 t)]

omit [Fintype (Polynomial.degreeLT 𝕂 t)] in
theorem diffRow_bound (x : (P : S) → AdjoinRoot P.val) (v : Polynomial.degreeLT 𝕂 t) :
    |diffRow S x v| ≤ 1 := by
  rw [diffRow, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun P _ => ?_)
  by_cases hz : x P + AdjoinRoot.mk P.val v.val = 0
  · simp [hz]
  · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]

omit [DecidableEq J] [Fintype H] in
theorem diffGrid_bound (L : J → H →+ Polynomial.degreeLT 𝕂 t) (h : J → H) (x : (P : S) → AdjoinRoot P.val) :
    |((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x| ≤ 1 := by
  rw [← diffGrid_eq, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [Real.norm_eq_abs]
  exact diffGrid_abs_le_one _ _ _ _ _ (diffRow_bound S x)

theorem diffBridge {X : Type} (T : Finset X)
    (p : X → (P : S) → AdjoinRoot P.val) (L : J → H →+ Polynomial.degreeLT 𝕂 t)
    (B : Finset (J → H)) (U : X → ℝ) (r W : ℕ) (hr : 0 < r)
    (hS : ∀ P ∈ S, P.Monic) (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S,P).natDegree ≤ 2*r*W)
    (hU : ∀ z ∈ T, U z^(2^Fintype.card J) ≤
      𝔼 h : J → H, |((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) (p z)|)
    (hg : ∀ h, h ∉ B → ∀ P : S, Function.Injective (fun I : Finset J =>
      ∑ j ∈ I, diffShift S L h P j)) :
    (max 0 ((∑ z ∈ T, U z^(2^Fintype.card J)) -
      (B.card:ℝ)/Fintype.card (J → H) * T.card))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card:ℝ) *
        (((S.card:ℝ)*((r:ℝ)*(Fintype.card 𝕂)^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) *
          Real.sqrt ((Fintype.card 𝕂 : ℝ)^(∏ P ∈ S,P).natDegree)) := by
  exact diffEnergy T p B U (fun h x => ((Fintype.card 𝕂 : ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x)
    (Fintype.card J) r hr hU (fun h _ z _ => diffGrid_bound S L h (p z))
    (by positivity) (fun h hh => diffMoment_normalized S t r W (diffShift S L h)
      (hg h hh) hS hWt hWP hdeg)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {t W : ℕ} [Fintype (Polynomial.degreeLT 𝕂 t)] [Fintype (Polynomial.degreeLT 𝕂 W)]

noncomputable def diffBad (W : ℕ) [Fintype (Polynomial.degreeLT 𝕂 W)] (Q : J → (Polynomial 𝕂)) :=
  univ.filter fun h : J → Polynomial.degreeLT 𝕂 W => ∃ P ∈ S, ¬ Function.Injective (fun I : Finset J =>
    ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))

noncomputable def diffInner (t : ℕ) [Fintype (Polynomial.degreeLT 𝕂 t)] (c : (Polynomial 𝕂)) (G : J → (Polynomial 𝕂) → ℂ)
    (χ : ((Polynomial 𝕂) × (Polynomial 𝕂)) → AddChar (Polynomial.degreeLT 𝕂 t) ℂ) (z : (Polynomial 𝕂) × (Polynomial 𝕂)) : ℝ :=
  ‖𝔼 a : Polynomial.degreeLT 𝕂 t, χ z a * ((∏ j, G j (z.1+a.val*z.2)) *
    (diffRow S (shortResidue S c z) a : ℂ))‖

theorem diffPhysical (T : Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) (Q : J → (Polynomial 𝕂))
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → (Polynomial 𝕂) → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : ((Polynomial 𝕂) × (Polynomial 𝕂)) → AddChar (Polynomial.degreeLT 𝕂 t) ℂ) (c : (Polynomial 𝕂)) (r : ℕ) (hr : 0 < r)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hb : ∀ z ∈ T, ∀ P ∈ S, ¬ P ∣ z.2)
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S,P).natDegree ≤ 2*r*W) :
    (max 0 ((∑ z ∈ T, diffInner S t c G χ z^(2^Fintype.card J)) -
      ((diffBad S W Q).card:ℝ)/Fintype.card (J → Polynomial.degreeLT 𝕂 W) * T.card))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * ((shortCollisions (∏ P ∈ S,P) c T).card:ℝ) *
        (((S.card:ℝ)*((r:ℝ)*(Fintype.card 𝕂)^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) *
          Real.sqrt ((Fintype.card 𝕂 : ℝ)^(∏ P ∈ S,P).natDegree)) := by
  let L (j : J) := diffPeriod t W (Q j) (hQ j)
  rw [← shortResidue_collisions hS hb]
  refine diffBridge S T (shortResidue S c) L (diffBad S W Q) (diffInner S t c G χ)
    r W hr (fun P h => (hS P h).1) hWt hWP hdeg ?_ ?_
  · intro z _
    exact diffApply S L (fun j a => G j (z.1+a.val*z.2)) (χ z) (shortResidue S c z)
      (fun j a => hG j _) (fun j => diffPeriod_invariant (hQ j) (G j) (hp j) z.1 z.2)
  · intro h hh P
    by_contra he
    exact hh (mem_filter.mpr ⟨mem_univ _, P.val, P.property, he⟩)

end Chowla02

namespace Chowla02
open Finset Polynomial

omit [DecidableEq 𝕂] in
theorem shortSqrt {d a : ℕ} (h : d ≤ 2*a) :
    Real.sqrt ((Fintype.card 𝕂 : ℝ)^d) ≤ (Fintype.card 𝕂)^a := by
  apply (Real.sqrt_le_iff).mpr
  rw [← pow_mul, mul_comm a 2]
  exact ⟨by positivity,pow_le_pow_right₀ (card_one 𝕂).le h⟩

end Chowla02

namespace Chowla02
open Finset Polynomial

variable {m t d r s : ℕ}

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m t r : ℕ} {S : Finset (Polynomial 𝕂)} [Fintype (Polynomial.degreeLT 𝕂 m)]

theorem shortMod_collision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hne : S.Nonempty) (hr : 0 < r) (hn : divThreshold (𝕂 := 𝕂) 2 (2*r) ≤ m)
    (B₀ : Submodule 𝕂 (Polynomial.degreeLT 𝕂 (m-t))) [Fintype B₀] (c : (Polynomial 𝕂)) :
    ((shortCollisions (∏ P ∈ S,P) c (shortGoodPairs m t B₀ S)).card : ℝ) ≤
      (Fintype.card 𝕂 : ℝ)^m * Fintype.card B₀ * ((Fintype.card 𝕂)^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card+(Fintype.card 𝕂)^(m/(2*r)))) := by
  have hD (U : (Polynomial 𝕂)) (hu : U ∈ basisBox (𝕂 := 𝕂) (m+(m-t))) (hz : U ≠ 0) :
      (shortDivs (m-t) U).card ≤ (Fintype.card 𝕂)^(m/(2*r)) := by
    have hd := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp hu)
    exact divUniform (by decide) (by omega) hn hz (by omega) (fun _ hb => (mem_filter.mp hb).2)
  have he := shortGood_collision m t B₀ hS hne c hD
  norm_cast
  refine he.trans ?_
  let d := (∏ P ∈ S,P).natDegree
  rw [mul_add ((Fintype.card 𝕂)^(m+(m-t)-d) : ℕ), mul_add ((Fintype.card 𝕂 : ℕ)^m * Fintype.card B₀)]
  apply Nat.add_le_add
  · rw [pow_add]
    have hx : (Fintype.card 𝕂 : ℕ)^(m-t-d) ≤ (Fintype.card 𝕂)^(m+(m-t)-d) := Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx))).trans_eq ?_
    ring
  · exact le_of_eq (by ring)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 t)]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

section
variable (S : Finset (Polynomial 𝕂)) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m t r : ℕ} [Fintype (Polynomial.degreeLT 𝕂 m)]

end

end Chowla02

end PureThree
