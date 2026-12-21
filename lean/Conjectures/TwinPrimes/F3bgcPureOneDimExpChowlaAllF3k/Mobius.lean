import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Packing
import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Product
import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Columns

section
/-
SPDX-License-Identifier: Apache-2.0
Stripping contents, scalar changes of variable and uniform slope reduction.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla06

def UniformDecay : Prop :=
(∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial 𝕂)),
      (∀ X : Polynomial 𝕂, X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu : Polynomial 𝕂 → ℤ),
      (∀ f : Polynomial 𝕂,
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : Polynomial 𝕂),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial 𝕂 → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial 𝕂, ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial 𝕂, ‖ψ u‖ = 1) →
      ‖((Fintype.card 𝕂 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (Fintype.card 𝕂 : ℝ) ^ (-(δ₀ * (N : ℝ))))

open Polynomial ArithmeticFunction

end Chowla06

namespace Chowla06
open Polynomial UniqueFactorizationMonoid
open scoped Classical

def Mob (μ : (Polynomial 𝕂) → ℤ) : Prop :=
  ∀ f, (f = 0 → μ f = 0) ∧ (f ≠ 0 →
    (Squarefree f → μ f = (-1 : ℤ) ^ (normalizedFactors f).card) ∧
    (¬ Squarefree f → μ f = 0))

variable {μ : (Polynomial 𝕂) → ℤ} {a b c d u v g : (Polynomial 𝕂)} {N : ℕ}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem Mob.bound (h : Mob μ) (f : (Polynomial 𝕂)) : ‖(μ f : ℂ)‖ ≤ 1 := by
  by_cases hf : f = 0
  · simp [(h f).1 hf]
  by_cases hs : Squarefree f
  · simp [((h f).2 hf).1 hs]
  · simp [((h f).2 hf).2 hs]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem Mob.kill (h : Mob μ) {f : (Polynomial 𝕂)} (hn : ¬ Squarefree f) : μ f = 0 := by
  by_cases hf : f = 0
  · exact (h f).1 hf
  · exact ((h f).2 hf).2 hn

theorem Mob.strip (h : Mob μ) (a b : (Polynomial 𝕂)) :
    μ (a*b) = if IsCoprime a b then μ a * μ b else 0 := by
  split
  next hc =>
    by_cases ha : a = 0
    · simp [ha, (h 0).1 rfl]
    by_cases hb : b = 0
    · simp [hb, (h 0).1 rfl]
    by_cases hsa : Squarefree a
    · by_cases hsb : Squarefree b
      · have hs : Squarefree (a*b) := squarefree_mul_iff.mpr ⟨hc.isRelPrime,hsa,hsb⟩
        rw [((h _).2 (mul_ne_zero ha hb)).1 hs, ((h _).2 ha).1 hsa, ((h _).2 hb).1 hsb,
          normalizedFactors_mul ha hb, Multiset.card_add, pow_add]
      · rw [h.kill hsb, mul_zero]
        exact h.kill fun hs => hsb (squarefree_mul_iff.mp hs).2.2
    · rw [h.kill hsa, zero_mul]
      exact h.kill fun hs => hsa (squarefree_mul_iff.mp hs).2.1
  next hc =>
    exact h.kill fun hs => hc (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1)

def Row (N : ℕ) (a b : (Polynomial 𝕂)) : Prop :=
  a ≠ 0 ∧ b.Monic ∧ b.natDegree = N + a.natDegree

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem factor_pair (ha : a ≠ 0) (b : (Polynomial 𝕂)) :
    ∃ g A B : (Polynomial 𝕂), g.Monic ∧ A ≠ 0 ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B := by
  let g := gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_left ha
  have hm : g.Monic := (normalize_eq_self_iff_monic hg).mp (normalize_gcd a b)
  exact ⟨g, a / g, b / g, hm, left_div_gcd_ne_zero ha,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b)).symm,
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg⟩

theorem Row.strip (h : Row N a b) :
    ∃ g A B : (Polynomial 𝕂), g.Monic ∧ Row N A B ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B ∧
      a.natDegree = g.natDegree + A.natDegree := by
  obtain ⟨g,A,B,hg,hA,rfl,rfl,hc⟩ := factor_pair h.1 b
  have hB := hg.of_mul_monic_left h.2.1
  have ha := natDegree_mul hg.ne_zero hA
  refine ⟨g,A,B,hg,⟨hA,hB,?_⟩,rfl,rfl,hc,ha⟩
  have hh := h.2.2
  rw [ha, hg.natDegree_mul hB] at hh
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem content_det (g u a b c d : (Polynomial 𝕂)) :
    (g*a)*(u*d)-(u*c)*(g*b) = (g*u)*(a*d-c*b) := by ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem slope_det (g a b c d : (Polynomial 𝕂)) :
    (g*a)*d-(g*c)*b = g*(a*d-c*b) := by ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem primitive_det (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hac : IsCoprime a c) : IsCoprime (c*a) (a*d-c*b) := by
  apply IsCoprime.mul_left
  · obtain ⟨s,t,h⟩ := hac.symm.mul_right hcd
    exact ⟨s + t*b,t,by linear_combination h⟩
  · obtain ⟨s,t,h⟩ := hac.mul_right hab
    exact ⟨s + t*d,-t,by linear_combination h⟩

end Chowla06

namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def box (N : ℕ) : Finset (Polynomial 𝕂) :=
  let _ := Fintype.ofEquiv (Fin N → 𝕂) (degreeLTEquiv 𝕂 N).toEquiv.symm
  univ.image fun x : degreeLT 𝕂 N => x.val

omit [CharP 𝕂 3] in
@[simp] theorem mem_box {x : (Polynomial 𝕂)} {N : ℕ} :
    x ∈ box (𝕂 := 𝕂) N ↔ x.degree < (N : WithBot ℕ) := by
  simp only [box, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨u,rfl⟩; exact mem_degreeLT.mp u.property,
    fun h => ⟨⟨x,mem_degreeLT.mpr h⟩,rfl⟩⟩

def Twist (ψ : (Polynomial 𝕂) → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ u v, ψ (u+v) = ψ u * ψ v) ∧ ∀ u, ‖ψ u‖ = 1

def Bound (S : Finset (Polynomial 𝕂)) (f : (Polynomial 𝕂) → ℂ) (B : ℝ) : Prop :=
  ∀ ψ : (Polynomial 𝕂) → ℂ, Twist ψ → ‖∑ x ∈ S, ψ x * f x‖ ≤ B

variable {S : Finset (Polynomial 𝕂)} {f : (Polynomial 𝕂) → ℂ} {B : ℝ} {g : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Bound.mono (h : Bound S f B) {L : ℝ} (hl : B ≤ L) : Bound S f L :=
  fun ψ hψ => (h ψ hψ).trans hl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Bound.fiber (h : Bound S f B) {H : Type} [AddCommGroup H] [Fintype H]
    (q : (Polynomial 𝕂) →+ H) (t : H) :
    Bound (S.filter (fun x => q x = t)) f B := by
  intro ψ hψ
  have hχ (χ : AddChar H ℂ) :
      ‖∑ x ∈ S, χ (q x - t) * (ψ x * f x)‖ ≤ B := by
    have ht : Twist (fun x => χ (q x) * ψ x) := by
      refine ⟨by simp [hψ.1],fun u v => ?_,fun u => ?_⟩
      · dsimp only
        rw [map_add, χ.map_add_eq_mul, hψ.2.1]
        ring
      · rw [norm_mul, χ.norm_apply, hψ.2.2, one_mul]
    calc
      _ = ‖χ (-t) * ∑ x ∈ S, (χ (q x) * ψ x) * f x‖ := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun x _ => by
          rw [sub_eq_add_neg, χ.map_add_eq_mul]
          ring
      _ ≤ B := by rw [norm_mul, χ.norm_apply, one_mul]; exact h _ ht
  have ht : (Fintype.card H : ℂ) * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x =
      ∑ χ : AddChar H ℂ, ∑ x ∈ S, χ (q x - t) * (ψ x * f x) := by
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
    split <;> simp
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card H)).mp
  rw [← Complex.norm_natCast, ← norm_mul, ht, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun χ _ => hχ χ)).trans ?_)
  rw [sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul]

abbrev residueFinite (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv (Fin g.natDegree → 𝕂) (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm

theorem Bound.periodic (h : Bound S f B) (hg : g.Monic) (w : (Polynomial 𝕂) → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hp : ∀ x y, g ∣ x-y → w x = w y) :
    Bound S (fun x => w x * f x) ((Fintype.card 𝕂 : ℝ)^g.natDegree * B) := by
  let _ := residueFinite hg
  have hc : Fintype.card (AdjoinRoot g) = (Fintype.card 𝕂)^g.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin]
  intro ψ hψ
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  have ht (t : AdjoinRoot g) :
      ‖∑ x ∈ S.filter (fun x => q x = t), ψ x * (w x * f x)‖ ≤ B := by
    let y := AdjoinRoot.modByMonicHom hg t
    have hy : q y = t := AdjoinRoot.mk_leftInverse hg t
    calc
      _ = ‖w y * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x‖ := by
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        have he : q x = q y := ((mem_filter.mp hx).2).trans hy.symm
        rw [hp x y (AdjoinRoot.mk_eq_mk.mp he)]
        ring
      _ ≤ B := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw y)).trans (h.fiber q t ψ hψ)
  rw [← sum_fiberwise S q (fun x => ψ x * (w x * f x))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => ht t)).trans ?_)
  rw [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow]

end
end Chowla06

namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def pair (μ : (Polynomial 𝕂) → ℤ) (a b c d x : (Polynomial 𝕂)) : ℂ :=
  (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)

def mask (μ : (Polynomial 𝕂) → ℤ) (g a b x : (Polynomial 𝕂)) : ℂ :=
  if IsCoprime g (a*x+b) then (μ g : ℂ) else 0

variable {μ : (Polynomial 𝕂) → ℤ} {a b c d g t x y : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)} {B : ℝ}

theorem mask_le (hμ : Mob μ) (g a b x : (Polynomial 𝕂)) : ‖mask μ g a b x‖ ≤ 1 := by
  unfold mask
  split
  · exact hμ.bound _
  · simp

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem coprime_mod (h : g ∣ x-y) : IsCoprime g x ↔ IsCoprime g y := by
  rw [← isRelPrime_iff_isCoprime, ← isRelPrime_iff_isCoprime]
  exact ⟨fun hc p hp hy => hc hp ((dvd_sub_left hy).mp (hp.trans h)),
    fun hc p hp hx => hc hp ((dvd_sub_right hx).mp (hp.trans h))⟩

theorem mask_periodic (μ : (Polynomial 𝕂) → ℤ) (a b : (Polynomial 𝕂)) (h : g ∣ x-y) :
    mask μ g a b x = mask μ g a b y := by
  have hd : g ∣ (a*x+b)-(a*y+b) := by
    rw [add_sub_add_right_eq_sub, ← mul_sub]
    exact h.mul_left a
  simp only [mask, coprime_mod hd]

theorem Mob.row_factor (hμ : Mob μ) (g a b x : (Polynomial 𝕂)) :
    (μ (g*a*x+g*b) : ℂ) = mask μ g a b x * (μ (a*x+b) : ℂ) := by
  rw [mul_assoc, ← mul_add, hμ.strip, mask]
  split <;> simp

theorem Bound.restore_content (h : Bound S (pair μ a b c d) B)
    (hμ : Mob μ) (hg : g.Monic) (ht : t.Monic) :
    Bound S (pair μ (g*a) (g*b) (t*c) (t*d)) ((Fintype.card 𝕂 : ℝ)^(g.natDegree+t.natDegree) * B) := by
  let w := fun x => mask μ g a b x * mask μ t c d x
  have he : pair μ (g*a) (g*b) (t*c) (t*d) = fun x => w x * pair μ a b c d x := by
    funext x
    dsimp only [w,pair]
    rw [hμ.row_factor, hμ.row_factor]
    ring
  rw [he, ← hg.natDegree_mul ht]
  apply h.periodic (hg.mul ht)
  · intro x
    dsimp only [w]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le hμ _ _ _ _)).trans
      (mask_le hμ _ _ _ _)
  · intro x y hd
    exact congrArg₂ (· * ·)
      (mask_periodic μ a b ((dvd_mul_right g t).trans hd))
      (mask_periodic μ c d ((dvd_mul_left t g).trans hd))

end
end Chowla06

namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def Monics (N : ℕ) (S : Finset (Polynomial 𝕂)) : Prop :=
  ∀ x, x ∈ S ↔ x.Monic ∧ x.natDegree = N

variable {N : ℕ} {x a b c d : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

theorem center_mem : x - X^N ∈ box (𝕂 := 𝕂) N ↔ x.Monic ∧ x.natDegree = N := by
  have hm : (X^N : (Polynomial 𝕂)).Monic := monic_X_pow _
  have hd : (X^N : (Polynomial 𝕂)).degree = (N : WithBot ℕ) := degree_X_pow _
  rw [mem_box, ← hd]
  constructor
  · intro h
    have ht := hm.add_of_left h
    have hn := (natDegree_add_eq_left_of_degree_lt h).trans (natDegree_X_pow _)
    rw [add_sub_cancel] at ht hn
    exact ⟨ht,hn⟩
  · rintro ⟨hx,hn⟩
    apply degree_sub_lt_right _ hm.ne_zero (hx.leadingCoeff.trans hm.leadingCoeff.symm)
    rw [degree_eq_natDegree hx.ne_zero,hn,hd]

def monics (N : ℕ) : Finset (Polynomial 𝕂) := (box (𝕂 := 𝕂) N).image fun u => u+X^N

theorem monics_spec (N : ℕ) : Monics N (monics (𝕂 := 𝕂) N) := by
  intro x
  rw [monics,mem_image,← center_mem]
  exact ⟨by rintro ⟨u,hu,rfl⟩; simpa using hu,
    fun hx => ⟨_,hx,sub_add_cancel _ _⟩⟩

theorem Monics.recenter (h : Monics N S) (μ : (Polynomial 𝕂) → ℤ) (a b c d : (Polynomial 𝕂)) (ψ : (Polynomial 𝕂) → ℂ) :
    (∑ x ∈ S, ψ (x-X^N) * (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)) =
      ∑ u ∈ box (𝕂 := 𝕂) N, ψ u * pair μ a (a*X^N+b) c (c*X^N+d) u := by
  refine sum_bij (fun x _ => x-X^N) (fun x hx => center_mem.mpr ((h x).mp hx))
    (fun _ _ _ _ he => sub_left_inj.mp he) ?_ ?_
  · intro u hu
    refine ⟨u+X^N, (h _).mpr (center_mem.mp ?_), add_sub_cancel_right _ _⟩
    simpa only [add_sub_cancel_right] using hu
  · intro x _
    rw [pair, mul_assoc, show a*(x-X^N)+(a*X^N+b) = a*x+b by ring,
      show c*(x-X^N)+(c*X^N+d) = c*x+d by ring]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem center_det (a b c d t : (Polynomial 𝕂)) :
    a*(c*t+d)-c*(a*t+b) = a*d-c*b := by ring

def scale (N : ℕ) (δ C : ℝ) : ℝ := C * (Fintype.card 𝕂 : ℝ)^((N:ℝ)-δ*(N:ℝ))

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem normalized_iff (N : ℕ) (δ C : ℝ) (z : ℂ) :
    ‖((Fintype.card 𝕂 : ℂ)^N)⁻¹ * z‖ ≤ C * (Fintype.card 𝕂 : ℝ)^(-(δ*(N:ℝ))) ↔ ‖z‖ ≤ scale (𝕂 := 𝕂) N δ C := by
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),
    scale, sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_natCast,mul_left_comm]

end
end Chowla06

namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

variable {N : ℕ} {μ : (Polynomial 𝕂) → ℤ} {a b c d g x : (Polynomial 𝕂)} {f : (Polynomial 𝕂) → ℂ} {B : ℝ}

theorem mul_mem_box (hg : g ≠ 0) :
    g*x ∈ box (𝕂 := 𝕂) (N + g.natDegree) ↔ x ∈ box (𝕂 := 𝕂) N := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_box, mem_box, degree_eq_natDegree (mul_ne_zero hg hx), natDegree_mul hg hx,
    degree_eq_natDegree hx, Nat.cast_lt, Nat.cast_lt]
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Row.unscale (hg : g.Monic) (h : Row N (g*a) b) :
    Row (N+g.natDegree) a b := by
  have ha := (mul_ne_zero_iff.mp h.1).2
  exact ⟨ha,h.2.1,by rw [h.2.2, natDegree_mul hg.ne_zero ha, add_assoc]⟩

theorem Row.value (h : Row N a b) (hx : x ∈ box (𝕂 := 𝕂) N) :
    (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree := by
  have hd : (a*x).degree < b.degree := by
    rw [degree_eq_natDegree h.2.1.ne_zero,h.2.2]
    exact mem_box.mp ((mul_mem_box h.1).mpr hx)
  rw [add_comm]
  exact ⟨h.2.1.add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans h.2.2⟩

theorem Bound.pull_mul (hg : g.Monic) (h : Bound (box (𝕂 := 𝕂) (N+g.natDegree)) f B) :
    Bound (box (𝕂 := 𝕂) N) (fun x => f (g*x)) B := by
  intro ψ hψ
  let _ := residueFinite hg
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  let χ := fun x : (Polynomial 𝕂) => ψ (x /ₘ g)
  have hc : Twist χ := by
    refine ⟨by simpa only [χ,zero_divByMonic] using hψ.1,?_,fun _ => hψ.2.2 _⟩
    intro u v
    dsimp only [χ]
    rw [add_divByMonic,hψ.2.1]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.fiber q 0 χ hc)
  refine sum_bij (fun x _ => g*x) (fun x hx => ?_)
    (fun _ _ _ _ he => mul_left_cancel₀ hg.ne_zero he) ?_ (fun x _ => ?_)
  · exact mem_filter.mpr ⟨(mul_mem_box hg.ne_zero).mpr hx,AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right g x)⟩
  · intro y hy
    obtain ⟨hd,he⟩ := mem_filter.mp hy
    obtain ⟨u,rfl⟩ := AdjoinRoot.mk_eq_zero.mp he
    exact ⟨u,(mul_mem_box hg.ne_zero).mp hd,rfl⟩
  · simp only [χ, mul_divByMonic_cancel_left _ hg]

theorem Bound.restore_slope (hg : g.Monic)
    (h : Bound (box (𝕂 := 𝕂) (N+g.natDegree)) (pair μ a b c d) B) :
    Bound (box (𝕂 := 𝕂) N) (pair μ (g*a) b (g*c) d) B := by
  have he : pair μ (g*a) b (g*c) d = fun x => pair μ a b c d (g*x) := by
    funext x
    rw [pair,pair,mul_comm g a,mul_comm g c,mul_assoc a,mul_assoc c]
  rw [he]
  exact h.pull_mul hg

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Row.scale_by {u : 𝕂} (hu : u ≠ 0) (h : Row N a b) :
    Row N (C u * a) b :=
  ⟨mul_ne_zero (C_ne_zero.mpr hu) h.1,h.2.1,by rw [natDegree_C_mul hu,h.2.2]⟩

theorem Bound.rescale {u : 𝕂} (hu : u ≠ 0)
    (h : Bound (box (𝕂 := 𝕂) N) (pair μ (C u*a) b (C u*c) d) B) :
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) B := by
  intro ψ hψ
  have hi : C u * C u⁻¹ = (1 : Polynomial 𝕂) := by
    rw [← map_mul,mul_inv_cancel₀ hu,map_one]
  have hc : Twist (fun x => ψ (C u*x)) :=
    ⟨by simpa using hψ.1, fun x y => by simp only [mul_add,hψ.2.1], fun _ => hψ.2.2 _⟩
  have hscale (r : 𝕂) (x : Polynomial 𝕂) (hx : x ∈ box (𝕂 := 𝕂) N) : C r*x ∈ box (𝕂 := 𝕂) N := by
    rw [mem_box, ← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (mem_box.mp hx)
  refine le_trans (le_of_eq (congrArg norm ?_)) (h _ hc)
  refine sum_bij (fun x _ => C u⁻¹*x) (fun x hx => hscale _ x hx)
    (fun _ _ _ _ he => mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero hu)) he) ?_ (fun x _ => ?_)
  · exact fun x hx => ⟨C u*x,hscale u x hx,by rw [← mul_assoc,mul_comm (C u⁻¹),hi,one_mul]⟩
  · simp only [pair, ← mul_assoc (C u) (C u⁻¹), mul_mul_mul_comm (C u) _ (C u⁻¹),hi,one_mul]

end
end Chowla06

namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def Core (ε δ C : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (μ : (Polynomial 𝕂) → ℤ), Mob μ → ∀ a b c d : (Polynomial 𝕂),
    Row N a b → Row N c d →
    IsCoprime a b → IsCoprime c d → IsCoprime a c →
    a*d-c*b ≠ 0 → IsCoprime (c*a) (a*d-c*b) →
    (a.natDegree : ℝ) ≤ ε*N → (c.natDegree : ℝ) ≤ ε*N →
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) (scale (𝕂 := 𝕂) N δ C)

def PrimitiveDecay : Prop := ∃ ε δ C, 0 < ε ∧ 0 < δ ∧ 0 < C ∧ Core (𝕂 := 𝕂) ε δ C

variable {N : ℕ} {μ : (Polynomial 𝕂) → ℤ} {a b c d : (Polynomial 𝕂)} {ε δ C : ℝ}

theorem Core.primitive_pair (H : Core (𝕂 := 𝕂) ε δ C) (hN : 1 ≤ N) (hμ : Mob μ)
    (ha : Row N a b) (hc : Row N c d)
    (hab : IsCoprime a b) (hcd : IsCoprime c d) (hac : IsCoprime a c)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ ε*N) (hdc : (c.natDegree:ℝ) ≤ ε*N) :
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) (scale (𝕂 := 𝕂) N δ C) := by
  exact H N hN μ hμ a b c d ha hc hab hcd hac hd (primitive_det hab hcd hac) hda hdc

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem loss_budget {i j s e f : ℕ}
    (ha : i + (s+e) = a.natDegree) (hc : j + (s+f) = c.natDegree) :
    i + j + s + s ≤ a.natDegree + c.natDegree := by omega

omit [DecidableEq 𝕂] in
theorem absorb {i j s : ℕ} (hδ : 0 < δ) (hC : 0 < C)
    (h : ((i+j+s:ℕ):ℝ) ≤ δ/2*N) :
    (Fintype.card 𝕂 : ℝ)^(i+j) * scale (𝕂 := 𝕂) (N+s) δ C ≤ scale (𝕂 := 𝕂) N (δ/2) C := by
  unfold scale
  rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
  push_cast at h ⊢
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) s)]

theorem Core.general (H : Core (𝕂 := 𝕂) ε δ C) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C)
    (hN : 1 ≤ N) (hμ : Mob μ) (ha : Row N a b) (hc : Row N c d)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ min ε (δ/4)*N)
    (hdc : (c.natDegree:ℝ) ≤ min ε (δ/4)*N) :
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) (scale (𝕂 := 𝕂) N (δ/2) C) := by
  obtain ⟨i,a₁,b₁,hi,h₁,rfl,rfl,hp,di⟩ := ha.strip
  obtain ⟨j,c₁,d₁,hj,h₂,rfl,rfl,hq,dj⟩ := hc.strip
  obtain ⟨g,A,D,hg,hA,rfl,rfl,hAD⟩ := factor_pair h₁.1 c₁
  have H₁ := h₁.unscale hg
  have H₂ := h₂.unscale hg
  rw [natDegree_mul hg.ne_zero hA] at di
  rw [natDegree_mul hg.ne_zero H₂.1] at dj
  rw [content_det, slope_det] at hd
  have hdet := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).2).2
  have ht (x y : ℕ) (hy : x ≤ y) (h : (y:ℝ) ≤ min ε (δ/4)*N) :
      (x:ℝ) ≤ ε*((N+g.natDegree:ℕ):ℝ) :=
    (Nat.cast_le.mpr hy).trans (h.trans (mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr
      (Nat.le_add_right N _)) (Nat.cast_nonneg _) hε.le))
  have hb := H.primitive_pair (by omega : 1 ≤ N+g.natDegree) hμ H₁ H₂
    hp.of_mul_left_right hq.of_mul_left_right hAD hdet
    (ht _ _ (by omega) hda) (ht _ _ (by omega) hdc)
  apply ((hb.restore_slope hg).restore_content hμ hi hj).mono
  apply absorb hδ hC
  have hdeg := loss_budget di.symm dj.symm
  refine (Nat.cast_le.mpr (show i.natDegree + j.natDegree + g.natDegree ≤
      (i*(g*A)).natDegree + (j*(g*D)).natDegree by omega)).trans ?_
  rw [Nat.cast_add]
  have ht' := mul_le_mul_of_nonneg_right (min_le_right ε (δ/4)) (Nat.cast_nonneg (α:=ℝ) N)
  linarith

theorem primitive_to_uniform (H : PrimitiveDecay (𝕂 := 𝕂)) : UniformDecay (𝕂 := 𝕂) := by
  obtain ⟨ε,δ,C,hε,hδ,hC,h⟩ := H
  refine ⟨min ε (δ/4), δ/2, C, lt_min hε (by positivity), by positivity, hC, ?_⟩
  intro N hN S hS μ hμ a b c d ha hc hd hda hdc h₁ h₂ ψ hz had hn
  have hs : Monics N S := hS
  have hx : (X^N : (Polynomial 𝕂)) ∈ S := (hs _).mpr ⟨monic_X_pow _,natDegree_X_pow _⟩
  have ha' : Row N a (a*X^N+b) := ⟨ha,h₁ _ hx⟩
  have hc' : Row N c (c*X^N+d) := ⟨hc,h₂ _ hx⟩
  rw [hs.recenter, normalized_iff]
  exact h.general hε hδ hC hN hμ ha' hc' (by rwa [center_det]) hda hdc ψ ⟨hz,had,hn⟩

end
end Chowla06

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Selection of a large family of coprime axes and uniform power savings.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

theorem axisScale {η : ℝ} (hη : 0 < η) :
    ∃ (K l n₀ : ℕ), 0 < K ∧ 0 < l ∧ ∀ {n d e r : ℕ}, n₀ ≤ n → Window n d e r →
      η * n / 2000 ≤ (r : ℝ) → 100 ≤ r ∧ 200*n ≤ r*r ∧ 2*n+2*r ≤ K*(r/2) ∧
      2*Window.m n d e r ≤ l*(r/10) ∧ 2*n+2*r ≤ l*(r/10) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2000 / η)
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  refine ⟨(2*k+2)*3, (2*k+2)*11, k*(200*k), by positivity, by positivity, ?_⟩
  intro n d e r hn H hr
  have hnr : n ≤ k*r := by
    have h₁ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2000)).mp hr
    have h₂ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hk).le (Nat.cast_nonneg r)
    have h : (n : ℝ) ≤ (k : ℝ)*r := by
      apply (mul_le_mul_iff_right₀ hη).mp
      linarith only [h₁,h₂]
    exact_mod_cast h
  have hrk : 200*k ≤ r := Nat.le_of_mul_le_mul_left (hn.trans hnr) hk₀
  have hr₀ : 100 ≤ r := by omega
  have hsq : 200*n ≤ r*r := by
    refine (Nat.mul_le_mul_left 200 hnr).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right r hrk
  have hbase : 2*n+2*r ≤ (2*k+2)*r := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hK : 2*n+2*r ≤ (2*k+2)*3*(r/2) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hl : 2*n+2*r ≤ (2*k+2)*11*(r/10) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hm := H.rounding.2.2.2.2.1
  exact ⟨hr₀,hsq,hK,le_trans (by omega) hl,hl⟩

end Chowla02

namespace Chowla02

def axisRateDen (k l : ℕ) := 8*(4*l*l*2^(k+1))

theorem axisRateDen_pos (k l : ℕ) (hl : 0 < l) : 0 < axisRateDen k l := by
  unfold axisRateDen
  positivity

theorem axisRate (k l : ℕ) (hl : 0 < l) {n d e r : ℕ} (H : Window n d e r) :
    2*(n/axisRateDen k l) ≤ shortGain (Window.m n d e r) k l := by
  have hm : n ≤ 4 * Window.m n d e r := by
    have := H.budget
    unfold Window.m
    omega
  rw [shortGain, Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*l*l*2^(k+1))).mpr
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 4)).mp
  calc
    _ = n/axisRateDen k l * axisRateDen k l := by unfold axisRateDen; ring
    _ ≤ n := Nat.div_mul_le_self _ _
    _ ≤ _ := hm

omit [DecidableEq 𝕂] in
theorem axisRate_real {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((Fintype.card 𝕂 : ℝ)^(n/q))⁻¹ ≤ (Fintype.card 𝕂 : ℝ)*(Fintype.card 𝕂 : ℝ)^(-((q:ℝ)⁻¹ * n)) := by
  have hn : n < (n/q + 1)*q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n/q))
  have he : (q:ℝ)⁻¹ * n ≤ ((n/q : ℕ) : ℝ) + 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact_mod_cast hn.le
  calc
    _ = (Fintype.card 𝕂 : ℝ)^(-((n/q : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
    _ ≤ (Fintype.card 𝕂 : ℝ)^(1 + -((q:ℝ)⁻¹ * n)) :=
      Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le (by linarith)
    _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]

end Chowla02

namespace Chowla02

omit [DecidableEq 𝕂] in
theorem axisEnergy {n r t v u i : ℕ} {A α : ℝ}
    (hr : 0 < r) (ht1 : 12*t+4+2*u+4*v+4 ≤ r) (ht2 : 2*u+2*v+2 ≤ t)
    (hi : i ≤ (Fintype.card 𝕂)^r) (hn : 2*n/r ≤ (Fintype.card 𝕂)^v) (ha : 0 ≤ A) (hal : 0 ≤ α)
    (hA : A*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^v) (hα : α*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^v) :
    (Fintype.card 𝕂 : ℝ)^(12*t+4)*(α+((2*n/r:ℕ):ℝ)*A)^2 +
      (Fintype.card 𝕂 : ℝ)^(r-t)*((i:ℝ)*A^2) ≤ (((Fintype.card 𝕂 : ℝ)^u)⁻¹)^2 := by
  have hi' : (i:ℝ) ≤ (Fintype.card 𝕂)^r := by exact_mod_cast hi
  have hn' : ((2*n/r:ℕ):ℝ) ≤ (Fintype.card 𝕂)^v := by exact_mod_cast hn
  let B := α + ((2*n/r:ℕ):ℝ)*A
  have hb : 0 ≤ B := by unfold B; positivity
  have hB : B*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^(v+v+1) := by
    unfold B
    rw [add_mul, mul_assoc, pow_succ, pow_add]
    refine (add_le_add hα (mul_le_mul hn' hA (by positivity) (by positivity))).trans ?_
    have h₁ : (Fintype.card 𝕂 : ℝ)^v ≤ (Fintype.card 𝕂)^v * (Fintype.card 𝕂)^v :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (card_one 𝕂).le)
    have h₂ := mul_le_mul_of_nonneg_left (card_real 𝕂) (mul_self_nonneg ((Fintype.card 𝕂 : ℝ)^v))
    linarith only [h₁,h₂, sq_nonneg ((Fintype.card 𝕂 : ℝ)^v)]
  have hlow : (Fintype.card 𝕂 : ℝ)^(12*t+4)*B^2 * ((Fintype.card 𝕂)^u)^2 * ((Fintype.card 𝕂)^r)^2 * 3 ≤ ((Fintype.card 𝕂)^r)^2 := by
    calc
      _ = (Fintype.card 𝕂 : ℝ)^(12*t+4)*(B*(Fintype.card 𝕂)^r)^2 * ((Fintype.card 𝕂)^u)^2 * 3 := by ring
      _ ≤ (Fintype.card 𝕂 : ℝ)^(12*t+4)*((Fintype.card 𝕂)^(v+v+1))^2 * ((Fintype.card 𝕂)^u)^2 * 3 := by
        gcongr
      _ ≤ _ := by
        refine le_trans (mul_le_mul_of_nonneg_left (card_real 𝕂) (by positivity)) ?_
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (card_one 𝕂).le (by omega)
  have hhigh : (Fintype.card 𝕂 : ℝ)^(r-t)*((i:ℝ)*A^2) * ((Fintype.card 𝕂)^u)^2 * ((Fintype.card 𝕂)^r)^2 * 3 ≤ ((Fintype.card 𝕂)^r)^2 := by
    calc
      _ = (Fintype.card 𝕂 : ℝ)^(r-t)*(i:ℝ)*(A*(Fintype.card 𝕂)^r)^2*((Fintype.card 𝕂)^u)^2*3 := by ring
      _ ≤ (Fintype.card 𝕂 : ℝ)^(r-t)*(Fintype.card 𝕂)^r*((Fintype.card 𝕂)^v)^2*((Fintype.card 𝕂)^u)^2*3 := by
        gcongr
      _ ≤ _ := by
        refine le_trans (mul_le_mul_of_nonneg_left (card_real 𝕂) (by positivity)) ?_
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (card_one 𝕂).le (by omega)
  change (Fintype.card 𝕂 : ℝ)^(12*t+4)*B^2 + (Fintype.card 𝕂)^(r-t)*((i:ℝ)*A^2) ≤ (((Fintype.card 𝕂 : ℝ)^u)⁻¹)^2
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < ((Fintype.card 𝕂)^r)^2)).mp
  linarith only [hlow, hhigh, sq_nonneg ((Fintype.card 𝕂 : ℝ)^r)]

end Chowla02

namespace Chowla02
open Finset Polynomial

def mainDen (k l : ℕ) := 2*axisRateDen k l + 10000*k + 1

theorem mainDen_pos (k l : ℕ) : 0 < mainDen k l := by unfold mainDen; omega

variable {k l n d e r u : ℕ}

theorem mainGain (H : Window n d e r) (hk : 2*n+2*r ≤ k*(r/2)) (hl : 0 < l)
    (hu : u = n/mainDen k l) :
    3*u ≤ shortGain (Window.m n d e r) k l ∧ 10000*u ≤ r := by
  have hu' : u*mainDen k l ≤ n := by rw [hu]; exact Nat.div_mul_le_self _ _
  constructor
  · have hi : 2*u ≤ n/axisRateDen k l := by
      apply (Nat.le_div_iff_mul_le (axisRateDen_pos k l hl)).mpr
      rw [show 2*u*axisRateDen k l = u*(2*axisRateDen k l) by ring]
      exact (Nat.mul_le_mul_left u (show 2*axisRateDen k l ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
    have := axisRate k l hl H
    omega
  · have hr := H.pos
    have hk' : 0 < k := by
      by_contra! hh
      have h : k = 0 := by omega
      rw [h,zero_mul] at hk
      omega
    apply (Nat.mul_le_mul_right_iff hk').mp
    calc
      _ = u*(10000*k) := by ring
      _ ≤ n := (Nat.mul_le_mul_left u (show 10000*k ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
      _ ≤ k*(r/2) := by omega
      _ ≤ k*r := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = r*k := Nat.mul_comm _ _

theorem shortToEnergy {A : ℝ} {i m : ℕ}
    (hi : i ≤ (Fintype.card 𝕂)^r) (h₁ : 3*u ≤ shortGain m k l)
    (ha : 0 ≤ A) (ha' : A*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^u)
    (hc : shortCostConst (𝕂 := 𝕂) k l + k ≤ (Fintype.card 𝕂)^u) :
    (i:ℝ)*A*(shortCostConst (𝕂 := 𝕂) k l+k) ≤ ((Fintype.card 𝕂 : ℝ)^u)⁻¹ * (Fintype.card 𝕂)^shortGain m k l := by
  have hi' : (i:ℝ) ≤ (Fintype.card 𝕂)^r := by exact_mod_cast hi
  have hcost : 0 ≤ shortCostConst (𝕂 := 𝕂) k l + k := by
    exact add_nonneg (shortCostConst_pos (𝕂 := 𝕂) k l).le (Nat.cast_nonneg _)
  have hI : (i:ℝ)*A ≤ (Fintype.card 𝕂)^u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hi' ha).trans ha'
  refine (mul_le_mul hI hc hcost (by positivity)).trans ?_
  rw [← pow_add, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (Fintype.card 𝕂)^u)).mpr
  rw [← pow_add]
  exact pow_le_pow_right₀ (card_one 𝕂).le (by omega)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem mainCost (k l : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      k ≤ (Fintype.card 𝕂)^(n/mainDen k l) ∧ shortCostConst (𝕂 := 𝕂) k l + k ≤ (Fintype.card 𝕂)^(n/mainDen k l) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (shortCostConst (𝕂 := 𝕂) k l + k)
  refine ⟨(L+k)*mainDen k l, ?_⟩
  intro n hn
  have h := (Nat.le_div_iff_mul_le (mainDen_pos k l)).mpr hn
  have h₁ := h.trans (Nat.lt_pow_self (Fintype.one_lt_card (α := 𝕂))).le
  exact ⟨by omega,hL.le.trans (by exact_mod_cast (show L ≤ (Fintype.card 𝕂)^(n/mainDen k l) by omega))⟩

end Chowla02

namespace Chowla02
open Finset

variable {N : ℕ} {S : Finset (Polynomial 𝕂)} {mu : (Polynomial 𝕂) → ℤ} {M L a b : (Polynomial 𝕂)}
    {ψ : (Polynomial 𝕂) → ℂ} {ε : ℝ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem AxisEstimate.mono (H : AxisEstimate N S mu M L a b ψ ε)
    {δ : ℝ} (he : 0 ≤ ε) (h : ε ≤ δ) : AxisEstimate N S mu M L a b ψ δ := by
  obtain ⟨I,B,ρ,hB,hd,hcover,hs⟩ := H
  refine ⟨I,B,ρ,hB,hd,hcover.trans ?_,hs.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he h 2) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

def JointData (n d e r u : ℕ) (M L a b h : (Polynomial 𝕂)) (S : Finset (Polynomial 𝕂)) : Prop :=
  ∃ (I : Finset (Polynomial 𝕂)) (J : Finset (MonPair 𝕂)) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ) (A α : ℝ),
    (∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h) ∧
    (∀ p ∈ I, p.Monic) ∧ I.card ≤ (Fintype.card 𝕂)^r ∧
    (∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z) ∧
    BoxControl n r S I M L a b (pairMixture J c) A ∧
    (∑ p ∈ I, ∑ z ∈ J, c p z = 1) ∧
    A*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^u ∧ 0 ≤ α ∧ α*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^u ∧
    ∀ χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ,
      (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
        (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
          x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α

variable {n d e r k l : ℕ} {S : Finset (Polynomial 𝕂)} {M L a b h : (Polynomial 𝕂)} {mu : (Polynomial 𝕂) → ℤ} {ψ : (Polynomial 𝕂) → ℂ}

theorem mainEstimate (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1) (he : M.natDegree = e) (hL : L.natDegree = d)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hc₁ : k ≤ (Fintype.card 𝕂)^(n/mainDen k l))
    (hc₂ : shortCostConst (𝕂 := 𝕂) k l + k ≤ (Fintype.card 𝕂)^(n/mainDen k l))
    (hpos : 1 ≤ n/mainDen k l)
    (hd : JointData n d e r (n/mainDen k l) M L a b h S) :
    AxisEstimate (n-d-e) S mu M L a b ψ
      ((Fintype.card 𝕂 : ℝ)*(Fintype.card 𝕂 : ℝ)^(-((mainDen k l:ℝ)⁻¹ * n))) := by
  let _ := boxFintype (𝕂 := 𝕂) (n-d-e)
  obtain ⟨I,J,c,A,α,hi,hmon,hI,hs,wc,hc,hA,hal,hα,hdual⟩ := hd
  obtain ⟨hgain,hrate⟩ := mainGain H hk hl rfl
  have hdiv : 2*n/r ≤ (Fintype.card 𝕂)^(n/mainDen k l) := by
    have hb : 2*n ≤ k*r :=
      (show 2*n ≤ k*(r/2) by omega).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    exact (Nat.div_le_div_right hb).trans ((Nat.mul_div_cancel _ H.pos).le.trans hc₁)
  have heng := axisEnergy H.pos (t := r/1000) (u := n/mainDen k l)
    (by omega) (by omega) hI hdiv wc.nonneg hal hA hα
  have hbudget := shortToEnergy hI hgain wc.nonneg hA hc₂
  have hae := axis_from_bands H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn hmon
    (by omega : 6*(r/1000)+3 ≤ r) hs wc hc hdual heng hbudget
  exact hae.mono (by positivity) (axisRate_real (mainDen_pos k l) n)

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

def poolTotal (I : Finset (Polynomial 𝕂)) (R : (Polynomial 𝕂) → Finset (MonPair 𝕂)) : ℕ :=
  ∑ p ∈ I, (R p).card

noncomputable def poolCoef (I : Finset (Polynomial 𝕂)) (R : (Polynomial 𝕂) → Finset (MonPair 𝕂))
    (p : (Polynomial 𝕂)) (z : (MonPair 𝕂)) : ℂ :=
  if z ∈ R p then (poolTotal I R : ℂ)⁻¹ else 0

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolCoef_expand (I : Finset (Polynomial 𝕂)) (R : (Polynomial 𝕂) → Finset (MonPair 𝕂))
    (F : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ) :
    (∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z * F p z) =
      (poolTotal I R : ℂ)⁻¹ * ∑ p ∈ I, ∑ z ∈ R p, F p z := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hsub : R p ⊆ I.biUnion R := fun _ hz => mem_biUnion.mpr ⟨p,hp,hz⟩
  calc
    _ = ∑ z ∈ R p, poolCoef I R p z * F p z := by
      symm
      refine sum_subset hsub fun z _ hz => ?_
      rw [poolCoef, ite_eq_right hz, zero_mul]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun z hz => by rw [poolCoef, ite_eq_left hz]

theorem poolCoef_sum (I : Finset (Polynomial 𝕂)) (R : (Polynomial 𝕂) → Finset (MonPair 𝕂))
    (h : poolTotal I R ≠ 0) :
    ∑ p ∈ I, ∑ z ∈ I.biUnion R, poolCoef I R p z = 1 := by
  have he := poolCoef_expand I R (fun _ _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  rw [he, ← Nat.cast_sum]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolCoef_norm (I : Finset (Polynomial 𝕂)) (R : (Polynomial 𝕂) → Finset (MonPair 𝕂))
    (p : (Polynomial 𝕂)) (z : (MonPair 𝕂)) :
    ‖poolCoef I R p z‖ ≤ (poolTotal I R : ℝ)⁻¹ := by
  unfold poolCoef
  split
  · rw [norm_inv, Complex.norm_natCast]
  · rw [norm_zero]
    positivity

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolCoef_mem {I : Finset (Polynomial 𝕂)} {R : (Polynomial 𝕂) → Finset (MonPair 𝕂)}
    {p : (Polynomial 𝕂)} {z : (MonPair 𝕂)} (h : poolCoef I R p z ≠ 0) : z ∈ R p := by
  by_contra hz
  exact h (by rw [poolCoef, ite_eq_right hz])

end Chowla02

namespace Chowla02

theorem poolChoose {N t : ℕ} (h : 2*t ≤ N) :
    N^t ≤ (2*(t+1))^t * Nat.choose N t := by
  have hf : t.factorial ≤ (t+1)^t :=
    (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left (Nat.le_succ t) t)
  calc
    _ ≤ (2*(N+1-t))^t := Nat.pow_le_pow_left (by omega) _
    _ = 2^t * (N+1-t)^t := mul_pow _ _ _
    _ ≤ 2^t * N.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N t)
    _ = 2^t * (t.factorial * N.choose t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^t * ((t+1)^t * N.choose t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
    _ = _ := by rw [← Nat.mul_assoc, ← mul_pow]

theorem poolGood {j t n : ℕ} {H : (Polynomial 𝕂)} (hj : 0 < j) (hh : H ≠ 0)
    (hu : H.natDegree ≤ 10*n) (ht : t ≤ n) (hb : 100*(n+1)*j ≤ (Fintype.card 𝕂)^j) :
    (Fintype.card 𝕂)^(t*j) ≤ (8*j*(t+1))^t * (goodProducts (primePool3 (𝕂 := 𝕂) j) H t).card := by
  let Q := (Fintype.card 𝕂)^j / (2*j)
  let N := Q - H.natDegree / j
  have hp : 0 < 2*j := by omega
  have hQ : 50*(n+1) ≤ Q := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact (show 50*(n+1)*(2*j) = 100*(n+1)*j by ring).trans_le hb
  have hloss := (Nat.div_le_self H.natDegree j).trans hu
  have hN : 2*t ≤ N := by dsimp only [N]; omega
  have hscale : (Fintype.card 𝕂)^j ≤ 4*j*N := by
    have hQN : Q+1 ≤ 2*N := by dsimp only [N]; omega
    calc
      _ ≤ (Q+1)*(2*j) := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self Q)).le
      _ ≤ (2*N)*(2*j) := Nat.mul_le_mul_right _ hQN
      _ = _ := by ring
  have hchoose : N.choose t ≤ (goodProducts (primePool3 (𝕂 := 𝕂) j) H t).card :=
    goodProducts_primePool3_lower hj hh t
  calc
    _ = ((Fintype.card 𝕂)^j)^t := by rw [Nat.mul_comm t j, pow_mul]
    _ ≤ (4*j*N)^t := Nat.pow_le_pow_left hscale _
    _ = (4*j)^t * N^t := mul_pow _ _ _
    _ ≤ (4*j)^t * ((2*(t+1))^t * N.choose t) := Nat.mul_le_mul_left _ (poolChoose hN)
    _ = (8*j*(t+1))^t * N.choose t := by
      rw [← Nat.mul_assoc, ← mul_pow, show 4*j*(2*(t+1)) = 8*j*(t+1) by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ hchoose

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def poolBand (j q t : ℕ) (H : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  (goodProducts (primePool3 (𝕂 := 𝕂) j) H t ×ˢ goodProducts (primePool3 (𝕂 := 𝕂) q) H 1).image
    (fun z => z.1*z.2)

theorem poolBand_spec {j q t : ℕ} {H Z : (Polynomial 𝕂)} (hj : j < q) (hz : Z ∈ poolBand j q t H) :
    Z.Monic ∧ Z.natDegree = t*j+q ∧ Squarefree Z ∧ IsCoprime Z H ∧ ¬Z ∣ H ∧
    ∃ S : Finset (Polynomial 𝕂), Z = (∏ P ∈ S,P) ∧
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P.natDegree = j ∨ P.natDegree = q)) := by
  obtain ⟨⟨A,B⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ham,had,has,hac,_⟩ := goodProducts_spec (primePool3_spec j) ha
  obtain ⟨hbm,hbd,hbs,hbc,hbn⟩ := goodProducts_spec (primePool3_spec q) hb
  have hc : IsCoprime A B :=
    goodProducts_coprime_of_ne hj.ne (primePool3_spec j) (primePool3_spec q) ha hb
  refine ⟨ham.mul hbm, ?_, squarefree_mul_iff.mpr ⟨hc.isRelPrime,has,hbs⟩, hac.mul_left hbc,
    fun hd => hbn (by decide) ((dvd_mul_left B A).trans hd), ?_⟩
  · rw [natDegree_mul ham.ne_zero hbm.ne_zero, had, hbd, one_mul]
  obtain ⟨I,hi,hI⟩ := mem_image.mp (goodProducts_subset _ _ _ ha)
  obtain ⟨J,hj',hJ⟩ := mem_image.mp (goodProducts_subset _ _ _ hb)
  have h₁ (P : (Polynomial 𝕂)) (hp : P ∈ I) := primePool3_spec j P (mem_powerset.mp hi hp)
  have h₂ (P : (Polynomial 𝕂)) (hp : P ∈ J) := primePool3_spec q P (mem_powerset.mp hj' hp)
  have hd : Disjoint I J := disjoint_left.mpr fun P hpi hpj =>
    hj.ne ((h₁ P hpi).2.2.symm.trans (h₂ P hpj).2.2)
  refine ⟨I ∪ J, ?_, ?_⟩
  · rw [prod_union hd, hI, hJ]
  · intro P hp
    rcases mem_union.mp hp with hpi | hpj
    · obtain ⟨hm,hir,he⟩ := h₁ P hpi
      exact ⟨hm,hir,Or.inl he⟩
    · obtain ⟨hm,hir,he⟩ := h₂ P hpj
      exact ⟨hm,hir,Or.inr he⟩

theorem poolBand_card {j q : ℕ} (hj : j < q) (t : ℕ) (H : (Polynomial 𝕂)) :
    (poolBand j q t H).card =
      (goodProducts (primePool3 (𝕂 := 𝕂) j) H t).card * (goodProducts (primePool3 (𝕂 := 𝕂) q) H 1).card :=
  goodProducts_pair_card hj.ne (primePool3_spec j) (primePool3_spec q)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

def poolDegree (n d e r : ℕ) := Window.wideA n d e r + Window.wideV d e r

def PoolCancellation (n d e r : ℕ) (M L a b : (Polynomial 𝕂)) (I : Finset (Polynomial 𝕂))
    (R : (Polynomial 𝕂) → Finset (MonPair 𝕂)) : Prop :=
  ∀ χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ,
    (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*(r/1000) ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
      (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) (r/1000) ∧
        x.val = q*v) → χ x = 1) →
    ‖∑ p ∈ I, ∑ z ∈ R p, dualRemainder p M L a b z χ‖ ≤ (Fintype.card 𝕂 : ℝ)^poolDegree n d e r

variable {n d e r j u : ℕ} {I S P Q : Finset (Polynomial 𝕂)} {R : (Polynomial 𝕂) → Finset (MonPair 𝕂)}
  {M L a b h : (Polynomial 𝕂)}

theorem poolControl (H : Window n d e r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hm : M ≠ 0) (hl : L ≠ 0)
    (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hmon : ∀ p ∈ I, p.Monic) (hI : I.card ≤ (Fintype.card 𝕂)^r)
    (hd : BandFamily (I.biUnion R) P Q j)
    (hs : ∀ p ∈ I, ∀ z ∈ R p, ShortBands n d e r M L p h z ∧
      ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h)
    (hsize : 2^((2*n+2*r)/j)*(Fintype.card 𝕂)^(r+poolDegree n d e r) ≤ (Fintype.card 𝕂)^u*poolTotal I R)
    (hu : PoolCancellation n d e r M L a b I R) :
    JointData n d e r u M L a b h S := by
  let T := poolTotal I R
  let D := poolDegree n d e r
  let B := (T:ℝ)⁻¹ * (Fintype.card 𝕂 : ℝ)^D
  let A := (2:ℝ)^((2*n+2*r)/j)*B
  have ht : 0 < T := by
    by_contra! h
    have heq : poolTotal I R = 0 := Nat.eq_zero_of_le_zero h
    rw [heq,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (by positivity)
  have hs' (p : (Polynomial 𝕂)) (hp : p ∈ I) (z : (MonPair 𝕂)) (hc : poolCoef I R p z ≠ 0) :=
    hs p hp z (poolCoef_mem hc)
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : BoxControl n r S I M L a b (pairMixture (I.biUnion R) (poolCoef I R)) A := by
    apply boxControl_of_bands H (fun p hp => ⟨hmon p hp,(hi p hp).1,(hi p hp).2.1⟩)
      hd (poolCoef I R) hm hl he hL (sub_eq_iff_eq_add'.mp hab) hf
      (fun p hp z _ hz => (hs' p hp z hz).2) hb
    intro p hp z _
    by_cases hz : poolCoef I R p z = 0
    · rw [hz,norm_zero,zero_mul]
      exact hb
    obtain ⟨_,_,_,_,_,_,hz₁,hz₂,_⟩ := (hs' p hp z hz).1
    rw [hz₁,hz₂]
    exact mul_le_mul_of_nonneg_right (poolCoef_norm I R p z) (by positivity)
  have hA : A*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^u := by
    have hx : (2:ℝ)^((2*n+2*r)/j)*(Fintype.card 𝕂)^(r+D) ≤ (Fintype.card 𝕂)^u*T := by exact_mod_cast hsize
    have ht' : 0 < (T:ℝ) := by positivity
    unfold A B
    rw [show (2:ℝ)^((2*n+2*r)/j)*((T:ℝ)⁻¹*(Fintype.card 𝕂)^D)*(Fintype.card 𝕂)^r =
        ((2:ℝ)^((2*n+2*r)/j)*(Fintype.card 𝕂)^(r+D)) / T by rw [pow_add,div_eq_mul_inv]; ring]
    exact (div_le_iff₀ ht').mpr hx
  have hB : B*(Fintype.card 𝕂)^r ≤ (Fintype.card 𝕂)^u := by
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (by positivity)
  refine ⟨I,I.biUnion R,poolCoef I R,A,B,hi,hmon,hI,
    fun p hp z _ hz => (hs' p hp z hz).1,hw,poolCoef_sum I R ht.ne',hA,hb,hB,?_⟩
  intro χ hχ
  rw [poolCoef_expand I R (fun p z => dualRemainder p M L a b z χ),
    norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hu χ hχ) (by positivity)

end Chowla02

namespace Chowla02

def poolPrice (n : ℕ) := 8*(n+1)*(n+1)

theorem poolPrice_pos (n : ℕ) : 0 < poolPrice n := by
  unfold poolPrice
  positivity

theorem poolBand_lower {n j q t : ℕ} {H : (Polynomial 𝕂)}
    (hj : 0 < j) (hjq : j < q) (hq : q ≤ n) (ht : t ≤ n)
    (hh : H ≠ 0) (hu : H.natDegree ≤ 10*n) (hb : 100*(n+1)*n ≤ (Fintype.card 𝕂)^j) :
    (Fintype.card 𝕂)^(t*j+q) ≤ (poolPrice n)^(t+1) * (poolBand j q t H).card := by
  have hpack (d u : ℕ) (hd : j ≤ d) (hdn : d ≤ n) (hun : u ≤ n) :
      (Fintype.card 𝕂)^(u*d) ≤ (poolPrice n)^u * (goodProducts (primePool3 (𝕂 := 𝕂) d) H u).card := by
    have hs : 100*(n+1)*d ≤ (Fintype.card 𝕂)^d :=
      (Nat.mul_le_mul_left _ hdn).trans (hb.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) hd))
    have hc : 8*d*(u+1) ≤ poolPrice n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 (hdn.trans (Nat.le_succ n))) (Nat.succ_le_succ hun)
    exact (poolGood (hj.trans_le hd) hh hu hun hs).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc u))
  have hq' := hpack q 1 hjq.le hq (by omega)
  rw [one_mul,pow_one] at hq'
  rw [pow_add, poolBand_card hjq, pow_succ (poolPrice n) t, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hpack j t le_rfl (hjq.le.trans hq) ht) hq'

theorem poolGrowth (k l : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      2^l*(poolPrice n)^(l+1) ≤ (Fintype.card 𝕂)^(n/mainDen k l) ∧ 100*(n+1)*n ≤ (Fintype.card 𝕂)^(n/mainDen k l) := by
  let C := 2^l * 8^(l+1)
  let d := 2*(l+1)
  let L := mainDen k l * (d+1)
  let B := mainDen k l * (2+1)
  refine ⟨max ((C+2*L)*L) ((100+2*B)*B), ?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  constructor
  · rw [show poolPrice n = 8*(n+1)^2 by unfold poolPrice; ring,
      mul_pow, ← pow_mul, ← Nat.mul_assoc]
    exact divPoly (𝕂 := 𝕂) C d (mainDen k l) n (mainDen_pos k l) h₁
  · refine le_trans ?_ (divPoly (𝕂 := 𝕂) 100 2 (mainDen k l) n (mainDen_pos k l) h₂)
    rw [sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ n)

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def poolAxes (r : ℕ) (M L h : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  (primePool3 (𝕂 := 𝕂) r).filter fun p => IsCoprime p (M*L*h)

theorem poolAxes_spec {r : ℕ} {M L h : (Polynomial 𝕂)}
    (hsg : M.Monic ∧ L ≠ 0) :
    (∀ p ∈ poolAxes r M L h, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧
      ¬p ∣ M*L*h) ∧ (∀ p ∈ poolAxes r M L h, p.Monic) ∧
      (poolAxes r M L h).card ≤ (Fintype.card 𝕂)^r := by
  have hs (p : (Polynomial 𝕂)) (hp : p ∈ poolAxes r M L h) :=
    primePool3_spec r p (mem_filter.mp hp).1
  refine ⟨?_,fun p hp => (hs p hp).1,?_⟩
  · intro p hp
    obtain ⟨hm,hi,hd⟩ := hs p hp
    refine ⟨hi,hd,?_,hi.coprime_iff_not_dvd.mp (mem_filter.mp hp).2⟩
    exact ⟨hsg.1.mul hm,mul_ne_zero hsg.2 hm.ne_zero⟩
  · exact monic_axis_fiber_card (poolAxes r M L h)
      (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)
      (0 : Polynomial.degreeLT 𝕂 r →ₗ[𝕂] 𝕂) 0 (Nat.zero_le _) (fun _ _ => rfl)

theorem poolAxes_count {r n : ℕ} {M L h : (Polynomial 𝕂)} (hr : 0 < r) (hh : M*L*h ≠ 0)
    (hu : (M*L*h).natDegree ≤ 10*n) (hb : 100*(n+1)*r ≤ (Fintype.card 𝕂)^r) :
    (Fintype.card 𝕂)^r ≤ 8*r*(1+1)*(poolAxes r M L h).card := by
  have hloss : (primePool3 (𝕂 := 𝕂) r).card ≤ (poolAxes r M L h).card + (M*L*h).natDegree/r := by
    refine prime_band_loss hr hh fun p hp => ?_
    obtain ⟨hm,hi,hd⟩ := primePool3_spec r p hp
    exact ⟨hm,hi,hd.ge⟩
  have hsize : 100*(n+1) ≤ 2*(primePool3 (𝕂 := 𝕂) r).card := by
    apply (Nat.mul_le_mul_right_iff hr).mp
    exact (hb.trans (primePool3_card (𝕂 := 𝕂) hr)).trans_eq (by ring)
  have hhalf : (primePool3 (𝕂 := 𝕂) r).card ≤ 2*(poolAxes r M L h).card := by
    have := (Nat.div_le_self (M*L*h).natDegree r).trans hu
    omega
  calc
    _ ≤ 2*r*(primePool3 (𝕂 := 𝕂) r).card := primePool3_card (𝕂 := 𝕂) hr
    _ ≤ 2*r*(2*(poolAxes r M L h).card) := Nat.mul_le_mul_left _ hhalf
    _ = 4*r*(poolAxes r M L h).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def poolPairs (I J : Finset (Polynomial 𝕂)) : Finset (MonPair 𝕂) :=
  I.subtype Monic ×ˢ J.subtype Monic

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolPairs_mem {I J : Finset (Polynomial 𝕂)} {z : (MonPair 𝕂)} :
    z ∈ poolPairs I J ↔ z.1.val ∈ I ∧ z.2.val ∈ J := by
  rw [poolPairs, mem_product, mem_subtype, mem_subtype]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolPairs_card {I J : Finset (Polynomial 𝕂)}
    (hi : ∀ P ∈ I, P.Monic) (hj : ∀ P ∈ J, P.Monic) :
    (poolPairs I J).card = I.card*J.card := by
  rw [poolPairs, card_product, card_subtype, card_subtype,
    filter_true_of_mem hi, filter_true_of_mem hj]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem poolPairs_sum {I J : Finset (Polynomial 𝕂)}
    (hi : ∀ P ∈ I, P.Monic) (hj : ∀ P ∈ J, P.Monic) (F : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) :
    (∑ z ∈ poolPairs I J, F z.1.val z.2.val) = ∑ x ∈ I, ∑ y ∈ J, F x y := by
  rw [poolPairs, sum_product]
  calc
    _ = ∑ x ∈ I.subtype Monic, ∑ y ∈ J, F x.val y :=
      sum_congr rfl fun x _ => sum_subtype_of_mem (s := J) (F x.val) hj
    _ = _ := sum_subtype_of_mem (s := I) (fun x => ∑ y ∈ J, F x y) hi

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def poolExclude (M L h p : (Polynomial 𝕂)) := W (p*(M*L)) h * (M*L)

noncomputable def poolRows {r A B : ℕ} (s : BandSplit r A B) (M L h p : (Polynomial 𝕂)) :=
  poolPairs (poolBand s.j₁ s.q₁ s.t₁ (poolExclude M L h p))
    (poolBand s.j₂ s.q₂ s.t₂ (poolExclude M L h p))

noncomputable def poolRange (r : ℕ) :=
  ((basisBox (𝕂 := 𝕂) (r+1)).filter fun P => P.Monic ∧ Irreducible P ∧ r/10 ≤ P.natDegree)

variable {n d e r : ℕ} {M L a b p h : (Polynomial 𝕂)} {z : (MonPair 𝕂)}

omit [CharP 𝕂 3] in
theorem poolRange_mem {P : (Polynomial 𝕂)} (hm : P.Monic) (hi : Irreducible P)
    (hlo : r ≤ 10*P.natDegree) (hhi : 2*P.natDegree ≤ r) :
    P ∈ poolRange (𝕂 := 𝕂) r := by
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hm,hi,by omega⟩
  apply degree_le_natDegree.trans_lt
  exact WithBot.coe_lt_coe.mpr (by omega : P.natDegree < r+1)

theorem poolRows_support (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hz : z ∈ poolRows s M L h p) :
    (z.1.val ∈ bandProducts (poolRange (𝕂 := 𝕂) r) ∧ z.2.val ∈ bandProducts (poolRange (𝕂 := 𝕂) r)) ∧
    ShortBands n d e r M L p h z ∧ ¬z.1.val ∣ W (p*(M*L)) h ∧ ¬z.2.val ∣ W (p*(M*L)) h := by
  obtain ⟨hz₁,hz₂⟩ := poolPairs_mem.mp hz
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  obtain ⟨_,hd₁,_,hc₁,hn₁,U,hu,hU⟩ := poolBand_spec (hlt.trans hgap) hz₁
  obtain ⟨_,hd₂,_,_,hn₂,V,hv,hV⟩ := poolBand_spec (hgap.trans hsep) hz₂
  have hu' (P : (Polynomial 𝕂)) (hp : P ∈ U) : P.Monic ∧ Irreducible P ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
    obtain ⟨hm,hi,he⟩ := hU P hp
    refine ⟨hm,hi,s.in_band ?_⟩
    rcases he with he|he <;> simp [he]
  have hv' (P : (Polynomial 𝕂)) (hp : P ∈ V) : P.Monic ∧ Irreducible P ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
    obtain ⟨hm,hi,he⟩ := hV P hp
    refine ⟨hm,hi,s.in_band ?_⟩
    rcases he with he|he <;> simp [he]
  have hsub (T : Finset (Polynomial 𝕂))
      (ht : ∀ P ∈ T, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r) :
      T ⊆ poolRange (𝕂 := 𝕂) r := by
    intro P hp
    obtain ⟨hm,hi,hl,hh⟩ := ht P hp
    exact poolRange_mem hm hi hl hh
  have hc : IsCoprime z.1.val (W (p*(M*L)) h * (M*L)) := hc₁
  exact ⟨⟨mem_image.mpr ⟨U,mem_powerset.mpr (hsub U hu'),hu.symm⟩,
    mem_image.mpr ⟨V,mem_powerset.mpr (hsub V hv'),hv.symm⟩⟩,
    ⟨U,V,hu,hv,hu',fun P hp => (hv' P hp).2.2.2,hd₁.trans s.left.symm,
      hd₂.trans s.right.symm,hc.of_mul_right_left⟩,
    fun hv => hn₁ (dvd_mul_of_dvd_left hv _),fun hv => hn₂ (dvd_mul_of_dvd_left hv _)⟩

theorem poolFamily (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hr : 100 ≤ r) (I : Finset (Polynomial 𝕂)) (M L h : (Polynomial 𝕂)) :
    BandFamily (I.biUnion (poolRows s M L h)) (poolRange (𝕂 := 𝕂) r) (poolRange (𝕂 := 𝕂) r) (r/10) := by
  refine ⟨by omega,fun _ hp => (mem_filter.mp hp).2,fun _ hp => (mem_filter.mp hp).2,?_⟩
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz
  exact (poolRows_support s hp).1
end Chowla02

namespace Chowla02
open Polynomial Finset

variable {n d e r : ℕ} {M L h p q : (Polynomial 𝕂)} {z : (MonPair 𝕂)}

theorem poolBasisY (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hz : z ∈ poolRows s M L h p) :
    ∃ V : Finset (Polynomial 𝕂), z.2.val = (∏ P ∈ V,P) ∧
      ∀ P ∈ V, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree := by
  obtain ⟨_,_,_,_,_,V,hv,hV⟩ :=
    poolBand_spec (s.gap.trans s.sep) (poolPairs_mem.mp hz).2
  refine ⟨V,hv,fun P hp => ?_⟩
  obtain ⟨hm,hi,he⟩ := hV P hp
  refine ⟨hm,hi,(s.in_band ?_).1⟩
  rcases he with he|he <;> simp [he]

theorem poolBasis (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (hr : 100 ≤ r) (hi : Irreducible p) (hp : p.natDegree = r)
    (hq : q ≠ 0) (hd : q.natDegree ≤ 6*(r/1000))
    (hz : z ∈ poolRows s M L h p) :
    IsCoprime (z.1.val*z.2.val) (derivative (z.1.val*z.2.val)) ∧
    IsCoprime (z.1.val*z.2.val) (M*L) ∧
    IsCoprime (z.1.val*z.2.val) (p*q) ∧
    IsCoprime (z.1.val*z.2.val) (W (M*L*p) h) ∧ IsCoprime z.1.val z.2.val := by
  obtain ⟨hz₁,hz₂⟩ := poolPairs_mem.mp hz
  obtain ⟨_,hlt,hgap,hsep,_⟩ := s.ordered
  obtain ⟨_,_,hs₁,hc₁,_,U,hu,hU⟩ := poolBand_spec (hlt.trans hgap) hz₁
  obtain ⟨_,_,hs₂,hc₂,_,V,hv,hV⟩ := poolBand_spec (hgap.trans hsep) hz₂
  have hZY : IsCoprime z.1.val z.2.val := by
    rw [hu,hv]
    refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
    obtain ⟨hmP,hiP,heP⟩ := hU P hP
    obtain ⟨hmQ,hiQ,heQ⟩ := hV Q hQ
    apply hiP.coprime_iff_not_dvd.mpr
    intro hdiv
    have he := eq_of_monic_of_associated hmP hmQ (hiP.associated_of_dvd hiQ hdiv)
    rw [he] at heP
    omega
  have hsep' : IsCoprime (z.1.val*z.2.val) (derivative (z.1.val*z.2.val)) :=
    PerfectField.separable_iff_squarefree.mpr
      (squarefree_mul_iff.mpr ⟨hZY.isRelPrime,hs₁,hs₂⟩)
  have hc : IsCoprime (z.1.val*z.2.val) (W (p*(M*L)) h * (M*L)) := hc₁.mul_left hc₂
  refine ⟨hsep',hc.of_mul_right_right,?_,?_,hZY⟩
  · have hunit (P : (Polynomial 𝕂)) (hP : Irreducible P)
        (he : P.natDegree ∈ ({s.j₁,s.j₂,s.q₁,s.q₂} : Finset ℕ)) : IsCoprime P (p*q) := by
      obtain ⟨hlo,hhi⟩ := s.in_band he
      have hcop := resSmall_irreducible hP.ne_zero hi (by omega)
      exact hcop.symm.mul_right (resSmall_irreducible hq hP (by omega))
    rw [hu,hv]
    apply IsCoprime.mul_left
    · refine IsCoprime.prod_left fun P hP => ?_
      obtain ⟨_,hir,he⟩ := hU P hP
      apply hunit P hir
      rcases he with he|he <;> simp [he]
    · refine IsCoprime.prod_left fun P hP => ?_
      obtain ⟨_,hir,he⟩ := hV P hP
      apply hunit P hir
      rcases he with he|he <;> simp [he]
  · rw [mul_comm (M*L) p]
    exact hc.of_mul_right_left

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r l u : ℕ} {M L h : (Polynomial 𝕂)}

theorem poolSize_counts (H : Window n d e r) (hr : 100 ≤ r)
    (hl : 2*n+2*r ≤ l*(r/10))
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    s.t₁+s.t₂+2 ≤ l ∧ s.t₁+s.t₂+2 ≤ n := by
  have hw : Window.wideA n d e r + Window.wideV d e r ≤ n := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have hb := H.budget
    unfold Window.s Window.m Window.Δ
    omega
  have hc := s.counts.2.2.trans (Nat.mul_le_mul_left 10 hw)
  have hq : (s.t₁+s.t₂+2)*(r/10) ≤ n := by
    apply (Nat.mul_le_mul_left_iff (by decide : 0 < 10)).mp
    rw [mul_comm 10 ((s.t₁+s.t₂+2)*(r/10)),mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self r 10)).trans hc
  refine ⟨(Nat.mul_le_mul_right_iff (by omega : 0 < r/10)).mp
    (hq.trans ((show n ≤ 2*n+2*r by omega).trans hl)), ?_⟩
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < r/10)).trans hq

theorem poolSize_row (H : Window n d e r) (hr : 100 ≤ r)
    (hl : 2*n+2*r ≤ l*(r/10)) (hb : 100*(n+1)*n ≤ (Fintype.card 𝕂)^(r/10))
    (hm : M ≠ 0) (hL : L ≠ 0) (he : M.natDegree = e) (hd : L.natDegree = d)
    (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r))
    (p : (Polynomial 𝕂)) (hp : p ∈ poolAxes r M L h) :
    (Fintype.card 𝕂)^poolDegree n d e r ≤ (poolPrice n)^l * (poolRows s M L h p).card := by
  obtain ⟨hp₀,hpc⟩ := mem_filter.mp hp
  obtain ⟨_,hi,hpr⟩ := primePool3_spec r p hp₀
  have hdet := axis_det_ne_zero (M := M) (L := L) (h := h) hi (hi.coprime_iff_not_dvd.mp hpc)
  have hne : poolExclude M L h p ≠ 0 := mul_ne_zero hdet (mul_ne_zero hm hL)
  have hwindow := H.budget
  have hu : (poolExclude M L h p).natDegree ≤ 10*n := by
    unfold poolExclude
    apply natDegree_mul_le.trans
    have h₁ := axis_det_degree p M L h
    have h₂ : (M*L).natDegree ≤ M.natDegree + L.natDegree := natDegree_mul_le
    omega
  obtain ⟨hc,ht⟩ := poolSize_counts H hr hl s
  obtain ⟨hj,hstep,hgap,hsep,hq⟩ := s.ordered
  have hj₁ := hstep.trans hgap
  have hj₂ := hgap.trans hsep
  have h₁ := poolBand_lower (t := s.t₁) (by omega) hj₁ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)))
  have h₂ := poolBand_lower (t := s.t₂) (by omega) hj₂ (by omega) (by omega) hne hu
    (hb.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)))
  have hprod := Nat.mul_le_mul h₁ h₂
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add] at hprod
  have hw : poolDegree n d e r = s.t₁*s.j₁+s.q₁+(s.t₂*s.j₂+s.q₂) :=
    congrArg₂ Nat.add s.left s.right
  rw [hw, poolRows, poolPairs_card
    (fun _ hz => (poolBand_spec hj₁ hz).1) (fun _ hz => (poolBand_spec hj₂ hz).1)]
  exact hprod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n) (by omega)))

theorem poolSize (H : Window n d e r) (hr : 100 ≤ r) (hl : 2*n+2*r ≤ l*(r/10))
    (hb : 100*(n+1)*n ≤ (Fintype.card 𝕂)^(r/10)) (hcost : 2^l*(poolPrice n)^(l+1) ≤ (Fintype.card 𝕂)^u)
    (hm : M ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (he : M.natDegree = e)
    (hd : L.natDegree = d) (hh' : h.natDegree ≤ n)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    2^((2*n+2*r)/(r/10))*(Fintype.card 𝕂)^(r+poolDegree n d e r) ≤
      (Fintype.card 𝕂)^u*poolTotal (poolAxes r M L h) (poolRows s M L h) := by
  let I := poolAxes r M L h
  let R := poolRows s M L h
  have hwindow := H.budget
  have hrn : r ≤ n := by omega
  have hne := mul_ne_zero (mul_ne_zero hm hL) hh
  have hu : (M*L*h).natDegree ≤ 10*n := by
    rw [natDegree_mul (mul_ne_zero hm hL) hh, natDegree_mul hm hL]
    omega
  have hs : 100*(n+1)*r ≤ (Fintype.card 𝕂)^r :=
    (Nat.mul_le_mul_left _ hrn).trans (hb.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)))
  have hax : (Fintype.card 𝕂)^r ≤ poolPrice n * I.card := by
    refine (poolAxes_count H.pos hne hu hs).trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (hrn.trans (Nat.le_succ n))) (by omega)
  have hsum : I.card * (Fintype.card 𝕂)^poolDegree n d e r ≤ poolPrice n ^ l * poolTotal I R := by
    have hrow := sum_le_sum (s := I) (poolSize_row H hr hl hb hm hL he hd hh' s)
    rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at hrow
    exact hrow
  have htotal : (Fintype.card 𝕂)^(r+poolDegree n d e r) ≤ poolPrice n ^ (l+1) * poolTotal I R := by
    rw [pow_add,pow_succ']
    refine (Nat.mul_le_mul_right _ hax).trans ?_
    rw [mul_assoc, mul_assoc (poolPrice n)]
    exact Nat.mul_le_mul_left _ hsum
  have hdiv : (2*n+2*r)/(r/10) ≤ l :=
    (Nat.mul_le_mul_right_iff (by omega : 0 < r/10)).mp ((Nat.div_mul_le_self _ _).trans hl)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hdiv) htotal).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hcost

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Uniform additive twists of two small-slope polynomial Möbius values.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem phase_ne {P B H : (Polynomial 𝕂)} (hi : Irreducible P) (hb : IsCoprime P B)
    (hh : IsCoprime P H) : crtPhaseBase B H P ≠ 0 := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hn (x : (Polynomial 𝕂)) (hx : IsCoprime P x) : AdjoinRoot.mk P x ≠ 0 :=
    fun hz => hi.coprime_iff_not_dvd.mp hx (AdjoinRoot.mk_eq_zero.mp hz)
  rw [crtPhaseBase,dite_eq_left hi]
  exact div_ne_zero (neg_ne_zero.mpr (hn _ hh))
    (mul_ne_zero (hn _ hb) (pow_ne_zero _ (hn _ (PerfectField.separable_of_irreducible hi))))

variable {n d e r k : ℕ}

namespace Scene
variable (s : Scene (𝕂 := 𝕂) n d e r k)

theorem check_pair (t : BandSplit r (wideA n d e r) (wideV d e r))
    (hi : Irreducible s.p) (hp : IsCoprime s.p (s.M*s.L*(s.M*s.b-s.L*s.a)))
    {z : (MonPair 𝕂)} (hz : z ∈ poolRows t s.M s.L (s.M*s.b-s.L*s.a) s.p) :
    s.okPair z.1.val z.2.val ∧ s.okRight z.2.val := by
  have hd : s.q.natDegree ≤ 6*(r/1000) := by rw [← s.hk]; exact s.dq
  have hq := resSmall_irreducible s.hq.ne_zero hi (by have := s.dp; have := s.hr; omega)
  obtain ⟨hc,hm,hu,hw,_⟩ := poolBasis t s.hr hi s.dp s.hq.ne_zero hd hz
  obtain ⟨V,hv,hV⟩ := poolBasisY t hz
  have hdeg := (poolBand_spec (t.gap.trans t.sep) (poolPairs_mem.mp hz).2).2.1
  refine ⟨⟨hc,hm.of_mul_right_left,hm.of_mul_left_right.of_mul_right_right,hu,
      (hp.of_mul_right_left.of_mul_right_left.mul_right hq.pow_right).symm⟩,
    z.2.property,hdeg.trans t.right.symm,hu.of_mul_left_right.of_mul_right_left.symm,
    V,hv,?_⟩
  intro P hP
  have hdiv : P ∣ z.2.val := by rw [hv]; exact dvd_prod_of_mem _ hP
  have h₁ := hm.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  have h₂ := hu.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  have h₃ := hw.of_mul_left_right.of_isCoprime_of_dvd_left hdiv
  obtain ⟨hmP,hiP,hlo⟩ := hV P hP
  refine ⟨hmP,hiP,hlo,(h₂.of_mul_right_left.mul_right
    (h₁.of_mul_right_left.mul_right h₂.of_mul_right_right.pow_right)).pow_right,
    phase_ne hiP ?_ h₃⟩
  exact ((h₂.of_mul_right_right.pow_right.mul_right h₂.of_mul_right_left.pow_right).mul_right
    h₁.of_mul_right_right.pow_right).mul_right h₁.of_mul_right_left.pow_right

theorem axis (t : BandSplit r (wideA n d e r) (wideV d e r))
    (hi : Irreducible s.p) (hp : IsCoprime s.p (s.M*s.L*(s.M*s.b-s.L*s.a))) :
    ‖∑ z ∈ poolRows t s.M s.L (s.M*s.b-s.L*s.a) s.p,
        dualRemainder s.p s.M s.L s.a s.b z s.χ‖*(Fintype.card 𝕂)^(2*r) ≤
      ((wideA n d e r+2:ℕ):ℝ) * (((wideV d e r+1:ℕ):ℝ)*(Fintype.card 𝕂 : ℝ)^(poolDegree n d e r+1)) := by
  let H := poolExclude s.M s.L (s.M*s.b-s.L*s.a) s.p
  let S := poolBand t.j₁ t.q₁ t.t₁ H
  let T := poolBand t.j₂ t.q₂ t.t₂ H
  let F := fun Z Y => dualRemainder s.p s.M s.L s.a s.b (asMonic Z,asMonic Y) s.χ
  obtain ⟨_,hlt,hgap,hsep,_⟩ := t.ordered
  have hS (Z : (Polynomial 𝕂)) (hz : Z ∈ S) :
      Z.Monic ∧ Z.natDegree = wideA n d e r ∧ IsCoprime Z (derivative Z) := by
    obtain ⟨hm,hd,hs,_⟩ := poolBand_spec (hlt.trans hgap) hz
    exact ⟨hm,hd.trans t.left.symm,PerfectField.separable_iff_squarefree.mpr hs⟩
  have hT (Y : (Polynomial 𝕂)) (hy : Y ∈ T) : Y.Monic := (poolBand_spec (hgap.trans hsep) hy).1
  have hm (Z : (Polynomial 𝕂)) (hz : Z ∈ S) (Y : (Polynomial 𝕂)) (hy : Y ∈ T) :
      s.okPair Z Y ∧ s.okRight Y :=
    s.check_pair t hi hp (z := (⟨Z,(hS _ hz).1⟩,⟨Y,hT _ hy⟩)) (poolPairs_mem.mpr ⟨hz,hy⟩)
  have hsum : (∑ z ∈ poolPairs S T, dualRemainder s.p s.M s.L s.a s.b z s.χ) =
      ∑ Z ∈ S, ∑ Y ∈ T, F Z Y := by
    rw [← poolPairs_sum (fun Z hz => (hS Z hz).1) hT F]
    apply sum_congr rfl
    intro z _
    dsimp only [F]
    rw [asMonic_of_monic z.1.property,asMonic_of_monic z.2.property]
  unfold poolRows
  rw [hsum]
  rcases S.eq_empty_or_nonempty with he|⟨Z,hz⟩
  · rw [he,sum_empty,norm_zero,zero_mul]
    positivity
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
    (s.estimate hS (T := T) (fun Y hy => (hm Z hz Y hy).2)
      (fun x hx y hy => (hm x hx y hy).1))

end Scene
end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e r k l : ℕ} {M L a b h : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem price (H : Window n d e r) (hr : 100 ≤ r) (hb : 100*(n+1)*n ≤ (Fintype.card 𝕂)^(r/10)) :
    ((Window.wideA n d e r+2:ℕ):ℝ) * ((Window.wideV d e r+1:ℕ):ℝ)*(Fintype.card 𝕂) ≤ (Fintype.card 𝕂 : ℝ)^r := by
  have hw : Window.wideA n d e r + Window.wideV d e r ≤ n := by
    rw [H.wide_total.1,H.witness.2.2.1]
    have := H.budget
    unfold Window.s Window.m Window.Δ
    omega
  have hn : 1 ≤ n := by have := H.budget; omega
  have h₁ : (Window.wideA n d e r+2)*(Window.wideV d e r+1)*(Fintype.card 𝕂) ≤ (Fintype.card 𝕂)^r := by
    calc
      _ ≤ (n+2)*(n+1)*(Fintype.card 𝕂) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (Fintype.card 𝕂)^(r/10+1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (le_trans (by nlinarith) hb)
      _ ≤ _ := Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂)) (by omega)
  exact_mod_cast h₁

theorem cancel (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hbudget : 100*(n+1)*n ≤ (Fintype.card 𝕂)^(r/10))
    (hm : M.natDegree = e) (hM : M.Monic) (hL : L ≠ 0)
    (ha : a.natDegree ≤ n-d-e+M.natDegree) (hab : M*b-L*a=h)
    (s : BandSplit r (Window.wideA n d e r) (Window.wideV d e r)) :
    PoolCancellation n d e r M L a b (poolAxes r M L h) (poolRows s M L h) := by
  subst h
  rintro χ ⟨q,hq,hd,hv⟩
  have hn : ∃ Q : (Polynomial 𝕂), Q.Monic ∧ Q.natDegree ≤ 6*(r/1000) ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
      (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) (r/1000) ∧ x.val = Q*v) →
      χ x = 1 := by
    have hnq := leadingCoeff_ne_zero.mpr hq
    refine ⟨q * C q.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hq,
      by rw [mul_comm,natDegree_C_mul (inv_ne_zero hnq)]; exact hd,?_⟩
    rintro x ⟨v,hv',hx⟩
    refine hv x ⟨q.leadingCoeff⁻¹ • v, (degree_smul_le _ _).trans_lt hv', ?_⟩
    rw [hx, smul_eq_C_mul, mul_assoc]
  obtain ⟨Q,hQ,hQd,hc⟩ := hn
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := M*b-L*a) ⟨hM,hL⟩
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card 𝕂 : ℝ)^r by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ ((Fintype.card 𝕂 : ℝ)^poolDegree n d e r) ?_) ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    let D : Scene (𝕂 := 𝕂) n d e r (r/1000) :=
      ⟨H,he,hr,rfl,hs,M,L,p,Q,a,b,χ,hM,hmon p hp,hQ,hm,hpr,hQd,ha,hc⟩
    have ht := D.axis s hir (hir.coprime_iff_not_dvd.mpr hph)
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card 𝕂 : ℝ)^r by positivity)
    rw [mul_assoc, ← pow_add, ← two_mul]
    refine ht.trans ?_
    rw [pow_succ,show ∀ x y z : ℝ, x*(y*(z*(Fintype.card 𝕂)))=z*(x*y*(Fintype.card 𝕂)) from by intros; ring]
    exact mul_le_mul_of_nonneg_left (price H hr hbudget) (by positivity)
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

theorem joint (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hk : 2*n+2*r ≤ k*(r/2)) (hl : 0 < l)
    (hlen : 2*n+2*r ≤ l*(r/10))
    (hcost : 2^l*(poolPrice n)^(l+1) ≤ (Fintype.card 𝕂)^(n/mainDen k l))
    (hbudget : 100*(n+1)*n ≤ (Fintype.card 𝕂)^(n/mainDen k l))
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hm : M.natDegree = e) (hd : L.natDegree = d)
    (hM : M.Monic) (hL : L ≠ 0) (hh : h ≠ 0) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) :
    JointData n d e r (n/mainDen k l) M L a b h S := by
  have hsmall := (mainGain H hk hl rfl).2
  have hb := hbudget.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕂))
    (show n/mainDen k l ≤ r/10 by omega))
  let x := (X : (Polynomial 𝕂))^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hh' : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le hm.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hd.le (hf x hx).2.1.le).trans (by omega)
  have ha : a.natDegree ≤ n-d-e+M.natDegree := by
    have hx' : x.natDegree = n-d-e := natDegree_X_pow _
    have := H.degree_lt
    rw [show a = M*x+a-M*x by ring]
    exact (natDegree_sub_le _ _).trans (max_le ((hf x hx).2.1.le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  let s := H.wideSplit hr
  obtain ⟨hi,hmon,hcard⟩ := poolAxes_spec (r := r) (h := h) ⟨hM,hL⟩
  exact poolControl H hm hd hM.ne_zero hL hab hf hi hmon hcard
    (poolFamily s hr _ M L h) (fun _ _ _ hz => (poolRows_support s hz).2)
    (poolSize H hr hlen hb hcost hM.ne_zero hL hh hm hd hh' s)
    (cancel H he hr hs hb hm hM hL ha hab s)

end
end Chowla06.Dual

namespace Chowla06
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def Ordered (δ K : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ μ : (Polynomial 𝕂) → ℤ, Mob μ → ∀ a b c d : (Polynomial 𝕂),
    Row N a b → Row N c d → a.Monic → a.natDegree ≤ c.natDegree →
    a*d-c*b ≠ 0 → IsCoprime (c*a) (a*d-c*b) →
    (a.natDegree : ℝ) ≤ 1/100*N → (c.natDegree : ℝ) ≤ 1/100*N →
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) (scale (𝕂 := 𝕂) N δ K)

theorem half_window {d e N : ℕ} (hd : (d:ℝ) ≤ 1/100*N) (he : (e:ℝ) ≤ 1/100*N) :
    19*((d:ℝ)+e)+6*min (d:ℝ) (e:ℝ) ≤ (1-1/2)*((N+d+e:ℕ):ℝ) := by
  push_cast
  linarith [min_le_left (d:ℝ) e, Nat.cast_nonneg (α:=ℝ) N,
    Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) e]

theorem ordered_decay : ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ Ordered (𝕂 := 𝕂) δ K := by
  have hη : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨k,l,n₁,_,hl,hScale⟩ := axisScale hη
  obtain ⟨n₂,hCost⟩ := mainCost (𝕂 := 𝕂) k l
  obtain ⟨n₃,hGrowth⟩ := poolGrowth (𝕂 := 𝕂) k l
  obtain ⟨n₄,hAxis⟩ := Window.choose_axis hη
  have hq := mainDen_pos k l
  let δ := (mainDen k l:ℝ)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let B := n₁+n₂+n₃+n₄+mainDen k l
  let K := (Fintype.card 𝕂 : ℝ)+(Fintype.card 𝕂 : ℝ)+(Fintype.card 𝕂 : ℝ)^(δ*(B:ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,K,hδ,hK,?_⟩
  intro N _ μ hμ a b c d ha hc hm hle hd hcop he hf ψ hψ
  let n := N+c.natDegree+a.natDegree
  have hlen : n-c.natDegree-a.natDegree = N := by unfold n; omega
  have hS : ∀ x, x ∈ monics (𝕂 := 𝕂) N ↔ Monic x ∧ x.natDegree = n-c.natDegree-a.natDegree := by
    rw [hlen]
    exact monics_spec N
  let A := b-a*X^N
  let D := d-c*X^N
  have eq : a*D-c*A = a*d-c*b := by unfold A D; ring
  have hbox (x : (Polynomial 𝕂)) (hx : x ∈ monics (𝕂 := 𝕂) N) :
      (a*x+A).Monic ∧ (a*x+A).natDegree = n-c.natDegree ∧
      (c*x+D).Monic ∧ (c*x+D).natDegree = n-a.natDegree := by
    have hu := center_mem.mpr ((monics_spec N x).mp hx)
    rw [show a*x+A = a*(x-X^N)+b by unfold A; ring,
      show c*x+D = c*(x-X^N)+d by unfold D; ring]
    obtain ⟨h₁,h₂⟩ := ha.value hu
    obtain ⟨h₃,h₄⟩ := hc.value hu
    exact ⟨h₁,by unfold n; omega,h₃,by unfold n; omega⟩
  have hw : ‖((Fintype.card 𝕂 : ℂ)^(n-c.natDegree-a.natDegree))⁻¹ *
      ∑ x ∈ monics (𝕂 := 𝕂) N, twist (n-c.natDegree-a.natDegree) μ a c A D ψ x‖ ≤
      K*(Fintype.card 𝕂 : ℝ)^(-(δ*(n:ℝ))) := by
    by_cases hn : B ≤ n
    · unfold B at hn
      obtain ⟨r,_,_,hrη,_,hw⟩ := hAxis n (by omega)
      have H := hw c.natDegree a.natDegree (half_window hf he)
      obtain ⟨hr₀,hrn,hk,hml,hL⟩ := hScale (by omega) H hrη
      obtain ⟨h₁,h₂⟩ := hCost n (by omega)
      obtain ⟨h₃,h₄⟩ := hGrowth n (by omega)
      have hpos : 1 ≤ n/mainDen k l := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hj := Dual.joint H hle hr₀ hrn hk hl hL h₃ h₄ hS rfl rfl hm hc.1 hd eq hbox
      have hp : IsCoprime (a*c) (a*d-c*b) := by rw [mul_comm]; exact hcop
      have hx := mainEstimate H hr₀ hS hμ hψ.1 hψ.2.1 hψ.2.2 rfl rfl
        eq hp hbox hk hl hml h₁ h₂ hpos hj
      refine (twist_of_axes hS hμ hψ.2.1 hψ.2.2 (by positivity) hx).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · refine (trivial_twist_bound (M := a) (L := c) (a := A) (b := D) hS hμ hψ.2.2).trans ?_
      have hnk : (n : ℝ) ≤ B := Nat.cast_le.mpr (le_of_not_ge hn)
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
      apply (one_le_div (by positivity)).mpr
      exact (Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
        (mul_le_mul_of_nonneg_left hnk hδ.le)).trans (le_add_of_nonneg_left (by positivity))
  unfold twist A D at hw
  rw [hlen,(monics_spec N).recenter,add_sub_cancel,add_sub_cancel] at hw
  apply (normalized_iff (𝕂 := 𝕂) N δ K _).mp
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  exact Real.rpow_le_rpow_of_exponent_le (card_one 𝕂).le
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold n; omega)) hδ.le))

end
end Chowla06

namespace Chowla06
open Polynomial

theorem Ordered.signed {δ K : ℝ} (H : Ordered (𝕂 := 𝕂) δ K)
    {N : ℕ} {μ : (Polynomial 𝕂) → ℤ} {a b c d : (Polynomial 𝕂)}
    (hN : 1 ≤ N) (hμ : Mob μ) (ha : Row N a b) (hc : Row N c d)
    (hle : a.natDegree ≤ c.natDegree)
    (hd : a*d-c*b ≠ 0) (hp : IsCoprime (c*a) (a*d-c*b))
    (he : (a.natDegree : ℝ) ≤ 1/100*N) (hf : (c.natDegree : ℝ) ≤ 1/100*N) :
    Bound (box (𝕂 := 𝕂) N) (pair μ a b c d) (scale (𝕂 := 𝕂) N δ K) := by
  let v := a.leadingCoeff⁻¹
  have hn : v ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha.1)
  have hu : IsUnit (C v) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  have hm : (C v * a).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha.1))
  have ht : (C v*a)*d- (C v*c)*b = C v*(a*d-c*b) := by ring
  apply Bound.rescale hn
  apply H N hN μ hμ (C v*a) b (C v*c) d (ha.scale_by hn) (hc.scale_by hn) hm
  · rwa [natDegree_C_mul hn,natDegree_C_mul hn]
  · rw [ht]; exact mul_ne_zero hu.ne_zero hd
  · rw [ht,mul_mul_mul_comm (C v) c (C v),isCoprime_mul_unit_left_left (hu.mul hu),
      isCoprime_mul_unit_left_right hu]
    exact hp
  · rwa [natDegree_C_mul hn]
  · rwa [natDegree_C_mul hn]

theorem Ordered.core {δ K : ℝ} (H : Ordered (𝕂 := 𝕂) δ K) : Core (𝕂 := 𝕂) (1/100) δ K := by
  intro N hN μ hμ a b c d ha hc _ _ _ hd hp he hf
  rcases le_total a.natDegree c.natDegree with h|h
  · exact H.signed hN hμ ha hc h hd hp he hf
  have eq : pair μ a b c d = pair μ c d a b := by
    funext x
    exact mul_comm _ _
  rw [eq]
  exact H.signed hN hμ hc ha h
    (by rw [← neg_sub]; exact neg_ne_zero.mpr hd)
    (by rw [← neg_sub,mul_comm a c]; exact hp.neg_right) hf he

theorem primitive_decay : PrimitiveDecay (𝕂 := 𝕂) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := ordered_decay (𝕂 := 𝕂)
  exact ⟨1/100,δ,K,by norm_num,hδ,hK,h.core⟩

theorem uniform_decay : UniformDecay (𝕂 := 𝕂) := primitive_to_uniform primitive_decay

end Chowla06

end PureThree
end
