import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- The correlation argument below reuses our Hpz82mGram proof. -/
open Finset
noncomputable section
namespace HpzPaleyDeficit
variable {p : ℕ} [Fact p.Prime]
def C (x : ZMod p) : ℝ := (quadraticChar (ZMod p) x : ℤ)
def D (x a : ZMod p) : ℝ := if x=a then 1 else 0
def B (x a : ZMod p) : ℝ := if x-a ∈ (univ : Finset (ZMod p)).image (fun i => i^2) then 1 else 0

theorem zeroC (hp : p % 4 = 3) : (∑ x : ZMod p, C x) = 0 := by
  unfold C
  rw [← Int.cast_sum,quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega),Int.cast_zero]

theorem shift (hp : p % 4 = 3) (a : ZMod p) : (∑ x, C (x-a)) = 0 :=
  (Equiv.sum_comp (Equiv.subRight a) C).trans (zeroC hp)

theorem negC (hp : p % 4 = 3) (x : ZMod p) : C (-x) = - C x := by
  have minus : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp
  unfold C
  rw [← neg_one_mul x,map_mul,minus]
  simp

theorem indicator (x a : ZMod p) : 2 * B x a = 1 + C (x-a) + D x a := by
  have eq : x-a ∈ (univ : Finset (ZMod p)).image (fun i => i^2) ↔ IsSquare (x-a) := by
    simp [isSquare_iff_exists_sq,eq_comm]
  by_cases h : x=a
  · subst x
    simp [B,C,D]
    norm_num
  unfold B D C
  rw [ite_eq_right h]
  by_cases sq : IsSquare (x-a)
  · rw [ite_eq_left (eq.mpr sq),(quadraticChar_one_iff_isSquare (sub_ne_zero.mpr h)).mpr sq]
    norm_num
  · rw [ite_eq_right (mt eq.mp sq),quadraticChar_neg_one_iff_not_isSquare.mpr sq]
    norm_num

theorem corr (hp : p % 4 = 3) (a b : ZMod p) :
    (∑ x, C (x-a)*C (x-b)) = (p:ℝ)*D a b-1 := by
  by_cases ab : a=b
  · subst b
    have one (x : ZMod p) : C (x-a)*C (x-a) = 1-D x a := by
      by_cases e : x=a
      · simp [C,D,e]
      rw [← sq,D,ite_eq_right e,sub_zero,C,← Int.cast_pow,quadraticChar_sq_one (sub_ne_zero.mpr e),Int.cast_one]
    simp_rw [one]
    rw [sum_sub_distrib]
    simp [D,ZMod.card]
  have ne : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ab)
  let f := (((Equiv.subRight b).trans (Equiv.inv (ZMod p))).trans
    (Equiv.mulLeft₀ (b-a) ne)).trans (Equiv.addLeft 1)
  have eq (x : ZMod p) : C (x-a)*C (x-b) = C (f x) - D x b := by
    change _ = C (1+(b-a)*(x-b)⁻¹) - D x b
    by_cases xb : x=b
    · simp [xb,C,D]
    have hx := sub_ne_zero.mpr xb
    rw [D,ite_eq_right xb,sub_zero,C,C,C,← Int.cast_mul,← map_mul]
    have iden : (x-a)*(x-b) = (1+(b-a)*(x-b)⁻¹)*(x-b)^2 := by field_simp; ring
    rw [iden,map_mul,quadraticChar_sq_one' hx,mul_one]
  simp_rw [eq]
  rw [sum_sub_distrib,Equiv.sum_comp f C,zeroC hp]
  simp [D,ab]

theorem overlap (h : ℕ) (hh : 4*h=p+1) (a b : ZMod p) :
    (∑ x, B x a * B x b) = (h:ℝ)*(1+D a b) := by
  have hp : p % 4 = 3 := by omega
  have H : 4*(h:ℝ) = p+1 := by exact_mod_cast hh
  have H1 (x : ZMod p) : 4*(B x a * B x b) =
      1+C (x-a)+C (x-b)+D x a+D x b+C (x-a)*C (x-b)+
      D x a*C (x-b)+D x b*C (x-a)+D x a*D x b := by
    rw [show 4*(B x a * B x b) = (2*B x a)*(2*B x b) by ring,indicator,indicator]
    ring
  have H2 (u v : ZMod p) : (∑ x, D x u * C (x-v)) = C (u-v) := by simp [D,ite_mul]
  have H3 : (∑ x, D x a * D x b) = D a b := by
    unfold D; simp [eq_comm]
  have H4 (u : ZMod p) : (∑ x, D x u) = 1 := by simp [D]
  have H5 : C (b-a) = -C (a-b) := by rw [← negC hp,neg_sub]
  have s := sum_congr (s₁:=(univ : Finset (ZMod p))) rfl (fun x _ => H1 x)
  simp only [sum_add_distrib,← mul_sum,shift hp,H4,H2,H3,corr hp,H5,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul] at s
  linarith [congrArg (fun r : ℝ => r * D a b) H]

theorem evalSum (h : ℕ) (hh : 4*h=p+1) (w : ZMod p → ℝ) :
    (∑ x, (∑ a, B x a * w a)^2) =
      (h:ℝ) * ((∑ a, w a^2) + (∑ a, w a)^2) := by
  have row (x : ZMod p) : (∑ a, B x a * w a)^2 =
      ∑ a, ∑ b, B x a * B x b * (w a*w b) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [row]
  rw [sum_comm]
  have rwrow (a : ZMod p) :
      (∑ x, ∑ b, B x a * B x b * (w a*w b)) =
      h * (w a^2 + w a * ∑ b, w b) := by
    rw [sum_comm]
    simp_rw [← sum_mul,overlap h hh, mul_assoc,add_mul,one_mul]
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    simp [D,ite_mul,sq,add_comm]
  simp_rw [rwrow]
  rw [← mul_sum,sum_add_distrib,← sum_mul,sq (∑ a, w a)]
end HpzPaleyDeficit
end

namespace HpzCover
theorem atPoint (r l : ℕ) (bound : l ≤ 2*r) :
    (l:ℝ)^2+2*(r:ℝ)^2 ≤ 3*(r:ℝ)*l+2*r*((r-l:ℕ):ℝ) ∧
    ((l:ℝ)^2+2*(r:ℝ)^2 = 3*(r:ℝ)*l+2*r*((r-l:ℕ):ℝ) ↔
      l=0 ∨ l=r ∨ l=2*r) := by
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg _
  by_cases a : l ≤ r
  · rw [Nat.cast_sub a]
    have t : (l:ℝ) ≤ r := by exact_mod_cast a
    refine ⟨by nlinarith,?_,?_⟩
    · intro eq
      by_contra! bad
      have t1 : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
      have t2 : (l:ℝ) < r := by exact_mod_cast (by omega : l < r)
      nlinarith [mul_pos t1 (sub_pos.mpr t2)]
    · rintro (rfl|rfl|hh)
      · simp; ring
      · ring
      · have : l = r := by omega
        rw [this];ring
  · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ l), Nat.cast_zero]
    have t : (r:ℝ) < l := by exact_mod_cast (by omega : r < l)
    have u : (l:ℝ) ≤ 2*r := by exact_mod_cast bound
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr t.le) (sub_nonneg.mpr u)],?_,?_⟩
    · intro eq
      by_contra! bad
      have w : (l:ℝ) < 2*r := by exact_mod_cast (by omega : l < 2*r)
      nlinarith [mul_pos (sub_pos.mpr t) (sub_pos.mpr w)]
    · intro he
      have : l = 2*r := by omega
      rw [this];push_cast;ring

open HpzPaleyDeficit
variable {p : ℕ} [Fact p.Prime]
theorem total (h : ℕ) (hh : 4*h=p+1) (A : Finset (ZMod p)) :
    (∑ x : ZMod p, ∑ a ∈ A, B x a) = (A.card:ℝ)*(2*h) := by
  rw [sum_comm]
  have eq (a : ZMod p) : (∑ x, B x a) = 2*(h:ℝ) := by
    have e := overlap h hh a a
    have one (x : ZMod p) : B x a * B x a = B x a := by unfold B; split <;> simp
    simp only [one,D,↓reduceIte] at e
    rw [e];ring
  simp [eq]

theorem moment (h : ℕ) (hh : 4*h=p+1) (A : Finset (ZMod p)) :
    (∑ x : ZMod p, (∑ a ∈ A, B x a)^2) = (h:ℝ)*(A.card+(A.card:ℝ)^2) := by
  have eq := evalSum h hh (fun a => if a ∈ A then 1 else 0)
  have z (a : ZMod p) : (if a ∈ A then (1:ℝ) else 0)^2 = if a ∈ A then 1 else 0 := by
    split <;> simp
  simp only [z,mul_ite,mul_one,mul_zero,← sum_filter] at eq
  simpa using eq

theorem lower (h r : ℕ) (hh : 4*h=p+1) (hr : 0 < r) (rh : r < h)
    (L : ZMod p → ℕ) (le : ∀ x, L x ≤ 2*r)
    (u : (∑ x, (L x:ℝ)) = (2*r:ℝ)*(2*h))
    (v : (∑ x, (L x:ℝ)^2) = (h:ℝ)*(2*r+(2*r:ℝ)^2)) :
    let d := ∑ x, (r - L x)
    h-r ≤ d ∧ (d = h-r ↔ ∀ x, L x = 0 ∨ L x = r ∨ L x = 2*r) := by
  intro d
  have pt := fun x (_ : x ∈ (univ : Finset (ZMod p))) => (atPoint r (L x) (le x)).1
  have bound := sum_le_sum pt
  have iff := sum_eq_sum_iff_of_le pt
  have cd : (∑ x, ((r-L x:ℕ):ℝ)) = (d:ℝ) := by simp [d]
  have H : 4*(h:ℝ) = p+1 := by exact_mod_cast hh
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have term : (∑ _x : ZMod p, 2*(r:ℝ)^2) = p*(2*(r:ℝ)^2) := by simp [ZMod.card]
  rw [sum_add_distrib, sum_add_distrib, v,term,← mul_sum,← mul_sum,u,cd] at bound iff
  have algebra : (h:ℝ)*(2*r+(2*r:ℝ)^2)+p*(2*(r:ℝ)^2) =
      3*(r:ℝ)*(2*r*(2*h)) + 2*r*(h-r:ℝ) := by
    rw [show (p:ℝ)=4*h-1 by linarith];ring
  rw [algebra] at bound iff
  have bridge : ((h-r:ℕ):ℝ) = h-r := Nat.cast_sub rh.le
  have b1 : ((h-r:ℕ):ℝ) ≤ d := by
    rw [bridge]
    by_contra! bad
    nlinarith [mul_pos rp (sub_pos.mpr bad)]
  refine ⟨by exact_mod_cast b1,?_,?_⟩
  · intro eq x
    apply (atPoint r (L x) (le x)).2.mp
    apply iff.mp _ x (mem_univ _)
    rw [eq,bridge]
  · intro ht
    have e := iff.mpr fun x _ => (atPoint r (L x) (le x)).2.mpr (ht x)
    have b2 : (d:ℝ) ≤ ((h-r:ℕ):ℝ) := by
      rw [bridge]
      by_contra! bad
      nlinarith [mul_pos rp (sub_pos.mpr bad)]
    exact_mod_cast le_antisymm b2 b1
end HpzCover

theorem Conjectures.Goldbach.Hpz82mDeficit : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ), 4*h = p+1 → 0 < r → r < h →
      let Q := (Finset.univ : Finset (ZMod p)).image fun x => x^2
      ∀ A : Finset (ZMod p), A.card = 2*r →
        let L := fun x : ZMod p => (A.filter fun a => x-a ∈ Q).card
        let D := ∑ x : ZMod p, (r - L x)
        h-r ≤ D ∧ (D = h-r ↔ ∀ x, L x = 0 ∨ L x = r ∨ L x = 2*r)) := by
  classical
  intro p inst h r hh hr rh Q A ha L D
  have eq (x : ZMod p) : (L x:ℝ) = ∑ a ∈ A, HpzPaleyDeficit.B x a := by
    unfold HpzPaleyDeficit.B
    rw [sum_boole]
  apply HpzCover.lower h r hh hr rh L
  · intro x
    exact (Finset.card_filter_le _ _).trans ha.le
  · simp_rw [eq]
    rw [HpzCover.total h hh,ha];push_cast;rfl
  · simp_rw [eq]
    rw [HpzCover.moment h hh,ha];push_cast;rfl
