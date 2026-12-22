import Mathlib
namespace SlideUnits
open Finset DirichletCharacter
open scoped ComplexConjugate
variable {t : ℕ} [NeZero t]

lemma reflected (χ : DirichletCharacter ℂ t) (x : (ZMod t)ˣ) :
    star (χ x) = χ ↑(x⁻¹) := by
  change conj (χ x) = _
  have hx : ‖χ x‖ = 1 := χ.unit_norm_eq_one x
  apply mul_left_cancel₀ (a:=χ x)
  · exact norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  rw [Complex.mul_conj,← Complex.sq_norm,hx,← map_mul,x.mul_inv,map_one]
  norm_num

lemma pl (v : (ZMod t)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ t, ‖∑ i : (ZMod t)ˣ, χ (i:ZMod t) * v i‖^2) =
      (t.totient:ℝ) * ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have e (j : (ZMod t)ˣ) :
      (∑ χ : DirichletCharacter ℂ t, χ i * v i * (conj (χ j) * conj (v j))) =
      v i * conj (v j) * (if j = i then (t.totient:ℂ) else 0) := by
    have a := sum_char_inv_mul_char_eq ℂ j.isUnit (i : ZMod t)
    simp only [ZMod.inv_coe_unit, Units.val_inj] at a
    rw [← a,mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [show conj (χ j) = χ ↑(j⁻¹) from reflected χ j]
    ring
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [e,if_pos rfl]; ring
  · intro j _ hji
    rw [e,if_neg hji,mul_zero]

end SlideUnits
namespace SlideUnits
open Finset DirichletCharacter
open scoped ComplexConjugate
variable {t : ℕ} [NeZero t]
abbrev Ch (t : ℕ) := DirichletCharacter ℂ t
abbrev U (t : ℕ) := (ZMod t)ˣ

lemma dual (v : Ch t → ℂ) :
    (∑ x : ZMod t, ‖∑ χ : Ch t, star (χ x) * v χ‖^2) =
      (t.totient:ℝ) * ∑ χ, ‖v χ‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,starRingEnd_apply,star_star]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have e (j : Ch t) :
      (∑ x : ZMod t, star (i x) * v i * (j x * star (v j))) =
      v i * star (v j) * (if i = j then (t.totient:ℂ) else 0) := by
    have a : (∑ x, (star i * j) x) = if i = j then (t.totient:ℂ) else 0 := by
      rw [MulChar.star_eq_inv]
      split
      next h =>
        subst j
        rw [inv_mul_cancel,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
      next h =>
        exact MulChar.sum_eq_zero_of_ne_one (fun q => h (inv_mul_eq_one.mp q))
    rw [← a,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [MulChar.mul_apply,MulChar.star_apply]
    ring
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [e,if_pos rfl]; ring
  · intro j _ hji
    rw [e,if_neg hji.symm,mul_zero]
end SlideUnits

namespace SlideUnits
open Finset DirichletCharacter
open scoped ComplexConjugate
variable {t : ℕ} [NeZero t]

noncomputable def Z (F : ℕ → Ch t → ℂ) (r : U t → ℂ) (x : ZMod t) (i : ℕ) :=
  ∑ χ : Ch t, star (χ x) * (F i χ * ∑ u : U t, χ u * r u)
lemma energy (I : Finset ℕ) (F : ℕ → Ch t → ℂ) (r : U t → ℂ)
    (A : ℝ) (h : ∀ χ, (∑ i ∈ I, ‖F i χ‖^2) ≤ A) :
    (∑ x, ∑ i ∈ I, ‖Z F r x i‖^2) ≤ (t.totient:ℝ)^2 * A * ∑ u, ‖r u‖^2 := by
  rw [sum_comm]
  unfold Z
  simp_rw [dual]
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (t.totient:ℝ) * ∑ χ : Ch t, A * ‖∑ u : U t, χ u * r u‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun χ _ => ?_
      simp_rw [norm_mul,mul_pow]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h χ) (by positivity)
    _ = _ := by rw [← mul_sum,pl];ring
end SlideUnits

open Finset SlideUnits in
theorem Conjectures.Goldbach.RoughBilinearEnergyOfJacobiCharacterKernels : (by
  classical
  exact
    ∀ (t : ℕ) [NeZero t] (a : ZMod t) (I : Finset ℕ)
      (F H : ℕ → DirichletCharacter ℂ t → ℂ) (A B : ℝ)
      (r s : (ZMod t)ˣ → ℂ),
    0 ≤ A → 0 ≤ B →
    (∀ χ, (∑ i ∈ I, ‖F i χ‖^2) ≤ A) →
    (∀ ψ, (∑ i ∈ I, ‖H i ψ‖^2) ≤ B) →
    let J := fun χ ψ : DirichletCharacter ℂ t =>
      ∑ x : ZMod t, star (χ x * ψ (a-x))
    let K := fun u v : (ZMod t)ˣ =>
      ∑ χ : DirichletCharacter ℂ t, ∑ ψ : DirichletCharacter ℂ t,
        J χ ψ * χ (u : ZMod t) * ψ (v : ZMod t) * ∑ i ∈ I, F i χ * H i ψ
    ‖∑ u, ∑ v, r u * K u v * s v‖^2 ≤
      (t.totient : ℝ)^4 * A * B * (∑ u, ‖r u‖^2) * ∑ v, ‖s v‖^2) := by
  intro t _ a I F H A B r s ha hb hf hh J K
  have eq : (∑ u, ∑ v, r u * K u v * s v) =
      ∑ x : ZMod t, ∑ i ∈ I, Z F r x i * Z H s (a-x) i := by
    simp only [K,J,Z,star_mul',sum_mul,mul_sum]
    simp only [sum_comm (s:= (univ : Finset (Ch t))) (t:= (univ : Finset (ZMod t))),
      sum_comm (s:= (univ : Finset (U t))) (t:= (univ : Finset (ZMod t))),
      sum_comm (s:= (univ : Finset (Ch t))) (t:=I),
      sum_comm (s:= (univ : Finset (U t))) (t:=I),
      sum_comm (s:= (univ : Finset (U t))) (t:=(univ : Finset (Ch t)))]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    refine sum_congr rfl fun _ _ => ?_
    ring
  let D := (univ : Finset (ZMod t)) ×ˢ I
  let f (p : ZMod t × ℕ) := Z F r p.1 p.2
  let g (p : ZMod t × ℕ) := Z H s (a-p.1) p.2
  have l : (∑ p ∈ D, ‖f p‖^2) ≤ (t.totient:ℝ)^2 * A * ∑ u, ‖r u‖^2 := by
    unfold D
    rw [sum_product]
    exact energy I F r A hf
  have w : (∑ p ∈ D, ‖g p‖^2) ≤ (t.totient:ℝ)^2 * B * ∑ v, ‖s v‖^2 := by
    unfold D
    rw [sum_product]
    exact (Equiv.sum_comp (Equiv.subLeft a) (fun x => ∑ i ∈ I, ‖Z H s x i‖^2)).trans_le
      (energy I H s B hh)
  have e : (∑ u, ∑ v, r u * K u v * s v) = ∑ p ∈ D, f p * g p := by
    unfold D
    rw [eq,sum_product]
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq D (fun p => ‖f p‖) (fun p => ‖g p‖)).trans ?_
  exact (mul_le_mul l w (by positivity) (by positivity)).trans_eq (by ring)
