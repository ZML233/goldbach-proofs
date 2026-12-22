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

lemma conjSum (J : Finset ℤ) (a : ℤ → (ZMod t)ˣ) (f : ℤ → ℂ) (R : ℕ)
    (h : ∀ u, (J.filter fun j => a j = u).card ≤ R) :
    (∑ χ : DirichletCharacter ℂ t, ‖∑ j ∈ J, star (χ (a j)) * f j‖^2) ≤
      t.totient * (R:ℝ) * ∑ j ∈ J, ‖f j‖^2 := by
  let v (u : (ZMod t)ˣ) := ∑ j ∈ J with a j = u⁻¹, f j
  have e (χ : DirichletCharacter ℂ t) :
      (∑ j ∈ J, star (χ (a j)) * f j) = ∑ u : (ZMod t)ˣ, χ u * v u := by
    rw [← sum_fiberwise J a]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun u => ?_
    simp only [Equiv.inv_apply,v,inv_inv,mul_sum]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2,reflected]
  simp_rw [e]
  rw [pl,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_fiberwise J a, mul_sum]
  refine le_of_eq_of_le (Equiv.sum_comp (Equiv.inv ((ZMod t)ˣ)) (fun u => ‖v u‖^2)).symm ?_
  refine sum_le_sum fun u _ => ?_
  simp only [v,Equiv.inv_apply,inv_inv]
  let s := J.filter fun j => a j = u
  have a1 : (∑ j ∈ s, ‖f j‖)^2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => ‖f j‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans (a1.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h u) (by positivity)

lemma rotate (b : (ZMod t)ˣ → ℂ) (χ : DirichletCharacter ℂ t) (a : (ZMod t)ˣ) :
    (∑ v : (ZMod t)ˣ, χ v * (b (v*a) - (∑ x, b x) / (t.totient:ℂ))) =
    if χ = 1 then 0 else (∑ v : (ZMod t)ˣ, χ v * b v) * star (χ a) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  split
  next h =>
    subst χ
    simp only [MulChar.one_apply (Units.isUnit _), one_mul,sum_const,card_univ,nsmul_eq_mul,
      ZMod.card_units_eq_totient]
    have pos := Nat.totient_pos.mpr (NeZero.pos t)
    have eq : (∑ v, b (v*a)) = ∑ v, b v := Equiv.sum_comp (Equiv.mulRight a) b
    rw [mul_one,mul_div_cancel₀ _ (by exact_mod_cast pos.ne'),eq,sub_self]
  next h =>
    have z : (∑ v : (ZMod t)ˣ, χ v) = 0 := by
      refine (Fintype.sum_of_injective Units.val Units.val_injective _ χ ?_ (fun _ => rfl)).trans
        (MulChar.sum_eq_zero_of_ne_one h)
      exact fun x hx => χ.map_nonunit fun h => hx h
    rw [z,zero_mul,sub_zero,reflected,sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun v => ?_
    change χ v * b (v*a) = χ ↑(v*a) * b (v*a) * χ ↑(a⁻¹)
    rw [Units.val_mul,map_mul]
    have l : χ a * χ ↑(a⁻¹) = 1 := by rw [← map_mul,a.mul_inv,map_one]
    linear_combination -(χ v * b (v*a)) * l

end SlideUnits

open SlideUnits Finset in
theorem Conjectures.Goldbach.RoughSlidingReflectionEnergyForMultiplicativeCharacters : (by
  classical
  exact
    ∀ (t : ℕ) [NeZero t] (I : Finset ℕ) (J : ℕ → Finset ℤ)
      (a : ℕ → ℤ → (ZMod t)ˣ) (f : ℕ → ℤ → ℂ) (b : ℕ → (ZMod t)ˣ → ℂ)
      (R : ℕ) (B : ℝ),
    0 ≤ B →
    (∀ i ∈ I, ∀ u, ((J i).filter fun j => a i j = u).card ≤ R) →
    let H := fun (i : ℕ) (χ : DirichletCharacter ℂ t) =>
      ∑ x : (ZMod t)ˣ, χ (x : ZMod t) * b i x
    (∀ χ : DirichletCharacter ℂ t, χ ≠ 1 → (∑ i ∈ I, ‖H i χ‖^2) ≤ B) →
    let E := ∑ v : (ZMod t)ˣ,
      ‖∑ i ∈ I, ∑ j ∈ J i, f i j *
        (b i (v * a i j) - H i 1 / (t.totient : ℂ))‖^2
    (t.totient : ℝ) * E =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ t)).erase 1,
        ‖∑ i ∈ I, H i χ * ∑ j ∈ J i,
           star (χ (a i j : ZMod t)) * f i j‖^2) ∧
    E ≤ (R:ℝ) * B * ∑ i ∈ I, ∑ j ∈ J i, ‖f i j‖^2) := by
  intro t _ I J a f b R B hb mult H cap E
  let G (i : ℕ) (χ : DirichletCharacter ℂ t) := ∑ j ∈ J i, star (χ (a i j)) * f i j
  let v (u : (ZMod t)ˣ) := ∑ i ∈ I, ∑ j ∈ J i,
    f i j * (b i (u * a i j) - H i 1 / (t.totient : ℂ))
  have freq (χ : DirichletCharacter ℂ t) :
      (∑ u : (ZMod t)ˣ, χ u * v u) = if χ = 1 then 0 else ∑ i ∈ I, H i χ * G i χ := by
    have pr (i) : H i 1 = ∑ u, b i u := by
      simp only [H, MulChar.one_apply (Units.isUnit _),one_mul]
    have cell (i : ℕ) (j : ℤ) :
        (∑ u : (ZMod t)ˣ, χ u * (f i j * (b i (u * a i j) - H i 1 / (t.totient : ℂ)))) =
        if χ = 1 then 0 else H i χ * (star (χ (a i j)) * f i j) := by
      rw [pr]
      simp_rw [mul_left_comm (χ _) (f i j)]
      rw [← mul_sum,rotate]
      change f i j * (if χ = 1 then 0 else H i χ * star (χ (a i j))) = _
      split <;> ring
    unfold v G
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := J _),cell]
    split <;> simp_all only [if_true, if_false, sum_const_zero,not_false_eq_true]
  have eq : (t.totient:ℝ)*E = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ t)).erase 1,
      ‖∑ i ∈ I, H i χ * G i χ‖^2 := by
    change (t.totient:ℝ)*(∑ u, ‖v u‖^2) = _
    rw [← pl, ← add_sum_erase _ _ (mem_univ 1),freq,if_pos rfl,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact sum_congr rfl fun χ h => by rw [freq, if_neg (mem_erase.mp h).1]
  refine ⟨eq,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos t))
  rw [eq]
  calc
    _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ t)).erase 1,
        B * ∑ i ∈ I, ‖G i χ‖^2 := by
      refine sum_le_sum fun χ h => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [norm_mul]
      exact (sum_mul_sq_le_sq_mul_sq I (fun i => ‖H i χ‖) (fun i => ‖G i χ‖)).trans
        (mul_le_mul_of_nonneg_right (cap χ (mem_erase.mp h).1) (by positivity))
    _ ≤ ∑ χ : DirichletCharacter ℂ t, B * ∑ i ∈ I, ‖G i χ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ _ _ => by positivity
    _ ≤ B * ∑ i ∈ I, (t.totient:ℝ)*R * ∑ j ∈ J i, ‖f i j‖^2 := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun i hi => conjSum (J i) (a i) (f i) R (mult i hi)) hb
    _ = _ := by rw [← mul_sum]; ring
