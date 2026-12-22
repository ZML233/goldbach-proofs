import Mathlib
open Finset ComplexConjugate
namespace PrimeDil
variable {t : ℕ} [Fact t.Prime] (b : ZMod t → ℂ)
lemma gram (hb : b 0 = 0) (hs : ∑ c, b c = 0) (y z : ZMod t) :
    (∑ a, ∑ x, b (x/(y-a)) * conj (b (x/(z-a)))) =
      (if y=z then (t:ℂ) * ∑ c, (‖b c‖:ℂ)^2 else 0) - ∑ c, (‖b c‖:ℂ)^2 := by
  have step (a : ZMod t) : (∑ x, b (x/(y-a)) * conj (b (x/(z-a)))) =
      ∑ c, b c * conj (b (c*(y-a)/(z-a))) := by
    by_cases e : y-a = 0
    · simp [e,hb]
    rw [← Equiv.sum_comp (Equiv.mulRight₀ _ e) (fun x => b (x/(y-a)) * conj (b (x/(z-a))))]
    simp [e]
  simp_rw [step]
  rw [sum_comm]
  have col (c : ZMod t) : (∑ a, b c * conj (b (c*(y-a)/(z-a)))) =
      (if y=z then (t:ℂ) * (‖b c‖:ℂ)^2 else 0) - (‖b c‖:ℂ)^2 := by
    by_cases eq : y=z
    · subst z
      have h (a : ZMod t) : b c * conj (b (c*(y-a)/(y-a))) =
          (‖b c‖:ℂ)^2 - if a=y then (‖b c‖:ℂ)^2 else 0 := by
        by_cases f : a=y
        · simp [f,hb]
        · simp [f,sub_ne_zero.mpr (Ne.symm f),Complex.mul_conj']
      simp_rw [h]
      simp [sum_sub_distrib,nsmul_eq_mul,ZMod.card]
    rw [if_neg eq]
    by_cases ec : c=0
    · simp [ec,hb]
    have ne := mul_ne_zero ec (sub_ne_zero.mpr eq)
    let e := ((Equiv.subLeft z).trans (Equiv.divLeft₀ _ ne)).trans (Equiv.addLeft c)
    have h (a : ZMod t) : b (c*(y-a)/(z-a)) =
        b (e a) - if a=z then b c else 0 := by
      by_cases f : a=z
      · simp [f,e,hb]
      · simp only [if_neg f,sub_zero,e,Equiv.trans_apply,Equiv.subLeft_apply,
          Equiv.divLeft₀_apply]
        congr 1
        change _ = c + c*(y-z)/(z-a)
        field_simp [sub_ne_zero.mpr (Ne.symm f)]
        <;> ring
    rw [← mul_sum,← map_sum]
    simp_rw [h]
    simp [sum_sub_distrib,e.sum_comp b,hs,Complex.mul_conj']
  simp_rw [col]
  by_cases eq : y=z <;> simp [eq,sum_sub_distrib,mul_sum]
end PrimeDil

open Finset ComplexConjugate
namespace PrimeDil
variable {t : ℕ} [Fact t.Prime] (b : ZMod t → ℂ)
lemma normSum (v : ZMod t → ℂ) :
    ((‖∑ i, v i‖:ℂ)^2) = ∑ i, ∑ j, v i * conj (v j) := by
  rw [← Complex.mul_conj',map_sum,sum_mul]
  simp_rw [mul_sum]

lemma frame (hb : b 0 = 0) (hs : ∑ c, b c = 0) (v : ZMod t → ℂ) :
    (∑ a : ZMod t, ∑ x : ZMod t, ‖∑ y : ZMod t, b (x/(y-a)) * v y‖^2) =
      (∑ c, ‖b c‖^2) * ((t:ℝ) * (∑ y, ‖v y‖^2) - ‖∑ y, v y‖^2) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [normSum,map_mul]
  let B := ∑ c, (‖b c‖:ℂ)^2
  have h (y z : ZMod t) :
      (∑ a, ∑ x, b (x/(y-a)) * v y * (conj (b (x/(z-a))) * conj (v z))) =
      B * ((if z=y then (t:ℂ) * (‖v y‖:ℂ)^2 else 0) - v y * conj (v z)) := by
    simp_rw [mul_mul_mul_comm (b _) (v y) (conj (b _)) (conj (v z))]
    simp_rw [← sum_mul]
    rw [gram b hb hs]
    by_cases f : y=z
    · subst z; simp [B,Complex.mul_conj'];ring
    · simp [f,Ne.symm f,B]
  have sw (g : ZMod t → ZMod t → ZMod t → ZMod t → ℂ) :
      (∑ a, ∑ x, ∑ y, ∑ z, g a x y z) = ∑ y, ∑ z, ∑ a, ∑ x, g a x y z := by
    simp_rw [← Fintype.sum_prod_type' (fun a x => ∑ y, ∑ z, g a x y z)]
    simp_rw [← Fintype.sum_prod_type' (fun y z => ∑ a, ∑ x, g a x y z)]
    simp_rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.prodComm (ZMod t × ZMod t) (ZMod t × ZMod t)) (fun x => g x.1.1 x.1.2 x.2.1 x.2.2)).symm
  rw [sw]
  simp_rw [h]
  simp [sum_sub_distrib,← mul_sum,B]
end PrimeDil

open Finset ComplexConjugate
namespace PrimeDil
variable {t : ℕ} [Fact t.Prime] (b : ZMod t → ℂ)
lemma dual (hb : b 0 = 0) (hs : ∑ c, b c = 0) (I : Finset ℕ)
    (s : ℕ → ZMod t) (f : ℕ → ZMod t → ℂ) (v : ZMod t → ℂ) :
    (∑ y, (∑ i ∈ I, ∑ c, b c * f i (c*(y-s i))) * v y) =
      ∑ i ∈ I, ∑ x, f i x * (∑ y, b (x/(y-s i)) * v y) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x y => f i x * (b (x/(y-s i)) * v y))]
  apply sum_congr rfl
  intro y _
  by_cases e : y-s i = 0
  · simp [e,← sum_mul,hs,hb]
  rw [← Equiv.sum_comp (Equiv.mulRight₀ _ e) (fun x => f i x * (b (x/(y-s i)) * v y))]
  refine sum_congr rfl fun c _ => ?_
  simp [e]
  ring
lemma multi (I : Finset ℕ) (s : ℕ → ZMod t) (R : ℕ)
    (h : ∀ z, (I.filter fun i => s i = z).card ≤ R)
    (G : ZMod t → ℝ) (nn : ∀ z, 0 ≤ G z) :
    ∑ i ∈ I, G (s i) ≤ R * ∑ z, G z := by
  calc
    _ = ∑ z, ∑ _i ∈ I.filter (fun i => s i = z), G z := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h z) (nn z)
lemma cs {α : Type} (S : Finset α) (g f : α → ℂ) :
    ‖∑ i ∈ S, f i * g i‖^2 ≤ (∑ i ∈ S, ‖f i‖^2) * ∑ i ∈ S, ‖g i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S _ _
end PrimeDil

open PrimeDil Finset ComplexConjugate
theorem Conjectures.Goldbach.RoughPrimeFieldDilationsAtRepeatedShiftCenters : (by
  classical
  exact
    ∀ (t : ℕ) [Fact t.Prime] (b : ZMod t → ℂ)
      (I : Finset ℕ) (s : ℕ → ZMod t) (R : ℕ) (f : ℕ → ZMod t → ℂ),
    b 0 = 0 → (∑ c, b c) = 0 →
    (∀ z : ZMod t, (I.filter fun i => s i = z).card ≤ R) →
    let B := ∑ c, ‖b c‖^2
    (∀ v : ZMod t → ℂ,
      (∑ a : ZMod t, ∑ x : ZMod t, ‖∑ y : ZMod t, b (x/(y-a)) * v y‖^2) =
        B * ((t:ℝ) * (∑ y, ‖v y‖^2) - ‖∑ y, v y‖^2)) ∧
    (∑ y : ZMod t, ‖∑ i ∈ I, ∑ c : ZMod t, b c * f i (c*(y-s i))‖^2) ≤
      (t:ℝ) * R * B * ∑ i ∈ I, ∑ x : ZMod t, ‖f i x‖^2) := by
  intro t inst b I s R f hb hs hR B
  refine ⟨frame b hb hs,?_⟩
  let u := fun y => ∑ i ∈ I, ∑ c, b c * f i (c*(y-s i))
  let v := fun y => conj (u y)
  let G := fun a x : ZMod t => ∑ y, b (x/(y-a)) * v y
  let M := ∑ y, ‖u y‖^2
  let N := ∑ i ∈ I, ∑ x, ‖f i x‖^2
  have hM : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hm : M = ‖∑ i ∈ I, ∑ x, f i x * G (s i) x‖ := by
    unfold G
    rw [← dual b hb hs I s f v]
    change M = ‖∑ y, u y * conj (u y)‖
    simp_rw [Complex.mul_conj']
    have p : (M:ℂ) = ∑ y, (‖u y‖:ℂ)^2 := by simp [M]
    rw [← p,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  have h := cs (I ×ˢ (univ : Finset (ZMod t))) (fun p => G (s p.1) p.2) (fun p => f p.1 p.2)
  simp only [sum_product,← hm] at h
  have w := multi I s R hR (fun a => ∑ x, ‖G a x‖^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  have z : ∑ a, ∑ x, ‖G a x‖^2 ≤ B * (t * M) := by
    unfold G
    rw [frame b hb hs]
    apply mul_le_mul_of_nonneg_left _ hB
    exact (sub_le_self _ (sq_nonneg _)).trans (by simp [v,M])
  have eq : M^2 ≤ ((t:ℝ)*R*B*N)*M := by
    refine h.trans ((mul_le_mul_of_nonneg_left (w.trans
      (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg R))) hN).trans ?_)
    exact le_of_eq (by ring)
  change M ≤ (t:ℝ)*R*B*N
  rcases hM.eq_or_lt with he|he
  · rw [← he]; positivity
  rw [pow_two] at eq
  exact le_of_mul_le_mul_right eq he
