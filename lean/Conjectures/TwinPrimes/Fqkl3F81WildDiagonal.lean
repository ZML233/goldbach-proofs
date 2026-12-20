import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

open Finset
namespace FqklLocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def K (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∑ x : Fˣ, ψ ((x:F) + a/(x:F))

private theorem units_sum (g : F → ℂ) :
    (∑ x : Fˣ, g (x:F)) = (∑ x : F, g x) - g 0 := by
  have h : (∑ x : Fˣ, g (x:F)) = ∑ x ∈ univ.erase (0:F), g x := by
    refine sum_bij (fun x _ => (x:F)) (fun x _ => mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩)
      (fun _ _ _ _ he => Units.ext he) ?_ (fun _ _ => rfl)
    intro y hy
    exact ⟨Units.mk0 y (mem_erase.mp hy).1, mem_univ _, rfl⟩
  rw [h, eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ _)

theorem K_zero {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) : K ψ 0 = -1 := by
  have ho : (∑ x : F, ψ x) = 0 := by
    simpa using AddChar.sum_mulShift (1:F) hψ
  simp only [K,zero_div,add_zero, units_sum (fun x => ψ x), ho,
    AddChar.map_zero_eq_one, zero_sub]

theorem sum_linear {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (u v : F) :
    (∑ a : F, ψ (u + a * v)) = if v = 0 then (Fintype.card F : ℂ) * ψ u else 0 := by
  simp only [AddChar.map_add_eq_mul, ← mul_sum, AddChar.sum_mulShift _ hψ]
  split <;> simp [mul_comm]

theorem firstAll {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {c : F} (hc : c ≠ 0) :
    (∑ a : F, K ψ (a*c)) = 0 := by
  unfold K
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp only [mul_div_assoc,sum_linear hψ, ite_eq_right (div_ne_zero hc x.ne_zero)]

private theorem product_K (ψ : AddChar F ℂ) (a c d : F) :
    K ψ (a*c) * K ψ (a*d) =
      ∑ r : Fˣ, ∑ x : Fˣ, ψ ((x:F)*(1+(r:F)) + a*((c+d/(r:F))/(x:F))) := by
  rw [K, K, sum_mul_sum, sum_comm (s:=univ) (t:=univ)
    (f:=fun (r x : Fˣ) => ψ ((x:F)*(1+(r:F)) + a*((c+d/(r:F))/(x:F))))]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun r => ?_
  change _ = ψ ((x:F)+a*c/(x:F)) * ψ (((x*r:Fˣ):F)+a*d/((x*r:Fˣ):F))
  rw [← AddChar.map_add_eq_mul, Units.val_mul]
  congr 1
  have hx := x.ne_zero
  have hr := r.ne_zero
  field_simp
  ring

/-- A complete multiplicative correlation. The sum includes the argument zero. -/
theorem dilation {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    (∑ a : F, K ψ (a*c) * K ψ (a*d)) =
      (Fintype.card F : ℂ) * ((if c=d then (Fintype.card F : ℂ) else 0) - 1) := by
  let r₀ : Fˣ := Units.mk0 (-d/c) (div_ne_zero (neg_ne_zero.mpr hd) hc)
  have hz (r : Fˣ) : c+d/(r:F) = 0 ↔ r=r₀ := by
    rw [Units.ext_iff]
    change _ ↔ (r:F) = -d/c
    have hr := r.ne_zero
    rw [eq_div_iff hc, ← sub_neg_eq_add, sub_eq_zero, ← neg_div, eq_div_iff hr, mul_comm]
  simp_rw [product_K]
  rw [sum_comm]
  have hinner (r : Fˣ) : (∑ a : F, ∑ x : Fˣ,
      ψ ((x:F)*(1+(r:F)) + a*((c+d/(r:F))/(x:F)))) =
      if r=r₀ then ∑ x : Fˣ, ψ ((x:F)*(1+(r:F))) * (Fintype.card F : ℂ) else 0 := by
    rw [sum_comm]
    by_cases he : r=r₀
    · simp only [sum_linear hψ, (hz r₀).mpr rfl, zero_div, he, ite_true, mul_comm
        (Fintype.card F : ℂ)]
    · have hne (x : Fˣ) : (c+d/(r:F))/(x:F) ≠ 0 :=
        div_ne_zero (mt (hz r).mp he) x.ne_zero
      simp only [sum_linear hψ, ite_eq_right (hne _), ite_eq_right he, sum_const_zero]
  simp_rw [hinner]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), ← sum_mul, mul_comm _ (Fintype.card F : ℂ),
    units_sum (fun x => ψ (x*(1+(r₀:F)))), AddChar.sum_mulShift _ hψ,
    zero_mul, AddChar.map_zero_eq_one]
  have he : 1+(r₀:F) = 0 ↔ c=d := by
    change 1 + -d/c = 0 ↔ c=d
    rw [neg_div, ← sub_eq_add_neg, sub_eq_zero, eq_div_iff hc, one_mul]
  simp only [he, Nat.cast_ite, Nat.cast_zero]

theorem second {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    (∑ a : F, K ψ a ^ 2) = (Fintype.card F : ℂ) * (Fintype.card F - 1) := by
  simpa only [mul_one, ite_true, sq] using dilation hψ (c:=1) (d:=1) one_ne_zero one_ne_zero


end FqklLocal
open FqklLocal

theorem Conjectures.TwinPrimes.Fqkl3F81WildDiagonal : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
    Fintype.card F = 81 → ψ ≠ 1 →
    let K2 : F → ℂ := fun t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
    let C : F → F → F → ℂ := fun a b k =>
      ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
        K2 s * K2 (b * s / (k * s + a))
    C 1 1 0 = (6479 : ℂ) ∧
      (8 : ℝ) * (81 : ℝ) * Real.sqrt (81 : ℝ) < ‖C 1 1 0‖) := by
  classical
  intro F _ _ ψ hq hn
  have hp := AddChar.IsPrimitive.of_ne_one hn
  have hk : (fun t : F => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))) = K ψ := by
    funext t
    simp only [K, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  rw [hk]
  have hs : (univ.filter fun s : F => s ≠ 0) = univ.erase (0:F) := by ext; simp
  have h := second hp
  rw [← sum_erase_add _ _ (mem_univ (0:F)), K_zero hp, hq] at h
  have hval : (∑ s ∈ univ.erase (0:F), K ψ s ^ 2) = 6479 := by
    rw [← add_left_inj ((-1:ℂ)^2), h]
    norm_num
  simp only [zero_mul, zero_add, ne_eq, one_ne_zero, not_false_eq_true, and_true, hs,
    one_mul, div_one, ← sq, hval]
  have h9 : Real.sqrt 81 = 9 := by
    rw [show (81:ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 9)]
  norm_num [h9]
