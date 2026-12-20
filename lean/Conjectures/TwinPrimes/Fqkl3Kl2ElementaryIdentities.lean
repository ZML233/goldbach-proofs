import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

open Finset
namespace FqklLocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def K (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∑ x : Fˣ, ψ ((x:F) + a/(x:F))

theorem units_sum (g : F → ℂ) :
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

theorem Conjectures.TwinPrimes.Fqkl3Kl2ElementaryIdentities : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
    Odd (Fintype.card F) → ψ ≠ 1 →
    let Q : ℂ := (Fintype.card F : ℂ)
    let K2 : F → ℂ := fun t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
    K2 0 = -1 ∧
    (∑ s ∈ (Finset.univ : Finset F).erase 0, K2 s) = 1 ∧
    (∀ lam : F, lam ≠ 0 →
      (∑ s : F, K2 s * K2 (lam * s)) =
        Q * ∑ u : Fˣ, ψ ((1 - lam) * (u : F))) ∧
    (∀ (r a b : F), r ≠ 0 → a ≠ 0 → b ≠ 0 →
      let tau : F := r ^ 2 * b / a
      (∑ s ∈ (Finset.univ : Finset F).erase 0,
        K2 s * (∑ v : Fˣ, ψ (r * ((v : F) + (b / a) * s * ((v⁻¹ : Fˣ) : F))))) =
        if tau = 1 then Q * (Q - 1) - 1 else -Q - 1)) := by
  classical
  intro F _ _ ψ _ hn
  have hp := AddChar.IsPrimitive.of_ne_one hn
  have hk : (fun t : F => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))) = K ψ := by
    funext t
    simp only [K, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  rw [hk]
  refine ⟨K_zero hp, ?_, ?_, ?_⟩
  · have ht : (∑ a : F, K ψ a) = 0 := by simpa using firstAll hp (c:=1) one_ne_zero
    rw [← sum_erase_add _ _ (mem_univ (0:F)), K_zero hp] at ht
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ht)
  · intro lam hl
    have hs := units_sum (fun x => ψ (x * (1 - lam)))
    rw [AddChar.sum_mulShift _ hp, zero_mul, AddChar.map_zero_eq_one] at hs
    simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero] at hs
    simp_rw [mul_comm (1 - lam)]
    rw [hs]
    simpa only [mul_one, mul_comm _ lam] using dilation hp (c:=1) (d:=lam) one_ne_zero hl
  · intro r a b hr ha hb
    let τ := r ^ 2 * b / a
    have ht : τ ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hr) hb) ha
    have shift (s : F) :
        (∑ v : Fˣ, ψ (r * ((v : F) + b / a * s * ((v⁻¹ : Fˣ) : F)))) = K ψ (s * τ) := by
      refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 r hr)) _ _ fun v => ?_
      change _ = ψ (((Units.mk0 r hr * v : Fˣ):F) + s * τ / ((Units.mk0 r hr * v : Fˣ):F))
      rw [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      congr 1
      have hv := v.ne_zero
      unfold τ
      field_simp
    simp_rw [shift]
    have h := dilation hp (c:=1) (d:=τ) one_ne_zero ht
    simp only [mul_one] at h
    rw [← sum_erase_add _ _ (mem_univ (0:F)), zero_mul, K_zero hp] at h
    change _ = if τ = 1 then _ else _
    split_ifs with he
    · rw [ite_eq_left he.symm] at h
      linear_combination h
    · rw [ite_eq_right (Ne.symm he)] at h
      linear_combination h
