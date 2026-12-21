import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Real.Sqrt
import Conjectures.TwinPrimes.Fqkl3CompletedDegenerateAndFlat
/- Uses Fqkl3CompletedDegenerateAndFlat. Character shift follows the finite-field
   model in Google DeepMind formal-papers, Apache-2.0. -/
open Finset
noncomputable section
namespace Kl3Mill
variable {F : Type} [Field F] [Fintype F]
open scoped Classical

def binK (ψ : AddChar F ℂ) (x : F) : ℂ :=
  ∑ u : Fˣ, ψ ((u : F) + x * ((u⁻¹ : Fˣ) : F))

def corr (ψ φ : AddChar F ℂ) (a b k : F) : ℂ :=
  ∑ s ∈ univ.filter (fun s : F => s ≠ 0 ∧ k * s + a ≠ 0),
    binK ψ s * binK φ (b * s / (k * s + a))

theorem scaled (ψ : AddChar F ℂ) (c x : F) (hc : c ≠ 0) :
    binK (ψ.mulShift c) x = binK ψ (c^2*x) := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 c hc)) _ _ fun u => ?_
  change ψ (c * ((u:F)+x*((u⁻¹ : Fˣ) : F))) =
    ψ (((Units.mk0 c hc * u : Fˣ) : F)+c^2*x*(((Units.mk0 c hc * u)⁻¹ : Fˣ) : F))
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0]
  congr 1
  have hu := u.ne_zero
  field_simp

theorem change_chars (ψ : AddChar F ℂ) {c d a b k : F} (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) :
    corr (ψ.mulShift c) (ψ.mulShift d) a b k = corr ψ ψ (a*c^2/k) (b*d^2/k) 1 := by
  let e := Equiv.mulLeft₀ (c^2) (pow_ne_zero 2 hc)
  have he (x : F) : e x = c^2*x := rfl
  have hm (x : F) : x ≠ 0 ∧ k*x+a ≠ 0 ↔ e x ≠ 0 ∧ 1*e x+a*c^2/k ≠ 0 := by
    rw [he,one_mul, show c^2*x+a*c^2/k = c^2*(k*x+a)/k by field_simp]
    simp [hc,hk]
  unfold corr
  refine sum_bij (fun x _ => e x) (fun x hx => mem_filter.mpr
    ⟨mem_univ _,(hm x).mp (mem_filter.mp hx).2⟩) (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hm x).mpr (mem_filter.mp hy).2⟩,rfl⟩
  · intro x hx
    rw [scaled ψ _ _ hc, scaled ψ _ _ hd, he, one_mul,
      show c^2*x+a*c^2/k = c^2*(k*x+a)/k by field_simp]
    have hn := (mem_filter.mp hx).2.2
    congr 2
    field_simp

def cubic (ψ : AddChar F ℂ) (t : F) : ℂ :=
  ∑ u : Fˣ, ∑ v : Fˣ, ψ ((u : F) + (v : F) + t / ((u : F) * (v : F)))

def completed (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ y : F, ψ y * cubic ψ (a*y) * cubic ψ (b*y)

theorem star_cubic (ψ : AddChar F ℂ) (t : F) :
    starRingEnd ℂ (cubic ψ t) = cubic ψ (-t) := by
  have hs (z : F) : starRingEnd ℂ (ψ z) = ψ (-z) := by
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (ψ.norm_apply _)]
  unfold cubic
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg Fˣ) _ _ fun u => ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg Fˣ) _ _ fun v => ?_
  rw [hs]
  change ψ _ = ψ (((-u : Fˣ):F) + ((-v : Fˣ):F) + -t / (((-u : Fˣ):F) * ((-v : Fˣ):F)))
  simp only [Units.val_neg,neg_mul_neg, neg_div]
  congr 1
  ring

theorem fourier (ψ : AddChar F ℂ) (hodd : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    completed ψ a (-b) = (Fintype.card F : ℂ) * corr ψ ψ a b 1 := by
  have ht := (Conjectures.TwinPrimes.Fqkl3CompletedDegenerateAndFlat F ψ hodd hψ).1 a b 1 ha hb
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun y _ => ?_
  change ψ y * cubic ψ (a*y) * cubic ψ (-b*y) = ψ (1*y) * cubic ψ (a*y) * starRingEnd ℂ (cubic ψ (b*y))
  rw [one_mul, star_cubic, neg_mul]

def Centered : Prop :=
  ∀ (E : Type) [Field E] [Fintype E], Odd (Fintype.card E) →
    ∃ ψ : AddChar E ℂ, ψ ≠ 1 ∧ ∀ a b : E, a ≠ 0 → b ≠ 0 →
      let q := (Fintype.card E : ℝ)
      ‖completed ψ a b + (q:ℂ) + (q:ℂ)^2‖ ≤ 6*q*q*Real.sqrt q

theorem reduce (h : Centered) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ₁ ψ₂ : AddChar F ℂ) (a b k : F),
    Odd (Fintype.card F) → ψ₁ ≠ 1 → ψ₂ ≠ 1 → a ≠ 0 → b ≠ 0 → k ≠ 0 →
    let Q : ℝ := (Fintype.card F : ℝ)
    let K : AddChar F ℂ → F → ℂ := fun ψ t => ∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))
    let C : ℂ := ∑ s ∈ (Finset.univ : Finset F).filter (fun s => s ≠ 0 ∧ k * s + a ≠ 0),
      K ψ₁ s * K ψ₂ (b * s / (k * s + a))
    ‖C + ((Q : ℂ) + 1)‖ ≤ 6 * Q * Real.sqrt Q) := by
  classical
  intro F _ _ ψ₁ ψ₂ a b k ho h1 h2 ha hb hk Q K C
  obtain ⟨ψ,hψ,hB⟩ := h F ho
  have bij : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ),AddChar.card_eq.symm⟩
  obtain ⟨c,hc⟩ := bij.2 ψ₁
  obtain ⟨d,hd⟩ := bij.2 ψ₂
  have hc0 : c ≠ 0 := fun hz => h1 (by rw [← hc,hz,AddChar.mulShift_zero])
  have hd0 : d ≠ 0 := fun hz => h2 (by rw [← hd,hz,AddChar.mulShift_zero])
  have hx := div_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc0)) hk
  have hy := div_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hd0)) hk
  have he : completed ψ (a*c^2/k) (-(b*d^2/k)) = (Q:ℂ)*C := by
    rw [fourier ψ ho hψ hx hy, ← change_chars ψ hc0 hd0 hk, hc, hd]
    simp only [Q, Complex.ofReal_natCast]
    rfl
  have ht := hB _ _ hx (neg_ne_zero.mpr hy)
  change ‖completed ψ (a*c^2/k) (-(b*d^2/k)) + (Q:ℂ) + (Q:ℂ)^2‖ ≤ 6*Q*Q*Real.sqrt Q at ht
  rw [he, show (Q:ℂ)*C+Q+(Q:ℂ)^2 = (Q:ℂ)*(C+((Q:ℂ)+1)) by ring, norm_mul] at ht
  have hq : 0 < Q := by unfold Q; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at ht
  apply le_of_mul_le_mul_left _ hq
  exact ht.trans_eq (by ring)
end Kl3Mill
end
