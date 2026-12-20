import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Reduction to a nonempty natural interval in a reduced progression.
Every interval and every real frequency are retained. -/
namespace GN06.Arc
open Finset GN06.Segments GN06.ColumnGraph GN06.EdgeFourier

noncomputable section

variable {M K J r D : ℕ} {l h u : ℤ} {δ : ℝ}

theorem approximate (ξ : ℝ) (hD : 0 < D) :
    ∃ (d : ℕ) (a : ℤ) (β : ℝ), 0 < d ∧ d ≤ D ∧
      ξ = a / (d:ℝ) + β ∧ (d:ℝ) * |β| * D ≤ 1 := by
  obtain ⟨d, hd, hu, he⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hD
  let a := round ((d:ℝ)*ξ)
  refine ⟨d,a,ξ - a / (d:ℝ),hd,hu,by ring,?_⟩
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h0 := (le_div_iff₀ (by positivity : 0 < (D:ℝ) + 1)).mp he
  rw [← abs_of_pos hd', ← abs_mul, abs_of_pos hd', mul_sub, mul_div_cancel₀ _ hd'.ne']
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)).trans h0

private theorem first_coprime (hu : u.natAbs.Coprime M)
    (hr : (r:ℤ) = u + (M:ℤ)*l) : r.Coprime M := by
  apply Nat.coprime_of_dvd'
  intro p _ hp hd
  have h₁ := Int.ofNat_dvd.mpr hp
  rw [hr] at h₁
  have h₂ := dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hd) l
  have h₃ : (p:ℤ) ∣ u := by simpa using dvd_sub h₁ h₂
  have hh := Nat.dvd_gcd (Int.natCast_dvd.mp h₃) hd
  rwa [Nat.coprime_iff_gcd_eq_one.mp hu] at hh

theorem reindex (hr : (r:ℤ) = u + (M:ℤ)*l) (hJ : (J:ℤ) = h-l+1)
    (F : ℤ → ℝ) (ξ : ℝ) :
    fourier (Icc l h) (progression M u F) ξ = phase (l*ξ) * series J M r F ξ := by
  rw [fourier,series,mul_sum]
  apply sum_nbij' (fun t => (t-l).toNat) (fun x => l+(x:ℤ))
  · intro t ht
    obtain ⟨_,_⟩ := mem_Icc.mp ht
    exact mem_range.mpr (by omega)
  · intro x hx
    have := mem_range.mp hx
    exact mem_Icc.mpr (by omega)
  · intro t ht
    have := (mem_Icc.mp ht).1
    omega
  · intro t _
    omega
  · intro t ht
    have h₀ := (mem_Icc.mp ht).1
    have hm : (r:ℤ)+(M:ℤ)*↑(t-l).toNat = u + (M:ℤ)*t := by
      rw [hr,Int.toNat_of_nonneg (by omega)]
      ring
    have he : (l:ℝ)*ξ + ((t-l).toNat:ℝ)*ξ = t*ξ := by
      rw [← Int.cast_natCast (R := ℝ) (t-l).toNat,Int.toNat_of_nonneg (by omega), Int.cast_sub]
      ring
    rw [hm,progression, mul_left_comm, ← phase_add,he]
    unfold phase
    rw [Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 2
    ring

theorem fourier_of_series {P : Finset ℕ} (hδ : 0 ≤ δ)
    (hE : ∀ J r : ℕ, 0 < J → r.Coprime M → scale K < 2*r →
      r + M*(J-1) ≤ 2*scale K → ∀ ξ : ℝ,
      ‖series J M r (PrimeWeights.F M) ξ - series J M r (PrimeWeights.G P) ξ‖ ≤ δ) :
    PrimeWeights.Fourier M K P δ := by
  intro u hu l h hb ξ
  by_cases hl : l ≤ h
  · let r := (u+(M:ℤ)*l).toNat
    let J := (h-l+1).toNat
    have h₁ := (hb l (left_mem_Icc.mpr hl)).1
    have h₂ := (hb h (right_mem_Icc.mpr hl)).2
    have hr : (r:ℤ) = u + (M:ℤ)*l := Int.toNat_of_nonneg (by omega)
    have hJ : (J:ℤ) = h-l+1 := Int.toNat_of_nonneg (by omega)
    have he : (r:ℤ)+(M:ℤ)*↑(J-1) = u+(M:ℤ)*h := by
      rw [hr,show ((J-1:ℕ):ℤ) = h-l by omega]
      ring
    rw [reindex hr hJ,reindex hr hJ,← mul_sub,norm_mul,phase_norm,one_mul]
    apply hE J r (by omega) (first_coprime hu hr) (by omega) _ ξ
    rw [← he] at h₂
    exact_mod_cast h₂
  · rw [Icc_eq_empty_of_lt (by omega : h < l)]
    simpa only [fourier,sum_empty,sub_self,norm_zero] using hδ
end
end GN06.Arc
