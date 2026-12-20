import Conjectures.Erdos.P114.M0015
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace EHP.Certificates
theorem circleCoefficient_cast (n : ℕ) :
    (circleCoefficient n:ℝ)=(1-(n:ℝ)⁻¹)/2 := by simp [circleCoefficient]
theorem circleCoefficient_nonneg (n : ℕ) (hn : 1≤n) : 0≤(circleCoefficient n:ℝ) := by
  have h : (1:ℝ)≤n := by exact_mod_cast hn
  rw [circleCoefficient_cast]
  exact div_nonneg (sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr h)) (by norm_num)
private theorem root_le_diameter (n : ℕ) (hn : 0<n) (r δ : ℝ)
    (hδ : 0≤δ) (hp : r^n≤δ) : r≤δ^(n:ℝ)⁻¹ := by
  apply le_of_pow_le_pow_left₀ (n:=n) hn.ne' (Real.rpow_nonneg hδ _)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rwa [←Real.rpow_natCast (δ^(n:ℝ)⁻¹) n,←Real.rpow_mul hδ,inv_mul_cancel₀ hn',Real.rpow_one]
theorem DiameterCell.mass_lower (c : DiameterCell) (n : ℕ) (hn : 0 < n)
    {L K gap a : ℚ} (hv : c.valid n L K gap a)
    (hL' : 0 ≤ (L:ℝ)) (hK' : 0 ≤ (K:ℝ)) {δ E : ℝ}
    (ha : (a:ℝ) ≤ δ) (hhi : δ ≤ (c.upper:ℝ))
    (he : ∀ C : ℝ, 0 ≤ C → C^2+δ^2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
        (max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*δ))^2 ≤ E) :
    (gap:ℝ) ≤ (L:ℝ)*δ^(n:ℝ)⁻¹+E := by
  obtain ⟨hlo,_,hmax,_,hr,hc,hcircle,hbound⟩ := hv
  have hδ₀ : 0 ≤ δ := (Rat.cast_nonneg.mpr hlo).trans ha
  have hmax' := (Rat.cast_le (K:=ℝ)).mpr hmax
  push_cast at hmax'
  have hr' : (c.root:ℝ)^n≤(a:ℝ) := by exact_mod_cast hr
  have hc' : (c.center:ℝ)^2+(c.upper:ℝ)^2≤1 := by exact_mod_cast hcircle
  have hs := he c.center (Rat.cast_nonneg.mpr hc)
    (by linarith only [hc',pow_le_pow_left₀ hδ₀ hhi 2]) (hhi.trans hmax')
  have hamp : max 0 ((circleCoefficient n:ℝ)*(c.center:ℝ)-(K:ℝ)*(c.upper:ℝ)) ≤
      max 0 ((circleCoefficient n:ℝ)*(c.center:ℝ)-(K:ℝ)*δ) :=
    max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hK') _)
  have hmass := (Rat.cast_le (K:=ℝ)).mpr hbound
  push_cast [Rat.cast_max] at hmass
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hamp 2)
    (show 0≤(157/25:ℝ)*(circleCoefficient n:ℝ)^2 by positivity)
  have hline := mul_le_mul_of_nonneg_left (root_le_diameter n hn _ _ hδ₀
    (hr'.trans ha)) hL'
  linarith only [hmass,hs,hsq,hline]
namespace FiniteCircleRow
theorem mass_lower (w : FiniteCircleRow) (n : ℕ) (hw : w.valid n) (δ E : ℝ)
    (hδ : (w.cutoff:ℝ)≤δ) (hE : 0≤E)
    (he : ∀ C : ℝ, 0≤C → C^2+δ^2≤1 → δ≤4/5 →
      (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
        (max 0 ((circleCoefficient n:ℝ)*C-(w.slope:ℝ)*δ))^2≤E) :
    (w.gap:ℝ)≤(w.line:ℝ)*δ^(n:ℝ)⁻¹+E := by
  obtain ⟨hn,hL,hK,hcut,hcells⟩ := hw
  have hδ₀ : 0≤δ := ((Rat.cast_pos (K:=ℝ)).mpr hcut).le.trans hδ
  have hL' : 0≤(w.line:ℝ) := Rat.cast_nonneg.mpr hL
  have hK' : 0≤(w.slope:ℝ) := Rat.cast_nonneg.mpr hK
  have cover (cs : List DiameterCell) (a : ℚ) (ha : (a:ℝ)≤δ)
      (hv : w.validFrom n a cs=true) : (w.gap:ℝ)≤(w.line:ℝ)*δ^(n:ℝ)⁻¹+E := by
    induction cs generalizing a with
    | nil =>
      simp only [validFrom,decide_eq_true_eq] at hv
      obtain ⟨_,hp,hl⟩ := hv
      have hp' : (w.tailRoot:ℝ)^n≤(a:ℝ) := by exact_mod_cast hp
      have hl' : (w.gap:ℝ)≤(w.line:ℝ)*(w.tailRoot:ℝ) := by exact_mod_cast hl
      have hpow := root_le_diameter n (by omega) _ _ hδ₀ (hp'.trans ha)
      linarith only [hl',mul_le_mul_of_nonneg_left hpow hL',hE]
    | cons c cs ih =>
      simp only [validFrom,Bool.and_eq_true,decide_eq_true_eq] at hv
      obtain ⟨hcell,htail⟩ := hv
      by_cases hnext : (c.upper:ℝ)≤δ
      · exact ih c.upper hnext htail
      · exact c.mass_lower n (by omega) hcell hL' hK' ha (le_of_not_ge hnext) he
  exact cover w.cells w.cutoff hδ hcells
end FiniteCircleRow
end EHP.Certificates
