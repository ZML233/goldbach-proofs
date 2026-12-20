import Conjectures.Erdos.P114.M0471
import Conjectures.Erdos.P114.M0438
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
theorem quintic_phase_area_scale (α β f g s : ℝ) (hs : 0<s) :
    quinticPhaseArea α β (s^2*f) (s^3*g)=ENNReal.ofReal s*quinticPhaseArea α β f g := by
  unfold quinticPhaseArea
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro θ
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  have hscale (t : ℝ) : cubicPhaseTest 5 α β (s^2*f) (s^3*g) θ (s*t) =
      s^6*cubicPhaseTest 5 α β f g θ t := by
    unfold cubicPhaseTest
    ring
  calc
    _ = ∫⁻ h : ℝ, F (s⁻¹*h) := by
      apply lintegral_congr
      intro h
      have he := hscale (s⁻¹*h)
      rw [mul_inv_cancel_left₀ hs.ne'] at he
      simp only [F,he,mul_pos_iff_of_pos_left (pow_pos hs 6)]
    _ = _ := by
      simpa only [inv_inv] using lintegral_comp_positive_mul F s⁻¹ (inv_pos.mpr hs)
private theorem positive_scale_strict (s : ℝ) (hs : 0<s) {a b : ℝ≥0∞} (hab : a<b) :
    ENNReal.ofReal s*a<ENNReal.ofReal s*b := by
  by_contra! hh
  have hh' : ENNReal.ofReal s⁻¹*(ENNReal.ofReal s*b)≤ENNReal.ofReal s⁻¹*(ENNReal.ofReal s*a) := by
    gcongr
  have hcancel : ENNReal.ofReal s⁻¹*ENNReal.ofReal s=1 := by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one]
  rw [←mul_assoc,←mul_assoc,hcancel,one_mul,one_mul] at hh'
  exact hab.not_ge hh'
theorem quintic_phase_area_of_normalized (α β f g : ℝ) (hf : 0≤f) (hg : 0≤g) (hfg : 0<f+g)
    (hA : ∀ q ∈ Icc (0:ℝ) (11/32), ENNReal.ofReal (7/4)<quinticPhaseArea α β 1 q)
    (hB : ∀ q ∈ Icc (0:ℝ) (33/16), ENNReal.ofReal (5/2)<quinticPhaseArea α β q 1) :
    ENNReal.ofReal (max (7/4*Real.sqrt f) (5/2*g^(1/3:ℝ))) < quinticPhaseArea α β f g := by
  let a := Real.sqrt f
  let b := g^(1/3:ℝ)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.rpow_nonneg hg _
  have ha2 : a^2=f := Real.sq_sqrt hf
  have hb3 : b^3=g := by
    rw [←Real.rpow_natCast _ 3,show b=g^(1/3:ℝ) from rfl,←Real.rpow_mul hg]
    norm_num
  change ENNReal.ofReal (max (7/4*a) (5/2*b))<_
  by_cases h : 5/2*b≤7/4*a
  · have ha' : 0<a := by
      by_contra! hz
      have az := le_antisymm hz ha
      have bz : b=0 := by linarith only [h,hb,az]
      rw [az] at ha2
      rw [bz] at hb3
      nlinarith only [ha2,hb3,hfg]
    let q := g/a^3
    have hq : q∈Icc (0:ℝ) (11/32) := by
      refine ⟨div_nonneg hg (pow_nonneg ha _),(div_le_iff₀ (pow_pos ha' 3)).mpr ?_⟩
      have hk : b≤7/10*a := by linarith only [h]
      have hh := pow_le_pow_left₀ hb hk 3
      rw [hb3,mul_pow] at hh
      linarith only [hh,pow_nonneg ha 3]
    have he := quintic_phase_area_scale α β 1 q a ha'
    have hqg : a^3*q=g := by dsimp [q]; field_simp
    rw [mul_one,ha2,hqg] at he
    rw [max_eq_left h,he,mul_comm (7/4:ℝ),ENNReal.ofReal_mul ha]
    exact positive_scale_strict a ha' (hA q hq)
  · have hb' : 0<b := by linarith only [lt_of_not_ge h,ha]
    let q := f/b^2
    have hq : q∈Icc (0:ℝ) (33/16) := by
      refine ⟨div_nonneg hf (sq_nonneg _),(div_le_iff₀ (pow_pos hb' 2)).mpr ?_⟩
      have hk : a≤10/7*b := by linarith only [lt_of_not_ge h]
      have hh := pow_le_pow_left₀ ha hk 2
      rw [ha2,mul_pow] at hh
      linarith only [hh,sq_nonneg b]
    have he := quintic_phase_area_scale α β q 1 b hb'
    have hqf : b^2*q=f := by dsimp [q]; field_simp
    rw [mul_one,hqf,hb3] at he
    rw [max_eq_right (le_of_not_ge h),he,mul_comm (5/2:ℝ),ENNReal.ofReal_mul hb]
    exact positive_scale_strict b hb' (hB q hq)
theorem quintic_deficit_from_phase_areas
    (hA : ∀ α β q : ℝ, q∈Icc (0:ℝ) (11/32) → ENNReal.ofReal (7/4)<quinticPhaseArea α β 1 q)
    (hB : ∀ α β q : ℝ, q∈Icc (0:ℝ) (33/16) → ENNReal.ofReal (5/2)<quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) (hc : IsCentered p)
    (w e : ℂ) (he : ‖e‖=1)
    (hpos : 0<‖3*p.coeff 3/10‖+‖p.coeff 2/10‖) :
    max (7/4*Real.sqrt ‖3*p.coeff 3/10‖) (5/2*‖p.coeff 2/10‖^(1/3:ℝ)) < affineLineDeficit p w e := by
  have hh := cubic_phase_area_bound p hp (by omega) hc w e he
  simp only [hd,show (5:ℕ)-2=3 by decide,show (5:ℕ)-3=2 by decide,
    show (5:ℕ).choose 2=10 by decide,show (5:ℕ).choose 3=10 by decide] at hh
  norm_num only [Nat.cast_ofNat] at hh
  let A : ℂ := 3*p.coeff 3/10
  let B : ℂ := p.coeff 2/10
  let α := 5*(A.arg/2)-e.arg
  let β := B.arg-3*(A.arg/2)
  change quinticPhaseArea α β ‖A‖ ‖B‖≤ENNReal.ofReal (affineLineDeficit p w e) at hh
  have hl := (quintic_phase_area_of_normalized α β ‖A‖ ‖B‖ (norm_nonneg _) (norm_nonneg _) hpos
    (hA α β) (hB α β)).trans_le hh
  by_contra! hn
  exact hl.not_ge (ENNReal.ofReal_le_ofReal hn)
end EHP
