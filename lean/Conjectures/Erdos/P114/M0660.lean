import Conjectures.Erdos.P114.M0629
import Conjectures.Erdos.P114.M0651
noncomputable section
open Complex Set Metric
open scoped ComplexConjugate
namespace EHP
theorem unit_norm_coordinates (z : ℂ) (hz : ‖z‖ = 1) :
    z.re^2+z.im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using
    (Complex.sq_norm z).symm.trans (congrArg (fun x : ℝ => x^2) hz)
theorem unit_circle_between_endpoints_of_chord (A B : ℝ) (hA : 7/8 ≤ A)
    (hB : 0 < B) (hBs : B ≤ 2/5) (hAB : A^2+B^2=1)
    (w : ℂ) (hw : ‖w‖=1)
    (hm : ‖w-((A:ℂ)-(B:ℂ)*I)‖ ≤ 2*B)
    (hp : ‖w-((A:ℂ)+(B:ℂ)*I)‖ ≤ 2*B) : A ≤ w.re := by
  have hwq := unit_norm_coordinates w hw
  have hx : 0 < w.re := by
    have hh := abs_re_le_norm (w-((A:ℂ)+(B:ℂ)*I))
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at hh
    have hl := (abs_le.mp (hh.trans hp)).1
    linarith
  have hmp : (w.re-A)^2+(w.im+B)^2 ≤ (2*B)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [Complex.sq_norm] at hh
    simpa [Complex.normSq_apply, pow_two] using hh
  have hpp : (w.re-A)^2+(w.im-B)^2 ≤ (2*B)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [Complex.sq_norm] at hh
    simpa [Complex.normSq_apply, pow_two] using hh
  by_contra h
  have hlt : w.re < A := lt_of_not_ge h
  have hy : B < |w.im| := by
    by_contra hh
    have hh' := sq_le_sq₀ (abs_nonneg w.im) hB.le |>.mpr (le_of_not_gt hh)
    rw [sq_abs] at hh'
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0<A+w.re)]
  have hgap : 0 < A*(A-w.re) := mul_pos (by linarith) (sub_pos.mpr hlt)
  rcases le_total 0 w.im with him | him
  · rw [abs_of_nonneg him] at hy
    nlinarith [mul_pos hB (sub_pos.mpr hy)]
  · rw [abs_of_nonpos him] at hy
    nlinarith [mul_pos hB (sub_pos.mpr hy)]
theorem unit_circle_between_endpoints (A B : ℝ) (hA : 7/8 ≤ A)
    (hB : 0 < B) (hBs : B ≤ 1/9) (hAB : A^2+B^2=1)
    (w : ℂ) (hw : ‖w‖=1)
    (hm : ‖w-((A:ℂ)-(B:ℂ)*I)‖ ≤ 2*B)
    (hp : ‖w-((A:ℂ)+(B:ℂ)*I)‖ ≤ 2*B) : A ≤ w.re :=
  unit_circle_between_endpoints_of_chord A B hA hB (by linarith) hAB w hw hm hp
theorem compact_unit_circle_arc_coordinates_of_chord (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 4/5) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B = diam S/2 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re := by
  obtain ⟨a, ha, b, hb, hab⟩ := compact_diameter_pair S hS hne
  have hsum : a+b ≠ 0 := by
    intro he
    have heb : b = -a := by linear_combination he
    rw [heb, sub_neg_eq_add, ← two_mul, norm_mul, hunit a ha] at hab
    norm_num at hab
    linarith
  let s : ℝ := ‖a+b‖
  have hs : 0<s := norm_pos_iff.mpr hsum
  let u : ℂ := (s:ℂ)/(a+b)
  have hu : ‖u‖=1 := by simp [u, s, hsum]
  have he : u*a+u*b = (s:ℂ) := by
    dsimp only [u]
    field_simp
  have hre : (u*a).re+(u*b).re=s := by simpa only [add_re, ofReal_re] using congrArg re he
  have him : (u*a).im+(u*b).im=0 := by simpa only [add_im, ofReal_im] using congrArg im he
  have hua : ‖u*a‖=1 := by rw [norm_mul, hu, hunit a ha, mul_one]
  have hub : ‖u*b‖=1 := by rw [norm_mul, hu, hunit b hb, mul_one]
  have haq := unit_norm_coordinates _ hua
  have hbq := unit_norm_coordinates _ hub
  have hrea : (u*a).re=s/2 := by
    have him' : (u*b).im = -(u*a).im := by linarith
    have hsq : (u*a).re^2=(u*b).re^2 := by rw [him', neg_sq] at hbq; linarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with hh | hh
    · linarith
    · linarith
  have hreb : (u*b).re=s/2 := by linarith
  have hae : u*a=((s/2:ℝ):ℂ)+((u*a).im:ℂ)*I := by
    rw [← hrea]
    exact (re_add_im _).symm
  have hbe : u*b=((s/2:ℝ):ℂ)-((u*a).im:ℂ)*I := by
    have hh := re_add_im (u*b)
    rw [hreb, show (u*b).im = -(u*a).im by linarith] at hh
    simpa only [ofReal_neg, neg_mul, sub_eq_add_neg] using hh.symm
  have hdist : ‖u*a-u*b‖=diam S := by rw [← mul_sub, norm_mul, hu, one_mul, hab]
  have hid : u*a-u*b = ((2*(u*a).im:ℝ):ℂ)*I := by
    conv_lhs => rw [hae, hbe]
    push_cast
    ring
  have hBdiam : 2*|(u*a).im| = diam S := by
    rw [hid, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hdist
    exact hdist
  let A : ℝ := s/2
  let B : ℝ := |(u*a).im|
  have hA0 : 0<A := by dsimp only [A]; positivity
  have hB : 0<B := by dsimp only [B]; linarith
  have hBs : B≤2/5 := by dsimp only [B]; linarith
  have hAB : A^2+B^2=1 := by dsimp only [A,B]; rw [sq_abs, ← hrea]; exact haq
  have hA : 7/8≤A := by
    by_contra! hlt
    have hBsq := (sq_le_sq₀ hB.le (by norm_num : (0:ℝ)≤2/5)).mpr hBs
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0<7/8+A)]
  have hpoints :
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S := by
    by_cases hi : 0≤(u*a).im
    · have hea : u*a=(A:ℂ)+(B:ℂ)*I := by simpa only [A,B,abs_of_nonneg hi] using hae
      have heb : u*b=(A:ℂ)-(B:ℂ)*I := by simpa only [A,B,abs_of_nonneg hi] using hbe
      exact ⟨⟨b,hb,heb⟩,⟨a,ha,hea⟩⟩
    · have hi' : (u*a).im≤0 := (lt_of_not_ge hi).le
      have hea : u*a=(A:ℂ)-(B:ℂ)*I := by
        simpa only [A,B,abs_of_nonpos hi',ofReal_neg,neg_mul,sub_neg_eq_add] using hae
      have heb : u*b=(A:ℂ)+(B:ℂ)*I := by
        simpa only [A,B,abs_of_nonpos hi',ofReal_neg,neg_mul,sub_eq_add_neg] using hbe
      exact ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
  refine ⟨u,hu,A,B,hA,hB,by dsimp only [B]; linarith,hAB,hpoints.1,hpoints.2,?_⟩
  intro w hw
  apply unit_circle_between_endpoints_of_chord A B hA hB hBs hAB (u*w)
    (by rw [norm_mul, hu, hunit w hw, mul_one])
  · obtain ⟨v,hv,hev⟩ := hpoints.1
    dsimp only at hev
    rw [← hev, ← mul_sub, norm_mul, hu, one_mul]
    have hh := dist_le_diam_of_mem hS.isBounded hw hv
    rw [dist_eq_norm] at hh
    exact hh.trans_eq hBdiam.symm
  · obtain ⟨v,hv,hev⟩ := hpoints.2
    dsimp only at hev
    rw [← hev, ← mul_sub, norm_mul, hu, one_mul]
    have hh := dist_le_diam_of_mem hS.isBounded hw hv
    rw [dist_eq_norm] at hh
    exact hh.trans_eq hBdiam.symm
theorem compact_unit_circle_arc_coordinates (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 2/9) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B = diam S/2 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re :=
  compact_unit_circle_arc_coordinates_of_chord S hS hne hunit hpos (by linarith)
theorem compact_unit_circle_short_arc (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 32/625) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B ≤ 16/625 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re := by
  obtain ⟨u,hu,A,B,hA,hB,hD,hr,hm,hp,hw⟩ :=
    compact_unit_circle_arc_coordinates S hS hne hunit hpos (by linarith)
  exact ⟨u,hu,A,B,hA,hB,by linarith,hr,hm,hp,hw⟩
theorem unit_circle_diameter_disk (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 4/5) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 := by
  obtain ⟨u,hu,A,B,hA,hB,hD,hr,_,_,hw⟩ :=
    compact_unit_circle_arc_coordinates_of_chord S hS hne hunit hpos hsmall
  let c : ℂ := u⁻¹*(A:ℂ)
  have hA₀ : 0≤A := by linarith
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hc : ‖c‖=A := by simp [c,hu,abs_of_nonneg hA₀]
  refine ⟨c,by rw [hc,←hD]; exact hr,?_⟩
  intro w hmem
  have hz : ‖u*w‖=1 := by rw [norm_mul,hu,hunit w hmem,one_mul]
  have hc' : u*c=(A:ℂ) := by simp [c,hu₀]
  have he : ‖w-c‖=‖u*w-(A:ℂ)‖ := by rw [←hc',←mul_sub,norm_mul,hu,one_mul]
  rw [he,←hD]
  apply (sq_le_sq₀ (norm_nonneg _) hB.le).mp
  rw [Complex.sq_norm]
  have hcoord := unit_norm_coordinates (u*w) hz
  simp only [Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
  nlinarith [mul_nonneg hA₀ (sub_nonneg.mpr (hw w hmem))]
theorem small_unit_circle_diameter_disk (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 2/9) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 :=
  unit_circle_diameter_disk S hS hne hunit hpos (by linarith)
end EHP
