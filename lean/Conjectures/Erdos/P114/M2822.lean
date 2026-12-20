import Conjectures.Erdos.P114.M2814
import Conjectures.Erdos.P114.M0437
noncomputable section
open Complex Polynomial Set
namespace EHP
theorem exists_line_polynomial_with_reflected_phase (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : 2≤n) (hd : p.natDegree=n) (hc : IsCentered p) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree=n ∧ IsCentered q ∧ lineDeficit q=lineDeficit p ∧
      (∀ j≤n, ‖q.coeff j‖=‖p.coeff j‖) ∧
      ∃ φ ∈ Icc (0:ℝ) (Real.pi/n),
        q.coeff (n-2)=(‖q.coeff (n-2)‖:ℂ)*exp ((φ:ℂ)*I) := by
  obtain ⟨r,hr,hdr,hcr,dr,nr,φ,hφ,top⟩ :=
    exists_line_polynomial_with_short_phase p hp n hn hd hc
  by_cases low : φ ≤ Real.pi/n
  · exact ⟨r,hr,hdr,hcr,dr,nr,φ,⟨hφ.1,low⟩,top⟩
  let t := Real.pi / (n:ℝ)
  let a := exp ((t:ℂ)*I)
  let s := affineNormalizedPolynomial r a 0
  let q := conjugatePolynomial s
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha : ‖a‖=1 := Complex.norm_exp_ofReal_mul_I t
  have haz : a≠0 := exp_ne_zero _
  have haPow : a^n=-1 := by
    rw [show a^n=_ from source_rotation_pow t n]
    have h : (n:ℝ)*t=Real.pi := by dsimp [t]; field_simp
    rw [h,Complex.exp_pi_mul_I]
  have hs : s.Monic := affineNormalizedPolynomial_monic r hr a 0 haz
  have hds : s.natDegree=n := (affineNormalizedPolynomial_natDegree r a 0 haz).trans hdr
  have hcs : IsCentered s := affineNormalizedPolynomial_centered_zero r hcr a haz
  have cq (j : ℕ) : q.coeff j=star (s.coeff j) := by simp [q,conjugatePolynomial]
  have ns (j : ℕ) (hj : j≤n) : ‖s.coeff j‖=‖r.coeff j‖ := by
    simp only [s,affine_scale_coeff_div r n hdr a haz j hj,norm_div,norm_pow,ha,one_pow,div_one]
  have nq (j : ℕ) : ‖q.coeff j‖=‖s.coeff j‖ := by rw [cq]; exact norm_star _
  have dq : lineDeficit q=lineDeficit s := by
    rw [lineDeficit_eq_affine_zero_one, lineDeficit_eq_affine_zero_one s]
    simpa only [star_zero,star_one] using affineLineDeficit_conjugate s 0 1
  have ds : lineDeficit s=lineDeficit r := by
    have h := affineLineDeficit_normalized r hr (by omega) a 0 0 1 haz (by norm_num)
    simp only [normalizedTargetDirection,hdr,ha,one_pow,Complex.ofReal_one,mul_zero,
      mul_one,inv_one,one_mul,haPow,inv_neg] at h
    rw [lineDeficit_eq_affine_zero_one,lineDeficit_eq_affine_zero_one r]
    exact (affineLineDeficit_neg_direction s hs (by omega) 0 1 (by norm_num)).symm.trans h
  have hdq : q.natDegree=n := (conjugatePolynomial_natDegree s).trans hds
  refine ⟨q,conjugatePolynomial_monic s hs,hdq,?_,dq.trans (ds.trans dr),
    fun j hj => (nq j).trans ((ns j hj).trans (nr j hj)),2*t-φ,?_,?_⟩
  · change q.coeff (q.natDegree-1)=0
    rw [hdq,cq,←hds]
    simpa only [hcs,star_zero] using congrArg (star : ℂ → ℂ) hcs
  · have h2 : 2*t=2*Real.pi/n := by dsimp only [t]; ring
    change 0≤2*t-φ ∧ 2*t-φ≤t
    change ¬φ≤t at low
    constructor <;> linarith only [low,hφ.2,h2]
  · have ts : s.coeff (n-2)=(‖r.coeff (n-2)‖:ℂ)*exp (((φ-2*t:ℝ):ℂ)*I) := by
      dsimp only [s]
      rw [affine_scale_coeff_div r n hdr a haz (n-2) (by omega),show n-(n-2)=2 by omega,
        show a^2=_ from source_rotation_pow t 2,top]
      simp only [Nat.cast_ofNat,Complex.ofReal_sub,sub_mul,Complex.exp_sub,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        Complex.norm_exp_ofReal_mul_I,mul_one]
      ring
    rw [nq,ns _ (by omega),cq,ts]
    change (starRingEnd ℂ) ((‖r.coeff (n-2)‖:ℂ)*exp (((φ-2*t:ℝ):ℂ)*I))=_
    rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring
end EHP
