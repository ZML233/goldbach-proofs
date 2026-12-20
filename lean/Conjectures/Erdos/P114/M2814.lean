import Conjectures.Erdos.P114.M0679
import Conjectures.Erdos.P114.M0677
import Conjectures.Erdos.P114.M0446
noncomputable section
open Complex Polynomial Set
namespace EHP
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring
private theorem coefficient_phase_full (z : ℂ) :
    ∃ φ ∈ Icc (0:ℝ) (2*Real.pi), z=(‖z‖:ℂ)*exp ((φ:ℂ)*I) := by
  have eqn := (Complex.norm_mul_exp_arg_mul_I z).symm
  by_cases hz : 0≤z.arg
  · exact ⟨z.arg,⟨hz,by linarith only [arg_le_pi z,Real.pi_pos]⟩,eqn⟩
  · refine ⟨z.arg+2*Real.pi,⟨by linarith only [neg_pi_lt_arg z,Real.pi_pos],by linarith⟩,?_⟩
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    have e : exp (((2*Real.pi:ℝ):ℂ)*I)=1 := by
      simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [e,mul_one]
    exact eqn
theorem exists_line_polynomial_with_short_phase (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : 2≤n) (hd : p.natDegree=n) (hc : IsCentered p) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree=n ∧ IsCentered q ∧ lineDeficit q=lineDeficit p ∧
      (∀ j≤n, ‖q.coeff j‖=‖p.coeff j‖) ∧
      ∃ φ ∈ Icc (0:ℝ) (2*Real.pi/n), q.coeff (n-2)=(‖q.coeff (n-2)‖:ℂ)*exp ((φ:ℂ)*I) := by
  obtain ⟨γ,hγ,repr⟩ := coefficient_phase_full (p.coeff (n-2))
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨k,_,hlo,hhi⟩ := exists_closed_strip_cell n (by omega) (2*Real.pi/n) γ hγ.1
    (by convert hγ.2 using 1; field_simp)
  let t := (k:ℝ)*Real.pi/n
  let a := exp ((t:ℂ)*I)
  let q := affineNormalizedPolynomial p a 0
  have ha : ‖a‖=1 := Complex.norm_exp_ofReal_mul_I t
  have haz : a≠0 := exp_ne_zero _
  have hq := affineNormalizedPolynomial_monic p hp a 0 haz
  have hqd := (affineNormalizedPolynomial_natDegree p a 0 haz).trans hd
  have hnorm (j : ℕ) (hj : j≤n) : ‖q.coeff j‖=‖p.coeff j‖ := by
    dsimp only [q]
    rw [affine_scale_coeff_div p n hd a haz j hj,norm_div,norm_pow,ha,one_pow,div_one]
  refine ⟨q,hq,hqd,affineNormalizedPolynomial_centered_zero p hc a haz,?_,hnorm,
    γ-2*t,?_,?_⟩
  · have he : (n:ℝ)*t=(k:ℝ)*Real.pi := by dsimp only [t]; field_simp
    have hpow : a^n=(-1:ℂ)^k := by
      rw [show a^n=_ from source_rotation_pow t n,he,←source_rotation_pow Real.pi k,Complex.exp_pi_mul_I]
    have hs := affineLineDeficit_normalized p hp (by omega) a 0 0 1 haz (by norm_num)
    rw [lineDeficit_eq_affine_zero_one q,lineDeficit_eq_affine_zero_one p]
    simp only [normalizedTargetDirection,hd,ha,one_pow,Complex.ofReal_one,mul_zero,mul_one,
      inv_one,one_mul,hpow] at hs
    rcases neg_one_pow_eq_or ℂ k with eq1|eq1
    · simpa only [eq1,inv_one] using hs
    · rw [eq1,inv_neg,inv_one] at hs
      have hnq : 0<q.natDegree := by rw [show q.natDegree=n from hqd]; omega
      rw [affineLineDeficit_neg_direction q hq hnq 0 1 (by norm_num)] at hs
      exact hs
  · have ht' : 2*t=(k:ℝ)*(2*Real.pi/n) := by dsimp only [t]; ring
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hhi
    change 0≤γ-2*t ∧ γ-2*t≤2*Real.pi/n
    rw [ht']
    constructor <;> linarith only [hlo,hhi]
  · dsimp only [q]
    rw [affine_scale_coeff_div p n hd a haz (n-2) (by omega),
      show n-(n-2)=2 by omega,show a^2=_ from source_rotation_pow t 2]
    rw [norm_div,Complex.norm_exp_ofReal_mul_I,div_one,repr]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      Complex.norm_exp_ofReal_mul_I,mul_one,Nat.cast_ofNat]
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    ring
end EHP
