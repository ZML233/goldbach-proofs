import Conjectures.Erdos.P114.M0074
import Conjectures.Erdos.P114.M4400
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace EHP
def complexSlice (p:ℂ[X]) (u:ℂ) (h:ℝ) : ℂ[X] :=
  (realSlice p u h).map Complex.ofRealHom
theorem imaginaryPart_complex_polynomial (p:ℂ[X]) :
    (imaginaryPart p).map Complex.ofRealHom=
      C (2*Complex.I)⁻¹*(p-p.map (starRingEnd ℂ)) := by
  ext j
  simp only [coeff_map,imaginaryPart_coeff,coeff_C_mul,coeff_sub]
  change ((p.coeff j).im:ℂ)=(2*I)⁻¹*(p.coeff j-conj (p.coeff j))
  rw [Complex.im_eq_sub_conj]
  ring
theorem conjugate_polynomial_eval (p:ℂ[X]) (z:ℂ) :
    (p.map (starRingEnd ℂ)).eval z=conj (p.eval (conj z)) := by
  simpa only [starRingEnd_apply,star_star] using eval_map_apply (starRingEnd ℂ) (conj z) (p := p)
theorem imaginaryPart_complex_eval (p:ℂ[X]) (z:ℂ) :
    ((imaginaryPart p).map Complex.ofRealHom).eval z=
      (p.eval z-conj (p.eval (conj z)))/(2*I) := by
  rw [imaginaryPart_complex_polynomial,eval_mul,eval_C,eval_sub,conjugate_polynomial_eval]
  ring
theorem complexSlice_eval (p:ℂ[X]) (u:ℂ) (h:ℝ) (z:ℂ) :
    (complexSlice p u h).eval z=
      (p.eval (u*(z+(h:ℂ)*I))-conj (p.eval (u*(conj z+(h:ℂ)*I))))/(2*I) := by
  rw [complexSlice,realSlice,imaginaryPart_complex_eval]
  simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X]
  congr 4 <;> ring
theorem complexSlice_eval_real (p:ℂ[X]) (u:ℂ) (h x:ℝ) :
    (complexSlice p u h).eval (x:ℂ)=(((realSlice p u h).eval x:ℝ):ℂ) := by
  exact eval_map_apply Complex.ofRealHom x
theorem complexSlice_add (p q:ℂ[X]) (u:ℂ) (h:ℝ) :
    complexSlice (p+q) u h=complexSlice p u h+complexSlice q u h := by
  apply Polynomial.eq_of_infinite_eval_eq
  have he:∀ z:ℂ,(complexSlice (p+q) u h).eval z=(complexSlice p u h+complexSlice q u h).eval z:=by
    intro z
    simp only [complexSlice_eval,eval_add,map_add]
    ring
  simpa only [he,Set.ofPred_true] using (Set.infinite_univ : (Set.univ: Set ℂ).Infinite)
theorem complexSlice_natDegree_le (p:ℂ[X]) (u:ℂ) (h:ℝ) :
    (complexSlice p u h).natDegree≤p.natDegree := by
  exact natDegree_map_le.trans (realSlice_natDegree_le p u h)
theorem complexSlice_disk_bound (p:ℂ[X]) (u:ℂ) (hu:‖u‖=1)
    (h H b:ℝ) (hh:|h|≤H) (M:ℝ)
    (hp:∀ w:ℂ,‖w‖≤b+H→‖p.eval w‖≤M)
    (z:ℂ) (hz:‖z‖≤b) : ‖(complexSlice p u h).eval z‖≤M := by
  have hshift (w:ℂ) (hw:‖w‖≤b) : ‖u*(w+(h:ℂ)*I)‖≤b+H := by
    rw [norm_mul,hu,one_mul]
    apply (norm_add_le _ _).trans
    have hh':‖(h:ℂ)*I‖≤H:=by simpa only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] using hh
    exact add_le_add hw hh'
  rw [complexSlice_eval,norm_div]
  have hden:‖(2:ℂ)*I‖=(2:ℝ):=by norm_num
  rw [hden]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  apply (norm_sub_le _ _).trans
  rw [norm_conj]
  have h1:=hp _ (hshift z hz)
  have h2:=hp _ (hshift (conj z) (by simpa only [norm_conj] using hz))
  linarith
theorem complexSlice_two_heights (p:ℂ[X]) (u:ℂ) (h₀ h₁:ℝ) (z:ℂ) :
    (complexSlice p u h₁).eval z-
      (complexSlice p u h₀).eval (z-((h₁-h₀:ℝ):ℂ)*I)=
    (p.eval (u*(z+(h₁:ℂ)*I))-
      p.eval (u*(z+(2*(h₀:ℂ)-(h₁:ℂ))*I)))/(2*I) := by
  rw [complexSlice_eval,complexSlice_eval]
  have he:conj (z-((h₁-h₀:ℝ):ℂ)*I)+(h₀:ℂ)*I=conj z+(h₁:ℂ)*I:=by
    simp only [map_sub,map_mul,conj_ofReal,conj_I,ofReal_sub]
    ring
  have he':z-((h₁-h₀:ℝ):ℂ)*I+(h₀:ℂ)*I=z+(2*(h₀:ℂ)-(h₁:ℂ))*I:=by
    push_cast
    ring
  rw [he,he']
  ring
end EHP
