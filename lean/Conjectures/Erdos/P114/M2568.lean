import Conjectures.Erdos.P114.M2566
noncomputable section
open Polynomial Metric Set
namespace EHP
theorem quintic_shape_bound (u v : ℂ) (h : QuinticShapeData u v) : QuinticShapeBoundAt u v := by
  refine quintic_shape_of_canonical ?_ u v h
  intro a b H ho hs hi
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := quintic_shape_rectangle H hi
  refine Certificates.QuinticShape.root_valid a b ?_ H ho hs
  norm_num [Certificates.QuinticShapeBox.Contains, Certificates.IntRectangle.Contains,
    Certificates.IntSpan.Contains, Complex.mul_re, Complex.mul_im]
  exact ⟨⟨⟨a₁,a₂⟩,a₃,a₄⟩,⟨b₁,b₂⟩,by linarith only [b₃],b₄⟩
theorem quintic_shape_critical_value_estimate (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (u v : ℂ) (hr : p.derivative.roots={0,1,u,v})
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1)
    (hcol : ∃ b a : ℂ, criticalValues p ⊆ range (fun t : ℝ => b+a*(t:ℂ))) :
    17/16*(diam (criticalValues p)/2)^(1/5:ℝ) <
      max (7/4*Real.sqrt ‖3*(centeredPolynomial p).coeff 3/10‖)
          (5/2*‖(centeredPolynomial p).coeff 2/10‖^(1/3:ℝ)) := by
  obtain ⟨hf,hg⟩ := quintic_shape_centered_coefficients p hp hd u v hr
  rw [hf,hg,quintic_shape_critical_diameter p hp hd u v hr]
  exact quintic_shape_bound u v (quintic_shape_data_of_marked p hp hd u v hr hunit hcol)
end EHP
