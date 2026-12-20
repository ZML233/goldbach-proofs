import Conjectures.Erdos.P114.M0537
import Conjectures.Erdos.P114.M0392
noncomputable section
namespace EHP.SexticSecondCoefficient
def first (c₀ _c₁ c₂ c₃ c₄ : ℂ) : ℂ :=
  5*c₀/12 - 13*c₂*c₄/144 - 7*c₃^2/144 + 197*c₄^3/10368
def second (c₀ c₁ c₂ c₃ c₄ : ℂ) : ℂ :=
    - (7175/82944) * (c₀^2)
    + (18655/497664) * (c₀ * c₂ * c₄)
    + (10045/497664) * (c₀ * c₃^2)
    - (282695/35831808) * (c₀ * c₄^3)
    + (11395/497664) * (c₁^2 * c₄)
    + (1445/27648) * (c₁ * c₂ * c₃)
    - (182245/5971968) * (c₁ * c₃ * c₄^2)
    + (27395/2985984) * (c₂^3)
    - (371915/23887872) * (c₂^2 * c₄^2)
    - (195905/5971968) * (c₂ * c₃^2 * c₄)
    + (10024135/1719926784) * (c₂ * c₄^4)
    - (99245/35831808) * (c₃^4)
    + (5249605/429981696) * (c₃^2 * c₄^3)
    - (79607755/123834728448) * (c₄^6)
def secondInInverse (g₂ g₃ g₄ g₅ g₆ : ℂ) : ℂ :=
  -((380395/884736) * (g₂^6)
    + (17375/24576) * (g₂^4 * g₄)
    + (21785/3072) * (g₂^3 * g₃^2)
    + (1435/9216) * (g₂^3 * g₆)
    + (13055/4608) * (g₂^2 * g₃ * g₅)
    + (115705/18432) * (g₂^2 * g₄^2)
    + (11245/768) * (g₂ * g₃^2 * g₄)
    + (1435/768) * (g₂ * g₄ * g₆)
    + (11395/2304) * (g₂ * g₅^2)
    + (15125/6912) * (g₃^4)
    + (1435/1152) * (g₃^2 * g₆)
    + (1445/128) * (g₃ * g₄ * g₅)
    + (27395/13824) * (g₄^3)
    + (7175/2304) * (g₆^2))
theorem second_affine (c d c₀ c₁ c₂ c₃ c₄ : ℂ) :
    second (c + d^6*c₀) (d^5*c₁) (d^4*c₂) (d^3*c₃) (d^2*c₄) =
      (-7175/82944) * c^2 - (1435/3456) * c * d^6 * first c₀ c₁ c₂ c₃ c₄ +
      d^12 * second c₀ c₁ c₂ c₃ c₄ := by
  unfold second first
  ring
theorem second_subst (g₂ g₃ g₄ g₅ g₆ : ℂ) :
    second (-2*g₂^3 + 6*g₂*g₄ + 3*g₃^2 - 6*g₆) (12*g₂*g₃-6*g₅)
      (9*g₂^2-6*g₄) (-6*g₃) (-6*g₂) =
      secondInInverse g₂ g₃ g₄ g₅ g₆ := by
  unfold second secondInInverse
  ring
theorem first_subst (g₂ g₃ g₄ g₅ g₆ : ℂ) :
    first (-2*g₂^3 + 6*g₂*g₄ + 3*g₃^2 - 6*g₆) (12*g₂*g₃-6*g₅)
      (9*g₂^2-6*g₄) (-6*g₃) (-6*g₂) =
      - g₂^3/16 - 3*g₂*g₄/4 - g₃^2/2 - 5*g₆/2 := by
  unfold first
  ring
private theorem mulOne {x y : ℂ} (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  simpa using mul_le_mul h k (norm_nonneg y) zero_le_one
private theorem powOne {x : ℂ} (h : ‖x‖ ≤ 1) (j : ℕ) : ‖x^j‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h
private theorem scaleOne (a b : ℕ) {x : ℂ} (h : ‖x‖ ≤ 1) :
    ‖((a:ℂ)/(b:ℂ))*x‖ ≤ (a:ℝ)/(b:ℝ) := by
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (a:ℝ)/(b:ℝ) by positivity)
private theorem addBound {x y : ℂ} {a b : ℝ} (h : ‖x‖ ≤ a) (k : ‖y‖ ≤ b) :
    ‖x+y‖ ≤ a+b := (norm_add_le x y).trans (add_le_add h k)
theorem secondInInverse_bound {g₂ g₃ g₄ g₅ g₆ : ℂ}
    (h₂ : ‖g₂‖ ≤ 1) (h₃ : ‖g₃‖ ≤ 1) (h₄ : ‖g₄‖ ≤ 1)
    (h₅ : ‖g₅‖ ≤ 1) (h₆ : ‖g₆‖ ≤ 1) :
    ‖secondInInverse g₂ g₃ g₄ g₅ g₆‖ ≤ 59 := by
  rw [secondInInverse,norm_neg]
  have e0 := scaleOne 380395 884736 (powOne h₂ 6)
  have e1 := scaleOne 17375 24576 (mulOne (powOne h₂ 4) h₄)
  have e2 := scaleOne 21785 3072 (mulOne (powOne h₂ 3) (powOne h₃ 2))
  have e3 := scaleOne 1435 9216 (mulOne (powOne h₂ 3) h₆)
  have e4 := scaleOne 13055 4608 (mulOne (mulOne (powOne h₂ 2) h₃) h₅)
  have e5 := scaleOne 115705 18432 (mulOne (powOne h₂ 2) (powOne h₄ 2))
  have e6 := scaleOne 11245 768 (mulOne (mulOne h₂ (powOne h₃ 2)) h₄)
  have e7 := scaleOne 1435 768 (mulOne (mulOne h₂ h₄) h₆)
  have e8 := scaleOne 11395 2304 (mulOne h₂ (powOne h₅ 2))
  have e9 := scaleOne 15125 6912 (powOne h₃ 4)
  have e10 := scaleOne 1435 1152 (mulOne (powOne h₃ 2) h₆)
  have e11 := scaleOne 1445 128 (mulOne (mulOne h₃ h₄) h₅)
  have e12 := scaleOne 27395 13824 (powOne h₄ 3)
  have e13 := scaleOne 7175 2304 (powOne h₆ 2)
  exact (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound (addBound e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12) e13).trans (by norm_num)
private theorem norm_scaled_le (a b : ℕ) {x : ℂ} {B : ℝ} (h : ‖x‖ ≤ B) :
    ‖((a:ℂ)/(b:ℂ))*x‖ ≤ ((a:ℝ)/(b:ℝ))*B := by
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)
private theorem first_inverse_bound {u v w t : ℂ} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖^2 ≤ 1/2) (hw : ‖w‖ ≤ 3/5) (ht : ‖t‖ ≤ 9/20) :
    ‖-u^3/16 - 3*u*w/4 - v^2/2 - 5*t/2‖ ≤ 2 := by
  have huw : ‖u*w‖ ≤ 3/5 := by
    rw [norm_mul]
    simpa using mul_le_mul hu hw (norm_nonneg _) zero_le_one
  have hvv : ‖v^2‖ ≤ 1/2 := by simpa only [norm_pow] using hv
  rw [show -u^3/16 - 3*u*w/4 - v^2/2 - 5*t/2 =
    -((1/16:ℂ)*u^3 + (3/4:ℂ)*(u*w) + (1/2:ℂ)*v^2 + (5/2:ℂ)*t) by ring, norm_neg]
  have upper := addBound (addBound (addBound (norm_scaled_le 1 16 (powOne hu 3))
    (norm_scaled_le 3 4 huw)) (norm_scaled_le 1 2 hvv)) (norm_scaled_le 5 2 ht)
  norm_num at upper ⊢
  linarith only [upper]
open Polynomial Metric Set Finset
theorem coefficient_bounds_on_disk (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ‖first (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)‖ ≤ 2 ∧
    ‖second (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)‖ ≤ 59 := by
  obtain ⟨g,hg₀,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hcv
  have hg (z : ℂ) (hz : z ∈ ball 0 1) := (hgp z hz).1
  obtain ⟨H,hH₀,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p (by omega) g hg₀ hga hg
  have hH (z : ℂ) (hz : z ∈ ball 0 1) := (hHp z hz).1
  obtain ⟨h₀,h₁,_,_,he⟩ :=
    exterior_inverse_jet_equations p 6 hp hd (by decide) hc g H hg₀ hga hg hH₀ hHa hH
  let a (j : ℕ) := PowerSeries.coeff j (analyticTaylorSeries g)
  have h5 : p.coeff 5 = 0 := by simpa [IsCentered,hd] using hc
  obtain ⟨e₄,e₃,e₂,e₁,e₀⟩ :=
    Certificates.ExteriorTrace.sextic_inverse_coefficients p hp hd h5
      (analyticTaylorSeries g) h₀ h₁ he
  change p.coeff 4 = -6 * a 2 at e₄
  change p.coeff 3 = -6 * a 3 at e₃
  have r₂ : p.coeff 2 = 9*(a 2)^2 - 6*a 4 := by rw [e₂]; dsimp [a]; ring
  have r₁ : p.coeff 1 = 12*a 2*a 3 - 6*a 5 := by rw [e₁]; dsimp [a]; ring
  have r₀ : p.coeff 0 = -2*(a 2)^3 + 6*a 2*a 4 + 3*(a 3)^2 - 6*a 6 := by
    rw [e₀]; dsimp [a]; ring
  have harea := polynomial_exterior_area_bound p hp (by omega) hc hcv g hg₀ hga hg 5
  change ∑ j ∈ range 5, (j+1:ℝ)*‖a (j+2)‖^2 ≤ 1 at harea
  norm_num [sum_range_succ] at harea
  have hs₂ := sq_nonneg ‖a 2‖
  have hs₃ := sq_nonneg ‖a 3‖
  have hs₄ := sq_nonneg ‖a 4‖
  have hs₅ := sq_nonneg ‖a 5‖
  have hs₆ := sq_nonneg ‖a 6‖
  have h₂ : ‖a 2‖ ≤ 1 := by nlinarith only [harea,hs₃,hs₄,hs₅,hs₆,sq_nonneg (‖a 2‖-1)]
  have h₃' : ‖a 3‖^2 ≤ 1/2 := by nlinarith only [harea,hs₂,hs₄,hs₅,hs₆]
  have h₃ : ‖a 3‖ ≤ 1 := by nlinarith only [h₃',sq_nonneg (‖a 3‖-1)]
  have h₄ : ‖a 4‖ ≤ 3/5 := by nlinarith only [harea,hs₂,hs₃,hs₅,hs₆,sq_nonneg (‖a 4‖-3/5)]
  have h₅ : ‖a 5‖ ≤ 1 := by nlinarith only [harea,hs₂,hs₃,hs₄,hs₆,sq_nonneg (‖a 5‖-1)]
  have h₆ : ‖a 6‖ ≤ 9/20 := by nlinarith only [harea,hs₂,hs₃,hs₄,hs₅,sq_nonneg (‖a 6‖-9/20)]
  rw [r₀,r₁,r₂,e₃,e₄,first_subst,second_subst]
  exact ⟨first_inverse_bound h₂ h₃' h₄ h₆,
    secondInInverse_bound h₂ h₃ (h₄.trans (by norm_num)) h₅ (h₆.trans (by norm_num))⟩
end EHP.SexticSecondCoefficient
