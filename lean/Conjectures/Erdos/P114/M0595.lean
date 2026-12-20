import Conjectures.Erdos.P114.M0576
import Conjectures.Erdos.P114.M0589
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def diskContourRate (m k : ℕ) (c T A b : ℝ) : ℝ :=
  (2*A)^k*(17/12:ℝ)^m/((c*T)^(2*(m+k))*b^m)
theorem diskContourRate_nonneg (m k : ℕ) (c T A b : ℝ) (hc : 0≤c) (hT : 0≤T)
    (hA : 0≤A) (hb : 0≤b) : 0≤diskContourRate m k c T A b := by
  unfold diskContourRate
  positivity
private theorem disk_kernel_bound {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖≤1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q) (c T r a A b : ℝ)
    (hc : 0<c) (hc₁ : c<1) (hT : 0<T) (hr : T≤r)
    (ha : 0<a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hb : 0<b) (hb₂ : b^2≤1-a^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤
      (diskContourRate m k c T A b*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
  have hA₀ : 0<A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖≤a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hξt (j : Fin m) : ‖ξ j*t‖≤a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha.le ha₁ hξt).trans hA
  have hprod := centered_disk_product ξ hcent t a b ha ha₁ hb hb₂ hξt
  have hratio : ‖rootResolvent ξ t^k/rootProduct ξ t‖ ≤ A^k/b^m := by
    rw [norm_div,norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hres _) (pow_pos hb _) hprod
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ (centered_rootProduct_unit hm ξ hξ hcent u (hu.le.trans hc₁.le))
  let v := (A^k/b^m)^q
  have hv : 0≤v := by dsimp [v]; positivity
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤
      v*((2:ℝ)^k*(17/12:ℝ)^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hratio _) hminus
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hv
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      dsimp only [v,diskContourRate]
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow, ←mul_pow]
        congr 1
        field_simp
      rw [pow_mul,←inv_pow,hscale]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
      ring
theorem disk_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0<k) (hq : 0<q)
    (c T r a A b : ℝ) (hc : 0<c) (hc₁ : c<1) (hT : 1<T) (hcr : 1≤c*T) (hr : T≤r)
    (ha : 0<a) (ha₁ : a<1) (hcut : 1/(c*T^2)≤a)
    (hA : 1/(1-a^2)≤A) (hA₂ : A≤2) (hb : 0<b) (hb₂ : b^2≤1-a^2)
    (hrate : diskContourRate p.natDegree k c T A b≤1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      (p.natDegree:ℝ)/r*(diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0<T := by linarith
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1≤‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => disk_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A b hc hc₁
        hT₀ hr ha ha₁ hcut hA hA₂ hb hb₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have haD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
    have hρ := diskContourRate_nonneg p.natDegree k c T A b hc.le hT₀.le
      ((one_div_pos.mpr haD).le.trans hA) hb.le
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity))
      ((mul_le_mul_of_nonneg_right hrate (by positivity)).trans ((one_mul _).le.trans (pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr)))) hq.ne'
end EHP
