import Conjectures.Erdos.P114.M0556
import Conjectures.Erdos.P114.M0589
import Conjectures.Erdos.P114.M0595
import Conjectures.Erdos.P114.M0626
import Conjectures.Erdos.P114.M0674
section
noncomputable section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def centeredContourRate (m k : ℕ) (c T : ℝ) : ℝ :=
  ((2:ℝ)^k*(17/12:ℝ)^m)/(c^2*T^2-c)^(m+k)
theorem centeredContourRate_nonneg (m k : ℕ) (c T : ℝ) (hc : 0<c) (hT : 2≤c*T^2) :
    0≤centeredContourRate m k c T := by
  have hd : 0<c^2*T^2-c := by nlinarith only [mul_pos hc (by linarith only [hT] : 0<c*T^2-1)]
  unfold centeredContourRate
  positivity
private theorem centered_kernel_sphere {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖≤1) (hcent : ∑ i, ξ i=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q)
    (c r : ℝ) (hc : 0<c) (hc₁ : c<1) (hr : 0<r) (hcut : 2≤c*r^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ (centeredContourRate m k c r)^q := by
  let a : ℝ := 1/(c*r^2)
  have ha : 0≤a := by dsimp [a]; positivity
  have ha' : a≤1/2 := one_div_le_one_div_of_le (by norm_num) hcut
  have ha₁ : a<1 := by linarith
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖=a := by
    simp only [t,a,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,hw]
    ring
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,hw]
    field_simp
  have hplus := (exterior_modes_norm_bounds hm ξ hξ H k q t a ha ha₁ ht.le).1
  have hminus := centered_outer_mode_bound hm ξ hξ H hH k q hk hq t u
    (ht.le.trans ha') (hu.trans_lt hc₁) _ (centered_rootProduct_unit hm ξ hξ hcent u (hu.le.trans hc₁.le))
  let v := ((1-a)⁻¹^(m+k))^q
  have hv : 0≤v := by dsimp [v]; exact pow_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) _
  have hboth : ‖exteriorModePlus ξ H k q t‖ * ‖exteriorModeMinus ξ H k q u‖ ≤
      v * ((2^k:ℝ)*(17/12:ℝ)^m)^q := by
    calc
      _ ≤ (‖H t‖*v)*‖exteriorModeMinus ξ H k q u‖ :=
        mul_le_mul_of_nonneg_right hplus (norm_nonneg _)
      _ = v*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hminus hv
  have hid : (c*r)^2*(1-a)=c^2*r^2-c := by
    dsimp only [a]
    field_simp
  have h := mul_le_mul_of_nonneg_left hboth (by positivity : 0≤((c*r)^(2*(m+k)*q))⁻¹)
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*
        (‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := h
    _ = _ := by
      unfold centeredContourRate
      rw [←hid]
      dsimp only [v]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,pow_mul,inv_pow]
      ring
private theorem centered_rate_decay (m k : ℕ) (c T r : ℝ) (hc : 0<c)
    (hT : 0<T) (hr : T≤r) (hcut : 2≤c*T^2) :
    centeredContourRate m k c r ≤ centeredContourRate m k c T*(T/r)^(2*(m+k)) := by
  have hr₀ := hT.trans_le hr
  have hsq := pow_le_pow_left₀ hT.le hr 2
  have hDr : 0<c^2*r^2-c := by
    have hh := hcut.trans (mul_le_mul_of_nonneg_left hsq hc.le)
    nlinarith only [mul_pos hc (by linarith only [hh] : 0<c*r^2-1)]
  have hDT : 0<c^2*T^2-c := by nlinarith only [mul_pos hc (by linarith only [hcut] : 0<c*T^2-1)]
  have hratio : 1/(c^2*r^2-c) ≤ (1/(c^2*T^2-c))*(T/r)^2 := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ hDr (sq_pos_of_pos hr₀),one_mul]
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ hDT]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le]
  unfold centeredContourRate
  calc
    _ = (2^k*(17/12:ℝ)^m)*(1/(c^2*r^2-c))^(m+k) := by rw [div_pow]; simp [div_eq_mul_inv]
    _ ≤ (2^k*(17/12:ℝ)^m)*((1/(c^2*T^2-c))*(T/r)^2)^(m+k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    _ = _ := by rw [mul_pow,div_pow,pow_mul]; simp only [div_eq_mul_inv]; ring
theorem centered_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (hcent : ∑ i, ξ i=0) (k q : ℕ) (hk : 0<k) (hq : 0<q)
    (c T r : ℝ) (hc : 0<c) (hc₁ : c<1) (hT : 1<T) (hcr : 1≤c*T)
    (hcut : 2≤c*T^2) (hr : T≤r) (hrate : centeredContourRate p.natDegree k c T≤1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      (p.natDegree:ℝ)/r * (centeredContourRate p.natDegree k c T*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0<T := by linarith
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.trans (mul_le_mul_of_nonneg_left hr hc.le)
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀.le hr 2) hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdec := centered_rate_decay p.natDegree k c T r hc hT₀ hr hcut
  apply le_trans (b:=(centeredContourRate p.natDegree k c r)^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1≤‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · intro w hw
      exact centered_kernel_sphere hn ξ hunit hcent H hs k q hk hq c r hc hc₁ hr₀ hcut' w
        (mem_sphere_zero_iff_norm.mp hw)
  · have hrr := centeredContourRate_nonneg p.natDegree k c T hc hcut
    have hsmall := (mul_le_mul_of_nonneg_right hrate
      (by positivity : 0≤(T/r)^(2*(p.natDegree+k)))).trans
      ((one_mul _).le.trans (pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr)))
    exact (pow_le_of_le_one (centeredContourRate_nonneg _ _ c r hc hcut') (hdec.trans hsmall) hq.ne').trans hdec
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal
namespace EHP
def contourSampledError (m k : ℕ) (c T : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+
    sampledLowerError k*centeredContourRate m k c T/(2*((m+k:ℕ):ℝ)-1))
def sampledContourError (m k : ℕ) (T ρ : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+sampledLowerError k*ρ/(2*((m+k:ℕ):ℝ)-1))
theorem root_energy_factor_le_exterior_modes {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ T ρ : ℝ) (hT : 1<T) (hT₂ : T≤2) (hρ : 0≤ρ)
    (hmodes : (∑ j,ξ j)=0 → ∀ r, T≤r → ∀ q : ℕ,
      ‖Real.circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤
      (m:ℝ)/r*(ρ*(T/r)^(2*(m+k)))) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + sampledContourError m k T ρ := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let Z := Real.pi/2*sampledUpperError k*U
  let K := sampledContourError p.natDegree k T ρ
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*(sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hcent : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots p hp (by omega)).mp hc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hneg : sampledBias p k ψ = -f := by
    funext z
    simp only [sampledBias,f,Pi.neg_apply]
    ring
  have hinner := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ T hT.le
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z)≤
    Real.pi*(p.natDegree:ℝ)*T*sampledUpperError k-Z at hinner
  have herr (S : ℝ) (hS : 2≤S) :
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, f z)≤K-Z := by
    have hTS := hT₂.trans hS
    have hext := sampledBias_annulus_of_modes p hp (by omega) ξ hξ hunit k hk ψ T
      ρ S hT hρ hTS (hmodes hcent)
    rw [hneg] at hext
    change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, -f z)|≤_ at hext
    rw [integral_neg,mul_neg,abs_neg] at hext
    rw [integral_closedBall_split_radius f T S hTS
      (sampled_interior_integrable p hp.ne_zero k hk ψ S (by linarith)),mul_add]
    apply (add_le_add hinner ((le_abs_self _).trans hext)).trans_eq
    dsimp only [K,sampledContourError]
    ring
  obtain ⟨he,hnon⟩ := root_energy_le_of_sampled_disk_bounds p hp hn hc ξ hξ hunit k hk ψ
    (K-Z) (fun S hS => sampled_root_energy_disk_bound_of_error p hp ξ hξ k hk ψ S
      (K-Z) (by linarith) (herr S hS))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hnon] at hreal
  change U≤(sampledLineDeficit p k ψ).toReal+(K-Z) at hreal
  rw [sampledEnergyFactor_eq]
  change (1+Real.pi/2*sampledUpperError k)*U≤(sampledLineDeficit p k ψ).toReal+K
  dsimp only [Z] at hreal
  linarith only [hreal]
theorem root_energy_factor_le_centered_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1≤c*T) (hcut : 2≤c*T^2)
    (hrate : centeredContourRate m k c T≤1) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + contourSampledError m k c T := by
  subst m
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T
    (centeredContourRate p.natDegree k c T) hT hT₂ (centeredContourRate_nonneg _ _ c T hc₀ hcut)
  exact fun hcent r hr q => centered_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1)
    hk (by omega) c T r hc₀ hc₁ hT hcr hcut hr hrate
theorem root_energy_factor_le_disk_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T a A b : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1≤c*T) (ha : 0<a) (ha₁ : a<1)
    (hcut : 1/(c*T^2)≤a) (hA : 1/(1-a^2)≤A) (hA₂ : A≤2)
    (hb : 0<b) (hb₂ : b^2≤1-a^2) (hrate : diskContourRate m k c T A b≤1) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal+sampledContourError m k T (diskContourRate m k c T A b) := by
  subst m
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T _
    hT hT₂ (diskContourRate_nonneg _ _ c T A b hc₀.le (by linarith) ((one_div_pos.mpr hD).le.trans hA) hb.le)
  exact fun hcent r hr q => disk_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent
    k (q+1) hk (by omega) c T r a A b hc₀ hc₁ hT hcr hr ha ha₁ hcut hA hA₂ hb hb₂ hrate
end EHP
end
end
