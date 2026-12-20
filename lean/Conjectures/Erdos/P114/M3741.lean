import Conjectures.Erdos.P114.M0201
import Conjectures.Erdos.P114.M0686
import Conjectures.Erdos.P114.M0553
import Conjectures.Erdos.P114.M0716
import Conjectures.Erdos.P114.M0670
section
noncomputable section
open Complex Polynomial
open scoped ComplexConjugate
namespace EHP
def arcCubicPolynomial (r : ℝ) : ℂ[X] :=
  (X-1)^3 + C (3*(r:ℂ)^2)*X*(X-1)
theorem arcCubic_monic_degree (r : ℝ) :
    (arcCubicPolynomial r).Monic ∧ (arcCubicPolynomial r).natDegree = 3 := by
  let P : ℂ[X] := (X-1)^3
  let T : ℂ[X] := C (3*(r:ℂ)^2)*X*(X-1)
  have hlin : (X-1:ℂ[X]).Monic := by simpa only [map_one] using monic_X_sub_C (1:ℂ)
  have hlinD : (X-1:ℂ[X]).natDegree=1 := by simpa only [map_one] using natDegree_X_sub_C (1:ℂ)
  have hP : P.Monic := hlin.pow 3
  have hdP : P.natDegree=3 := by dsimp only [P]; rw [natDegree_pow,hlinD]
  have hdT : T.natDegree≤2 := by dsimp [T]; compute_degree
  have hdeg : T.degree < P.degree :=
    degree_lt_degree (by omega)
  exact ⟨hP.add_of_left hdeg, (natDegree_add_eq_left_of_degree_lt hdeg).trans hdP⟩
private theorem arcCubic_eval (r : ℝ) (u : ℂ) :
    (arcCubicPolynomial r).eval u = (u-1)^3+3*(r:ℂ)^2*u*(u-1) := by
  simp [arcCubicPolynomial]
private theorem arcCubic_critical_eq (r : ℝ) (u : ℂ)
    (h : (arcCubicPolynomial r).derivative.eval u = 0) :
    (u-1)^2 + (r:ℂ)^2*(2*(u-1)+1) = 0 := by
  norm_num [arcCubicPolynomial, derivative_mul, derivative_pow, derivative_sub] at h
  linear_combination h / 3
private theorem arcCubic_unit_identity (u : ℂ) (hu : ‖u‖=1) :
    (u-1)^2 = -(‖u-1‖:ℂ)^2 * u := by
  have hn : u*conj u=1 := by simpa [hu] using Complex.mul_conj' u
  have hh := Complex.mul_conj' (u-1)
  rw [map_sub,map_one] at hh
  linear_combination (u-1)*hn - u*hh
theorem arcCubic_norm_on_arc (r : ℝ) (hr : 0≤r) (u : ℂ) (hu : ‖u‖=1)
    (hs : ‖u-1‖ ≤ 2*r) : ‖(arcCubicPolynomial r).eval u‖ ≤ 2*r^3 := by
  let s := ‖u-1‖
  change s ≤ 2*r at hs
  have hs0 : 0≤s := norm_nonneg _
  have he : (arcCubicPolynomial r).eval u =
      u*(u-1)*((3*r^2-s^2:ℝ):ℂ) := by
    rw [arcCubic_eval]
    push_cast
    dsimp only [s]
    linear_combination (u-1)*arcCubic_unit_identity u hu
  rw [he,norm_mul,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs]
  change s*|3*r^2-s^2|≤2*r^3
  rw [show s*|3*r^2-s^2|=|s*(3*r^2-s^2)| by rw [abs_mul,abs_of_nonneg hs0]]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (s+r))]
  · nlinarith only [mul_nonneg (sq_nonneg (s-r)) (show 0≤s+2*r by positivity)]
private theorem arcCubic_critical_radii (r : ℝ) (hr : 0<r) (hr1 : r<1) (t : ℂ)
    (h : t^2 + (r:ℂ)^2*(2*t+1)=0) : ‖t‖=r ∧ ‖t+1‖≤1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  have hp : 0<r^2*(1-r^2) :=
    mul_pos (sq_pos_of_pos hr)
      (by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1+r by linarith)])
  have hn : t.im≠0 := by
    intro he
    rw [he] at hre
    nlinarith only [hre,sq_nonneg (t.re+r^2),hp]
  have hf : t.im*(t.re+r^2)=0 := by linear_combination him/2
  have ht : t.re=-r^2 := by linarith only [(mul_eq_zero.mp hf).resolve_left hn]
  rw [ht] at hre
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply,ht]
    nlinarith only [hre]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero,ht]
    nlinarith only [hre,sq_nonneg r]
theorem arcCubic_norm_at_critical (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (u : ℂ) (h : (arcCubicPolynomial r).derivative.eval u=0) :
    ‖(arcCubicPolynomial r).eval u‖ ≤ 2*r^3 := by
  have he := arcCubic_critical_eq r u h
  obtain ⟨hc,hu⟩ := arcCubic_critical_radii r hr hr1 (u-1) he
  rw [sub_add_cancel] at hu
  have eq : (arcCubicPolynomial r).eval u=(r:ℂ)^2*(u-1)*(u+1) := by
    rw [arcCubic_eval]; linear_combination (u-1)*he
  have hup : ‖u+1‖≤2 := by
    have ht := norm_add_le u (1:ℂ)
    rw [norm_one] at ht
    linarith
  rw [eq,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hc]
  nlinarith only [mul_le_mul_of_nonneg_left hup (pow_nonneg hr.le 3)]
theorem arcCubic_norm_critical_comp (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (p : ℂ[X]) (hcv : ∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-1‖≤2*r)
    (ζ : ℂ) (hd : ((arcCubicPolynomial r).comp p).derivative.eval ζ=0) :
    ‖((arcCubicPolynomial r).comp p).eval ζ‖ ≤ 2*r^3 := by
  rw [derivative_comp,eval_mul,eval_comp] at hd
  rw [eval_comp]
  rcases mul_eq_zero.mp hd with h | h
  · exact arcCubic_norm_on_arc r hr.le _ (hcv ζ h).1 (hcv ζ h).2
  · exact arcCubic_norm_at_critical r hr hr1 _ h
theorem rotated_arcCubic_norm_critical_comp (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (u : ℂ) (hu : ‖u‖=1) (p : ℂ[X])
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (ζ : ℂ) (hζ : IsCriticalPoint (((arcCubicPolynomial r).scaleRoots u).comp p) ζ) :
    ‖(((arcCubicPolynomial r).scaleRoots u).comp p).eval ζ‖ ≤ 2*r^3 := by
  let Q := arcCubicPolynomial r
  have hun : u≠0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have heval (v : ℂ) : ‖(Q.scaleRoots u).eval v‖=‖Q.eval (v/u)‖ := by
    have he := scaleRoots_eval_mul Q (v/u) u
    rw [show u*(v/u)=v by field_simp] at he
    rw [he,norm_mul,norm_pow,hu,one_pow,one_mul]
  change (((Q.scaleRoots u).comp p).derivative.eval ζ)=0 at hζ
  rw [derivative_comp,eval_mul,eval_comp] at hζ
  change ‖((Q.scaleRoots u).comp p).eval ζ‖≤_
  rw [eval_comp,heval]
  rcases mul_eq_zero.mp hζ with hp | hQ
  · obtain ⟨hv,hd⟩ := hcv ζ hp
    apply arcCubic_norm_on_arc r hr.le
    · rw [norm_div,hv,hu,div_one]
    · rw [show p.eval ζ/u-1=(p.eval ζ-u)/u by field_simp,norm_div,hu,div_one]
      exact hd
  · exact arcCubic_norm_at_critical r hr hr1 _ ((criticalPoint_scaleRoots_iff Q u _ hun).mp hQ)
end EHP
end
end
section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
open Certificates.ExteriorTrace
theorem circular_arc_exterior_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1<p.natDegree) :
    let a := s^((p.natDegree:ℝ)⁻¹)
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let Q := (arcCubicPolynomial r).scaleRoots u
  obtain ⟨hm,hd⟩ := arcCubic_monic_degree r
  have hQ : Q.Monic := (monic_scaleRoots_iff u).mpr hm
  have hdQ : Q.natDegree=3 := (natDegree_scaleRoots _ _).trans hd
  let a := s^((p.natDegree:ℝ)⁻¹)
  have han : a^p.natDegree=s := Real.rpow_inv_natCast_pow hs.le (by omega)
  apply exterior_area_of_target_composition p Q hp hQ hn (by omega) hc a
    (Real.rpow_pos_of_pos hs _) (Real.rpow_le_one hs.le hs1 (by positivity)) _ g hg0 hga hg N hN
  intro ζ hζ
  rw [Nat.mul_comm Q.natDegree p.natDegree,pow_mul,han,hdQ]
  exact (rotated_arcCubic_norm_critical_comp r hr hr1 u hu p hcv ζ hζ).trans hcube
theorem sextic_laurent_remainder_on_arc (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1) :
    ‖laurentRemainder6 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖ ≤ (27/100)*s := by
  let a : ℝ := s^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos hs _
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha6 : a^6=s := by dsimp only [a]; rw [hd]; exact Real.rpow_inv_natCast_pow hs.le (by decide)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  let U := fun j : ℕ => G j/(a:ℂ)^j
  have harea := circular_arc_exterior_area p hp (by omega) hc u hu r s hr hr1 hs hs1 hcube
    hcv g hg0 hga hg 3 (by omega)
  have he : ∑ j∈range 3, (j+1:ℝ)*‖U (j+2)‖^2 ≤ 1 := by
    simpa only [U,G,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using harea
  have hhom : laurentRemainder6 G = (a:ℂ)^6 * laurentRemainder6 U := by
    dsimp only [laurentRemainder6,U]
    field_simp
  rw [show (fun j => PowerSeries.coeff j (analyticTaylorSeries g))=G from rfl,hhom,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,ha6,mul_comm (27/100:ℝ)]
  exact mul_le_mul_of_nonneg_left (sextic_laurent_remainder_bound U he) hs.le
theorem septic_laurent_remainder_on_arc (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1) :
    ‖laurentRemainder7 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖ ≤ (9/25)*s := by
  let a : ℝ := s^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos hs _
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha7 : a^7=s := by dsimp only [a]; rw [hd]; exact Real.rpow_inv_natCast_pow hs.le (by decide)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  let U := fun j : ℕ => G j/(a:ℂ)^j
  have harea := circular_arc_exterior_area p hp (by omega) hc u hu r s hr hr1 hs hs1 hcube
    hcv g hg0 hga hg 4 (by omega)
  have he : ∑ j∈range 4, (j+1:ℝ)*‖U (j+2)‖^2 ≤ 1 := by
    simpa only [U,G,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using harea
  have hhom : laurentRemainder7 G = (a:ℂ)^7 * laurentRemainder7 U := by
    dsimp only [laurentRemainder7,U]
    field_simp
  rw [show (fun j => PowerSeries.coeff j (analyticTaylorSeries g))=G from rfl,hhom,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,ha7,mul_comm (9/25:ℝ)]
  exact mul_le_mul_of_nonneg_left (septic_laurent_remainder_bound U he) hs.le
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set Finset
open scoped InnerProductSpace Topology BigOperators
namespace EHP
open Certificates.ExteriorTrace
theorem critical_circle_arc_projection (p : ℂ[X]) (hn : 2≤p.natDegree)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (δ : ℝ) (hδ : δ=diam (criticalValues p)/2) (hp : 0<δ) (hb : δ≤6/7)
    (C : ℝ) (hC : 0≤C) (hsq : C^2+δ^2≤1) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ := by
  obtain ⟨c, hmid, hball⟩ := unit_circle_diameter_disk_of_sq_lt_three (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p hn)
    (by rintro v ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by
      have he : diam (criticalValues p)=2*δ := by linarith only [hδ]
      rw [he,mul_pow]
      have h := pow_le_pow_left₀ hp.le hb 2
      linarith only [h])
  rw [←hδ] at hmid hball
  have hc : 0<‖c‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg c)
    rw [hz] at hmid
    have h' := pow_le_pow_left₀ hp.le hb 2
    linarith only [hmid,h']
  let u := ‖c‖⁻¹ • c
  have hunit : ‖u‖=1 := by
    rw [show ‖u‖=‖(‖c‖⁻¹:ℝ)‖*‖c‖ by exact norm_smul _ _,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_cancel₀ hc.ne']
  have he : ‖c‖ • u=c := by simp [u,hc.ne']
  have hl : C≤‖c‖ := (sq_le_sq₀ hC hc.le).mp (by linarith only [hmid,hsq])
  refine ⟨u,hunit,fun ζ hζ => hl.trans ?_⟩
  apply (shifted_chord_disk_geometry u _ _ δ hunit (hu ζ hζ) hc hp hmid ?_).1
  rw [he]
  exact hball _ ⟨ζ,hζ,rfl⟩
private theorem norm_of_laurent_first_moment (n : ℕ) (hn : 2≤n) (R : (ℕ → ℂ) → ℂ)
    (htrace : LaurentFirstMoment n R)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (u : ℂ) (hu : ‖u‖=1) (C T : ℝ)
    (hproj : ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hR : ‖R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖≤T) :
    ((1-(n:ℝ)⁻¹)/2)*C-T ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  obtain ⟨ζ,hζ,hcoef⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  let e := R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hs : ∑ _i : Fin (n-1), C ≤ ∑ i, ⟪p.eval (ζ i),u⟫_ℝ :=
    sum_le_sum fun i _ => hproj (ζ i) (hζ i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hs
  have hm := mul_le_mul_of_nonneg_left hs (show 0≤1/(2*n:ℝ) by positivity)
  have hfac : 1/(2*n:ℝ)*(((n:ℝ)-1)*C)=((1-(n:ℝ)⁻¹)/2)*C := by
    have hn₀ : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hfac] at hm
  have he := (abs_le.mp (abs_real_inner_le_norm e u)).1
  rw [hu,mul_one] at he
  have hinner := real_inner_le_norm (iteratedDeriv n H 0/(n.factorial:ℂ)) u
  rw [hu,mul_one] at hinner
  conv_lhs at hinner => rw [hcoef,inner_add_left,real_inner_smul_left,sum_inner]
  change ‖e‖≤T at hR
  change 1/(2*n:ℝ)*(∑ i, ⟪p.eval (ζ i),u⟫_ℝ)+⟪e,u⟫_ℝ ≤ _ at hinner
  linarith only [hm,he,hR,hinner]
theorem circular_arc_nth_coefficient_lower (n : ℕ) (K : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (u : ℂ) (hu : ‖u‖=1) (C r s : ℝ)
    (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1)
    (hchord : 2-2*C≤4*r^2) (hcube : 2*r^3≤s^3)
    (hproj : ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    ((1-(n:ℝ)⁻¹)/2)*C-K*s ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  have hv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r := by
    refine ⟨hunit ζ hζ,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [norm_sub_sq_real, hunit ζ hζ,hu]
    linarith only [hchord,hproj ζ hζ]
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hgp : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t) = 1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds h0) (fun t ht => hg t ht)
  rcases hnK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply norm_of_laurent_first_moment 6 (by decide) _ sextic_laurent_first_moment
      p hp hd hc u hu C _ hproj g H hg0 hga hg hH0 hHa hH
    exact sextic_laurent_remainder_on_arc p hp hd hc u hu r s hr hr1 hs hs1 hcube
      hv g hg0 (hga 0 h0) hgp
  · apply norm_of_laurent_first_moment 7 (by decide) _ septic_laurent_first_moment
      p hp hd hc u hu C _ hproj g H hg0 hga hg hH0 hHa hH
    exact septic_laurent_remainder_on_arc p hp hd hc u hu r s hr hr1 hs hs1 hcube
      hv g hg0 (hga 0 h0) hgp
end EHP
end
end
