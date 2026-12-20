import Conjectures.Erdos.P114.M0708
import Conjectures.Erdos.P114.M0514
import Conjectures.Erdos.P114.M0654
import Conjectures.Erdos.P114.M0676
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem short_arc_family_of_moved_bounds (n : ℕ) (hn : 2≤n)
    (τ L e₀ e₁ e₂ : ℝ) (hτ : 0<τ) (ht : τ<1/3) (hs : 1<curvedRayStart τ 3)
    (hline : CollinearLineBound n L) (hsum : e₀+e₁+e₂≤L)
    (hcore : seriesPerturbationFactor (τ*3)*
        (mobiusUniversalBound n*(3/2:ℝ)^((n:ℝ)⁻¹)/(1-(n:ℝ)⁻¹)) +
      (1+(n:ℝ)⁻¹)*τ^2*(3:ℝ)^(2+(n:ℝ)⁻¹)/(2+(n:ℝ)⁻¹)≤e₀)
    (hstraight : let E:=mobiusUniversalBound n/(2*Real.pi)-1
      let x:=(n:ℝ)⁻¹
      (4*(Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)))+
        2*(2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4))))*
        τ/(1/3-τ)≤e₁)
    (hcurve : ∀ q : ℂ[X], q.Monic → q.natDegree=n → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ∃ r : ℝ, |r|≤1 ∧ q.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ)) → curvedTailRelativeChange q τ 3≤e₂) :
    ShortArcFamilyStrict n τ := by
  intro F hF hdF hreal hdiam σ hpow
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  let β : ℂ := (τ:ℂ)*I
  have hnorm : ‖β‖=τ := by simp [β,abs_of_pos hτ]
  have hβ : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hnorm]; linarith
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hreal ζ hζ
    simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hr
  have hmoved (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
      ∃ r : ℝ, |r|≤1 ∧ (F β).eval ζ=mobius ((τ:ℂ)*I) (r:ℂ) := by
    have hw : (F β).eval ζ∈criticalValues (F β) := ⟨ζ,hζ,rfl⟩
    rw [unit_disk_mobius_critical_values_image n (by omega) F hF hdF hunit β
      (by rw [hnorm]; linarith)] at hw
    obtain ⟨_,⟨η,hη,rfl⟩,he⟩ := hw
    obtain ⟨r,hr,her⟩ := hreal η hη
    exact ⟨r,hr,by simpa only [her] using he.symm⟩
  have hunitβ (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) : ‖(F β).eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hmoved ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  have hf0 := hF 0 h0
  have hfβ := hF β hβ
  have hd0 := hf0.2.1
  have hdβ := hfβ.2.1
  have hb := bounded_interval_relative_length_comparison n hn F hF hdF hunit
    3 τ (by norm_num) hτ.le (by linarith)
  have hsub : ball (0:ℂ) (1/3:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  let _ : NeZero (2*n) := ⟨by omega⟩
  have htail := mobius_straight_tail_comparison n hn F (1/3) 3
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩) hf0.2.2
    (fun j β hβ => hdF j β (hsub hβ)) hunit β (by rw [hnorm]; exact ht)
  dsimp only at htail hstraight
  rw [hnorm] at htail
  have htail' := htail.trans (show _≤e₁ by convert hstraight using 1; norm_num)
  have hcomp := short_arc_comparison_from_errors (F 0) (F β) hf0.1 hfβ.1
    (by omega) (hdβ.trans hd0.symm) hunit hunitβ τ 3 e₀ e₁ e₂ hτ (by norm_num)
    hs (by simpa only [hd0] using hb.trans hcore) htail' (hcurve (F β) hfβ.1 hdβ hfβ.2.2 hmoved)
  rw [hd0] at hcomp
  have hD := collinear_real_normalized_bound n (by omega) _ hline (F 0) hf0.1 hd0 hdiam hreal
  have hmodel := inverse_moved_real_length_eq_circle (X^n:ℂ[X]) (by rw [natDegree_X_pow]; omega) τ hτ
  simp only [eval_pow,eval_X] at hmodel
  rw [hmodel,inverse_moved_real_length_eq_circle (F β) (by omega) τ hτ] at hcomp
  have hσ : σ≠0 := by
    intro hh
    rw [hh,zero_pow (by omega : n≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have h := shortArcNormalizedPolynomial_strict_of_circle (F β) hfβ.1 (by omega)
    τ hτ σ hσ (by rwa [hdβ]) (by rw [hdβ]; linarith only [hcomp,hD,hsum])
  simpa only [hdβ] using h
theorem short_arc_family_of_three_bounds (n : ℕ) (hn : 2≤n)
    (τ L e₀ e₁ e₂ : ℝ) (hτ : 0<τ) (ht : τ<1/3) (hs : 1<curvedRayStart τ 3)
    (hline : CollinearLineBound n L) (hsum : e₀+e₁+e₂≤L)
    (hcore : seriesPerturbationFactor (τ*3)*
        (mobiusUniversalBound n*(3/2:ℝ)^((n:ℝ)⁻¹)/(1-(n:ℝ)⁻¹)) +
      (1+(n:ℝ)⁻¹)*τ^2*(3:ℝ)^(2+(n:ℝ)⁻¹)/(2+(n:ℝ)⁻¹)≤e₀)
    (hstraight : let E:=mobiusUniversalBound n/(2*Real.pi)-1
      let x:=(n:ℝ)⁻¹
      (4*(Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)))+
        2*(2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4))))*
        τ/(1/3-τ)≤e₁)
    (hcurve : ∀ q : ℂ[X], q.Monic → q.natDegree=n →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖≤1) → curvedTailRelativeChange q τ 3≤e₂) :
    ShortArcFamilyStrict n τ := by
  apply short_arc_family_of_moved_bounds n hn τ L e₀ e₁ e₂ hτ ht hs hline hsum hcore hstraight
  intro q hq hd _ hcv
  apply hcurve q hq hd
  intro ζ hζ
  obtain ⟨r,hr,he⟩ := hcv ζ hζ
  rw [he]
  exact (norm_mobius_imaginary_real_le τ r).trans hr
theorem small_degree_curved_tail_of_energy (n : ℕ) (hn : 4≤n) (hn8 : n≤8)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (τ H₀ : ℝ) (hτ : 0<τ) (ht : τ*3≤1/2) (hs : 25/9≤curvedRayStart τ 3)
    (hH₀ : 0≤H₀) (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H₀^2) :
    curvedTailRelativeChange p τ 3 ≤
      2*H₀*realBetaIntegral ((n:ℝ)⁻¹/2) (1/2)*τ^(1-(n:ℝ)⁻¹) +
      2*τ*(curvedRayStart τ 3)^(1+(n:ℝ)⁻¹)*((41/3)*H₀^2+2*H₀*(8/5)) := by
  have hn' : 2≤p.natDegree := by omega
  let _ : NeZero p.natDegree := ⟨by omega⟩
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hu
  have hg (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hgp t ht).1
  obtain ⟨H,hH0,hH1,hHa,hHp⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hHp t ht).1
  obtain ⟨hrow,hT⟩ := finite_high_pair_rows p.natDegree hn' (by omega) _ hs
  have hx : 0<(p.natDegree:ℝ) := by exact_mod_cast (by omega : 0<p.natDegree)
  have hx' : (4:ℝ)≤p.natDegree := by exact_mod_cast (by omega : 4≤p.natDegree)
  obtain ⟨hW,hA⟩ := large_curved_linear_square (p.natDegree:ℝ)⁻¹ (curvedRayStart τ 3)
    (by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) hx') (by linarith)
  have hEp : mobiusUniversalBound p.natDegree/(2*Real.pi)-1≤H₀^2 := by rwa [hd]
  have hm := exterior_curved_tail_bound p hp hn' hu g H hg0 hga hg hH0 hH1 hHa hH
    τ 3 (41/3) H₀ (8/5) hτ (by norm_num) (by linarith) ht (by norm_num)
    hH₀ (by norm_num) hEp hrow hT hW hA
  let a := fun j => iteratedDeriv j H 0/(j.factorial:ℂ)
  obtain ⟨hsum,hcap⟩ := exterior_coefficient_square_sum_bound p hp hn' hu g H hg0 hga hg hH0 hH1 hHa hH
  have htail : Summable (fun j => ‖a (j+2)‖^2) := (summable_nat_add_iff 2).mpr hsum
  have hc := (htail.le_tsum (p.natDegree-2) (fun j _ => sq_nonneg ‖a (j+2)‖)).trans (hcap.trans hEp)
  rw [Nat.sub_add_cancel hn'] at hc
  have him := (Complex.im_le_norm (a p.natDegree)).trans
    ((sq_le_sq₀ (norm_nonneg _) hH₀).mp hc)
  change (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)).im ≤ H₀ at him
  rw [←hd]
  apply hm.trans
  have hb := (realBetaIntegral_pos ((p.natDegree:ℝ)⁻¹/2) (1/2) (by positivity) (by norm_num)).le
  gcongr
  exact max_le hH₀ him
end EHP
