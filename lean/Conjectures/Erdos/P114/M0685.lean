import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0258
import Conjectures.Erdos.P114.M0676
import Conjectures.Erdos.P114.M0630
section
noncomputable section
open Set
namespace EHP
def chordMeanFactor (n : ℕ) (δ : ℝ) : ℝ := 1+((n:ℝ)⁻¹)^2*(1-δ^2)
theorem one_le_chordMeanFactor (n : ℕ) {δ : ℝ} (hδ : 0≤δ) (h₁ : δ≤1) :
    1 ≤ chordMeanFactor n δ := by
  have h := pow_le_pow_left₀ hδ h₁ 2
  dsimp only [chordMeanFactor]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith only [h]))
theorem chord_mean_contribution_mono (n : ℕ) (hn : 2≤n) :
    MonotoneOn (fun δ : ℝ => δ^(n:ℝ)⁻¹*chordMeanFactor n δ) (Icc 0 1) := by
  intro δ hδ ε hε hle
  let a := δ^(n:ℝ)⁻¹
  let b := ε^(n:ℝ)⁻¹
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hN : 0<(n:ℝ) := by linarith only [hnR]
  have ha : 0≤a := Real.rpow_nonneg hδ.1 _
  have hab : a≤b := Real.rpow_le_rpow hδ.1 hle (inv_nonneg.mpr hN.le)
  have hb : b≤1 := Real.rpow_le_one hε.1 hε.2 (inv_nonneg.mpr hN.le)
  have han : a^n=δ := Real.rpow_inv_natCast_pow hδ.1 (by omega)
  have hbn : b^n=ε := Real.rpow_inv_natCast_pow hε.1 (by omega)
  let k := 2*n+1
  have hpow : b^k-a^k≤(b-a)*(k:ℝ) := by
    have h := abs_pow_sub_pow_le b a k
    rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab),max_eq_left hab,
      abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (ha.trans hab) hb))
  have hscalar : (b-a)*(2*(n:ℝ)+1) ≤ ((n:ℝ)^2+1)*(b-a) := by
    have h₂ := mul_nonneg hN.le (sub_nonneg.mpr hnR)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) h₂]
  have hdiff : b^k-a^k ≤ ((n:ℝ)^2+1)*(b-a) := hpow.trans (by simpa [k] using hscalar)
  have hrewrite (t : ℝ) : t^k=t*(t^n)^2 := by
    dsimp [k]; rw [pow_succ, Nat.mul_comm 2 n, pow_mul]; ring
  rw [hrewrite a,hrewrite b,han,hbn] at hdiff
  change a*(1+((n:ℝ)⁻¹)^2*(1-δ^2)) ≤ b*(1+((n:ℝ)⁻¹)^2*(1-ε^2))
  field_simp [hN.ne']
  nlinarith only [hdiff]
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem half_diam_unit_criticalValues_le_one (p : ℂ[X])
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) :
    diam (criticalValues p)/2 ≤ 1 := by
  have hd : diam (criticalValues p) ≤ 2 := by
    apply diam_le_of_forall_dist_le (by norm_num)
    rintro _ ⟨ζ,hζ,rfl⟩ _ ⟨η,hη,rfl⟩
    rw [dist_eq_norm]
    calc
      ‖p.eval ζ - p.eval η‖ ≤ ‖p.eval ζ‖ + ‖p.eval η‖ := norm_sub_le _ _
      _ = 2 := by rw [hu ζ hζ, hu η hη]; norm_num
  linarith only [hd]
def PairMeanLowerAt (n : ℕ) (d m : ℝ) : Prop :=
  ∀ a b : ℂ, ‖a‖=1 → ‖b‖=1 → ‖a-b‖=d →
    ENNReal.ofReal m ≤ ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b (n:ℝ)⁻¹ z) ∂unitCircleProbability
theorem pairMeanLowerAt_first (n : ℕ) (d : ℝ) :
    PairMeanLowerAt n d (chordMeanFactor n (d/2)) := by
  intro a b ha hb hab
  have h := mobius_pair_mean_first_coefficient a b ha hb (n:ℝ)⁻¹ (by positivity)
  rw [hab] at h
  exact h
theorem mean_collinear_boundary_deficit_of_pair_bound (n : ℕ) (hn : 2≤n) (L : ℝ)
    (hL : 0≤L) (hline : CollinearLineBound n L) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hu : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖=1)
    (hpos : 0<diam (criticalValues (F 0))) (m : ℝ)
    (hm : PairMeanLowerAt n (diam (criticalValues (F 0))) m) :
    let δ := diam (criticalValues (F 0))/2
    ENNReal.ofReal (L*δ^(n:ℝ)⁻¹*m) ≤
      ∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability := by
  have hn' : 2≤(F 0).natDegree := by rw [(hF 0 (mem_ball_self zero_lt_one)).2.1]; exact hn
  obtain ⟨v₁,h₁,v₂,h₂,hdist⟩ := compact_diameter_pair _
    (criticalValues_finite (F 0) (by omega)).isCompact (criticalValues_nonempty_of_two_le _ hn')
  have hne : v₁ ≠ v₂ := by
    rintro rfl; rw [sub_self,norm_zero] at hdist; exact hpos.ne hdist
  have h := mean_boundary_deficit_with_pair_kernel n hn L hL (by
    rintro q hq hdq hcq ⟨v,hv,w,hw,hvw⟩ w₀ u hdir hcol
    exact (collinear_line_deficit_of_diameter n (by omega) L hline q hq hdq hcq
      ((dist_pos.mpr hvw).trans_le (dist_le_diam_of_mem
        (criticalValues_finite q (by omega)).isCompact.isBounded hv hw)) w₀ u hdir hcol).le)
    F hF hder hu v₁ v₂ h₁ h₂ hne
  have hunit (v : ℂ) (hv : v ∈ criticalValues (F 0)) : ‖v‖=1 := by
    obtain ⟨ζ,hζ,rfl⟩ := hv
    exact hu ζ hζ
  have hk := hm v₁ v₂ (hunit _ h₁) (hunit _ h₂) hdist
  rw [hdist] at h
  dsimp only
  rw [ENNReal.ofReal_mul (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _))]
  exact (mul_le_mul' le_rfl hk).trans h
theorem mean_collinear_boundary_deficit_of_chord (n : ℕ) (hn : 2≤n) (L : ℝ)
    (hL : 0≤L) (hline : CollinearLineBound n L) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hu : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖=1)
    (hpos : 0<diam (criticalValues (F 0))) :
    let δ := diam (criticalValues (F 0))/2
    ENNReal.ofReal (L*δ^(n:ℝ)⁻¹*chordMeanFactor n δ) ≤
      ∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability := by
  exact mean_collinear_boundary_deficit_of_pair_bound n hn L hL hline F hF hder hu hpos _
    (pairMeanLowerAt_first n _)
theorem length_add_chord_mean_le (n : ℕ) (hn : 2≤n) (L : ℝ) (hL : 0≤L)
    (hline : CollinearLineBound n L) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) :
    let δ := diam (criticalValues p)/2
    (length p).toReal+L*δ^(n:ℝ)⁻¹*chordMeanFactor n δ ≤ mobiusUniversalBound n := by
  obtain ⟨F,h0,hF,hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc
    (fun ζ hζ => (hu ζ hζ).le)
  have hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖=1 := by simpa only [h0] using hu
  have hm := mean_collinear_boundary_deficit_of_chord n hn L hL hline F hF hder hcv (h0 ▸ hpos)
  have hb := mobius_boundary_mass_bound n hn F hF hder hcv
  dsimp only at hm ⊢
  rw [h0] at hm hb
  have htotal := (add_le_add (le_add_right (le_refl (length p))) hm).trans hb
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le (half_diam_unit_criticalValues_le_one p hu)
  rw [ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _))
      (zero_le_one.trans hfac)), ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at ht
  exact ht
end EHP
end
end
