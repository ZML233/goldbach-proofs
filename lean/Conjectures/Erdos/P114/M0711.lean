import Conjectures.Erdos.P114.M0676
import Conjectures.Erdos.P114.M0043
import Conjectures.Erdos.P114.M0644
import Conjectures.Erdos.P114.M0708
import Conjectures.Erdos.P114.M0563
import Conjectures.Erdos.P114.M0638
noncomputable section
open Polynomial Complex Set Metric
open scoped ENNReal
namespace EHP
theorem uniform_circle_transfer_strict (n : ℕ) (hn : 28≤n)
    (hb : CollinearLineBound n (4/5)) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) : length p<length (model n) := by
  let δ : ℝ := diam (criticalValues p)/2
  have hδ : 0<δ := half_pos hpos
  by_cases hs : δ≤1/(128*(n:ℝ)^2)
  · apply short_arc_strict_of_normalized_line_bound n (by omega) ?_ p hp hd hc hunit hpos hs
    intro q hq hdq hD hreal
    exact (by norm_num : (3/4:ℝ)<4/5).trans
      (collinear_real_normalized_bound n (by omega) (4/5) hb q hq hdq hD hreal)
  by_contra! hL
  let E := sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1
  let x := (n:ℝ)⁻¹
  let b := (1-x)/2
  have hnR : (28:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith
  have hline : 0≤(4/5:ℝ)*δ^x := mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.le _)
  have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (collinear_circle_mass n (by omega) (4/5) (by norm_num) hb p hp hd hc hunit)
  change (length p+ENNReal.ofReal E+ENNReal.ofReal ((4/5)*δ^x)).toReal ≤ _ at hmass
  have hpfin := (length_lt_top p (by omega)).ne
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hpfin,ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hpfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hline,
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n (by omega))] at hmass
  have hmod := ENNReal.toReal_mono hpfin hL
  have hgap := mobiusUniversalBound_lt_model_add_gap n (by omega)
  have hbudget : (ENNReal.ofReal E).toReal+(4/5)*δ^x < 739/1000 := by
    linarith only [hmass,hmod,hgap,mobius_gap_lt_rational]
  have hr : δ^x < 739/800 := by linarith only [hbudget,ENNReal.toReal_nonneg (a:=ENNReal.ofReal E)]
  have hrn := pow_lt_pow_left₀ hr (Real.rpow_nonneg hδ.le _) (by omega : n≠0)
  rw [←Real.rpow_natCast (δ^x) n,←Real.rpow_mul hδ.le,
    show x*(n:ℝ)=1 from inv_mul_cancel₀ hn₀.ne',Real.rpow_one] at hrn
  have hδs := hrn.trans (intermediate_diameter_upper_small n hn)
  obtain ⟨c,hsq,hball⟩ := small_unit_circle_diameter_disk (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p (by omega))
    (by rintro _ ⟨ζ,hζ,rfl⟩; exact hunit ζ hζ) hpos (by change diam (criticalValues p)/2 < 1/9 at hδs; linarith)
  change ‖c‖^2+δ^2=1 at hsq
  have hc₀ : 49/50≤‖c‖ := by
    have hh := (sq_le_sq₀ hδ.le (by norm_num : (0:ℝ)≤1/9)).mpr hδs.le
    by_contra! hlt
    have hh' := (sq_lt_sq₀ (norm_nonneg c) (by norm_num : (0:ℝ)≤49/50)).mpr hlt
    linarith only [hsq,hh,hh']
  have hb₀ : 27/56≤b := by
    have hi := inv_anti₀ (by norm_num : (0:ℝ)<28) hnR
    dsimp only [b,x]
    linarith only [hi]
  obtain ⟨y,hy,hyc,hyE⟩ := disk_first_exterior_energy n (by omega) p hp hd
    (fun ζ hζ => (hunit ζ hζ).le) c δ hδ (by linarith)
    (fun ζ hζ => hball _ ⟨ζ,hζ,rfl⟩)
  change b*‖c‖-Real.sqrt ((n:ℝ)/3)*δ≤y at hyc
  change 2*Real.pi*b^2*y^2≤E at hyE
  have hbc : 7/15≤b*‖c‖ :=
    (by norm_num : (7/15:ℝ)≤(27/56)*(49/50)).trans
      (mul_le_mul hb₀ hc₀ (by norm_num) (by linarith))
  have hb2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤27/56) (by linarith : 0≤b)).mpr hb₀
  have hweight : 4/3≤2*Real.pi*b^2 := calc
    (4/3:ℝ) ≤ 6*(27/56:ℝ)^2 := by norm_num
    _ ≤ 2*Real.pi*b^2 := mul_le_mul (by linarith only [Real.pi_gt_three]) hb2
      (sq_nonneg _) (by positivity)
  have hlower : (4/3:ℝ)*((7/15-Real.sqrt ((n:ℝ)/3)*δ)/2-1/16) ≤ E := calc
    _ ≤ (4/3:ℝ)*(y/2-1/16) := by linarith only [hbc,hyc]
    _ ≤ (4/3:ℝ)*y^2 := by nlinarith only [sq_nonneg (y-1/4)]
    _ ≤ 2*Real.pi*b^2*y^2 := mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ ≤ E := hyE
  have hE : 0≤E := (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg b)) (sq_nonneg y)).trans hyE
  rw [ENNReal.toReal_ofReal hE] at hbudget
  have hg := intermediate_diameter_scalar_gap n hn δ (le_of_not_ge hs) hrn.le
  dsimp only [x] at hbudget
  linarith only [hbudget,hlower,hg]
theorem uniform_circle_comparison_of_collinear_line_bound (n : ℕ) (hn : 28≤n)
    (hb : CollinearLineBound n (4/5)) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) :=
  comparison_and_equality_of_positive_diameter n (by omega)
    (uniform_circle_transfer_strict n hn hb) p hp hd
end EHP
