import Conjectures.Erdos.P114.M0122
import Conjectures.Erdos.P114.M0180
import Conjectures.Erdos.P114.M0012
import Conjectures.Erdos.P114.M0615
import Conjectures.Erdos.P114.M0616
import Conjectures.Erdos.P114.M0627
import Conjectures.Erdos.P114.M0640
section
noncomputable section
open Polynomial Complex Set Metric
namespace EHP
theorem power_gap_radius_lower (n : ℕ) (hn : 2≤n) (r T : ℝ)
    (hr : 0≤r) (hT : 0≤T) :
    T * |r-T| * r^(n-2) ≤ |r^n-T^n| := by
  have hnr : n=(n-1)+1 := by omega
  have hnr' : n-1=(n-2)+1 := by omega
  have hrn : r^n=r^(n-1)*r := by conv_lhs => rw [hnr,pow_succ]
  have hTn : T^n=T^(n-1)*T := by conv_lhs => rw [hnr,pow_succ]
  have hrn' : r^(n-1)=r^(n-2)*r := by conv_lhs => rw [hnr',pow_succ]
  have hTn' : T^(n-1)=T^(n-2)*T := by conv_lhs => rw [hnr',pow_succ]
  rcases le_total r T with hrt | hTr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr hrt n))]
    have hp := pow_le_pow_left₀ hr hrt (n-2)
    have hp' := pow_le_pow_left₀ hr hrt (n-1)
    calc
      _ = (T-r)*(T*r^(n-2)) := by ring
      _ ≤ (T-r)*(T*T^(n-2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hT) (sub_nonneg.mpr hrt)
      _ = (T-r)*T^(n-1) := by rw [hTn']; ring
      _ ≤ -(r^n-T^n) := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hr]
  · rw [abs_of_nonneg (sub_nonneg.mpr hTr),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT hTr n))]
    have hp' := pow_le_pow_left₀ hT hTr (n-1)
    calc
      _ ≤ r*(r-T)*r^(n-2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTr (sub_nonneg.mpr hTr)) (pow_nonneg hr _)
      _ = (r-T)*r^(n-1) := by rw [hrn']; ring
      _ ≤ r^n-T^n := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hT]
theorem power_cutoff_radius_error (n : ℕ) (hn : 2≤n) (A r T s : ℝ)
    (hr : 0<r) (hT : 0<T)
    (he : |s-r^n|≤A*r^(n-2))
    (hcross : (s≤T^n ∧ T≤r) ∨ (T^n≤s ∧ r≤T)) :
    |r-T|≤A/T := by
  have hpow : |r^n-T^n|≤A*r^(n-2) := by
    rcases hcross with ⟨hs,hTr⟩ | ⟨hs,hrt⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT.le hTr n))]
      have hh := neg_le_abs (s-r^n)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hrt n))]
      have hh := le_abs_self (s-r^n)
      linarith
  have hg := (power_gap_radius_lower n hn r T hr.le hT.le).trans hpow
  have hh : T*|r-T|≤A := (mul_le_mul_iff_left₀ (pow_pos hr _)).mp hg
  exact (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hh)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric Finset
namespace EHP
theorem centered_cutoff_shell (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ T : ℝ, B≤T → ∀ z : ℂ,
      ¬ (‖p.eval z‖≤T^p.natDegree ↔ ‖z‖≤T) → |‖z‖-T|≤A/T := by
  classical
  let C : ℝ := 1+∑ j ∈ range p.natDegree, ‖p.coeff j‖
  have hC : 0<C := by dsimp [C]; positivity
  have hcoeff (j : ℕ) (hj : j<p.natDegree) : ‖p.coeff j‖≤C := by
    have hh := single_le_sum (fun i hi => norm_nonneg (p.coeff i)) (mem_range.mpr hj)
    dsimp [C]
    linarith
  have hcompact := (isCompact_closedBall (0:ℂ) 1).image p.continuous
  obtain ⟨B,hB,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  let A : ℝ := ((p.natDegree:ℝ)-1)*C
  have hnR : (2:ℝ)≤p.natDegree := by exact_mod_cast hn
  have hA : 0<A := mul_pos (by linarith) hC
  refine ⟨A,max 2 (B+1),hA,by positivity,?_⟩
  intro T hT z hz
  have hT2 : 2≤T := (le_max_left _ _).trans hT
  have hBT : B+1≤T := (le_max_right _ _).trans hT
  have hTpow : T≤T^p.natDegree := by
    have hh := pow_le_pow_right₀ (by linarith : 1≤T) (by omega : 1≤p.natDegree)
    simpa only [pow_one] using hh
  have hz1 : 1<‖z‖ := by
    by_contra h
    have hzle : ‖z‖≤1 := le_of_not_gt h
    have hnorm : ‖p.eval z‖≤B := hbound _ ⟨z,by simpa only [mem_closedBall,dist_zero_right] using hzle,rfl⟩
    apply hz
    constructor
    · intro _
      linarith
    · intro _
      exact hnorm.trans (by linarith)
  have he : |‖p.eval z‖-‖z‖^p.natDegree|≤A*‖z‖^(p.natDegree-2) := by
    have hh := (centered_polynomial_tail_bounds p hp hn hc C hC.le hcoeff z hz1.le).1
    have hnorm := abs_norm_sub_norm_le (p.eval z) (z^p.natDegree)
    rw [norm_pow] at hnorm
    exact hnorm.trans hh
  apply power_cutoff_radius_error p.natDegree hn A ‖z‖ T ‖p.eval z‖
    (by linarith) (by linarith) he
  by_cases hpz : ‖p.eval z‖≤T^p.natDegree
  · left
    refine ⟨hpz,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun _ => le_of_not_ge ht,fun _ => hpz⟩
  · right
    refine ⟨(lt_of_not_ge hpz).le,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun h => (hpz h).elim,fun h => (ht h).elim⟩
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem centered_cutoff_integral_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (f : ℂ → ℝ)
    (hi : ∀ R : ℝ, 0<R → IntegrableOn f (closedBall 0 R))
    (C R : ℝ) (hC : 0≤C) (hR : 0<R)
    (htail : ∀ z : ℂ, R≤‖z‖ → |f z|≤C/‖z‖) :
    Tendsto (fun T : ℝ => (∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
      (∫ z in closedBall (0:ℂ) T, f z)) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,hshell⟩ := centered_cutoff_shell p hp hn hc
  let T₀ := max B (max (2*R) (max 2 (2*A)))
  have hbound : ∀ᶠ T : ℝ in atTop,
      |(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
        (∫ z in closedBall (0:ℂ) T, f z)|≤(8*Real.pi*C*A)/T := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hBT : B≤T := (le_max_left _ _).trans hT
    have hRT : 2*R≤T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have h2T : 2≤T := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hAT : 2*A≤T := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hTp : 0<T := by linarith
    have hδ : 0≤A/T := div_nonneg hA.le hTp.le
    have hδhalf : A/T≤T/2 := by
      have hh : A/T≤A := (div_le_iff₀ hTp).mpr (by nlinarith)
      linarith
    let S : Set ℂ := {z : ℂ | ‖p.eval z‖≤T^p.natDegree}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hcompact : IsCompact S := by
      have hh := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
        (isCompact_closedBall (0:ℂ) (T^p.natDegree))
      convert hh using 1
      ext z
      simp only [S,mem_preimage,mem_closedBall,dist_zero_right,mem_ofPred_eq]
    obtain ⟨b,hb,hSb⟩ := hcompact.isBounded.exists_pos_norm_le
    have hiS : IntegrableOn f S := (hi b hb).mono_set (fun z hz => by
      rw [mem_closedBall,dist_zero_right]
      exact hSb z hz)
    have hs : ∀ z, ¬ (z ∈ S ↔ z ∈ closedBall (0:ℂ) T) → z ∈ radialShell T (A/T) := by
      intro z hz
      apply hshell T hBT z
      simpa only [S,mem_ofPred_eq,mem_closedBall,dist_zero_right] using hz
    have hf : ∀ z ∈ radialShell T (A/T), |f z|≤2*C/T := by
      intro z hz
      change |‖z‖-T|≤A/T at hz
      have hrz : T-A/T≤‖z‖ := by
        have hh := (abs_le.mp hz).1
        linarith
      have hzr : R≤‖z‖ := by linarith
      apply (htail z hzr).trans
      apply (div_le_div_iff₀ (hR.trans_le hzr) hTp).mpr
      nlinarith
    have hh := setIntegral_difference_bound_shell f S (closedBall (0:ℂ) T) (radialShell T (A/T))
      hS measurableSet_closedBall (measurableSet_radialShell _ _) (radialShell_measure_lt_top _ _)
      hiS (hi T hTp) hs (2*C/T) (by positivity) hf
    rw [radialShell_real_volume T (A/T) hδ (by linarith)] at hh
    convert hh using 1; field_simp; ring
  have hzero : Tendsto (fun T : ℝ => (8*Real.pi*C*A)/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (8*Real.pi*C*A) :
        Tendsto (fun T : ℝ => (8*Real.pi*C*A)*T⁻¹) atTop (𝓝 ((8*Real.pi*C*A)*0)))
  apply squeeze_zero_norm' _ hzero
  simpa only [Real.norm_eq_abs] using hbound
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem sampled_source_disk_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
      atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
    sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)
  have hD := (sampled_target_truncation_limit p hp (by omega) hc k hk ψ).2
  have hd := sampledSine_denominator_pos k hk
  have he := centered_cutoff_integral_limit p hp hn hc f
    (sampled_density_integrable p hp.ne_zero k hk ψ)
    (2*(p.natDegree:ℝ)/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))) 2
    (by positivity) (by norm_num)
    (sampled_density_unit_root_tail p hp (by omega) ξ hξ hunit k hk ψ)
  have h := hD.add (he.const_mul (1/2:ℝ))
  simp only [mul_zero,add_zero] at h
  convert h using 1
  funext T
  dsimp only [f]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
def sampledErrorBound (m k : ℕ) : ℝ :=
  2*Real.pi*(m:ℝ)*
    (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi+
      4*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/
        (2*((m+k:ℕ):ℝ)-1)*(95/117:ℝ)^(m+k))
theorem sampledErrorBound_nonneg (m k : ℕ) (hm : 0<m) (hk : 0<k) :
    0≤sampledErrorBound m k := by
  have hα := sampledSine_upper_error_nonneg k hk
  have hβ := sampledSine_lower_error_nonneg k hk
  have hmk : (1:ℝ)≤((m+k:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤m+k)
  have hd : 0<2*((m+k:ℕ):ℝ)-1 := by linarith
  unfold sampledErrorBound
  positivity
theorem sampled_root_energy_disk_bound_of_error (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (k : ℕ) (hk : 0<k) (ψ T K : ℝ) (hT : 0<T)
    (herr : (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ K) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+
        K := by
  have hroot := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
  have hi := sampled_density_integrable p hp.ne_zero k hk ψ T hT
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT
  have he : (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi))=
      (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))-
      (2/Real.pi)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hV.mul_const _),integral_mul_const,mul_comm]
  rw [he] at herr
  have hcalc (a b c d K : ℝ) (h₁ : a≤d-b/Real.pi)
      (h₂ : (1/2:ℝ)*(c-2/Real.pi*b)≤K) : a≤d-(1/2:ℝ)*c+K := by
    ring_nf at h₁ h₂ ⊢
    linarith
  exact hcalc _ _ _ _ _ hroot herr
theorem sampled_root_energy_disk_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ T : ℝ) (hT : 2≤T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+
        sampledErrorBound p.natDegree k := by
  apply sampled_root_energy_disk_bound_of_error p hp ξ hξ k hk ψ T _ (by linarith)
  exact sampled_disk_error_bound p hp hn ξ hξ hunit k hk ψ T hT
theorem root_energy_le_of_sampled_disk_bounds (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ K : ℝ)
    (hKdisk : ∀ T : ℝ, 2≤T →
      (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
        2*(p.natDegree:ℝ)*T - (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T,
          ‖p.derivative.eval z/p.eval z‖ * sampledSine k
            (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+K) :
    weightedRootEnergy ξ (fun _ => 1) ≤
      ENNReal.ofReal ((sampledLineDeficit p k ψ).toReal+K) ∧
      0 ≤ (sampledLineDeficit p k ψ).toReal+K := by
  let D := (sampledLineDeficit p k ψ).toReal
  have hlim := (sampled_source_disk_limit p hp hn hc ξ hξ hunit k hk ψ).add_const K
  have hR (R : ℝ) (hR : 0<R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi≤D+K := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (max 2 R)] with T hT
    have h2T : 2≤T := (le_max_left _ _).trans hT
    have hRT : R≤T := (le_max_right _ _).trans hT
    have hi := rootTriangleDefect_integrable_disk ξ 0 T (by linarith)
    have hm := setIntegral_mono_set hi
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    exact (div_le_div_of_nonneg_right hm Real.pi_pos.le).trans
      (hKdisk T h2T)
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  exact ⟨weightedRootEnergy_le_of_disk_bounds ξ (D+K) hR,
    (div_nonneg hnon Real.pi_pos.le).trans (hR 1 zero_lt_one)⟩
theorem root_energy_le_sampled_unit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1) ≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (sampledErrorBound p.natDegree k) := by
  have hfin := (sampled_target_truncation_limit p hp (by omega) hc k hk ψ).1
  have hh := (root_energy_le_of_sampled_disk_bounds p hp hn hc ξ hξ hunit k hk ψ
    (sampledErrorBound p.natDegree k)
    (sampled_root_energy_disk_bound p hp (by omega) ξ hξ hunit k hk ψ)).1
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (sampledErrorBound_nonneg _ _ (by omega) hk),
    ENNReal.ofReal_toReal hfin.ne] at hh
end EHP
end
end
