import Mathlib

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace SM4Check

-- Local versions of definitions and lemmas from SM23, SmCut1, SM24.Geometry24.
namespace SM23

/-- `G` is the branch of the logarithm of Gamma on the right half plane that is real at `1/4`. -/
def IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

noncomputable def th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
end SM23
lemma regular (z : ℂ) (hz : z ∈ Complex.slitPlane) : ∀ m : ℕ, z ≠ -(m:ℂ) := by
  intro m h
  subst z
  rw [Complex.mem_slitPlane_iff] at hz
  simp at hz
  exact (not_lt_of_ge (Nat.cast_nonneg m)) hz

lemma branch_regular (f : ℂ → ℂ) (hf : ContinuousOn f Complex.slitPlane)
    (he : Set.EqOn (Complex.exp ∘ f) Complex.Gamma Complex.slitPlane)
    (z : ℂ) (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ f z := by
  have hne := Complex.Gamma_ne_zero (regular z hz)
  have hγ := Complex.differentiableAt_Gamma z (regular z hz)
  have hq : Complex.Gamma z / Complex.Gamma z ∈ Complex.slitPlane := by
    rw [div_self hne,Complex.mem_slitPlane_iff];simp
  have hl := ((hγ.div_const (Complex.Gamma z)).clog hq).add_const (f z)
  apply hl.congr_of_eventuallyEq
  have hu := Complex.isOpen_slitPlane.mem_nhds hz
  have hc := (hf.continuousAt hu).sub_const (f z)
  have hlt : ‖f z - f z‖ < Real.pi := by simp [Real.pi_pos]
  filter_upwards [hu, hc.norm.eventually (gt_mem_nhds hlt)] with w hw h
  have hb := abs_lt.mp ((Complex.abs_im_le_norm (f w - f z)).trans_lt h)
  change f w = Complex.log (Complex.Gamma w/Complex.Gamma z) + f z
  rw [← show Complex.exp (f w) = Complex.Gamma w from he hw,
    ← show Complex.exp (f z) = Complex.Gamma z from he hz,← Complex.exp_sub,
    Complex.log_exp hb.1 hb.2.le,sub_add_cancel]

lemma gamma_point :
    Complex.exp ((Real.log ‖Complex.Gamma (1/4)‖:ℝ):ℂ) = Complex.Gamma (1/4) := by
  have h := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/4)
  rw [show (1/4 : ℂ) = ((1/4 : ℝ):ℂ) by norm_num, Complex.Gamma_ofReal,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,← Complex.ofReal_exp,Real.exp_log h]

open scoped ComplexOrder in
lemma gamma_branch : ∃ G : ℂ → ℂ, G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
    (∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) ∧
    AnalyticOnNhd ℂ G Complex.slitPlane := by
  have := (Complex.starConvex_slitPlane (by norm_num : (0:ℂ) < 1)).contractibleSpace
    ⟨_,Complex.one_mem_slitPlane⟩
  have hs : IsSimplyConnected Complex.slitPlane := by
    change SimplyConnectedSpace Complex.slitPlane
    infer_instance
  have hd : ContinuousOn Complex.Gamma Complex.slitPlane :=
    fun z hz => (Complex.differentiableAt_Gamma z (regular z hz)).continuousAt.continuousWithinAt
  have hn : 0 ∉ Complex.Gamma '' Complex.slitPlane := by
    rintro ⟨z,hz,he⟩
    exact Complex.Gamma_ne_zero (regular z hz) he
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs Complex.isOpen_slitPlane hd hn
  let y : ℂ := (Real.log ‖Complex.Gamma (1/4)‖ : ℂ)
  let G := fun z : ℂ => f z - f (1/4) + y
  have hG (z : ℂ) (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ G z :=
    ((branch_regular f hf he z hz).sub_const _).add_const _
  refine ⟨G, by simp [G,y], ?_, DifferentiableOn.analyticOnNhd
      (fun z hz => (hG z hz).differentiableWithinAt) Complex.isOpen_slitPlane⟩
  intro w hw
  have hw' := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  refine ⟨hG w hw',?_⟩
  have h0 : (1/4:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    norm_num
  rw [show G w = f w - f (1/4) + y from rfl,Complex.exp_add,Complex.exp_sub,
    show Complex.exp y = Complex.Gamma (1/4) from gamma_point,
    ← show Complex.exp (f (1/4)) = Complex.Gamma (1/4) from he h0,
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact he hw'
open Filter Real

namespace Mesh24

def Fits (K : ℕ) (u : ℝ) : Prop := ⌊√(u/(2*Real.pi))⌋₊ = K

private theorem between {K : ℕ} {u : ℝ} (hK : 1000 ≤ K) (hu : 0 < u) (hf : Fits K u) :
    4*(K:ℝ)^2 ≤ u ∧ u ≤ 9*(K:ℝ)^2 := by
  have hk : 1000 ≤ (K:ℝ) := by exact_mod_cast hK
  have h₁ : (K:ℝ) ≤ √(u/(2*Real.pi)) := by
    rw [← show ⌊√(u/(2*Real.pi))⌋₊ = K from hf]
    exact Nat.floor_le (by positivity)
  have h₂ : √(u/(2*Real.pi)) < (K:ℝ)+1 := by
    rw [← show ⌊√(u/(2*Real.pi))⌋₊ = K from hf]
    exact Nat.lt_floor_add_one _
  have hu' := sq_sqrt (show 0 ≤ u/(2*Real.pi) by positivity)
  have low : (K:ℝ)^2 ≤ u/(2*Real.pi) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr h₁ |>.trans_eq hu'
  have up : u/(2*Real.pi) ≤ ((K:ℝ)+1)^2 :=
    hu'.symm.trans_le ((sq_le_sq₀ (by positivity) (by positivity)).mpr h₂.le)
  rw [le_div_iff₀ (by positivity)] at low
  rw [div_le_iff₀ (by positivity)] at up
  constructor
  · linarith only [low, mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg (K:ℝ))]
  · have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg ((K:ℝ)+1))
    nlinarith only [hh,up,hk,mul_nonneg (show 0 ≤ (K:ℝ)-1000 by linarith) (show 0 ≤ (K:ℝ) by positivity)]

theorem coord {K : ℕ} {u q : ℝ} (hK : 1000 ≤ K) (hq : log K = q^16)
    (hu : 0 < u) (hf : Fits K u) :
    100 ≤ u ∧ 2*q^16 ≤ log u ∧ log u ≤ 2*q^16+5 := by
  obtain ⟨h₁,h₂⟩ := between hK hu hf
  have hk : 1000 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by linarith
  have hbig : (100:ℝ) ≤ (K:ℝ)^2 := by nlinarith
  have hl := log_le_log (show 0 < (K:ℝ)^2 by positivity) (show (K:ℝ)^2 ≤ u by linarith)
  have hh := log_le_log hu (show u ≤ (2:ℝ)^5 * (K:ℝ)^2 by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow, hq] at hh
  rw [log_pow,hq] at hl
  norm_num at hl hh
  exact ⟨by linarith, by linarith, by linarith [log_two_lt_d9]⟩

theorem scale_a {K : ℕ} {u : ℝ} (hK : 1000 ≤ K) (hu : 0 < u) (hf : Fits K u) :
    4 ≤ 2*√u / K ∧ 2*√u / K ≤ 6 := by
  obtain ⟨h₁,h₂⟩ := between hK hu hf
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  have hs := sq_sqrt hu.le
  have hr := sqrt_nonneg u
  constructor <;> nlinarith

end Mesh24
open Complex (digamma)
-- The next three auxiliary arguments follow the verified SM24.Gamma.
private theorem deriv_logGamma (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    {w : ℂ} (hw : 0 < w.re) : deriv G w = digamma w := by
  have he : (fun v => Complex.exp (G v)) =ᶠ[𝓝 w] Complex.Gamma := by
    have ho : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hw] with v hv
    exact (hG.2 v hv).2
  have h := (((hG.2 w hw).1.hasDerivAt.cexp).congr_of_eventuallyEq he.symm).deriv
  rw [(hG.2 w hw).2] at h
  symm
  rw [Complex.digamma_def, logDeriv_apply, div_eq_iff (Complex.Gamma_ne_zero_of_re_pos hw)]
  rw [h, mul_comm]

private theorem deriv_theta (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (u : ℝ) :
    deriv (SM23.th G) (u : ℂ) =
      (digamma (1/4+Complex.I*(u:ℂ)/2) + digamma (1/4-Complex.I*(u:ℂ)/2))/4
      - (Real.log Real.pi:ℂ)/2 := by
  let A : ℂ → ℂ := fun z => 1/4+Complex.I*z/2
  let B : ℂ → ℂ := fun z => 1/4-Complex.I*z/2
  have hA : HasDerivAt A (Complex.I/2) (u:ℂ) := by
    simpa [A] using (((hasDerivAt_id (u:ℂ)).const_mul Complex.I).div_const 2).const_add (1/4)
  have hB : HasDerivAt B (-(Complex.I/2)) (u:ℂ) := by
    simpa [B, Pi.sub_def] using (hasDerivAt_const (u:ℂ) (1/4 : ℂ)).sub
      (((hasDerivAt_id (u:ℂ)).const_mul Complex.I).div_const 2)
  have hAp : 0 < (A (u:ℂ)).re := by norm_num [A]
  have hBp : 0 < (B (u:ℂ)).re := by norm_num [B]
  have hGa := ((hG.2 _ hAp).1.hasDerivAt).comp (u:ℂ) hA
  have hGb := ((hG.2 _ hBp).1.hasDerivAt).comp (u:ℂ) hB
  rw [deriv_logGamma G hG hAp] at hGa
  rw [deriv_logGamma G hG hBp] at hGb
  have hl := (((hasDerivAt_id (u:ℂ)).mul_const (Real.log Real.pi:ℂ)).div_const 2)
  have H := (((hGa.sub hGb).div_const (2*Complex.I)).sub hl).deriv
  change deriv (SM23.th G) (u:ℂ) = _ at H
  rw [H]
  dsimp [A, B]
  field_simp [Complex.I_ne_zero]
  ring


private theorem not_pole {z : ℂ} (hz : 1 ≤ |z.im|) : ∀ m : ℕ, z ≠ -(m:ℂ) := by
  intro m he
  rw [he] at hz
  norm_num at hz

theorem strip : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → 1 ≤ |z.im| →
    |(digamma z).re - Real.log (|z.im|)| ≤ C := by
  let S := {z : ℂ | z.re ∈ Icc (0:ℝ) 1 ∧ |z.im| ∈ Icc (1:ℝ) 2}
  have hc : IsCompact S := by
    have hclosed : IsClosed S := (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im.abs)
    apply (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset hclosed
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_nonneg hz.1.1]
    exact (add_le_add hz.1.2 hz.2.2).trans (by norm_num)
  have hcont : ContinuousOn (fun z : ℂ => |(digamma z).re - Real.log (|z.im|)|) S := by
    intro z hz
    have ha : AnalyticAt ℂ Complex.Gamma z := by
      have hD : DifferentiableOn ℂ Complex.Gamma Complex.slitPlane :=
        fun w hw => (Complex.differentiableAt_Gamma w (regular w hw)).differentiableWithinAt
      have hw : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
        (Or.inr (abs_pos.mp (lt_of_lt_of_le zero_lt_one hz.2.1)))
      exact hD.analyticAt (Complex.isOpen_slitPlane.mem_nhds hw)
    have hd : ContinuousAt digamma z :=
      ha.deriv.continuousAt.div ha.continuousAt (Complex.Gamma_ne_zero (not_pole hz.2.1))
    exact (((Complex.continuous_re.continuousAt.comp hd).sub (Complex.continuous_im.continuousAt.abs.log
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hz.2.1)))).abs).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.bddAbove_image hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hx hy
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |z.im| (show (1:ℝ) < 2 by norm_num)
  induction n generalizing z with
  | zero => simp only [pow_zero] at hn; exact False.elim (not_lt.mpr hy hn)
  | succ n ih =>
    by_cases h : |z.im| ≤ 2
    · exact (hC (mem_image_of_mem _ (show z ∈ S from ⟨hx,hy,h⟩))).trans (le_max_left _ _)
    rw [pow_succ] at hn
    have hhalf : 1 ≤ |z.im / 2| ∧ |z.im / 2| < 2^n := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      constructor <;> linarith
    have h1 := ih (z/2) (by
      simp only [Complex.div_ofNat_re,mem_Icc]; constructor <;> linarith [hx.1,hx.2])
      (by simpa [Complex.div_ofNat_im] using hhalf.1)
      (by simpa [Complex.div_ofNat_im] using hhalf.2)
    have h2 := ih (z/2+1/2) (by
      simp only [Complex.add_re,Complex.div_ofNat_re,Complex.one_re,mem_Icc]
      constructor <;> linarith [hx.1,hx.2])
      (by simpa [Complex.div_ofNat_im] using hhalf.1)
      (by simpa [Complex.div_ofNat_im] using hhalf.2)
    have hd := Complex.digamma_two_mul (s := z/2) (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]; exact not_pole hy)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),one_div,inv_mul_eq_div] at hd
    simp only [Complex.add_im,Complex.div_ofNat_im,Complex.one_im,zero_div,add_zero,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),Real.log_div (by linarith : |z.im| ≠ 0)
      (by norm_num : (2:ℝ) ≠ 0),abs_le] at h1 h2
    rw [hd,Complex.add_re,Complex.div_ofNat_re,Complex.add_re,Complex.log_re,Complex.norm_ofNat,abs_le]
    constructor <;> linarith

private theorem digamma_error : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ |r| →
    |(digamma ((1/4:ℂ)+(r:ℂ)*Complex.I)).re - Real.log (|r|)| ≤ C := by
  obtain ⟨C,hC,h⟩ := strip
  refine ⟨C,hC,fun r hr => ?_⟩
  simpa using h ((1/4:ℂ)+(r:ℂ)*Complex.I) (by norm_num [Complex.div_ofNat_re,mem_Icc])
    (by simpa using hr)

def start (K : ℕ) : ℝ := 2 * Real.pi * (K:ℝ)^2
def len (K : ℕ) : ℝ := 2 * Real.sqrt (start K)
def window (K : ℕ) := Icc (start K) (start K + len K)
def vel (G : ℂ → ℂ) (u : ℝ) := (deriv (SM23.th G) (u:ℂ)).re

theorem branch : ∃ G, SM23.IsLogGamma G := by
  obtain ⟨G, hg, hd, _⟩ := gamma_branch
  exact ⟨G, hg, hd⟩

theorem start_pos {K : ℕ} (hk : 1000 ≤ K) : 0 < start K := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  unfold start
  positivity

theorem len_pos {K : ℕ} (hk : 1000 ≤ K) : 0 < len K :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (start_pos hk))

theorem fits {K : ℕ} (hk : 1000 ≤ K) {u : ℝ} (hu : u ∈ window K) : Mesh24.Fits K u := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlen : len K ≤ 6*(K:ℝ) := by
    have he := Real.sq_sqrt (start_pos hk).le
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (K:ℝ))
    unfold len
    unfold start at he ⊢
    nlinarith [sq_nonneg (K:ℝ)]
  have hu' := (start_pos hk).trans_le hu.1
  have hsq := Real.sq_sqrt (show 0 ≤ u/(2*Real.pi) by positivity)
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ Real.sqrt (u/(2*Real.pi)))).mpr
  constructor
  · apply (sq_le_sq₀ hp.le (Real.sqrt_nonneg _)).mp
    rw [hsq, le_div_iff₀ (by positivity)]
    linarith [show 2*Real.pi*(K:ℝ)^2 ≤ u from hu.1]
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hsq, div_lt_iff₀ (by positivity)]
    have hu2 : u ≤ 2*Real.pi*(K:ℝ)^2 + len K := hu.2
    nlinarith [Real.pi_gt_three,mul_lt_mul_of_pos_right Real.pi_gt_three hp]

theorem velocity_bound : ∃ D : ℝ, 0 < D ∧ ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    ∀ K : ℕ, 1000 ≤ K → ∀ u ∈ window K, |vel G u - Real.log K| ≤ D := by
  obtain ⟨C,hC,h⟩ := digamma_error
  refine ⟨C + 10 + |Real.log Real.pi|, by positivity, ?_⟩
  intro G hG K hk u hu
  have hp := (start_pos hk).trans_le hu.1
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  let q := (Real.log (K:ℝ))^(1/16:ℝ)
  have hq : Real.log K = q^16 := by
    unfold q
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hK)]
    norm_num
  obtain ⟨hu1,hu2,hu3⟩ := Mesh24.coord hk hq hp (fits hk hu)
  rw [← hq] at hu2 hu3
  have hu4 : 1 ≤ u/2 := by linarith
  have ha := h (u/2) (by rw [abs_of_pos (by linarith : 0 < u/2)]; exact hu4)
  have hb := h (-(u/2)) (by rw [abs_neg, abs_of_pos (by linarith : 0 < u/2)]; exact hu4)
  rw [abs_neg] at hb
  rw [abs_of_pos (by linarith : 0 < u/2), Real.log_div hp.ne' (by norm_num)] at ha hb
  rw [show ((u/2:ℝ):ℂ)*Complex.I = Complex.I*(u:ℂ)/2 by push_cast; ring] at ha
  rw [show (1/4:ℂ)+((-(u/2):ℝ):ℂ)*Complex.I = 1/4-Complex.I*(u:ℂ)/2 by push_cast; ring] at hb
  rw [vel, deriv_theta G hG]
  simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    le_abs_self (Real.log Real.pi), neg_le_abs (Real.log Real.pi)]

abbrev BoxSpace (K : ℕ) := Fin (K+1) → ℝ
def box (K : ℕ) := Set.Icc (0 : BoxSpace K) 1
def F (K : ℕ) (x : BoxSpace K) (z : ℂ) : ℂ :=
  let e := fun y : ℝ => Complex.exp (Complex.I * (y:ℂ))
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(2*Real.pi*x p)) * (n:ℂ)^(-1/2-Complex.I*z)

def speed (K : ℕ) (w : ℝ → ℝ) (x : BoxSpace K) (u : ℝ) :=
  if F K x u = 0 then (0:ℝ) else |w u + (deriv (F K x) (u:ℂ) / F K x u).im|

def centered (K : ℕ) := speed K (fun _ => Real.log K)

def MeanInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
    (∀ᵐ x ∂(volume.restrict (box K)), IntegrableOn (centered K x) (window K)) ∧
    IntegrableOn (fun x => ∫ u in window K, centered K x u) (box K) ∧
    (∫ x in box K, ∫ u in window K, centered K x u) ≤ δ * Real.log K * len K

theorem shift_bound {K : ℕ} (hk : 1000 ≤ K) {w : ℝ → ℝ} {D : ℝ} (hd : 0 < D)
    (hw : ∀ u ∈ window K, |w u - Real.log K| ≤ D)
    (ha : ∀ᵐ x ∂(volume.restrict (box K)), IntegrableOn (speed K w x) (window K))
    (hb : IntegrableOn (fun x => ∫ u in window K, speed K w x u) (box K))
    (hc : ∀ᵐ x ∂(volume.restrict (box K)), IntegrableOn (centered K x) (window K))
    (he : IntegrableOn (fun x => ∫ u in window K, centered K x u) (box K)) :
    (∫ x in box K, ∫ u in window K, speed K w x u) ≤ D * len K +
    (∫ x in box K, ∫ u in window K, centered K x u) := by
  have hbox : volume.real (box K) = 1 := by
    simp [Measure.real,box,Real.volume_Icc_pi]
  have hlen : volume.real (window K) = len K := by
    simp [Measure.real,window,Real.volume_Icc,(len_pos hk).le]
  have hD : IntegrableOn (fun _ : ℝ => D) (window K) :=
    integrableOn_const (s := window K) (by unfold window; exact measure_Icc_lt_top.ne)
  have hB : IntegrableOn (fun _ : BoxSpace K => D * len K) (box K) :=
    integrableOn_const (s := box K) (by unfold box; exact measure_Icc_lt_top.ne)
  calc
    _ ≤ ∫ x in box K, D * len K + ∫ u in window K, centered K x u := by
      apply integral_mono_ae hb (hB.add he)
      filter_upwards [ha,hc] with x hx hy
      have hle : (∫ u in window K, speed K w x u) ≤
          ∫ u in window K, D + centered K x u := by
        apply setIntegral_mono_on hx (hD.add hy) measurableSet_Icc
        intro u hu
        simp only [centered,speed,Pi.add_apply]
        split
        · linarith
        · have hh := abs_le.mp (hw u hu)
          rw [abs_le]
          constructor <;> linarith [le_abs_self (Real.log K + (deriv (F K x) (u:ℂ) / F K x u).im),
            neg_le_abs (Real.log K + (deriv (F K x) (u:ℂ) / F K x u).im)]
      rw [integral_add hD hy,setIntegral_const,hlen,smul_eq_mul,mul_comm (len K)] at hle
      exact hle
    _ = _ := by rw [integral_add hB he,setIntegral_const,hbox,one_smul]

def Original : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
  let l := 2*Real.sqrt t
  let b := Real.log K
  (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
  ∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
  (∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
  let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
    - z*(Real.log Real.pi:ℂ)/2
  let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
  let a := l/(K:ℝ)
  let ν := a*v (t+l/2)/Real.pi
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
    ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
      (n.factorization p.val:ℝ)*(2*Real.pi*x p)) * (n:ℂ)^(-1/2-Complex.I*z)
  let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
  let V : (Fin (K+1) → ℝ) → ℝ → ℝ := fun x u =>
   if F x u = 0 then 0 else |v u + (deriv (F x) (u:ℂ) / F x u).im|
  let J := Set.Icc t (t+l)
  (∀ᵐ x ∂(MeasureTheory.volume.restrict B), MeasureTheory.IntegrableOn (V x) J ∧
    MeasureTheory.volume {u ∈ J | F x u = 0} = 0) ∧
  MeasureTheory.IntegrableOn (fun x => ∫ u in J, V x u) B ∧
  ν*l ≤ C*(∫ x in B, ∫ u in J, V x u) ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/5 →
    let S : (Fin (K+1) → ℝ) → ℝ := fun x => ∫ u in J, if V x u ≤ ε*v u then V x u else 0
    MeasureTheory.IntegrableOn S B ∧
    (∫ x in B, S x) ≤ C*ε^2*ν*l*Real.sqrt b

theorem refute_of_mean (hm : MeanInput) : ¬ Original := by
  rintro ⟨C,hC,K₀,hK₀,H⟩
  obtain ⟨G,hG⟩ := branch
  obtain ⟨D,hD,hv⟩ := velocity_bound
  have hlim : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (2*(C+1)*D)))
  obtain ⟨K,hK,hc,he,hmass⟩ := hm (1/(4*C)) (by positivity) (max N (max K₀ 1000))
  have hbig : 2*(C+1)*D < Real.log K := hN K (by omega)
  have hk : 1000 ≤ K := by omega
  have hlog : 0 < Real.log K := lt_trans (by positivity) hbig
  have hl := len_pos hk
  have ha := (Mesh24.scale_a hk (start_pos hk) (fits hk (u := start K)
    ⟨le_rfl,le_add_of_nonneg_right hl.le⟩)).1
  change 4 ≤ len K / (K:ℝ) at ha
  have hmid := abs_le.mp (hv G hG K hk (start K + len K/2) ⟨by linarith, by linarith⟩)
  have hpos : 0 < vel G (start K + len K/2) := by nlinarith [mul_pos hC hD]
  have hnu : vel G (start K + len K/2) ≤
      (len K / (K:ℝ)) * vel G (start K + len K/2) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos, mul_comm (vel G _)]
    exact mul_le_mul_of_nonneg_right (Real.pi_lt_four.le.trans ha) hpos.le
  obtain ⟨hinner,houter,hlower,_⟩ :=
    H K (start K) (by omega) (start_pos hk) (fun _ hu => fits hk hu) G hG.1 hG.2
  have hbound := shift_bound hk hD (hv G hG K hk) (hinner.mono (fun _ h => h.1)) houter hc he
  have hfin : vel G (start K + len K/2) * len K ≤
      C * (D * len K + 1/(4*C) * Real.log K * len K) :=
    (mul_le_mul_of_nonneg_right hnu hl.le).trans
      (hlower.trans (mul_le_mul_of_nonneg_left
        (hbound.trans (add_le_add_right hmass _)) hC.le))
  have hm' : vel G (start K + len K/2) ≤ C * (D + 1/(4*C) * Real.log K) := by
    apply le_of_mul_le_mul_right _ hl
    rwa [mul_assoc C, add_mul]
  have hcancel : C * (1/(4*C) * Real.log K) = Real.log K / 4 := by field_simp
  rw [mul_add,hcancel] at hm'
  nlinarith

end SM4Check
