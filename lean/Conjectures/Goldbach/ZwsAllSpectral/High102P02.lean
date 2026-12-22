import Conjectures.Goldbach.ZwsAllSpectral.High102P01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem mid_reflected_reading
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    tReflection c N (prefixMask N (P ++ seven)) ≤ C*v (P ++ seven)*M*(1+(U k).1) := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hm : 0 < M := by linarith only [h.lower]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hp := (hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,tReflectedSample] using hk)).1
  have ha := h.reference_main (I:=P++seven) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : joint N (P++seven) [] = prefixMask N (P++seven) := by
    funext ω; simp [joint,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  have hf : (tReflectedSample c N P key C).factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  simp only [value,E,SignedStep.measure,hf,packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (tReflection c N (prefixMask N (P ++ seven)) -
    tReflectedRef c N P (prefixMask N (P ++ seven))) / (v (P++seven)*(M/0.2814)) ≤ _ at hp
  field_simp at hp
  linarith only [ha,hp]
set_option maxHeartbeats 5000000 in
theorem mid_triple_bound (hn : 4 ≤ N) (hL : 250 ≤ log N)
    (hl : log N ≤ c.b) (hx : ξ ≤ 0.2 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.mid_reflected_reading hc hk
  rw [tReflection_eq] at hmain
  have hD : exp ξ ≤ ((N/4:ℕ):ℝ) := by
    have h₁ : 7 ≤ exp (log N - ξ) := by
      linarith only [hL,hx,add_one_le_exp (log N-ξ)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos ξ).le
    rw [←exp_add,show ξ + (log N - ξ) = log N by ring,exp_log hN] at h₂
    have h₃ : (N:ℝ) ≤ 7*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 7*(N/4) by omega)
    linarith only [h₂,h₃]
  apply (div_le_div_of_nonneg_right (c.tTest hn hl hD hpos ht) (B_pos hn _ _).le).trans
  apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
  change c.tL N F / B .first N c.z ≤ c.tL N F / ((N:ℝ)/6) / V N c.z
  rw [B]
  exact le_of_eq (by ring)
end MidInput
end SpectralChen.Resolvent.Finite
namespace ChenTent.Late.Sharp
open Real
variable {a R : ℝ}
theorem scaled_bound (he : Envelope (fun x => (H a x : ℂ)) R) (N : ℕ) (hn : 0 < N) :
    Envelope (fun x => (H a (x/N):ℂ)) (√N*R) := by
  simp_rw [div_eq_inv_mul]
  exact he.scale (Nat.cast_pos.mpr hn)
end ChenTent.Late.Sharp
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory ChenTent.Late SpectralChen.Intervals.Fourier
variable {N d : ℕ} (c : Cell) {D J B₁ : ℝ}
set_option maxHeartbeats 5000000 in
theorem tKernel_energy_of_envelope (ha : Band (alpha N)) {R : ℝ} (_hR : 0 ≤ R)
    (hbound : Envelope (fun x => (H (alpha N) x : ℂ)) R) (hn : 0 < N) {K : ℝ → ℝ} (hK : Continuous K)
    (hi : Integrable (fun τ => K τ ^ 2 * (τ^2 + 15/4)⁻¹)) :
    Integrable (fun τ => K τ ^ 2 * ‖tTransform N τ‖) ∧
    tEnergy N K ≤ (√(N:ℝ)*R) * ((1 / (2*π)) * ∫ τ, K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
  have hl : Integrable (tTransform N) := by
    have h := (tConvergence_of hn ha).vertical
    unfold Complex.VerticalIntegrable at h
    unfold tTransform line
    convert h using 1
  have hu (τ : ℝ) :
      ‖K τ ^ 2 * ‖tTransform N τ‖‖ ≤ (√(N:ℝ)*R) * (K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((Sharp.scaled_bound hbound N hn).bound τ) (sq_nonneg _)
  have ht := (hi.const_mul (√(N:ℝ)*R)).mono'
    ((hK.pow 2).aestronglyMeasurable.mul hl.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hu)
  refine ⟨ht,?_⟩
  have hb := integral_mono ht (hi.const_mul (√(N:ℝ)*R)) (fun τ => (le_abs_self _).trans (hu τ))
  rw [integral_const_mul] at hb
  rw [tEnergy,mul_left_comm (√(N:ℝ)*R)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
set_option maxHeartbeats 5000000 in
theorem tT8_T9_of_envelope (ha : Band (alpha N)) {R : ℝ} (hR : 0 ≤ R)
    (hbound : Envelope (fun x => (H (alpha N) x : ℂ)) R) (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.tL N (residue N d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * ((√(N:ℝ)*R) * Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := tKernel_energy_of_envelope ha hR hbound hn (Moment.major_continuous _ _) h.1
  have hl : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major (B₁+J*log d) J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ d)
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [mul_le_mul_of_nonneg_left hlog hj]
  refine (c.tIntegrated ha hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (by positivity)))
    (by unfold cost; positivity)
end SpectralChen.Intervals.Rows.Ordered.Cell
namespace ChenTent.Late.Sharp
section
open Real SpectralChen.Intervals.Rows.Ordered.Cell
open scoped ComplexConjugate
variable {a b : ℝ}
def size (b : ℝ) : ℝ := b*√b
def rot (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
def freq (a : ℝ) : ℝ := log (1-a)-log (1-2*a)
def pair (a t : ℝ) : ℂ := piece (1-a) t - 2 * piece (1-2*a) t
theorem rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  rw [rot,rot,rot,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem rot_norm (x : ℝ) : ‖rot x‖ = 1 := by simp [rot,Complex.norm_exp]
theorem power_phase (hb : 0 < b) (t : ℝ) :
    power b t = (size b:ℂ) * rot (t * log b) := by
  rw [size,←power_zero hb,power,power,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hb).ne'),
    ←Complex.ofReal_log (inv_pos.mpr hb).le, log_inv,rot,mul_assoc,←Complex.exp_add]
  congr 2
  simp [line]
  ring
theorem pair_phase (ha : Band a) (t : ℝ) :
    ‖pair a t‖ =
      ‖((size (1-a) : ℝ):ℂ) * rot (t*freq a) * factor (1-a) t -
        ((2*size (1-2*a):ℝ):ℂ) * factor (1-2*a) t‖ := by
  have h₁ := power_phase (by linarith only [ha.hi] : 0 < 1-a) t
  have h₂ := power_phase (by linarith only [ha.hi] : 0 < 1-2*a) t
  rw [pair,piece,piece,h₁,h₂]
  rw [show t*log (1-a)=t*freq a+t*log (1-2*a) by unfold freq;ring,rot_add]
  have hs (z : ℂ) : ‖z‖ = ‖rot (t * log (1-2*a)) * z‖ := by rw [norm_mul,rot_norm,one_mul]
  conv_rhs => rw [hs]
  congr 1
  push_cast
  ring
theorem sub_sq (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x * conj y).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
theorem cross (A B a t x : ℝ) :
    (((A:ℂ) * rot x * factor (1-a) t) *
      conj ((B:ℂ) * factor (1-2*a) t)).re =
      A * B * ((4+3*a+2*a^2*(1/4+t^2))*cos x+2*a*t*sin x) := by
  rw [rot,Complex.exp_ofReal_mul_I]
  simp [factor,line,Complex.mul_re,Complex.mul_im]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,Complex.ofReal_re]
  ring
set_option maxHeartbeats 5000000 in
theorem pair_square (ha : Band a) (t : ℝ) :
    let A := size (1-a)
    let B := 2*size (1-2*a)
    let T := 1/4 + t^2
    let L := 4+3*a+2*a^2*T
    let x := |t| * freq a
    ‖pair a t‖^2 =
      A^2*(4+2*a+a^2*T) + B^2*(4+4*a+4*a^2*T) + 2*A*B*L -
      2*A*B*L*(1+cos x) - 2*A*B*(2*a)*|t| * sin x := by
  intro A B T L x
  rw [pair_phase ha,sub_sq,cross,norm_mul,norm_mul ((2*size (1-2*a):ℝ):ℂ),
    norm_mul _ (rot _),rot_norm,mul_one,Complex.norm_real,Complex.norm_real,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,factor_sq,factor_sq]
  have he : cos (t*freq a) = cos x ∧ t*sin (t*freq a) = |t| * sin x := by
    unfold x
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]; simp
    · rw [abs_of_nonpos h,neg_mul,cos_neg,sin_neg,neg_mul_neg]; simp
  rw [he.1, mul_assoc (2*a) t,he.2]
  unfold T L A B
  ring
end
section
open Real
variable {a t : ℝ}
section
def low (t : ℝ) := 3.1415-0.4055*t
def high (t : ℝ) := 3.1416-0.405*t
def dcos (t : ℝ) := low t ^ 2 / 2 - high t ^ 4 / 24
def dsin (t : ℝ) := low t - high t ^ 3 / 6
set_option maxHeartbeats 5000000 in
theorem freq_bounds (ha : Band a) : 0.405 ≤ freq a ∧ freq a ≤ 0.4055 := by
  have h₁ : 0 < 1-a := by linarith only [ha.hi]
  have h₂ : 0 < 1-2*a := by linarith only [ha.hi]
  have h₃ := div_pos h₁ h₂
  rw [freq,←log_div h₁.ne' h₂.ne',le_log_iff_exp_le h₃,log_le_iff_le_exp h₃]
  constructor
  · have h : exp 0.405 ≤ 1.4995 := by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    exact h.trans ((le_div_iff₀ h₂).mpr (by linarith only [ha.lo]))
  · have h : 1.5 ≤ exp 0.4055 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    exact ((div_le_iff₀ h₂).mpr (by linarith only [ha.hi])).trans h
set_option maxHeartbeats 5000000 in
theorem trig (ha : Band a) (hl : 3.5 ≤ t) (hu : t ≤ 7.74) :
    dcos t ≤ 1 + cos (t*freq a) ∧ dsin t ≤ sin (t*freq a) ∧
      0 ≤ sin (t*freq a) := by
  let Y := π - t*freq a
  have ht : 0 < t := by linarith
  have hp : 0 ≤ low t := by unfold low; linarith
  have h₁ : low t ≤ Y := by
    unfold low Y
    linarith only [Real.pi_gt_d4,mul_le_mul_of_nonneg_left (freq_bounds ha).2 ht.le]
  have h₂ : Y ≤ high t := by
    unfold high Y
    linarith only [Real.pi_lt_d4,mul_le_mul_of_nonneg_left (freq_bounds ha).1 ht.le]
  have h₀ := hp.trans h₁
  have h₃ : Y ≤ 2 := by unfold high at h₂; linarith
  have hy : 0 ≤ t*freq a := mul_nonneg ht.le (by linarith only [(freq_bounds ha).1])
  refine ⟨?_,?_,Real.sin_nonneg_of_nonneg_of_le_pi hy (sub_nonneg.mp h₀)⟩
  · have h : 0 ≤ Y/2-(Y/2)^3/6 := by
      have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₃ 2) h₀
      linarith only [h₀,h']
    have hs := pow_le_pow_left₀ h (Real.sin_ge_sub_cube (by linarith)) 2
    have hc : 1 + cos (t*freq a) = 2*(sin (Y/2))^2 := by
      have hh := cos_two_mul (Y/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
      rw [show Y = π - t*freq a from rfl,cos_pi_sub] at hh
      unfold Y
      linarith only [hh,sin_sq_add_cos_sq ((π-t*freq a)/2)]
    rw [hc,dcos]
    linarith only [hs,pow_le_pow_left₀ hp h₁ 2,pow_le_pow_left₀ h₀ h₂ 4,sq_nonneg (Y^3)]
  · have hs := Real.sin_ge_sub_cube h₀
    have he : sin Y = sin (t*freq a) := Real.sin_pi_sub _
    rw [he] at hs
    unfold dsin
    linarith only [hs,h₁,pow_le_pow_left₀ h₀ h₂ 3]
end
section
def estimate (t : ℝ) :=
  let T := 1/4+t^2
  0.64954^2 * (4.5 + 0.0625*T) + 0.70716^2 * (5+0.25*T) +
  0.9187*(4.75+0.125*T) - 0.9185*(4.7499+0.12499*T)*dcos t -
  0.9185*0.4999*t*dsin t
set_option maxHeartbeats 5000000 in
theorem polynomial (hl : 3.5 ≤ t) (hu : t ≤ 7.74) :
    estimate t ≤ 0.6557^2*(1/4+t^2) - 2*0.6557*0.4194 := by
  simp only [estimate,dcos,dsin,low,high]
  rcases le_total t 7 with ht|ht
  ·
    have hp : 0 ≤ t-3.5 := by linarith
    have hq : 0 ≤ 7-t := by linarith
    linarith only [show 0 ≤ (t-3.5)^0*(7-t)^6 by positivity,
      show 0 ≤ (t-3.5)^1*(7-t)^5 by positivity,
      show 0 ≤ (t-3.5)^2*(7-t)^4 by positivity,
      show 0 ≤ (t-3.5)^3*(7-t)^3 by positivity,
      show 0 ≤ (t-3.5)^4*(7-t)^2 by positivity,
      show 0 ≤ (t-3.5)^5*(7-t)^1 by positivity,
      show 0 ≤ (t-3.5)^6*(7-t)^0 by positivity]
  ·
    have hp : 0 ≤ t-7 := by linarith
    have hq : 0 ≤ 7.74-t := by linarith
    linarith only [show 0 ≤ (t-7)^0*(7.74-t)^6 by positivity,
      show 0 ≤ (t-7)^1*(7.74-t)^5 by positivity,
      show 0 ≤ (t-7)^2*(7.74-t)^4 by positivity,
      show 0 ≤ (t-7)^3*(7.74-t)^3 by positivity,
      show 0 ≤ (t-7)^4*(7.74-t)^2 by positivity,
      show 0 ≤ (t-7)^5*(7.74-t)^1 by positivity,
      show 0 ≤ (t-7)^6*(7.74-t)^0 by positivity]
end
end
section
open Real SpectralChen.Intervals.Rows.Ordered.Cell
variable {a t : ℝ}
section
set_option maxHeartbeats 5000000 in
theorem pair_major (ha : Band a) (hl : 3.5 ≤ |t|) (hu : |t| ≤ 7.74) :
    ‖pair a t‖^2 ≤ estimate |t| := by
  let A := size (1-a)
  let B := 2*size (1-2*a)
  let T := 1/4+t^2
  let L := 4+3*a+2*a^2*T
  let x := |t| * freq a
  have h₀ := ha.pos
  have hp : 0 ≤ T := by unfold T; positivity
  have ha₁ : 0.64951 ≤ A := size_lower (by norm_num : (0:ℝ)<0.75)
    (by linarith only [ha.hi]) (by norm_num)
  have ha₂ : A ≤ 0.64954 := size_one ha
  have hb₁ : 0.7071 ≤ B := by
    have hb : 0.35355 ≤ size (1-2*a) := size_lower (by norm_num : (0:ℝ)<0.5)
      (by linarith only [ha.hi]) (by norm_num)
    unfold B; linarith only [hb]
  have hb₂ : B ≤ 0.70716 := by
    have hb : size (1-2*a) ≤ 0.35358 := size_two ha
    unfold B; linarith only [hb]
  have hA : 0 ≤ A := by linarith
  have hB : 0 ≤ B := by linarith
  have hab₁ : 0.9185 ≤ 2*A*B := by
    linarith only [mul_le_mul ha₁ hb₁ (by norm_num) hA]
  have hab₂ : 2*A*B ≤ 0.9187 := by
    linarith only [mul_le_mul ha₂ hb₂ hB (by norm_num)]
  have hlo := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha.lo 2) hp
  have hhi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le ha.hi 2) hp
  have h₁ : 4+2*a+a^2*T ≤ 4.5+0.0625*T := by linarith only [hhi,ha.hi]
  have h₂ : 4+4*a+4*a^2*T ≤ 5+0.25*T := by linarith only [hhi,ha.hi]
  have h₃ : L ≤ 4.75+0.125*T := by unfold L; linarith only [hhi,ha.hi]
  have h₄ : 4.7499+0.12499*T ≤ L := by unfold L; linarith only [hlo,ha.lo,hp]
  have hh := trig ha hl hu
  have hc : 0.9185*(4.7499+0.12499*T)*dcos |t| ≤ 2*A*B*L*(1+cos x) :=
    (mul_le_mul_of_nonneg_left hh.1 (by positivity : 0 ≤ 0.9185*(4.7499+0.12499*T))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hab₁ h₄ (by positivity) (by positivity))
        (by linarith only [neg_one_le_cos x] : 0 ≤ 1+cos x))
  have hs : 0.9185*0.4999* |t| * dsin |t| ≤ 2*A*B*(2*a)* |t| * sin x :=
    (mul_le_mul_of_nonneg_left hh.2.1 (by positivity : 0 ≤ 0.9185*0.4999* |t|)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hab₁ (show 0.4999 ≤ 2*a by linarith only [ha.lo])
          (by norm_num) (by positivity)) (abs_nonneg t)) hh.2.2)
  rw [pair_square ha]
  simp only [estimate,sq_abs]
  refine sub_le_sub (sub_le_sub ?_ hc) hs
  exact add_le_add (add_le_add
    (mul_le_mul (pow_le_pow_left₀ hA ha₂ 2) h₁ (by positivity) (by norm_num))
    (mul_le_mul (pow_le_pow_left₀ hB hb₂ 2) h₂ (by positivity) (by norm_num)))
    (mul_le_mul hab₂ h₃ (by positivity) (by norm_num))
end
section
set_option maxHeartbeats 5000000 in
theorem high_bound (ha : Band a) (ht : 7.74^2 ≤ t^2) :
    ‖total a t‖ ≤ 4 * (3*a^2) * ‖line t‖ := by
  have ht₁ := piece_bound (by linarith only [ha.hi] : 0 < 1-a)
    (by linarith only [ha.lo]) (show 1-(1-a) ≤ 0.25 by linarith only [ha.hi])
    (size_one ha) (by norm_num : (0:ℝ) ≤ 0.370546) (by norm_num) ht (by norm_num)
  have ht₂ := piece_bound (by linarith only [ha.hi] : 0 < 1-2*a)
    (by linarith only [ha.lo]) (show 1-(1-2*a) ≤ 0.5 by linarith only [ha.hi])
    (size_two ha) (by norm_num : (0:ℝ) ≤ 0.577162) (by norm_num) ht (by norm_num)
  have ht₃ := piece_bound (by linarith only [ha.hi] : 0 < 1-3*a)
    (by linarith only [ha.lo]) (show 1-(1-3*a) ≤ 0.75 by linarith only [ha.hi])
    (size_three ha) (by norm_num : (0:ℝ) ≤ 0.808658) (by norm_num) ht (by norm_num)
  unfold total
  refine (norm_sub_le _ _).trans ((add_le_add ht₁ (norm_sub_le _ _)).trans ?_)
  rw [norm_mul,Complex.norm_ofNat]
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha.lo 2)
    (norm_nonneg (line t))
  linarith only [ht₂,ht₃,hs,norm_nonneg (line t)]
set_option maxHeartbeats 5000000 in
theorem third (ha : Band a) (t : ℝ) :
    ‖piece (1-3*a) t‖ * ‖line t‖ ≤ 0.0942 * ‖line t‖^2 + 0.4194 := by
  have hp : 0 < 1-3*a := by linarith only [ha.hi]
  have hf : ‖factor (1-3*a) t‖^2 ≤ 0.5625 * ‖line t‖^2 + 5.5 := by
    rw [factor_sq,line_sq]
    have hu : 1-(1-3*a) ≤ 0.75 := by linarith only [ha.hi]
    have hl : 0 ≤ 1-(1-3*a) := by linarith only [ha.lo]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2)
      (by positivity : (0:ℝ) ≤ 1/4+t^2),hu]
  rw [piece,norm_mul,norm_power hp]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (size_three ha)
    (norm_nonneg (factor (1-3*a) t))) (norm_nonneg (line t))
  linarith only [h,hf,sq_nonneg (‖factor (1-3*a) t‖-0.82*‖line t‖),sq_nonneg ‖line t‖]
set_option maxHeartbeats 5000000 in
theorem middle_bound (ha : Band a) (hl : 3.5 ≤ |t|) (hu : |t| ≤ 7.74) :
    ‖total a t‖ ≤ 4 * (3*a^2) * ‖line t‖ := by
  have h := (pair_major ha hl hu).trans (polynomial hl hu)
  rw [sq_abs,←line_sq] at h
  have hh : ‖pair a t‖ * ‖line t‖ ≤ 0.6557 * ‖line t‖^2 - 0.4194 := by
    linarith only [h,sq_nonneg (‖pair a t‖-0.6557*‖line t‖)]
  have hb : ‖total a t‖ ≤ ‖pair a t‖ + ‖piece (1-3*a) t‖ := by
    rw [show total a t = pair a t + piece (1-3*a) t by unfold total pair;ring]
    exact norm_add_le _ _
  have hp := norm_pos_iff.mpr (line_ne t)
  apply le_of_mul_le_mul_right _ hp
  have ha' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha.lo 2)
    (sq_nonneg ‖line t‖)
  linarith only [mul_le_mul_of_nonneg_right hb hp.le,hh,third ha t,ha',sq_nonneg ‖line t‖]
theorem envelope4 (ha : Band a) : Envelope (fun x => (H a x : ℂ)) 4 := by
  refine ⟨(envelope_H ha).decay,fun t => ?_⟩
  rcases le_total |t| 3.5 with hl|hl
  · refine (low_mass ha t).trans ?_
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hs
    linarith only [hs]
  apply from_total ha (by norm_num)
  rcases le_total |t| 7.74 with hu|hu
  · exact middle_bound ha hl hu
  · have ht := pow_le_pow_left₀ (by norm_num) hu 2
    rw [sq_abs] at ht
    exact high_bound ha ht
end
end
end ChenTent.Late.Sharp
namespace SpectralChen
namespace Intervals.Rows.Ordered.Cell
open Real ChenTent.Late
variable {N d : ℕ} (c : Cell) {D J B₁ : ℝ}
theorem tT8_T9_four (ha : Band (alpha N)) (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.tL N (residue N d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * ((√(N:ℝ)*4) * Moment.price (B₁+J*log d) J) :=
  c.tT8_T9_of_envelope ha (by norm_num) (Sharp.envelope4 ha)
    hn hz hD hY hd hc hj hb ht
end Intervals.Rows.Ordered.Cell
namespace Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t : ℝ}
def midKernel (c : Cell) (N : ℕ) (H S : ℝ) (d : ℕ) := 4 * kernel c N H S d
theorem mid_kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) :
    ModulusCost (midKernel c N H S) := by
  have h := kernel_cost c N S hH
  refine ⟨fun d => mul_nonneg (by norm_num) (h.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (h.down p d hp) (by norm_num), ?_⟩
  intro p d hp
  unfold midKernel
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hp) (by norm_num)
theorem mid_payment (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : 4*m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * midKernel c N H S d / M) ≤ debit H S G m y := by
  have hx := kernel_payment (S:=S) hn hd hH ht hm
    (show m ≤ M/4 by rw [le_div_iff₀ (by norm_num),mul_comm]; exact hM) hg hk
  refine le_trans (le_of_eq ?_) hx
  have hm' : 0 < M := by linarith only [hm,hM]
  unfold midKernel
  field_simp
open SpectralChen.Intervals SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem mid_kernel_T9 (hL : 250 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (ht : c.T5 d 0.5 0.60) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      midKernel c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hm := c.tT8_T9_four (ChenTent.Late.band (ChenTent.Late.Mid.large_nat hL)) hn hz hD hY hd hc (by norm_num) (by norm_num) ht
  have hmo : Moment.price (0.60+0.5*log d) 0.5 ≤ moment H := by
    have he : 0.60+0.5*log d ≤ 0.60+0.5*(H/2) := by linarith
    have hh := pow_le_pow_left₀ (by linarith only [log_natCast_nonneg d]) he 2
    unfold moment Moment.price
    linarith
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans 4 * ((3*c.b/(2*√(N:ℝ))) * Moment.price (0.60+0.5*log d) 0.5 * c.cost N d)
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.60+0.5*log d) 0.5 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r
set_option maxHeartbeats 5000000 in
theorem product_cost (hL : 250 ≤ log N) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (midKernel c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [tReflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact mid_kernel_T9 hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem update (hL : 250 ≤ log N) (hM : 4*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * midKernel c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mid_payment (S:=S) h.positive hd hH r.time r.positive hM r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.product_cost r hL he)
    (mid_kernel_cost _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu
end MidInput
variable {U : Bounds}
theorem mid_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
    (hL : 250 ≤ log N) (hM : 4*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.update r hL hM he hc)
end
end Resolvent.Finite
end SpectralChen
namespace SignedReflection
namespace Reciprocal.S09.Middle
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
structure Scene (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 250 ≤ log N
  top : c.b = log N
  width : c.h = 1/64
  start : 0.089 * log N ≤ c.Z
  stop : c.Z ≤ 0.1 * log N
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.12 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ 1.4 := by
  have hL := d.large
  have ha : 22 ≤ 0.089*log N := by linarith
  have hb : 0.089*log N ≤ log N/3 := by linarith
  have h₁ := SignedReflection.Reciprocal.t2 G (by linarith : 15 ≤ 0.089*log N) hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Mid.short_interval c d.top d.start
        (by linarith [d.floor,d.width]) hp
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp₀).mp hz).le,(log_le_iff_le_exp hp₀).mp hu⟩)
  have h₂ : log (log N/3 / (0.089*log N)) ≤ log ((2:ℝ)^2) := by
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  unfold Fourier.mass
  linarith only [h₁,h₂,Real.log_two_lt_d9,ChenTent.Medium.endpoint ha,
    ChenTent.Medium.endpoint (ha.trans hb)]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) : MidInput c N (P ξ) (S09.scale N c) 0.2832 := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Mid.large_nat hL; omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],by norm_num,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,S09.scale_pos G c hz N,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · rw [mul_comm]
    exact ChenTent.Late.Mid.cell_main G hL c d.top d.start d.floor
  · exact reflected_survival d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
      hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
      (fun _ => Grid.mem_P_seven hz)
set_option maxHeartbeats 5000000 in
lemma quote (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hM : 4*val z.m ≤ 0.2832) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) 0.2832 := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ e.hm (by linarith [e.hm])
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    linarith only [e.gap,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (terminal z true (depth z) t).u k
set_option maxHeartbeats 5000000 in
theorem reflected {R : ℕ} (G : GRH) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hM : 4*val z.m ≤ 0.2832) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      1.001*0.743/0.738*0.2832*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 19 ≤ (t:ℝ)/z.K := by linarith only [d.large,d.early]
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hz : 9.875 ≤ c.Z := by linarith only [d.large,d.start]
  have h := d.input G
  have p := d.quote G e hl hu hy hS hM
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (S09.scale N c)) (0.2832/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    mid_reflected_head h p d.large hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (by norm_num : (0:ℝ) < 0.2832/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.mid_triple_bound hn d.large d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (S09.scale_ratio G c hz hξ (by norm_num) (val_nonneg _) N)
end
end Reciprocal.S09.Middle
namespace Packets.HalfLine
section
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q d : ℕ}
open High
private def tWins (N : ℕ) :=
  (ChenMiddle.middle N).filter (fun n => n.Prime ∧ ChenMiddle.pair (N-n))
private lemma tWins_mem (hn : 4 ≤ N) {n : ℕ}
    (ht : n ∈ rows .first N (halfZ N)) (hw : Cell.tWeight N n ≠ 0)
    (hg : good (N-n)) : n ∈ tWins N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  have hT : ChenTent.tent (N/4) n ≠ 0 := fun h => hw (by simp [Cell.tWeight,h])
  obtain ⟨_,h₁,h₂⟩ := ChenTent.in_central hn hT
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁,h₂,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
set_option maxHeartbeats 5000000 in
theorem tNet_to_count (hn : 4 ≤ N) :
    tS N 1 - tDebit N - Cell.tTripleWeight N (halfZ N) (halfY N) ≤
      (ChenMiddle.count N:ℝ) * (2*log N/3) := by
  have hL := log_natCast_nonneg N
  let r := rows .first N (halfZ N)
  calc
    _ ≤ ∑ n ∈ r, if n ∈ tWins N then 2*log N/3 else 0 := by
      rw [tS,tDebit_exact,Cell.tTripleWeight,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := Cell.tWeight_nonneg hn n
      by_cases hu : n ∈ tWins N
      · rw [ite_eq_left hu]
        apply le_trans _ (t_cap hn h)
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : Cell.tWeight N n = 0
      · simp [h0]
      have hh : 2 ≤ ordinary .first N (halfZ N) (halfY N) (N-n) +
          extra .first (halfY N) (N-n) := by
        by_contra! hbad
        exact hu (tWins_mem hn h h0 (positive_row (cut_tail hn) h hbad))
      simp only [extra,loss,reduceCtorEq,false_and,ite_false,add_zero] at hh
      have hh' : (2:ℝ) ≤ (ordinary .first N (halfZ N) (halfY N) (N-n):ℝ) +
          (triples (halfY N) (N-n):ℝ) := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ tWins N) ⊆ tWins N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
end
namespace TFinite
section
open SpectralChen.Intervals.Rows hiding Bounds
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
def tS (N : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ rows .first N z, if q ∣ N-n then Cell.tWeight N n else 0
def tDebit (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ band N z y, tS N z q) / 2 +
  (∑ q ∈ band N z y, tS N z (sq q)) / 2 +
  ∑ q ∈ outer N y, tS N z (sq q)
def average (N q : ℕ) : Average :=
  weightedRows N (range N) id fun n =>
    if q ∣ N-n then (ChenTent.clean N (N/4) n / 3) / ((N:ℝ)/6) else 0
def data (N q : ℕ) (z : ℝ) (P : List ℕ) : Sample :=
  ⟨N,q,false,0,V N z / v (P ++ seven),average N q,primeReference P q,P⟩
end
section
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
section
variable {N q d : ℕ} {z y Z Y : ℝ}
lemma tS_nonneg (hn : 4 ≤ N) (q : ℕ) : 0 ≤ tS N z q :=
  sum_nonneg fun _ _ => ite_nonneg (Cell.tWeight_nonneg hn _) le_rfl
lemma t_sum_S (N : ℕ) (s : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ s, tS N z (d q)) =
    ∑ t ∈ rows .first N z, Cell.tWeight N t * hits s d (N-t) := by
  unfold tS hits
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole,mul_sum]
  simp
lemma tDebit_exact (N : ℕ) : tDebit N z y =
    ∑ n ∈ rows .first N z,
      Cell.tWeight N n * (ordinary .first N z y (N-n):ℝ) / 2 := by
  have h := t_sum_S (z:=z) N (band N z y) id
  simp only [id_eq] at h
  rw [tDebit,h,t_sum_S,t_sum_S]
  simp only [ordinary,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sum_div,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring
lemma t_active (N : ℕ) :
    (∑ q ∈ band N z y, tS N z q) = ∑ q ∈ activeBand N z y, tS N z q := by
  rw [activeBand,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hd : q ∣ N
  · rw [ite_eq_right (not_not.mpr hd)]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨hl,_,hc,_⟩ := mem_rows.mp ht
    have hp := (mem_filter.mp (mem_filter.mp hq).1).2.1
    exact ite_eq_right (fun h => tNoCommon hl hc hp h hd)
  · rw [ite_eq_left hd]
lemma t_cap {n : ℕ} (hn : 4 ≤ N) (ht : n ∈ rows .first N z) :
    Cell.tWeight N n ≤ 2 * log N / 3 := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  have hh := t_prime_clean_bound hn hl
  rw [ChenTent.clean,ite_eq_left ⟨hp,hc⟩,ChenTent.raw,
    ArithmeticFunction.vonMangoldt_apply_prime hp] at hh
  rw [Cell.tWeight,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by norm_num)
set_option maxHeartbeats 5000000 in
lemma t_cap_d (hn : 4 ≤ N) (hd : 0 < d) :
    tS N z d ≤ ((N:ℝ)/d) * (2 * log N / 3) := by
  let s := (rows .first N z).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : t < N ∧ d ∣ N-t :=
    ⟨(mem_rows.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
      · intro t h
        obtain ⟨hl,he⟩ := ht t h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-t) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  rw [tS,←sum_filter]
  have hL := log_natCast_nonneg N
  calc
    _ ≤ ∑ _t ∈ s, 2 * log N/3 := sum_le_sum fun t h => t_cap hn (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
lemma tSquare_piece (hn : 4 ≤ N) (hp : q.Prime) :
    tS N z (sq q) ≤
      (N:ℝ) * (2*log N/3) * (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  have h : 1/(q:ℝ)^2 ≤ 1/((q:ℝ)-1)-1/(q:ℝ) := by
    field_simp
    linarith
  have hL := log_natCast_nonneg N
  apply (t_cap_d (z:=z) hn (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow,show (N:ℝ)/(q:ℝ)^2 * (2*log N/3) =
      (N:ℝ)*(2*log N/3)*(1/(q:ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end
section
variable {z y : ℝ} {N : ℕ}
private def tWins (N : ℕ) :=
  (ChenMiddle.middle N).filter (fun n => n.Prime ∧ ChenMiddle.pair (N-n))
private lemma tWins_mem (hn : 4 ≤ N) {n : ℕ}
    (ht : n ∈ rows .first N z) (hw : Cell.tWeight N n ≠ 0)
    (hg : good (N-n)) : n ∈ tWins N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  have hT : ChenTent.tent (N/4) n ≠ 0 := fun h => hw (by simp [Cell.tWeight,h])
  obtain ⟨_,h₁,h₂⟩ := ChenTent.in_central hn hT
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁,h₂,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
set_option maxHeartbeats 5000000 in
theorem tNet_to_count (hn : 4 ≤ N) (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3) :
    tS N z 1 - tDebit N z y - Cell.tTripleWeight N z y ≤
      (ChenMiddle.count N:ℝ) * (2*log N/3) := by
  have hL := log_natCast_nonneg N
  let r := rows .first N z
  calc
    _ ≤ ∑ n ∈ r, if n ∈ tWins N then 2*log N/3 else 0 := by
      rw [tS,tDebit_exact,Cell.tTripleWeight,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := Cell.tWeight_nonneg hn n
      by_cases hu : n ∈ tWins N
      · rw [ite_eq_left hu]
        apply le_trans _ (t_cap hn h)
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : Cell.tWeight N n = 0
      · simp [h0]
      have hh : 2 ≤ ordinary .first N z y (N-n) +
          extra .first y (N-n) := by
        by_contra! hbad
        exact hu (tWins_mem hn h h0 (positive_row hc h hbad))
      simp only [extra,loss,reduceCtorEq,false_and,ite_false,add_zero] at hh
      have hh' : (2:ℝ) ≤ (ordinary .first N z y (N-n):ℝ) +
          (triples y (N-n):ℝ) := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ tWins N) ⊆ tWins N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
end
section
def zP3 (z : OpeningGroup) : OpeningGroup := {z with H := 3*z.H}
def Header3 (z : OpeningGroup) : Prop :=
  Head 1.0005 (1/z.K) z.H (6*z.H) (primePrice (1/z.K) (3*z.H))
    opening (view z.n 1.0005 ((zP3 z).initial false))
def Transfer3 (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (W : Bounds) : Prop :=
  ∀ {q b : ℕ}, Base N q b (exp Z) (P Z) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 ((zP3 z).initial false)) →
    Cap (data N q (exp Z) (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W
structure Fact3 (N : ℕ) (r : Row) (z : OpeningGroup) : Prop where
  head : Header3 z
  transfer : Transfer3 N (r.iz/128) (r.lo/256) z (ordinaryReading r (zP3 z))
  band : r.lower z < r.upper z
  fits : r.k z < z.n
  anti : antiCheck z.n (r.one (zP3 z)) = true
structure Ordinary3 (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (W : Bounds) : Prop where
  geo : Corrections.Geometry N Z Y
  even : Even N
  grh : GRH
  positive : 0 < z.K
  head : Header3 z
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer3 N Z t z W
end
section
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.S09 (depth)
variable {z : OpeningGroup} {r : Row} {R N : ℕ}
set_option maxHeartbeats 5000000 in
theorem verified_header3 (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : (zP3 z).verified false = true) : Header3 z := by
  have hT := tables_spec ht
  have hcheck := (Bool.and_eq_true _ _ |>.mp hv).1
  have hsmall : (zP3 z).seed false < lim := by
    have h := (z.valid_spec hvalid).2.2.2.2.2.1
    change 13*z.H*SpectralChen.Lanes.S < lim at h
    change 2*(3*z.H)*SpectralChen.Lanes.S < lim
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have hseed : 6*(z.H:ℝ) ≤ val ((zP3 z).seed false) := by
    rw [OpeningGroup.seed_val]
    simp only [zP3,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hprice : primePrice (1/z.K) (3*z.H) =
      primePrice (1/z.K) ((zP3 z).H:ℝ) := by simp [zP3]
  unfold Header3
  rw [hprice]
  exact ((zP3 z).check_ok false _ _ hcheck).1.head (major_prime _ _) hT (by decide)
    hsmall (by norm_num) (OpeningGroup.cap_le false) hseed (z.covers_range hvalid hT)
set_option maxHeartbeats 5000000 in
theorem verified_transfer3 (G : GRH) (hv : (zP3 z).verified false = true)
    (ha : accept (zP3 z) false (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hf : r.k z < z.n) :
    Transfer3 N (r.iz/128) (r.lo/256) z (ordinaryReading r (zP3 z)) := by
  intro q b _ h₀ hc
  have hK := hr.hk
  have he : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := hr.z_eq.symm
  have hZ := hr.zmin
  have hR : firstBin z.K ≤ r.lower z := by
    have hz : (153:ℝ)/32 ≤ (r.lower z:ℝ)/z.K := by linarith only [he,hZ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hz
    have hh : z.K*153 ≤ r.lower z*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
    unfold firstBin
    exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
  have hmax : ∀ k : ℕ, k*(1/(z.K:ℝ)) ≤ (r.lo:ℝ)/128/2 → k < z.n := by
    intro k h
    have hk' : (k:ℝ)/z.K ≤ (r.k z:ℝ)/z.K := by
      change (k:ℝ)/z.K ≤ (↑(r.lo*z.K/256:ℕ):ℝ)/z.K
      rw [hr.i_eq]
      rw [←div_eq_mul_one_div] at h
      linarith only [h]
    have hle : k ≤ r.k z := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hk'
    exact hle.trans_lt hf
  have hce : OpeningGroup.capInt false < lim := by decide
  have hL : (0:ℝ) ≤ 1.0005 := by norm_num
  have hlen : lengthTo z.K (r.lower z) ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le false) hmax hR ha hlen hp
  have hodd : ∀ p ∈ P (r.iz/128) ++ seven, 3 ≤ p := fun _ h =>
    ((Grid.mem_P_seven hZ).mp h).2.1
  have hanti := anti_spec hL (Bool.and_eq_true _ _ |>.mp hv).2
  have h' := Covers.guarded (J:=[]) (B:=outerList (r.iz/128)) h₀ (by norm_num)
    (SpectralChen.Lanes.split hZ) hodd hc (view_valid _ hL _) hanti
    (fun p _ => shift_time hK p) (shift_sorted hZ _) hguard
    (transport_mass G hk hK hZ he hR) (by positivity) (by linarith)
  rw [← SpectralChen.Lanes.split hZ] at h'
  exact h'
theorem verified_fact3 (G : GRH) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : (zP3 z).verified false = true) (ha : accept (zP3 z) false (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Entry r z) (hb : r.lower z < r.upper z)
    (hf : r.k z < z.n) (hi : antiCheck z.n (r.one (zP3 z)) = true) : Fact3 N r z :=
  ⟨verified_header3 hvalid ht hv,verified_transfer3 G hv ha hl hp hk hr hf,hb,hf,hi⟩
end
end
end TFinite
end Packets.HalfLine
namespace Reciprocal.S09.Middle
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def limitCost (strong : Bool) : ℕ := if strong then 9925000 else 9998000
def paid (D X A Z K T : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(738*128*T) + 2*1001*743*2832*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(738*128*T))
theorem cost {D X A Z K T : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T b = true) :
    val D + units X / 2 +
      1.001*0.743/0.738*0.2832*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(738*128*T) + 2*1001*743*2832*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(738*128*T) := by exact_mod_cast hb
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00004)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*log N/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 15 ≤ c.Z := by linarith only [d.start,d.large]
  have hv : 0.738 / c.Z ≤ V N c.z := Product.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  have hv' : 0.738 ≤ V N c.z * (0.1*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    rw [Rows.B] at h
    norm_num [limitCost] at h
    apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
      mul_le_mul_of_nonneg_right h hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine.TFinite
section
abbrev Item := Row × ℕ
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 40000*z.m ≤ 2832*S) &&
  z.valid && z.certificate && (zP3 z).verified false &&
  accept (zP3 z) false (depth z) L && accept z true (depth z) R
def shape (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 250*128 ≤ r.lo ∧ 89*r.hi ≤ 1000*r.iz ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 3*r.hi*z.K ≤ 25*128*t ∧ 5*128*t ≤ r.lo*z.K)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (r.minus (zP3 z)) (r.debit (zP3 z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && shape z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (it.1.one (zP3 z)) && receipt z it.1 it.2 b
def reaches (stop : ℕ) : ℕ → List Item → Bool
  | l, [] => decide (stop ≤ l)
  | l, (r,_)::ys => decide (r.lo ≤ l) && reaches stop r.hi ys
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
set_option maxHeartbeats 5000000 in
lemma reaches_spec {stop l : ℕ} {xs : List Item} {x : ℝ}
    (h : reaches stop l xs = true) (ha : (l:ℝ)/128 ≤ x) (hb : x < (stop:ℝ)/128) :
    ∃ p ∈ xs, p.1.left ≤ x ∧ x ≤ (p.1.hi:ℝ)/128 := by
  induction xs generalizing l with
  | nil =>
    simp only [reaches,decide_eq_true_eq] at h
    exact False.elim (by
      have he : (stop:ℝ) ≤ l := by exact_mod_cast h
      linarith)
  | cons p ps ih =>
    obtain ⟨r,t⟩ := p
    simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : x ≤ (r.hi:ℝ)/128
    · exact ⟨(r,t),List.mem_cons_self,le_trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by norm_num)) ha,e⟩
    obtain ⟨p,hm,hp⟩ := ih h.2 (le_of_not_ge e)
    exact ⟨p,List.mem_cons_of_mem _ hm,hp⟩
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r z && shape z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (job (zP3 z) false).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((job (zP3 z) false).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (job (zP3 z) false).Point i x) (hq : (job z true).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (job (zP3 z) false).Point ((job (zP3 z) false).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 40000*z.m ≤ 2832*S) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : (zP3 z).verified false = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end Reciprocal.S09.Middle
end SignedReflection
namespace ChenTent
namespace Near
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
section
theorem inc (i : ℕ) (hL : 180 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem delta (hL : 180 ≤ L) (i : ℕ) :
    rate i * (log (edge L (i+1)/(0.089*L)) - log (edge L i/(0.089*L))) ≤ charge i := by
  have h0 : 0 < L := by linarith
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two]
set_option maxHeartbeats 5000000 in
lemma box (hL : 180 ≤ L) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    unit L q ≤ rate i * (1/(q:ℝ)) := by
  have hn : num i ≤ 999 := by unfold num; omega
  have hn' : num (i+1) ≤ 1000 := by unfold num; omega
  have h0 : 0 < L := by linarith
  have h₁ : 0 < L/3 := by linarith
  have hx : (num (i+1):ℝ) ≤ 1000 := by exact_mod_cast hn'
  have hq : log q ≤ L/3 := by
    unfold edge at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx h0.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - L/3)/(L/3) ≤ (↑(2000-num i:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub (show num i ≤ 2000 by omega),Nat.cast_ofNat,div_le_div_iff₀ h₁ (by norm_num)]
    unfold B
    unfold edge at hl
    linarith only [hl]
  have hp : 0 < (B L q - L/3)/(L/3) := div_pos (by unfold B; linarith) h₁
  have hg : log ((B L q - L/3)/(L/3)) ≤ (logval 1000 (2000-num i):ℝ)/D := by
    apply (log_le_log hp ht).trans
    simpa using logval_bound (a:=1000) (b:=2000-num i) (by decide) (by omega)
  have hd : (1:ℝ)/1000000000 ≤ (up D 1000000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=1000000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 1000000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (ChenTent.Medium.raw i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/1000000000) * 3000 ≤
      rate i * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [rate,←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ rate i := div_nonneg (Nat.cast_nonneg _) D_pos.le
  unfold unit
  rw [←div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
lemma endpoint {u : ℝ} (h : 16 ≤ u) : u * exp (-u/2) ≤ 0.0057 := by
  have hp : (2850:ℝ) ≤ exp 8 := by
    calc
      _ ≤ (2.71:ℝ)^8 := by norm_num
      _ ≤ (exp 1)^8 := by gcongr; linarith only [exp_one_gt_d9]
      _ = _ := by rw [←exp_nat_mul]; norm_num
  have hh : u / 16 ≤ exp (u/2-8) := by linarith [add_one_le_exp (u/2-8)]
  have he := mul_le_mul hp hh (by linarith) (exp_pos _).le
  rw [←exp_add,show 8+(u/2-8)=u/2 by ring] at he
  rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he,h]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma cost_near :
    rate 0 * 0.0014 + ∑ i ∈ range 733, charge i ≤ 0.5623 := by
  have ht : rate 0 ≤ 0.65 := by
    rw [rate,div_le_iff₀ D_pos]
    have hv : 100 * (ChenTent.Medium.raw 0:ℝ) ≤ 65 * D := by
      exact_mod_cast (show 100 * ChenTent.Medium.raw 0 ≤ 65 * D by decide +kernel)
    linarith only [hv]
  linarith only [price,ht]
end
section
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, unit L p
def spare (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.089*L)) + 0.0014 - mass L S i
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_pos (g : GRH) (hL : 180 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (i : ℕ) : 0 ≤ spare L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 16 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by
    rw [← start]
    exact monotone_nat_of_le_succ (fun k => inc k hL) (Nat.zero_le _)
  have hh := SignedReflection.Reciprocal.t2 g (by linarith : 15 ≤ 0.089*L) hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh,endpoint hu,endpoint (hu.trans hv)]
lemma box_sum (hL : 180 ≤ L) (hi : i < 733) (S : Finset ℕ) :
    target L S (i+1) - target L S i ≤ rate i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using box (q:=q) hL hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
set_option maxHeartbeats 5000000 in
lemma grid_step (g : GRH) (hL : 180 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (k : ℕ) (hk : k ≤ 733) :
    target L S k + rate k * spare L S k ≤
      rate 0 * 0.0014 + ∑ i ∈ range k, charge i := by
  induction k with
  | zero =>
    have he : under L S 0 = ∅ := by
      rw [under,start]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.089 * L ≠ 0 := by linarith
    simp [target,spare,mass,he,start,div_self hh]
  | succ k ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hi) (spare_pos g hL hs (k+1))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hL hi S,delta hL k]
theorem grid (g : GRH) (hL : 180 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, unit L q ≤ rate 0 * 0.0014 + ∑ i ∈ range 733, charge i := by
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := grid_step g hL hr 733 le_rfl
  have h := (le_add_of_nonneg_right (mul_nonneg (rate_pos _) (spare_pos g hL hr 733))).trans hm
  rwa [target,htt] at h
end
end Near
namespace Late.Near
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
section
set_option maxHeartbeats 5000000 in
lemma theta_flex_nat (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 54 ≤ u) (hN : log N ≤ 12*u) :
    0.999999 * exp u ≤ thetaN N (exp u) ∧ thetaN N (exp u) ≤ 1.000001 * exp u := by
  have he : (10:ℝ)^11 ≤ exp (54/2) := calc
    _ ≤ (2.7:ℝ)^26 := by norm_num
    _ ≤ (exp 1)^26 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(26:ℕ)*1) := (exp_nat_mul 1 26).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 54 ≤ 0.00000001 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00000025 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete N hn.ne' (exp u)
  have h₆ : 54 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,hN,exp_pos u]
lemma theta_flex (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 54 ≤ u) (hN : log N ≤ 12*u) (hx : exp u ≤ x) :
    0.999999 * x ≤ thetaN N x ∧ thetaN N x ≤ 1.000001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_flex_nat g N hn (hu.trans hlog) (by linarith)
set_option maxHeartbeats 5000000 in
theorem poly_flex (g : GRH) (m s : ℝ) (hy : exp 54 ≤ y) (hw : y ≤ w)
    (hR : w ≤ R) (hs : ∀ t ∈ Set.Icc y w, |slope R m s t| ≤ 3*b) :
    (∑ p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊, poly R m s p * thetaWeight 1 p)
      ≤ poly R m s w * thetaN 1 w - poly R m s y * thetaN 1 y +
        (errArea R m s b w - errArea R m s b y) := by
  have hy' := (exp_pos _).trans_le hy
  have hR' := (hy'.trans_le hw).trans_le hR
  have hc : ContinuousOn (slope R m s) (Set.Icc y w) := by unfold slope; fun_prop
  have hd : deriv (poly R m s) = slope R m s := funext fun t => (poly_deriv R m s t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy'.le hw
    (f := poly R m s) (fun t _ => (poly_deriv R m s t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope R m s t * thetaN 1 t) (Set.Icc y w) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy'.le hc.integrableOn_Icc
  have hj : (∫ t in Set.Ioc y w, -(slope R m s t * thetaN 1 t)) ≤
      errArea R m s b w - errArea R m s b y := by
    refine integral_le_diff (V := fun t => -slope R m s t*t+0.000003*b*R)
      hw hi.neg (by unfold slope; fun_prop) (fun t _ => errArea_deriv R m s b t) ?_
    intro t ht
    have hθ := theta_flex g 1 (by decide) (le_refl (54:ℝ)) (by norm_num)
      (hy.trans ht.1)
    have h₁ : |thetaN 1 t-t| ≤ 0.000001*R := abs_le.mpr (by
      constructor <;> linarith only [ht.2,hR,hθ.1,hθ.2])
    have h₂ := hs t ht
    have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)
    rw [← abs_mul] at h₃
    linarith only [(abs_le.mp h₃).1]
  rw [integral_neg] at hj
  rw [he]
  unfold thetaN at hj ⊢
  linarith only [hj]
set_option maxHeartbeats 5000000 in
theorem slab_flex (g : GRH) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp 56 ≤ R) :
    slab R b ≤ 2*b^3 + 0.000006*b^2*R := by
  have he : 4*exp 54 ≤ R := by
    refine le_trans ?_ hR
    have h₀ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have h₁ := mul_le_mul h₀ h₀ (by norm_num) (exp_pos _).le
    rw [← exp_add] at h₁
    exact (show 4*exp 54 ≤ exp (1+1)*exp 54 by
      linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos 54).le]).trans_eq
      (by rw [← exp_add]; norm_num)
  have h₁ := poly_flex (R:=R) (b:=b) (y:=R-3*b) (w:=R-2*b) g (3*b) (-1)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have h₂ := poly_flex (R:=R) (b:=b) (y:=R-2*b) (w:=R-b) g b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold poly errArea
  ring
end
section
lemma endpoint_near {u : ℝ} (h : 56 ≤ u) : u * exp (-u/2) ≤ 1/1000000000 := by
  have hp : (56000000000:ℝ) ≤ exp 28 := by
    calc
      _ ≤ (2.7:ℝ)^28 := by norm_num
      _ ≤ (exp 1)^28 := by gcongr; linarith only [exp_one_gt_d9]
      _ = _ := by rw [←exp_nat_mul]; norm_num
  have hh : u / 56 ≤ exp (u/2-28) := by linarith [add_one_le_exp (u/2-28)]
  have he := mul_le_mul hp hh (by linarith) (exp_pos _).le
  rw [←exp_add,show 28+(u/2-28)=u/2 by ring] at he
  rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he]
def kappa : ℝ := 1 + 1.4/120
def test (a R : ℝ) (p : ℕ) := kappa * (H a (p/R)*thetaWeight 1 p)
theorem test_zero (ha : Band a) (hR : 0 < R) (h : R ≤ p) : test a R p = 0 := by
  rw [test,end_zero ha hR h,zero_mul,mul_zero]
set_option maxHeartbeats 5000000 in
theorem test_sum (g : GRH) (ha : Band a) {u : ℝ} (hu : 56 ≤ u) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test a R p) ≤ 1.0117/6*R := by
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (theta_slab ha hR S).trans (slab_flex g (mul_pos ha' hR)
      hc ((exp_le_exp.mpr hu).trans h))
    unfold test
    rw [← mul_sum]
    apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
    rw [mul_assoc kappa]
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ kappa by norm_num [kappa])).trans ?_
    unfold kappa
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
      mul_nonneg (sq_nonneg (a*R)) hR.le]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
def A (L : ℝ) := L / 3
theorem large_nat (hL : 180 ≤ log N) : 100000 ≤ N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have hh : 100000 ≤ (N:ℝ) := by
    calc
      _ ≤ (2:ℝ)^17 := by norm_num
      _ ≤ (exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = _ := (exp_nat_mul 1 17).symm
      _ ≤ exp (log N) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log (by positivity)
  exact_mod_cast hh
set_option maxHeartbeats 5000000 in
lemma symmetric (d : Cell) (hv : Band (alpha N)) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hr : r.Prime) (hs : s.Prime) (hrL : 60 ≤ log r) (hsL : 60 ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)) ≤
      test (alpha N) (scale N q r) s + test (alpha N) (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hw : d.G (log r)*d.G (log s)*H (alpha N) x ≤ H (alpha N) x :=
    mul_le_of_le_one_left (H_bounds _ _).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans (d.G_bounds _).2)
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
  have hx₂ : (r:ℝ)/scale N q s = x := by
    rw [scale_eq hn hq hs]
    unfold x
    ring
  rw [test,test,theta_prime hr,theta_prime hs,hx₁,hx₂]
  by_cases hz : H (alpha N) x = 0
  · simp [hz]
  have he : B (log N) q = log r + log s - log x := by
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  have hB : B (log N) q ≤ kappa*(log r + log s) := by
    unfold kappa
    linarith only [log_quarter (H_range hv hz).1,he,hrL,hsL]
  linarith only [mul_le_mul_of_nonneg_right hB (H_bounds (alpha N) x).1]
set_option maxHeartbeats 5000000 in
lemma row_bound (g : GRH) (hn : 0 < N) (hL : 180 ≤ log N) (hq : q.Prime)
    (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) ≤
      1.0117/6 * ((N:ℝ)/q) *
        (log ((B (log N) q - A (log N))/A (log N)) + 1/1000000000) := by
  let a := A (log N)
  let b := B (log N) q - a
  let T := S.filter fun r : ℕ => log r ≤ b
  have ha : 60 ≤ a := by unfold a A; linarith
  have hab : a ≤ b := by unfold b B a A; linarith
  have hlow : ∀ s ∈ S, exp a < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hsum : (∑ r ∈ T, 1/(r:ℝ)) ≤ log (b/a) + 1/1000000000 := by
    have hh := t2 g (by linarith) hab T (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hlow p h).le,
        (log_le_iff_le_exp (by exact_mod_cast (hs p h).1.pos)).mp h'⟩)
    linarith only [hh,endpoint_near (by linarith : 56 ≤ a),endpoint_near (by linarith : 56 ≤ b)]
  have hdel : (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) =
      ∑ r ∈ T, ∑ s ∈ S, test (alpha N) (scale N q r) s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hr'
    have hor : b < log r := lt_of_not_ge (fun h => hr' (mem_filter.mpr ⟨hr,h⟩))
    have h₀ := hq.pos
    have h₁ := (hs r hr).1.pos
    have hX := scale_pos hn hq (hs r hr).1
    have hx : scale N q r < exp a := by
      apply (log_lt_iff_lt_exp hX).mp
      rw [scale,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
      unfold b B at hor
      linarith only [hor]
    exact sum_eq_zero fun s h => test_zero (band (large_nat hL)) hX (hx.trans (hlow s h)).le
  rw [hdel]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ 1.0117/6 * ((N:ℝ)/q)))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (hs r (mem_filter.mp hr).1).1
  refine (test_sum g (band (large_nat hL)) (u:=a) (by linarith) (scale_pos hn hq hp) S hlow).trans_eq ?_
  unfold scale
  have := hp.pos
  have := hq.pos
  field_simp
end
end Late.Near
end ChenTent
namespace SignedReflection.Reciprocal.S09
section
open SpectralChen.Lanes
section
def openRows : ℕ → ℕ → ℕ → List (Row × ℕ)
  | 0, _, _ => []
  | n+1, l, x =>
    let h := l+8*Nat.mod (x/524288) 512
    let z := 4*((h*89+3999)/4000 + Nat.mod (x/16384) 32)
    let y := 4*((h+15)/12 + Nat.mod (x/2048) 8)
    (⟨l,h,z,y,S,0⟩, Nat.mod x 2048) :: openRows n h (x/268435456)
end
section
structure CPX (b : Job) where
  i : ℕ
  x : Pair
  ok : b.Point i x
structure WarmX (u d : ℕ) {b : Job} {c : CPX b} {k : ℕ} : Prop where
  witness : True
theorem prep {b : Job} (c : CPX b) (k : ℕ) :
    WarmX (c:=c) (k:=k) (b.run c.i c.x k).u (b.run c.i c.x k).d := ⟨trivial⟩
def snap {u d : ℕ} {b : Job} {c : CPX b} {k : ℕ} (_ : WarmX (c:=c) (k:=k) u d)
    (ok : b.matchesPair c.i c.x k ⟨u,d⟩ = true) : CPX b :=
  ⟨c.i+k,⟨u,d⟩,c.ok.next k ok⟩
end
end
namespace Middle
namespace Restart280
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨280,310,16,2481,318854853617829,6305039478318696,10752,256,5328730941332315,4832061⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p366:CPX p:=by
 have h:=prep p352 14
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q608:CPX q:=by
 have h:=prep q576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q671:CPX q:=by
 have h:=prep q640 31
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 7 35840 0x700aaa08042a70604aa50600aa40600aa20600aa00600a9e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 442 747 true block0 :=
  restart p320.ok q576.ok (by decide +kernel)
def block1:=openRows 10 36560 0xb00ac90b00ac50b002c10a00abe09042bb09002b809002b509042b209002af08042ac
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 442 747 true block1 :=
  restart p320.ok q608.ok (by decide +kernel)
def block2:=openRows 1 38096 0xc00acc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 442 747 true block2 :=
  restart p320.ok q640.ok (by decide +kernel)
def block3:=openRows 7 38288 0x704aeb0f042e60e002e10d04add0e002d80c04ad40c04ad0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 442 747 true block3 :=
  restart p352.ok q640.ok (by decide +kernel)
def table := ((block0 ++ block1) ++ (block2 ++ block3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 442 747 true table = true :=
  ((b0.join b1).join (b2.join b3)).entire p366.ok q671.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Restart280
namespace Restart400
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨400,600,8,2401,318854853617829,6305039478318696,15360,256,5328730941332315,600⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p224 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p288:CPX p:=by
 have h:=prep p256 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p288 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p352 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p390:CPX p:=by
 have h:=prep p384 6
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q480 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q544:CPX q:=by
 have h:=prep q512 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q544 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q608:CPX q:=by
 have h:=prep q576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q672:CPX q:=by
 have h:=prep q640 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q672 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 5 51200 0x12089f212049ef120c9ec10089e90e0d1e7
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 428 742 true block0 :=
  restart p224.ok q448.ok (by decide +kernel)
def block1:=openRows 5 52544 0x1608a0214091ff16049fb14051f812009f5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 428 742 true block1 :=
  restart p256.ok q448.ok (by decide +kernel)
def block2:=openRows 8 54176 0x1e0d2241e0521f1a0121b1c04a16180d2121a0120e1804a0a1808a06
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 428 742 true block2 :=
  restart p256.ok q480.ok (by decide +kernel)
def block3:=openRows 1 57568 0x1e01229
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 428 742 true block3 :=
  restart p256.ok q512.ok (by decide +kernel)
def block4:=openRows 5 58048 0x2804a45240d23f22012392201a342200a2e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b4 : RowsOK setup 428 742 true block4 :=
  restart p288.ok q512.ok (by decide +kernel)
def block5:=openRows 4 60896 0x2e04a602a052592a01252260d24b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b5 : RowsOK setup 428 742 true block5 :=
  restart p288.ok q544.ok (by decide +kernel)
def block6:=openRows 4 63584 0x3408a803205277300ca6f3000a67
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b6 : RowsOK setup 428 742 true block6 :=
  restart p320.ok q576.ok (by decide +kernel)
def block7:=openRows 3 66752 0x380129a3600a91360ca88
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b7 : RowsOK setup 428 742 true block7 :=
  restart p320.ok q608.ok (by decide +kernel)
def block8:=openRows 1 69376 0x3c0d2a3
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b8 : RowsOK setup 428 742 true block8 :=
  restart p352.ok q608.ok (by decide +kernel)
def block9:=openRows 3 70336 0x44012c34200ab84000aad
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b9 : RowsOK setup 428 742 true block9 :=
  restart p352.ok q640.ok (by decide +kernel)
def block10:=openRows 1 73504 0x460cace
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b10 : RowsOK setup 428 742 true block10 :=
  restart p352.ok q672.ok (by decide +kernel)
def block11:=openRows 1 74624 0x4a052da
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b11 : RowsOK setup 428 742 true block11 :=
  restart p384.ok q672.ok (by decide +kernel)
def block12:=openRows 1 75808 0x3e0dae6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b12 : RowsOK setup 428 742 true block12 :=
  restart p384.ok q704.ok (by decide +kernel)
def table := (((block0 ++ (block1 ++ block2)) ++ (block3 ++ (block4 ++ block5))) ++ ((block6 ++ (block7 ++ block8)) ++ ((block9 ++ block10) ++ (block11 ++ block12))))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 428 742 true table = true :=
  (((b0.join (b1.join b2)).join (b3.join (b4.join b5))).join ((b6.join (b7.join b8)).join ((b9.join b10).join (b11.join b12)))).entire p390.ok q704.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Restart400
end Middle
end SignedReflection.Reciprocal.S09
end
