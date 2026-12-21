import Conjectures.Goldbach.ZwsAll.Batch02
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Conjectures.Goldbach.ZwsAll.Batch01

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedEndpoint -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real

private def factors (N n : ℕ) :=
  ∏ p ∈ (range (n+1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

private theorem factors_lower (N n : ℕ) (h : 2 ≤ n) :
    1 ≤ ((n:ℝ)-1) * factors N n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [factors,prod_filter,prod_range_succ]
  | succ n hn ih =>
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0:ℝ) < n := by linarith
    have hf : 0 ≤ factors N n := by
      exact nonneg_of_mul_nonneg_right (zero_le_one.trans ih) (by linarith)
    have he : factors N (n+1) = factors N n *
        (if (n+1).Prime ∧ 3 ≤ n+1 ∧ ¬ n+1 ∣ N then 1 - 1 / (n:ℝ) else 1) := by
      simp only [factors,prod_filter,prod_range_succ _ (n+1),Nat.cast_add,Nat.cast_one, add_sub_cancel_right]
    rw [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    split
    · refine ih.trans_eq ?_
      field_simp
    rw [mul_one]
    exact ih.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hf)

theorem weak_survival (N : ℕ) {z : ℝ} (hz : 2 ≤ z) : 1 ≤ z * V N z := by
  have h : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa)
  exact (factors_lower N _ h).trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (Nat.floor_le (by linarith))) (V_pos N z).le)

variable (c : Cell) {N : ℕ} {ξ a M : ℝ}

theorem discarded (ha : 106 ≤ a) (hb : c.b ≤ 4600)
    (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) (N : ℕ) :
    6*c.b*exp (ξ-a) / V N c.z ≤ 1/10^9 := by
  have he : exp (ξ-a+c.Z) ≤ 1 / (2:ℝ)^70 := by
    have hl : (2:ℝ)^70 ≤ exp (-(ξ-a+c.Z)) := by
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      refine (pow_le_pow_left₀ (by norm_num) h2 70).trans ?_
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      norm_num
      linarith
    rw [exp_neg, ← one_div] at hl
    rw [le_div_iff₀ (exp_pos _),mul_comm] at hl
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^70)).mpr hl
  rw [exp_add] at he
  have hc : 6*c.b*exp (ξ-a)*c.z ≤ 1/10^9 := by
    rw [mul_assoc,z]
    exact (mul_le_mul (by linarith : 6*c.b ≤ 6*4600) he (by positivity)
      (by norm_num)).trans (by norm_num)
  rw [div_le_iff₀ (V_pos N c.z)]
  apply le_of_mul_le_mul_right _ (show 0 < c.z from exp_pos _)
  rw [mul_assoc _ (V N c.z),mul_comm (V N c.z)]
  exact hc.trans (le_mul_of_one_le_right (by norm_num) (weak_survival N hz))

theorem F1_finite (hn : 4 ≤ N) (ha : 106 ≤ a) (ha' : a ≤ log N) (hl : log N ≤ c.b)
    (hb : c.b ≤ 4600) (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) (hM : 0 < M) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^9 + M*c.μ N M (avoid N (exp ξ)) / V N c.z :=
  (c.F1 hn ha' hl hM ξ).trans (add_le_add (c.discarded ha hb hz hZ hx N) le_rfl)

theorem P1_F1 (hn : 4 ≤ N) (ha : 106 ≤ a) (ha' : a ≤ log N) (hl : log N ≤ c.b)
    (hb : c.b ≤ 4600) (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5)
    (hcut : c.b ≤ c.Z + 3*c.Y) (hM : 0 < M) :
    S .first N c.z 1 - debit .first N c.z c.y -
      (1/10^9 + M*c.μ N M (avoid N (exp ξ)) / V N c.z) * B .first N c.z ≤
        representationWeight .first N c.z := by
  have h₁ : 0 ≤ c.Z := one_le_exp_iff.mp (by change 1 ≤ c.z; linarith)
  have h := comparison (w := .first) (cutoffs_of_log hn h₁ c.zy (hl.trans hcut))
  have ht := (div_le_iff₀ (B_pos hn .first c.z)).mp
    (c.F1_finite hn ha ha' hl hb hz hZ hx hM)
  refine (sub_le_sub_left ht _).trans ?_
  simpa only [z,y,Rows.correction,reduceCtorEq,ite_false,add_zero] using h

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedMellin -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory

variable (c : Cell) {N n : ℕ}

def scaled (N : ℕ) (x : ℝ) : ℂ := c.W (x/N)

theorem scaled_continuous (N : ℕ) : Continuous (c.scaled N) := by
  have he : w = fun x => max 0 (x*(1-x)) := by
    funext x
    unfold w
    split
    · rename_i h
      exact (max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))).symm
    · rename_i h
      apply (max_eq_left _).symm
      by_cases h0 : 0 ≤ x
      · exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr
          (not_le.mp fun h1 => h ⟨h0,h1⟩).le)
      exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp h0).le (by linarith)
  unfold scaled W correction
  rw [he]
  fun_prop

def line (τ : ℝ) : ℂ := ((1/2 : ℝ) : ℂ) + τ * Complex.I

def transform (N : ℕ) (τ : ℝ) := mellin (c.scaled N) (line τ)

def wave (N n : ℕ) (τ : ℝ) := Fourier.mellin τ n * c.transform N τ

theorem mellin_eq (τ : ℝ) (n : ℕ) :
    Fourier.mellin τ n = (n:ℂ) ^ (-(line τ)) := by
  rw [Complex.cpow_neg]
  simp [Fourier.mellin, line, one_div, mul_comm]

theorem mellin_mul (τ : ℝ) (a b : ℕ) :
    Fourier.mellin τ (a*b) = Fourier.mellin τ a * Fourier.mellin τ b := by
  simp only [mellin_eq,Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) (-(line τ))

structure Convergence (N : ℕ) : Prop where
  direct : MellinConvergent (c.scaled N) ((1/2:ℝ):ℂ)
  vertical : Complex.VerticalIntegrable (mellin (c.scaled N)) (1/2)

theorem wave_integrable (h : c.Convergence N) (hn : 0 < n) :
    Integrable (c.wave N n) := by
  have hf : Continuous (fun τ => Fourier.mellin τ n) := by
    simp only [mellin_eq, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),line]
    fun_prop
  have hi := h.vertical
  unfold Complex.VerticalIntegrable at hi
  have hi' : Integrable (c.transform N) volume := by
    unfold transform line
    convert hi using 1
  exact Integrable.bdd_mul hi'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun τ => (Fourier.mellin_norm τ n).le))

theorem inversion (h : c.Convergence N) (hn : 0 < n) :
    (1 / (2*π) : ℝ) • (∫ τ, c.wave N n τ) = (c.W ((n:ℝ)/N) : ℂ) := by
  have he := mellinInv_mellin_eq (1/2) (c.scaled N) (Nat.cast_pos.mpr hn)
    h.direct h.vertical (c.scaled_continuous N).continuousAt
  simpa [wave,transform,mellin_eq,line,mellinInv,scaled,smul_eq_mul]
    using he

def rectangle (N : ℕ) (τ : ℝ) : Fourier.Rectangle where
  short := c.short N
  long := c.long
  u := Fourier.mellin τ
  v p := c.G (log p) * Fourier.mellin τ p

def multiplier (i : Triple) (F : ℕ → ℝ) : ℂ :=
  ↑(c.G (log i.2.1) * c.G (log i.2.2) * F (prod i))

def integrand (N : ℕ) (F : ℕ → ℝ) (τ : ℝ) : ℂ :=
  ∑ i ∈ c.sample N, c.multiplier i F * c.wave N (prod i) τ

theorem L_mellin (h : c.Convergence N) (F : ℕ → ℝ) :
    (c.L N F : ℂ) =
      ((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • (∫ τ, c.integrand N F τ)) := by
  have hp (i : Triple) (hi : i ∈ c.sample N) : 0 < prod i := by
    obtain ⟨hq,h'⟩ := mem_product.mp hi
    obtain ⟨hr,hs⟩ := mem_product.mp h'
    exact Nat.mul_pos (Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp hr).2.1.pos)
      (mem_filter.mp hs).2.1.pos
  unfold L integrand
  rw [Complex.ofReal_sum,integral_finsetSum _ (fun i hi =>
    (c.wave_integrable h (hp i hi)).const_mul (c.multiplier i F)),smul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, ← mul_smul_comm, c.inversion h (hp i hi)]
  unfold density multiplier
  push_cast
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedProjection -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed MeasureTheory
variable (c : Cell) {N : ℕ}

theorem P_factors (D : ℝ) : (P D).primeFactors = primes D :=
  Nat.primeFactors_prod fun _ h => (mem_filter.mp h).2.1

theorem P_sqfree (D : ℝ) : Squarefree (P D) := by
  have h := Nat.squarefree_prod_primeFactors (P D)
  rw [P_factors] at h
  exact h

theorem avoid_projection (N u : ℕ) (D : ℝ) :
    (avoid N D u:ℂ) = projection (P D) ∅ 0 N u := by
  simp [projection,avoid,P_factors,apply_ite Complex.ofReal]

theorem spectrum (N : ℕ) (D τ : ℝ) :
    c.integrand N (avoid N D) τ =
      projected (c.rectangle N τ) (P D) ∅ 0 N * c.transform N τ := by
  simp only [integrand,sample,sum_product,projected,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [multiplier,prod,wave,Complex.ofReal_mul,avoid_projection,mellin_mul]
  ring

theorem L_projected (h : c.Convergence N) (D : ℝ) :
    (c.L N (avoid N D):ℂ) =
      ((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • ∫ τ,
        (∑ d ∈ (P D).divisors, monomial ∅ 0 d * (c.rectangle N τ).original N d)
          * c.transform N τ) := by
  rw [c.L_mellin h]
  simp_rw [c.spectrum,expanded _ (P_sqfree D)]

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedBasis -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open MeasureTheory

def mode (j : ℕ) := (Set.Ioc (0:ℝ) 1).indicator (fun x => (x:ℂ) ^ j)
def basis (j : ℕ) := fun x => mode j x - mode (j+1) x
def shift (j : ℕ) (τ : ℝ) := line τ + (j:ℂ)

theorem mode_value (j : ℕ) (τ : ℝ) :
    HasMellin (mode j) (line τ) (1 / shift j τ) := by
  simpa only [mode,shift,Complex.cpow_natCast] using
    hasMellin_cpow_Ioc (j:ℂ) (s := line τ) (by norm_num [line]; positivity)

theorem shift_sq (j : ℕ) (τ : ℝ) :
    ‖shift j τ‖^2 = (1/2+(j:ℝ))^2 + τ^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [shift,line,pow_two]

theorem shift_ne (j : ℕ) (τ : ℝ) : shift j τ ≠ 0 := by
  have hp : 0 < ‖shift j τ‖^2 := by rw [shift_sq]; positivity
  intro h
  simp [h] at hp

theorem shift_lower {j : ℕ} (hj : 1 ≤ j) (τ : ℝ) :
    Real.sqrt (1+τ^2) ≤ ‖shift j τ‖ := by
  rw [Real.sqrt_le_iff,shift_sq]
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨norm_nonneg _,by nlinarith⟩

theorem basis_value (j : ℕ) (τ : ℝ) :
    HasMellin (basis j) (line τ) ((shift j τ * shift (j+1) τ)⁻¹) := by
  have h := hasMellin_sub (mode_value j τ).1 (mode_value (j+1) τ).1
  refine ⟨h.1, h.2.trans ?_⟩
  rw [(mode_value j τ).2,(mode_value (j+1) τ).2]
  have h₀ := shift_ne j τ
  have h₁ := shift_ne (j+1) τ
  field_simp
  simp [shift]

structure Decay (f : ℝ → ℂ) : Prop where
  direct : ∀ τ, MellinConvergent f (line τ)
  vertical : Integrable (fun τ => mellin f (line τ))

theorem basis_decay {j : ℕ} (hj : 1 ≤ j) : Decay (basis j) := by
  refine ⟨fun τ => (basis_value j τ).1,?_⟩
  simp_rw [(basis_value j _).2]
  have hc : Continuous (fun τ => (shift j τ * shift (j+1) τ)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun τ => mul_ne_zero (shift_ne _ _) (shift_ne _ _))
    unfold shift line
    fun_prop
  refine integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_inv,norm_mul]
  refine inv_anti₀ (by positivity : 0 < 1+τ^2) ?_
  · rw [← Real.mul_self_sqrt (by positivity : 0 ≤ 1+τ^2)]
    exact mul_le_mul (shift_lower hj τ) (shift_lower (show 1 ≤ j+1 by omega) τ)
      (Real.sqrt_nonneg _) (norm_nonneg _)

variable {f g : ℝ → ℂ}

theorem Decay.sub (hf : Decay f) (hg : Decay g) : Decay (fun x => f x - g x) := by
  have h (τ : ℝ) := hasMellin_sub (hf.direct τ) (hg.direct τ)
  exact ⟨fun τ => (h τ).1,(hf.vertical.sub hg.vertical).congr
    (Filter.Eventually.of_forall fun τ => (h τ).2.symm)⟩

theorem Decay.mul (hf : Decay f) (a : ℂ) : Decay (fun x => a * f x) := by
  have h (τ : ℝ) := hasMellin_const_smul (hf.direct τ) a
  exact ⟨fun τ => (h τ).1,(hf.vertical.const_mul a).congr
    (Filter.Eventually.of_forall fun τ => (h τ).2.symm)⟩

theorem Decay.scale (hf : Decay f) {a : ℝ} (ha : 0 < a) :
    Decay (fun x => f (a*x)) := by
  refine ⟨fun τ => (MellinConvergent.comp_mul_left ha).mpr (hf.direct τ),?_⟩
  simp_rw [mellin_comp_mul_left f _ ha,smul_eq_mul]
  have hc : Continuous (fun τ => (a:ℂ) ^ (-line τ)) := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),line]
    fun_prop
  refine hf.vertical.bdd_mul hc.aestronglyMeasurable (c := a ^ (-(1/2:ℝ)))
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp [line]

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedSpectrum -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory Fourier.Signed
variable (c : Cell) {N : ℕ}

theorem polynomial : Decay (fun x => (c.W x:ℂ)) := by
  have h1 := basis_decay (show 1 ≤ 1 by decide)
  have h2 := (basis_decay (show 1 ≤ 2 by decide)).mul (1 / (c.b:ℂ))
  have h3 := (basis_decay (show 1 ≤ 3 by decide)).mul (1 / (2 * (c.b:ℂ)))
  have h4 := (basis_decay (show 1 ≤ 4 by decide)).mul (1 / (3 * (c.b:ℂ)))
  have h5 := (basis_decay (show 1 ≤ 5 by decide)).mul (1 / (4 * (c.b:ℂ)))
  convert ((((h1.sub h2).sub h3).sub h4).sub h5) using 1
  funext x
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · simp only [W,w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),
      correction,basis,mode,Set.indicator_of_mem hx]
    push_cast
    ring
  have hw : w x = 0 := by
    unfold w
    split
    · rename_i h
      have he : x = 0 := le_antisymm (not_lt.mp (fun ht => hx ⟨ht,h.2⟩)) h.1
      rw [he,zero_mul]
    rfl
  simp [basis,mode,hx,W,hw]

theorem convergence (hn : 0 < N) : c.Convergence N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : Decay (c.scaled N) := by
    convert c.polynomial.scale (inv_pos.mpr hn') using 1
    funext x
    simp [scaled,div_eq_inv_mul]
  constructor
  · simpa [line] using hd.direct 0
  · unfold Complex.VerticalIntegrable
    exact hd.vertical

def spectralMass (N : ℕ) (D : ℝ) : ℝ :=
  (((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • ∫ τ,
    (∑ d ∈ (P D).divisors, monomial ∅ 0 d * (c.rectangle N τ).original N d)
      * c.transform N τ)).re

theorem spectralMass_eq (hn : 0 < N) (D : ℝ) :
    c.spectralMass N D = c.L N (avoid N D) := by
  unfold spectralMass
  rw [← c.L_projected (c.convergence hn),Complex.ofReal_re]

theorem F1_spectrum (hn : 4 ≤ N) {ξ a : ℝ} (ha : 106 ≤ a)
    (ha' : a ≤ log N) (hl : log N ≤ c.b) (hb : c.b ≤ 4600)
    (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) :
    tripleWeight .first N c.z c.y ≤
      (1/10^9) * B .first N c.z + c.spectralMass N (exp ξ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := (div_le_iff₀ (B_pos hn .first c.z)).mp
    (c.F1_finite hn ha ha' hl hb hz hZ hx (show (0:ℝ) < 1 by norm_num))
  rw [c.spectralMass_eq (by omega)]
  refine h.trans_eq ?_
  rw [add_mul,one_mul,μ,B]
  congr 1
  have := V_pos N c.z
  field_simp

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedActual -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D : ℝ}

theorem short_odd (hz : 2 ≤ c.z) (N : ℕ) : ∀ q ∈ c.short N, Odd q := by
  intro q hq
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp hq
  exact hp.odd_of_ne_two (by intro h; subst q; norm_num at hl; linarith)

theorem short_le (N : ℕ) : ∀ q ∈ c.short N, q ≤ c.Q :=
  fun _ hq => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)

theorem long_unit (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ P D) :
    ∀ r ∈ c.long, r.Coprime d := by
  intro r hr
  have hu := prime_unit hD (mem_filter.mp hr).2.1 (hY.trans_lt (c.long_gt hr))
  exact hu.of_dvd_right (hd.trans (dvd_mul_left _ _))

theorem modulus_odd (hd : d ∣ P D) : Odd d := by
  have hp : Odd (P D) := by
    unfold P
    apply Finset.prod_induction _ Odd
    · exact fun _ _ ha hb => ha.mul hb
    · exact odd_one
    intro p hp
    obtain ⟨_,hp',hl⟩ := mem_filter.mp hp
    exact hp'.odd_of_ne_two (by omega)
  exact hp.of_dvd_nat hd

def smooth (τ : ℝ) (p : ℕ) := (c.G (log p):ℂ) * Fourier.mellin τ p

def cost (N d : ℕ) :=
  Real.sqrt (Fourier.mass (c.short N) + spacing (c.short N) c.Q / d)

theorem T9 (hz : 2 ≤ c.z) (hd : d ∣ P D) (N : ℕ) (τ : ℝ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, ‖twist (c.short N) (Fourier.mellin τ) χ‖^2) /
      (d.totient:ℝ) ≤ Fourier.mass (c.short N) + spacing (c.short N) c.Q / d :=
  mellin_second_moment (modulus_odd hd) (c.short_odd hz N) (c.short_le N) τ

theorem actual (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖(c.rectangle N τ).original N d - (c.rectangle N τ).main d‖ ≤ c.cost N d * K^2 := by
  have ho := modulus_odd hd
  have : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  exact (c.rectangle N τ).actual_bound ho hc (c.long_unit hD hY hd) (c.short_odd hz N)
    (c.short_le N) (fun p _ => (Fourier.mellin_norm τ p).le) hk ht

def residue (N d u : ℕ) : ℝ := if (N:ZMod d) = u then 1 else 0

def reference (d u : ℕ) : ℝ := if u.Coprime d then 1/(d.totient:ℝ) else 0

theorem residue_eq (N d : ℕ) (τ : ℝ) :
    c.integrand N (residue N d) τ =
      (c.rectangle N τ).original N d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,wave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring

theorem reference_eq (N d : ℕ) (τ : ℝ) (hu : ∀ p ∈ c.long, p.Coprime d) :
    c.integrand N (reference d) τ = (c.rectangle N τ).main d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.main,rectangle]
  rw [sum_filter,mul_sum,sum_div,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_two,sum_mul,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  dsimp only [multiplier,prod,wave,reference]
  have h₁ := hu r hr
  have h₂ := hu s hs
  simp only [Nat.coprime_mul_iff_left,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring)

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedIntegrated -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D : ℝ}

def energy (N : ℕ) (K : ℝ → ℝ) :=
  (1 / (2*π)) * ∫ τ, K τ ^ 2 * ‖c.transform N τ‖

theorem integrated (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    |c.L N (residue N d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * c.energy N K := by
  let F := residue N d - reference d
  have he : c.L N F = c.L N (residue N d) - c.L N (reference d) := by
    simp only [L,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.integrand N F τ =
      ((c.rectangle N τ).original N d - (c.rectangle N τ).main d) * c.transform N τ := by
    rw [sub_mul,← c.residue_eq,← c.reference_eq N d τ (c.long_unit hD hY hd)]
    simp only [integrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.integrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖c.transform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.L_mellin (c.convergence hn),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold energy
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedKernel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell

def denom (j : ℕ) (τ : ℝ) := shift j τ * shift (j+1) τ
def rational (j : ℕ) (τ : ℝ) := (denom j τ)⁻¹

theorem denom_ne (j : ℕ) (τ : ℝ) : denom j τ ≠ 0 :=
  mul_ne_zero (shift_ne j τ) (shift_ne (j+1) τ)

theorem first_decay (τ : ℝ) : ‖rational 1 τ‖ ≤ (τ^2 + 15/4)⁻¹ := by
  rw [rational,norm_inv]
  refine inv_anti₀ (by positivity) ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [denom,norm_mul,mul_pow,shift_sq,shift_sq]
  push_cast
  nlinarith [sq_nonneg τ]

theorem diff_bound (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) (τ : ℝ) :
    ‖rational 1 τ - rational j τ‖ ≤ ‖rational 1 τ‖ := by
  have hd : ‖denom j τ - denom 1 τ‖ ≤ ‖denom j τ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.normSq_apply,denom,denom,norm_mul,mul_pow,shift_sq,shift_sq]
    interval_cases j <;> norm_num [shift,line,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [sq_nonneg τ,sq_nonneg (τ^2)]
  have h₁ := denom_ne 1 τ
  have h₂ := denom_ne j τ
  have he : rational 1 τ - rational j τ =
      rational 1 τ * ((denom j τ-denom 1 τ)/denom j τ) := by
    unfold rational
    field_simp
  rw [he,norm_mul,norm_div]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((div_le_one (norm_pos_iff.mpr h₂)).mpr hd)

variable (c : Cell)

def combination (f : ℕ → ℂ) :=
  f 1 - 1/(c.b:ℂ)*f 2 - 1/(2*(c.b:ℂ))*f 3 - 1/(3*(c.b:ℂ))*f 4 - 1/(4*(c.b:ℂ))*f 5

theorem convex (τ : ℝ) :
    ‖c.combination (fun j => rational j τ)‖ ≤ ‖rational 1 τ‖ := by
  let a := rational 1 τ
  let u := 1/c.b
  have hb : 0 < c.b := by linarith [c.bmin]
  have hu : 0 ≤ u := by unfold u; positivity
  have hr : 0 ≤ 1-25/12*u := by
    unfold u
    field_simp
    linarith [c.bmin]
  have he : c.combination (fun j => rational j τ) =
      (((((1-25/12*u:ℝ):ℂ)*a + (u:ℂ)*(a-rational 2 τ)) +
        ((u/2:ℝ):ℂ)*(a-rational 3 τ)) + ((u/3:ℝ):ℂ)*(a-rational 4 τ)) +
        ((u/4:ℝ):ℂ)*(a-rational 5 τ) := by
    unfold combination a u
    push_cast
    ring
  have h (x : ℝ) (hx : 0 ≤ x) (z : ℂ) (hz : ‖z‖ ≤ ‖a‖) : ‖(x:ℂ)*z‖ ≤ x*‖a‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hz hx
  have add {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
      ‖x+y‖ ≤ r+s := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [he]
  refine (add (add (add (add (h _ hr a le_rfl)
    (h _ hu _ (diff_bound 2 (by decide) (by decide) τ)))
    (h (u/2) (by positivity) _ (diff_bound 3 (by decide) (by decide) τ)))
    (h (u/3) (by positivity) _ (diff_bound 4 (by decide) (by decide) τ)))
    (h (u/4) (by positivity) _ (diff_bound 5 (by decide) (by decide) τ))).trans_eq ?_
  unfold a
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedTransform -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real MeasureTheory
variable (c : Cell) {N : ℕ}

private theorem minus {f g : ℝ → ℂ} {s a b : ℂ} (hf : HasMellin f s a)
    (hg : HasMellin g s b) (u : ℂ) :
    HasMellin (fun x => f x - u * g x) s (a - u * b) := by
  have h := hasMellin_const_smul hg.1 u
  simp only [smul_eq_mul,hg.2] at h
  have he := hasMellin_sub hf.1 h.1
  exact ⟨he.1,by rw [he.2,hf.2,h.2]⟩

theorem polynomial_value (τ : ℝ) : mellin (fun x => (c.W x:ℂ)) (line τ) =
    c.combination (fun j => rational j τ) := by
  have h (j : ℕ) : HasMellin (basis j) (line τ) (rational j τ) := basis_value j τ
  have hm := minus (minus (minus (minus (h 1) (h 2) (1/(c.b:ℂ))) (h 3)
    (1/(2*(c.b:ℂ)))) (h 4) (1/(3*(c.b:ℂ)))) (h 5) (1/(4*(c.b:ℂ)))
  refine Eq.trans ?_ hm.2
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · simp only [W,w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),
      correction,basis,mode,Set.indicator_of_mem hx]
    push_cast
    ring
  have hw : w x = 0 := by
    unfold w
    split
    · rename_i h
      have he : x = 0 := le_antisymm (not_lt.mp (fun ht => hx ⟨ht,h.2⟩)) h.1
      rw [he,zero_mul]
    rfl
  simp [basis,mode,hx,W,hw]

theorem T8_kernel (hn : 0 < N) (τ : ℝ) :
    ‖c.transform N τ‖ ≤ √(N:ℝ) * (τ^2 + 15/4)⁻¹ := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : c.scaled N = fun x => (c.W ((N:ℝ)⁻¹*x):ℂ) := by
    funext x
    simp [scaled,div_eq_inv_mul]
  rw [transform,he,mellin_comp_mul_left (fun x => (c.W x:ℂ)) _ (inv_pos.mpr hn'),c.polynomial_value,smul_eq_mul,
    norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hn')]
  have hs : ((N:ℝ)⁻¹) ^ (-line τ).re = √(N:ℝ) := by
    rw [show (-line τ).re = -(1/2:ℝ) by simp [line],Real.inv_rpow hn'.le,
      Real.rpow_neg hn'.le,inv_inv,Real.sqrt_eq_rpow]
  rw [hs]
  exact mul_le_mul_of_nonneg_left ((c.convex τ).trans (first_decay τ)) (sqrt_nonneg _)

theorem kernel_energy (hn : 0 < N) {K : ℝ → ℝ} (hK : Continuous K)
    (hi : Integrable (fun τ => K τ ^ 2 * (τ^2 + 15/4)⁻¹)) :
    Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖) ∧
    c.energy N K ≤ √(N:ℝ) * ((1 / (2*π)) * ∫ τ, K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
  have hl : Integrable (c.transform N) := by
    have h := (c.convergence hn).vertical
    unfold Complex.VerticalIntegrable at h
    unfold transform line
    convert h using 1
  have hu (τ : ℝ) :
      ‖K τ ^ 2 * ‖c.transform N τ‖‖ ≤ √(N:ℝ) * (K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c.T8_kernel hn τ) (sq_nonneg _)
  have ht := (hi.const_mul √(N:ℝ)).mono'
    ((hK.pow 2).aestronglyMeasurable.mul hl.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hu)
  refine ⟨ht,?_⟩
  have hb := integral_mono ht (hi.const_mul √(N:ℝ)) (fun τ => (le_abs_self _).trans (hu τ))
  rw [integral_const_mul] at hb
  rw [energy,mul_left_comm √(N:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedTail -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Moment
open MeasureTheory Filter Real Set
open scoped Topology

def remainder (a b x : ℝ) := (a*log (x/3) + b*log (x/3)^2) / x^2

def primitive (a b x : ℝ) :=
  -(a*(log (x/3)+1) + b*(log (x/3)^2+2*log (x/3)+2)) / x

theorem derivative (a b : ℝ) (x : ℝ) (hx : x ∈ Ici (3:ℝ)) :
    HasDerivAt (primitive a b) (remainder a b x) x := by
  have h : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hx
  have hl := ((hasDerivAt_id' x).div_const (3:ℝ)).log (by positivity)
  have h₁ := (hl.add_const 1).const_mul a
  have h₂ := (((hl.pow 2).add (hl.const_mul 2)).add_const 2).const_mul b
  unfold primitive
  convert (h₁.add h₂).neg.div (hasDerivAt_id' x) h.ne' using 1
  unfold remainder
  simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

theorem limit (a b : ℝ) : Tendsto (primitive a b) atTop (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun x => log (x/3)^n / x) atTop (𝓝 0) := by
    have hl := (tendsto_pow_log_div_mul_add_atTop 3 0 n (by norm_num)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 3))
    simpa [Function.comp_def,show ∀ x : ℝ, 3 * (x/3) = x from fun x => by ring] using hl
  have h₁ := ((h 1).add (h 0)).const_mul a
  have h₂ := (((h 2).add ((h 1).const_mul 2)).add ((h 0).const_mul 2)).const_mul b
  convert (h₁.add h₂).neg using 1
  · funext x
    unfold primitive
    ring
  simp

def excess (a b : ℝ) := (Ioi (3:ℝ)).indicator (remainder a b)

theorem excess_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (excess a b) ∧ (∫ x, excess a b x) = (a + 2*b)/3 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (derivative a b) (fun x hx => by
    have hl : 0 ≤ log (x/3) := log_nonneg ((one_le_div (by norm_num)).mpr (le_of_lt hx))
    unfold remainder
    positivity) (limit a b)
  refine ⟨hi.integrable_indicator measurableSet_Ioi,?_⟩
  rw [excess,integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (derivative a b) hi (limit a b)]
  norm_num [primitive]
  ring

def core (x : ℝ) := (x^2 + 15/4)⁻¹

theorem core_integral : Integrable core ∧ (∫ x, core x) / (2*π) ≤ 0.259 := by
  let a := √(4/15:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = 4/15 := Real.sq_sqrt (by norm_num)
  have he : core = fun x => (4/15) * (1 + (a*x)^2)⁻¹ := by
    funext x
    rw [core,mul_pow,hsq]
    field_simp
    ring
  rw [he,integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos ha]
  refine ⟨(integrable_inv_one_add_mul_sq ha.ne').const_mul _,?_⟩
  have h : 0.515 ≤ a := by nlinarith
  have hp := pi_pos
  field_simp
  linarith

theorem reflect_integral {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (fun t => f (-t)) ∧ (∫ t, f (-t)) = ∫ t, f t := by
  have hs := h.comp_mul_left' (show (-1:ℝ) ≠ 0 by norm_num)
  have he := Measure.integral_comp_mul_left f (-1)
  simpa using And.intro hs he

end SpectralChen.Intervals.Rows.Ordered.Moment
end
end

/- SpectralChen.Reflection.GlobalOrderedMoment -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Moment
open MeasureTheory Real

def major (C J τ : ℝ) := C + J*log (4+|τ|)
def price (C J : ℝ) := 0.259*C^2 + 1.296*C*J + 1.884*J^2

variable {C J : ℝ}

theorem major_pos (hC : 0 ≤ C) (hJ : 0 ≤ J) (x : ℝ) : 0 ≤ major C J x := add_nonneg hC (mul_nonneg hJ (log_nonneg (by linarith [abs_nonneg x])))

theorem major_continuous (C J : ℝ) : Continuous (major C J) := by
  unfold major
  fun_prop (disch := intro x; positivity)

theorem upper (hC : 0 ≤ C) (hJ : 0 ≤ J) (x : ℝ) :
    major C J x ^ 2 * core x ≤ (C+2*J)^2 * core x +
        excess (2*(C+2*J)*J) (J^2) x + excess (2*(C+2*J)*J) (J^2) (-x) := by
  have h7 : log 7 ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hc : 0 ≤ core x := by unfold core; positivity
  by_cases hx : |x| ≤ 3
  · have hp : major C J x ≤ C+2*J := by
      unfold major
      rw [mul_comm 2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7)).trans h7) hJ)
    have h₁ := (abs_le.mp hx).2
    have h₂ : -x ≤ 3 := by linarith [(abs_le.mp hx).1]
    simp only [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) from h₁.not_gt),
      Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) from h₂.not_gt),add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (major_pos hC hJ x) hp 2) hc
  have hx' := not_le.mp hx
  have he : ∀ a b, excess a b x + excess a b (-x) = remainder a b |x| := by
    intro a b
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx' ⊢
      rw [excess,Set.indicator_of_mem (show x ∈ Set.Ioi (3:ℝ) from hx'),
        Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) by simp; linarith),add_zero]
    rw [abs_of_nonpos h] at hx' ⊢
    rw [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) by simp; linarith),
      Set.indicator_of_mem (show -x ∈ Set.Ioi (3:ℝ) from hx'),zero_add]
  rw [add_assoc,he]
  have hl : log (4+|x|) ≤ 2+log (|x|/3) := by
    have hh := log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7*(|x|/3))
    rw [log_mul (by norm_num) (by positivity)] at hh
    exact hh.trans (add_le_add h7 le_rfl)
  have hp : major C J x ≤ C + J * (2 + log (|x|/3)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hJ)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (major_pos hC hJ x) hp 2) hc).trans ?_
  have hh : core x ≤ (|x|^2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [sq_abs]
    linarith
  have hx0 : 0 ≤ log (|x|/3) := log_nonneg ((one_le_div (by norm_num)).mpr hx'.le)
  have hm := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2*(C+2*J)*J*log (|x|/3) + J^2*log (|x|/3)^2)
  rw [remainder,div_eq_mul_inv _ (|x|^2)]
  linarith only [hm]

theorem T8 (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    Integrable (fun τ => major C J τ ^ 2 * core τ) ∧
    (1/(2*π)) * (∫ τ, major C J τ ^ 2 * core τ) ≤ price C J := by
  let a := 2*(C+2*J)*J
  let b := J^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sq_nonneg _
  obtain ⟨hi,he⟩ := excess_integral ha hb
  obtain ⟨hr,hr'⟩ := reflect_integral hi
  have hc := core_integral.1.const_mul ((C+2*J)^2)
  have hu := (hc.add hi).add hr
  have hm : Continuous (fun τ => major C J τ ^ 2 * core τ) := by
    have hm := major_continuous C J
    unfold core
    fun_prop (disch := intro x; positivity)
  have hs := hu.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun τ => by
      rw [Real.norm_of_nonneg (by unfold core; positivity)]
      exact upper hC hJ τ))
  refine ⟨hs,?_⟩
  have h := integral_mono hs hu (upper hC hJ)
  rw [integral_add' (hc.add hi) hr,integral_add' hc hi,integral_const_mul,hr',he] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*π))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left core_integral.2 (sq_nonneg (C+2*J))
  have h₂ : (a+2*b)/π ≤ (a+2*b)/3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  unfold price
  unfold a b at *
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_nonneg hC hJ,sq_nonneg J]

end SpectralChen.Intervals.Rows.Ordered.Moment
end
end

/- SpectralChen.Reflection.GlobalOrderedBound -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D J B₁ : ℝ}

def T5 (d : ℕ) (J B₁ : ℝ) : Prop :=
  ∀ τ : ℝ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
    ‖twist c.long (c.smooth τ) χ‖ ≤ J*log ((f:ℝ)*(4+|τ|)) + B₁

theorem T8_T9 (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue N d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * (√(N:ℝ) * Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := c.kernel_energy hn (Moment.major_continuous _ _) h.1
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
  refine (c.integrated hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

theorem F1_modulus (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      (3*c.b / (2*√(N:ℝ)*V N c.z)) * c.cost N d * Moment.price (B₁+J*log d) J := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine (div_le_div_of_nonneg_right (c.T8_T9 (by omega) hz hD hY hd hc hj hb ht)
    (B_pos hn .first c.z).le).trans_eq ?_
  have hv := V_pos N c.z
  have hs := sqrt_pos.mpr hn'
  rw [B]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedPacket -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed
variable (c : Cell) {N d : ℕ} {D J B₁ : ℝ}

def coeff (d : ℕ) := (monomial ∅ 0 d).re

theorem avoid_eq (N : ℕ) (D : ℝ) (u : ℕ) :
    avoid N D u = ∑ d ∈ (P D).divisors, coeff d * residue N d u := by
  have h := avoid_projection N u D
  rw [projection_eq (P_sqfree D)] at h
  have he := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.re_sum] at he
  refine he.trans (sum_congr rfl fun d _ => ?_)
  unfold coeff hit residue
  split <;> simp_all only [mul_one,mul_zero,Complex.zero_re]

theorem forced_zero (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ P D)
    (hc : ¬ N.Coprime d) : c.L N (residue N d) = 0 := by
  obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine sum_eq_zero fun i hi => ?_
  apply mul_eq_zero_of_right
  unfold residue
  refine ite_eq_right ?_
  intro he
  rw [ZMod.natCast_eq_natCast_iff] at he
  have hu : p ∣ prod i := Nat.modEq_zero_iff_dvd.mp
    ((he.symm.of_dvd hpd).trans (Nat.modEq_zero_iff_dvd.mpr hpn))
  obtain ⟨hq,hm⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have aux (r : ℕ) (hr : r ∈ c.long) (h : p ∣ r) : False :=
    hp.ne_one (((c.long_unit hD hY hd r hr).of_dvd_left h).eq_one_of_dvd hpd)
  rw [prod,hp.dvd_mul,hp.dvd_mul] at hu
  rcases hu with (h|h)|h
  · obtain ⟨_,hq',_,hqn⟩ := mem_filter.mp hq
    exact hqn ((Nat.prime_dvd_prime_iff_eq hp hq').mp h ▸ hpn)
  · exact aux _ hr h
  exact aux _ hs h

def active (N : ℕ) (D : ℝ) := (P D).divisors.filter fun d => N.Coprime d

theorem spectrum_expansion (hn : 0 < N) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) :
    c.spectralMass N D = ∑ d ∈ active N D, coeff d * c.L N (residue N d) := by
  rw [c.spectralMass_eq hn]
  have he : c.L N (avoid N D) = ∑ d ∈ (P D).divisors, coeff d * c.L N (residue N d) := by
    simp only [L,avoid_eq,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro d hd hm
  have hc : ¬ N.Coprime d := fun h => hm (mem_filter.mpr ⟨hd,h⟩)
  rw [c.forced_zero hD hY (Nat.dvd_of_mem_divisors hd) hc,mul_zero]

theorem packet_bound (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    {A : Finset ℕ} (ha : A ⊆ active N D)
    (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : ∀ d ∈ A, c.T5 d J B₁) (a : ℕ → ℝ) :
    |(∑ d ∈ A, a d * c.L N (residue N d)) -
      (∑ d ∈ A, a d * c.L N (reference d))| / B .first N c.z ≤
    3*c.b / (2*√(N:ℝ)*V N c.z) *
      ∑ d ∈ A, |a d| * c.cost N d * Moment.price (B₁+J*log d) J := by
  rw [← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (B_pos hn .first c.z).le).trans ?_
  rw [sum_div,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd',hc⟩ := mem_filter.mp (ha hd)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    (c.F1_modulus hn hz hD hY (Nat.dvd_of_mem_divisors hd') hc hj hb (ht d hd))
    (abs_nonneg _)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedPowers -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Powers
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum
  vonMangoldt_apply_prime vonMangoldt_apply_pow vonMangoldt_ne_zero_iff)

def bases (m : ℕ) := (Icc 1 m).filter Nat.Prime

theorem count (m p : ℕ) (hp : p.Prime) (hm : p ≤ m) :
    (m:ℝ) * (log p / p) ≤ 2 * ∑ n ∈ Icc 1 m, if p ∣ n then log p else 0 := by
  let S := (Icc 1 (m/p)).image (fun k => k*p)
  have hs : S ⊆ (Icc 1 m).filter fun n => p ∣ n := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h₁ hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp h₂⟩, dvd_mul_left _ _⟩
  have he : S.card = m/p := by
    unfold S
    rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    simp
  have h1 := Nat.div_pos hm hp.pos
  have h2 := (Nat.lt_mul_div_succ m hp.pos).le.trans (Nat.mul_le_mul_left p
    (show m/p + 1 ≤ 2 * (m/p) by omega))
  have h3 : (m:ℝ) ≤ p * (2 * (↑(m/p:ℕ):ℝ)) := by exact_mod_cast h2
  have h4 := card_le_card hs
  rw [he] at h4
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← mul_div_assoc,div_le_iff₀ h0]
  have h5 := (Nat.cast_le.mpr h4 : (↑(m/p:ℕ):ℝ) ≤ _)
  nlinarith only [mul_le_mul_of_nonneg_right h3 (log_natCast_nonneg p),
    mul_le_mul_of_nonneg_right h5 (mul_nonneg h0.le (log_natCast_nonneg p))]

theorem avg (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ bases m, log p / p) ≤ 2 * log m := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => count m p (mem_filter.mp hp).2
    (mem_Icc.mp (mem_filter.mp hp).1).2)).trans ?_
  rw [← mul_sum,sum_comm]
  have h (n : ℕ) (hn : n ∈ Icc 1 m) :
      (∑ p ∈ bases m, if p ∣ n then log p else 0) ≤ log m := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp hn
    refine le_trans ?_ (log_le_log (by exact_mod_cast hp : 0 < (n:ℝ)) (by exact_mod_cast hl))
    rw [← sum_filter,← vonMangoldt_sum]
    have hs : ((bases m).filter (fun p => p ∣ n)) ⊆ n.divisors :=
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩
    exact (sum_congr rfl (fun _ h => (vonMangoldt_apply_prime
      (mem_filter.mp (mem_filter.mp h).1).2).symm)).le.trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp
  ring

def error (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n / √(n:ℝ)

theorem power_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    error (p^(k+2)) ≤ (log p / p) * (3/4:ℝ)^k := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hlog := log_natCast_nonneg p
  unfold error
  split
  · positivity
  rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp,Nat.cast_pow,
    pow_add,Real.sqrt_mul (by positivity),Real.sqrt_sq h0.le,show √((p:ℝ)^k) = (√(p:ℝ))^k by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [← pow_mul,mul_comm k, pow_mul, Real.sq_sqrt h0.le]]
  have hh : (√(p:ℝ))⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have ht := Real.sq_sqrt h0.le
    nlinarith [Real.sqrt_nonneg (p:ℝ)]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh k)
    (div_nonneg hlog h0.le) using 1
  simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]

theorem sum_error (m : ℕ) (hm : 0 < m) :
    (∑ n ∈ range (m+1), error n) ≤ 8*log m := by
  have hpos (n : ℕ) : 0 ≤ error n := by
    unfold error
    split
    · exact le_rfl
    exact div_nonneg vonMangoldt_nonneg (sqrt_nonneg _)
  let term (n p k : ℕ) := if n = p^(k+2) then error n else 0
  have ht (n p k : ℕ) : 0 ≤ term n p k := by unfold term; split <;> simp [hpos]
  have h (n : ℕ) (hn : n ∈ range (m+1)) :
      error n ≤ ∑ p ∈ bases m, ∑ k ∈ range m, term n p k := by
    by_cases he : error n = 0
    · rw [he]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ht _ _ _
    have hnp : ¬ n.Prime := by intro h; exact he (ite_eq_left h)
    have hv : vonMangoldt n ≠ 0 := by intro h; exact he (by simp [error,h])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
    have hk' : 2 ≤ k := by
      by_contra! hlt
      have h1 : k = 1 := by omega
      exact hnp (by simpa [h1] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hpm : p ∈ bases m := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
      (Nat.le_self_pow hk.ne' p).trans hn'⟩,hp⟩
    have hkm : k-2 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    refine le_trans ?_ (single_le_sum (f:=fun q => ∑ i ∈ range m, term (p^k) q i)
      (fun _ _ => sum_nonneg fun _ _ => ht _ _ _) hpm)
    refine le_trans ?_ (single_le_sum (f:=term (p^k) p) (fun _ _ => ht _ _ _) hkm)
    simp [term,Nat.sub_add_cancel hk']
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hj (p : ℕ) (hp : p ∈ bases m) :
      (∑ n ∈ range (m+1), ∑ k ∈ range m, term n p k) ≤ (log p / p) * 4 := by
    rw [sum_comm]
    refine le_trans (b := ∑ k ∈ range m, (log p / p)*(3/4:ℝ)^k) ?_ ?_
    · refine sum_le_sum fun k _ => ?_
      simp only [term,sum_ite_eq']
      split
      · exact power_bound (mem_filter.mp hp).2 k
      have := log_natCast_nonneg p
      positivity
    rw [← mul_sum, geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (log_natCast_nonneg _) (by positivity))
    rw [div_le_iff_of_neg (by norm_num : (3/4:ℝ)-1 < 0)]
    linarith [show 0 ≤ (3/4:ℝ)^m by positivity]
  refine (sum_le_sum hj).trans ?_
  rw [← sum_mul]
  linarith [avg m hm]

end SpectralChen.Intervals.Rows.Ordered.Powers
end
end

/- SpectralChen.Reflection.GlobalOrderedSpacing -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SpectralChen.Intervals.Fourier
variable (c : Cell) {N p : ℕ} {L : ℝ}

theorem step (hp : 0 < p) :
    1 / √(p:ℝ) ≤ 2 * (√(p:ℝ) - √(↑(p-1:ℕ):ℝ)) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ (by positivity)]
  have he := sq_nonneg (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))
  have ha := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (p-1))
  have hb := Real.sq_sqrt hp0.le
  rw [Nat.cast_sub hp,Nat.cast_one] at ha he ⊢
  nlinarith only [ha,hb,he]

theorem telescoping (Q : ℕ) :
    (∑ p ∈ range (Q+1), (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))) = √(Q:ℝ) := by
  induction Q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.add_sub_cancel]
    ring

theorem spacing_bound (N : ℕ) : spacing (c.short N) c.Q ≤ 4 * (c.Q:ℝ) := by
  have hs : c.short N ⊆ range (c.Q+1) := filter_subset _ _
  have h (p : ℕ) (hp : p ∈ c.short N) :
      √((c.Q:ℝ)/p) - 1 ≤ √(c.Q:ℝ) * (2 * (√(p:ℝ) - √(↑(p-1:ℕ):ℝ))) := by
    refine (sub_le_self _ zero_le_one).trans ?_
    rw [Real.sqrt_div (by positivity),div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (step (mem_filter.mp hp).2.1.pos) (sqrt_nonneg _)
  have hh := sum_le_sum h
  rw [← mul_sum,← mul_sum] at hh
  have hg := sum_le_sum_of_subset_of_nonneg hs
    (f:=fun p : ℕ => √(p:ℝ) - √(↑(p-1:ℕ):ℝ)) (fun p _ _ => sub_nonneg.mpr
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)))
  rw [telescoping] at hg
  unfold spacing
  have he := mul_le_mul_of_nonneg_left hg (sqrt_nonneg (c.Q:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at he
  linarith only [hh,he]

theorem mass_bound (N : ℕ) (hl : 4600 ≤ L) :
    Fourier.mass ((infinite L hl).short N) ≤ 8 := by
  let b := infinite L hl
  have hQ : b.Q = ⌊exp (L/3)⌋₊ := infinite_Q L hl
  have hQ0 : 0 < b.Q := hQ.symm ▸ (show 0 < ⌊exp (L/3)⌋₊ from
    Nat.le_floor (by simpa using one_le_exp_iff.mpr (by linarith : 0 ≤ L/3)))
  have hp : b.short N ⊆ Powers.bases b.Q := by
    intro p h
    have hpr := (mem_filter.mp h).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,b.short_le N p h⟩,hpr⟩
  have ha : 0 < b.Z := by simp only [b,infinite]; linarith
  apply le_of_mul_le_mul_left _ ha
  unfold Fourier.mass
  rw [mul_sum]
  have ht (p : ℕ) (h : p ∈ b.short N) : b.Z * (1/(p:ℝ)) ≤ log p / p := by
    obtain ⟨_,hp,hz,_⟩ := mem_filter.mp h
    have hw := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mpr hz
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hw.le (by positivity)
  refine (sum_le_sum ht).trans ((sum_le_sum_of_subset_of_nonneg hp
    (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity))).trans
    ((Powers.avg _ hQ0).trans ?_))
  have hQ' : (b.Q:ℝ) ≤ exp (L/3) := hQ ▸ Nat.floor_le (exp_pos _).le
  have hh := log_le_log (Nat.cast_pos.mpr hQ0) hQ'
  rw [log_exp] at hh
  change 2 * log b.Q ≤ 0.089 * L * 8
  linarith

theorem cost_bound (N d : ℕ) (hl : 4600 ≤ L) :
    (infinite L hl).cost N d ≤ 3 + 2 * √(exp (L/3) / d) := by
  let b := infinite L hl
  have hs := b.spacing_bound N
  have hq : (b.Q:ℝ) ≤ exp (L/3) := by
    rw [show b.Q = _ from infinite_Q L hl]
    exact Nat.floor_le (exp_pos _).le
  have h := add_le_add (mass_bound N hl)
    (div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hq
      (by norm_num : (0:ℝ) ≤ 4))) (by positivity : (0:ℝ) ≤ d))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h.trans ?_⟩
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg (exp (L/3) / d),
    Real.sq_sqrt (by positivity : 0 ≤ exp (L/3) / d)]

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedFiniteSpacing -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real Finset SpectralChen.Intervals.Fourier
variable (c : Cell)

theorem spacing_sharp (N : ℕ) : spacing (c.short N) c.Q ≤ 2 * (c.Q:ℝ) := by
  let S := (range (c.Q+1)).erase 0
  have hs : c.short N ⊆ S := fun p hp => mem_erase.mpr
    ⟨(mem_filter.mp hp).2.1.ne_zero, (mem_filter.mp hp).1⟩
  have hu (p : ℕ) (hp : p ∈ S) :
      0 ≤ √((c.Q:ℝ)/p)-1 := by
    have hp0 : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp hp).1
    have hle : (p:ℝ) ≤ c.Q := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hp).2)
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr ((one_le_div hp0).mpr hle))
  have hh (p : ℕ) (hp : p ∈ S) :
      √((c.Q:ℝ)/p) ≤ √(c.Q:ℝ) * (2 * (√(p:ℝ)-√(↑(p-1:ℕ):ℝ))) := by
    rw [Real.sqrt_div (by positivity),div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (step (Nat.pos_of_ne_zero (mem_erase.mp hp).1))
      (sqrt_nonneg _)
  have he := sum_le_sum hh
  have htel : ∑ p ∈ S, (√(p:ℝ)-√(↑(p-1:ℕ):ℝ)) = √(c.Q:ℝ) := by
    unfold S
    have h := sum_erase_add (range (c.Q+1))
      (fun p : ℕ => √(p:ℝ)-√(↑(p-1:ℕ):ℝ)) (by simp : 0 ∈ range (c.Q+1))
    rw [telescoping] at h
    simpa using h
  rw [← mul_sum,← mul_sum,htel,mul_left_comm,Real.mul_self_sqrt (by positivity)] at he
  have hcard : S.card = c.Q := by
    unfold S
    rw [card_erase_of_mem (by simp),card_range,Nat.add_sub_cancel]
  unfold spacing
  refine mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hu p hp)).trans ?_) (by norm_num)
  rw [sum_sub_distrib,sum_const,hcard,nsmul_eq_mul]
  linarith

theorem spacing_finite (N : ℕ) :
    spacing (c.short N) c.Q ≤ 2 * exp (c.b-2*c.Y) :=
  (c.spacing_sharp N).trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (exp_pos _).le) (by norm_num))

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Transfer.GlobalResolventMiddleTarget -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d R : ℕ} {D J B₁ : ℝ}

theorem actual_target (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖(c.rectangle N τ).original R d - (c.rectangle N τ).main d‖ ≤ c.cost N d * K^2 := by
  have ho := modulus_odd hd
  have : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  exact (c.rectangle N τ).actual_bound ho hc (c.long_unit hD hY hd) (c.short_odd hz N)
    (c.short_le N) (fun p _ => (Fourier.mellin_norm τ p).le) hk ht

theorem residue_target (N R d : ℕ) (τ : ℝ) :
    c.integrand N (residue R d) τ =
      (c.rectangle N τ).original R d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,wave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring

theorem integrated_target (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    |c.L N (residue R d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * c.energy N K := by
  let F := residue R d - reference d
  have he : c.L N F = c.L N (residue R d) - c.L N (reference d) := by
    simp only [L,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.integrand N F τ =
      ((c.rectangle N τ).original R d - (c.rectangle N τ).main d) * c.transform N τ := by
    rw [sub_mul,← c.residue_target,← c.reference_eq N d τ (c.long_unit hD hY hd)]
    simp only [integrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.integrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖c.transform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual_target hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.L_mellin (c.convergence hn),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold energy
  ring

theorem T8_T9_target (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue R d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * (√(N:ℝ) * Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := c.kernel_energy hn (Moment.major_continuous _ _) h.1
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
  refine (c.integrated_target hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

end SpectralChen.Intervals.Rows.Ordered.Cell

end
end

/- SpectralChen.Reflection.GlobalOrderedShortGrid -/
section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid

def T : Nat := 1000000000000000

def step (a u : Nat) := (a*u+99999999)/100000000

def density (y i : Nat) :=
  if i+2048 ≤ y then 1004 else
  if i+1664 ≤ y then 1011 else
  if i+1152 ≤ y then 1040 else 1387

def fee (y z i a : Nat) :=
  let d := max z (y-i)
  ((a-T)*128+(d-1))/d

def run (y z u i a r h b : Nat) : Nat → Bool
  | 0 => decide (10*b ≤ u*T*T)
  | n+1 =>
    let a' := step a 100391389
    let r' := step r 99221794
    let h' := fee y z (i+1) a'
    decide (h ≤ h') &&
      run y z u (i+1) a' r' h' (b+(h'-h)*density y i*r) n

def valid (y z u : Nat) := run y z u 0 T T 0 0 2560 = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper08 : run 2608 800 598 0 T T 0 0 2560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper08b : run 2912 800 523 0 T T 0 0 2560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper08c : run 3296 800 449 0 T T 0 0 2560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper08d : run 3680 800 399 0 T T 0 0 2560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper07 : run 2320 624 698 0 T T 0 0 2560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem upper06 : run 2096 624 809 0 T T 0 0 2560 = true := by decide +kernel

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
end
