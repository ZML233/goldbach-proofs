import Conjectures.Goldbach.ZwsAll.BetaSharp
import Conjectures.Goldbach.ZwsAll.Batch03
import Conjectures.Goldbach.ZwsAll.Batch01

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedShift -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open DirichletPoisson SmoothingLimit Real MeasureTheory Set
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s R A C : ℝ}

def atHeight (t : ℝ) (z : ℂ) := z - (t:ℂ)*Complex.I
def phase (t x : ℝ) := Complex.exp (-((t:ℂ)*Complex.I) * x)
def weighted (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  smoothlimit_gm_coefficient χ n * phase t (log n)
def term (χ : DirichletCharacter ℂ q) (s t : ℝ) (n : ℕ) :=
  weighted χ t n * (exp (-s*log n):ℂ)
def euler (χ : DirichletCharacter ℂ q) (s t : ℝ) := ∑' n, term χ s t n

theorem height_re (t : ℝ) (z : ℂ) : (atHeight t z).re = z.re := by simp [atHeight]
theorem height_im (t : ℝ) (z : ℂ) : (atHeight t z).im = z.im - t := by simp [atHeight]
theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by simp [phase,Complex.norm_exp]

omit [NeZero q] in
theorem euler_norm (χ : DirichletCharacter ℂ q) (s t : ℝ) (n : ℕ) :
    ‖term χ s t n‖ =
      ‖LSeries.term (smoothlimit_gm_coefficient χ) (s:ℂ) n‖ := by
  have he : LSeries.term (smoothlimit_gm_coefficient χ) (s:ℂ) n =
      smoothlimit_gm_coefficient χ n * (exp (-s*log n):ℂ) := by
    have hf : smoothlimit_gm_coefficient χ 0 = 0 := by simp [smoothlimit_gm_coefficient]
    rcases eq_or_ne n 0 with rfl|hn
    · simp [hf]
    have hlog : Complex.log (n:ℂ) = (log (n:ℝ):ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [he,term,weighted,norm_mul,norm_mul,phase_norm,mul_one,norm_mul]

omit [NeZero q] in
theorem term_sum (χ : DirichletCharacter ℂ q) (hs : 1 < s) (t : ℝ) :
    Summable (fun n => ‖term χ s t n‖) := by
  have h : LSeriesSummable (smoothlimit_gm_coefficient χ) (s:ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (s := (s : ℂ)) (by simpa using hs)
  simp_rw [euler_norm]
  exact h.norm

theorem sphere (hp : χ.IsPrimitive) (t : ℝ) (hA : 0 < A) (hC : 0 < C) :
    Summable (fun z : spectrum_zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ) *
      (C / (A^2 + (z.val.im-t)^2))) := by
  let K (x : ℝ) := C/(A^2+x^2)
  have h₀ : 0 < C/A^2 := by positivity
  have h₁ : 0 < C/A := by positivity
  have h := (spectrum_weighted_tsum_le χ hp t K h₀ h₁ hC
    (fun x _ => by unfold K; positivity)
    (fun x _ => div_le_div_of_nonneg_left hC.le (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
    (fun x hx => by
      rw [div_div]
      exact div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith [sq_nonneg (A-x)]))
    (fun x hx => div_le_div_of_nonneg_left hC.le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _)))).1
  simpa only [K,sq_abs] using h

theorem kernel_norm {z : ℂ} (hA : 0 < A) (h₁ : A ≤ s-z.re) (h₂ : A ≤ R-z.re) :
    ‖poisson_kernel s R z‖ ≤ |R-s|/(A^2+z.im^2) := by
  have hf {x : ℝ} (hx : A ≤ x-z.re) : A^2 + z.im^2 ≤ ‖(x:ℂ)-z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub]
    nlinarith [pow_le_pow_left₀ hA.le hx 2]
  have hn {x : ℝ} (hx : A ≤ x-z.re) : (x:ℂ)-z ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have he : poisson_kernel s R z = ((R:ℂ)-s)/(((s:ℂ)-z)*((R:ℂ)-z)) := by
    unfold poisson_kernel
    field_simp [hn h₁,hn h₂]
    ring
  rw [he,norm_div,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  rcases le_total ‖(s:ℂ)-z‖ ‖(R:ℂ)-z‖ with h|h
  · exact (hf h₁).trans (by rw [pow_two]; gcongr)
  exact (hf h₂).trans (by rw [pow_two]; gcongr)

def zeroTerm (χ : DirichletCharacter ℂ q) (s R t : ℝ) (z : ℂ) :=
  smoothlimit_gm_multiplicity χ z * poisson_kernel s R (atHeight t z)
def trivialTerm (χ : DirichletCharacter ℂ q) (s R t : ℝ) (j : ℕ) :=
  poisson_kernel s R (atHeight t (GoldbachR581.dirichletTrivialZero χ j))

theorem zero_sum (hp : χ.IsPrimitive) (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    Summable (fun z => ‖zeroTerm χ s R t z‖) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) *
    ((|R-s|+1)/((s-1)^2+(z.im-t)^2))
  have hu : Summable (S.indicator G) := (summable_subtype_iff_indicator (s:=S)).mp
    (sphere hp t (by linarith : 0 < s-1) (by positivity : 0 < |R-s|+1))
  refine hu.of_nonneg_of_le (fun z => norm_nonneg _) fun z => ?_
  by_cases hz : z ∈ S
  · have h : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := hz
    rw [zeroTerm,smoothlimit_gm_multiplicity,ite_eq_left h,norm_mul,Complex.norm_natCast,
      indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have he := kernel_norm (s:=s) (R:=R) (z:=atHeight t z) (by linarith : 0 < s-1)
      (by rw [height_re]; linarith [h.2.1]) (by rw [height_re]; linarith [h.2.1])
    rw [height_im] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h : ¬(0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) := hz
  simp [zeroTerm,smoothlimit_gm_multiplicity,h,indicator_of_notMem hz]

omit [NeZero q] in
theorem trivial_sum (χ : DirichletCharacter ℂ q) (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    Summable (fun j => ‖trivialTerm χ s R t j‖) := by
  have hm : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have h : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine (hm.mul_left |R-s|).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hz : (GoldbachR581.dirichletTrivialZero χ n).re ≤ -(2*(n:ℝ)) := by
    unfold GoldbachR581.dirichletTrivialZero
    split_ifs <;> simp [Complex.mul_re]
  unfold trivialTerm
  refine (kernel_norm (by positivity : 0 < (n:ℝ)+1)
    (by rw [height_re]; linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by rw [height_re]; linarith [Nat.cast_nonneg (α:=ℝ) n])).trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedPoisson -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open DirichletPoisson SmoothingLimit Real MeasureTheory Set
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s R A : ℝ}

theorem explicit (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    (∑' z, zeroTerm χ s R t z) =
      euler χ R t - euler χ s t - ∑' j, trivialTerm χ s R t j := by
  have hz (z : ℂ) (h : smoothlimit_gm_multiplicity χ z ≠ 0) : (atHeight t z).re ≤ 1 := by
    rw [height_re]
    by_cases h₀ : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact h₀.2.1.le
    exact (h (by simp [smoothlimit_gm_multiplicity,h₀])).elim
  have ht (j : ℕ) : (atHeight t (GoldbachR581.dirichletTrivialZero χ j)).re ≤ 1 := by
    rw [height_re]
    exact (GoldbachR581.dirichletTrivialZero_re_nonpos χ j).trans zero_le_one
  have hf := poisson_explicit_of_compact (x := fun n : ℕ => log n) (c := weighted χ t)
    hs hr hz ht (term_sum χ hs t) (zero_sum hp hs hr t) (trivial_sum χ hs hr t)
  have he := hf (by
    intro w hw a b ha hsupp hsum
    let f : ℝ → ℂ := fun x => phase t x * w x
    have hcont : Continuous f := by unfold f phase; fun_prop
    have hsup : tsupport f ⊆ Icc a b := by
      refine (closure_mono ?_).trans hsupp
      intro x hx hwx
      exact hx (by simp [f,hwx])
    have hwave (z : ℂ) : smoothlimit_laplace f z = poisson_laplace w (atHeight t z) := by
      unfold smoothlimit_laplace poisson_laplace
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [f,phase,atHeight]
      rw [mul_comm _ (w x:ℂ),mul_assoc,← Complex.exp_add]
      ring_nf
    have ha' : Summable (fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ
        (smoothlimit_laplace f) z‖) := by
      simp_rw [← smoothlimit_gm_term_eq,hwave]
      exact hsum
    have h := smoothlimit_gm_continuous_formula grh hp hcont ha hsup ha'
    rw [smoothlimit_primeSum,ite_eq_right hq,zero_sub] at h
    simp_rw [← smoothlimit_gm_term_eq,hwave] at h
    simpa only [weighted,f,mul_assoc] using h)
  have hterm (n : ℕ) : weighted χ t n * (poisson_base s R 0 (log n):ℂ) =
      term χ s t n - term χ R t n := by
    simp only [poisson_base,sub_zero,max_eq_right (log_natCast_nonneg _),
      Complex.ofReal_sub,mul_sub,term]
  simp_rw [hterm] at he
  rw [(term_sum χ hs t).of_norm.tsum_sub (term_sum χ (hs.trans_le hr) t).of_norm] at he
  unfold zeroTerm euler trivialTerm
  linear_combination he

def K (A t : ℝ) (z : ℂ) := A / (A^2+(z.im-t)^2)

def density (χ : DirichletCharacter ℂ q) (A t : ℝ) (z : ℂ) :=
  ‖smoothlimit_gm_multiplicity χ z‖ * K A t z

def mass (χ : DirichletCharacter ℂ q) (A t : ℝ) := ∑' z, density χ A t z

theorem density_sum (hp : χ.IsPrimitive) (hA : 0 < A) (t : ℝ) :
    Summable (density χ A t) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) * K A t z
  have h : Summable (S.indicator G) := (summable_subtype_iff_indicator (s:=S)).mp
    (sphere hp t hA hA)
  apply h.congr
  intro z
  simp only [density,smoothlimit_gm_multiplicity,Set.indicator,G,S,Set.mem_ofPred_eq]
  split <;> simp

theorem mass_center (χ : DirichletCharacter ℂ q) (A : ℝ) :
    mass χ A 0 = poissonlimit_sum χ A := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G (z : ℂ) := (analyticOrderNatAt χ.LFunction z : ℝ) * K A 0 z
  have h : density χ A 0 = S.indicator G := by
    funext z
    simp only [density,smoothlimit_gm_multiplicity,Set.indicator,G,S,Set.mem_ofPred_eq]
    split <;> simp
  rw [mass,h,← tsum_subtype]
  simp only [G,K,sub_zero]
  rfl

theorem mass_difference (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    (hs : 1 < s) (hr : s ≤ R) (t : ℝ) :
    mass χ (s-1/2) t - mass χ (R-1/2) t =
      (euler χ R t).re - (euler χ s t).re - ∑' j, (trivialTerm χ s R t j).re := by
  have he := congrArg Complex.re (explicit hq hp grh hs hr t)
  rw [Complex.re_tsum (zero_sum hp hs hr t).of_norm,Complex.sub_re,Complex.sub_re,
    Complex.re_tsum (trivial_sum χ hs hr t).of_norm] at he
  rw [← he,mass,mass,← (density_sum hp (by linarith : 0 < s-1/2) t).tsum_sub
    (density_sum hp (by linarith : 0 < R-1/2) t)]
  refine tsum_congr fun z => ?_
  by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
  · have hr' := smoothlimit_gm_line grh hp hz
    simp only [density,K,zeroTerm,smoothlimit_gm_multiplicity,ite_eq_left hz]
    simp only [Complex.norm_natCast,poisson_kernel,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Complex.sub_re,Complex.inv_re,Complex.normSq_apply,
      Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,height_re,height_im,hr',div_eq_mul_inv]
    ring
  simp [density,zeroTerm,smoothlimit_gm_multiplicity,hz]

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedTrivial -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset

theorem log_sinh {x : ℝ} (hx : 1 ≤ x) :
    log x * √x ≤ x-1 := by
  have h := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ √x by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; simpa))
  have h0 : 0 < x := by linarith
  rw [sinh_eq,exp_neg,exp_log (by positivity),log_sqrt h0.le] at h
  have he := mul_le_mul_of_nonneg_right h (sqrt_nonneg x)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,Real.mul_self_sqrt h0.le,
    inv_mul_cancel₀ (by positivity)] at he
  linarith

theorem log_lower {x : ℝ} (hx : 1 ≤ x) : 2*(x-1)/(x+1) ≤ log x := by
  have h0 : 0 < x+1 := by linarith
  have hl := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hx) h0.le)
    ((div_lt_one h0).mpr (by linarith : x-1 < x+1)) 1
  have he : (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    have hd : 1-(x-1)/(x+1) ≠ 0 := sub_ne_zero.mpr
      ((div_lt_one h0).mpr (by linarith)).ne'
    field_simp
    ring
  rw [he] at hl
  norm_num at hl
  rw [mul_div_assoc]
  linarith

def radial (x t : ℝ) := log (x^2+t^2) / 4
def localLoss (x t : ℝ) := if x < t then 1/t^2 else 0

theorem radial_step {x t : ℝ} (hx : 2 ≤ x) (ht : 0 ≤ t) :
    radial (x+2) t - radial x t ≤ x/(x^2+t^2) + localLoss x t := by
  have hx0 : 0 < x := by linarith
  let D := x^2+t^2
  let r := ((x+2)^2+t^2)/D
  have hD : 0 < D := by unfold D; positivity
  have hr : 1 ≤ r := (one_le_div hD).mpr (by unfold D; linarith)
  have he : radial (x+2) t - radial x t = log r / 4 := by
    unfold radial r D
    rw [log_div (by positivity) (by positivity)]
    ring
  have er : r-1 = 4*(x+1)/D := by unfold r D; field_simp; ring
  rw [he,localLoss]
  split
  · rename_i h
    have h₁ := log_le_sub_one_of_pos (by linarith : 0 < r)
    rw [er] at h₁
    have ht' := hx0.trans h
    have h₂ : 1/D ≤ 1/t^2 := one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
    change log r / 4 ≤ x / D + _
    linarith [show 4*(x+1)/D = 4*(x/D + 1/D) by ring]
  rename_i h
  have htx : t^2 ≤ x^2 := pow_le_pow_left₀ ht (not_lt.mp h) _
  have h₁ : x+1 ≤ √r*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ r)]
    unfold r D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htx (by positivity : 0 ≤ 2*x+1),sq_nonneg x]
  have h₂ := log_sinh hr
  rw [er] at h₂
  rw [add_zero]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √r)
  change log r / 4 * √r ≤ x/D * √r
  have h₃ := div_le_div_of_nonneg_right h₁ hD.le
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem loss_bound {a t : ℝ} (ha : 2 ≤ a) (ht : a < t) :
    radial a t + 1/(2*t) ≤ log (a+1+t)/2 := by
  let r := (a+1+t)^2/(a^2+t^2)
  have ha0 : 0 < a := by linarith
  have ht0 := ha0.trans ht
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < a^2+t^2)).mpr (by nlinarith)
  have hl : 2/t ≤ 2*(r-1)/(r+1) := by
    rw [div_le_div_iff₀ ht0 (by linarith : 0 < r+1)]
    unfold r
    field_simp
    have aux : 0 ≤ (a-2)*(t^2-t-1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith only [aux,mul_le_mul_of_nonneg_left ht.le ha0.le,show 0 ≤ 4*t^2-5*t-5 by nlinarith]
  have h := hl.trans (log_lower hr)
  unfold r at h
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  unfold radial
  rw [show 1/(2*t) = (2/t)/4 by ring]
  linarith

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedProgression -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter DirichletPoisson
open scoped Topology Classical

variable {a t s A : ℝ} {q : ℕ}

theorem loss_total (ha : 2 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    radial a t + ∑ j ∈ range n, localLoss (a+2*j) t ≤ log (a+1+t)/2 := by
  by_cases h : a < t
  · have hp := show 0 < t by linarith
    refine le_trans (add_le_add le_rfl ?_) (loss_bound ha h)
    unfold localLoss
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs : ((range n).filter fun j : ℕ => a+2*j < t) ⊆ range ⌊t/2⌋₊ := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      apply mem_range.mpr
      exact Nat.le_floor (by push_cast; linarith : (↑(j+1:ℕ):ℝ) ≤ t/2)
    have hc := card_le_card hs
    rw [card_range] at hc
    have h' := (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity : 0 ≤ t/2))
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1/t^2)).trans_eq ?_
    field_simp
  have he (j : ℕ) : ¬ a + 2*j < t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  simp only [localLoss,ite_eq_right (he _),sum_const_zero,add_zero,radial]
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (by positivity : 0 < a^2+t^2)
    (by nlinarith : a^2+t^2 ≤ (a+1+t)^2)
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem smooth_lower (ha : 2 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    log (a+2*n)/2 - log (a+1+t)/2 ≤
      ∑ j ∈ range n, (a+2*j)/((a+2*j)^2+t^2) := by
  have h := sum_le_sum (s:=range n) (fun j _ => radial_step
    (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 2 ≤ a+2*j) ht)
  have h' : ∀ j : ℕ, a+2*j+2 = a+2*(↑(j+1:ℕ):ℝ) := by intro j; push_cast; ring
  simp_rw [h'] at h
  rw [sum_range_sub (fun j : ℕ => radial (a+2*j) t),Nat.cast_zero,mul_zero, add_zero,sum_add_distrib] at h
  have ha0 : 0 < a := by linarith
  have hh := log_le_log (show 0 < (a+2*n)^2 by positivity)
    (le_add_of_nonneg_right (sq_nonneg t))
  rw [log_pow] at hh
  norm_num at hh
  have he := loss_total ha ht n
  unfold radial at h he
  linarith only [h,he,hh]

theorem harmonic_upper (hA : 0 < A) (n : ℕ) :
    (∑ j ∈ range n, 1/(A+2*j+2)) ≤ (log (A+2*n)-log A)/2 := by
  have hh (j : ℕ) : 1/(A+2*j+2) ≤ (log (A+2*↑(j+1:ℕ))-log (A+2*j))/2 := by
    let x := A+2*j
    have h0 : 0 < x := by unfold x; positivity
    rw [show A+2*↑(j+1:ℕ) = x+2 by unfold x; push_cast; ring]
    have h := log_le_sub_one_of_pos (by positivity : 0 < x/(x+2))
    rw [log_div (by positivity) (by positivity)] at h
    have he : x/(x+2) - 1 = -2/(x+2) := by field_simp; ring
    rw [he] at h
    change 1/(x+2) ≤ (log (x+2)-log x)/2
    rw [show -2/(x+2) = -2*(1/(x+2)) by ring] at h
    linarith
  refine (sum_le_sum (fun j _ => hh j)).trans_eq ?_
  rw [← sum_div,sum_range_sub (fun j : ℕ => log (A+2*j))]
  simp

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedEuler -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_apply vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Topology

def major (n : ℕ) := vonMangoldt n / (n:ℝ)^2

theorem major_nonneg (n : ℕ) : 0 ≤ major n :=
  div_nonneg vonMangoldt_nonneg (sq_nonneg _)

theorem major_small (n : ℕ) : major n ≤ log n.minFac / (n:ℝ)^2 := by
  unfold major
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [vonMangoldt_apply]
  split
  · exact le_rfl
  exact log_natCast_nonneg _

theorem small_logs (x : ℝ) (hx : 0 < x) (n : ℕ) :
    log x ≤ 0.694*n + x/2^n-1 := by
  have h := log_le_sub_one_of_pos (show 0 < x/2^n by positivity)
  rw [log_div hx.ne' (by positivity),log_pow] at h
  nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem major_finite : (∑ n ∈ range 10, major n) + (log 9+1)/9 ≤ 0.85 := by
  have h := sum_le_sum (s:=range 10) (fun n _ => major_small n)
  norm_num [sum_range_succ, show Nat.minFac 0 = 2 by norm_num,
    show Nat.minFac 1 = 1 by norm_num,
    show Nat.minFac 2 = 2 by norm_num,
    show Nat.minFac 3 = 3 by norm_num,
    show Nat.minFac 4 = 2 by norm_num,
    show Nat.minFac 5 = 5 by norm_num,
    show Nat.minFac 6 = 2 by norm_num,
    show Nat.minFac 7 = 7 by norm_num,
    show Nat.minFac 8 = 2 by norm_num,
    show Nat.minFac 9 = 3 by norm_num] at h ⊢
  linarith only [h,log_two_lt_d9,small_logs 3 (by norm_num) 2,small_logs 5 (by norm_num) 2,
    small_logs 7 (by norm_num) 3,small_logs 9 (by norm_num) 3]

theorem major_step {x : ℝ} (hx : 9 ≤ x) :
    log (x+1)/(x+1)^2 + (log (x+1)+1)/(x+1) ≤ (log x+1)/x := by
  have hx0 : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx0.ne',show (x+1)/x-1=1/x by field_simp;ring] at hl
  have ht := (le_div_iff₀ hx0).mp hl
  have hg := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ x by linarith)
  rw [log_pow] at hg
  norm_num at hg
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x+2),hg,log_two_gt_d9]

theorem major_partial {m : ℕ} (hm : 10 ≤ m) :
    (∑ n ∈ range m, major n) + (log (↑(m-1:ℕ):ℝ)+1)/(↑(m-1:ℕ):ℝ) ≤ 0.85 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num; convert major_finite using 1; norm_num
  | succ m hm ih =>
    have hx : (9:ℝ) ≤ (↑(m-1:ℕ):ℝ) := by exact_mod_cast (show 9 ≤ m-1 by omega)
    have h := major_step hx
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at h
    have ht : major m ≤ log m/(m:ℝ)^2 :=
      div_le_div_of_nonneg_right vonMangoldt_le_log (sq_nonneg _)
    rw [sum_range_succ, Nat.succ_sub_one]
    linarith only [ih,h,ht]

variable {q : ℕ}

theorem term_two (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖term χ 2 t n‖ ≤ major n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [term,weighted,norm_mul,norm_mul,phase_norm,mul_one,SmoothingLimit.smoothlimit_gm_coefficient,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,neg_mul,exp_neg,two_mul,exp_add,exp_log hn0,
    major,div_eq_mul_inv,pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)

theorem sum_two (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ∑' n, ‖term χ 2 t n‖ ≤ 0.85 := by
  refine le_of_tendsto ((term_sum χ (by norm_num : (1:ℝ)<2) t).hasSum.tendsto_sum_nat) ?_
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact (sum_le_sum (fun n _ => term_two χ t n)).trans
    ((le_add_of_nonneg_right (div_nonneg (add_nonneg (log_natCast_nonneg _) zero_le_one)
      (Nat.cast_nonneg _))).trans (major_partial hm))

theorem euler_two (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 2 t‖ ≤ 0.85 :=
  (norm_tsum_le_tsum_norm (term_sum χ (by norm_num : (1:ℝ)<2) t)).trans (sum_two χ t)

theorem euler_large (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 128.5 t‖ ≤ 0.02 := by
  have he (n : ℕ) : ‖term χ 128.5 t n‖ ≤ 0.02 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-(126.5)*log x) ≤ 0.02 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (126.5*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-128.5*log x) ≤ 0.02 * (‖_‖ * exp (-2*log x))
    rw [show -128.5*log x = -126.5*log x + -2*log x by ring,exp_add,mul_left_comm (0.02:ℝ)]
    gcongr
  have h := term_sum χ (by norm_num : (1:ℝ)<128.5) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedLimit -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {A : ℝ}

def slack (t : ℝ) := 2+3*(|t|+t^2)

theorem K_compare (hA : 1 ≤ A) (t : ℝ) (z : ℂ) :
    K (A+2-1/2) t z ≤ (1+slack t/A)*K A 0 z := by
  let r := z.im - t
  let C := |t| + t^2
  have ha : 0 < A := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ : A^2+z.im^2 ≤ (1+C/A)*(A^2+r^2) := by
    have hrt : 2*A*r*t ≤ |t| *(A^2+r^2) := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
        nlinarith only [mul_nonneg ht (sq_nonneg (A-r))]
      rw [abs_of_nonpos ht]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg (A+r))]
    have hsq : A ≤ A^2+r^2 := by nlinarith [sq_nonneg r]
    have he : z.im = r+t := by unfold r; ring
    rw [he]
    unfold C
    field_simp
    nlinarith only [hrt,mul_le_mul_of_nonneg_right hsq (sq_nonneg t)]
  have h₂ : (A+2-1/2)*(1+C/A) ≤ A+slack t := by
    change _ ≤ A+(2+3*C)
    field_simp
    nlinarith
  unfold K
  rw [sub_zero,← mul_div_assoc,show (1+slack t/A)*A = A+slack t by field_simp]
  have hs : 0 < slack t := by unfold slack; positivity
  have hB : 0 < A+2-1/2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₁ hB.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul h₂ (by unfold r; nlinarith) (by positivity) (by positivity))

theorem mass_compare (hp : χ.IsPrimitive) (hA : 1 ≤ A) (t : ℝ) :
    mass χ (A+2-1/2) t ≤ (1+slack t/A)*mass χ A 0 := by
  unfold mass
  rw [← tsum_mul_left]
  refine (density_sum hp (by linarith) t).tsum_le_tsum (fun z => ?_)
    ((density_sum hp (by linarith) 0).mul_left _)
  unfold density
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (K_compare hA t z) (norm_nonneg _)

theorem center_limit (hp : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun A => (1+slack t/A)*mass χ A 0 - log A/2) atTop
      (𝓝 ((log q-log (2*π))/2)) := by
  have h0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h : Tendsto (fun A => mass χ A 0 - log A/2) atTop (𝓝 ((log q-log (2*π))/2)) := by
    have ht := (poissonlimit_tendsto χ hp).add_const ((log q-log (2*π))/2)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
    rw [mass_center,log_div (by positivity) (by positivity),log_mul h0.ne' hA.ne']
    ring
  have h' := (h.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add
    ((Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.div_const 2)
  have hu : Tendsto (fun A => mass χ A 0 / A) atTop (𝓝 0) := by
    simp only [id_eq,zero_div,add_zero] at h'
    refine h'.congr fun A => ?_
    ring
  have hr := h.add (hu.const_mul (slack t))
  rw [mul_zero,add_zero] at hr
  refine hr.congr fun A => ?_
  ring

omit [NeZero q] in
theorem euler_limit (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Tendsto (fun A : ℝ => euler χ (A+2) t) atTop (𝓝 0) := by
  have he (n : ℕ) : Tendsto (fun A : ℝ => term χ (A+2) t n) atTop (𝓝 0) := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    have hlog := log_pos (by exact_mod_cast (show 1 < n+2 by omega) : 1 < (↑(n+2:ℕ):ℝ))
    have h0 : Tendsto (fun A : ℝ => -(A+2)*log (↑(n+2:ℕ):ℝ)) atTop atBot := by
      simpa only [neg_mul, Function.comp_def,id_eq] using (tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_id).atTop_mul_const
        hlog))
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp h0)).const_mul (weighted χ t (n+2))
    simpa only [Complex.ofReal_zero,mul_zero,term,Function.comp_apply] using h
  have h := tendsto_tsum_of_dominated_convergence (f:=fun A : ℝ => term χ (A+2) t)
    (g:=fun _ : ℕ => (0:ℂ)) (term_sum χ (by norm_num : (1:ℝ)<2) t) he (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with A hA n
      rw [euler_norm,euler_norm]
      exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hA) n)
  simpa [euler] using h

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedDualKernel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real SmoothingLimit

theorem kernel_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.594)
    (h₁ : r*w ≤ 0.056) (h₂ : r^2*w ≤ 7.16) :
    w ≤ 0.9*((3/2)/((3/2)^2+r^2)) + 0.1*(128/(128^2+r^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc (0.1:ℝ)]
  have hs : 0 < (3/2)^2+r^2 := by positivity
  have hl : 0 < 128^2+r^2 := by positivity
  by_cases h : r ≤ 20
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)
    rcases le_total r 0.1 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,
        pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he), he]
  have h₃ : 1.33 ≤ r^2*(0.9*(3/2)/((3/2)^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  rcases le_total r 128 with he|he
  · refine (show r^2*w ≤ 0.056*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((show 0.056*r ≤ 1.33 + r^2*(0.1*128/(128^2+r^2)) from ?_).trans
        (add_le_add_left h₃ _))
    rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hl]
    nlinarith only [hr,mul_nonneg (show 0 ≤ 14.13-0.056*(r+88) by linarith)
      (sq_nonneg (r-44))]
  refine h₂.trans ((show (7.16:ℝ) ≤ 1.33+6.4 by norm_num).trans
    (add_le_add h₃ ?_))
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith

theorem window_domination {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.9*K (3/2) τ ρ + 0.1*K 128 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.594 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.81^7/2^6)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.056 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 7.16 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using kernel_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedArchEuler -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset EulerFactorBounds
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

set_option maxHeartbeats 1800000 in
def coeff (n : ℕ) := vonMangoldt n / (n:ℝ)^(243/100:ℝ)
set_option maxHeartbeats 1800000 in
def small := Icc 2 11

set_option maxHeartbeats 1800000 in
theorem coeff_pos (n : ℕ) : 0 ≤ coeff n :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 1800000 in
lemma log_lower {x : ℝ} (hx : 0 < x) (a : ℕ) :
    (a:ℝ)*0.69314718 + 1 - 2^a/x^32 ≤ 32*log x := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < 2^a/x^32)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (show 0.69314718 ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) a)]

set_option maxHeartbeats 1800000 in
lemma coeff_lower {n : ℕ} {a b : ℝ} (hn : 0 < n) (ha : a ≤ vonMangoldt n) (ha₀ : 0 ≤ a)
    (hb : b^100*(n:ℝ)^243 ≤ a^100) :
    b ≤ coeff n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [coeff,le_div_iff₀ (by positivity)]
  apply le_trans _ ha
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) ha₀
  rw [mul_pow,← Real.rpow_mul_natCast hn'.le]
  norm_num
  exact hb

set_option maxHeartbeats 1800000 in
lemma small_lower : 0.292 ≤ ∑ n ∈ small, coeff n := by
  have h2 : 128/1000 ≤ coeff 2 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 2 = 2^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h3 : 76/1000 ≤ coeff 3 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 3 = 3^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h4 : 23/1000 ≤ coeff 4 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 4 = 2^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h5 : 32/1000 ≤ coeff 5 := by
    refine coeff_lower (a:=1608/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 5 = 5^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<5) 74
    norm_num at h
    linarith only [h]
  have h7 : 17/1000 ≤ coeff 7 := by
    refine coeff_lower (a:=1945/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 7 = 7^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<7) 90
    norm_num at h
    linarith only [h]
  have h8 : 4/1000 ≤ coeff 8 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 8 = 2^3 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h9 : 5/1000 ≤ coeff 9 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 9 = 3^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h11 : 7/1000 ≤ coeff 11 := by
    refine coeff_lower (a:=2397/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 11 = 11^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<11) 111
    norm_num at h
    linarith only [h]
  rw [small,show Icc 2 11 = Ico 2 12 by decide,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]
  linarith only [h2,h3,h4,h5,h7,h8,h9,h11,coeff_pos 6,coeff_pos 10]

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedCorrection -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter DirichletPoisson
open scoped Topology Classical

variable {s A : ℝ} {q : ℕ}

def parity (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1

theorem trivial_lower (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hA : 0 < A) (t : ℝ) (j : ℕ) :
    (s+parity χ+2*j)/((s+parity χ+2*j)^2+|t|^2) - 1/(A+2*j+2) ≤
      (trivialTerm χ s (A+2) t j).re := by
  have hκ : 0 ≤ parity χ := by unfold parity; split <;> norm_num
  have he : GoldbachR581.dirichletTrivialZero χ j = -((parity χ + 2*(j:ℝ):ℝ):ℂ) := by
    by_cases h : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero,hq,h,parity,add_comm]
  have hi (p : ℝ) :
      (((p:ℂ)-atHeight t (GoldbachR581.dirichletTrivialZero χ j))⁻¹).re =
      (p+parity χ+2*j)/((p+parity χ+2*j)^2+|t|^2) := by
    rw [Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,height_re,height_im,he]
    simp [pow_two,div_eq_mul_inv]
    ring
  rw [trivialTerm,poisson_kernel,Complex.sub_re,hi,hi]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hκ (show 0 ≤ A + 2 + parity χ + 2*j by positivity),sq_nonneg |t|]

theorem correction (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (hs : 2 ≤ s)
    (hA : s ≤ A) (t : ℝ) :
    log A / 2 - log (s+2+|t|)/2 ≤ ∑' j, (trivialTerm χ s (A+2) t j).re := by
  have hs0 : 0 < s := by linarith
  have hA0 : 0 < A := by linarith
  have hκ : 0 ≤ parity χ ∧ parity χ ≤ 1 := by unfold parity; split <;> norm_num
  let a := s+parity χ
  have ha : 2 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have ht' : Summable (fun j => (trivialTerm χ s (A+2) t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by linarith : 1 < s) (by linarith : s ≤ A+2) t)
  have ht := ht'.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => (A-a)/(a+2*n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => a+2*n) atTop atTop :=
      tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop htop
  have bound (n : ℕ) : log A/2 - log (s+2+|t|)/2 ≤
      (∑ j ∈ range n, (trivialTerm χ s (A+2) t j).re) + (A-a)/(a+2*n)/2 := by
    have h₀ := smooth_lower ha (abs_nonneg t) n
    have h₁ := harmonic_upper hA0 n
    have h₂ := sum_le_sum (s:=range n) (fun j _ => trivial_lower (s:=s) hq χ hA0 t j)
    rw [sum_sub_distrib] at h₂
    have h₃ := log_le_log (by positivity : 0 < a+1+|t|)
      (show a+1+|t| ≤ s+2+|t| by unfold a; linarith)
    have h₄ := log_le_sub_one_of_pos (by positivity : 0 < (A+2*n)/(a+2*n))
    rw [log_div (by positivity) (by positivity),show (A+2*n)/(a+2*n)-1 = (A-a)/(a+2*n)
      by field_simp; ring] at h₄
    change (∑ j ∈ range n, (a+2*j)/((a+2*j)^2+|t|^2)) - _ ≤ _ at h₂
    linarith only [h₀,h₁,h₂,h₃,h₄]
  simpa using ge_of_tendsto (ht.add (hlim.div_const 2)) (Eventually.of_forall bound)

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedHeight -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real SmoothingLimit Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem mass_bound (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    {s : ℝ} (hs : 2 ≤ s) (t : ℝ) :
    mass χ (s-1/2) t ≤ (log q-log (2*π))/2 + log (s+2+|t|)/2 + ‖euler χ s t‖ := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (euler_limit χ t)
  have hm := (center_limit hp t).add he
  change Tendsto _ _ (𝓝 ((log q-log (2*π))/2 + (0:ℂ).re)) at hm
  rw [Complex.zero_re,add_zero] at hm
  apply ge_of_tendsto ((hm.add_const (log (s+2+|t|)/2)).add_const ‖euler χ s t‖)
  filter_upwards [eventually_ge_atTop s] with A hA
  have h := mass_difference hq hp grh (by linarith : 1<s) (by linarith : s ≤ A+2) t
  simp only [Function.comp_apply]
  linarith only [h,correction hq χ hs hA t,mass_compare hp (by linarith : 1≤A) t,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ s t))]

theorem log_pi : 1.82 ≤ log (2*π) := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^8/(2*π)^3)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have h₀ : 2^8/(2*π)^3 ≤ 1.04 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < (2*3.14)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d20] : (2:ℝ)*3.14 ≤ 2*π) 3)).trans
      (by norm_num)
  push_cast at h
  linarith [log_two_gt_d9]

theorem mass_pair (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    0.9*mass χ (3/2) t + 0.1*mass χ 128 t ≤ 0.5 * log ((q:ℝ)*(4+|t|)) + 0.04 := by
  have h₁ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 2) t
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 128.5) t
  rw [show (2:ℝ)-1/2 = 3/2 by norm_num,show (2:ℝ)+2 = 4 by norm_num] at h₁
  rw [show (128.5:ℝ)-1/2 = 128 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<128.5+2+|t|)
    (show 128.5+2+|t| ≤ (2:ℝ)^5*(4+|t|)*1.02 by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₁,h₂,he,log_pi,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02),
    euler_two χ t,euler_large χ t]

end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- SpectralChen.Reflection.GlobalOrderedArchSum -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset EulerFactorBounds SmoothingLimit
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {f : ℕ}

theorem sum_coeff : Summable coeff := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hs : LSeriesSummable (smoothlimit_gm_coefficient χ) (((243/100:ℝ)):ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  refine hs.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn,coeff]
  rw [ite_eq_right hn,smoothlimit_gm_coefficient,norm_mul,
    show (n:ZMod 1) = 1 from Subsingleton.elim _ _,map_one,norm_one,one_mul,
    Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.ofReal_re]
  rfl

theorem small_upper : (∑ n ∈ small, coeff n) ≤ 0.325 :=
  (sum_coeff.sum_le_tsum small (fun i _ => coeff_pos i)).trans
    (eulersharp_vonMangoldt_tsum_le.trans (by norm_num))

def saving (χ : DirichletCharacter ℂ f) := ∑ n ∈ small, coeff n * (1+(χ n).re)

theorem saving_le (χ : DirichletCharacter ℂ f) : saving χ ≤ 0.65 := by
  have h (n : ℕ) (_ : n ∈ small) : coeff n * (1+(χ n).re) ≤ 2*coeff n := by
    have he := (Complex.re_le_norm (χ n)).trans (χ.norm_le_one _)
    linarith only [mul_le_mul_of_nonneg_left he (coeff_pos n)]
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  unfold saving
  linarith only [hh,small_upper]

theorem saving_nonneg (χ : DirichletCharacter ℂ f) : 0 ≤ saving χ := by
  apply sum_nonneg
  intro n _
  refine mul_nonneg (coeff_pos n) ?_
  linarith only [(abs_le.mp ((Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one _))).1]

theorem term_re (χ : DirichletCharacter ℂ f) (n : ℕ) :
    (LSeries.term (smoothlimit_gm_coefficient χ) (((243/100:ℝ)):ℂ) n).re =
      coeff n * (χ n).re := by
  by_cases hn : n = 0
  · simp [hn,coeff]
  have hh : (n:ℂ)^(((243/100:ℝ)):ℂ) = (((n:ℝ)^(243/100:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast]
  rw [LSeries.term_def,ite_eq_right hn,hh,smoothlimit_gm_coefficient,
    div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  unfold coeff
  ring

theorem logderiv [NeZero f] (χ : DirichletCharacter ℂ f) :
    (logDeriv χ.LFunction (243/100:ℂ)).re ≤ 0.325 - saving χ := by
  let z : ℂ := ((243/100:ℝ):ℂ)
  have hz : 1 < z.re := by unfold z;norm_num
  have hs : LSeriesSummable (smoothlimit_gm_coefficient χ) z :=
    χ.LSeriesSummable_twist_vonMangoldt hz
  have he : LSeries (smoothlimit_gm_coefficient χ) z = -logDeriv χ.LFunction z := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hz
  have h := (Complex.hasSum_re hs.hasSum)
  change HasSum _ (LSeries (smoothlimit_gm_coefficient χ) z).re at h
  rw [he,Complex.neg_re] at h
  unfold z at h
  simp only [term_re] at h
  have hn (n : ℕ) : 0 ≤ coeff n + coeff n*(χ n).re := by
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp ((Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one _))).1 (coeff_pos n)]
  have h₀ := sum_coeff.hasSum.add h
  have h₁ := h₀.summable.sum_le_tsum small (fun i _ => hn i)
  rw [h₀.tsum_eq] at h₁
  simp only [← mul_one_add] at h₁
  change saving χ ≤ _ at h₁
  push_cast at h₁
  have hu : ∑' n, coeff n ≤ 0.325 := eulersharp_vonMangoldt_tsum_le.trans (by norm_num)
  linarith only [h₁,hu]

end SpectralChen.Intervals.Rows.Quadratic.Mark
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyScore -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real Finset SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)

set_option maxHeartbeats 2500000 in
def vbase : ℕ → ℕ
  | 38 => 3125000000
  | 40 => 2812500000
  | 45 => 2578125000
  | 47 => 2416992187
  | 50 => 2282714843
  | _ => 0

set_option maxHeartbeats 2500000 in
lemma v_subset {N : ℕ} {x : ℝ} {m : ℕ} (hx : exp x < m)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p)
    (hc : ∀ p : Fin m, p.val.Prime → 3 ≤ p.val → p.val ∈ s) :
    ∏ p ∈ s, (if 7 < p ∨ ¬p ∣ N then (1 - 1 / ((p : ℝ) - 1)) else 1) ≤ V N (exp x) := by
  rw [← prod_filter,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p h
    obtain ⟨ha,hp,hb,hc'⟩ := mem_filter.mp h
    have hy : (p:ℝ) ≤ exp x :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp ha))).trans (Nat.floor_le (exp_pos _).le)
    exact mem_filter.mpr ⟨hc ⟨p,Nat.cast_lt.mp (hy.trans_lt hx)⟩ hp hb,Or.inr hc'⟩
  · intro p h
    have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  intro p h _
  have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

set_option maxHeartbeats 2500000 in
theorem vbase_lower (N : ℕ) {i : ℕ} (hi : i = 38 ∨ i = 40 ∨ i = 45 ∨ i = 47 ∨ i = 50) :
    (vbase i:ℝ)/10000000000 * (score N:ℝ)/15 ≤ V N (exp ((i:ℝ)/16)) := by
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · have hh : exp ((38:ℕ) / (16:ℝ)) < (11:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<11) 111
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((40:ℕ) / (16:ℝ)) < (13:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<13) 118
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((45:ℕ) / (16:ℝ)) < (17:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<17) 131
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((47:ℕ) / (16:ℝ)) < (19:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<19) 136
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13,17} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((50:ℕ) / (16:ℝ)) < (23:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<23) 145
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13,17,19} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num

end SignedReflection.Reciprocal.Micro
end
end

/- SpectralChen.Reflection.GlobalOrderedMiddleKernel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real SmoothingLimit
open Shift (K)

variable {r M A B h w L c : ℝ}

def Shape (L h c B : ℝ) : Prop :=
  (L=78 ∧ 10.2*h ≤ c ∧ 128.14*h ≤ c+56.8*B) ∨
  (L=88 ∧ 12.4*h ≤ c ∧ 128.14*h ≤ c+59.7*B)

theorem Shape.bounds (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B) :
    78 ≤ L ∧ L ≤ 88 ∧ 10.2*h ≤ c ∧
    (128.14*h-c)*(L^2+128^2) ≤ B*L*128^2 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem Shape.slope (sh : Shape L h c B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*r^2 + (c-128*h)*L^2*r/128^2 + c*L^2/128 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-21.8718017578125))]
  linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
    mul_nonneg hh (sq_nonneg (r-27.31953125))]

theorem Shape.middle (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.14*h) :
    r^2*w ≤ c + r^2 * (B*L/(L^2+r^2)) := by
  obtain ⟨hl,_,_,he⟩ := sh.bounds hh hb
  have hl₀ : 0 < L := by linarith
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total r 128 with h|hr₁
  · have h₃ := mul_nonneg (sub_nonneg.mpr h) (sh.slope hh hr)
    have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*(L^2+r^2) by positivity)
    linarith only [h₃,h₄,h₅,mul_nonneg hh (mul_nonneg (sq_nonneg r)
      (show 0 ≤ L^2+128^2 by positivity))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2+r^2 by positivity)
  rcases le_total (128.14*h-c) 0 with ha|ha
  · linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ L^2+r^2),
      show 0 ≤ r^2*(B*L) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr₁ 2)
    (mul_nonneg ha (sq_nonneg L))
  linarith only [h₃,h₄,h₅]

theorem near (hr : 0 ≤ r) (hr' : r ≤ 10) (hM : 0.45 ≤ M) (hh : 0 < h)
    (hh' : h ≤ 0.106) (ha : 1.5*M+1.5*h^2 ≤ A) (hc : 10.2*h ≤ 1.46*A)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) :
    w ≤ A*(3/2)/((3/2)^2+r^2) := by
  have hm : 0 < M := by linarith
  let t := h/M
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 0.25 := (div_le_iff₀ hm).mpr (by linarith)
  have he : t*M = h := div_mul_cancel₀ h hm.ne'
  have he' : M*((3/2)^2+t^2) ≤ A*(3/2) := by
    have hi := (mul_le_mul_of_nonneg_right hM (show 0 ≤ M*t^2 by positivity))
    rw [← he] at ha
    nlinarith only [ha,hi,show 0 ≤ M*t^2 by positivity]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total r t with h|ht₁
  · exact (mul_le_mul h₀ (by nlinarith) (by positivity) hm.le).trans he'
  apply le_of_mul_le_mul_left _ (ht.trans_le ht₁)
  have hp : 0 ≤ A*(3/2)-h*(r+t) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (add_le_add hr' ht') hh.le,hh]
  have hq := mul_le_mul_of_nonneg_left he' ht.le
  rw [← mul_assoc,he] at hq
  linarith only [hq,mul_nonneg (sub_nonneg.mpr ht₁) hp,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (3/2)^2+r^2 by positivity)]

theorem domination (hr : 0 ≤ r) (hM : 0.45 ≤ M) (hh : 0 < h) (hh' : h ≤ 0.106)
    (ha : 1.5*M+1.5*h^2 ≤ A) (hb : 0 ≤ B) (sh : Shape L h (1.46*A) B)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.14*h) :
    w ≤ A*((3/2)/((3/2)^2+r^2)) + B*(L/(L^2+r^2)) := by
  obtain ⟨hl,_,hc,_⟩ := sh.bounds hh.le hb
  have he : 0 < L := by linarith
  rw [← mul_div_assoc,← mul_div_assoc B]
  rcases le_total r 10 with hr'|hr'
  · exact le_add_of_le_of_nonneg (near hr hr' hM hh hh' ha hc h₀ h₁) (by positivity)
  have hr₀ : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  refine (sh.middle hh.le hb hr h₁ h₂).trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr' 2)
    (show 0 ≤ A by linarith),show 0 ≤ A by linarith]

end SpectralChen.Intervals.Rows.Ordered.Middle
end
end

/- SpectralChen.Reflection.GlobalOrderedLowerKernel -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real SmoothingLimit
open Shift (K)

variable {r M A B h w L c : ℝ}

set_option maxHeartbeats 1500000 in
def Shape (L h c B : ℝ) : Prop :=
  (L=58.5 ∧ 6.07*h ≤ c ∧ 128.17*h ≤ c+48.39*B) ∨
  (L=61.5 ∧ 6.65*h ≤ c ∧ 128.17*h ≤ c+49.96*B) ∨
  (L=64 ∧ 7.14*h ≤ c ∧ 128.17*h ≤ c+51.2*B) ∨
  (L=67 ∧ 7.74*h ≤ c ∧ 128.17*h ≤ c+52.59*B) ∨
  (L=70 ∧ 8.37*h ≤ c ∧ 128.17*h ≤ c+53.88*B)

set_option maxHeartbeats 1500000 in
theorem Shape.bounds (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B) :
    58.5 ≤ L ∧ L ≤ 70 ∧ 6.07*h ≤ c ∧
    (128.17*h-c)*(L^2+128^2) ≤ B*L*128^2 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1500000 in
theorem Shape.slope (sh : Shape L h c B) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*r^2 + (c-128*h)*L^2*r/128^2 + c*L^2/128 := by
  rcases sh with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12193*58.5^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12135*61.5^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12086*64^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-12026*67^2/3276800))]
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₁ hr,
      mul_nonneg hh (sq_nonneg (r-11963*70^2/3276800))]

set_option maxHeartbeats 1500000 in
theorem Shape.middle (sh : Shape L h c B) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.17*h) :
    r^2*w ≤ c + r^2 * (B*L/(L^2+r^2)) := by
  obtain ⟨hl,_,_,he⟩ := sh.bounds hh hb
  have hl₀ : 0 < L := by linarith
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total r 128 with h|hr₁
  · have h₃ := mul_nonneg (sub_nonneg.mpr h) (sh.slope hh hr)
    have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r*(L^2+r^2) by positivity)
    linarith only [h₃,h₄,h₅,mul_nonneg hh (mul_nonneg (sq_nonneg r)
      (show 0 ≤ L^2+128^2 by positivity))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2+r^2 by positivity)
  rcases le_total (128.17*h-c) 0 with ha|ha
  · linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ L^2+r^2),
      show 0 ≤ r^2*(B*L) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr₁ 2)
    (mul_nonneg ha (sq_nonneg L))
  linarith only [h₃,h₄,h₅]

set_option maxHeartbeats 1500000 in
theorem near (hr : 0 ≤ r) (hr' : r ≤ 6) (hM : 0.41 ≤ M) (hh : 0 < h)
    (hh' : h ≤ 0.132) (ha : 1.4*M+1.75*h^2 ≤ A) (hc : 6.07*h ≤ 1.327*A)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) :
    w ≤ A*1.4/(1.4^2+r^2) := by
  have hm : 0 < M := by linarith
  let t := h/M
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 0.322 := (div_le_iff₀ hm).mpr (by linarith)
  have he : t*M = h := div_mul_cancel₀ h hm.ne'
  have he' : M*(1.4^2+t^2) ≤ A*1.4 := by
    have hi := (mul_le_mul_of_nonneg_right hM (show 0 ≤ M*t^2 by positivity))
    rw [← he] at ha
    nlinarith only [ha,hi,show 0 ≤ M*t^2 by positivity]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total r t with h|ht₁
  · exact (mul_le_mul h₀ (by nlinarith) (by positivity) hm.le).trans he'
  apply le_of_mul_le_mul_left _ (ht.trans_le ht₁)
  have hp : 0 ≤ A*1.4-h*(r+t) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (add_le_add hr' ht') hh.le,hh]
  have hq := mul_le_mul_of_nonneg_left he' ht.le
  rw [← mul_assoc,he] at hq
  linarith only [hq,mul_nonneg (sub_nonneg.mpr ht₁) hp,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1.4^2+r^2 by positivity)]

set_option maxHeartbeats 1500000 in
theorem domination (hr : 0 ≤ r) (hM : 0.41 ≤ M) (hh : 0 < h) (hh' : h ≤ 0.132)
    (ha : 1.4*M+1.75*h^2 ≤ A) (hb : 0 ≤ B) (sh : Shape L h (1.327*A) B)
    (h₀ : w ≤ M) (h₁ : r*w ≤ h) (h₂ : r^2*w ≤ 128.17*h) :
    w ≤ A*(1.4/(1.4^2+r^2)) + B*(L/(L^2+r^2)) := by
  obtain ⟨hl,_,hc,_⟩ := sh.bounds hh.le hb
  have he : 0 < L := by linarith
  rw [← mul_div_assoc,← mul_div_assoc B]
  rcases le_total r 6 with hr'|hr'
  · exact le_add_of_le_of_nonneg (near hr hr' hM hh hh' ha hc h₀ h₁) (by positivity)
  have hr₀ : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  refine (sh.middle hh.le hb hr h₁ h₂).trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr' 2)
    (show 0 ≤ A by linarith),show 0 ≤ A by linarith]

end SpectralChen.Intervals.Rows.Ordered.Lower
end
end
