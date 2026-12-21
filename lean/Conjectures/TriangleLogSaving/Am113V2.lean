import Mathlib

import Conjectures.TriangleLogSaving.Am114

/- We use the verified AM114 library for AM110a's explicit formula,
the Cauchy overlap identity, and the PC04 zero-block bounds. The
compact transform and the line and truncation estimates below adapt
the MEdge approach to an asymmetric two-boundary kernel. This keeps
the full pole term and gives an absolute O(sqrt T * log^2 T) error
uniformly for every x ≥ T, with no upper restriction. -/

namespace PoleFix
noncomputable section
open MEdge AM110Seed AnalyticNumberTheory.RiemannZeta MeasureTheory Set Filter Topology
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Classical ArithmeticFunction.vonMangoldt Interval

/- An asymmetric compact Green function. The two boundary coefficients
cancel the exponential tails on BOTH sides. -/
def U (l : ℝ) := 8*l
def A (l : ℝ) := (Real.exp l - Real.exp (-l)) / (Real.exp (U l) - Real.exp (-U l))
def D (l : ℝ) := Real.exp (-l) - A l * Real.exp (-U l)
def atom (l u : ℝ) := Real.exp (-|u-l|)
def window (l u : ℝ) := atom l u - A l * atom (U l) u - D l * atom 0 u

lemma endpoints {l : ℝ} (hl : 0 < l) :
    Real.exp l - A l * Real.exp (U l) = D l := by
  have hu : 0 < U l := by unfold U; positivity
  have h : 0 < Real.exp (U l) - Real.exp (-U l) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  unfold D
  have h' : A l * (Real.exp (U l) - Real.exp (-U l)) = Real.exp l - Real.exp (-l) :=
    div_mul_cancel₀ _ h.ne'
  linarith

lemma weights {l : ℝ} (hl : 0 < l) :
    0 ≤ A l ∧ A l ≤ Real.exp (l-U l) ∧ 0 ≤ D l ∧ D l ≤ Real.exp (-l) := by
  have hu : l ≤ U l := by unfold U; linarith
  have h : 0 < Real.exp (U l) - Real.exp (-U l) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have ha : 0 ≤ A l :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) h.le
  have hb : A l ≤ Real.exp (l-U l) := by
    unfold A
    rw [div_le_iff₀ h,mul_sub,←Real.exp_add,←Real.exp_add,sub_add_cancel]
    gcongr
    linarith
  refine ⟨ha,hb,sub_nonneg.mpr ?_,sub_le_self _ (by positivity)⟩
  calc
    _ ≤ Real.exp (l-U l)*Real.exp (-U l) := by gcongr
    _ ≤ _ := by rw [←Real.exp_add]; gcongr; linarith

lemma wcont (l : ℝ) : Continuous (window l) := by unfold window atom; fun_prop

lemma wvan {l : ℝ} (hl : 0 < l) (u : ℝ) (hu : u ≤ 0 ∨ 2*(U l/2) ≤ u) :
    window l u = 0 := by
  have h : l ≤ U l := by unfold U; linarith
  unfold window atom
  rcases hu with hu|hu
  · rw [abs_of_nonpos (by linarith : u-l ≤ 0), abs_of_nonpos (by linarith : u-U l ≤ 0),
      abs_of_nonpos (by linarith : u-0 ≤ 0), show - -(u-l) = -l+u by ring,
      show - -(u-U l) = -U l+u by ring, Real.exp_add, Real.exp_add, neg_neg, sub_zero, D]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ u-l), abs_of_nonneg (by linarith : 0 ≤ u-U l),
      abs_of_nonneg (by linarith : 0 ≤ u-0), show -(u-l) = l+ -u by ring,
      show -(u-U l) = U l+ -u by ring, Real.exp_add, Real.exp_add, sub_zero, ←endpoints hl]
    ring

def trans (b : ℝ) (f : ℝ → ℝ) (z : ℂ) := ∫ u in (0:ℝ)..b, (f u:ℂ)*jet z u

lemma on_atom {l b : ℝ} (hl : 0 ≤ l) (hb : l ≤ b) (z : ℂ) :
    (1-z^2)*trans b (atom l) z = 2*jet z l - (1-z)*(Real.exp (-l):ℂ)
       - (1+z)*(Real.exp l:ℂ)*jet (z-1) b := by
  have hc : Continuous (fun u => (atom l u:ℂ)*jet z u) := by
    exact (Complex.continuous_ofReal.comp (show Continuous (atom l) by unfold atom; fun_prop)).mul
      (jet_cont z)
  have split : trans b (atom l) z =
      (Real.exp (-l):ℂ) * (∫ u in (0:ℝ)..l, jet (z+1) u) +
      (Real.exp l:ℂ) * (∫ u in l..b, jet (z-1) u) := by
    rw [trans, ←intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 l) (hc.intervalIntegrable l b)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hl] at hu
      dsimp only
      rw [atom,abs_of_nonpos (sub_nonpos.mpr hu.2),show - -(u-l) = -l+u by ring,
        Real.exp_add,jet_add]
      simp only [jet,Complex.ofReal_mul,Complex.ofReal_exp,one_mul]
      ring
    · rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hb] at hu
      dsimp only
      rw [atom,abs_of_nonneg (sub_nonneg.mpr hu.1),show -(u-l) = l+ -u by ring,
        Real.exp_add, sub_eq_add_neg z, jet_add]
      simp only [jet,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,neg_mul,one_mul]
      ring
  have h (r : ℂ) : Complex.exp (-r*l) * jet (z+r) l = jet z l := by
    rw [jet,jet,←Complex.exp_add]; congr 1; ring
  have ha : (Real.exp (-l):ℂ) * jet (z+1) l = jet z l := by
    simpa only [Complex.ofReal_exp,Complex.ofReal_neg,neg_mul,one_mul] using h 1
  have hd : (Real.exp l:ℂ) * jet (z-1) l = jet z l := by
    simpa only [Complex.ofReal_exp,neg_neg,one_mul,sub_eq_add_neg] using h (-1)
  have hf := jet_ftc 0 l (z+1)
  rw [show jet (z+1) 0 = 1 by simp [jet] ] at hf
  rw [split]
  linear_combination (1-z)*(Real.exp (-l):ℂ)*hf -
    (1+z)*(Real.exp l:ℂ)*jet_ftc l b (z-1) + (1-z)*ha + (1+z)*hd

def W (l : ℝ) := trans (U l) (window l)

lemma W_eq {l : ℝ} (hl : 0 < l) (z : ℂ) :
    (1-z^2)*W l z = 2*(jet z l - (A l:ℂ)*jet z (U l) - (D l:ℂ)) := by
  have hu : l ≤ U l := by unfold U; linarith
  have hc (r : ℝ) : Continuous (fun u => (atom r u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (show Continuous (atom r) by unfold atom; fun_prop)).mul
      (jet_cont z)
  have sub : W l z = trans (U l) (atom l) z - A l * trans (U l) (atom (U l)) z -
      D l * trans (U l) (atom 0) z := by
    unfold W trans
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (g:=fun u => (A l:ℂ)*((atom (U l) u:ℂ)*jet z u)) ((hc l).intervalIntegrable _ _)
        (((continuous_const (y:=(A l:ℂ))).mul (hc (U l))).intervalIntegrable _ _),
      ←intervalIntegral.integral_sub (g:=fun u => (D l:ℂ)*((atom 0 u:ℂ)*jet z u))
        (f:=fun u => (atom l u:ℂ)*jet z u - (A l:ℂ)*((atom (U l) u:ℂ)*jet z u))
        (((hc l).sub ((continuous_const (y:=(A l:ℂ))).mul (hc (U l)))).intervalIntegrable _ _)
        (((continuous_const (y:=(D l:ℂ))).mul (hc 0)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [window]
    push_cast
    ring
  have e₁ : (Real.exp l:ℂ) - (A l:ℂ)*Real.exp (U l) = (D l:ℂ) := by
    exact_mod_cast endpoints hl
  have e₂ : (Real.exp (-l):ℂ) - (A l:ℂ)*Real.exp (-U l) = (D l:ℂ) := by
    simp only [D,Complex.ofReal_sub,Complex.ofReal_mul]
  have hf := on_atom le_rfl (hl.le.trans hu) z
  rw [neg_zero,Real.exp_zero,Complex.ofReal_one,show jet z 0 = 1 by simp [jet] ] at hf
  rw [sub]
  linear_combination on_atom hl.le hu z - (A l:ℂ)*on_atom (hl.le.trans hu) le_rfl z -
    (D l:ℂ)*hf - (1-z)*e₂ - (1+z)*jet (z-1) (U l)*e₁

def C (l t u : ℝ) := window l u * Real.cos (t*u)
def S (l t u : ℝ) := window l u * Real.sin (t*u)

lemma combo (l t u : ℝ) :
    (C l t u:ℂ) + (S l t u:ℂ)*Complex.I = (window l u:ℂ)*jet (cz t) u := by
  unfold C S jet cz
  rw [show (t:ℂ)*Complex.I*(u:ℂ) = ((t*u:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I]
  push_cast
  ring

lemma cc (l t : ℝ) : Continuous (C l t) := (wcont l).mul (by fun_prop)
lemma cs (l t : ℝ) : Continuous (S l t) := (wcont l).mul (by fun_prop)

lemma vc {l : ℝ} (hl : 0 < l) (t u : ℝ) (hu : u ≤ 0 ∨ 2*(U l/2) ≤ u) :
    C l t u = 0 := by rw [C,wvan hl u hu,zero_mul]

lemma vs {l : ℝ} (hl : 0 < l) (t u : ℝ) (hu : u ≤ 0 ∨ 2*(U l/2) ≤ u) :
    S l t u = 0 := by rw [S,wvan hl u hu,zero_mul]

lemma together {l : ℝ} (hl : 0 < l) (t : ℝ) (z : ℂ) :
    lap (C l t) z + lap (S l t) z * Complex.I = W l (z+cz t) := by
  have hu : 0 ≤ U l/2 := by unfold U; positivity
  have h₁ : Continuous (fun u => (C l t u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (cc l t)).mul (jet_cont z)
  have h₂ : Continuous (fun u => (S l t u:ℂ)*jet z u*Complex.I) :=
    ((Complex.continuous_ofReal.comp (cs l t)).mul (jet_cont z)).mul continuous_const
  rw [wing_lap hu (vc hl t),wing_lap hu (vs hl t),
    ←intervalIntegral.integral_mul_const,←intervalIntegral.integral_add
      (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [jet_add]
  linear_combination jet z u * combo l t u

def B (l r : ℝ) := 2*(Real.exp (r*l) + A l * Real.exp (r*U l) + D l)

lemma W_bound {l : ℝ} (hl : 0 < l) (z : ℂ) :
    ‖1-z^2‖ * ‖W l z‖ ≤ B l z.re := by
  obtain ⟨ha,_,hd,_⟩ := weights hl
  rw [←norm_mul,W_eq hl,norm_mul,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans_eq ?_)
  rw [norm_mul,jet_norm,jet_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hd]

def Q (l t : ℝ) := (1+|t|)^2*9*B l (3/2)

lemma W_line {l : ℝ} (hl : 0 < l) (s t : ℝ) :
    ‖W l (line t + cz s)‖ ≤ Q l s / (1+|t|)^2 := by
  let z := line t + cz s
  have hz : z.re = 3/2 := by simp [z,line,cz,Complex.mul_re]
  have hb := W_bound hl z
  rw [hz] at hb
  have hd := denom_min z (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  have hd' : (1+|t|)^2 ≤ (1+|s|)^2 * (9 * ‖1-z^2‖) := by
    apply (pow_le_pow_left₀ (by positivity) (move t s) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (1+|t|)^2)]
  exact (mul_le_mul_of_nonneg_left hd' (norm_nonneg (W l z))).trans
    ((show ‖W l z‖ * ((1+|s|)^2 * (9 * ‖1-z^2‖)) =
      (1+|s|)^2*9*(‖1-z^2‖*‖W l z‖) by ring).trans_le
      (mul_le_mul_of_nonneg_left hb (by positivity)))

lemma two_lines {l : ℝ} (hl : 0 < l) (s t : ℝ) :
    ‖linefun (C l s) t‖ ≤ Q l s/(1+|t|)^2 ∧
    ‖linefun (S l s) t‖ ≤ Q l s/(1+|t|)^2 := by
  have hp := W_line hl s t
  have hm := W_line hl (-s) t
  have he : C l (-s) = C l s := by ext; simp [C]
  have ho : lap (S l (-s)) (line t) = -lap (S l s) (line t) := by
    simp [lap,S,integral_neg]
  rw [←together hl] at hp hm
  rw [he,ho,neg_mul, ←sub_eq_add_neg, show Q l (-s) = Q l s by simp [Q] ] at hm
  simpa only [linefun,norm_mul,Complex.norm_I,mul_one] using half_norm hp hm

lemma project (Z : ZetaZeroEnumeration) {l : ℝ} (hl : 0 < l) (s : ℝ)
    {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ u, u ≤ 0 ∨ 2*(U l/2) ≤ u → f u = 0)
    (hb : ∀ t, ‖linefun f t‖ ≤ Q l s/(1+|t|)^2) : Formula Z f := by
  obtain ⟨ha,_,hd,_⟩ := weights hl
  have hq : 0 ≤ Q l s := by unfold Q B; positivity
  have hi : Integrable (lineWeight f) := by
    refine AM110Tent.integrable_compact_lap hc (r:=2*(U l/2)) ?_ _
    intro u hu
    apply h u
    rcases le_or_gt u 0 with h'|h'
    · exact Or.inl h'
    · rw [abs_of_pos h'] at hu
      exact Or.inr hu
  have hC : Continuous (lineWeight f) := by unfold lineWeight; fun_prop
  exact AM110Tent.compare_L1 Z hC hi (line_integrable hi hq hb)
    (h 0 (Or.inl le_rfl)) _ hq hb

def spectral (l t : ℝ) (w : ℂ) := W l (w-1/2+cz t)
def coeffTerm (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  ((Λ n / Real.sqrt n : ℝ):ℂ) * (f (Real.log n):ℂ) * jet (cz t) (Real.log n)

lemma support {l : ℝ} {f : ℝ → ℝ} (h : ∀ u, u ≤ 0 ∨ 2*(U l/2) ≤ u → f u = 0) :
    Summable (primeTerm f) := by
  apply (summable_congr_atTop (g₁:=fun _ => 0) ?_).mpr summable_zero
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*(U l/2)))] with n hn
  simp [primeTerm,h (Real.log n) (Or.inr hn)]

lemma spectrum_sum {l : ℝ} (hl : 0 < l) (t : ℝ) (v : ℕ → ℂ)
    (hC : Summable fun n => physicalPole (C l t) (v n))
    (hS : Summable fun n => physicalPole (S l t) (v n)) :
    Summable (fun n => spectral l t (v n)) ∧
    (∑' n, spectral l t (v n)) = (∑' n, physicalPole (C l t) (v n)) +
      (∑' n, physicalPole (S l t) (v n))*Complex.I := by
  have step (w : ℂ) : spectral l t w = physicalPole (C l t) w +
      physicalPole (S l t) w * Complex.I := by
    rw [pole_lap (vc hl t), pole_lap (vs hl t),together hl]; rfl
  simp_rw [step]
  exact ⟨hC.add (hS.mul_right _),by rw [hC.tsum_add (hS.mul_right _),tsum_mul_right]⟩

lemma explicit (Z : ZetaZeroEnumeration) {l : ℝ} (hl : 0 < l) (t : ℝ) :
    Summable (coeffTerm (window l) t) ∧
    Summable (fun n => spectral l t (Z.zero n)) ∧
    (∑' n, coeffTerm (window l) t n) = spectral l t 1 -
      (∑' n, spectral l t (Z.zero n)) - ∑' n, spectral l t (trivialZetaZero n) := by
  obtain ⟨zc,tc,hc⟩ := project Z hl t (cc l t) (vc hl t) (fun r => (two_lines hl t r).1)
  obtain ⟨zs,ts,hs⟩ := project Z hl t (cs l t) (vs hl t) (fun r => (two_lines hl t r).2)
  obtain ⟨hz,ez⟩ := spectrum_sum hl t Z.zero zc zs
  have et := (spectrum_sum hl t trivialZetaZero tc ts).2
  have he : coeffTerm (window l) t = fun n =>
      primeTerm (C l t) n + primeTerm (S l t) n * Complex.I := by
    funext n
    by_cases hn : n=0
    · simp [hn,primeTerm,coeffTerm]
    rw [primeTerm,primeTerm,ite_eq_right hn,ite_eq_right hn,coeffTerm]
    push_cast
    linear_combination -((Λ n:ℂ)/(Real.sqrt n:ℂ))*combo l t (Real.log n)
  have c := support (vc hl t)
  have d := (support (vs hl t)).mul_right Complex.I
  rw [he]
  refine ⟨c.add d,hz,?_⟩
  rw [c.tsum_add d,tsum_mul_right,hc,hs,ez,et,pole_lap (vc hl t),pole_lap (vs hl t),
    spectral, ←together hl]
  ring

lemma ends {l r : ℝ} (hl : 0 < l) (hr : r ≤ 1/2) :
    A l * Real.exp (r*U l) + D l ≤ 2 * Real.exp (-l) := by
  have hu : 0 ≤ U l := by unfold U; positivity
  have h : A l * Real.exp (r*U l) ≤ Real.exp (-l) := by
    apply (mul_le_mul_of_nonneg_right (weights hl).2.1 (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hr hu, show U l = 8*l by rfl]
  linarith [(weights hl).2.2.2]

lemma error {l : ℝ} (hl : 0 < l) {z v : ℂ} (hr : z.re ≤ 1/2)
    (hv : (1-z^2)*v = 2*jet z l) :
    ‖W l z - v‖ * ‖1-z^2‖ ≤ 4 * Real.exp (-l) := by
  obtain ⟨ha,_,hd,_⟩ := weights hl
  rw [mul_comm,←norm_mul,mul_sub,W_eq hl,hv,show ∀ a b c : ℂ,
    2*(a-b-c)-2*a = -(2*(b+c)) by intros; ring,norm_neg,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [norm_mul,jet_norm,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hd]
  linarith [ends hl hr]

lemma on_zero {l : ℝ} (hl : 0 < l) (s y : ℝ) :
    ‖spectral l (-s) (critPt y) - core l s y‖ ≤
      (16*Real.exp (-l)) * (1/(4+(y-s)^2)) := by
  have h : critPt y-1/2+cz (-s) = cz (y-s) := by unfold critPt cz; push_cast; ring
  let d := 1+(y-s)^2
  have hd : 0 < d := by unfold d; positivity
  have hq : 1-(cz (y-s))^2 = (d:ℂ) := by
    unfold cz d; rw [mul_pow,Complex.I_sq]; push_cast; ring
  have hv : (1-(cz (y-s))^2)*core l s y = 2*jet (cz (y-s)) l := by
    rw [hq,core,←mul_assoc,←Complex.ofReal_mul,mul_div_cancel₀ _ hd.ne',Complex.ofReal_ofNat]
  have hh := error hl (by rw [cz_re]; norm_num) hv
  rw [hq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at hh
  rw [spectral,h,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 4+(y-s)^2)]
  have hk : 4+(y-s)^2 ≤ 4*d := by unfold d; nlinarith [sq_nonneg (y-s)]
  apply (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
  linarith

lemma trivials {l : ℝ} (hl : 0 < l) (s : ℝ) :
    ‖∑' n, spectral l (-s) (trivialZetaZero n)‖ ≤ (6*Real.exp (-l))*J2 := by
  have hg : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))))
  rw [J2,←tsum_mul_left]
  apply zsum_le (hg.mul_left _)
  intro n
  let z := trivialZetaZero n-1/2+cz (-s)
  have hz : z.re = -2*((n:ℝ)+1)-1/2 := by norm_num [z,trivialZetaZero,cz,Complex.mul_re]
  have hn : (0:ℝ) ≤ n := by positivity
  have hr : z.re ≤ -1 := by linarith
  have hd : ((n:ℝ)+1)^2 ≤ ‖1-z^2‖ := by
    rw [show (1:ℂ)-z^2 = (1-z)*(1+z) by ring, norm_mul,sq]
    apply mul_le_mul _ _ (by positivity) (norm_nonneg _)
    · apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re,Complex.one_re]; linarith
    · apply le_trans _ (Complex.abs_re_le_norm _)
      rw [Complex.add_re,Complex.one_re]
      exact le_trans (by linarith) (neg_le_abs _)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)]
  refine (mul_le_mul_of_nonneg_left hd (norm_nonneg (W l z))).trans ?_
  rw [mul_comm]
  apply (W_bound hl z).trans
  have ht : Real.exp (z.re*l) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by nlinarith)
  unfold B
  linarith [ends hl (show z.re ≤ 1/2 by linarith)]

def phase (s u : ℝ) := Complex.exp (Complex.I*((-s*u:ℝ):ℂ))
def mainTerm (x s : ℝ) := (x:ℂ)*phase s (Real.log x) *
   (((3/2:ℂ)-Complex.I*(s:ℂ))⁻¹ + ((1/2:ℂ)+Complex.I*(s:ℂ))⁻¹)

lemma phase_eq (s u : ℝ) : phase s u = jet (cz (-s)) u := by
  unfold phase jet cz; push_cast; congr 1; ring

lemma denoms (s : ℝ) :
    (3/2:ℂ)-Complex.I*(s:ℂ) ≠ 0 ∧ (1/2:ℂ)+Complex.I*(s:ℂ) ≠ 0 := by
  constructor <;> intro h <;> have hh := congrArg Complex.re h <;>
    norm_num [Complex.mul_re] at hh

lemma pole {x : ℝ} (hx : 1 < x) (s : ℝ) :
    ‖spectral (Real.log x) (-s) 1 - mainTerm x s / (Real.sqrt x:ℂ)‖ ≤
      36 * Real.exp (-Real.log x) := by
  let z := (1:ℂ)-1/2+cz (-s)
  have hz : z.re = 1/2 := by norm_num [z,cz_re]
  have hz' : z = ((1/2:ℝ):ℂ)+cz (-s) := by unfold z; push_cast; ring
  have h₁ : 1+z = (3/2:ℂ)-Complex.I*s := by unfold z cz; push_cast; ring
  have h₂ : 1-z = (1/2:ℂ)+Complex.I*s := by unfold z cz; push_cast; ring
  have hne : 1+z ≠ 0 := h₁ ▸ (denoms s).1
  have hne' : 1-z ≠ 0 := h₂ ▸ (denoms s).2
  have he : jet z (Real.log x) = (Real.sqrt x:ℂ)*phase s (Real.log x) := by
    rw [hz',jet_add,phase_eq,←(root_power hx.le).1]
    simp only [jet, Complex.ofReal_exp, Complex.ofReal_mul]
  have hs : (Real.sqrt x:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by linarith : 0 < x)).ne'
  have hr : (Real.sqrt x:ℂ)^2 = (x:ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ x)
  have hm : (1-z^2)*(mainTerm x s/(Real.sqrt x:ℂ)) = 2*jet z (Real.log x) := by
    rw [he,mainTerm,←h₁,←h₂,←hr]
    field_simp
    ring
  have h := error (Real.log_pos hx) hz.le hm
  have hd : 1 ≤ 9 * ‖1-z^2‖ := by
    apply le_trans _ (denom_min z (by rw [hz]; norm_num) (by rw [hz]; norm_num))
    nlinarith [abs_nonneg z.im]
  unfold spectral
  have hh := mul_le_mul_of_nonneg_left hd
    (norm_nonneg (W (Real.log x) z - mainTerm x s/(Real.sqrt x:ℂ)))
  change ‖W (Real.log x) z - _‖ ≤ _
  linarith

def major (n : ℕ) := Λ n / Real.sqrt n * Real.exp (-(3/4)*Real.log n)
def M := ∑' n, major n

lemma major_nn (n : ℕ) : 0 ≤ major n :=
  mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

lemma major_sum : Summable major := by
  have hs : Summable (fun n => LSeries.term (fun n => (Λ n:ℂ)) (5/4) n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  apply hs.norm.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n=0
  · simp [hn,major]
  have hp : 0 < (n:ℝ) := by positivity
  rw [ite_eq_right hn,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,major,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp]
  norm_num
  simp only [div_eq_mul_inv,←Real.exp_neg,mul_assoc,←Real.exp_add]
  congr 2
  ring

lemma coeff_norm (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ‖coeffTerm f t n‖ = Λ n / Real.sqrt n * |f (Real.log n)| := by
  rw [coeffTerm,norm_mul,norm_mul,jet_norm,cz_re,zero_mul,Real.exp_zero,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))]

lemma atom_le {l u : ℝ} (hu : 0 ≤ u) :
    |atom l u| ≤ Real.exp l * Real.exp (-(3/4)*u) := by
  rw [atom,abs_of_pos (Real.exp_pos _),←Real.exp_add,Real.exp_le_exp]
  linarith [le_abs_self (u-l)]

lemma remainder_le {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) :
    |atom l u - window l u| ≤ (2*Real.exp (-l)) * Real.exp (-(3/4)*u) := by
  have hu' : 0 ≤ U l := by unfold U; positivity
  obtain ⟨ha,hb,hd,he⟩ := weights hl
  have h₁ : A l * atom (U l) u ≤ Real.exp (-l) * Real.exp (-(3/4)*u) := by
    unfold atom
    apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith [le_abs_self (u-U l),neg_le_abs (u-U l),show U l = 8*l by rfl]
  have h₂ : D l * atom 0 u ≤ Real.exp (-l)*Real.exp (-(3/4)*u) := by
    apply mul_le_mul he _ (Real.exp_pos _).le (Real.exp_pos _).le
    rw [Real.exp_le_exp,sub_zero,abs_of_nonneg hu]
    linarith
  have hnn (r : ℝ) : 0 ≤ atom r u := (Real.exp_pos _).le
  rw [window,show atom l u - (atom l u - A l * atom (U l) u - D l * atom 0 u) =
      A l * atom (U l) u + D l * atom 0 u by ring,
    abs_of_nonneg (add_nonneg (mul_nonneg ha (hnn _)) (mul_nonneg hd (hnn _)))]
  linarith

lemma term_bound (l t : ℝ) (n : ℕ) :
    ‖coeffTerm (atom l) t n‖ ≤ Real.exp l * major n := by
  by_cases hn : n=0
  · simp [hn,coeffTerm,major]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [coeff_norm,major,mul_left_comm (Real.exp l)]
  exact mul_le_mul_of_nonneg_left (atom_le (Real.log_nonneg hn1))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))

lemma series_sum (l t : ℝ) : Summable (coeffTerm (atom l) t) :=
  .of_norm_bounded (major_sum.mul_left (Real.exp l)) (term_bound l t)

lemma tail {l : ℝ} (hl : 0 < l) (t : ℝ) (hc : Summable (coeffTerm (window l) t)) :
    ‖(∑' n, coeffTerm (atom l) t n) - (∑' n, coeffTerm (window l) t n)‖ ≤
      2*Real.exp (-l)*M := by
  rw [←(series_sum l t).tsum_sub hc,M,←tsum_mul_left]
  refine zsum_le (major_sum.mul_left _) ?_
  intro n
  rw [show coeffTerm (atom l) t n - coeffTerm (window l) t n =
    coeffTerm (fun u => atom l u - window l u) t n by
      simp only [coeffTerm,Complex.ofReal_sub,mul_sub,sub_mul],coeff_norm]
  by_cases hn : n=0
  · simp [hn,major]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [major,mul_left_comm (2*Real.exp (-l))]
  exact mul_le_mul_of_nonneg_left (remainder_le hl (Real.log_nonneg hn1))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))

def raw (x s : ℝ) (n : ℕ) :=
    ((Λ (n+1) * min (Real.sqrt ((n+1:ℕ)/x)) ((x/(n+1:ℕ))*Real.sqrt (x/(n+1:ℕ))) : ℝ):ℂ) *
       phase s (Real.log (n+1:ℕ))
def signal (x s : ℝ) :=
    (∑' n, coeffTerm (atom (Real.log x)) (-s) n) - mainTerm x s / (Real.sqrt x:ℂ)
def v (x s : ℝ) := ‖(∑' n, raw x s n) - mainTerm x s‖^2

lemma weight {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    min (Real.sqrt (r/x)) ((x/r)*Real.sqrt (x/r)) =
      Real.sqrt x * (atom (Real.log x) (Real.log r) / Real.sqrt r) := by
  have hx' := Real.sqrt_pos.mpr hx
  have hr' := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_div hr.le,Real.sqrt_div hx.le,atom]
  rcases le_total r x with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hr h)),neg_neg,
      Real.exp_sub, Real.exp_log hx,Real.exp_log hr,min_eq_left]
    · field_simp
      rw [Real.sq_sqrt hx.le,Real.sq_sqrt hr.le]
      ring
    · field_simp
      rw [Real.sq_sqrt hx.le,Real.sq_sqrt hr.le]
      nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx h)),neg_sub,Real.exp_sub,
      Real.exp_log hx,Real.exp_log hr,min_eq_right]
    · ring
    · field_simp
      rw [Real.sq_sqrt hx.le,Real.sq_sqrt hr.le]
      nlinarith

lemma raw_eq {x : ℝ} (hx : 0 < x) (s : ℝ) (n : ℕ) :
    raw x s n = (Real.sqrt x:ℂ) * coeffTerm (atom (Real.log x)) (-s) (n+1) := by
  rw [raw,weight hx (by positivity),phase_eq,coeffTerm]
  push_cast
  ring

lemma raw_sum {x : ℝ} (hx : 0 < x) (s : ℝ) : Summable (raw x s) := by
  simp_rw [show raw x s = _ from funext (raw_eq hx s)]
  exact ((summable_nat_add_iff 1).mpr (series_sum (Real.log x) (-s))).mul_left _

lemma norm_eq {x : ℝ} (hx : 0 < x) (s : ℝ) : ‖signal x s‖^2 = v x s / x := by
  have hs : (Real.sqrt x:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have h : (∑' n, raw x s n) - mainTerm x s = (Real.sqrt x:ℂ)*signal x s := by
    simp_rw [raw_eq hx s]
    rw [signal,tsum_mul_left,mul_sub,mul_div_cancel₀ _ hs,(series_sum _ _).tsum_eq_zero_add]
    simp [coeffTerm]
  rw [v,h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hx.le,mul_div_cancel_left₀ _ hx.ne']

lemma vcont {x : ℝ} (hx : 0 < x) : Continuous (v x) := by
  have he : Continuous (fun s => ∑' n, coeffTerm (atom (Real.log x)) (-s) n) := by
    apply continuous_tsum (f:=fun n s => coeffTerm (atom (Real.log x)) (-s) n) _
      (major_sum.mul_left (Real.exp (Real.log x))) (fun n s => term_bound _ _ _)
    intro n
    unfold coeffTerm jet cz
    fun_prop
  have hm : Continuous (mainTerm x) := by
    unfold mainTerm phase
    have ha := fun s => (denoms s).1
    have hb := fun s => (denoms s).2
    fun_prop (disch := first | exact ha _ | exact hb _)
  have hv : v x = fun s => ‖signal x s‖^2 * x := by
    funext s; rw [norm_eq hx,div_mul_cancel₀ _ hx.ne']
  rw [hv]
  exact ((he.sub (hm.div_const _)).norm.pow _).mul continuous_const

/- The full zero sum only loses an exponentially small amount in the
interior. Trimming its ordinates costs two endpoint Cauchy tails. -/
lemma truncate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {l : ℝ} (hl : 0 < l) (T s : ℝ) (hs : Summable (lor Z s))
    (hz : Summable (fun n => spectral l (-s) (Z.zero n))) :
    ‖(∑' n, spectral l (-s) (Z.zero n)) - cut Z l T s‖ ≤
      (16*Real.exp (-l)) * (∑' n, lor Z s n) + 2 * (∑' n, exterior Z T s n) := by
  let k n := if n ∈ posNum Z T then core l s (Z.zero n).im else 0
  have h0 (n) (hn : n ∉ posNum Z T) : k n = 0 := ite_eq_right hn
  have hk : Summable k := summable_of_ne_finset_zero h0
  have he : Summable (exterior Z T s) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left 4)
    · intro n; unfold exterior; split <;> positivity
    · intro n; unfold exterior lor; split
      · positivity
      · rw [←mul_div_assoc,mul_one]
  have eq : cut Z l T s = ∑' n, k n := by
    rw [tsum_eq_sum h0]
    exact Finset.sum_congr rfl (fun n hn => by simp [k,hn])
  rw [eq,←hz.tsum_sub hk,←tsum_mul_left,←tsum_mul_left,
    ←(hs.mul_left (16*Real.exp (-l))).tsum_add (he.mul_left 2)]
  refine zsum_le ((hs.mul_left _).add (he.mul_left _)) ?_
  intro n
  have h := on_zero hl s (Z.zero n).im
  rw [critPt_eta (root_re rh (Z.mem_strip n))] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (core l s (Z.zero n).im) _).trans
  apply add_le_add h
  simp only [k,exterior,mem_posNum_iff]
  split
  · simp
  · simpa only [sub_zero] using core_bound l s (Z.zero n).im

lemma combined (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) {x : ℝ}
    (hx : 1 < x) (T s : ℝ) (hs : Summable (lor Z s)) :
    ‖cut Z (Real.log x) T s + signal x s‖ ≤
     (2*M+36+6*J2+16*(∑' n, lor Z s n)) * (1/x) + 2*(∑' n, exterior Z T s n) := by
  have hl := Real.log_pos hx
  obtain ⟨hc,hz,hf⟩ := explicit Z hl (-s)
  have h₁ := tail hl (-s) hc
  rw [hf] at h₁
  have h₂ := pole hx s
  have h₃ := truncate Z rh hl T s hs hz
  have h₄ := trivials hl s
  have h (a b c d e f : ℂ) : ‖a + (b-c)‖ ≤
      ‖b-(d-e-f)‖ + ‖d-c‖ + ‖e-a‖ + ‖f‖ := by
    rw [show a + (b-c) = b-(d-e-f)+(d-c)-(e-a)-f by ring]
    exact (norm_sub_le ..).trans (add_le_add_left
      ((norm_sub_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  apply (h _ _ _ _ _ _).trans
  apply (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq
  rw [Real.exp_neg,Real.exp_log (by linarith : 0 < x)]
  ring

lemma inside_cut (Z : ZetaZeroEnumeration) (l T s : ℝ) (hs : Summable (lor Z s)) :
    ‖cut Z l T s‖ ≤ 8*(∑' n, lor Z s n) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (posNum Z T) (fun n _ => by unfold lor; positivity)) (by norm_num : (0:ℝ) ≤ 8))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  exact (core_bound l s _).trans_eq (by unfold lor; ring)

def cropped (x T : ℝ) := (Icc (0:ℝ) T).indicator (signal x)

lemma logs {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T ∧ Real.log (T+3) ≤ 2*Real.log T := by
  have hp : 0 < T := by linarith
  constructor
  · exact (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  · simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (by positivity) (show T+3 ≤ T^2 by nlinarith)

lemma outside_cut (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ b : ℝ, 0 < b ∧ ∀ T l : ℝ, 3 ≤ T → ∀ s ∉ Icc (0:ℝ) T,
      ‖cut Z l T s‖ ≤ b * Real.log T * capAt T s := by
  obtain ⟨c,hc,h⟩ := in_cauchy_outside_pointwise Z rh
  refine ⟨4*c,by positivity,?_⟩
  intro T l ht s hs
  have hp : 0 < Real.log T := by linarith [(logs ht).1]
  have hd := h T (by linarith)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun n _ => core_bound l s (Z.zero n).im)).trans
  rw [←Finset.mul_sum]
  rcases (not_and_or.mp (show ¬ (0 ≤ s ∧ s ≤ T) from hs)) with h|h
  · have hneg := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left (hd.1 s hneg) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_neg hneg]
    have hn : 0 < -s := neg_pos.mpr hneg
    calc
      _ ≤ 2*(c*(2*Real.log T)/(1+ -s)) := by gcongr; exact (logs ht).2
      _ = 4*c*Real.log T*(1/(1+ -s)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hpos := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left (hd.2 s hpos) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_pos (sub_pos.mpr hpos)]
    have hn : 0 < s-T := sub_pos.mpr hpos
    calc
      _ ≤ 2*(c*(2*Real.log T)/(1+(s-T))) := by gcongr; exact (logs ht).2
      _ = 4*c*Real.log T*(1/(1+(s-T))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

lemma two_bounds (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s : ℝ,
      ‖cut Z (Real.log x) T s‖ ≤ K*Real.log T * (gate T s + Real.sqrt T*capAt T s) ∧
      ‖cut Z (Real.log x) T s + cropped x T s‖ * Real.sqrt T ≤
        K*Real.log T * (gate T s + Real.sqrt T*capAt T s) := by
  obtain ⟨b,hb,hB⟩ := outside_cut Z rh
  obtain ⟨c,hc,hC⟩ := zero_cauchy_sum_le Z rh
  obtain ⟨d,hd,hD⟩ := out_cauchy_pointwise Z rh
  have hm : 0 ≤ M := tsum_nonneg major_nn
  have hj := J2_nonneg
  let a := 2*M+36+6*J2+32*c
  have ha : 0 < a := by unfold a; positivity
  let K := a + 4*d + b
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro T x ht hx s
  obtain ⟨hlog,hlog'⟩ := logs ht
  have hl : 0 < Real.log T := by linarith
  have hp : 0 < T := by linarith
  have hx1 : 1 < x := by linarith
  have hr : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ T by linarith)
  have hrx : Real.sqrt T ≤ x :=
    (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩ : Real.sqrt T ≤ T).trans hx
  have hr0 : 0 < Real.sqrt T := by linarith
  have hd0 : 0 ≤ capAt T s := capAt_nn _ _
  have ht' : 0 ≤ Real.sqrt T * capAt T s := by positivity
  by_cases hs : s ∈ Icc (0:ℝ) T
  · rw [cropped,gate,indicator_of_mem hs,indicator_of_mem hs]
    obtain ⟨hs₀,hs₁⟩ := hs
    have hs' := hC s
    have hsm : (∑' n, lor Z s n) ≤ 2*c*Real.log T := by
      apply hs'.2.trans
      rw [abs_of_nonneg hs₀]
      calc
        _ ≤ c * Real.log (T+3) := by gcongr
        _ ≤ c * (2*Real.log T) := by gcongr
        _ = _ := by ring
    constructor
    · apply (inside_cut Z _ _ _ hs'.1).trans
      have hkc : 16*c ≤ K := by unfold K a; linarith
      apply (mul_le_mul_of_nonneg_left hsm (by norm_num : (0:ℝ) ≤ 8)).trans
      rw [show 8*(2*c*Real.log T) = 16*c*Real.log T by ring]
      exact (mul_le_mul_of_nonneg_right hkc hl.le).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    have hE : (∑' n, exterior Z T s n) ≤ d*(Real.log (T+3)*capAt T s + 1/Real.sqrt T) := by
      apply (hD T (by linarith) s ⟨hs₀,hs₁⟩).trans_eq
      rw [capAt,abs_of_nonneg hs₀,abs_of_nonpos (sub_nonpos.mpr hs₁),neg_sub]
      ring
    have hX : (2*M+36+6*J2+16*(∑' n, lor Z s n)) ≤ a * Real.log T := by
      unfold a
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hlog),mul_nonneg hj (sub_nonneg.mpr hlog)]
    have hY : (2*M+36+6*J2+16*(∑' n, lor Z s n))*(1/x)*Real.sqrt T ≤ a*Real.log T := by
      rw [mul_assoc, one_div,inv_mul_eq_div]
      exact (mul_le_mul_of_nonneg_right hX (div_nonneg hr0.le (by linarith : 0 ≤ x))).trans
        (mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith : 0 < x)).mpr hrx))
    have hZ : 2*(∑' n, exterior Z T s n)*Real.sqrt T ≤
        4*d*Real.log T*(1+Real.sqrt T*capAt T s) := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE
        (by norm_num : (0:ℝ) ≤ 2)) hr0.le).trans
      calc
        _ ≤ 2*(d*(2*Real.log T*capAt T s + 1/Real.sqrt T))*Real.sqrt T := by gcongr
        _ = 4*d*Real.log T*(Real.sqrt T*capAt T s) + 2*d := by field_simp; ring
        _ ≤ _ := by nlinarith
    apply (mul_le_mul_of_nonneg_right (combined Z rh hx1 T s hs'.1) hr0.le).trans
    rw [add_mul]
    apply (add_le_add hY hZ).trans
    unfold K
    linarith [mul_nonneg (show 0 ≤ (a+b)*Real.log T by positivity) ht',
      show 0 ≤ b*Real.log T by positivity]
  · simp only [cropped,gate,indicator_of_notMem hs,add_zero,zero_add]
    have hcut := hB T (Real.log x) ht s hs
    have hsK : b ≤ K := by unfold K; linarith
    have h : ‖cut Z (Real.log x) T s‖ * Real.sqrt T ≤
        K*Real.log T * (Real.sqrt T*capAt T s) := by
      rw [mul_comm (Real.sqrt T),←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcut.trans (by gcongr)) hr0.le
    exact ⟨(le_mul_of_one_le_right (norm_nonneg _) hr).trans h,h⟩

lemma integrated {x T : ℝ} (hx : 0 < x) :
    Integrable (fun s => ‖cropped x T s‖^2) ∧
    (∫ s, ‖cropped x T s‖^2) = (∫ s in Icc (0:ℝ) T, v x s) / x := by
  have h : (fun s => ‖cropped x T s‖^2) =
      (Icc (0:ℝ) T).indicator (fun s => v x s / x) := by
    funext s
    by_cases hs : s ∈ Icc (0:ℝ) T <;> simp [cropped,hs,norm_eq hx]
  rw [h,integral_indicator measurableSet_Icc,integral_div]
  exact ⟨((vcont hx).div_const _).integrableOn_Icc.integrable_indicator measurableSet_Icc,rfl⟩

lemma transfer (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x →
      |2*Real.pi*pair (positiveOrdinates rh T) x - (∫ s in Icc (0:ℝ) T, v x s)/x| ≤
       c*(Real.log T)^2 * Real.sqrt T := by
  obtain ⟨K,hK,h⟩ := two_bounds Z rh
  refine ⟨9*K^2*(1+4*Real.pi),by positivity,?_⟩
  intro T x ht hx
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hr : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ T by linarith)
  have hr0 : 0 < Real.sqrt T := by linarith
  let f := cut Z (Real.log x) T
  let g := cropped x T
  let q := (K*Real.log T)^2 * 3
  let H := q * (1+4*Real.pi)
  have hq : 0 ≤ q := by unfold q; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  let k := fun s => q * tax T T s
  have hk : Integrable k := (tax_int T T).const_mul q
  have hb {a s : ℝ} (ha : 0 ≤ a) (h₀ : a ≤ K*Real.log T * (gate T s + Real.sqrt T*capAt T s)) :
      a^2 ≤ k s := by
    apply (pow_le_pow_left₀ ha h₀ 2).trans
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (tax_bound ht0.le T s) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm
  have h₁ (s : ℝ) : ‖f s‖^2 ≤ k s := hb (norm_nonneg _) (h T x ht hx s).1
  have h₂ (s : ℝ) : ‖f s + g s‖^2 ≤ k s / T := by
    have hh := hb (by positivity) (h T x ht hx s).2
    rw [mul_pow,Real.sq_sqrt ht0.le] at hh
    exact (le_div_iff₀ ht0).mpr hh
  have h₃ : (∫ s, k s) ≤ H*T := by
    unfold k H
    rw [integral_const_mul,mul_assoc q (1+4*Real.pi) T]
    exact mul_le_mul_of_nonneg_left (tax_integral ht0.le le_rfl) hq
  have hi : Integrable (fun s => ‖f s‖^2) := cut_sq_int _ _ _
  have h₄ := (integral_mono hi hk h₁).trans h₃
  have h₅ := energy_int (a:=f) (b:=g) hi (integrated hx0).1 (hk.div_const T)
    (one_div_pos.mpr hr0) h₂
  rw [←cut_integral Z rh (positiveOrdinates_spec rh T),←(integrated hx0).2,abs_sub_comm]
  apply h₅.trans
  rw [integral_div,one_div_one_div]
  have h₆ : (∫ s, k s)/T ≤ H := (div_le_iff₀ ht0).mpr h₃
  calc
    _ ≤ 1/Real.sqrt T*(H*T) + (1+Real.sqrt T)*H := by gcongr
    _ = H*Real.sqrt T + (1+Real.sqrt T)*H := by
      congr 1
      field_simp
      rw [Real.sq_sqrt ht0.le,mul_comm H]
    _ ≤ 3*H*Real.sqrt T := by nlinarith
    _ = _ := by unfold H q; ring

lemma threshold (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, c*(Real.log T)^2 * Real.sqrt T ≤ T^(2/3:ℝ) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/12 by norm_num)).pow (show 0 < (2:ℕ) by decide)).bound
    (one_div_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T ht hp
  simp only [Real.norm_eq_abs,abs_pow,abs_of_pos (Real.rpow_pos_of_pos hp _),
    sq_abs] at ht
  calc
    _ ≤ c * (1/c * (T^(1/12:ℝ))^2) * Real.sqrt T := by gcongr
    _ = _ := by
      rw [←mul_assoc c,mul_one_div_cancel hc.ne',one_mul,Real.sqrt_eq_rpow,
        ←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      norm_num

end
end PoleFix

open PoleFix

theorem Conjectures.TriangleLogSaving.Am113V2 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

let P : Finset ℝ → ℝ → ℝ := fun Γ x => ∑ y ∈ Γ, ∑ z ∈ Γ,
 (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
let e := fun u : ℝ => Complex.exp (Complex.I*u)
let a := fun (x : ℝ) (n : ℕ) =>
 ArithmeticFunction.vonMangoldt n * min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

∀ A : ℝ, 0 < A → ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧
 ∀ x : ℝ, T ≤ x → x ≤ T*(Real.log T)^A →
 let d := fun (t : ℝ) (n : ℕ) =>
   (a x (n+1):ℂ)*e (-t*Real.log (n+1:ℕ))
 let main := fun t : ℝ => (x:ℂ)*e (-t*Real.log x) *
   (((3/2:ℂ)-Complex.I*(t:ℂ))⁻¹ + ((1/2:ℂ)+Complex.I*(t:ℂ))⁻¹)
 let V := fun t : ℝ => ‖(∑' n, d t n) - main t‖^2
 (∀ t : ℝ, Summable (d t)) ∧ IntegrableOn V (Set.Icc 0 T) ∧
 |2*Real.pi*P Γ x - (∫ t in Set.Icc (0:ℝ) T, V t)/x| ≤ T^(2/3:ℝ)) := by
  intro rh ρ m full P e a A hA
  have hm : m = AM110Seed.ord := by
    funext y
    dsimp only [m,ρ,AM110Seed.ord,AM110Seed.critPt]
    rw [mul_comm Complex.I]
  obtain ⟨Z,_⟩ := AnalyticNumberTheory.RiemannZeta.exists_centered_logDeriv_riemannZeta
  obtain ⟨c,hc,h⟩ := transfer Z rh
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.1 (threshold c hc)
  refine ⟨max b 3,le_max_right ..,?_⟩
  intro T ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  dsimp only [full,P]
  rw [hm]
  refine ⟨AM110Seed.positiveOrdinates rh T,AM110Seed.positiveOrdinates_spec rh T,?_⟩
  intro x hx _
  have hx0 : 0 < x := by linarith
  exact ⟨raw_sum hx0, (vcont hx0).integrableOn_Icc, (h T x h₂ hx).trans (hb T h₁)⟩
