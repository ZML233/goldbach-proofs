import Conjectures.Goldbach.FcxValues.ShortArithmetic

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortOddTotal.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Distance with distinct profile names.
When the denominator is small every archimedean branch lies close to
the same pole. The two choices of imaginary unit give disjoint sets.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal.Cyclic Real Finset

variable {Y a e i : ℂ}

def far (Y : ℂ) := 3000000000000000 ≤ ‖Y‖

lemma near (h : Point Y a e) (hy : far Y) : ‖a‖ < 0.16 := by
  by_contra! ha
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr h.nz
  have hA : ‖A a‖ ≤ 92 * ‖a‖^2 := by
    have hu := (norm_add_le (a^2-2*a) 2).trans
      (add_le_add_left (norm_sub_le (a^2) (2*a)) _)
    unfold A
    norm_num [norm_pow,norm_mul] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hr.le]
  have hB : ‖B a‖ ≤ 15530 * ‖a‖^3 := by
    have hu := norm_sub_le (4*a^3) (27*A a)
    unfold B
    norm_num [norm_pow,norm_mul] at hu
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖a‖)]
  have hh := congrArg norm h.rel
  rw [norm_mul,norm_mul,norm_pow,norm_pow] at hh
  have he := mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) hB 3) (by positivity) (by positivity)
  rw [hh] at he
  have hu : ‖Y‖ * ‖a‖ ≤ 92 * 15530^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 11)
    linear_combination he
  have hf := mul_le_mul (show (3000000000000000:ℝ) ≤ ‖Y‖ from hy) ha (by norm_num) (norm_nonneg _)
  linarith

lemma disk (h : Point Y a e) (hy : far Y) : ‖A a - 2‖ ≤ 0.35 := by
  rw [A,add_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_mul]
  norm_num
  nlinarith [near h hy,norm_nonneg a]

lemma separate {a' e' i' Y' : ℂ} (hi : i^2 = -1) (hi' : i'^2 = -1)
    (h : Point Y a e) (h' : Point Y' a' e') (hy : far Y) (hy' : far Y')
    (he : mark i a e = mark i' a' e') : i = i' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans hi'.symm) with s|s
  · exact s
  have ht := mark_relation hi h.aux
  rw [he,mark_relation hi' h'.aux] at ht
  have hn := mul_right_cancel₀ (mark_ne hi' h'.aux) ht
  have hi₀ : i' ≠ 0 := by intro hz; rw [hz] at hi'; norm_num at hi'
  have ha : A a' = -A a := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hi₀)
    rw [s] at hn
    linear_combination hn
  have hm := (norm_add_le (A a-2) (A a'-2)).trans (add_le_add (disk h hy) (disk h' hy'))
  rw [ha,show A a-2+(-A a-2) = -4 by ring] at hm
  norm_num at hm

lemma norm_mark (hi : i^2 = -1) (he : e^2 = M a) :
    (‖mark i a e‖ + ‖mark i a e‖⁻¹)^2 =
      2*(‖A a‖^2 + ‖A a ^2 - 1‖ + 1) := by
  have hn : ‖i‖ = 1 := by
    have h := congrArg norm hi
    rw [norm_pow,norm_neg,norm_one] at h
    nlinarith [norm_nonneg i]
  let x := A a
  let y := (a-1)*e
  have he' : y^2 = x^2 - 1 := by
    unfold x y
    linear_combination -recip he
  have h₁ : ‖mark i a e‖ = ‖x-y‖ := by rw [mark,norm_mul,hn,one_mul]
  have h₂ : ‖x-y‖ * ‖x+y‖ = 1 := by rw [← norm_mul,show (x-y)*(x+y)=1 from recip he,norm_one]
  rw [h₁,← eq_inv_of_mul_eq_one_right h₂]
  have h₃ := parallelogram_law_with_norm ℂ x y
  change _ = 2*(‖x‖^2 + ‖x^2-1‖ + 1)
  rw [← he',norm_pow]
  nlinarith only [h₂,h₃]

lemma norm_error (x : ℂ) :
    ‖x^2 - 1‖^2 = (‖x‖^2 - 1)^2 + 4*x.im^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [pow_two,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  ring

lemma error_bound {x : ℂ} (hx : ‖x-2‖ ≤ 0.35) : ‖x^2-1‖ ≤ ‖x‖^2 - 1 + 0.15 := by
  have hi : |x.im| ≤ 0.35 := by simpa using (Complex.abs_im_le_norm (x-2)).trans hx
  have hl : 1.65 ≤ ‖x‖ := by
    have hu := norm_sub_norm_le (2:ℂ) x
    rw [norm_sub_rev] at hu
    norm_num at hu
    linarith
  have h₂ : 2.72 ≤ ‖x‖^2 := by nlinarith
  apply le_of_sq_le_sq _ (by linarith)
  rw [norm_error]
  nlinarith [sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.35)] : |x.im| ≤ |(0.35:ℝ)|)]

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Infinity with distinct profile names.
The archimedean part of the comparison, summed over the twelve branches.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal.Cyclic Real Finset
open OrderTriple

variable {Y a e i : ℂ}

lemma cost_bound (hi : i^2 = -1) (h : Point Y a e) (hy : far Y) :
    LargeProfile.cost (mark i a e) ≤ (log 2 + log ‖A a‖)/2 + 0.0075 := by
  have hx := disk h hy
  have hl : 1.65 ≤ ‖A a‖ := by
    have hu := norm_sub_norm_le (2:ℂ) (A a)
    rw [norm_sub_rev] at hu
    norm_num at hu
    linarith
  have hn : 0 < ‖A a‖ := by linarith
  have ht := norm_pos_iff.mpr (mark_ne hi h.aux)
  have he : (‖mark i a e‖ + ‖mark i a e‖⁻¹)^2 ≤
      (2*‖A a‖)^2 * 1.03 := by
    rw [norm_mark hi h.aux]
    nlinarith [error_bound hx]
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_mul (by positivity) (by norm_num),log_pow,
    log_mul (by norm_num) hn.ne',Nat.cast_ofNat] at hu
  rw [cost,← log_div (by positivity) ht.ne',
    show (1+‖mark i a e‖^2)/‖mark i a e‖ = ‖mark i a e‖ + ‖mark i a e‖⁻¹ by field_simp; ring]
  linarith only [hu, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.03)]

lemma arch_bound {a e : Index → ℂ} (hi : i^2 = -1) (h : Family Y a e) (hy : far Y) :
    ∑ j, LargeProfile.cost (mark i (a j) (e j)) ≤ 8.408 := by
  have hn : Y ≠ 0 := by intro he; unfold far at hy; rw [he,norm_zero] at hy; norm_num at hy
  have hp : ∑ j, log ‖A (a j)‖ = 12*log 2 := by
    rw [← Real.log_prod (fun j _ => norm_ne_zero_iff.mpr ((h.pt j).ne hn).1),
      ← norm_prod,h.prodA,norm_pow,log_pow]
    norm_num
  refine (Finset.sum_le_sum fun j _ => cost_bound hi (h.pt j) hy).trans ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,hp]
  norm_num [Index]
  linarith only [log_two_lt_d9]

lemma identifies {Y i a e : Qbar} (hi : i^2 = -1) (h : Point Y a e)
    (hy : ∀ σ : Qbar →+* ℂ, far (σ Y)) : Identifies i (mark i a e) := by
  intro σ τ ht
  rw [map_mark,map_mark] at ht
  exact separate (by rw [← map_pow,hi,map_neg,map_one])
    (by rw [← map_pow,hi,map_neg,map_one]) (h.map σ) (h.map τ) (hy σ) (hy τ) ht

lemma compare_family {Y i : Qbar} {a e : Index → Qbar} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (h : Family Y a e)
    (hy : ∀ σ : Qbar →+* ℂ, far (σ Y)) (hg : g.HasFiniteSupport)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Earnings p (fun j => mark (σ i) (σ (a j)) (σ (e j))) (g p)) :
    primeSum g ≤ 3.452 := by
  have h₁ := comparison (t:=fun j => mark i (a j) (e j)) (H:=8.408) hi
    (fun j => identifies hi (h.pt j) hy) hg
    (fun σ => by
      simp_rw [map_mark]
      exact arch_bound (by rw [← map_pow,hi,map_neg,map_one]) (h.map σ) (hy σ))
    (fun p σ => by simp_rw [map_mark]; exact hl p σ)
  norm_num [Index] at h₁ ⊢
  exact h₁

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddMap with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace LargeProfile.Odd

variable {K : Type*} [Field K]

def D (r : K) : K := 2*r^2 - 6*r + 3
def D' (r : K) : K := 4*r - 6

def R (r : K) : K := 4*r^5 - 20*r^4 + 40*r^3 - 40*r^2 + 21*r - 5
def R' (r : K) : K := 20*r^4 - 80*r^3 + 120*r^2 - 80*r + 21

def Q (r : K) : K := -16*r^6 + 36*r^5 + 36*r^4 - 216*r^3 + 324*r^2 - 243*r + 81
def Q' (r : K) : K := -96*r^5 + 180*r^4 + 144*r^3 - 648*r^2 + 648*r - 243

def P (r : K) : K := 64*r^12 + 896*r^11 - 10752*r^10 + 48320*r^9 - 130032*r^8 + 247104*r^7 - 362880*r^6 + 
    427680*r^5 - 399492*r^4 + 281880*r^3 - 139968*r^2 + 43740*r - 6561
def P' (r : K) : K := 768*r^11 + 9856*r^10 - 107520*r^9 + 434880*r^8 - 1040256*r^7 + 1729728*r^6 - 2177280*r^5 + 
    2138400*r^4 - 1597968*r^3 + 845640*r^2 - 279936*r + 43740


lemma balance (r : K) : P r ^ 2 + 16*R r*Q r ^ 3 = D r ^ 12 := by
  unfold P R Q D
  ring

lemma derivative_X (r : K) :
    P' r * D r - 6*P r*D' r = -16*Q r ^ 2 := by
  unfold P' P D D' Q
  ring

lemma derivative_Y (r : K) :
    (R' r*Q r+3*R r*Q' r)*D r - 12*D' r*R r*Q r = 2*P r := by
  unfold P R R' D D' Q Q'
  ring

lemma Q_eq (r : K) : Q r = -2*D r^3-27*R r := by
  unfold Q D R
  ring

structure Lane (Y a e r : K) : Prop extends Point Y a e where
  pair : 2*(r-1) = e-(a-1)

variable {Y a e r : K}

lemma lane [CharZero K] (h : Point Y a e) :
    Lane Y a e ((e-(a-1))/2+1) :=
  ⟨h,by ring⟩

namespace Lane
variable (h : Lane Y a e r)
include h

lemma val_eq [CharZero K] (i : K) : mark i a e = 2*i*(r-1)^2 := by
  unfold mark
  rw [A_sq]
  have hm := h.aux
  rw [M_sq] at hm
  linear_combination -i/2 * hm - i/2*(2*(r-1)+e-(a-1))*h.pair

lemma mul_eq [CharZero K] : 2*(r-1)*(a-1) = 1-2*(r-1)^2 := by
  have hm := h.aux
  rw [M_sq] at hm
  linear_combination hm/2 + (2*(r-1)+a-1+e)/2*h.pair

lemma eqD [CharZero K] : D r = -2*(r-1)*a := by
  unfold D
  linear_combination h.mul_eq

lemma eqR [CharZero K] : R r = 4*(r-1)^3*A a := by
  unfold R
  rw [A_sq]
  linear_combination -(r-1)*(2*(r-1)*(a-1)+1-2*(r-1)^2)*h.mul_eq

lemma eqQ [CharZero K] : Q r = 4*(r-1)^3*B a := by
  rw [Q_eq,h.eqD,h.eqR,B]
  ring

lemma relY [CharZero K] : 16*R r*Q r ^3 = Y*D r^12 := by
  rw [h.eqR,h.eqQ,h.eqD]
  linear_combination 4096*(r-1)^12*h.rel

lemma relX [CharZero K] : P r ^ 2 = (1-Y)*D r^12 := by
  linear_combination balance r - h.relY

end Lane
end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddJet with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {r : PadicAlgCl p} {u z : ℝ}

lemma jet_D (j : Jet p) (hr : VBound p r 0)
    : j.Proxy (D r) ((D' r : PadicAlgCl p) * j.D r) (0) := by
  have h := j.proxy hr
  have hh := ((constant j 2).mul (h.pow 2)).mono (show 0 ≤ _ by simp)
    |>.sub (((constant j 6).mul h).mono (show 0 ≤ _ by simp))
    |>.add ((constant j 3).mono (show 0 ≤ _ by simp))
  convert hh using 1 <;>
    norm_num [D,D',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_R (j : Jet p) (hr : VBound p r 0)
    : j.Proxy (R r) ((R' r : PadicAlgCl p) * j.D r) (0) := by
  have h := j.proxy hr
  have hh := ((constant j 4).mul (h.pow 5)).mono (show 0 ≤ _ by simp)
    |>.sub (((constant j 20).mul (h.pow 4)).mono (show 0 ≤ _ by simp))
    |>.add (((constant j 40).mul (h.pow 3)).mono (show 0 ≤ _ by simp))
    |>.sub (((constant j 40).mul (h.pow 2)).mono (show 0 ≤ _ by simp))
    |>.add (((constant j 21).mul h).mono (show 0 ≤ _ by simp))
    |>.sub ((constant j 5).mono (show 0 ≤ _ by simp))
  convert hh using 1 <;>
    norm_num [R,R',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_Q (j : Jet p) (hr : VBound p r u)
    (hu : 0 ≤ u) (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (he : u ≤ 2/3*z)
    : j.Proxy (Q r) ((Q' r : PadicAlgCl p) * j.D r) (9/2*u) := by
  have h := j.proxy hr
  have hh := (((constant j 16).mul (h.pow 6)).mono (show 9/2*u ≤ _ by push_cast; linarith)).neg
    |>.add (((scaled_const (q:=3) j 36 1 4 h3 hz (by decide)).mul (h.pow 5)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 36 1 4 h3 hz (by decide)).mul (h.pow 4)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 216 2 8 h3 hz (by decide)).mul (h.pow 3)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 324 3 4 h3 hz (by decide)).mul (h.pow 2)).mono (show 9/2*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 243 4 1 h3 hz (by decide)).mul h).mono (show 9/2*u ≤ _ by linarith))
    |>.add ((scaled_const (q:=3) j 81 3 1 h3 hz (by decide)).mono (show 9/2*u ≤ _ by push_cast; linarith))
  convert hh using 1 <;>
    norm_num [Q,Q',PadicComplex.coe_eq,map_ofNat]
  ring

lemma jet_P (j : Jet p) (hr : VBound p r u)
    (hu : 0 ≤ u) (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (he : u ≤ 2/3*z)
    : j.Proxy (P r) ((P' r : PadicAlgCl p) * j.D r) (9*u) := by
  have h := j.proxy hr
  have hh := ((constant j 64).mul (h.pow 12)).mono (show 9*u ≤ _ by push_cast; linarith)
    |>.add (((constant j 896).mul (h.pow 11)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((constant j 10752).mul (h.pow 10)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((constant j 48320).mul (h.pow 9)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 130032 2 4816 h3 hz (by decide)).mul (h.pow 8)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 247104 2 9152 h3 hz (by decide)).mul (h.pow 7)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 362880 3 4480 h3 hz (by decide)).mul (h.pow 6)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 427680 4 1760 h3 hz (by decide)).mul (h.pow 5)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 399492 5 548 h3 hz (by decide)).mul (h.pow 4)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 281880 4 1160 h3 hz (by decide)).mul (h.pow 3)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 139968 6 64 h3 hz (by decide)).mul (h.pow 2)).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 43740 6 20 h3 hz (by decide)).mul h).mono (show 9*u ≤ _ by push_cast; linarith))
    |>.sub ((scaled_const (q:=3) j 6561 7 1 h3 hz (by decide)).mono (show 9*u ≤ _ by push_cast; linarith))
  convert hh using 1 <;>
    norm_num [P,P',PadicComplex.coe_eq,map_ofNat]
  ring

end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddSolve with distinct profile names.
Two implicit derivative formulas on the normalized Gaussian cover.
One uses the square coordinate, the other uses the cube coordinate.
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {r S W : PadicAlgCl p}
    {u z h f d b l t : ℝ}

lemma six (h3 : VExact p (3 : PadicAlgCl p) z) :
    VBound p ((6:ℕ) : PadicAlgCl p) z := by
  have he := (numer (p:=p) 2).mul h3.bound
  norm_num at he ⊢
  exact he

lemma twelve (h3 : VExact p (3 : PadicAlgCl p) z) :
    VBound p ((12:ℕ) : PadicAlgCl p) z := by
  have he := (numer (p:=p) 4).mul h3.bound
  norm_num at he ⊢
  exact he

lemma sixteen (h2 : VExact p (2 : PadicAlgCl p) 0) :
    VExact p (16 : PadicAlgCl p) 0 := by
  convert h2.pow 4 using 1 <;> norm_num

lemma x_derivative (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r u) (hu : 0 ≤ u) (he : u ≤ 2/3*z)
    (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hS : JExact S f d) (hX : P r = S*D r^6)
    (h₀ : l ≤ 9*u) (h₁ : l ≤ d+6*h) (h₂ : l ≤ f+z+5*h)
    (ht : 2*b+t ≤ l+h) : JBound r 0 t := by
  refine ⟨hr.mono hu,fun j => ?_⟩
  have hs := solve_power hS.val.bound hD.bound (hS.der j)
    (jet_D j (hr.mono hu)).err (six h3) (l:=l)
    (by norm_num; linarith [hS.le]) (by norm_num; linarith) (by norm_num; linarith)
  have hp := (jet_P j hr hu h3 hz he).err.mono h₀
  rw [← hX] at hs
  have hb := (hs.sub hp).mul hD.coe.bound
  have hv := ((sixteen h2).neg.mul (hQ.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_X,hX]
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_pow,map_ofNat]
  norm_num
  ring

lemma y_derivative (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r u) (hu : 0 ≤ u) (he : u ≤ 2/3*z)
    (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hP : VExact p (P r) f) (hW : JExact W d (d-1))
    (hY : R r*Q r^3 = W*D r^12)
    (h₀ : l ≤ b) (h₁ : l ≤ z+9/2*u)
    (h₂ : l+2*b ≤ d-1+12*h) (h₃ : l+2*b ≤ d+z+11*h)
    (ht : f+t ≤ l+h) : JBound r 0 t := by
  refine ⟨hr.mono hu,fun j => ?_⟩
  have hw := solve_power hW.val.bound hD.bound (hW.der j)
    (jet_D j (hr.mono hu)).err (twelve h3) (l:=l+2*b)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hR := jet_R j (hr.mono hu)
  have hq := lift_power 3 hR.val hQ.bound hR.err (jet_Q j hr hu h3 hz he).err
    (show VBound p ((3:ℕ) : PadicAlgCl p) z by simpa using h3.bound) (l:=l+2*b)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [← hY] at hw
  have hb := (hw.sub hq).mul hD.coe.bound
  have hv := ((h2.mul hP).mul (hQ.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_Y]
  have hm := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) hY
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_ofNat] at hm ⊢
  norm_num
  linear_combination -12 * (algebraMap (PadicAlgCl p) ℂ_[p]) (D' r) * j.D r * hm

end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddLane with distinct profile names.
Integral coordinates at odd primes, with a chart for the unit roots.
-/
noncomputable section
namespace LargeProfile.Odd.Lane
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

variable {p : ℕ} [Fact p.Prime] {r Y a e i : PadicAlgCl p}
    {x y n h k b z d : ℝ}
    (v : Lane Y a e r)
include v

lemma s_unit (h2 : VExact p (2 : PadicAlgCl p) 0) (ha : VBound p a 0) :
    VExact p (r-1) 0 := by
  have hu : VBound p (a-1) 0 := ha.sub VExact.one.bound
  have he : VBound p e 0 := by
    by_cases hz : e = 0
    · rw [hz]; exact VBound.zero
    obtain ⟨t,ht⟩ := VExact.exists (p:=p) hz
    have hh := ht.pow 2
    rw [v.aux,M_sq] at hh
    have hm := hh.bound_iff.mp (((hu.pow 2).mono (by simp)).add h2.bound)
    apply ht.bound.mono
    push_cast at hm
    linarith
  have hh := (he.sub hu).div h2
  rw [← v.pair,mul_div_cancel_left₀ _ h2.ne,sub_zero] at hh
  have ht : VExact p ((r-1)*(e+(a-1))) 0 := by
    have he' := v.aux
    rw [M_sq] at he'
    rw [show (r-1)*(e+(a-1))=1 by
      linear_combination (e+(a-1))/2*v.pair + he'/2]
    exact VExact.one
  have hn := (he.add hu).mul ht.inv.bound
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul ht.ne),one_mul,
    neg_zero,add_zero] at hn
  obtain ⟨t,ht⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul ht.ne)
  rw [show t=0 by linarith [ht.bound_iff.mp hh,ht.inv.bound_iff.mp hn]] at ht
  exact ht

lemma vD (h2 : VExact p (2 : PadicAlgCl p) 0) (hs : VExact p (r-1) 0)
    (ha : VExact p a h) : VExact p (D r) h := by
  rw [v.eqD]
  simpa using (h2.neg.mul hs).mul ha

lemma vQ (hs : VExact p (r-1) 0) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hB : VExact p (B a) b) : VExact p (Q r) b := by
  have h4 : VExact p (4:PadicAlgCl p) 0 := by convert h2.pow 2 using 1 <;> norm_num
  rw [v.eqQ]
  simpa using (h4.mul (hs.pow 3)).mul hB

lemma vP (u : Entry Y x y n) (hD : VExact p (D r) h) :
    VExact p (P r) ((x-n)/2+6*h) := by
  have hh := u.square.val.mul (hD.pow 12)
  rw [← v.relX] at hh
  apply align (hh.of_pow (by decide)) rfl
  push_cast
  ring

lemma root (hD : VExact p (D r) h) :
    (P r / D r^6)^2 = 1-Y := by
  rw [div_pow,← pow_mul,v.relX,mul_div_cancel_right₀ _ (pow_ne_zero _ hD.ne)]

lemma ratioY : R r * Q r^3 = Y/16*D r^12 := by
  linear_combination v.relY/16

lemma unit_mark (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hs : VExact p (r-1) 0) : VExact p (mark i a e) 0 := by
  rw [v.val_eq]
  simpa using (h2.mul (i_unit hi)).mul (hs.pow 2)

lemma jet_mark (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) 0)
    (hr : JBound r 0 d) (hd : d ≤ 0) : JBound (mark i a e) 0 d := by
  have ht : JBound (2 : PadicAlgCl p) 0 d := by
    simpa using (JBound.natCast (p:=p) 2).mono le_rfl hd
  have hi' := (i_jet hi h2).bound.mono le_rfl (by simpa using hd : d ≤ -(0:ℝ))
  have hs := hr.sub (JExact.one.bound.mono le_rfl hd)
  rw [v.val_eq,pow_two]
  simpa using (ht.mul hi').mul (hs.mul hs)

lemma jet_A (h2 : VExact p (2 : PadicAlgCl p) 0) (hs : VExact p (r-1) 0)
    (hr : JBound r 0 0) (hQ : VExact p (Q r) 0)
    (hD : VExact p (D r) 0) (u : Entry Y x y n) :
    JExact (A a) (y-n) (y-n-1) := by
  have hd : JExact (D r) 0 0 := by
    refine ⟨hD,fun j => ?_⟩
    have hh := jet_D j hr.val
    rw [hh.der_iff le_rfl]
    have h4 : VBound p (4:PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
    have h6 : VBound p (6:PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
    have ht : VBound p (D' r) 0 := ((h4.mul hr.val).mono (by simp)).sub h6
    simpa using ht.coe.mul (hr.der j)
  have hj : JBound a 0 0 := by
    have h₂ : JBound (2:PadicAlgCl p) 0 0 := by simpa using JBound.natCast (p:=p) 2
    have hv := jmul h₂.neg (hr.sub JExact.one.bound)
    have ht := hv.exact (show VExact p (-(2:PadicAlgCl p)*(r-1)) 0 by simpa using h2.neg.mul hs)
    have hh := jmul hd.bound (junit ht)
    rwa [v.eqD,mul_right_comm,mul_inv_cancel₀ ht.val.ne,one_mul] at hh
  have ha : VExact p a 0 := by
    have hhh := hD.div (h2.neg.mul hs)
    rw [v.eqD,mul_div_cancel_left₀ _ (mul_ne_zero h2.neg.ne hs.ne)] at hhh
    simpa using hhh
  have hc : JBound (A a) 0 0 := by rw [A_sq]; exact (jpow (hj.sub JExact.one.bound) 2).add JExact.one.bound
  have hb : JBound (B a) 0 0 :=
    (jmul (by simpa using JBound.natCast (p:=p) 4) (jpow hj 3)).sub
      (jmul (by simpa using JBound.natCast (p:=p) 27) hc)
  have h4 : VExact p (4:PadicAlgCl p) 0 := by convert h2.pow 2 using 1 <;> norm_num
  have hv := hQ.div (h4.mul (hs.pow 3))
  rw [v.eqQ,mul_div_cancel_left₀ _ (mul_ne_zero h4.ne (pow_ne_zero _ hs.ne))] at hv
  have hB : VExact p (B a) 0 := by simpa using hv
  have h₁ := (integral_unit hj ha).pow_loss 12
  have h₂ := (integral_unit hb hB).pow_loss 3
  have hm := (u.ratY.mul_loss h₁).div_loss h₂
  rw [← v.rel,mul_div_cancel_right₀ _ (pow_ne_zero _ hB.ne)] at hm
  simpa using hm

end LargeProfile.Odd.Lane
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Valuation with distinct profile names.
Valuations of the two factors of the cube coordinate. Two evaluations
of the monic polynomial keep track of all roots of negative valuation.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset

variable {p : ℕ} [Fact p.Prime] {Y a e i : PadicAlgCl p}
    {x y n h k b z w : ℝ}

lemma v4 (h2 : VExact p (2 : PadicAlgCl p) w) : VExact p (4 : PadicAlgCl p) (2*w) :=
  align (h2.pow 2) (by norm_num) (by norm_num)

lemma v27 (h3 : VExact p (3 : PadicAlgCl p) z) : VExact p (27 : PadicAlgCl p) (3*z) :=
  align (h3.pow 3) (by norm_num) (by norm_num)

lemma vA_small (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (ha : VExact p a h) (hl : 2*h < w) : VExact p (A a) (2*h) := by
  have hh : VExact p (a^2) (2*h) := by simpa using ha.pow 2
  exact (hh.sub_of_lt (h2.mul ha).bound (by linarith)).add_of_lt h2.bound hl

lemma vA_large (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hl : w < 2*h) (hh : 0 < h) : VExact p (A a) w := by
  rw [A,add_comm]
  apply h2.add_of_lt ((ha.pow 2).bound.sub_min (h2.mul ha).bound)
  rw [lt_min_iff]
  push_cast
  constructor <;> linarith

lemma vA_int (ha : VBound p a 0) : VBound p (A a) 0 := by
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  exact (((ha.pow 2).mono (by simp)).sub ((h2.mul ha).mono (by simp))).add h2

lemma vB_int (ha : VBound p a 0) : VBound p (B a) 0 := by
  have h4 : VBound p (4 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  exact ((h4.mul (ha.pow 3)).mono (by simp)).sub ((h27.mul (vA_int ha)).mono (by simp))

lemma vB_left (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hl : 2*w+3*h < 3*z+k) :
    VExact p (B a) (2*w+3*h) := by
  have hv := (v4 h2).mul (ha.pow 3)
  push_cast at hv
  exact hv.sub_of_lt ((v27 h3).mul hA).bound hl

lemma vB_right (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hl : 3*z+k < 2*w+3*h) :
    VExact p (B a) (3*z+k) := by
  have hv := (v4 h2).mul (ha.pow 3)
  push_cast at hv
  rw [B,sub_eq_add_neg,add_comm]
  exact ((v27 h3).mul hA).neg.add_of_lt hv.bound hl

lemma vB_lower (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    min (2*w+3*h) (3*z+k) ≤ b := by
  apply hB.bound_iff.mp
  simpa [B] using ((v4 h2).mul (ha.pow 3)).bound.sub_min ((v27 h3).mul hA).bound

lemma vA_unit (ha : VExact p a 0) (hy : 0 < y)
    (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (hw : w = 1 ∨ (w = 0 ∧ z = 1)) : VExact p (1-a) 0 := by
  have hA := val ((v.ne u.cube.val.ne).1)
  have hB := val ((v.ne u.cube.val.ne).2)
  have he := equation u v ha hA hB
  have hn := (u.at_y hy).2
  rcases hw with hw|⟨hw,hz⟩
  · have hk := hA.unique (vA_small h2 (by linarith) ha (by linarith))
    have hz0 : z = 0 := by
      have he₂ := h2.unique VExact.two
      have hp₂ : p = 2 := by split at he₂ <;> first | assumption | linarith
      have h := h3.unique threes
      rw [ite_eq_right (by omega : p ≠ 3)] at h
      exact h
    have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
    linarith
  have hk : 0 < padVal (A a) := by
    have hh := hA.bound_iff.mp (vA_int ha.bound)
    by_contra! hd
    have hb := hB.unique (vB_left h2 h3 ha hA (by linarith))
    linarith
  have hsq := VExact.one.sub_of_lt hA.bound hk
  rw [A_sq,show 1-((a-1)^2+1)= -((1-a)^2) by ring] at hsq
  have he := hsq.neg
  rw [neg_neg] at he
  simpa using he.of_pow (by decide)

lemma neg_product {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (hy : 0 < y)
    (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z)
    (hw : w = 1 ∨ (w = 0 ∧ z = 1)) :
    ∑ j, min 0 (padVal (a j)) = -y := by
  have hval (j) : VExact p (1-a j) (min 0 (padVal (a j))) := by
    have ha := val (f.pt j).nz
    by_cases he : 0 = padVal (a j)
    · rw [← he,min_self]
      rw [← he] at ha
      exact vA_unit ha hy u (f.pt j) h2 h3 hw
    exact VExact.one.sub_of_ne ha he
  have hn := (u.at_y hy).2
  have hp : p ≠ 23 := by
    intro hp
    have he₂ := h2.unique VExact.two
    have he₃ := h3.unique threes
    norm_num [hp] at he₂ he₃
    rcases hw with h|⟨h,_⟩ <;> linarith
  have h23 : VExact p (23 : PadicAlgCl p) 0 := by
    simpa [hp] using VExact.prime (p:=p) (by decide : Nat.Prime 23)
  have hu := u.cube.val.mul (prod_val univ fun j => (hval j).ne)
  rw [f.plus, show Y - A 1 * B 1^3 = (23:PadicAlgCl p)^3+Y by unfold B A; ring] at hu
  have hv := (h23.pow 3).add_of_lt u.cube.val.bound (by simp; linarith)
  have hh := hu.unique hv
  simp_rw [show ∀ j, padVal (1-a j) = min 0 (padVal (a j)) from fun j => (hval j).log_eq] at hh
  linarith

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddRadius with distinct profile names.
The two radii about the ramified centre in residue characteristic three.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {r : PadicAlgCl p} {h b : ℝ}

lemma bound_power (hr : VBound p r h) (n : ℕ) (hh : b ≤ n*h) : VBound p (r^n) b :=
  (hr.pow n).mono hh

lemma scaled_val (n q m k : ℕ) (hq : VExact p (q : PadicAlgCl p) 1)
    (hn : n = q^m*k) : VBound p (n : PadicAlgCl p) (m:ℝ) := by
  rw [hn,Nat.cast_mul,Nat.cast_pow]
  simpa using (hq.pow m).bound.mul (numer k)

namespace Odd

lemma radius_half (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) 1) (hr : VBound p r 0)
    (hD : VBound p (D r) 1) : VBound p r (1/2) := by
  have h6 : VBound p (6 : PadicAlgCl p) 1 := by
    simpa using six h3
  have hh := (hD.add ((h6.mul hr).mono (by norm_num))).sub h3.bound
  have ht : VBound p (2*r^2) 1 := hh.congr (by unfold D; ring)
  by_cases he : r = 0
  · rw [he]; exact VBound.zero
  have hv := val he
  have hl := (h2.mul (hv.pow 2)).bound_iff.mp ht
  exact hv.bound.mono (by push_cast at hl; linarith)

lemma radius_full (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) 1) (hr : VBound p r 0)
    (hD : VBound p (D r) 1) (hQ : VBound p (Q r) 4) : VBound p r (2/3) := by
  have hu := radius_half h2 h3 hr hD
  have h36 := scaled_val 36 3 2 4 h3 (by decide)
  have h₂ := scaled_val 216 3 3 8 h3 (by decide)
  have h₃ := scaled_val 324 3 4 4 h3 (by decide)
  have h₄ := scaled_val 243 3 5 1 h3 (by decide)
  have h₅ := scaled_val 81 3 4 1 h3 (by decide)
  have hq : VBound p (Q r-36*r^5-36*r^4+216*r^3-324*r^2+243*r-81) 4 := by
    norm_num at h36 h₂ h₃ h₄ h₅
    exact (((((hQ.sub ((h36.mul (hu.pow 5)).mono (by norm_num))).sub
      ((h36.mul (hu.pow 4)).mono (by norm_num))).add
      ((h₂.mul (hu.pow 3)).mono (by norm_num))).sub
      ((h₃.mul (hu.pow 2)).mono (by norm_num))).add
      ((h₄.mul hu).mono (by norm_num))).sub h₅
  have ht : VBound p (-16*r^6) 4 := hq.congr (by unfold Q; ring)
  by_cases he : r = 0
  · rw [he]; exact VBound.zero
  have hv := val he
  have hl := ((sixteen h2).neg.mul (hv.pow 6)).bound_iff.mp ht
  exact hv.bound.mono (by push_cast at hl; linarith)

end Odd
end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddCases with distinct profile names.
The common jet estimate on each of the integral branches at an odd prime.
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e i r : PadicAlgCl p}
    {x y n h k b z g : ℝ}

lemma viaY (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0) :
    JExact (Y/16) (y-n) (y-n-1) ∧ R r*Q r^3 = Y/16*D r^12 := by
  have h16 : JBound (16:PadicAlgCl p) 0 0 := by simpa using JBound.natCast (p:=p) 16
  exact ⟨by simpa using u.ratY.div_loss (integral_unit h16 (sixteen h2)),v.ratioY⟩

lemma off_zero (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r 0) (hD : VExact p (D r) 0) (hQ : VExact p (Q r) b)
    (hn : n = 0) (hb : 0 ≤ b) (he : 3*b ≤ y) : JBound r 0 0 := by
  rcases hb.eq_or_lt with h|h
  · exact x_derivative h2 h3 hz hr le_rfl (by linarith) hD hQ
      (u.integral_root (v.root hD) h2 hn)
      (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
      (l:=0) (by norm_num) (by norm_num) (by linarith [u.x0]) (by linarith)
  have hy : 0 < y := by linarith
  have hP : VExact p (P r) 0 := by simpa [(u.at_y hy).1,hn] using v.vP u hD
  obtain ⟨hw,hy'⟩ := viaY u v h2
  exact y_derivative h2 h3 hz hr le_rfl (by linarith) hD hQ hP hw hy'
    (l:=0) hb (by linarith) (by linarith [u.y3 hy]) (by linarith) (by linarith)

lemma at_three (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0) (h3 : VExact p (3 : PadicAlgCl p) 1)
    (hr : VBound p r 0) (hD : VExact p (D r) 1) (hQ : VExact p (Q r) b)
    (hn : n = 0) (he : 3*b = y+12) : JBound r 0 (-1) := by
  have hr' := radius_full h2 h3 hr hD.bound (hQ.bound.mono (by linarith [u.y0]))
  rcases u.y0.eq_or_lt with h|h
  · exact x_derivative h2 h3 zero_le_one hr' (by norm_num) (by norm_num) hD hQ
      (u.integral_root (v.root hD) h2 hn)
      (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
      (l:=6) (by norm_num) (by norm_num) (by linarith [u.x0]) (by linarith)
  obtain ⟨hw,hy'⟩ := viaY u v h2
  exact y_derivative h2 h3 zero_le_one hr' (by norm_num) (by norm_num) hD hQ
    (v.vP u hD) hw hy' (l:=4) (by linarith) (by norm_num)
    (by linarith [u.y3 h]) (by linarith) (by linarith [(u.at_y h).1])

def loss (n z : ℝ) : ℝ := -(3/4)*z - (if n=11 then 1/12 else 0)

lemma at_pole (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : z = 0 ∨ z = 1)
    (hr : VBound p r 0) (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hn : 0 < n) (hh : 12*h = n+9*z) (hb : b = 3*z) :
    JBound r 0 (loss n z) := by
  have hz₀ : 0 ≤ z := by rcases hz with h|h <;> linarith
  have hn' := u.high hn
  have hx := (u.at_n hn).1
  have hr' : VBound p r (z/2) := by
    rcases hz with hz|hz
    · simpa [hz] using hr
    rw [hz] at h3 ⊢
    exact radius_half h2 h3 hr (hD.bound.mono (by linarith))
  have hs := u.square_root (v.root hD) h2
    (f:=(x-n)/2-1) (by unfold toll; split <;> linarith)
  refine x_derivative h2 h3 hz₀ hr' (by linarith) (by linarith) hD hQ hs
    (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
    (l:=2*b+loss n z-h) ?_ ?_ ?_ (by linarith)
  · unfold loss
    split <;> linarith
  · unfold loss
    rcases u.sn with h|h|h <;> split <;> first | contradiction | linarith
  unfold loss
  split <;> linarith

end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Ratio with distinct profile names.
An intermediate coordinate of degree three, and its differential.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {K : Type*} [Field K] {Y a e : K}

def W (a : K) := 4*a^3/A a

lemma W_A (ha : A a ≠ 0) : W a * A a = 4*a^3 := div_mul_cancel₀ _ ha

lemma W_B (ha : A a ≠ 0) : (W a - 27) * A a = B a := by
  rw [sub_mul,W_A ha,B]

lemma Point.quartic (v : Point Y a e) (ha : A a ≠ 0) :
    256*(W a - 27)^3 = Y*W a^4 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 ha)
  calc
    _ = 256*(A a*((W a-27)*A a)^3) := by ring
    _ = _ := by rw [W_B ha,v.rel,mul_assoc Y,← mul_pow,W_A ha]; ring

end

variable {p : ℕ} [Fact p.Prime] {Y a e t : PadicAlgCl p} {x y n h k b d f r w m l : ℝ}

lemma vW (h2 : VExact p (2 : PadicAlgCl p) w) (ha : VExact p a h)
    (hA : VExact p (A a) k) : VExact p (W a) (2*w+3*h-k) := by
  simpa [W] using ((v4 h2).mul (ha.pow 3)).div hA

lemma vW27 (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    VExact p (W a-27) (b-k) := by
  have h := hB.div hA
  rwa [← W_B hA.ne,mul_div_cancel_right₀ _ hA.ne] at h

lemma j4 (h2 : VExact p (2 : PadicAlgCl p) w) : JExact (4 : PadicAlgCl p) (2*w) (2*w-1) :=
  exactJet ((JExact.two_of h2).pow_loss 2) (by norm_num) (by norm_num) (by norm_num)

lemma j256 (h2 : VExact p (2 : PadicAlgCl p) w) :
    JExact (256 : PadicAlgCl p) (8*w) (8*w-1) :=
  exactJet ((JExact.two_of h2).pow_loss 8) (by norm_num) (by norm_num) (by norm_num)

lemma through_quartic {u : ℝ} (h2 : VExact p (2 : PadicAlgCl p) w)
    (hY : JExact Y m (m-1)) (ht : VExact p t d) (hf : VExact p (t-27) f)
    (he : 256*(t-27)^3 = Y*t^4) (hu : VExact p (t-108) u)
    (hl : l ≤ f-1) (hr : l ≤ min d 0) : JExact t d (l + d - u) := by
  have hv := j256 h2
  have hm : 8*w+3*f = m+4*d := by
    have h := hv.val.mul (hf.pow 3)
    rw [he] at h
    simpa using h.unique (hY.val.mul (ht.pow 4))
  refine ⟨ht,fun j => ?_⟩
  have h27 : j.Proxy (27:PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 27
  have hj := (j.proxy (ht.bound.mono (min_le_left d 0))).sub (h27.mono (min_le_right d 0))
  have h₁ := solve_power hv.val.bound hf.bound (hv.der j) hj.err (numer (p:=p) 3)
    (l:=8*w+2*f+l) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; exact le_min_iff.mp hr)
  have h₂ := solve_power hY.val.bound ht.bound (hY.der j) (j.proxy ht.bound).err (numer (p:=p) 4)
    (l:=8*w+2*f+l) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [he] at h₁
  have hb := (h₁.sub h₂).mul ht.coe.bound
  have hx := ((hv.val.mul (hf.pow 2)).mul hu).coe
  refine cancel hx (hb.congr ?_) (by push_cast; linarith)
  have hc := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) he
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_pow,map_ofNat] at hc ⊢
  norm_num
  linear_combination 4*j.D t * hc
lemma jet_quartic (h2 : VExact p (2 : PadicAlgCl p) w)
    (hY : JExact Y m (m-1)) (ht : VExact p t d) (hf : VExact p (t-27) f)
    (he : 256*(t-27)^3 = Y*t^4) (hd : d < 2*w)
    (hl : l ≤ f-1) (hr : l ≤ min d 0) : JExact t d l := by
  have hu : VExact p (t-108) d := by
    have he' : VBound p (108:PadicAlgCl p) (2*w) := by
      convert (v4 h2).bound.mul (numer (p:=p) 27) using 1 <;> norm_num
    exact ht.sub_of_lt he' hd
  simpa using through_quartic h2 hY ht hf he hu hl hr

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.RatioPull with distinct profile names.
Pulling back through the cubic, with the two different derivative
estimates for A used on opposite sides of the unit circle.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p} {x y n h k b d f r w m l z u : ℝ}

lemma A_proxy (j : Jet p) (ha : VBound p a u) (hu : u ≤ 0) :
    j.Proxy (A a) (↑(2*(a-1) : PadicAlgCl p)*j.D a) (2*u) := by
  have hc : j.Proxy (2 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 2
  have hp := (j.proxy ha).pow 2
  push_cast at hp
  have hq := (hp.sub ((hc.mul (j.proxy ha)).mono (by linarith))).add (hc.mono (by linarith))
  unfold A
  convert hq using 1
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_one,map_ofNat]
  norm_num
  ring

lemma pull_ratio (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hL : VExact p (L a) z)
    (hj : JExact (W a) d (d-r))
    (hu : u ≤ 0) (hu' : u ≤ h) (h₀ : z-m ≤ 2*u)
    (h₁ : z-m ≤ k-r) (h₂ : z-m ≤ k-1) :
    JExact a h (h-m) := by
  have hd := hj.val.unique (vW h2 ha hA)
  refine ⟨ha,fun j => ?_⟩
  have hl := solve_power (j4 h2).val.bound ha.bound ((j4 h2).der j)
    (j.proxy ha.bound).err (numer (p:=p) 3) (l:=d+z-m)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hr := ((j.proxy hj.val.bound).mul (A_proxy j (ha.bound.mono hu') hu)).err.mono
    (show d+z-m ≤ d+2*u by linarith)
  have hr' := (hA.coe.bound.mul (hj.der j)).mono (show d+z-m ≤ k+(d-r) by linarith)
  rw [← W_A hA.ne] at hl
  have hb := ((hr.add hr').sub hl).mul ha.coe.bound
  have hx := (hj.val.mul hL).coe
  refine cancel hx (hb.congr ?_) (by linarith)
  have hc := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (W_A hA.ne)
  simp only [L,A,PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat] at hc ⊢
  norm_num
  linear_combination 3*j.D a * hc

lemma pull_A (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hL : VExact p (L a) z)
    (hj : JExact (W a) d (d-r)) (hh : 0 ≤ h)
    (h₀ : z ≤ m) (h₁ : z ≤ k) (hl : 1 ≤ m) (hr : r ≤ m) :
    JExact (A a) k (k-m) := by
  have ht := pull_ratio h2 ha hA hL hj (m:=m) le_rfl hh (by linarith) (by linarith) (by linarith)
  have he := (j4 h2).mono (show 2*w-m ≤ 2*w-1 by linarith)
  have hv := hj.mono (show d-m ≤ d-r by linarith)
  have hh' := (he.mul_loss (ht.pow_loss 3)).div_loss hv
  rw [← W_A hA.ne,mul_div_cancel_left₀ _ hv.val.ne] at hh'
  have he' := hh'.val.unique hA
  rwa [he'] at hh'

lemma pull_small (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (ha : VExact p a h) (hh : h < 0) (hA : VExact p (A a) (2*h))
    (hj : JExact (W a) d (d-r)) (hr : w ≤ r) (hl : 1 ≤ r) :
    JExact (A a) (2*h) (2*h-(r-w)) := by
  have hL : VExact p (L a) (2*h) := by
    have h6 : VBound p (6 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
    have hx : VExact p (a^2) (2*h) := by simpa using ha.pow 2
    exact (hx.sub_of_lt ((v4 h2).mul ha).bound (by linarith)).add_of_lt h6 (by linarith)
  have he := pull_ratio h2 ha hA hL hj hh.le le_rfl (m:=r) (by linarith)
    (by linarith) (by linarith)
  refine ⟨hA,fun j => ?_⟩
  have ht := (h2.mul (ha.sub_of_lt VExact.one.bound hh)).coe.bound
  exact ((A_proxy j ha.bound hh.le).der_iff (by linarith)).mpr
    ((ht.mul (he.der j)).mono (by linarith))

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.MarkJet with distinct profile names.
Local parameters at the four marked directions. In the exterior
case the parameter is t or the reciprocal of t.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {p : ℕ} [Fact p.Prime] {t i a b e : PadicAlgCl p} {w c d k m l : ℝ}

lemma reciprocal_equation (ht : t ≠ 0) (he : t^2-1=b*t) :
    t⁻¹^2-1=(-b)*t⁻¹ := by
  field_simp
  linear_combination -he

lemma positive_mark (ht : VExact p t d) (hb : VExact p b m) (he : t^2-1=b*t)
    (hd : 0 < d) : m+d=0 := by
  have h := hb.mul ht
  rw [← he,sub_eq_add_neg,add_comm] at h
  exact h.unique (VExact.one.neg.add_of_lt (ht.pow 2).bound (by push_cast; linarith))

lemma unit_mark (ht : t ≠ 0) (hb : VExact p b m) (he : t^2-1=b*t)
    (hm : 0 ≤ m) : VExact p t 0 := by
  have hv := val ht
  rcases lt_trichotomy (padVal t) 0 with h|h|h
  · have he' := reciprocal_equation ht he
    linarith [positive_mark hv.inv hb.neg he' (by linarith)]
  · rwa [h] at hv
  linarith [positive_mark hv hb he h]

lemma solve_short (ht : VExact p t d) (hb : JExact b (-c) (-c-l))
    (he : t^2-1=b*t) (hd : 0 ≤ d) (hc : 0 < c) (hl : 0 ≤ l) :
    JExact t c (c-l) := by
  have ht' : VExact p t c := by
    have hu := (ht.bound.mono hd).pow 2
    simp only [mul_zero] at hu
    have hq := (hu.sub VExact.one.bound)
    rw [he] at hq
    have he' := (hb.val.mul ht).bound_iff.mp hq
    have eq := positive_mark ht hb.val he (by linarith)
    rwa [show c=d by linarith]
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  have hv := hb.val.sub_of_lt (h2.mul ht'.bound) (by linarith)
  refine ⟨ht',fun j => ?_⟩
  have h₁ := ((j.proxy (ht'.bound.mono hc.le)).pow 2)
  simp only [mul_zero] at h₁
  have h₂ := ((h₁.sub Jet.Proxy.one).err).mono (show -l ≤ 0 by linarith)
  have h₃ := ((j.proxy hb.val.bound).mul (j.proxy ht'.bound)).err.mono
    (show -l ≤ -c+c by linarith)
  have h₄ := (ht'.coe.bound.mul (hb.der j)).mono (show -l ≤ c+(-c-l) by linarith)
  rw [he] at h₂
  refine cancel hv.coe (((h₂.sub h₃).sub h₄).congr ?_) (by linarith)
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_ofNat]
  norm_num
  ring

lemma j_coefficient (h2 : VExact p (2 : PadicAlgCl p) w)
    (hi : i^2 = -1) (hA : JExact (A a) k (k-l)) (hl : 1 ≤ l) :
    JExact (2*i*A a) (w+k) (w+k-l) := by
  have hu := (i_jet hi h2).mono (show 0-l ≤ -w by linarith [h2.two_le])
  have hh := (JExact.two_of h2).mono (show w-l ≤ w-1 by linarith)
  simpa using (hh.mul_loss hu).mul_loss hA

end

variable {p : Nat.Primes} {t b : PadicAlgCl p.val} {c l : ℝ}

lemma short_chart (ht : t ≠ 0) (hb : JExact b (-c) (-c-l))
    (he : t^2-1=b*t) (hc : 0 < c) (hl : 0 ≤ l) :
    Chart t 0 c (c-l) ∧ |padVal t| = c := by
  have hv := val ht
  rcases le_total 0 (padVal t) with h|h
  · have hj := solve_short hv hb he h hc hl
    exact ⟨Chart.direct hj.bound,by rw [abs_of_nonneg h]; exact hj.val.log_eq⟩
  have hj := solve_short hv.inv hb.neg (reciprocal_equation ht he) (by linarith) hc hl
  exact ⟨Chart.inverse ht hj.bound,by rw [abs_of_nonpos h]; exact hv.inv.unique hj.val⟩

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddScore with distinct profile names.
The contribution of the integral and exterior coordinates at odd primes.
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

def score (h k n : ℝ) :=
  0.18061*k - 0.09266*min 0 h - 3/7*(h-min 0 h) + 3/7*(n/12-(if n=11 then 1/12 else 0))

variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z d : ℝ}

lemma exterior (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a h) (hh : h < 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hA' := vA_small h2 le_rfl ha (by linarith)
  have hk := hA.unique hA'
  have hB := vB_left h2 h3 ha hA' (by linarith)
  have he := equation u v ha hA' hB
  have hy : 0 < y := by linarith [u.n0]
  have hn := (u.at_y hy).2
  have hw := vW h2 ha hA'
  have hj := jet_quartic h2 u.ratY hw (vW27 hA' hB) (v.quartic hA'.ne) (by linarith)
    (l:=2*0+3*h-2*h-1) (by linarith) (by rw [le_min_iff]; constructor <;> linarith)
  have hj' : JExact (A a) (2*h) (2*h-1) := by
    simpa using pull_small h2 le_rfl ha hh hA' hj zero_le_one le_rfl
  have hc : JExact (2*i*A a) (-(-2*h)) (-(-2*h)-1) :=
    exactJet (j_coefficient h2 hi hj' le_rfl) rfl (by ring) (by ring)
  obtain ⟨hh',hv⟩ := short_chart (p:=p) (mark_ne hi v.aux) hc
    (mark_relation hi v.aux) (by linarith) zero_le_one
  have ht := hh'.short (by linarith) (by linarith [u.y3 hy])
  rw [Net,hv,score,min_eq_right hh.le,hn,ite_eq_right (by norm_num : (0:ℝ) ≠ 11)]
  exact ht.mono (by linarith)

lemma from_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 d) (hd : d ≤ 0) : Net p (mark i a e) (3/7*d) := by
  have h := Chart.direct (p:=p) (v.jet_mark hi h2 hj hd)
  exact (h.loss le_rfl hd).net (v.unit_mark hi h2 hs)

lemma long_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 0) (hA : JExact (A a) k (k-1)) (hk : 3 ≤ k) :
    Net p (mark i a e) (k*0.18061) := by
  have hv := v.unit_mark hi h2 hs
  have h₁ := integral_unit (v.jet_mark hi h2 hj le_rfl) hv
  have h₂ := (j_coefficient h2 hi hA le_rfl).mul_loss h₁
  rw [← mark_relation hi v.aux,zero_add,add_zero] at h₂
  have hh : Chart (p:=p) (mark i a e) (log 2/2) (k-0) (k-0-1) := by
    rcases h₂.peel_sq_one h2 (by linarith) (by linarith) with h|h
    · exact Chart.right h.1.bound
    exact Chart.left h.1.bound
  rw [sub_zero] at hh
  exact (hh.long (by linarith) (by linarith)).net hv

lemma centre (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score 0 k n) := by
  have hB := val (v.toPoint.ne u.cube.val.ne).2
  have he := equation u v.toPoint ha hA hB
  have hk := hA.bound_iff.mp (vA_int ha.bound)
  have hb := hB.bound_iff.mp (vB_int ha.bound)
  have hn : n=0 := by
    rcases u.n0.eq_or_lt with h|h
    · exact h.symm
    linarith [(u.at_n h).2]
  have hs := v.s_unit h2 ha.bound
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hQ := v.vQ hs h2 hB
  have hj := off_zero u v h2 h3 hz hr hD hQ hn hb (by linarith)
  have hp : score 0 k n = k*0.18061 := by rw [hn,score]; norm_num; ring
  rw [hp]
  rcases hk.eq_or_lt with h|h
  · exact (from_lane (p:=p) v hi h2 hs hj le_rfl).mono (by linarith)
  have hq := v.vQ hs h2 (vB_left h2 h3 ha hA (by linarith))
  have hh := hQ.unique hq
  norm_num at hq
  have he' : k=y-n := by linarith
  rw [he']
  exact long_lane v hi h2 hs hj (v.jet_A h2 hs hj hq hD u)
    (by linarith [u.y3 (by linarith)])

end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddPositive with distinct profile names.
Classification of roots reducing to zero. In residue characteristic
three the intermediate radius has a separate contribution.
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z : ℝ}

lemma classify (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1)
    (ha : VExact p.val a h) (hh : 0 < h)
    (hB : VExact p.val (B a) b) :
    (z=1 ∧ h=1 ∧ n=0 ∧ 3*b=y+12) ∨ (0<n ∧ 12*h=n+9*z ∧ b=3*z) := by
  have hA := vA_large h2 ha (by linarith) hh
  have he := equation u v ha hA hB
  rcases lt_trichotomy h z with h'|h'|h'
  · have hb := hB.unique (vB_left h2 h3 ha hA (by linarith))
    have hn : 0 < n := by linarith [u.y0]
    have hz' : z≤1 := by rcases hz with g|g <;> linarith
    linarith [u.high hn,(u.at_n hn).2]
  · have he' : z=1 := hz.resolve_left (by linarith)
    have hb := vB_lower h2 h3 ha hA hB
    rw [min_eq_right (by linarith)] at hb
    have hn : n=0 := by
      rcases u.n0.eq_or_lt with h|h
      · exact h.symm
      linarith [u.high h,(u.at_n h).2]
    exact .inl ⟨he',by linarith,hn,by linarith⟩
  have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
  have hn : 0 < n := by linarith [u.y0]
  exact .inr ⟨hn,by linarith [(u.at_n hn).2],by linarith⟩

lemma positive (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1)
    (ha : VExact p.val a h) (hh : 0 < h) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hk := hA.unique (vA_large h2 ha (by linarith) hh)
  have hs := v.s_unit h2 (ha.bound.mono hh.le)
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hb := val (v.toPoint.ne u.cube.val.ne).2
  have hQ := v.vQ hs h2 hb
  rw [score,min_eq_left hh.le,hk]
  rcases classify (p:=p) u v.toPoint h2 h3 hz ha hh hb with
    ⟨rfl,rfl,rfl,hb'⟩|⟨hn,he,hb'⟩
  · have hj := at_three u v h2 h3 hr hD hQ rfl hb'
    exact (from_lane (p:=p) v hi h2 hs hj (by norm_num)).mono (by norm_num)
  have hj := at_pole u v h2 h3 hz hr hD hQ hn he hb'
  have hl : loss n z ≤ 0 := by unfold loss; rcases hz with h|h <;> split <;> linarith
  exact (from_lane (p:=p) v hi h2 hs hj hl).mono (by unfold loss; linarith)

lemma at_point (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Net p (mark i a e) (score (padVal a) (padVal (A a)) n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hz' : 0 ≤ z := by rcases hz with h|h <;> linarith
  rcases lt_trichotomy (padVal a) 0 with h|h|h
  · exact exterior u v hi h2 h3 hz' ha h hA
  · rw [h] at ha ⊢
    exact centre u (lane v) hi h2 h3 hz' ha hA
  exact positive u (lane v) hi h2 h3 hz ha h hA

end LargeProfile.Odd
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.OddTotal with distinct profile names.
Summing the local estimates over the twelve roots with multiplicities.
-/
noncomputable section
namespace LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset
variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n z : ℝ}
    {a e : Index → PadicAlgCl p.val}

lemma negative_sum (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    ∑ j, min 0 (padVal (a j)) = -y := by
  rcases u.y0.eq_or_lt with hy|hy
  · have hh (j) : 0 ≤ padVal (a j) := by
      by_contra! h
      have ha := val (f.pt j).nz
      have hA := vA_small h2 le_rfl ha (by linarith)
      have hz' : 0 ≤ z := by rcases hz with h|h <;> linarith
      have hB := vB_left h2 h3 ha hA (by linarith)
      linarith [equation u (f.pt j) ha hA hB,u.n0]
    simp only [fun j => min_eq_left (hh j),sum_const_zero,← hy,neg_zero]
  rcases hz with hz|hz
  · have hn := (u.at_y hy).2
    have hh (j) : padVal (a j) ≤ 0 := by
      by_contra! h
      have ha := val (f.pt j).nz
      have hB := val ((f.pt j).ne u.cube.val.ne).2
      rcases classify (p:=p) u (f.pt j) h2 h3 (.inl hz) ha h hB with v|v
      · linarith [v.1]
      linarith [v.1]
    simp only [fun j => min_eq_right (hh j),prod_constant u f h2 h3]
    linarith
  exact neg_product u f hy h2 h3 (.inr ⟨rfl,hz⟩)

lemma total (u : Entry Y x y n) (f : Family Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.09266*y - 27/7*z - (if n=11 then 3/7 else 0)) := by
  refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))) n,
    fun j => at_point u (f.pt j) hi h2 h3 hz,?_⟩
  have hs := negative_sum (p:=p) u f h2 h3 hz
  simp only [score,sum_add_distrib,sum_sub_distrib,← mul_sum,prod_A u f h2,
    prod_constant u f h2 h3,hs,sum_const,card_univ,Fintype.card_fin,Index,nsmul_eq_mul]
  norm_num
  split <;> linarith

end LargeProfile.Odd
end
