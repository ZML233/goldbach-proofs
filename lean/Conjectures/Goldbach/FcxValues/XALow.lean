import Conjectures.Goldbach.FcxValues.XAProfile
import Conjectures.Goldbach.FcxValues.ShortArithmetic

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XALow.
-/

/-
SPDX-License-Identifier: Apache-2.0
An eight point fibre for the hexagonal comparison. Multiplicities are retained.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal.Cyclic
open Finset

abbrev Index := Fin 8

variable {K : Type*} [Field K]
def A (v : K) := v-2
def B (v : K) := 2*v-1
def C (v : K) := 4*v*(A v*B v)^3
def D (v : K) := (v-1)*(v+1)^3
def P (v : K) := v^4-14*v^3+24*v^2-14*v+1

lemma pythagoras (v : K) : P v ^ 2 + C v = D v ^ 2 := by
  unfold P C A B D
  ring

structure Point (Y v : K) : Prop where
  rel : C v = Y*D v^2
  nz : v ≠ 0

variable {v Y : K}

lemma Point.square (h : Point Y v) : P v ^ 2 = (1-Y)*D v ^ 2 := by
  linear_combination pythagoras v - h.rel

lemma Point.inv (h : Point Y v) : Point Y v⁻¹ := by
  refine ⟨?_,inv_ne_zero h.nz⟩
  have h₁ : C v⁻¹*v^8 = C v := by
    unfold C A B
    field_simp [h.nz]
    ring
  have h₂ : D v⁻¹*v^4 = -D v := by
    unfold D
    field_simp [h.nz]
    ring
  apply mul_right_cancel₀ (pow_ne_zero 8 h.nz)
  rw [h₁,h.rel,mul_assoc,show v^8=(v^4)^2 by ring,← mul_pow,h₂,neg_sq]

structure Family (Y : K) (a : Index → K) : Prop where
  pt : ∀ j, Point Y (a j)
  constant : ∏ j, a j = 1
  plus : Y * ∏ j, (1-a j) = 4
  minus : Y * ∏ j, (-1-a j) = 4*3^6

variable {F : Type*} [Field F]

lemma Point.map (σ : K →+* F) (h : Point Y v) : Point (σ Y) (σ v) := by
  refine ⟨?_,(map_ne_zero σ).mpr h.nz⟩
  simpa [C,A,B,D,map_ofNat] using congrArg σ h.rel

lemma Family.map {a : Index → K} (σ : K →+* F) (h : Family Y a) :
    Family (σ Y) (fun j => σ (a j)) := by
  refine ⟨fun j => (h.pt j).map σ,?_,?_,?_⟩
  · simpa using congrArg σ h.constant
  · simpa [map_ofNat] using congrArg σ h.plus
  simpa [map_ofNat] using congrArg σ h.minus

private lemma enumerate (m : Multiset K) {n : ℕ} (hc : m.card = n) :
    ∃ a : Fin n → K, ∀ z, ∏ j, (z-a j) = (m.map (z-·)).prod := by
  classical
  have he : m.toList.length = n := by simp [hc]
  subst n
  refine ⟨fun j => m.toList.get (Fin.cast he.symm j),?_⟩
  intro z
  rw [← Fin.prod_ofFn]
  have h (l : List K) {n : ℕ} (h : l.length = n) :
      List.ofFn (fun j => z-l.get (Fin.cast h.symm j)) = l.map (z-·) := by
    subst n
    simp
  rw [h _ he]
  simp [← Multiset.prod_coe,← Multiset.map_coe]


open Polynomial in
private lemma choose_a [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) :
    ∃ a : Index → K, ∀ z, Y * ∏ j, (z-a j) = Y*D z^2 - Fourfold.C z := by
  let Q : K[X] := 2*X^3 - 2*X - 1
  let G : K[X] := Polynomial.C Y⁻¹ * 4*X*((X-2)*(2*X-1))^3 - Q*(2*X^4+Q)
  have hG : G.natDegree ≤ 7 := by
    unfold G Q
    compute_degree!
  let f : K[X] := X^8 - G
  have hf : f.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show G.natDegree < 8 by omega)))
  have hd : f.natDegree = 8 := by
    rw [show f = X^8 - G from rfl,natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hs := IsAlgClosed.splits f
  obtain ⟨a,ha⟩ := enumerate f.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨a,fun z => ?_⟩
  rw [ha,← hs.eval_eq_prod_roots_of_monic hf]
  simp [f,G,Q,Fourfold.C,A,B,D]
  field_simp
  ring

lemma family [CharZero K] [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) :
    ∃ a : Index → K, Family Y a ∧ ∀ z, Y * ∏ j, (z-a j) = Y*D z^2 - C z := by
  obtain ⟨a,ha⟩ := choose_a Y hy
  refine ⟨a,⟨?_,?_,?_,?_⟩,ha⟩
  · intro j
    have h := ha (a j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),mul_zero] at h
    exact ⟨(sub_eq_zero.mp h.symm).symm,fun hn => by norm_num [hn,A,B,C,D] at h; exact hy h.symm⟩
  · have h := ha 0
    norm_num [Finset.prod_neg,Index,A,B,C,D] at h
    exact mul_left_cancel₀ hy (by simpa using h)
  · have h := ha 1
    norm_num [A,B,C,D] at h
    exact h
  have h := ha (-1)
  norm_num [A,B,C,D] at h ⊢
  exact h

variable [CharZero K]
lemma Point.short (h : Point Y v) : v-1 ≠ 0 := by
  intro he
  have hh := h.rel
  rw [sub_eq_zero.mp he] at hh
  norm_num [C,D,A,B] at hh

lemma Point.long (h : Point Y v) : v+1 ≠ 0 := by
  intro he
  have hh := h.rel
  rw [eq_neg_of_add_eq_zero_left he] at hh
  norm_num [C,D,A,B] at hh

lemma Point.den (h : Point Y v) : D v ≠ 0 :=
  mul_ne_zero h.short (pow_ne_zero _ h.long)

lemma Point.ne (h : Point Y v) (hy : Y ≠ 0) : A v ≠ 0 ∧ B v ≠ 0 := by
  have hn : C v ≠ 0 := h.rel.symm ▸ mul_ne_zero hy (pow_ne_zero _ h.den)
  exact ⟨fun he => hn (by simp [C,he]),fun he => hn (by simp [C,he])⟩

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Recover the quadratic field from the slope of any of the twenty-four directions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal.Cyclic
open Quadratic

variable {K : Type*} [Field K] [CharZero K] {w v t Y s r ρ : K}

private lemma ratio_eq (hw : w^2+w+1 = 0) (he : w-s=t*(w^2-s))
    (ht : t^3=v) (hl : v+1 ≠ 0) :
    (v-1)/(v+1) = (w-w^2)*ratioXA s := by
  have hρ : (w-w^2)^2 = -3 := by linear_combination (w^2-3*w+3)*hw
  have hb : w^2-s ≠ 0 := by
    intro hb
    rw [hb,mul_zero] at he
    rw [show w-w^2=0 by linear_combination he-hb] at hρ
    norm_num at hρ
  have h₁ : (w-s)^3 = 1-3*w^2*s+3*w*s^2-s^3 := by linear_combination (w-1)*hw
  have h₂ : (w^2-s)^3 = 1-3*w*s+3*w^2*s^2-s^3 := by
    linear_combination (w-1)*(w^3+1-3*w*s)*hw
  have ha : (w-s)^3=v*(w^2-s)^3 := by rw [he,mul_pow,ht]
  have h₃ : (v+1)*(w^2-s)^3=2+3*s-3*s^2-2*s^3 := by
    linear_combination h₁+h₂-ha+3*s*(s-1)*hw
  have h₄ : (v-1)*(w^2-s)^3=(w-w^2)*(3*s*(1+s)) := by
    linear_combination h₁-h₂-ha
  rw [ratioXA,← h₃,← mul_div_assoc,← h₄]
  field_simp

private lemma code_eq (hρ : ρ^2 = -3) (he : (v-1)/(v+1)=ρ*r)
    (hs : v-1 ≠ 0) (hl : v+1 ≠ 0) :
    (243*r^4+54*r^2-1)/(8*r)=ρ*(P v/D v) := by
  have hr : r ≠ 0 := by
    intro h
    have h₀ := div_ne_zero hs hl
    exact h₀ (by rw [he,h,mul_zero])
  have hh : 243*r^4+54*r^2-1 = 27*((v-1)/(v+1))^4-18*((v-1)/(v+1))^2-1 := by
    rw [he,mul_pow,mul_pow,show ρ^4=(ρ^2)^2 by ring,hρ]
    ring
  rw [div_eq_iff (by exact mul_ne_zero (by norm_num) hr),hh]
  rw [show ρ*(P v/D v)*(8*r) = P v/D v*8*(ρ*r) by ring,← he]
  unfold D P
  field_simp
  ring

lemma Point.direction (h : Point Y v) (hw : Shape.hex.Root w) (ht : t^3=v)
    {d : ℚ} (hd : ¬ IsSquare d) (he : -3*(1-Y) = d) :
    Nonrational w t ∧ FoundXA (slope w t) := by
  change w^2+((1:ℕ):K)*w+1=0 at hw
  rw [Nat.cast_one,one_mul] at hw
  have hρ : (w-w^2)^2 = -3 := by linear_combination (w^2-3*w+3)*hw
  have ht' : 1-t ≠ 0 := by
    intro hg
    have hv : v = 1 := by rw [← ht,← sub_eq_zero.mp hg,one_pow]
    exact h.short (sub_eq_zero.mpr hv)
  have ht₁ : w-slope w t=t*(w^2-slope w t) := by
    unfold Quadratic.slope
    linear_combination -(div_mul_cancel₀ (w-w^2*t) ht')
  have hc : codeXA (slope w t) = (w-w^2)*(P v/D v) :=
    code_eq hρ (ratio_eq hw ht₁ ht h.long) h.short h.long
  have hc' : codeXA (slope w t)^2=d := by
    rw [hc,mul_pow,hρ,div_pow,h.square,mul_div_cancel_right₀ _ (pow_ne_zero _ h.den),he]
  refine ⟨⟨ht',fun q hq => hd ⟨codeXA q,?_⟩⟩,d,hd,hc'⟩
  apply Rat.cast_injective (α := K)
  have hq' : slope w t=q := (div_eq_iff ht').mpr hq
  rw [Rat.cast_mul,← sq,← hc',hq',← Rat.coe_castHom,codeXA_map]

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
The trace of the reciprocal coordinate locates the roots relative to the two poles.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Finset


variable {K : Type*} [Field K] {Y : K} {a : Index → K}

def coord (v : K) := v+v⁻¹+2

lemma Point.coord_eq {v : K} (h : Point Y v) :
    Y * (coord v)^3 * (coord v-4) = 4*(2*coord v-9)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 h.nz)
  have e₁ : coord v * v = (v+1)^2 := by unfold coord; field_simp [h.nz]; ring
  have e₂ : (coord v-4)*v = (v-1)^2 := by linear_combination e₁
  have e₃ : (2*coord v-9)*v = A v * B v := by unfold A B; linear_combination 2*e₁
  rw [show Y*coord v^3*(coord v-4)*v^4=Y*(coord v*v)^3*((coord v-4)*v) by ring,
      show 4*(2*coord v-9)^3*v^4=4*v*((2*coord v-9)*v)^3 by ring,e₁,e₂,e₃]
  rw [← C,h.rel,D]
  ring

lemma reciprocal (f : Family Y a) (ha : ∀ z, Y * ∏ j, (z-a j) = Y*D z^2 - C z) :
    ∀ z, Y * ∏ j, (z-(a j)⁻¹) = Y*D z^2 - C z := by
  intro z
  by_cases hz : z=0
  · norm_num [hz,D,C,prod_neg,Index,prod_inv_distrib,f.constant]
  have h₁ : C z⁻¹*z^8 = C z := by unfold C A B; field_simp; ring
  have h₂ : D z⁻¹*z^4 = -D z := by unfold D; field_simp; ring
  have he (j) : z-(a j)⁻¹ = -(z⁻¹-a j)*z*(a j)⁻¹ := by
    field_simp [(f.pt j).nz]
    ring
  simp_rw [he]
  rw [prod_mul_distrib,prod_mul_distrib,prod_neg,prod_const,prod_inv_distrib,f.constant]
  norm_num [Index]
  rw [← mul_assoc,ha,sub_mul,h₁,mul_assoc,show z^8=(z^4)^2 by ring,← mul_pow,h₂,neg_sq]

open Polynomial in
lemma root_sum [CharZero K] (hy : Y ≠ 0)
    (ha : ∀ z, Y * ∏ j, (z-a j) = Y*D z^2 - Fourfold.C z) :
    ∑ j, a j = 32/Y-4 := by
  let G : K[X] := Polynomial.C (4+240/Y)*(X^6+X^2) +
    Polynomial.C (-4-696/Y)*(X^5+X^3) + Polynomial.C (-10+980/Y)*X^4 +
    Polynomial.C (4-32/Y)*X + 1
  have hG : G.natDegree ≤ 6 := by unfold G; compute_degree!
  have he : (∏ j, (X-Polynomial.C (a j))) =
      X^8+Polynomial.C (4-32/Y)*X^7+G := by
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_prod]
    simp [G]
    apply mul_left_cancel₀ hy
    rw [ha]
    unfold D Fourfold.C A B
    field_simp
    ring
  have hh := prod_X_sub_C_coeff_card_pred univ a (by simp [Index])
  rw [he,show (univ : Finset Index).card - 1 = 7 by simp [Index],coeff_add,
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 7 by omega),coeff_add,
    coeff_C_mul,coeff_X_pow,coeff_X_pow] at hh
  norm_num at hh
  linear_combination hh

lemma trace [CharZero K] (f : Family Y a) (hy : Y ≠ 0)
    (ha : ∀ z, Y * ∏ j, (z-a j) = Y*D z^2 - C z) :
    ∑ j, coord (a j) = 8 + 64/Y := by
  unfold coord
  rw [sum_add_distrib,sum_add_distrib,root_sum hy ha,root_sum hy (a:=fun j => (a j)⁻¹)
    (reciprocal f ha)]
  norm_num [Index]
  ring

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Logarithmic excess of the archimedean norm and a bound by the distances to both poles.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Finset

open Real
variable {Y v : ℂ} {t r u : ℝ}

def mean (t : ℝ) := (t+t⁻¹)/2

lemma mean_pos (ht : 0 < t) : 0 < mean t := by unfold mean; positivity

lemma mean_ge (ht : 0 < t) : 1 ≤ mean t := by
  unfold mean
  field_simp
  nlinarith [sq_nonneg (t-1)]

lemma mean_le (hr : 0 < r) (ht : r ≤ t) (hu : t ≤ 1) : mean t ≤ mean r := by
  have ht₀ := hr.trans_le ht
  unfold mean
  field_simp
  have h₁ : t*r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (ht.trans hu) ht₀.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₁)]

lemma mean_inv (t : ℝ) : mean t⁻¹ = mean t := by simp [mean,add_comm]

def loss (v : ℂ) := log (mean (‖v‖^(1/3:ℝ)))

lemma loss_cube (he : t^3 = ‖v‖) (ht : 0 < t) : loss v = log (mean t) := by
  rw [loss,← he,show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by simp,Real.pow_rpow_inv_natCast ht.le (by decide)]

lemma loss_inv (v : ℂ) : loss v⁻¹ = loss v := by
  rw [loss,loss,norm_inv,Real.inv_rpow (norm_nonneg _),mean_inv]

lemma term (hv : v ≠ 0) :
    termInfinity v 1 = (loss v + log 2 + log ‖v‖ / 3)/2 := by
  let q := ‖v‖^(1/3:ℝ)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hq : 0 < q := by unfold q; positivity
  have h₁ : ‖v‖^(2/3:ℝ)=q^2 := by
    unfold q
    rw [← rpow_mul_natCast hn.le]
    norm_num
  have h₂ : log ‖v‖/3 = log q := by unfold q; rw [log_rpow hn]; ring
  have hm : q^2+1=mean q*2*q := by unfold mean; field_simp
  rw [termInfinity,h₁,norm_one,one_rpow,hm,h₂,
    log_mul (by have := mean_pos hq; positivity : mean q * 2 ≠ 0) hq.ne',
    log_mul (mean_pos hq).ne' (by norm_num)]
  rfl

lemma apart (hv : v ≠ 0) :
    ‖coord v‖+‖coord v-4‖ = 2*(‖v‖+‖v‖⁻¹) := by
  have hm : coord v*v=(v+1)^2 := by unfold coord; field_simp; ring
  have hn : (coord v-4)*v=(v-1)^2 := by linear_combination hm
  have he : ‖v+1‖^2+‖v-1‖^2=2*(‖v‖^2+1) := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  rw [← norm_pow,← norm_pow,← hm,← hn,norm_mul,norm_mul] at he
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [add_mul,he]
  field_simp

lemma loss_le (hv : v ≠ 0) : 36*loss v ≤ ‖coord v‖+‖coord v-4‖-4 := by
  let t := ‖v‖^(1/3:ℝ)
  have hn := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t^3 = ‖v‖ := by
    rw [show t = ‖v‖^(((3:ℕ):ℝ)⁻¹) by simp [t]]
    exact rpow_inv_natCast_pow hn.le (by decide)
  have he : 4*(mean t)^3-3*mean t = (‖v‖+‖v‖⁻¹)/2 := by
    rw [← ht₁,mean]
    field_simp
    ring
  have h₁ := log_le_sub_one_of_pos (mean_pos ht)
  have h₂ := mul_nonneg (sq_nonneg (mean t-1)) (show 0 ≤ mean t+2 by linarith [mean_ge ht])
  rw [apart hv,loss_cube ht₁ ht]
  linarith only [he,h₁,h₂]

lemma term_sum {a : Index → ℂ} (h : Family Y a) :
    3 * ∑ j, termInfinity (a j) 1 = 12*log 2+3/2*∑ j, loss (a j) := by
  have hn (j) : ‖a j‖ ≠ 0 := norm_ne_zero_iff.mpr (h.pt j).nz
  have he : ∑ j, log ‖a j‖ = 0 := by
    rw [← log_prod (fun j _ => hn j),← norm_prod,h.constant,norm_one,log_one]
  simp_rw [fun j => term (h.pt j).nz]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← sum_div,he]
  norm_num [Index]
  ring

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
A trace count bounds the collective excess when the cube is at least 6200 times the difference.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Finset

open Real
variable {Y v : ℂ} {t r u : ℝ}

lemma bootstrap {Z : ℂ} {c : ℝ} (_hc : 0 ≤ c)
    (he : Y * Z^3 * (Z-4) = 4*(2*Z-9)^3) (hY : 6200 ≤ ‖Y‖)
    (ht : 0 < ‖Z‖) (hm : ‖2*Z-9‖ ≤ c*‖Z‖) :
    6200*‖Z-4‖ ≤ 4*c^3 := by
  have hh := congrArg norm he
  norm_num [norm_mul,norm_pow] at hh
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 3)
    (show (0:ℝ) ≤ 4 by norm_num)
  rw [← hh,mul_pow] at hv
  apply le_of_mul_le_mul_right _ (pow_pos ht 3)
  have h := mul_le_mul_of_nonneg_right hY (mul_nonneg (pow_pos ht 3).le (norm_nonneg (Z-4)))
  linarith only [hv,h]

lemma outside_disk {Z : ℂ} (he : Y * Z^3 * (Z-4) = 4*(2*Z-9)^3)
    (hY : 6200 ≤ ‖Y‖) (ht : 0.6 < ‖Z‖) :
    ‖Z-4‖ ≤ 0.0001 := by
  have h₀ : 0 < ‖Z‖ := by linarith
  have h₁ := norm_sub_le (2*Z) 9
  have h₂ := norm_sub_norm_le (4:ℂ) Z
  rw [norm_sub_rev] at h₂
  have h₃ : ‖2*Z-9‖ ≤ ‖2*(Z-4)‖+‖(1:ℂ)‖ := by
    rw [show 2*Z-9=2*(Z-4)-1 by ring]
    exact norm_sub_le _ _
  norm_num [norm_mul] at h₁ h₂ h₃
  have ha := bootstrap (c:=17) (by norm_num) he hY h₀ (by linarith)
  have hb := bootstrap (c:=13) (by norm_num) he hY h₀ (by linarith)
  have hc := bootstrap (c:=5.5) (by norm_num) he hY h₀ (by linarith)
  have hd := bootstrap (c:=1/3) (by norm_num) he hY h₀ (by linarith)
  linarith

lemma disk_estimate (g : Point Y v) (hY : 6200 ≤ ‖Y‖) :
    let k : ℝ := if 0.6 < ‖coord v‖ then 1 else 0
    4.599*k-0.6 ≤ (coord v).re ∧
    36*loss v+(coord v).re ≤ 0.645+3.356*k := by
  have h := loss_le g.nz
  dsimp only
  split
  next ht =>
    have hr := outside_disk g.coord_eq hY ht
    have hs := norm_sub_norm_le (coord v) 4
    have hp := (abs_le.mp (Complex.abs_re_le_norm (coord v-4)))
    norm_num at hp hs
    constructor <;> linarith
  next ht =>
    have hp := (abs_le.mp (Complex.abs_re_le_norm (coord v))).1
    have hn : ‖coord v-4‖^2 = ‖coord v‖^2 + 16 - 8*(coord v).re := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have hu := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt ht) 2
    constructor
    · linarith
    linarith [sq_nonneg (‖coord v-4‖-4)]

lemma high_loss {a : Index → ℂ} (f : Family Y a)
    (ht : ∑ j, coord (a j) = 8+64/Y) (hY : 6200 ≤ ‖Y‖) :
    3/2 * ∑ j, loss (a j) ≤ 0.162 := by
  have hh := congrArg Complex.re ht
  rw [Complex.re_sum] at hh
  norm_num at hh
  have hn : ‖(64:ℂ)/Y‖ ≤ 0.011 := by
    norm_num [norm_div]
    rw [div_le_iff₀ (by linarith : 0 < ‖Y‖)]
    linarith
  have hp := abs_le.mp ((Complex.abs_re_le_norm (64/Y)).trans hn)
  let s := univ.filter (fun j => 0.6 < ‖coord (a j)‖)
  have hs : ∑ j, (if 0.6 < ‖coord (a j)‖ then (1:ℝ) else 0) = (s.card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [s]
  have h₁ := sum_le_sum (s:=univ) (fun j _ => (disk_estimate (f.pt j) hY).1)
  have h₂ := sum_le_sum (s:=univ) (fun j _ => (disk_estimate (f.pt j) hY).2)
  rw [sum_sub_distrib,← mul_sum,hs] at h₁
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hs] at h₂
  norm_num [Index] at h₁ h₂
  have hs' : (s.card:ℝ) < 3 := by linarith
  have hs'' : (s.card:ℝ) ≤ 2 := by
    have : s.card < 3 := by exact_mod_cast hs'
    exact_mod_cast (show s.card ≤ 2 by omega)
  linarith

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Archimedean estimate in the compact region, using inversion and rational endpoints.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Finset

open Real
variable {Y v : ℂ} {t r u : ℝ}

def upper (u : ℝ) :=
  4*u^3*((u^3+2)*(2*u^3+1))^3/((1-(u^3)^2)*(1-u^3)^2)^2

lemma major (g : Point Y v) (hv : ‖v‖ ≤ u^3)
    (h₀ : 0 < 1-u^3) (h₁ : 0 < 1-(u^3)^2) :
    ‖Y‖ ≤ upper u := by
  have hu : 0 ≤ u^3 := (norm_nonneg _).trans hv
  have ha : ‖A v‖ ≤ u^3+2 := by
    have h := norm_sub_le v 2
    norm_num at h
    unfold A
    linarith
  have hb : ‖B v‖ ≤ 2*u^3+1 := by
    have h := norm_sub_le (2*v) 1
    norm_num [norm_mul] at h
    unfold B
    linarith
  have hs : 1- (u^3)^2 ≤ ‖v^2-1‖ := by
    have h := norm_sub_norm_le 1 (v^2)
    rw [norm_one,norm_pow,norm_sub_rev] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  have hl : 1-u^3 ≤ ‖v+1‖ := by
    have hh := norm_sub_norm_le (-1) v
    rw [norm_neg,norm_one,norm_sub_rev,sub_neg_eq_add] at hh
    linarith
  have hd : (1-(u^3)^2)*(1-u^3)^2 ≤ ‖D v‖ := by
    rw [show D v=(v^2-1)*(v+1)^2 by unfold D; ring,norm_mul,norm_pow]
    exact mul_le_mul hs (pow_le_pow_left₀ h₀.le hl _) (by positivity) (norm_nonneg _)
  have hc := congrArg norm g.rel
  norm_num [C,norm_pow,norm_mul] at hc
  rw [upper,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (norm_nonneg Y)).trans ?_
  rw [← hc]
  gcongr

lemma slab (g : Point Y v) (he : t^3=‖v‖) (ht : t ≤ 1)
    (hl : 0 < r) (hr : r ≤ t) (hu : t ≤ u)
    (h₀ : 0 < 1-u^3) (h₁ : 0 < 1-(u^3)^2)
    (hc : upper u*(mean r)^12 ≤ 9000) : ‖Y‖*(mean t)^12 ≤ 9000 := by
  have hx := major g (show ‖v‖ ≤ u^3 by rw [← he]; gcongr; linarith) h₀ h₁
  have hm := mean_le hl hr ht
  have hp := mean_pos (hl.trans_le hr)
  exact (mul_le_mul hx (pow_le_pow_left₀ hp.le hm _)
    (by positivity) ((norm_nonneg _).trans hx)).trans hc

lemma small_scalar (g : Point Y v) (hy : 1 ≤ ‖Y‖) (hY : ‖Y‖ ≤ 6200)
    (he : t^3=‖v‖) (ht : t ≤ 1) (hp : 0 < t) :
    ‖Y‖*(mean t)^12 ≤ 9000 := by
  have h₀ : 0.27 ≤ t := by
    by_contra! h
    have hh := major g (u:=0.27) (by rw [← he]; gcongr) (by norm_num) (by norm_num)
    exact (not_lt_of_ge (hy.trans hh)) (by norm_num [upper])
  rcases le_total t 0.30 with h|h₁
  · exact slab g he ht (by norm_num) h₀ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.36 with h|h₂
  · exact slab g he ht (by norm_num) h₁ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.45 with h|h₃
  · exact slab g he ht (by norm_num) h₂ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.55 with h|h₄
  · exact slab g he ht (by norm_num) h₃ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.65 with h|h₅
  · exact slab g he ht (by norm_num) h₄ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.70 with h|h₆
  · exact slab g he ht (by norm_num) h₅ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.75 with h|h₇
  · exact slab g he ht (by norm_num) h₆ h (by norm_num) (by norm_num) (by norm_num [upper,mean])
  rcases le_total t 0.78 with h|h₈
  · exact slab g he ht (by norm_num) h₇ h (by norm_num) (by norm_num) (by norm_num [upper,mean])

  have hh := mean_le (by norm_num) h₈ ht
  exact (mul_le_mul hY (pow_le_pow_left₀ (mean_pos hp).le hh 12)
    (by positivity) (by norm_num)).trans (by norm_num [mean])

lemma small_root (g : Point Y v) (hy : 1 ≤ ‖Y‖) (hY : ‖Y‖ ≤ 6200)
    (hv : ‖v‖ ≤ 1) : log ‖Y‖ + 12*loss v ≤ log 9000 := by
  let t := ‖v‖^(1/3:ℝ)
  have hn := norm_pos_iff.mpr g.nz
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t^3 = ‖v‖ := by
    rw [show t = ‖v‖^(((3:ℕ):ℝ)⁻¹) by simp [t]]
    exact rpow_inv_natCast_pow hn.le (by decide)
  have hh := small_scalar g hy hY ht₁ (rpow_le_one (norm_nonneg _) hv (by norm_num)) ht
  have hm := mean_pos ht
  have he : 0 < ‖Y‖ := by linarith
  have hl := log_le_log (by positivity) hh
  rwa [log_mul he.ne' (by positivity),log_pow,Nat.cast_ofNat,
    ← loss_cube ht₁ ht] at hl

lemma low_loss {a : Index → ℂ} (f : Family Y a)
    (hy : 1 ≤ ‖Y‖) (hY : ‖Y‖ ≤ 6200) :
    log ‖Y‖ + 3/2 * ∑ j, loss (a j) ≤ log 9000 := by
  have hh (j : Index) : log ‖Y‖ + 12*loss (a j) ≤ log 9000 := by
    rcases le_total ‖a j‖ 1 with h|h
    · exact small_root (f.pt j) hy hY h
    rw [← loss_inv]
    exact small_root (f.pt j).inv hy hY (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  have he := sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [sum_add_distrib,← mul_sum] at he
  norm_num [Index] at he
  linarith

end OrderTriple.Fourfold
end
