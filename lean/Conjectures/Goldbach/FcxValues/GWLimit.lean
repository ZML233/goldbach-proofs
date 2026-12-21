import Conjectures.Goldbach.FcxValues.GWBand37A
import Conjectures.Goldbach.FcxValues.GWBand37C
import Conjectures.Goldbach.FcxValues.GWCost
import Conjectures.Goldbach.FcxSquareSmall.Solution

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWLimit.
-/

/-
SPDX-License-Identifier: Apache-2.0
Two ranges for the product bound and the estimate at infinity.
-/
noncomputable section
namespace LargeProfile.Extended

structure Table (pos : Bool) : Prop where
  mid : Band pos 12500 15500 46
  high : Band pos 15500 3000000000000000 37

theorem pos_table : Table true :=
  ⟨GWBand46A,Band.join GWBand37A (Band.join GWBand37B GWBand37C)⟩

lemma Table.upper {pos : Bool} (t : Table pos) {x : ℝ} (hx : 15500 ≤ x) :
    Bound (signedReal pos x) 37 := by
  rcases le_total x 3000000000000000 with h|h
  · intro a e i hi f hf
    exact t.high x (by simpa using hx) (by simpa using h) hi f hf
  intro a e i hi f hf
  have hn : far (signedReal pos x) := by
    rw [far,signed_norm pos (by linarith)]
    exact h
  exact far_bound hn hi f hf

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the two height inequalities, retaining the savings at two
when the high power is even.
-/
noncomputable section
namespace LargeProfile.Bounds
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def Window (k : ℕ) (L H : ℝ) : Prop :=
  L ≤ 135.53 ∧ (k ≠ 11 → L ≤ 122.5) ∧ H ≤ 145.4

variable {k : ℕ} {L H : ℝ}

lemma near_window (hk : k = 11 ∨ 13 ≤ k) (hl : 0 ≤ L)
    (hn : H-L ≤ 9.648596) (he : (0.35378-1.67094/k)*L ≤ 27.351) : Window k L H := by
  rcases hk with rfl|hk
  · norm_num at he
    exact ⟨by linarith,by simp,by linarith⟩
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.67094)
    (by norm_num : (0:ℝ) < 13) (by exact_mod_cast hk : (13:ℝ) ≤ k)
  have h₂ := mul_le_mul_of_nonneg_right hh hl
  exact ⟨by linarith,fun _ => by linarith,by linarith⟩

lemma far_window (he : 0.0923258*H ≤ 8.79994 + Extended.charge k*L)
    (hf : 0.0923258*L ≤ 7.9095 + Extended.charge k*L) : Window k L H := by
  unfold Extended.charge at he hf
  by_cases hk : k = 11
  · rw [ite_eq_left hk] at he hf
    exact ⟨by linarith,fun h => absurd hk h,by linarith⟩
  rw [ite_eq_right hk] at he hf
  exact ⟨by linarith,fun _ => by linarith,by linarith⟩

variable {t y v : ℕ} {X Y : ℤ} {pos : Bool}

theorem window (T : Extended.Table pos) (hk : k = 11 ∨ 13 ≤ k)
    (h : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t)
    (hs : ¬IsSquare (-3*X*t)) (ht : t ≤ y^3)
    (hp : parameter ℂ X Y = Extended.signedReal pos (((y^3:ℕ):ℝ)/t)) :
    Window k (log t) (log ((y^3:ℕ):ℝ)) := by
  have hk' : 11 ≤ k := by omega
  have hl : 0 ≤ log (t:ℝ) := log_nonneg (by exact_mod_cast h.sum.a_pos)
  have h₁ : 0 < (t:ℝ) := by exact_mod_cast h.sum.a_pos
  have h₂ : 0 < ((y^3:ℕ):ℝ) := by exact_mod_cast h.sum.b_pos
  let w : ℝ := ((y^3:ℕ):ℝ)/t
  have hw : 0 < w := div_pos h₂ h₁
  have he : log w = log ((y^3:ℕ):ℝ) - log t := log_div h₂.ne' h₁.ne'
  have hh (m : ℕ) (hm : Extended.Bound (Extended.signedReal pos w) m) :
      0.0923258*log ((y^3:ℕ):ℝ) ≤ farCost t (y^3) m + Extended.charge k*log t := by
    apply Extended.estimate h fv ft hk'
    rw [hp]
    exact @hm
  by_cases hu : 15500 ≤ w
  · have ha := Real.log_le_log (by norm_num) hu
    rw [he] at ha
    have hb := hh 37 (T.upper hu)
    apply far_window
    · linarith only [hb,farBase t (y^3)]
    linarith only [hb,farBase t (y^3),ha,log155.1]
  have ha := Real.log_le_log hw (le_of_not_ge hu)
  rw [he] at ha
  have ha' := ha.trans log155.2
  have hn : (0.35378-1.67094/k)*log t ≤ nearCost t (y^3)+
      max (log 9000) (log ((y^3:ℕ):ℝ)-log t+0.162) :=
    Fourfold.estimate h fv ft hk' hs ht
  have hc := nearBase t (y^3)
  rcases (Nat.cast_nonneg (α:=ℝ) (t.factorization 2)).eq_or_lt with h₀|h₀
  · refine near_window hk hl ha' (hn.trans ?_)
    rw [add_max]
    exact max_le (by linarith only [hc.2 h₀.symm,log9k])
      (by linarith only [hc.2 h₀.symm,ha'])
  by_cases hv : 12500 ≤ w
  · have hb := Real.log_le_log (by norm_num) hv
    rw [he] at hb
    have hd := hh 46 (T.mid w (by simpa) (by simpa using le_of_not_ge hu))
    apply far_window
    · linarith only [hd,farEven h₀ (y^3)]
    linarith only [hd,farEven h₀ (y^3),hb,log125.1]
  have hb := Real.log_le_log hw (le_of_not_ge hv)
  rw [he] at hb
  refine near_window hk hl ha' (hn.trans ?_)
  rw [add_max]
  exact max_le (by linarith only [hc.1,log9k]) (by linarith only [hc.1,hb,log125.2])

end LargeProfile.Bounds
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit finite ranges for both differences of a square and a cube.
-/
namespace LargeProfile.Bounds
open OrderTriple Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def Eqn (pos : Bool) (x y z p : ℕ) : Prop :=
  if pos then x^2+z^p=y^3 else y^3+z^p=x^2

variable {x y z p : ℕ} {pos : Bool}

lemma finite_range (hp : 11 ≤ p) (hz : 0 < z)
    (hw : Window p (log ((z^p:ℕ):ℝ)) (log ((y^3:ℕ):ℝ))) :
    z ≤ 225000 ∧ (p ≠ 11 → z^p < 2^177) ∧ y^3 ≤ 2^210 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hv := (Nat.pow_le_pow_left h.le 11).trans (Nat.pow_le_pow_right hz hp)
    have ht : (225000:ℝ)^11 ≤ ↑(z^p:ℕ) := by exact_mod_cast hv
    have he := log_le_log (by positivity) ht
    rw [log_pow,Nat.cast_ofNat] at he
    linarith only [he,hw.1,log225]
  · intro h
    by_contra! hl
    have ht : (2:ℝ)^177 ≤ ↑(z^p:ℕ) := by exact_mod_cast hl
    have he := log_le_log (by positivity) ht
    rw [log_pow,Nat.cast_ofNat] at he
    linarith only [he,hw.2.1 h,log_two_gt_d9]
  by_contra! hl
  have ht : (2:ℝ)^210 ≤ ↑(y^3:ℕ) := by exact_mod_cast hl.le
  have he := log_le_log (by positivity) ht
  rw [log_pow,Nat.cast_ofNat] at he
  linarith only [he,hw.2.2,log_two_gt_d9]

theorem caps (T : Extended.Table pos) (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Eqn pos x y z p) (hle : z^p ≤ y^3) :
    z ≤ 225000 ∧ (p ≠ 11 → z^p < 2^177) ∧ y^3 ≤ 2^210 := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  have ho : Odd p := by
    rcases hp' with h|rfl
    · exact h.odd_of_ne_two (by omega)
    decide
  have hp₁ : p=11 ∨ 13 ≤ p := by obtain ⟨k,hk⟩ := ho; omega
  have hg : PrimitiveSum (z^p) (y^3) (x^2) :=
    ⟨pow_pos hz' _,pow_pos hy' _,pow_pos hx' _,
      (hyz.symm.pow_left _).pow_right _,(hxy.symm.pow_left _).pow_right _,
      (hxz.symm.pow_left _).pow_right _,by unfold Eqn at he; split at he <;> omega⟩
  let X : ℤ := if pos then -↑(x^2:ℕ) else ↑(x^2:ℕ)
  let Y : ℤ := if pos then -↑(y^3:ℕ) else ↑(y^3:ℕ)
  have h : Signed (z^p) (y^3) (x^2) X Y := by
    refine ⟨hg,?_,?_,?_⟩
    · unfold X; split <;> omega
    · unfold Y; split <;> omega
    unfold X Y
    unfold Eqn at he
    split at he <;> split_ifs <;> omega
  apply finite_range hp hz'
  refine window T hp₁ h (Full.pow hx' 2) (Full.pow hz' p) ?_ hle ?_
  · rintro ⟨w,hw⟩
    cases pos
    · have hn : -3*X*(↑(z^p:ℕ):ℤ) < 0 := by
        change -3*(↑(x^2:ℕ):ℤ)*(↑(z^p:ℕ):ℤ) < 0
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide) (by positivity))
          (by positivity)
      exact (not_lt_of_ge (mul_self_nonneg w)) (hw ▸ hn)
    refine SplitCase.nonsquare hp ho hx' hz' hxz (show x^2+z^p=y^3 from he) ⟨w.natAbs,?_⟩
    have hu := congrArg Int.natAbs hw
    simpa [X,Int.natAbs_mul] using hu
  rw [parameter,← Int.cast_sub,h.diff,Int.cast_natCast]
  cases pos <;> simp [Y,Extended.signedReal,neg_div]

end LargeProfile.Bounds
