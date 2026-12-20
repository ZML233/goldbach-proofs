import Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture.Elementary
import Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture.Counting

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos39Scale
open Pos15Scale
open Pos39Arc Pos39Block SpBWA.FrontierTwist
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {b m U F V L K C : ℝ} {M X n R w x y z J T : ℕ}

structure Input (b m : ℝ) (n R : ℕ) (U F V L : ℝ) : Prop extends Base b m where
  size : Bound b m n 200003 0
  modR : (R:ℝ) = b^15000
  logn : Bound b m (Real.log n) 1 0
  logU : Bound b m (Real.log U) 1 0
  inv : Bound b m (Real.log 2)⁻¹ 1 0
  twist : Bound b m (4+98*primTwistedConst) 1 0
  first : Bound b m F 100802 0
  tau : Bound b m V 1 0
  loss : Bound b m L 2401 0

lemma Input.model (a : Input b m n R U F V L) :
    Bound b m (modelMajor R n F V L) 386000 0 := by
  have h := a.toBase
  unfold modelMajor
  rw [a.modR]
  have f := (h.two.mul a.first).mul (((a.loss.mul a.first).mul ((h.bp 15000).pow 2)).pow 2)
  rw [← mul_div_assoc]
  have g := ((h.two.mul (a.size.pow 2)).mul (a.tau.pow 2)).denom h 15000 (by decide)
  exact (f.add g h).raise h (by decide) (by decide)

lemma Input.err (a : Input b m n R U F V L) :
    Bound b m (diffMajor R n U F V L) 386010 0 := by
  have h := a.toBase
  have sn := a.size.root h 100002 (by decide)
  have d := ((a.logU.mul a.inv).mul a.logn).pow 2
  have e := (a.loss.mul ((a.twist.mul sn).mul (a.logU.pow 2))).pow 2
  have f := h.two.mul ((h.two.mul a.first).mul (d.add e h))
  unfold diffMajor
  rw [div_eq_mul_inv]
  exact (f.add (h.two.mul a.model) h).raise h (by decide) (by decide)

theorem Input.roots (a : Input b m n R U F V L) :
    Bound b m (Real.sqrt (diffMajor R n U F V L)) 193010 0 ∧
    Bound b m (Real.sqrt (fullMajor R n U F V L)) 201000 0 := by
  have h := a.toBase
  have f := h.two.mul ((h.two.mul (a.size.pow 2)).mul (a.tau.pow 2))
  have g := (h.two.mul a.err).add (h.two.mul ((h.two.mul a.model).add f h)) h
  exact ⟨a.err.root h _ (by decide),g.root h _ (by decide)⟩

end
end Pos39Scale

namespace Pos39Scale
open Pos15Scale
open Pos39Arc Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {b m U F V L K C : ℝ} {M X n R w x y z J T : ℕ}

structure Outer (b m : ℝ) (M X n R w x y z J T : ℕ) (K C U F V L : ℝ) : Prop
    extends Input b m n R U F V L where
  mx : Bound b m X 100001 0
  logX : Bound b m (Real.log X) 1 0
  logR : Bound b m (Real.log R) 1 0
  bigM : Bound b m M 200002 1
  ratio : Bound b m (16*M/(X:ℝ)^2) 1 1
  uni : Bound b m K 1 0
  far : Bound b m (C/(2*w*J/(M:ℝ))) 97602 0
  window : Bound b m J 2400 1
  inner : Bound b m T 800 1
  divQ : Bound b m (Q w x y z).divisors.card 1 0
  gaussCost : 156 ≤ b

variable (a : Outer b m M X n R w x y z J T K C U F V L)
include a

lemma Outer.global :
    Bound b m (3*globalSize M n R) 400012 1 := by
  have h := a.toBase
  have e := h.const (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
    (le_trans (by norm_num) a.gaussCost))
  have r : Bound b m R 15000 0 := by rw [a.modR]; exact h.bp _
  have g := ((e.mul (h.one.add a.logR h)).mul a.size).add (r.pow 4) h
  have f := a.bigM.mul ((a.size.mul (a.logn.pow 2)).add g h)
  have three := h.const (by norm_num : (0:ℝ) ≤ 3) (le_trans (by norm_num) a.gaussCost)
  exact (three.mul f).raise h (by decide) (by decide)

lemma Outer.ampBound : Bound b m (amp X K X) 100004 0 :=
  ((a.uni.mul a.mx).mul (a.toBase.one.add a.logX a.toBase)).raise a.toBase (by decide) (by decide)

lemma Outer.core : Bound b m (coreCost X J w M K C
    (Real.sqrt (diffMajor R n U F V L)) (Real.sqrt (fullMajor R n U F V L))
    (3*globalSize M n R)) 797700 1 := by
  have h := a.toBase
  have k := h.const (by norm_num) a.gaussCost
  have j := (h.two.mul a.window).add h.one h
  have f := (k.mul (a.ampBound.pow 4)).mul (j.mul (a.roots.1.mul a.roots.2))
  have g := ((k.mul a.far).mul (a.ampBound.pow 3)).mul a.global
  exact (f.add g h).raise h (by decide) (by decide)

theorem Outer.compare : compareCost M X n R J T w x y z K C (b^100) b U F V L ≤
    b^799950*m^2 := by
  have h := a.toBase
  have k := h.const (by norm_num) a.gaussCost
  have p := ((k.mul (a.ampBound.pow 4)).mul a.global).mul a.ratio
  have q := h.two.mul (h.const h.pb.le le_rfl)
  have d := h.one.add a.logX h
  have f := ((p.mul q).denom h 100 (by decide)).mul (a.divQ.mul d)
  have g := ((p.mul q).denom h 800 (by decide)).mul d
  have r := (h.bp 800).mul (((h.two.mul a.inner).add h.one h).mul a.core)
  have ht := (h.two.mul ((f.add g h).add r h)).raise h (by decide : _ ≤ 799950) (by decide : _ ≤ 2)
  unfold compareCost price
  dsimp only
  rw [← pow_mul,show 100*8 = (800:ℕ) by rfl]
  rw [← mul_assoc _ (2*b/b^100) _,← mul_div_assoc _ (2*b) _,← mul_div_assoc _ (2*b) _]
  exact ht.hi

end
end Pos39Scale

namespace Pos39Scale
open Pos15Scale
open Finset Pos39Arc Pos39Block SpBWA.FrontierTwist
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section

structure Ready (b K C : ℝ) : Prop where
  hb : 4096 ≤ b
  hk : 0 < K
  hc : 0 < C
  Kb : K ≤ b
  Cb : C ≤ b
  inv : (Real.log 2)⁻¹ ≤ b
  twist : 4+98*primTwistedConst ≤ b
  slow' : slow b

structure Target (X w x y z : ℕ) : Prop where
  hx : 2 ≤ X
  lw : X ≤ w
  lx : X ≤ x
  ly : X ≤ y
  lz : X ≤ z
  uw : w ≤ 2*X
  ux : x ≤ 2*X
  uy : y ≤ 2*X
  uz : z ≤ 2*X

structure Setup (b m K C : ℝ) (M X n R w x y z J T : ℕ) : Prop
    extends Ready b K C, Target X w x y z where
  hm : 225 ≤ m
  xlo : b^100000 ≤ X
  xhi : (X:ℝ) ≤ b^100001
  en : n = 224*X^2
  eM : (M:ℝ) = (X:ℝ)^2*m
  eR : (R:ℝ) = b^15000
  eJ : (J:ℝ) = b^2400*m
  eT : (T:ℝ) = b^800*m

def capF (X : ℕ) (b : ℝ) := 4*(X:ℝ)*b^800
def capL (b : ℝ) := 4096*b^2400

variable {b m K C : ℝ} {M X n R w x y z J T : ℕ}

lemma Target.box (t : Target X w x y z) : Pos39Arc.box X w x y z := by
  have h (r : ℕ) (hl : X ≤ r) (hu : r ≤ 2*X) : good X r :=
    ⟨t.hx.trans hl,by exact_mod_cast hu⟩
  exact ⟨h w t.lw t.uw,h x t.lx t.ux,h y t.ly t.uy,h z t.lz t.uz⟩

lemma Target.range (t : Target X w x y z) : 0 < Q w x y z ∧ Q w x y z ≤ 224*X^2 := by
  have hw := t.hx.trans t.lw
  unfold Q
  constructor
  · have : 0 < w := by omega
    positivity
  · calc
      _ ≤ (2*X)^2+3*(2*X)^2+13*(2*X)^2+39*(2*X)^2 := by
        gcongr <;> first | exact t.uw | exact t.ux | exact t.uy | exact t.uz
      _ = _ := by ring

variable (s : Setup b m K C M X n R w x y z J T)
include s
lemma Setup.base : Base b m :=
  ⟨le_trans (by norm_num) s.hb,le_trans (by norm_num) s.hm⟩
lemma Setup.xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from lt_of_lt_of_le (by decide) s.hx)
lemma Setup.np : 0 < n := s.range.1.trans_le (s.range.2.trans_eq s.en.symm)
lemma Setup.rp : 0 < R := by
  have := s.base.pb
  have h : 0 < (R:ℝ) := by rw [s.eR]; positivity
  exact_mod_cast h

lemma Setup.xb : Bound b m X 100001 0 := ⟨s.xp.le,by simpa using s.xhi⟩

lemma Setup.nb : Bound b m n 200003 0 := by
  rw [s.en,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (s.base.const (by norm_num : (0:ℝ) ≤ 224)
    (le_trans (by norm_num) s.hb)).mul (s.xb.pow 2)

lemma Setup.nhigh : (n:ℝ) ≤ b^300000 := by
  simpa only [pow_zero,mul_one] using
    (s.nb.raise s.base (by decide : 200003 ≤ 300000) (le_refl 0)).hi

lemma Setup.slow_le {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    Real.log d ≤ b ∧ (d.divisors.card:ℝ) ≤ b :=
  s.slow' d hd ((Nat.cast_le.mpr hdn).trans s.nhigh)

lemma Setup.inp : Input b m n R n (capF X b) b (capL b) := by
  have h := s.base
  have l := h.const (Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast s.np))
    (s.slow_le s.np le_rfl).1
  have := primTwistedConst_pos
  refine ⟨h,s.nb,s.eR,l,l,h.const (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) s.inv,
    h.const (by positivity) s.twist,?_,h.const h.pb.le le_rfl,?_⟩
  · exact ((h.const (by norm_num : (0:ℝ) ≤ 4) (le_trans (by norm_num) s.hb)).mul s.xb).mul (h.bp 800)
  · exact (h.const (by norm_num) s.hb).mul (h.bp 2400)

end
end Pos39Scale

namespace Pos39Scale
open Pos15Scale
open Finset Pos39Arc Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {b m K C : ℝ} {M X n R w x y z J T : ℕ}
variable (s : Setup b m K C M X n R w x y z J T)
include s

lemma Setup.Xn : X ≤ n := by
  have := s.hx
  rw [s.en]
  nlinarith

lemma Setup.Rn : R ≤ n := by
  apply le_trans _ s.Xn
  have h := (pow_le_pow_right₀ s.base.hb (by decide : 15000 ≤ 100000)).trans s.xlo
  rw [← s.eR] at h
  exact_mod_cast h

lemma Setup.wpos : 0 < (w:ℝ) := s.xp.trans_le (Nat.cast_le.mpr s.lw)

lemma Setup.farBound : Bound b m (C/(2*w*J/(M:ℝ))) 97602 0 := by
  have hb := s.base.pb
  have hm := s.base.pm
  have hw := s.wpos
  have hx := s.xp
  have hc := s.hc
  rw [s.eJ,s.eM]
  refine ⟨by positivity,?_⟩
  rw [pow_zero,mul_one,div_le_iff₀ (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have he : b^97602*(2*(w:ℝ)*(b^2400*m)) = b^100002*(2*w*m) := by
    rw [show 100002 = 97602+2400 by rfl,pow_add]
    exact (show ∀ a c d e : ℝ, a*(c*(d*e)) = a*d*(c*e) by intros; ring) _ _ _ _
  rw [he]
  have h : C*(X:ℝ) ≤ b^100002 := by
    rw [show 100002 = 100001+1 by rfl,pow_succ']
    exact mul_le_mul s.Cb s.xhi hx.le hb.le
  rw [sq,mul_assoc (X:ℝ) (X:ℝ),← mul_assoc C (X:ℝ)]
  exact mul_le_mul h (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr s.lw).trans (by linarith : (w:ℝ) ≤ 2*w)) hm.le)
    (by positivity) (by positivity)

lemma Setup.outer : Outer b m M X n R w x y z J T K C n (capF X b) b (capL b) := by
  have h := s.base
  have hx := s.xp
  have hx1 : 1 ≤ X := le_trans (by decide) s.hx
  have hq := s.range.2.trans_eq s.en.symm
  refine ⟨s.inp,s.xb,h.const (Real.log_nonneg (by exact_mod_cast hx1)) (s.slow_le hx1 s.Xn).1,
    h.const (Real.log_nonneg (by exact_mod_cast s.rp)) (s.slow_le s.rp s.Rn).1,?_,?_,
    h.const s.hk.le s.Kb,s.farBound,?_,?_,h.const (Nat.cast_nonneg _) (s.slow_le s.range.1 hq).2,
    le_trans (by norm_num) s.hb⟩
  · rw [s.eM]
    exact (s.xb.pow 2).mul h.scale
  · rw [s.eM,show 16*((X:ℝ)^2*m)/X^2 = 16*m by field_simp]
    exact (h.const (by norm_num : (0:ℝ) ≤ 16) (le_trans (by norm_num) s.hb)).mul h.scale
  · rw [s.eJ]
    exact (h.bp 2400).mul h.scale
  · rw [s.eT]
    exact (h.bp 800).mul h.scale

lemma Setup.nm : n < M := by
  have hx := s.xp
  have h : (n:ℝ) < M := by
    rw [s.en,s.eM,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (224:ℝ)]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by norm_num) s.hm) (by positivity)
  exact_mod_cast h

lemma Setup.cap : 2*(w:ℝ)*(b^100)^8 ≤ capF X b ∧ capF X b ≤ (n:ℝ) := by
  have hb := s.base.pb
  have hx := s.xp
  have hw := s.box.1.2
  unfold capF
  rw [← pow_mul,show 100*8 = (800:ℕ) by rfl]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [s.en,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sq,← mul_assoc]
    have hl := (pow_le_pow_right₀ s.base.hb (by decide : 800 ≤ 100000)).trans s.xlo
    gcongr
    norm_num

lemma Setup.loss_bound :
    1+(n:ℝ)*(2*Real.pi*(2*J/M)) ≤ capL b := by
  have hb := s.base.pb
  have hx := s.xp
  have hm := s.base.pm
  rw [s.en,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,s.eM,s.eJ]
  have he : 224*(X:ℝ)^2*(2*Real.pi*(2*(b^2400*m)/((X:ℝ)^2*m))) =
      896*Real.pi*b^2400 := by field_simp; ring
  rw [he,capL]
  have hπ : 896 * Real.pi ≤ 4095 := by linarith [Real.pi_lt_d2]
  linarith only [mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ b^2400),
    one_le_pow₀ (n:=2400) s.base.hb]

end
end Pos39Scale

namespace Pos39Scale
open Pos15Scale
open Finset Pos39Arc Pos39Block Pos15Model
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {b m K C : ℝ} {M X n R w x y z J T : ℕ}
variable (s : Setup b m K C M X n R w x y z J T)
include s

lemma Setup.windows : (b^100)^8*M ≤ T*(X:ℝ)^2 ∧ 0 < J ∧ 2*T ≤ J := by
  have hb := s.base.pb
  have hm := s.base.pm
  have hj : 0 < (J:ℝ) := by rw [s.eJ]; positivity
  refine ⟨?_,by exact_mod_cast hj,?_⟩
  · rw [s.eM,s.eT,← pow_mul,mul_comm ((X:ℝ)^2),← mul_assoc]
  · have h : 2*(T:ℝ) ≤ J := by
      rw [s.eT,s.eJ,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hm.le
      exact (mul_le_mul_of_nonneg_right s.base.big (by positivity : 0 ≤ b^800)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ s.base.hb (by decide))
    exact_mod_cast h

theorem Setup.transfer [NeZero M] (hk : uniformMass K) (hc : farMass C)
    (hd : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) :
    ‖corr w x y z (spec (M:=M) n primeWeight) (spec n primeWeight) -
       corr w x y z (spec (M:=M) n (weight R)) (spec n (weight R))‖ ≤ b^799950*m^2 := by
  have ht (q : ℕ) (hq : q ∈ low X ((b^100)^8)) : 0 < 2*w*q ∧ 2*w*q ≤ n := by
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have hw := s.uw
    have hw0 := s.hx.trans s.lw
    constructor
    · have : 0 < w := by omega
      positivity
    · rw [s.en]
      calc
        2*w*q ≤ 2*(2*X)*X := by gcongr
        _ ≤ 224*X^2 := by nlinarith
  have hu : 16 ≤ (n:ℝ) := by
    have hx := s.hx
    exact_mod_cast (show 16 ≤ n by rw [s.en]; nlinarith)
  have hm : (X:ℝ)^2 ≤ M := by
    rw [s.eM]
    exact le_mul_of_one_le_right (sq_nonneg _) s.base.hm
  have hwin := s.windows
  exact (compare_spectra (le_trans (by decide : 1 ≤ 2) s.hx)
    (fun q hq => hd q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans s.Xn)) hm
    s.hk hk s.hc hc s.box (one_le_pow₀ s.base.hb) hwin.1 hwin.2.1 hwin.2.2
    s.base.pb.le (fun q hq => (s.slow_le (mem_Icc.mp hq).1
      ((mem_Icc.mp hq).2.trans s.Xn)).2)
    (fun q hq => hd _ (ht q hq).1 (ht q hq).2) s.cap.1
    (fun q hq => (s.slow_le (ht q hq).1 (ht q hq).2).2) hu s.cap.2
    s.np le_rfl s.nm s.rp s.loss_bound).trans s.outer.compare

end
end Pos39Scale
