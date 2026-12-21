import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions

/-! # Certified endpoint values via Taylor bounds, tripling and squaring -/

section OCNumPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

namespace N

def dev (x : ℕ) : ℝ := (x:ℝ)/D

lemma dval : (D:ℝ) = (10:ℝ)^128 := by norm_num [D,T]
lemma dpos : 0 < (D:ℝ) := by rw [dval]; positivity

lemma dev_nonneg (x : ℕ) : 0 ≤ dev x := by unfold dev; positivity

lemma div_round (x b : ℕ) (hb : 0 < b) :
    |dev (x / b) - (x:ℝ)/b/D| ≤ 1/(D:ℝ) := by
  have h1 : ((x / b:ℕ):ℝ) * b ≤ (x:ℝ) := by exact_mod_cast Nat.div_mul_le_self x b
  have h2 : (x:ℝ) < (b:ℝ) * (((x / b:ℕ):ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ x hb
  have h0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hlo := (le_div_iff₀ h0).mpr h1
  have hhi := (div_lt_iff₀ h0).mpr (lt_of_lt_of_eq h2 (mul_comm _ _))
  unfold dev
  rw [← sub_div, abs_div, abs_of_pos dpos]
  apply div_le_div_of_nonneg_right _ dpos.le
  rw [abs_le]
  constructor <;> linarith

lemma clip {a b : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    |dev (a - b) - y| ≤ |(dev a - dev b) - y| := by
  rcases le_total b a with h|h
  · unfold dev
    rw [Nat.cast_sub h,sub_div]
  · have he : dev (a-b) = 0 := by simp [dev, Nat.sub_eq_zero_of_le h]
    have hm : dev a ≤ dev b := div_le_div_of_nonneg_right (by exact_mod_cast h) dpos.le
    rw [he, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith : dev a-dev b-y ≤ 0)]
    linarith

lemma clipped_div {a b g : ℕ} {y : ℝ} (hy : 0 ≤ y) (hg : 0 < g) :
    |dev ((a - b) / g) - y| ≤ 1/(D:ℝ) + |((a:ℝ)-b)/g/D-y| := by
  refine (abs_sub_le _ _ _).trans (add_le_add (div_round (a-b) g hg) ?_)
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  · have ha : (a:ℝ) ≤ b := by exact_mod_cast h
    have he : ((a:ℝ)-b)/g/D ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (Nat.cast_nonneg _)) dpos.le
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,zero_div,zero_sub,abs_neg,abs_of_nonneg hy,
      abs_of_nonpos (by linarith : ((a:ℝ)-b)/g/D-y ≤ 0)]
    linarith

lemma approx_push {a b c d : ℝ} (ha : |a-b| ≤ c) (hb : |b-d| ≤ 1/(D:ℝ)) :
    |a-d| ≤ c + 1/(D:ℝ) := (abs_sub_le _ _ _).trans (add_le_add ha hb)

end N

end OC

end OTail
end

end OCNumPart

section OCSinPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

namespace N

lemma tri_lip {x y e : ℝ} (h : |x-y| ≤ e) (he : e ≤ 1/10) (hy : |y| ≤ 1) :
    |(3*x-4*x^3)-(3*y-4*y^3)| ≤ 15*e := by
  have hx : |x| ≤ 11/10 := by
    have hv := abs_sub_le x y 0
    rw [sub_zero,sub_zero] at hv
    linarith
  have he0 := (abs_nonneg _).trans h
  have hu : x^2 ≤ (11/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hv : y^2 ≤ (1:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hw : |3-4*(x^2+x*y+y^2)| ≤ 15 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y)]
  rw [show (3*x-4*x^3)-(3*y-4*y^3) = (3-4*(x^2+x*y+y^2))*(x-y) by ring,abs_mul]
  exact mul_le_mul hw h (abs_nonneg _) (by norm_num)

lemma triple_error {z : ℕ} {t e : ℝ} (h : |dev z - 2 - sin t| ≤ e) (he : e ≤ 1/10) :
    |dev (triple z) - 2 - sin (3*t)| ≤ 1/(D:ℝ) + 15*e := by
  have hy : 0 ≤ 2 + sin (3*t) := by linarith [(abs_le.mp (abs_sin_le_one (3*t))).1]
  rw [sub_sub]
  unfold triple
  refine (clipped_div hy (by exact pow_pos (by unfold D T; positivity) 2)).trans
    (add_le_add le_rfl ?_)
  convert tri_lip h he (abs_sin_le_one t) using 2
  push_cast
  rw [Real.sin_three_mul]
  unfold dev
  have hd := dpos
  field_simp
  ring

def startSin (x : ℕ) : ℕ := 2*D + x / 3^52 - x^3 / (6*D^2*(3^52)^3)

lemma start_error {x : ℕ} (hx : x ≤ 200000*D) :
    |dev (startSin x) - 2 - sin (dev x/3^52)| ≤ 1/10^95 := by
  let t := dev x / 3^52
  have h0 : 0 ≤ t := div_nonneg (dev_nonneg x) (by positivity)
  have h1 : t ≤ 4/10^20 := by
    have hdx : dev x ≤ 200000 := (div_le_iff₀ dpos).mpr (by exact_mod_cast hx)
    unfold t
    rw [div_le_iff₀ (by positivity : (0:ℝ)<3^52)]
    exact hdx.trans (by norm_num)
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num)
  have hu : |sin t - (t-t^3/6)| ≤ (4/10^20:ℝ)^5 / 100 := by
    apply (Real.sin_bound ht).trans
    rw [abs_of_nonneg h0]
    gcongr
  have hy : 0 ≤ 2 + sin t := by linarith [(abs_le.mp (abs_sin_le_one t)).1]
  rw [sub_sub]
  unfold startSin
  apply (clip hy).trans
  have h2 : |dev (2*D+x/3^52) - (2+t)| ≤ 1/(D:ℝ) := by
    have h := div_round x (3^52) (by positivity)
    rw [show dev (2*D+x/3^52) = 2+dev (x/3^52) by
          unfold dev; rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_cancel_right₀ _ dpos.ne'],
      show (2+dev (x/3^52)) - (2+t) = dev (x/3^52)-t by ring]
    convert h using 2
    unfold t dev
    push_cast
    ring
  have h3 : |dev (x^3 / (6*D^2*(3^52)^3)) - t^3/6| ≤ 1/(D:ℝ) := by
    have hd := dpos
    convert div_round (x^3) (6*D^2*(3^52)^3) (by unfold D T; positivity) using 2
    unfold t dev
    push_cast
    field_simp
    ring
  rw [dval] at h2 h3
  rw [abs_le] at h2 h3 hu ⊢
  constructor <;> linarith only [h2,h3,hu]
end N

end OC

namespace OC
open scoped ENNReal

namespace N

lemma sn_error {x : ℕ} (hx : x ≤ 200000*D) :
    |dev (sn x) - 2 - sin (dev x)| ≤ 1/10^32 := by
  have main (n : ℕ) (hn : n ≤ 52) :
      |dev (tri n (startSin x)) - 2 - sin (3^n * (dev x/3^52))| ≤ 16^n/10^95 := by
    induction n with
    | zero => simpa [tri] using start_error hx
    | succ n ih =>
      have hlo : (1:ℝ) ≤ 16^n := one_le_pow₀ (by norm_num)
      have hhi : (16:ℝ)^n ≤ 16^52 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [tri,pow_succ',mul_assoc]
      refine (triple_error (ih (by omega)) ?_).trans ?_
      · exact (div_le_div_of_nonneg_right hhi (by positivity)).trans (by norm_num)
      · rw [dval,pow_succ (16:ℝ) n]
        linarith only [hlo]
  specialize main 52 le_rfl
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ)^52 ≠ 0)] at main
  exact main.trans (by norm_num)
end N

end OC

end OTail
end

end OCSinPart

section OCExpPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

namespace N

lemma square_error {z : ℕ} {t e : ℝ} (hz : dev z ≤ 1)
    (ht : 0 ≤ t) (h : |dev z - exp (-t)| ≤ e) :
    |dev (z^2 / D) - exp (-(2*t))| ≤ 1/(D:ℝ) + 2*e := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h2 : (↑(z^2:ℕ):ℝ)/D/D = (dev z)^2 := by unfold dev; push_cast; ring
  refine (abs_sub_le _ _ _).trans (add_le_add (div_round _ _ (by unfold D T; positivity)) ?_)
  rw [h2,show -(2*t) = -t + -t by ring,Real.exp_add, ← sq, sq_sub_sq,
    abs_mul,abs_of_nonneg (by linarith [dev_nonneg z, Real.exp_pos (-t)] : 0 ≤ dev z + exp (-t))]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by norm_num)

def startExp (x : ℕ) := D - x / 2^124

lemma start_error_exp {x : ℕ} (hx : x ≤ 20*D) :
    |dev (startExp x) - exp (-(dev x/2^124))| ≤ 1 / 10^70 := by
  let t := dev x / 2^124
  have h0 : 0 ≤ t := div_nonneg (dev_nonneg _) (by positivity)
  have h1 : t ≤ 1/10^36 := by
    have hv : dev x ≤ 20 := (div_le_iff₀ dpos).mpr (by exact_mod_cast hx)
    unfold t
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2^124)]
    exact hv.trans (by norm_num)
  have he : |exp (-t) - 1 - -t| ≤ (1/10^36:ℝ)^2 := by
    have h2 : |-t| ≤ 1 := by rw [abs_neg,abs_of_nonneg h0]; linarith
    apply (Real.abs_exp_sub_one_sub_id_le h2).trans
    rw [neg_sq]
    gcongr
  have hs : |dev (x/2^124) - t| ≤ 1/(D:ℝ) := by
    convert div_round x (2^124) (by positivity) using 2
    unfold t dev
    push_cast
    ring
  unfold startExp
  refine (clip (Real.exp_pos _).le).trans ?_
  rw [show dev D = 1 by unfold dev; exact div_self dpos.ne']
  rw [dval] at hs
  change |1 - dev (x / 2^124) - exp (-t)| ≤ 1 / 10^70
  rw [abs_le] at hs he ⊢
  constructor <;> linarith only [hs,he]

lemma sq_le (n x : ℕ) : dev (sqrep n (startExp x)) ≤ 1 := by
  induction n with
  | zero =>
    rw [sqrep,dev,div_le_iff₀ dpos,one_mul]
    exact_mod_cast (Nat.sub_le _ _ : startExp x ≤ D)
  | succ n ih =>
    rw [sqrep]
    have h := dev_nonneg (sqrep n (startExp x))
    have he : dev (sqrep n (startExp x))^2 ≤ 1 := by nlinarith
    rw [dev,div_pow,div_le_iff₀ (by have := dpos; positivity), one_mul] at he
    rw [dev,div_le_iff₀ dpos, one_mul]
    have hs : (sqrep n (startExp x))^2 ≤ D^2 := by exact_mod_cast he
    exact_mod_cast (Nat.div_le_of_le_mul (by simpa [pow_two] using hs) :
      sqrep n (startExp x) ^ 2 / D ≤ D)

lemma exp_error {x : ℕ} (hx : x ≤ 20*D) :
    |dev (ex x) - exp (-(dev x))| ≤ 1/10^32 := by
  have main (n : ℕ) :
      |dev (sqrep n (startExp x)) - exp (-(2^n * (dev x/2^124)))| ≤ (2*2^n-1)/10^70 := by
    induction n with
    | zero =>
      rw [sqrep,pow_zero,one_mul,mul_one,show (2:ℝ)-1=1 by norm_num]
      exact start_error_exp hx
    | succ n ih =>
      rw [sqrep,pow_succ' (2:ℝ) n,mul_assoc]
      have h0 := dev_nonneg x
      refine (square_error (sq_le n x) (by positivity) ih).trans ?_
      rw [dval]
      linarith only
  specialize main 124
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)^124 ≠ 0)] at main
  exact main.trans (by norm_num)
end N

end OC

end OTail
end

end OCExpPart

section OCNodesPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

namespace N

lemma near_ok {i a b : ℕ} {z : ℝ} (h : nearN a b = true)
    (e : (i:ℝ) - U*z = ((a:ℝ) - b) / ((D:ℝ)*D)) :
    |(i:ℝ) - U*z| ≤ 1 := by
  have h' : a ≤ b + D*D ∧ b ≤ a + D*D := of_decide_eq_true h
  have h₁ : (a:ℝ) ≤ (b:ℝ) + D*D := by exact_mod_cast h'.1
  have h₂ : (b:ℝ) ≤ (a:ℝ) + D*D := by exact_mod_cast h'.2
  have hd := mul_pos dpos dpos
  rw [e,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul,abs_le]
  constructor <;> linarith

lemma tighten {i : ℕ} {z y : ℝ} (h : |(i:ℝ) - U*z| ≤ 1)
    (h' : |z-y| ≤ 1/10^25) : |(i:ℝ) - U*y| ≤ tol := by
  have hu : (U:ℝ) = 10^30 := by norm_num [U]
  have ht : (tol:ℝ) = 10^6 := by norm_num [tol]
  rw [hu,abs_le] at h
  rw [abs_le] at h'
  rw [hu,ht,abs_le]
  constructor <;> linarith

lemma exp_data (a : Node) (h : nodeTest false a = true) : Accurate false a := by
  have h' : ((0 < a.t ∧ a.x ≤ 20*D) ∧
      nearN (a.i*D*D + ex a.x * U * D) (U * D^2) = true) ∧
      nearN (a.j*D*D + ex a.x * (D+a.x) * U) (2*U*D^2) = true := by
    simpa only [nodeTest,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,ite_false] using h
  rcases h' with ⟨⟨⟨hp,hx⟩,hi⟩,hj⟩
  have he : |dev (ex a.x) - exp (-a.val)| ≤ 1/10^32 := exp_error hx
  have hd := dpos
  have hb : a.val ≤ 20 := (div_le_iff₀ hd).mpr (by exact_mod_cast hx)
  have ha : 0 ≤ a.val := dev_nonneg a.x
  refine ⟨hp, tighten (z:=1-dev (ex a.x)) (near_ok hi ?_) ?_,
    tighten (z:=2-(1+a.val)*dev (ex a.x)) (near_ok hj ?_) ?_⟩
  · unfold dev
    push_cast
    field_simp
    ring
  · change |(1-dev (ex a.x))-(1-exp (-a.val))| ≤ _
    rw [abs_le] at he ⊢
    constructor <;> linarith
  · unfold dev Node.val
    push_cast
    field_simp
    ring
  · change |2-(1+a.val)*dev (ex a.x)-(2-(1+a.val)*exp (-a.val))| ≤ _
    rw [show 2-(1+a.val)*dev (ex a.x)-(2-(1+a.val)*exp (-a.val)) =
      -(1+a.val) * (dev (ex a.x)-exp (-a.val)) by ring,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1+a.val)]
    exact (mul_le_mul (show 1+a.val ≤ 21 by linarith) he (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
end N

end OC

namespace OC
open scoped ENNReal

namespace N

lemma sin_moment_error {s z x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 100000)
    (hs : |s - sin (2*x)| ≤ 1/10^32) (hz : |z - sin x| ≤ 1/10^32) :
    |(x^2 + 2 - x*s + z^2) - (x^2 + 2 - x*sin (2*x) + sin x^2)| ≤ 1/10^25 := by
  have h0 : |z + sin x| ≤ 3 := by
    have hh := abs_sin_le_one x
    rw [abs_le] at hz hh ⊢
    constructor <;> linarith
  have h1 : |z^2 - sin x^2| ≤ 3 * (1/10^32) := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul h0 hz (abs_nonneg _) (by norm_num)
  have h2 : |x*(s-sin (2*x))| ≤ 100000 * (1/10^32) := by
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul hy hs (abs_nonneg _) (by norm_num)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

lemma sin_data (a : Node) (h : nodeTest true a = true) : Accurate true a := by
  let s := sn (2*a.x)
  let z := sn a.x
  have h' : ((0 < a.t ∧ a.x ≤ 100000*D) ∧
      nearN (a.i*D*D + s * U * D) ((2*a.x + 4*D)*U*D) = true) ∧
      nearN (a.j*D*D + (s*a.x + 4*D*z)*U) ((a.x^2+2*a.x*D+z^2+6*D^2)*U) = true := by
    simpa only [nodeTest,Bool.and_eq_true,decide_eq_true_eq,ite_true] using h
  rcases h' with ⟨⟨⟨hp,hx⟩,hi⟩,hj⟩
  have hd := dpos
  have hb : a.val ≤ 100000 := (div_le_iff₀ hd).mpr (by exact_mod_cast hx)
  have ha : 0 ≤ a.val := dev_nonneg a.x
  have hs : |dev s - 2 - sin (2*a.val)| ≤ 1/10^32 := by
    rw [show 2 * a.val = dev (2*a.x) by unfold dev Node.val; push_cast; ring]
    exact sn_error (by omega)
  have hz : |dev z - 2 - sin a.val| ≤ 1/10^32 := sn_error (by omega)
  refine ⟨hp, tighten (z:=2*a.val+2-(dev s-2)) (near_ok hi ?_) ?_,
    tighten (z:=a.val^2+2-a.val*(dev s-2)+(dev z-2)^2) (near_ok hj ?_)
      (sin_moment_error ha hb hs hz)⟩
  · unfold dev Node.val
    push_cast
    field_simp
    ring
  · change |2*a.val+2-(dev s-2) - (2*a.val+2 - sin (2*a.val))| ≤ _
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  · unfold dev Node.val
    push_cast
    field_simp
    ring

lemma node_accurate (q : Bool) (a : Node) (h : nodeTest q a = true) :
    Accurate q a := by
  cases q
  · exact exp_data a h
  · exact sin_data a h
end N

end OC

end OTail
end

end OCNodesPart
