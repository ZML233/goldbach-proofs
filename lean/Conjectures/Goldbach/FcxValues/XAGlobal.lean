import Conjectures.Goldbach.FcxValues.XARates
import Conjectures.Goldbach.FcxValues.XAOff
import Conjectures.Goldbach.FcxValues.XALow
import Conjectures.Goldbach.FcxValues.XAHeightInequality

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XAGlobal.
-/

/-
SPDX-License-Identifier: Apache-2.0
Refinement of the target parameter at three and special offers at two and three.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open LargeProfile (Entry val threes exactJet)
variable {ω x₀ : PadicAlgCl p} {x y : ℝ}

lemma refine_three (hp : p = 3) (hx : VExact p x₀ 0) (hq : VBound p (q-x₀) t)
    (ht : 1/2 < t) (hh : VBound p (q^3-x₀^3) m) : VBound p (q-x₀) (m-1) := by
  have h3 : VExact p (3 : PadicAlgCl p) 1 := by simpa [hp] using threes (p:=p)
  have hu : VExact p (3*x₀^2) 1 := by simpa using h3.mul (hx.pow 2)
  have hv : VExact p (3*x₀^2+3*x₀*(q-x₀)+(q-x₀)^2) 1 :=
    (hu.add_of_lt ((h3.mul hx).bound.mul hq) (by linarith)).add_of_lt (hq.pow 2)
      (by push_cast; linarith)
  exact cancel hv (hh.congr (by ring)) (by linarith)

lemma net_active_three (hp : p = 3) (hw : hex.Root ω)
    (hz : JBound (q^3+1) m (m-2)) (hm : 5/2 < m)
    (ho : OfferXA (fee false) (m-1/2) (m-1/2-2) .first p h) :
    NetXA .first ω q h := by
  have hwild : hex.wild p = 1 := by simp [wild,n,hp]
  have hv : hex.vd p = 1/2 := by simp [vd,hwild]
  have hf : hex.vf p false = 0 := by simp [vf]
  have hz' : JBound (q^3 - ε false) (m-1) (m-1-1) := by
    rw [ε,ite_eq_right (by decide),sub_neg_eq_add]
    exact hz.mono (by linarith) (by linarith)
  obtain ⟨x₀,F,M,hx,hh⟩ := exists_near_target hw (b := false) hz' (by linarith)
  have hv' : VBound p (q-x₀) (m-1) := by
    apply refine_three hp (exact_target hx.pow).val hh.val (by linarith)
    rw [show x₀^3 = ε false from hx.pow,ε,ite_eq_right (by decide),sub_neg_eq_add]
    exact hz.val
  have hx' : JBound (q-x₀) (m-1) (m-1-2) := (hh.tighten hv').mono le_rfl (by linarith)
  have h₀ := net_targetXA hw hx hh (by linarith) (by linarith) hx' (by norm_num)
    (c := m-1/2) (by linarith) (by linarith) ho
  simpa only [hf,add_zero] using h₀

lemma offer_unit_two (s : ℝ) : OfferXA s 0 (-(3/2)) .first 2 (-(11/27)) :=
  .dyad (by norm_num) (by norm_num [Energy.R_valXA,pairX,joint])

lemma offer_nonunit_two (s : ℝ) : OfferXA s 0 (-(5/3)) .first 2 (-(13/27)) :=
  .dyad (by norm_num) (by norm_num [Energy.R_valXA,pairX,joint])

lemma offer_three (s : ℝ) : OfferXA s 0 (-(1/2)) .first 3 (-(13/81)) :=
  .triad (by norm_num) (by norm_num [Energy.R_valXA,joint])

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Rootwise estimates at primes outside the high power. The reciprocal covers negative valuations.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open LargeProfile (Entry val threes exactJet)
variable {ω x₀ : PadicAlgCl p} {x y : ℝ}

lemma lift_net (hw : VExact p v h)
    (hnet : ∀ t, t^3=v → NetXA .first ω t d)
    (hle : a ≤ d+min h 0/3) : LocalXA .first ω v 1 a := by
  intro t ht
  rw [div_one] at ht
  have he := (VExact.one (p:=p) (K:=PadicAlgCl p)).padVal
  rw [hw.padVal,he]
  exact (hnet t ht).mono (by linarith)

lemma off_odd (h3 : VExact p (3 : PadicAlgCl p) z)
    (hw : hex.Root ω) (hv : JExact v h (h-|h|/3))
    (ha : a=min h 0) (hv₁ : VExact p (v-1) a) :
    LocalXA .first ω v 1 ((a-13/27*z)/3) := by
  have he := h3.unique (threes (p:=p))
  refine lift_net hv.val (d:=-(13/81)*z) ?_ (by rw [ha]; linarith)
  intro t ht
  have h₁ : p = 3 → h = 0 → VExact p (t^3-1) 0 := by
    intro _ hh
    rw [hh,min_self] at ha
    rwa [ht,← ha]
  rw [← ht] at hv
  by_cases hp : p=3
  · rw [ite_eq_left hp] at he
    rw [he,mul_one]
    apply net_offXA hw hv h₁ (d:=-(1/2)) _ _ (hp.symm ▸ offer_three)
    all_goals norm_num [vd,wild,n,hp]
  rw [ite_eq_right hp] at he
  rw [he,mul_zero]
  apply net_offXA hw hv h₁ (d:=0) _ _ (fun s => OfferXA.trivial _ s _)
  all_goals norm_num [vd,wild,n,hp]

def localTax (y : ℝ) : ℝ := if y=0 then 53/36 else 13/9

lemma off_two (hp : p=2) (hw : hex.Root ω) (hv : JExact v h (h-(5/3+|h|/3)))
    (ha : a=min h 0) : LocalXA .first ω v 1 ((a-localTax y)/3) := by
  refine lift_net hv.val (d:=-(13/27)) ?_ (by rw [ha]; unfold localTax; split <;> linarith)
  intro t ht
  rw [← ht] at hv
  apply net_offXA hw hv (by omega) (d:=-(5/3)) _ _ (hp.symm ▸ offer_nonunit_two)
  all_goals norm_num [vd,wild,n,hp]

lemma unit_two (hp : p=2) (hw : hex.Root ω) (hv : JExact v 0 (-(3/2))) :
    LocalXA .first ω v 1 ((1/4-53/36)/3) := by
  refine lift_net hv.val (d:=-(11/27)) ?_ (by norm_num)
  intro t ht
  have hh : JExact (t^3) 0 (0-3/2) := by simpa [ht] using hv
  apply net_offXA hw hh (by omega) (d:=-(3/2)) _ _ (hp.symm ▸ offer_unit_two)
  all_goals norm_num [vd,wild,n,hp]

namespace Position
variable (i : Position v h a b r s) (u₀ : Entry Y x y n) (g : Point Y v)
include i u₀ g

lemma nonunit_odd (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (hn : n=0) :
    a=min h 0 ∧ JExact v h (h-|h|/3) := by
  rcases lt_trichotomy h 0 with hh|hh|hh
  · have j := g.inv.position u₀
    have he := j.centre.unique i.centre.inv
    have hj := (j.away_odd u₀ g.inv h2 h3 hz (by linarith)).2.2.2
    rw [abs_of_neg hh,min_eq_left hh.le]
    exact ⟨i.short.unique (i.centre.sub_of_lt VExact.one.bound hh),
      exactJet hj.inv (by simp) (by linarith) (by linarith)⟩
  · obtain ⟨ha,hv⟩ := i.unit_odd u₀ g h2 h3 hz hh hn
    simpa [hh,ha] using hv
  obtain ⟨_,_,ha,hv⟩ := i.away_odd u₀ g h2 h3 hz hh
  simpa [abs_of_pos hh,min_eq_right hh.le,ha] using hv

lemma outside_two (hp : p=2) (hw : hex.Root ω) (h2 : VExact p (2 : PadicAlgCl p) 1)
    (hn : n=0) : LocalXA .first ω v 1 ((a-localTax y)/3) := by
  rcases lt_trichotomy h 0 with hh|hh|hh
  · have j := g.inv.position u₀
    have he := j.centre.unique i.centre.inv
    have hj := (j.away_two u₀ g.inv h2 (by linarith)).2.2.2
    apply off_two hp hw (h:=h)
    · rw [abs_of_neg hh]
      exact exactJet hj.inv (by simp) (by linarith) (by linarith)
    rw [min_eq_left hh.le]
    exact i.short.unique (i.centre.sub_of_lt VExact.one.bound hh)
  · obtain ⟨hy,ha,hv⟩ := i.unit_two u₀ g h2 hh hn
    rw [ha,localTax,ite_eq_left hy]
    exact Fourfold.unit_two hp hw hv
  obtain ⟨_,_,ha,hv⟩ := i.away_two u₀ g h2 hh
  exact off_two hp hw (h:=h) (by rwa [abs_of_pos hh]) (by rwa [min_eq_right hh.le])

lemma outside (hw : hex.Root ω) (hn : n=0)
    (h2 : VExact p (2 : PadicAlgCl p) w) (h3 : VExact p (3 : PadicAlgCl p) z) :
    LocalXA .first ω v 1 ((a-localTax y*w-13/27*z)/3) := by
  have he := h2.unique VExact.two
  have hf := h3.unique threes
  by_cases hp : p=2
  · rw [ite_eq_left hp] at he
    rw [ite_eq_right (show p ≠ 3 by omega)] at hf
    rw [he,hf,mul_one,mul_zero,sub_zero]
    exact i.outside_two u₀ g hp hw (he ▸ h2) hn
  rw [ite_eq_right hp] at he
  rw [he,mul_zero,sub_zero]
  obtain ⟨ha,hv⟩ := i.nonunit_odd u₀ g (he ▸ h2) h3 (by rw [hf]; split <;> norm_num) hn
  exact off_odd h3 hw hv ha i.short

end Position

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Linear interpolation of the two rates counts the roots over each pole.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open LargeProfile (Entry val threes exactJet)
variable {ω x₀ : PadicAlgCl p} {x y : ℝ}

def firstRate (n w z : ℝ) := short n-0.94952*w-0.01169*z
def lastRate (n w z : ℝ) := long n-0.24244*w-0.09933*z

def credit (n w z a : ℝ) :=
  lastRate n w z+(a-w)*((firstRate n w z-lastRate n w z)/(n/2-3*w))

lemma firstNet (hw : hex.Root ω) (hi : 11 ≤ n)
    (hw' : w=if p=2 then 1 else 0) (hz' : z=if p=3 then 1 else 0)
    (ha : JBound (q^3-1) (n/2-2*w) (n/2-2*w-1-w)) :
    NetXA .first ω q (firstRate n w z) := by
  unfold firstRate
  by_cases hp : p=2
  · rw [ite_eq_left hp] at hw'
    rw [ite_eq_right (show p ≠ 3 by omega)] at hz'
    rw [hw',mul_one] at ha
    rw [hw',hz',mul_zero,sub_zero,mul_one]
    have ha' : JBound (q^3-ε true) (n/2-2) (n/2-2-2) := by
      simp only [ε,ite_true]
      convert ha using 1
      ring
    exact net_active_twoXA (by omega) hw ha' (by linarith) (rate_twoS hi _)
  rw [ite_eq_right hp] at hw'
  rw [hw',mul_zero,sub_zero,sub_zero] at ha
  rw [hw',mul_zero,sub_zero]
  by_cases h3 : p=3
  · rw [ite_eq_left h3] at hz'
    rw [hz',mul_one]
    have h₀ := net_activeXA hw (b:=true) ha
      (by norm_num [vf,vd,wild,Shape.n,h3]; linarith)
      (by norm_num [vd,wild,Shape.n,h3]; linarith)
      (by norm_num [depth,vf,vd,wild,Shape.n,h3]; ring) (rate_threeS hi _)
    apply h₀.mono
    norm_num [vf,vd,wild,Shape.n,h3]
    linarith
  rw [ite_eq_right h3] at hz'
  rw [hz',mul_zero,sub_zero]
  have h₀ := net_activeXA hw (b:=true) ha
    (by simp [vf,vd,wild,Shape.n,h3]; linarith)
    (by simp [vd,wild,Shape.n,h3]; linarith)
    (by simp [depth,vf,vd,wild,Shape.n,h3]) (rate_standardS hi _)
  simpa [vf,vd,wild,Shape.n,h3] using h₀

lemma lastNet (hw : hex.Root ω) (hi : 11 ≤ n)
    (hw' : w=if p=2 then 1 else 0) (hz' : z=if p=3 then 1 else 0)
    (hb : JBound (q^3+1) (n/6+z) (n/6+z-1-w-z)) :
    NetXA .first ω q (lastRate n w z) := by
  unfold lastRate
  by_cases hp : p=2
  · rw [ite_eq_left hp] at hw'
    rw [ite_eq_right (show p ≠ 3 by omega)] at hz'
    rw [hw',hz',add_zero,sub_zero] at hb
    rw [hw',hz',mul_zero,sub_zero,mul_one]
    have hb' : JBound (q^3-ε false) (n/6) (n/6-2) := by
      rw [ε,ite_eq_right (by decide),sub_neg_eq_add]
      convert hb using 1
      ring
    exact net_active_twoXA (by omega) hw hb' (by linarith) (rate_twoL hi _)
  rw [ite_eq_right hp] at hw'
  rw [hw',sub_zero] at hb
  rw [hw',mul_zero,sub_zero]
  by_cases h3 : p=3
  · rw [ite_eq_left h3] at hz'
    rw [hz',mul_one]
    rw [hz'] at hb
    apply net_active_three h3 hw (m:=n/6+1) _ (by linarith)
    · convert rate_threeL hi p using 1 <;> ring
    convert hb using 1
    ring
  rw [ite_eq_right h3] at hz'
  rw [hz',mul_zero,sub_zero]
  have hb' : JBound (q^3-ε false) (n/6) (n/6-1) := by
    simpa [ε,hz'] using hb
  have h₀ := net_activeXA hw hb' (b:=false)
    (by simp [vf,wild,Shape.n,h3]; linarith)
    (by simp [vd,wild,Shape.n,h3]; linarith)
    (by simp [depth,vf,vd,wild,Shape.n,h3]) (rate_standardL hi _)
  simpa [vf,vd,wild,Shape.n,h3] using h₀

lemma Position.inside (i : Position v h a b r s) (u₀ : Entry Y x y n) (g : Point Y v)
    (hw : hex.Root ω) (hn : 0 < n) (h2 : VExact p (2 : PadicAlgCl p) w)
    (h3 : VExact p (3 : PadicAlgCl p) z) :
    LocalXA .first ω v 1 (credit n w z a) := by
  have he := h2.unique VExact.two
  have hf := h3.unique threes
  have hi := u₀.high hn
  have hwz : (w=0 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (w=1 ∧ z=0) := by
    rw [he,hf]
    by_cases hp : p=2
    · norm_num [hp]
    simp [hp]
    split <;> norm_num
  have h₁ : w ≤ 1 := by rw [he]; split <;> norm_num
  obtain ⟨hh,hcase⟩ := i.active u₀ g h2 h3 hwz hn
  refine lift_net i.centre (d:=credit n w z a) ?_ (by simp [hh])
  intro t ht
  rcases hcase with ⟨ha,hj⟩|⟨ha,hb,hj⟩
  · rw [ha] at hj
    have hd : n/2-3*w ≠ 0 := by linarith
    rw [credit,ha,show n/2-2*w-w=n/2-3*w by ring,mul_div_cancel₀ _ hd,add_sub_cancel]
    exact firstNet hw hi he hf (by rwa [ht])
  rw [hb] at hj
  rw [credit,ha,sub_self,zero_mul,add_zero]
  exact lastNet hw hi he hf (by rwa [ht])

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
The product over the short pole counts the six short and eighteen long directions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open LargeProfile (Entry val threes exactJet)
variable {ω x₀ : PadicAlgCl p} {x y : ℝ}

open Finset
variable {V : Index → PadicAlgCl p}

lemma prod_val (s : Finset Index) (hV : ∀ j, V j ≠ 0) :
    VExact p (∏ j ∈ s, V j) (∑ j ∈ s, padVal (V j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact VExact.one
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (val (hV j)).mul ih

lemma Family.total (f : Family Y V) (u₀ : Entry Y x y n)
    (h2 : VExact p (2 : PadicAlgCl p) w) :
    ∑ j, padVal (V j-1) = 2*w-y+n := by
  have h (j) : 1-V j ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (f.pt j).short).symm
  have he := u₀.cube.val.mul (prod_val univ h)
  rw [f.plus] at he
  have hv := he.unique (v4 h2)
  have hn (j) : padVal (V j-1) = padVal (1-V j) := by
    simpa only [neg_sub] using (val (h j)).neg.padVal
  simp_rw [hn]
  linarith

def tax2 (n y : ℝ) : ℝ := if n=0 then 8*localTax y-2 else 10.06104
def tax3 (n : ℝ) : ℝ := if n=0 then 104/27 else 1.85808

def target (k n y w z : ℝ) :=
  (1.35378-1.67094/k)*n-y-tax2 n y*w-tax3 n*z

lemma Family.off (f : Family Y V) (u₀ : Entry Y x y n)
    (hw : hex.Root ω) (hn : n=0) (h2 : VExact p (2 : PadicAlgCl p) w)
    (h3 : VExact p (3 : PadicAlgCl p) z) (k : ℝ) :
    ∃ d : Index → ℝ, (∀ j, LocalXA .first ω (V j) 1 (d j)) ∧
      target k n y w z ≤ 3*∑ j, d j := by
  refine ⟨fun j => (padVal (V j-1)-localTax y*w-13/27*z)/3,
    fun j => ((f.pt j).position u₀).outside u₀ (f.pt j) hw hn h2 h3,?_⟩
  rw [← sum_div,sum_sub_distrib,sum_sub_distrib,f.total u₀ h2]
  norm_num [Index,target,hn,tax2,tax3]
  linarith

lemma mass (f : Family Y V) (u₀ : Entry Y x y n)
    (hn : 0 < n) (h2 : VExact p (2 : PadicAlgCl p) w) :
    ∑ j, credit n w z (padVal (V j-1)) = 2*firstRate n w z + 6*lastRate n w z := by
  have h₀ : w ≤ 1 := by rw [h2.unique VExact.two]; split <;> norm_num
  have hd : n/2-3*w ≠ 0 := by linarith [u₀.high hn]
  unfold credit
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,f.total u₀ h2,(u₀.at_n hn).2]
  norm_num [Index]
  rw [show 2*w+n-8*w=2*(n/2-3*w) by ring,mul_assoc 2 (n/2-3*w),mul_div_cancel₀ _ hd]
  ring

lemma Family.onPower (f : Family Y V) (u₀ : Entry Y x y n)
    (hw : hex.Root ω) (hn : 0 < n) (h2 : VExact p (2 : PadicAlgCl p) w)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hk : 0 < k) (hkn : k ≤ n) :
    ∃ d : Index → ℝ, (∀ j, LocalXA .first ω (V j) 1 (d j)) ∧
      target k n y w z ≤ 3*∑ j, d j := by
  refine ⟨fun j => credit n w z (padVal (V j-1)),
    fun j => ((f.pt j).position u₀).inside u₀ (f.pt j) hw hn h2 h3,?_⟩
  rw [mass f u₀ hn h2]
  have hh : 1.67094 ≤ 1.67094/k*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    linarith
  unfold lastRate firstRate short long target tax2 tax3
  rw [ite_eq_right hn.ne',ite_eq_right hn.ne']
  linarith [u₀.y0]

lemma Family.score (f : Family Y V) (u₀ : Entry Y x y n)
    (hw : hex.Root ω) (hk : 0 < k) (hn : n=0 ∨ k ≤ n) :
    ∃ d : Index → ℝ, (∀ j, LocalXA .first ω (V j) 1 (d j)) ∧
      target k n y (if p=2 then 1 else 0) (if p=3 then 1 else 0) ≤ 3*∑ j, d j := by
  rcases hn with h|h
  · exact f.off u₀ hw h VExact.two threes _
  exact f.onPower u₀ hw (by linarith) VExact.two threes hk h

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison over the eight points of the reciprocal fibre.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Finset

open Real
variable {Y v : ℂ} {t r u : ℝ}

open OAI.NumberTheory.Beal.Cyclic

def surcharge (R : ℝ) := max (log 9000-log R) 0.162

lemma infinity {a : Index → ℂ} (f : Family Y a)
    (ht : ∑ j, coord (a j) = 8+64/Y) (hy : 1 ≤ ‖Y‖) :
    3*∑ j, termInfinity (a j) 1 ≤ 12*log 2+surcharge ‖Y‖ := by
  rw [term_sum f]
  apply add_le_add_right
  rcases le_total ‖Y‖ 6200 with h|h
  · exact le_max_of_le_left (by linarith [low_loss f hy h])
  exact le_max_of_le_right (high_loss f ht h)

theorem comparison : ComparisonXA .first :=
  Completion.SufficesXA.comparison (Realization.suffices_boundXA _)

lemma compare_family {Y ω : Qbar} {a : Index → Qbar} {g : Nat.Primes → ℝ}
    {d : ℚ} {R : ℝ} (hw : Shape.hex.Root ω) (f : Family Y a)
    (ht : ∑ j, coord (a j) = 8+64/Y)
    (hd : ¬ IsSquare d) (he : -3*(1-Y) = d)
    (hn : 1 ≤ R) (hy : ∀ σ : Qbar →+* ℂ, ‖σ Y‖=R)
    (hg : g.HasFiniteSupport)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Index → ℝ, (∀ j, LocalXA .first (σ ω) (σ (a j)) 1 (d j)) ∧
        g p ≤ 3*∑ j, d j) :
    24*primeSum (fun p => g p / 24) ≤ 12*log 2 + 6*log 3 + 24*(-0.3491) + surcharge R := by
  have hg' : (fun p => g p / 24).HasFiniteSupport := by
    simp only [div_eq_mul_inv]
    exact hg.mul_left (fun _ => (24:ℝ)⁻¹)
  have hh := comparison ω a (fun _ => 1) ((12*log 2+surcharge R)/24)
    (fun p => g p/24) hw (fun j => ⟨(f.pt j).nz,one_ne_zero⟩)
    (fun j u hu => (f.pt j).direction hw (by simpa using hu) hd he) hg'
    (by
      intro σ
      have hv : ∑ j, coord (σ (a j)) = 8+64/σ Y := by
        simpa [coord,map_ofNat] using congrArg σ ht
      have hu := infinity (f.map σ) hv (by rwa [hy])
      rw [hy] at hu
      simp only [map_one,Index,Fintype.card_fin,Nat.cast_ofNat]
      linarith)
    (by
      intro p σ
      obtain ⟨d,h₁,h₂⟩ := hl p σ
      rw [map_one]
      refine ⟨d,h₁,?_⟩
      norm_num [Index]
      linarith)
  linarith only [hh,feeXA_lt .first]

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Global logarithmic bound from the twenty-four hexagonal directions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open LargeProfile (parameter arithmetic)

variable {k t y v u : ℕ} {X Y : ℤ}

def amount (k t u : ℕ) (p : Nat.Primes) :=
  target k (t.factorization p.val) (u.factorization p.val)
    (if p.val=2 then 1 else 0) (if p.val=3 then 1 else 0)

def costs (t u : ℕ) := tax2 (t.factorization 2) (u.factorization 2) * log 2 +
    tax3 (t.factorization 3) * log 3

lemma has_sum (k t u : ℕ) :
    HasPrimeSum (amount k t u)
      ((1.35378-1.67094/k)*log t-log u-costs t u) := by
  rw [costs,← sub_sub]
  apply (((((HasPrimeSum.factorization t).const_mul _).sub
    (HasPrimeSum.factorization u)).sub (HasPrimeSum.two.const_mul _)).sub
    (HasPrimeSum.three.const_mul _)).congr
  intro p
  by_cases hp : p.val=2
  · norm_num [amount,target,hp]
  by_cases hq : p.val=3
  · norm_num [amount,target,hq]
  simp [amount,target,hp,hq]

lemma quadratic (h : Signed t u v X Y) (hs : ¬IsSquare (-3*X*t)) :
    ∃ d : ℚ, ¬IsSquare d ∧ -3*(1-parameter Qbar X Y) = d := by
  have ht := h.sum.a_pos
  refine ⟨-3*(X:ℚ)/t,?_,?_⟩
  · rintro ⟨r,hr⟩
    apply hs
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨r*t,?_⟩
    push_cast
    have ht' : (t:ℚ) ≠ 0 := by positivity
    rw [div_eq_iff ht'] at hr
    linear_combination (t:ℚ)*hr
  push_cast
  have hd : (X:Qbar)-Y = t := by rw [← Int.cast_sub,h.diff,Int.cast_natCast]
  have ht' : (t:Qbar) ≠ 0 := by exact_mod_cast ht.ne'
  rw [parameter,hd]
  field_simp
  linear_combination hd

lemma magnitude (h : Signed t u v X Y) :
    ‖parameter ℂ X Y‖ = (u:ℝ)/t := by
  have hv : ‖(Y:ℂ)‖ = (u:ℝ) := by simpa using h.norm_right (y:=Y) (n:=1) (by simp)
  rw [parameter,norm_div,norm_neg,hv,← Int.cast_sub,h.diff,Int.cast_natCast,
    Complex.norm_natCast]

lemma sum_places (p : Nat.Primes) (h : Signed t (y^3) v X Y) (fv : Full 2 v)
    (ft : Full k t) (hk : 11 ≤ k) {ω : PadicAlgCl p.val} (hw : Shape.hex.Root ω)
    {a : Index → PadicAlgCl p.val} (f : Family (parameter (PadicAlgCl p.val) X Y) a) :
    ∃ d : Index → ℝ, (∀ j, LocalXA .first ω (a j) 1 (d j)) ∧
      amount k t (y^3) p ≤ 3*∑ j, d j := by
  have h₀ := arithmetic (p:=p.val) h fv (ft.mono hk)
  apply f.score h₀ hw (by exact_mod_cast (show 0 < k by omega))
  by_cases hp : p.val ∣ t
  · exact .inr (by exact_mod_cast ft _ p.prop hp)
  exact .inl (by simp [vanishes hp])

lemma estimate (h : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hs : ¬IsSquare (-3*X*t)) (ht : t ≤ y^3) :
    (0.35378-1.67094/k)*log t ≤ 12*log 2 + 6*log 3 + 24*(-0.3491) +
      costs t (y^3) + max (log 9000) (log ((y^3:ℕ):ℝ)-log t+0.162) := by
  have hq : parameter Qbar X Y ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.right_ne))
      (sub_ne_zero.mpr (Int.cast_injective.ne h.ne))
  obtain ⟨d,hd,he⟩ := quadratic h hs
  obtain ⟨a,f,ha⟩ := family _ hq
  obtain ⟨ω,hw⟩ := Shape.hex.exists_root Qbar
  have ht' : 0 < (t:ℝ) := by exact_mod_cast h.sum.a_pos
  have hu : 0 < ((y^3:ℕ):ℝ) := by exact_mod_cast h.sum.b_pos
  have hn : 1 ≤ ((y^3:ℕ):ℝ)/t := by rw [one_le_div ht']; exact_mod_cast ht
  have hv := has_sum k t (y^3)
  have hc := compare_family hw f (trace f hq ha) hd he hn (fun σ => by
    simpa only [parameter,map_div₀,map_neg,map_sub,map_intCast] using magnitude h)
    hv.fin (by
      intro p σ
      have hm := f.map σ
      simp only [parameter,map_div₀,map_neg,map_sub,map_intCast] at hm
      exact sum_places p h fv ft hk (hw.map σ) hm)
  rw [(hv.div_const 24).eq,surcharge,log_div hu.ne' ht'.ne'] at hc
  rcases max_choice (log 9000 - (log ((y^3:ℕ):ℝ)-log t)) (0.162:ℝ) with h₁|h₁
  · rw [h₁] at hc
    linarith only [hc,le_max_left (log 9000) (log ((y^3:ℕ):ℝ)-log t+0.162)]
  rw [h₁] at hc
  linarith only [hc,le_max_right (log 9000) (log ((y^3:ℕ):ℝ)-log t+0.162)]

end OrderTriple.Fourfold
end
