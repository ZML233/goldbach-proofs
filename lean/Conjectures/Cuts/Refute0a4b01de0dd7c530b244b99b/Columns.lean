import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.ScaleBalance
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Charts
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Plans

/-
SPDX-License-Identifier: Apache-2.0
Directional payments and transfer between adjacent Frobenius readings.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Relating chart earnings to the spectral comparison on the scaled mesh.
-/
noncomputable section

namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {k : Cover} {w g b : ℝ}

lemma PayPN.mono (h : PayPN F s k w g) (hb : b ≤ g) : PayPN F s k w b :=
  ⟨h.plan.map fun P => P.restrict hb,fun c hs hc hw =>
    ⟨hb.trans (h.upper c hs hc hw).1, hb.trans (h.upper c hs hc hw).2⟩⟩
end OrderTriple.Column

namespace Neighbours
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion OrderTriple.Column
open NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

def Bid (p : Nat.Primes) : Rate := fun s c d g =>
  ∀ t : PadicAlgCl p.val, JBound t c d → 0 ≤ c → d ≤ c →
    ∃ w : ℝ, 0 ≤ w ∧ ∀ F : Jets.Fontaine p, PayPN F (t : ℂ_[p]) .D w (11/9*g+s*w)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {s c d g b : ℝ}

lemma Bid.mono (h : Bid p s c d g) (hb : b ≤ g) : Bid p s c d b := by
  intro t hj hc hd
  obtain ⟨w,hw,hF⟩ := h t hj hc hd
  exact ⟨w,hw,fun F => (hF F).mono (by linarith)⟩

lemma Point.integral {t u y : PadicAlgCl p.val} {x m : ℝ} (h : Point y t u)
    (e : Entry y x m) : 0 ≤ padVal (u^3) := by
  have ht := (orders e h.toRoot).d0 e h.toRoot
  have hu := (SquareProfile.val (pow_ne_zero 3 h.nonzero)).pow 2
  rw [← pow_mul,show 3*2=6 by decide,h.power] at hu
  have hh := hu.unique (SquareProfile.val h.nz)
  norm_num at hh
  linarith

lemma quote {w u : K} {v : FinPlace K} {d : ℝ}
    (h : Net (Bid v.resPrime) (v.embedding w) (v.embedding u) d)
    (hu : 0 ≤ padVal (v.embedding u ^ 3)) :
    QuotePS .D (Shape.hex.row w u) v
      (d*lp v - Height.adj w u (u^3) 1 v) := by
  obtain ⟨s,c,d',r,a,⟨A,hA,hp,hj,he⟩,hc,hd,hb,h⟩ := h
  obtain ⟨y,hy,hY⟩ := hb _ hj hc hd
  have he' : Height.adj w u (u^3) 1 v = r * lp v := by
    have h1 : padVal (1 : PadicAlgCl v.resPrime.val) = 0 :=
      (SquareProfile.val one_ne_zero).unique VExact.one
    rw [Height.adj,map_one,map_pow,h1,min_eq_right hu,zero_div,zero_mul,zero_add]
    exact he
  have hm : (fun i => v.embedding (Shape.hex.row w u i)) =
      Shape.hex.row (v.embedding w) (v.embedding u) := by
    funext i
    rw [Shape.map_row]
  refine ⟨y/35,A,by positivity,?_,?_,fun F => ?_⟩
  · rw [← hm,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rw [Flag.map_slope,hm]
    exact hj.val.mono hc
  rw [Flag.map_slope,hm,sub_add_cancel,he',← sub_mul,← mul_assoc,
    mul_div_cancel_right₀ _ (lp_pos v).ne',PayPS,Energy.R_valPS,hA,mul_div_cancel₀ _ (by norm_num)]
  exact (hY F).mono (by linarith)

omit [NumberField K] in
lemma mark_eq [CharZero K] {w : K} (hw : Shape.hex.Root w) (u : K) :
    mark w u = Shape.hex.row w u 1 / Shape.hex.row w u 0 := by
  have he := third hw
  have hh : w^2 = -w-1 := by linear_combination he
  simp [mark,hh,Shape.row,Shape.e]

end Neighbours
end

/-
The diagonal readings of the three frequency bands.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Column Real MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open scoped Classical Matrix

def income (s w c d : ℝ) :=
  cut 1 (10/7) w c + cut (10/7) (18/5) w d + cut (10/7) (18/5) w (2*c-d) + cut (18/5) 5 w c -
    (log (10/7)/2 + (log (18/5)-log (10/7)) + (log 5-log (18/5))/2+s)*w

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 1 (10/7) (one w c) + amount (10/7) (18/5) (two w c d)
      + amount (18/5) 5 (one w c) - s*w := by
  have hv (a b : ℝ) : amount a b (two w c d) =
      cut a b w d + cut a b w (2*c-d) - (log b-log a)*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log a) (log b) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show (log b-log a) * w = ∫ _t in log a..log b, w by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu (a b : ℝ) : amount a b (one w c) = cut a b w c - (log b - log a)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log b - log a)*(w/2) = ∫ _t in log a..log b, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,hu,income,log_one]
  ring

lemma income_add (s w c d w' c' d' : ℝ) :
    income s w c d + income s w' c' d' ≤ income s (w+w') (c+c') (d+d') := by
  unfold income
  rw [show 2*(c+c')-(d+d')=(2*c-d)+(2*c'-d') by ring]
  have h (x y : ℝ) := cut_add (a:=10/7) (b:=18/5) (by norm_num) (by norm_num) w x w' y
  linarith only [h d d',h (2*c-d) (2*c'-d'),cut_add (a:=1) (b:=10/7)
    (by norm_num) (by norm_num) w c w' c',cut_add (a:=18/5) (b:=5)
    (by norm_num) (by norm_num) w c w' c']

lemma income_scale (s w c d x : ℝ) (hx : 0 ≤ x) :
    income s (x*w) (x*c) (x*d) = x*income s w c d := by
  unfold income
  rw [show 2*(x*c)-x*d=x*(2*c-d) by ring,cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx,
    cut_smul _ _ _ _ hx,cut_smul _ _ _ _ hx]
  ring

variable {p : Nat.Primes} {s w c d g w' g' : ℝ}

lemma Bid.of_income (hw : 0 ≤ w) (hg : 11/9*g ≤ income s w c d) :
    Bid p s c d g := by
  intro t hj hc hd
  refine ⟨w,hw,fun F => .iso (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) hc hw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [income_eq _ _ _ _ hd] at hg
  linarith only [hg]

lemma bid_increment (hw : 0 ≤ w) (hw' : 0 ≤ w') (hb : 11/9*g ≤ income s w c d)
    (hi : 11/9*g' ≤ income s w' 1 1) (x : ℝ) (hx : 0 ≤ x) :
    Bid p s (c+x) (d+x) (g+x*g') := by
  apply Bid.of_income (w:=w+x*w') (by positivity)
  have he := income_add s w c d (x*w') (x*1) (x*1)
  rw [income_scale _ _ _ _ _ hx,mul_one] at he
  linarith only [he,hb,mul_le_mul_of_nonneg_left hi hx]

lemma bid_flat (s : ℝ) : Bid p s 0 0 0 := by
  apply Bid.of_income (w:=0) le_rfl
  simp [income, cut]

end Neighbours
end

/-
Valuation transfer in both directions along a Frobenius orbit.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

variable {i j k : ι} {c d δ a b : ℝ}

lemma transport_backPN (F : Fontaine p) {y : F.A} (hy : VBound p (F.atShift 1 y) a) :
    VBound p (F.θ y) (min 1 a / p.val) := by
  obtain ⟨t,ht⟩ := expand F y
  have hk := Nat.one_le_pow 1 _ p.prop.pos
  have h₀ : VBound p (F.atShift 1 t) 0 := zero_iff.mpr (F.norm_atShift_le 1 t)
  have h₁ := (shift_param F hk).mul h₀
  have h₂ := h₁.neg.add_min hy
  rw [add_zero,ht,map_add,map_mul,F.atShift_T _ (F.bracket_mem _),
    F.bracket_spec (F.norm_le y),add_left_comm,neg_add_cancel,add_zero,pow_one] at h₂
  by_cases he : F.θ y = 0
  · rw [he]; exact VBound.zero
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) he
  apply hv.bound.mono
  rw [div_le_iff₀ (by exact_mod_cast p.prop.pos : (0:ℝ) < p.val),mul_comm]
  exact (hv.pow _).bound_iff.mp h₂

lemma shift_backPN {z : C.A} (hj : m j = m i + 1) (h : VBound p (C.atShift (m j) z) a) :
    VBound p (C.atShift (m i) z) (min 1 a / p.val) := by
  rw [hj,Fontaine.atShift_apply,rebase_add] at h
  exact transport_backPN (rebase C (m i)) (y:=C.frob (m i) z) h

lemma shift_forwardPN {z : C.A} (hj : m j = m i + 1) (h : VBound p (C.atShift (m i) z) a) :
    VBound p (C.atShift (m j) z) (min 1 (p.val*a)) := by
  rw [hj,Fontaine.atShift_apply,rebase_add]
  have hv := transport (rebase C (m i)) 1 (y:=C.frob (m i) z) h
  rw [pow_one] at hv
  exact hv

lemma first_kernelPN {t z : C.A} (hs : VBound p s c) (hr : VExact p (C.θ R) x)
    (ht : VBound p (C.θ t) a) (hz : first C s (R*z) t = 0) :
    VBound p (C.θ z) (c-x+a) := by
  rw [first,map_mul] at hz
  apply hr.cancel_left
  rw [eq_neg_of_add_eq_zero_left hz,show x + (c - x + a) = c+a by ring]
  exact (hs.mul ht).neg

lemma kernelPN {t z : C.A} (hs : VBound p s c) (hd : DerivAt C s c δ)
    (hx : 0 ≤ x) (hxc : x ≤ c) (hR : VExact p (C.θ R) x) (hT : R ∈ C.T)
    (h : Both C s (R*z) t) :
    VBound p (C.θ t) (max (x-δ) 0) ∧ VBound p (C.θ z) (c-x+max (x-δ) 0) := by
  obtain ⟨y,_,he⟩ := low_kernel C (hs.mono hxc) hx hR hT h.1
  have ht := (common_kernel C hR hd hxc (he.symm.trans h.2)).1
  exact ⟨ht,first_kernelPN hs hR ht h.1⟩

lemma second_kernelPN {t z : C.A} (hs : VBound p s c) (hd : DerivAt C s c δ)
    (hx : 0 ≤ x) (hxc : x ≤ c) (hR : VExact p (C.θ R) x) (hT : R ∈ C.T)
    (h : first C s (R*z) t = 0) (ht : VBound p (C.θ t) a) :
    VBound p (second C s (R*z) t) (min x (δ+a)) := by
  obtain ⟨y,_,he⟩ := low_kernel C (hs.mono hxc) hx hR hT h
  rw [he]
  simpa only [add_zero] using
    (hR.bound.mul (zero_bound C y)).neg.sub_min (hd.bound.mul ht)

lemma nextPN (hj : m j = m i+1) (hr : VExact p (C.atShift (m i) R) x) (hT : R ∈ C.T) :
    VExact p (C.atShift (m j) R) (p.val*x) := by
  rw [hj]
  simpa using next_weight hT hr 1

end OrderTriple.Column
end

/-
Reading the middle pair before the lower and upper single readings.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

variable {i j k : ι} {c d δ a b : ℝ}

def previousPN (r x c δ : ℝ) :=
  min (x + min 1 (c-r*x+max (r*x-δ) 0)/r) (c + min 1 (max (r*x-δ) 0)/r)
def risePay (r x c δ : ℝ) := previousPN r x c δ - x/2 + min (r*x) δ/r
def wingPay (r x c δ : ℝ) := risePay r x c δ + upper (1/r) (r*x) c δ/r

lemma read_previous (hs : VBound p s c) (hd : DerivAt C s c δ)
    (hx : 0 ≤ x) (hxc : p.val*x ≤ c) (hR : VExact p (C.atShift (m i) R) x) (hT : R ∈ C.T)
    (hj : m j = m i+1) (z t : C.A)
    (h : Both (rebase C (m j)) s (C.frob (m j) R * C.frob (m j) z) (C.frob (m j) t)) :
    VBound p (first (rebase C (m i)) s (C.frob (m i) R * C.frob (m i) z) (C.frob (m i) t))
      (previousPN p.val x c δ) := by
  have hd' : DerivAt (rebase C (m j)) s c δ := hd
  obtain ⟨ht,hz⟩ := kernelPN hs hd' (by positivity) hxc
    (nextPN (C:=C) hj hR hT) (source_mem C (m j) hT) h
  change VBound p (C.θ (C.frob (m i) R * C.frob (m i) z) + s*C.θ (C.frob (m i) t)) _
  rw [map_mul]
  exact (hR.bound.mul (shift_backPN (C:=C) (z:=z) hj hz)).add_min
    (hs.mul (shift_backPN (C:=C) (z:=t) hj ht))

lemma play_rise (hs : VBound p s c) (hd : DerivAt C s c δ) (hx : 0 ≤ x)
    (hxc : p.val*x ≤ c) (hR : VExact p (C.atShift (m i) R) x) (hT : R ∈ C.T)
    (hj : m j = m i+1) :
    Plays C s R m (Prism.bump (twice j) i)
      ((risePay p.val x c δ + 3*x/2)*threshold p (m i)) := by
  have hij : i ≠ j := fun e => by subst j; omega
  have hz : twice j i = 0 := by simp [twice,once,bump_other _ hij]
  have hh := iso_low (rebase C (m j)) (hs.mono hxc) (by positivity) hd.bound
    (nextPN (C:=C) hj hR hT) (source_mem C (m j) hT)
  have hh' : Plays C s R m (twice j) ((p.val*x+min (p.val*x) δ)*threshold p (m j)) :=
    hh.play
  have hl := hh'.step (i:=i) (b:=previousPN p.val x c δ) (by omega)
    (fun z t h => by
      rw [hz,tap_zero]
      exact read_previous hs hd hx hxc hR hT hj z t (tap_both (by simp [twice,once]) h))
  apply hl.lower
  rw [risePay,hj,threshold,threshold,pow_succ]
  have hp := p.prop.pos
  exact le_of_eq (by field_simp; ring)

lemma risePN (hs : VBound p s c) (hd : DerivAt C s c δ) (hx : 0 ≤ x)
    (hxc : p.val*x ≤ c) (hg : g ≤ risePay p.val x c δ) :
    CadencePN.rise.test C s x g := by
  intro F l e ι _ m q ht R hT hR
  subst C
  cases ht with
  | rise i j hi hj =>
    subst l
    have h := play_rise (C:=F) hs hd hx hxc hR hT hj
    apply h.lower
    rw [sum_order_step,sum_orders_two]
    linarith only [mul_le_mul_of_nonneg_right hg (threshold_pos p (m i)).le]

lemma wingPN (hs : VBound p s c) (hd : DerivAt C s c δ) (hx : 0 ≤ x)
    (hxc : p.val*x ≤ c) (hg : g ≤ wingPay p.val x c δ) :
    CadencePN.wing.test C s x g := by
  intro F l e ι _ m q ht R hT hR
  subst C
  cases ht with
  | wing i j k hi hj hk =>
    subst l
    have h := play_rise (C:=F) hs hd hx hxc hR hT hj
    have hij : j ≠ i := fun e => by subst j; omega
    have hki : k ≠ i := fun e => by subst k; omega
    have hkj : k ≠ j := fun e => by subst k; omega
    have hn := next (rebase F (m j)) hs hd (by positivity) hxc
      (nextPN (C:=F) hj hR hT) (source_mem F (m j) hT) 1
    have hp := hn.play (j:=k) (i:=j) (show m k = m j+1 by omega) h
      (by simp [bump_other _ hij,twice,once]) (by simp [bump_other _ hki,bump_other _ hkj,twice,once])
    refine hp.lower (le_trans (add_le_add
      (mul_le_mul_of_nonneg_right hg (threshold_pos p (m i)).le) le_rfl) ?_)
    rw [sum_order_step,sum_order_step,sum_orders_two,wingPay,pow_one,hj,threshold,threshold,pow_succ]
    have hp' := p.prop.pos
    exact le_of_eq (by field_simp; ring)

end OrderTriple.Column
end

/-
The two paired readings with transfer to the second higher pivot.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

variable {i j k : ι} {c d δ a b : ℝ}
def diagPN (r x δ : ℝ) := min (r*x) (δ+min 1 (r*max (x-δ) 0))

def doublePay (r x c δ : ℝ) :=
  min x δ + upper (1/r) x c δ + diagPN r x δ/r - x/2

lemma get_diagPN (hs : VBound p s c) (hd : DerivAt C s c δ)
    (hx : 0 ≤ x) (hxc : x ≤ c) (hxc' : p.val*x ≤ c)
    (hR : VExact p (C.atShift (m i) R) x) (hT : R ∈ C.T)
    (hj : m j = m i+1) :
    Test C s R m (Prism.bump (twice i) j) j (diagPN p.val x δ) := by
  intro z t h
  have hji : j ≠ i := fun e => by subst j; omega
  have hz : twice i j = 0 := by simp [twice,once,bump_other _ hji]
  have hb : Both (rebase C (m i)) s (C.frob (m i) R * C.frob (m i) z) (C.frob (m i) t) :=
    tap_both (by simp [bump_other _ hji.symm,twice,once]) h
  have hl := (kernelPN (C:=rebase C (m i)) (R:=C.frob (m i) R)
    hs hd hx hxc hR (source_mem C _ hT) hb).1
  have hu := shift_forwardPN (C:=C) (z:=t) hj hl
  have hf := h j 0 (by simp [hz])
  rw [tap_zero] at hf
  rw [bump_self,hz,zero_add,tap_one]
  exact second_kernelPN (C:=rebase C (m j)) (R:=C.frob (m j) R)
    hs hd (by positivity) hxc' (nextPN (C:=C) hj hR hT) (source_mem C _ hT) hf hu

lemma doublePN (hs : VBound p s c) (hd : DerivAt C s c δ)
    (hx : 0 ≤ x) (hxc' : p.val*x ≤ c) (hg : g ≤ doublePay p.val x c δ) :
    CadencePN.four.test C s x g := by
  have hxc := (le_mul_of_one_le_left hx (prime_gt p).le).trans hxc'
  intro F l e ι _ m q ht R hT hR
  subst C
  cases ht with
  | four i j hi hj =>
    subst l
    have hji : j ≠ i := fun e => by subst j; omega
    have hz : twice i j = 0 := by simp [twice,once,bump_other _ hji]
    have ha := iso_low (rebase F (m i)) (R:=F.frob (m i) R) (hs.mono hxc) hx hd.bound
      hR (source_mem F _ hT)
    have hn := next (rebase F (m i)) (R:=F.frob (m i) R) hs hd hx hxc
      hR (source_mem F _ hT) 1
    have h := hn.play (m:=m) (i:=i) hj ha.play (by simp [twice,once]) hz
    have ht := h.step (by simp [hz]) (get_diagPN (C:=F) hs hd hx hxc hxc' hR hT hj)
    refine ht.lower (le_trans (add_le_add
      (mul_le_mul_of_nonneg_right hg (threshold_pos p (m i)).le) le_rfl) ?_)
    rw [sum_order_step,sum_order_step,sum_orders_two,doublePay,pow_one,hj,threshold,threshold,pow_succ]
    have hp := p.prop.pos
    exact le_of_eq (by field_simp; ring)

end OrderTriple.Column
end

/-
One pair, a pair followed by a single, and two singles at weight zero.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

variable {i j k : ι} {c d δ a b : ℝ}

lemma single_pairPN (hs : VBound p s c) (hd : DerivAt C s c δ) (hx : 0 ≤ x)
    (hxc : x ≤ c) (hg : g ≤ min x δ) :
    CadencePN.two.test C s x g := by
  apply Two.testPN
  intro R hT hR
  exact ⟨_,_,iso_low C (hs.mono hxc) hx hd.bound hR hT,by linarith⟩

lemma pair_singlePN (hs : VBound p s c) (hd : DerivAt C s c δ) (hx : 0 ≤ x)
    (hxc : x ≤ c) (hg : g ≤ joint (1/p.val) x c δ) :
    CadencePN.three.test C s x g := by
  apply Three.testPN
  intro R hT hR
  refine ⟨_,_,_,iso_low C (hs.mono hxc) hx hd.bound hR hT,
    next C hs hd hx hxc hR hT 1,?_⟩
  rw [pow_one,add_comm x,add_sub_cancel_right,lower_plus_upper _ _ _ _ (by positivity)]
  exact hg

lemma transfer_twinPN (hs : VBound p s c) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hR : VExact p (C.atShift (m i) R) 0) (hj : m j = m i+1) :
    Test C s R m (once i) j c := by
  intro z t h
  have hji : j ≠ i := fun e => by subst j; omega
  have hh := h i 0 (by simp [once])
  rw [tap_zero] at hh
  have hl := first_kernelPN (C:=C) (R:=C.frob (m i) R) hs hR
    (zero_bound C (C.frob (m i) t)) hh
  rw [sub_zero,add_zero] at hl
  have hu := shift_forwardPN (C:=C) (z:=z) hj hl
  rw [show once i j = 0 by simp [once,bump_other _ hji],tap_zero]
  change VBound p (C.θ (C.frob (m j) R * C.frob (m j) z) + s*C.θ (C.frob (m j) t)) _
  rw [map_mul]
  have ht := (zero_bound C (C.frob (m j) R)).mul hu
  rw [zero_add] at ht
  exact (ht.mono (le_min hc' (le_mul_of_one_le_left hc (prime_gt p).le))).add
    ((hs.mul (zero_bound C _)).mono (le_add_of_nonneg_right le_rfl))

lemma twinPN (hs : VBound p s c) (hc : 0 ≤ c) (hc' : c ≤ 1) (hg : g ≤ c/p.val) :
    CadencePN.twin.test C s 0 g := by
  intro F l e ι _ m q ht R hT hR
  subst C
  cases ht with
  | twin i j hi hj =>
    subst l
    have hji : j ≠ i := fun e => by subst j; omega
    have ho : One (rebase F (m i)) s 0 0 := by
      intro z _ hz t u
      simpa only [min_eq_left hc,zero_div,add_zero] using iso_first (rebase F (m i)) hs hz t u
    have hx := (ho.play (m:=m) (i:=i) hT hR).step (by simp [once,bump_other _ hji])
      (transfer_twinPN (C:=F) hs hc hc' hR hj)
    refine hx.lower (le_trans (add_le_add
      (mul_le_mul_of_nonneg_right hg (threshold_pos p (m i)).le) le_rfl) ?_)
    rw [sum_order_step,sum_orders_one,hj,threshold,threshold,pow_succ]
    have hp := p.prop.pos
    exact le_of_eq (by field_simp; ring)

end OrderTriple.Column
end

/-
Integrating the affine readings on each orbit.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

def linearRead (a b w t : ℝ) := a*exp (-t)+b*w

lemma linearRead_value (a b w t : ℝ) : linearRead a b w t * exp t = a + b*(w*exp t) := by
  rw [linearRead,add_mul,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one,mul_assoc]

lemma amount_read {u v : ℝ} (a b w : ℝ) (hu : 0 < u) (hv : 0 < v) :
    amount u v (linearRead a b w) = a*(u⁻¹-v⁻¹) + (log v - log u)*(b*w) := by
  unfold amount linearRead
  have h : Continuous (fun t : ℝ => a*exp (-t)) := by fun_prop
  rw [intervalIntegral.integral_add (h.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg,integral_exp,exp_neg,exp_neg,exp_log hu,exp_log hv]

lemma segment_read {u v : ℝ} {m : CadencePN} (hw : 0 ≤ w) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ x, w*u ≤ x → x ≤ w*v → m.test F s x (a+b*x)) :
    Segment (m.test F s) w u v (linearRead a b w) := by
  refine ⟨by unfold linearRead; fun_prop,fun t ht => ?_⟩
  rw [linearRead_value]
  exact h _ (segment_range hw ht hu hv).1 (segment_range hw ht hu hv).2

lemma log_midPN : log (10/7) = log 2 + log 5 - log 7 := by
  rw [log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

lemma log_endPN : log (18/5) = log 2 + 2*log 3 - log 5 := by
  rw [log_div (by norm_num) (by norm_num),show (18:ℝ)=2*3^2 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat]

lemma base_upperPN : BPN .D ≤ 3 := by
  rw [BPN,log_midPN,log_endPN]
  linarith only [log_three_lt_d9,log_five_gt_d9,lxPN7.2]

lemma envelope2PN (hp : p.val = 2) (hs : VBound p s c) (hc : 3/4 ≤ c)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hg : g ≤ 1/2)
    (h : PlanPN F s .D w 1 p.val g) : PayPN F s .D w g := by
  refine ⟨⟨h⟩,fun r hr _ _ => ?_⟩
  have hb : scalarPN .D p = 143/180 := by
    norm_num [scalarPN,overlapPN,hp,intersection,LPN,MPN,HPN]
  have hl := hr.bound_iff.mp hs
  rw [hb,R_valPN]
  have ha := mul_le_mul_of_nonneg_right base_upperPN hw
  have ht := mul_nonneg (Mass.base_nonnegPS .D) hw
  constructor <;> linarith

lemma envelope3PN (hg : g ≤ 0) (h : PlanPN F s .D 0 1 p.val g) : PayPN F s .D 0 g := by
  refine ⟨⟨h⟩,fun r _ hr _ => ?_⟩
  have hs := scalar_nonnegPN .D p
  rw [R_valPN]
  constructor <;> linarith

end Neighbours
end
