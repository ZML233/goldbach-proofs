import Conjectures.Goldbach.FctCube25.PNonunit
import Conjectures.Goldbach.FctCube25.PUnitOdd
import Conjectures.Goldbach.FctCube25.PUnitTwo
import Conjectures.Goldbach.FnsIrreducibility.Proof020

/- CheapThree -/
section
noncomputable section

namespace CubeprimeHeight
open CubeTwentyFive.Price OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {t : PadicAlgCl p.val}

def threeLoss (C h : ℝ) : ℝ := if C = 0 then 1 + 7*h/3 else 11/4

private def ThreeBound (s : Site p t) : Prop :=
  ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
    s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured - threeLoss s.C s.h ≤ d₁+d₂+2*s.common

variable (s : Site p t)

private theorem three_half (hp : p.val = 3) {D : ℝ}
    (hj : JExact (t^2) (2*s.h) (2*s.h-D)) : JExact t s.h (s.h-D) := by
  have hk := hj.of_pow (DegreeSix.two p)
  have h₂ : DegreeSix.w p = 0 := by simp [DegreeSix.w, hp]
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), h₂, sub_zero] at hk
  exact hk

private theorem three_inactive (hp : p.val = 3) {D G : ℝ}
    (hj : JExact t s.h (s.h-D)) (hD : 0 ≤ D) (hc : s.common ≤ 0)
    (hm : s.measured = 0) (hg : G ≤ -1/2)
    (hd : G ≤ -1/2-D+|s.h|/3)
    (hpay : -threeLoss s.C s.h ≤ G+G+2*s.common) : ThreeBound s := by
  have h : G ≤ min (-Shape.hex.vd p.val)
      (Shape.hex.vd p.val - Shape.hex.wild p.val - D + |s.h|/Shape.hex.n) := by
    change G ≤ min (-(f p/2)) (f p/2 - f p - D + |s.h|/((3:ℕ) : ℝ))
    rw [show f p = 1 by simp [f,hp], Nat.cast_ofNat]
    exact le_min (by linarith) (by linarith)
  refine ⟨G,G,.inactive hj hD h,.inactive hj.neg hD h,?_,?_⟩
  · simpa [fee,hp] using hc
  · rw [hm]
    linarith only [hpay]

private theorem three_inner_pay (hp : p.val = 3) (hh : s.h = 1)
    (hc : s.C = 0) (hd : s.d = 0) (hj : JExact t s.h (s.h-1)) : ThreeBound s := by
  have h₀ : 0 ≤ s.h := by linarith
  have hcom : s.common = -s.h/2 := by
    rw [Site.common, min_eq_right h₀, hc]
    ring
  have hm : s.measured = 0 := by simp [Site.measured, hd]
  apply three_inactive s hp (G := -3/2+s.h/3) hj (by norm_num) (by linarith) hm
  · linarith
  · rw [abs_of_nonneg h₀]
    linarith
  · rw [threeLoss,ite_eq_left hc]
    linarith

private theorem three_far_pay (hp : p.val = 3)
    (hd : s.d ≤ 2*s.h) (hr : s.r ≤ 2*s.h) (hw : -1 ≤ s.d+s.r-s.w)
    (hC : 0 < s.C) (hh : 5 ≤ |s.h|) (ha : s.A = 0)
    (hl : -1 ≤ 2*s.common) (hc : s.common ≤ 0) : ThreeBound s := by
  obtain ⟨L,l,hL,heq⟩ := s.slope
  have hj := jet_plain s.hT s.hd s.hr s.hw hL heq hd hr
  have ht := three_half s hp (D := 2) (hj.mono (by linarith only [hw]))
  have hm : s.measured = 0 := by simp [Site.measured, ha]
  apply three_inactive s hp (G := -(7/8)) ht (by norm_num) hc hm
  · norm_num
  · linarith only [hh]
  · rw [threeLoss,ite_eq_right hC.ne']
    linarith only [hl]

private theorem three_negative (hp : p.val = 3) (hh : s.h < 0) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hd : s.d = 2*s.h := (s.d_eq hh.ne).trans (min_eq_left (by linarith))
  have hr : s.r = 2*s.h := (s.r_eq (by linarith)).trans (min_eq_left (by linarith))
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hgap : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have hC : s.C = -2*s.h := by linarith [s.valA]
  have hw : s.w = 4*s.h := by linarith [s.valX]
  have hcom : s.common = 0 := by
    rw [Site.common,min_eq_left hh.le,hC]
    ring
  apply three_far_pay s hp hd.le hr.le (by linarith) hc _ ha (by linarith) hcom.le
  rw [abs_of_neg hh]
  linarith

private theorem three_positive_far (hp : p.val = 3) (hh : 1 < s.h) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hd : s.d = 0 := (s.d_eq (by linarith)).trans (min_eq_right (by linarith))
  have hr : s.r = 2*f p := (s.r_eq (by linarith)).trans (min_eq_right (by linarith))
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hgap : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have hC : s.C = 6*(s.h-1) := by linarith [s.valA]
  have hw : s.w = 3 := by linarith [s.valX]
  have hcom : s.common = -1/2 := by
    rw [Site.common,min_eq_right (by linarith : 0 ≤ s.h),hC]
    ring
  apply three_far_pay s hp (by linarith) (by linarith) (by linarith) hc _ ha
    (by linarith) (by linarith)
  rw [abs_of_pos (by linarith : 0 < s.h)]
  linarith

private theorem three_constant (p : Nat.Primes) {n : ℕ} {d : ℝ} (hn : n ≠ 0)
    (hv : VExact p.val (n : PadicAlgCl p.val) (d+1)) :
    JBound (n : PadicAlgCl p.val) d d := by
  have h := JExact.natCast (p := p.val) hn
  rw [h.val.unique hv] at h
  exact h.bound.mono (by linarith) (by linarith)

private theorem three_cube_jet (hp : p.val = 3) :
    JBound (27 : PadicAlgCl p.val) 3 3 := by
  have h3 : VExact p.val (3 : PadicAlgCl p.val) 1 := by
    simpa only [f, ite_eq_left hp] using val_three p
  have j3 : JBound (3 : PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p := p.val) 3
  rw [show (27 : PadicAlgCl p.val) = 3^3 by norm_num]
  refine ⟨by simpa only [Nat.cast_ofNat, mul_one] using (h3.pow 3).bound, fun j => ?_⟩
  have hj := (j.proxy h3.bound).pow 3
  rw [hj.der_iff (by norm_num)]
  have hd := (h3.coe.mul (h3.coe.pow 2)).bound.mul (j3.der j)
  norm_num [PadicComplex.coe_eq] at hd ⊢
  simpa only [map_ofNat] using hd

private theorem three_small (hp : p.val = 3) (h₀ : 0 < s.h) (h₁ : s.h < 1) :
    ThreeBound s := by
  obtain ⟨_,hc,hh,hr⟩ := s.three_inner hp h₀ h₁
  obtain ⟨W,heq,hW⟩ := s.square hc
  rw [show e p = 0 by simp [e,hp],sub_zero] at hW
  have j18 : JBound (18 : PadicAlgCl p.val) 1 1 := by
    have h := three_constant p (n := 18) (d := 1) (by decide) (by
      have hv := val_eighteen p
      norm_num [e,f,hp] at hv ⊢
      exact hv)
    simpa only [Nat.cast_ofNat] using h
  have j27 : JBound (27 : PadicAlgCl p.val) (9/4) (9/4) :=
    (three_cube_jet hp).mono (by norm_num) (by norm_num)
  have hj := w_jet (k := 9/4) s.ht s.hr heq hW (by linarith) h₀.le j18 (by linarith) j27
  have hd : s.d = 0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have hcom : s.common = -s.h/2 := by
    rw [Site.common, min_eq_right h₀.le, hc]
    ring
  apply three_inactive s hp (D := 3/4) (G := -1) (hj.mono (by linarith))
    (by norm_num) (by linarith) (by simp [Site.measured,hd]) (by norm_num)
  · rw [abs_of_pos h₀]
    linarith
  · rw [threeLoss,ite_eq_left hc]
    linarith

private theorem three_equal (hp : p.val = 3) (hh : s.h = 1) : ThreeBound s := by
  have h₀ : 0 < s.h := by linarith
  have hd : s.d = 0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hr := s.r_ge
  rw [hh,hf,min_self] at hr
  have hc : s.C = 0 := by
    rcases s.c_gap with h|h
    · exact h
    linarith [s.valA,(s.ca (by linarith)).1]
  apply three_inner_pay s hp hh hc hd
  rcases s.a_gap with ha|ha
  · have hr' : s.r = 2 := by linarith [s.valA]
    obtain ⟨W,heq,hW⟩ := s.square hc
    rw [he,sub_zero] at hW
    rw [hh]
    have ht := s.ht
    have hr2 := s.hr
    rw [hh] at ht
    rw [hr'] at hr2
    exact three_scaled hp ht hr2 heq hW
  · have hr' : 3 ≤ s.r := by linarith [s.valA]
    have hw := s.three_far hp (by linarith)
    obtain ⟨L,l,hL,heq⟩ := s.slope
    have hj := jet_nine s.hT s.hd s.hr s.hw hL heq (by linarith) (by linarith)
    have hdiff : JBound (t^2-9) 1 1 := hj.bound.mono (by linarith) (by linarith)
    have j9 : JBound (9 : PadicAlgCl p.val) 1 1 := by
      have h := three_constant p (n := 9) (d := 1) (by decide) (by
        have hv := val_nine p
        norm_num [hf] at hv ⊢
        exact hv)
      simpa only [Nat.cast_ofNat] using h
    have jt := hdiff.add j9
    rw [sub_add_cancel] at jt
    exact three_half s hp (D := 1) ((jt.exact s.hT).mono (by linarith))

private theorem three_target (hp : p.val = 3) (b : Bool) {u : PadicAlgCl p.val}
    (hd : 3 ≤ s.d) (h : JBound (u - Shape.ε b) s.d (s.d-1)) :
    Shape.hex.Local p 4 u (s.d * rate b - 1/2) := by
  have vd : Shape.hex.vd p.val = 1/2 := by
    change f p / 2 = _
    simp [f,hp]
  have wild : Shape.hex.wild p.val = 1 := by
    change f p = _
    simp [f,hp]
  refine Shape.Local.scaled b (s.d - if b then 9/4 else 3/4) (2/3) (rate b) h
    ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ (rate_le b) ?_
  · linarith
  · split <;> linarith
  · cases b <;> norm_num [Shape.depth, Shape.vf,vd,wild] <;> linarith
  · cases b <;> norm_num [Shape.depth, Shape.vf,vd,wild] <;> linarith
  · cases b <;> norm_num [rate,Shape.vf,vd] <;> linarith

private theorem three_active (hp : p.val = 3) (hh : s.h = 0)
    (ha : 0 < s.A) (hd : 3 ≤ s.d) (hj : JExact (t^2-1) s.d (s.d-1)) :
    ThreeBound s := by
  have hcom := s.common_zero hh
  have hfee : s.common ≤ fee p := by simp [hcom,fee,hp]
  have pay : 4/5*s.measured - threeLoss s.C s.h ≤
      (s.d*rate true - 1/2) + (s.d*rate false - 1/2) := by
    norm_num [Site.measured,ha,rate,threeLoss,s.c_zero hh,hh]
    linarith
  have h₂ := val_two p
  rw [show e p = 0 by simp [e,hp]] at h₂
  rcases hj.peel_sq_one h₂ (by linarith) (by linarith) with ⟨h,_⟩|⟨h,_⟩
  · rw [sub_zero] at h
    have hn : JBound (-t - Shape.ε false) s.d (s.d-1) := by
      rw [show -t - Shape.ε false = -(t-1) by simp [Shape.ε]; ring]
      exact h.neg.bound
    exact ⟨_,_,three_target s hp true hd h.bound,three_target s hp false hd hn,hfee,
      by linarith only [hcom,pay]⟩
  · rw [sub_zero] at h
    have hn : JBound (-t - Shape.ε true) s.d (s.d-1) := by
      rw [show -t - Shape.ε true = -(t+1) by simp [Shape.ε]; ring]
      exact h.neg.bound
    have ht : JBound (t - Shape.ε false) s.d (s.d-1) := by simpa [Shape.ε] using h.bound
    exact ⟨_,_,three_target s hp false hd ht,three_target s hp true hd hn,hfee,
      by linarith only [hcom,pay]⟩

private theorem three_unit (hp : p.val = 3) (hh : s.h = 0) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hc := s.c_zero hh
  have hr : s.r = 0 := by
    rw [s.r_eq (by linarith),min_eq_left (by linarith)]
    linarith
  rcases s.a_gap with ha|ha
  · have hd : s.d = 0 := by linarith [s.valA]
    obtain ⟨W,heq,hW⟩ := s.square hc
    rw [he,sub_zero] at hW
    have h18 : JBound (18 : PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p := p.val) 18
    have h27 : JBound (27 : PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p := p.val) 27
    have hj := w_jet (k := 0) s.ht s.hr heq hW (by linarith) hh.ge h18 (by linarith) h27
    have hcom := s.common_zero hh
    apply three_inactive s hp (D := 0) (G := -(1/2)) (hj.mono (by linarith))
      (by norm_num) hcom.le (by simp [Site.measured,hd]) (by norm_num)
    · rw [hh]
      norm_num
    · rw [threeLoss,ite_eq_left hc,hh,hcom]
      norm_num
  · have hd : 3 ≤ s.d := by linarith [s.valA]
    have hw : s.w = 0 := by linarith [s.valX,s.ax (by linarith)]
    obtain ⟨L,l,hL,heq⟩ := s.slope
    have hj := jet_one s.hT s.hd s.hr s.hw hL heq (by linarith) (by linarith)
    exact three_active s hp hh (by linarith) hd (hj.mono (by linarith))

theorem cheap_three (hp : p.val = 3) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured - threeLoss s.C s.h ≤ d₁+d₂+2*s.common := by
  rcases lt_trichotomy s.h 0 with hh|hh|hh
  · exact three_negative s hp hh
  · exact three_unit s hp hh
  rcases lt_trichotomy s.h 1 with h|h|h
  · exact three_small s hp hh h
  · exact three_equal s hp h
  · exact three_positive_far s hp h

end CubeprimeHeight
end
end

/- CheapTwo -/
section
noncomputable section

namespace CubeprimeHeight
open CubeTwentyFive.Price OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {t : PadicAlgCl p.val}

def SharpTwoPays (s : Site p t) : Prop :=
  ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
    s.common ≤ fee p ∧
    (4/5 : ℝ)*s.measured - (if 0 < s.A then 14/5 else 2) ≤ d₁+d₂+2*s.common

private theorem inactive_two (s : Site p t) (hp : p.val = 2) {D G : ℝ}
    (hj : JExact t s.h (s.h-D)) (hD : 0 ≤ D) (hG : G ≤ 0)
    (hg : G ≤ -D + |s.h|/3) (hc : s.common ≤ 1/2)
    (hpay : (4/5 : ℝ)*s.measured - (if 0 < s.A then 14/5 else 2) ≤ G+G+2*s.common) :
    SharpTwoPays s := by
  have h : G ≤ min (-Shape.hex.vd p.val)
      (Shape.hex.vd p.val - Shape.hex.wild p.val - D + |s.h|/Shape.hex.n) := by
    change G ≤ min (-(f p/2)) (f p/2 - f p - D + |s.h|/((3:ℕ) : ℝ))
    rw [show f p = 0 by simp [f,hp],Nat.cast_ofNat]
    exact le_min (by linarith) (by linarith)
  exact ⟨G,G,.inactive hj hD h,.inactive hj.neg hD h,by rw [fee,ite_eq_left hp]; exact hc,hpay⟩

private theorem nonunit_two (s : Site p t) (hp : p.val = 2) (hh : s.h ≠ 0) :
    SharpTwoPays s := by
  have he : e p = 1 := by simp [e,hp]
  have hf : f p = 0 := by simp [f,hp]
  have hd := s.d_eq hh
  have hr := s.r_eq (by rwa [hf])
  rw [hf,mul_zero] at hr
  have hdt : s.d ≤ 2*s.h := hd.trans_le (min_le_left _ _)
  have hrt : s.r ≤ 2*s.h := hr.trans_le (min_le_left _ _)
  have hd0 : s.d ≤ 0 := hd.trans_le (min_le_right _ _)
  have hr0 : s.r ≤ 0 := hr.trans_le (min_le_right _ _)
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hc' := s.c_gap.resolve_left hc.ne'
  have hw : s.d+s.r = s.w := by linarith [s.valA,s.valX]
  have hmin : min s.h 0 = s.d/2 := by
    rcases lt_or_gt_of_ne hh with h|h
    · rw [min_eq_left h.le,hd,min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h.le,hd,min_eq_right (by linarith)]
      ring
  have hcom : s.common = 1/2 := by
    rw [Site.common,hmin]
    linarith [s.valA]
  have hdepth : 3 ≤ |s.h| := by
    rcases lt_or_gt_of_ne hh with h|h
    · rw [min_eq_left (by linarith)] at hd hr
      rw [abs_of_neg h]
      linarith [s.valA]
    · rw [min_eq_right (by linarith)] at hd hr
      rw [abs_of_pos h]
      linarith [s.valA]
  obtain ⟨L,l,hL,eq⟩ := s.slope
  have hj := jet_plain s.hT s.hd s.hr s.hw hL eq hdt hrt
  have hk : JExact (t^2) (2*s.h) (2*s.h-1) := hj.mono (by linarith)
  have hv : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
    simpa only [Nat.cast_ofNat,he] using val_two p
  have ht := hk.of_pow hv
  rw [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  apply inactive_two s hp (D := 2) (G := -1)
    (ht.mono (by linarith)) (by norm_num) (by norm_num) (by linarith) hcom.le
  norm_num [Site.measured,ha,hcom]

private theorem shifted_one {d : ℝ} (he : VExact p.val (2 : PadicAlgCl p.val) 1)
    (hd : VExact p.val (t^2-1) d) (h : 2 ≤ d) :
    VBound p.val (t-1) 1 := by
  by_cases hz : t-1 = 0
  · rw [hz]
    exact VBound.zero
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) hz
  rw [hv.bound_iff]
  by_contra! h'
  have hv' := hv.add_of_lt he.bound (by linarith)
  have hm := hv.mul hv'
  rw [show (t-1)*(t-1+2)=t^2-1 by ring] at hm
  linarith [hd.unique hm]

private theorem shallow_two (s : Site p t) (hp : p.val = 2) (hh : s.h = 0)
    (ha : 0 < s.A) (hw : s.w = 3) (hd : 9/4 ≤ s.d) (hd' : s.d ≤ 3) (hr : s.d ≤ s.r) :
    SharpTwoPays s := by
  have h₂ : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [show e p = 1 by simp [e,hp]] using val_two p
  obtain ⟨L,l,hl,hL⟩ := s.slope
  have hz := jet_nine s.hT s.hd s.hr s.hw hl hL (by linarith) hr
  let m := min 2 (s.d+s.r-3)
  have hm : m ≤ 2 := min_le_left _ _
  have hm' : m ≤ s.d+s.r-3 := min_le_right _ _
  have hpos : 1 < m := lt_min (by norm_num) (by linarith)
  have h₉ : JBound (t^2-9) m (m-1) := hz.bound.mono (by linarith) (by linarith)
  have h₈ : JBound (8 : PadicAlgCl p.val) 3 (3-1) := by
    convert ((JExact.two_of h₂).pow_loss 3).bound using 1 <;> norm_num
  have h₁ := h₉.add (h₈.mono (by linarith) (by linarith))
  rw [show t^2-9+8=t^2-1 by ring] at h₁
  have hnear : VBound p.val (t-1) (m-1) :=
    (shifted_one h₂ s.hd (by linarith)).mono (by linarith)
  have hn : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
    simpa only [Nat.cast_ofNat] using h₂
  have hj := (h₁.peel_one hn (by norm_num) hnear hpos).add_min
    (JExact.one (p:=p.val)).bound
  rw [sub_add_cancel] at hj
  have ht : JExact t s.h (s.h-(2-m)) :=
    (hj.exact s.ht).mono (le_min (by linarith) (by linarith))
  have hc : s.common = 0 := by simp [Site.common,hh,s.c_zero hh]
  apply inactive_two s hp (D := 2-m) (G := m-2) ht (by linarith) (by linarith)
    (by rw [hh,abs_zero]; linarith) (by norm_num [hc])
  simp only [Site.measured,ha,↓reduceIte,hc]
  rcases le_total 2 (s.d+s.r-3) with h|h
  · rw [show m = 2 from min_eq_left h]
    linarith
  · rw [show m = s.d+s.r-3 from min_eq_right h]
    linarith

private theorem deep_line (hp : p.val = 2) (b : Bool) {d : ℝ} {u : PadicAlgCl p.val}
    (hd : 3 ≤ d) (hj : JBound (u - Shape.ε b) (d-1) (d-1-1)) :
    Shape.hex.Local p 4 u ((d-2)*rate b) := by
  have hv : Shape.hex.vd p.val = 0 := by norm_num [Shape.vd,Shape.wild,Shape.n,hp]
  have hw : Shape.hex.wild p.val = 0 := by norm_num [Shape.wild,Shape.n,hp]
  have hf : Shape.hex.vf p.val b = 0 := by simp [Shape.vf,hv]
  refine Shape.Local.scaled b (d-2) (2/3) (rate b) hj ?_ ?_ (by norm_num)
    (by norm_num) ?_ ?_ (rate_le b) ?_
  · linarith
  · linarith
  · rw [Shape.depth]; linarith
  · rw [Shape.depth]; linarith
  · rw [hf]; linarith

private theorem deep_two (s : Site p t) (hp : p.val = 2) (hh : s.h = 0)
    (ha : 0 < s.A) (hw : s.w = 3) (hd : 3 ≤ s.d) (hr : s.r = 3) :
    SharpTwoPays s := by
  have h₂ : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [show e p = 1 by simp [e,hp]] using val_two p
  obtain ⟨L,l,hl,hL⟩ := s.slope
  have hz := jet_one s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  have hj : JExact (t^2-1) s.d (s.d-1) := hz.mono (by linarith)
  have hc : s.common = 0 := by simp [Site.common,hh,s.c_zero hh]
  have hfee : s.common ≤ fee p := by norm_num [hc,fee,hp]
  have hpay : 4/5*s.measured - (if 0 < s.A then 14/5 else 2) ≤
      (s.d-2)*(rate true+rate false) := by
    simp only [Site.measured,ha,↓reduceIte]
    norm_num [rate]
    linarith
  rcases hj.peel_sq_one h₂ (by linarith) (by linarith) with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · have h₃ : JBound (-t - Shape.ε false) (s.d-1) (s.d-1-1) := by
      rw [show -t - Shape.ε false = -(t-1) by simp [Shape.ε]; ring]
      exact h₁.neg.bound
    exact ⟨_,_,deep_line hp true hd h₁.bound,deep_line hp false hd h₃,hfee,by linarith⟩
  · have h₃ : JBound (-t - Shape.ε true) (s.d-1) (s.d-1-1) := by
      rw [show -t - Shape.ε true = -(t+1) by simp [Shape.ε]; ring]
      exact h₁.neg.bound
    have h₄ : JBound (t - Shape.ε false) (s.d-1) (s.d-1-1) := by
      simpa [Shape.ε] using h₁.bound
    exact ⟨_,_,deep_line hp false hd h₄,deep_line hp true hd h₃,hfee,by linarith⟩

theorem site_two_sharp (s : Site p t) (hp : p.val = 2) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧
      (4/5 : ℝ)*s.measured - (if 0 < s.A then 14/5 else 2) ≤ d₁+d₂+2*s.common := by
  by_cases hh : s.h = 0
  · have he : e p = 1 := by simp [e,hp]
    have hc := s.c_zero hh
    have hA := s.valA
    have hX := s.valX
    rcases s.a_gap with ha|ha
    · have hd : s.d = 3/2 := by rcases s.dr with h|h|h <;> linarith
      have hr : s.r = 3/2 := by linarith
      obtain ⟨W,heq,hw⟩ := s.square hc
      have h₂ := val_two p
      rw [he] at hw h₂
      have ht : JExact t 0 (0-1) := w_jet_two (by rw [← hh]; exact s.ht)
        (by rw [← hd]; exact s.hd) (by rw [← hr]; exact s.hr) heq h₂ hw
      have hcom : s.common = 0 := by simp [Site.common,hh,hc]
      apply inactive_two s hp (D := 1) (G := -1) (by rwa [hh]) (by norm_num)
        (by norm_num) (by norm_num [hh]) (by norm_num [hcom])
      norm_num [Site.measured,ha,hcom]
    have ha' : 0 < s.A := by linarith
    have hx := s.ax ha'
    have hw : s.w = 3 := by linarith
    rcases s.dr with h|h|h
    · exact shallow_two s hp hh ha' hw (by linarith) (by linarith) (by linarith)
    · exact shallow_two s hp hh ha' hw (by linarith) (by linarith) (by linarith)
    · exact deep_two s hp hh ha' hw (by linarith) (by linarith)
  exact nonunit_two s hp hh

theorem site_two_cheap (s : Site p t) (hp : p.val = 2) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧
      (4/5 : ℝ)*s.measured - (if 0 < s.A then 16/5 else 2) ≤ d₁+d₂+2*s.common := by
  obtain ⟨d₁,d₂,h₁,h₂,hc,h⟩ := site_two_sharp s hp
  refine ⟨d₁,d₂,h₁,h₂,hc, le_trans (sub_le_sub_left ?_ _) h⟩
  split <;> norm_num

end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   CheapLocal with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

private lemma gapMul (k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    k * (n : ℝ) = 0 ∨ k ≤ k * (n : ℝ) := by
  rcases gap n with h|h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (le_mul_of_one_le_right hk h)

private lemma gapPrime (p : Nat.Primes) {m n : ℕ} (hmn : m.Coprime n)
    (hm : 0 < m) {k : ℝ} (hk : 0 ≤ k)
    (h : 0 < k * (m.factorization p.val : ℝ)) :
    (n.factorization p.val : ℝ) = 0 := by
  have hd := (factor_pos p hm).mp (pos_of_mul_pos_right h hk)
  exact_mod_cast Nat.factorization_eq_zero_of_not_dvd (not_common p hmn hd)

private lemma cubicEquation {K : Type*} [Field K] {a b Y Z : K} (hb : b ≠ 0)
    (hC : a^6*b^2 = Z) (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*Y) :
    ((a/b)^2-1)*((a/b)^2-9)^3 * Z = -64*Y*((a/b)^2)^3 := by
  rw [← hA, ← hC]
  field_simp

private lemma squareEquation {K : Type*} [Field K] {t X Y Z : K} (h : X + Y = Z)
    (hA : (t^2-1)*(t^2-9)^3 * Z = -64*Y*(t^2)^3) :
    ((t^2)^2+18*t^2-27)^2 * Z = 64*X*(t^2)^3 := by
  linear_combination hA - 64*(t^2)^3 * h

private lemma padCommon {p : Nat.Primes} {a b : PadicAlgCl p.val} (ha : a ≠ 0)
    (hb : b ≠ 0) {C : ℝ} (hc : VExact p.val (a^6*b^2) C)
    (s : Site p (a/b)) (hsc : s.C = C) :
    Shape.hex.padMin a b = s.common := by
  have va : VExact p.val a (padVal a) := VExact.of_log ha
  have vb : VExact p.val b (padVal b) := VExact.of_log hb
  have h₁ := ((va.pow 6).mul (vb.pow 2)).unique hc
  have h₂ := s.ht.unique (va.div vb)
  norm_num only [Nat.cast_ofNat] at h₁

  have h₃ : (s.C - 6*s.h)/8 = padVal b := by linarith
  change (2 / ((3 : ℕ) : ℝ)) * min (padVal a) (padVal b) = _
  rw [Site.common, h₃, h₂, Nat.cast_ofNat, ← min_add_add_right, sub_add_cancel, zero_add]

private lemma gap_full (p : Nat.Primes) {n : ℕ} (hn : Full 25 n) :
    (n.factorization p.val : ℝ) = 0 ∨ 25 ≤ (n.factorization p.val : ℝ) := by
  by_cases hd : p.val ∣ n
  · exact Or.inr (by exact_mod_cast hn p.val p.property hd)
  · exact Or.inl (by rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero])

private lemma constructSite {x y z : ℤ} (h : Frame x y z) (p : Nat.Primes)
    {t : PadicAlgCl p.val} (ht : t ≠ 0)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val) =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    ∃ s : Site p t, s.A = 3 * (y.natAbs.factorization p.val : ℝ) ∧
      VExact p.val (z : PadicAlgCl p.val) s.C := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,he,full⟩ := h
  have he' : (x : PadicAlgCl p.val)^2 + (y : PadicAlgCl p.val)^3 =
      (z : PadicAlgCl p.val) := by exact_mod_cast he
  have hX := squareEquation he' hA

  have jA := (DegreeSix.int_exact p (X := y) rfl hy).pow_loss 3
  have jC := DegreeSix.int_exact p (X := z) rfl hz
  have jX := (DegreeSix.int_exact p (X := x) rfl hx).pow_loss 2
  have j64 : JExact (64 : PadicAlgCl p.val) (6 * e p) (6 * e p - 1) := by
    convert (JExact.two_of (val_two p)).pow_loss 6 using 1
    norm_num
  norm_num only [Nat.cast_ofNat] at jA jX
  have vt : VExact p.val t (padVal t) := VExact.of_log ht
  have va := ((j64.neg.mul_loss jA).val.mul ((vt.pow 2).pow 3))
  have vx := ((j64.mul_loss jX).val.mul ((vt.pow 2).pow 3))
  rw [← hA] at va
  rw [← hX] at vx

  obtain ⟨hd, hr⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp va.ne).1
  have hw := (mul_ne_zero_iff.mp vx.ne).1
  have nr : t^2-9 ≠ 0 := fun heq ↦ hr (by rw [heq, zero_pow (by decide : 3 ≠ 0)])
  have nw : (t^2)^2+18*t^2-27 ≠ 0 := fun heq ↦ hw (by rw [heq, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨d,vd⟩ := VExact.exists (p:=p.val) hd
  obtain ⟨r,vr⟩ := VExact.exists (p:=p.val) nr
  obtain ⟨w,vw⟩ := VExact.exists (p:=p.val) nw
  have eqA := ((vd.mul (vr.pow 3)).mul jC.val).unique va
  have eqX := ((vw.pow 2).mul jC.val).unique vx
  norm_num only [Nat.cast_ofNat] at eqA eqX

  refine ⟨{
    h := padVal t
    d := d
    r := r
    w := w
    A := 3 * (y.natAbs.factorization p.val : ℝ)
    C := z.natAbs.factorization p.val
    X := 2 * (x.natAbs.factorization p.val : ℝ)
    a_gap := gapMul 3 (by norm_num) _
    c_gap := gap_full p full
    x_gap := gapMul 2 (by norm_num) _
    ax := ?_
    ca := ?_
    ht := vt
    hd := vd
    hr := vr
    hw := vw
    valA := by linarith only [eqA]
    valX := by linarith only [eqX]
    slope := ?_
    square := ?_ }, rfl, jC.val⟩
  · intro hpos
    rw [gapPrime p hxy.symm (by omega) (by norm_num) hpos, mul_zero]
  · intro hpos
    have hd := (factor_pos p hz).mp hpos
    simp only [Nat.factorization_eq_zero_of_not_dvd (not_common p hyz.symm hd),
      Nat.factorization_eq_zero_of_not_dvd (not_common p hxz.symm hd), Nat.cast_zero, mul_zero,
      and_self]
  ·
    refine ⟨_, _, (j64.neg.mul_loss jA).div_loss jC, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff jC.val.ne]
    exact hA
  ·
    intro hzero
    have vz := jC.val
    rw [hzero] at vz

    have vz' : VExact p.val ((z : PadicAlgCl p.val)^25) 0 := by
      simpa only [mul_zero] using vz.pow 25
    apply get_W (x:=x*z^12) ht vz'
    rw [Int.cast_mul,Int.cast_pow,show t^4 = (t^2)^2 by ring]
    linear_combination (z : PadicAlgCl p.val)^24 * hX

def rootLoss (y : ℤ) (p : Nat.Primes) (C H : ℝ) : ℝ :=
  if p.val = 2 then (if p.val ∣ y.natAbs then 16/5 else 2)
  else if p.val = 3 then threeLoss C H else 0

def CheapPair (y z : ℤ) (p : Nat.Primes) (a b : PadicAlgCl p.val) : Prop :=
  ∃ d e : ℝ, Shape.hex.Local p 4 (a / b) d ∧ Shape.hex.Local p 4 (-a / b) e ∧
    Shape.hex.padMin a b ≤ fee p ∧
    -(z.natAbs.factorization p.val : ℝ) / 2 ≤ padVal (a/b) ∧
    (4/5 : ℝ) * credit y p (a / b) - rootLoss y p (z.natAbs.factorization p.val) (padVal (a/b))
      ≤ d + e + 2 * Shape.hex.padMin a b

private theorem payment {y : ℤ} (hy : 0 < y.natAbs) {p : Nat.Primes}
    {t : PadicAlgCl p.val} (s : Site p t) (hs : s.A = 3*(y.natAbs.factorization p.val : ℝ)) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured-rootLoss y p s.C s.h ≤ d₁+d₂+2*s.common := by
  by_cases h2 : p.val = 2
  · have he : 0 < s.A ↔ p.val ∣ y.natAbs := by
      rw [hs,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3),factor_pos p hy]
    simpa only [rootLoss,ite_eq_left h2,he] using site_two_cheap s h2
  by_cases h3 : p.val = 3
  · rw [rootLoss,ite_eq_right h2,ite_eq_left h3]
    exact cheap_three s h3
  have hi : s.Pays := by
    by_cases hh : s.h = 0
    · exact s.unit_odd hh h2
    · exact s.nonunit hh
  simpa only [Site.Pays,loss,rootLoss,ite_eq_right h2,ite_eq_right h3] using hi

theorem cheapPair {x y z : ℤ} (h : Frame x y z) (p : Nat.Primes)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val))
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    CheapPair y z p a b := by
  have ha : a ≠ 0 := by
    have hn := (DegreeSix.int_exact p (X := z) rfl h.hz).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1
  obtain ⟨s,hs,vz⟩ := constructSite h p (div_ne_zero ha hb) (cubicEquation hb hC hA)
  have hm : s.measured = credit y p (a/b) := by
    have vd : padVal ((a/b)^2-1) = s.d := s.hd.log_eq
    simp only [Site.measured, credit, hs, vd, factor_pos p h.hy,
      mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3)]
  have hCz := vz.unique (DegreeSix.int_exact p (X := z) rfl h.hz).val
  have htv := s.ht.padVal
  rw [← hC] at vz
  have hc := padCommon ha hb vz s rfl
  obtain ⟨d₁,d₂,h₁,h₂,h₃,h₄⟩ := payment h.hy s hs
  refine ⟨d₁,d₂,h₁,by rw [neg_div]; exact h₂, ?_, ?_, ?_⟩
  · rwa [hc]
  · rw [htv, ← hCz]
    rcases lt_or_ge s.h 0 with hh | hh
    · have hd : s.d = 2*s.h := (s.d_eq hh.ne).trans (min_eq_left (by linarith))
      have hr : s.r = 2*s.h :=
        (s.r_eq (by linarith [f_nonneg p])).trans (min_eq_left (by linarith [f_nonneg p]))
      linarith [s.valA, s.nonneg.1, e_nonneg p]
    · linarith [s.nonneg.2.1]
  · rwa [hc, ← hm, htv, ← hCz]

end CubeprimeHeight
end
end
