import Conjectures.Goldbach.FnsIrreducibility.Proof028

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   PoleThree13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13.Three
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

def linearPay (p : Nat.Primes) (C u H : ℝ) : ℝ :=
  let M := -2*e p - 11/4*f p + 2*u
  M + (M - (e p - f p)) / (C/2 - 3*e p + 3*f p/4) * (H - 3*f p/4)

theorem four_pay (p : Nat.Primes) (C u : ℝ) (H : Fin 4 → ℝ)
    (h : ∑ i, H i = 3 * f p) :
    ∑ i, linearPay p C u (H i) = 4*(-2*e p - 11/4*f p + 2*u) := by
  unfold linearPay
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,h]
  norm_num
  ring

private theorem pay_eval {p : Nat.Primes} {C u H a : ℝ} (hc : 13 ≤ C)
    (hh : H - 3*f p/4 = (C/2 - 3*e p + 3*f p/4)*a) :
    linearPay p C u H =
      (-2*e p - 11/4*f p + 2*u) + (-3*e p - 7/4*f p + 2*u)*a := by
  have hn : C/2 - 3*e p + 3*f p/4 ≠ 0 := by
    linarith [e_nonneg p, f_nonneg p, ef_le p]
  dsimp only [linearPay]
  rw [hh,← mul_assoc,div_mul_cancel₀ _ hn]
  ring

theorem improved_pole {p : Nat.Primes} {t : PadicAlgCl p.val}
    {h d r w C u : ℝ}
    (ht : VExact p.val t h)
    (hd : VExact p.val (t^2-1) d) (hr : VExact p.val (t^2-9) r)
    (hw : VExact p.val ((t^2)^2+18*t^2-27) w)
    (hC : 26 ≤ C)
    (hp3 : p.val = 3) (hu : u = 1/3)
    (hA : d + 3*r = 6*e p-C+6*h) (hX : 2*w = 6*e p-C+6*h)
    {L : PadicAlgCl p.val} {l : ℝ} (hl : JExact L l (l-1))
    (eq : (t^2-1)*(t^2-9)^3 = L*(t^2)^3) :
    ∃ g : ℝ, Shape.hex.Local p 4 t g ∧ Shape.hex.Local p 4 (-t) g ∧
      correction C h ≤ fee p ∧ -C/2 ≤ h ∧
      linearPay p C u h ≤ g+g+2*correction C h := by
  have h13 : 13 ≤ C := by linarith
  have he3 : e p = 0 := by simp [e,hp3]
  have hf3 : f p = 1 := by simp [f,hp3]
  have hT : VExact p.val (t^2) (2*h) := by simpa only [Nat.cast_ofNat] using ht.pow 2
  have E := e_nonneg p
  have F := f_nonneg p
  have EF := ef_le p
  have hfee : fee p = e p / 2 := by unfold fee e; split <;> norm_num
  have alt : (h < 0 ∧ d = 2*h ∧ r = 2*h) ∨
      (f p < h ∧ d = 0 ∧ r = 2*f p) := by
    rcases lt_or_ge h 0 with h0 | h0
    · exact .inl ⟨h0,hd.unique (hT.sub_of_lt VExact.one.bound (by linarith)),
        hr.unique (hT.sub_of_lt (val_nine p).bound (by linarith))⟩
    have d0 : 0 ≤ d := hd.bound_iff.mp
      ((hT.bound.sub_min VExact.one.bound).mono (le_min (by linarith) le_rfl))
    have r0 : 0 ≤ r := hr.bound_iff.mp
      ((hT.bound.sub_min (val_nine p).bound).mono (le_min (by linarith) (by linarith)))
    have hf : f p < h := by linarith
    have rd := hd.unique (hT.sub_of_ne VExact.one (by linarith))
    have rr := hr.unique (hT.sub_of_ne (val_nine p) (by linarith))
    exact .inr ⟨hf,rd.trans (min_eq_right (by linarith)),rr.trans (min_eq_right (by linarith))⟩
  have hj := jet_plain hT hd hr hw hl eq
    (by rcases alt with ⟨_,h1,_⟩|⟨_,h1,_⟩ <;> linarith)
    (by rcases alt with ⟨_,_,h1⟩|⟨_,_,h1⟩ <;> linarith)
  let v := if h < 0 then (0:ℝ) else f p
  have hv : 0 ≤ v := by unfold v; split <;> linarith
  have hk : JExact (t^2) (2*h) (2*h-(1+v)) := by
    apply hj.mono
    rcases alt with ⟨hh,h1,h2⟩|⟨hh,h1,h2⟩ <;> unfold v <;> split <;> linarith
  have jt : JExact t h (h-((1+v)+e p)) := by
    have hh := hk.of_pow (DegreeSix.two p)
    rw [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    rw [← sub_sub]
    exact hh
  suffices ∃ g : ℝ, g ≤ -(f p/2) ∧
      g ≤ -f p/2 - (1+v+e p) + |h|/3 ∧ correction C h ≤ e p/2 ∧
      -C/2 ≤ h ∧ linearPay p C u h ≤ g+g+2*correction C h by
    obtain ⟨g,hg,hg',hc,hlo,hpay⟩ := this
    have pay : g ≤ min (-Shape.hex.vd p.val)
        (Shape.hex.vd p.val - Shape.hex.wild p.val - (1+v+e p) + |h|/Shape.hex.n) := by
      change g ≤ min (-(f p/2)) (f p/2 - f p - (1+v+e p) + |h|/((3:ℕ):ℝ))
      rw [Nat.cast_ofNat]
      exact le_min hg (by linarith)
    exact ⟨g,.inactive jt (by linarith) pay,.inactive jt.neg (by linarith) pay,
      hc.trans_eq hfee.symm,hlo,hpay⟩
  rcases alt with ⟨h0,hd',hr'⟩|⟨h0,hd',hr'⟩
  · have hc : correction C h = e p/2 := by
      rw [correction,min_eq_left h0.le]
      linarith
    rw [abs_of_neg h0,hc,show v = 0 from ite_eq_left h0,
      pay_eval (a := -1) h13 (by linarith)]
    exact ⟨-(f p/2),by linarith,by linarith,le_rfl,by linarith,by linarith⟩
  · have hc : correction C h = (e p - f p)/2 := by
      rw [correction,min_eq_right (by linarith)]
      linarith
    rw [abs_of_pos (by linarith : 0 < h),hc,show v = f p from ite_eq_right (by linarith),
      pay_eval (a := 1/3) h13 (by linarith)]
    refine ⟨-2*e p - 7/6*f p + 4/3*u,by linarith,?_,by linarith,by linarith,by linarith⟩
    linarith

end CubeprimeHeight.Binary13.Three
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   PairThree13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13.Three
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

private lemma cubicEquation {K : Type*} [Field K] {a b Y Z : K} (hb : b ≠ 0)
    (hC : a^6*b^2 = Z) (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*Y) :
    ((a/b)^2-1)*((a/b)^2-9)^3 * Z = -64*Y*((a/b)^2)^3 := by
  rw [← hA, ← hC]
  field_simp

private lemma squareEquation {K : Type*} [Field K] {t X Y Z : K} (h : X + Y = Z)
    (hA : (t^2-1)*(t^2-9)^3 * Z = -64*Y*(t^2)^3) :
    ((t^2)^2+18*t^2-27)^2 * Z = 64*X*(t^2)^3 := by
  linear_combination hA - 64*(t^2)^3 * h

private theorem local_at {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    {u : ℝ} (hC : 26 ≤ (z.natAbs.factorization p.val : ℝ))
    (hp3 : p.val = 3) (hu : u = 1/3)
    {t : PadicAlgCl p.val} (ht : t ≠ 0)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val) =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    let C : ℝ := z.natAbs.factorization p.val
    let H := padVal t
    ∃ g : ℝ, Shape.hex.Local p 4 t g ∧ Shape.hex.Local p 4 (-t) g ∧
      correction C H ≤ fee p ∧ -C/2 ≤ H ∧
      linearPay p C u H ≤ g+g+2*correction C H := by
  intro C H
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

  have sl : ∃ L : PadicAlgCl p.val, ∃ l : ℝ,
      JExact L l (l-1) ∧ (t^2-1)*(t^2-9)^3 = L*(t^2)^3 := by
    refine ⟨_, _, (j64.neg.mul_loss jA).div_loss jC, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff jC.val.ne]
    exact hA
  have hpz := (factor_pos p hz).mp (show 0 < (z.natAbs.factorization p.val : ℝ) by linarith)
  have ny := not_common p hyz.symm hpz
  have nx := not_common p hxz.symm hpz
  rw [Nat.factorization_eq_zero_of_not_dvd ny,Nat.cast_zero] at eqA
  rw [Nat.factorization_eq_zero_of_not_dvd nx,Nat.cast_zero] at eqX
  obtain ⟨L,l,hl,eq⟩ := sl
  exact improved_pole vt vd vr vw hC hp3 hu (by linarith only [eqA])
    (by linarith only [eqX]) hl eq

theorem pair {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    {u : ℝ} (hc : 26 ≤ (z.natAbs.factorization p.val : ℝ))
    (hp3 : p.val = 3) (hu : u = 1/3)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val))
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    ∃ g : ℝ, Shape.hex.Local p 4 (a/b) g ∧ Shape.hex.Local p 4 (-a/b) g ∧
      Shape.hex.padMin a b ≤ fee p ∧
      -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (a/b) ∧
      linearPay p (z.natAbs.factorization p.val) u (padVal (a/b)) ≤
        g+g+2*Shape.hex.padMin a b := by
  have ha : a ≠ 0 := by
    have hn := (DegreeSix.int_exact p (X := z) rfl h.hz).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1

  obtain ⟨g,hd,hg,hcap,hlo,hpay⟩ := local_at h p hc hp3 hu (div_ne_zero ha hb) (cubicEquation hb hC hA)
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vz := (DegreeSix.int_exact p (X := z) rfl h.hz).val
  rw [← hC] at vz
  have hv := ((va.pow 6).mul (vb.pow 2)).unique vz
  norm_num only [Nat.cast_ofNat] at hv
  have he : Shape.hex.padMin a b =
      correction (z.natAbs.factorization p.val) (padVal (a/b)) := by
    rw [Shape.padMin,correction,(va.div vb).padVal,Shape.n,Nat.cast_ofNat,
      show ((z.natAbs.factorization p.val:ℝ)-6*(padVal a-padVal b))/8 =
        padVal b by linarith only [hv],← min_add_add_right,sub_add_cancel,zero_add]
  rw [he,neg_div]
  exact ⟨g,hd,hg,hcap,hlo,hpay⟩

end CubeprimeHeight.Binary13.Three
end
end

/- FiniteThree13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee e f factor_pos not_common)
open Binary13

def thirdGain (p : Nat.Primes) : ℝ := (1/3) * f p

theorem sum_thirdGain : HasPrimeSum thirdGain ((1/3)*Real.log 3) :=
  HasPrimeSum.three.const_mul (1/3)

namespace Cover
variable {x y z : ℤ} (r : Cover y z)

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

private theorem atPoleThree (h : Frame23 x y z)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : 26 ≤ (z.natAbs.factorization p.val : ℝ)) (hp3 : p.val = 3) :
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * (cheapGain y p + (1/3)) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  have hz := (factor_pos p h.hz).mp (lt_of_lt_of_le (by norm_num) hp)
  have ny := not_common p h.yz.symm hz
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : ∃ g : ℝ,
      Shape.hex.Local p 4 (a i / b i) g ∧ Shape.hex.Local p 4 (-a i / b i) g ∧
      Shape.hex.padMin (a i) (b i) ≤ fee p ∧
      -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (a i / b i) ∧
      Three.linearPay p (z.natAbs.factorization p.val) ((1/3)) (padVal (a i / b i)) ≤
        g+g+2*Shape.hex.padMin (a i) (b i) := by
    apply Three.pair h p hp hp3 rfl
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled23 h i)
  choose d hd hn hf hh hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => d i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, b'⟩
    cases b'
    · simp only [aa,bb,D,Bool.false_eq_true,↓reduceIte,map_neg]
      refine ⟨hn i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i), ?_⟩
      simpa only [neg_div,padVal,norm_neg,a,b] using hh i
    · exact ⟨hd i,hf i,hh i⟩
  let C : ℝ := z.natAbs.factorization p.val
  let H := fun i => padVal (a i / b i)
  calc
    _ = ∑ i, Three.linearPay p C ((1/3)) (H i) := by
      rw [Three.four_pay p C _ H (r.rootVal p σ),Fintype.card_prod,Fintype.card_fin,
        Fintype.card_bool,cheapGain,Nat.factorization_eq_zero_of_not_dvd ny]
      push_cast
      unfold e f
      ring
    _ ≤ ∑ i, (d i + d i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D,aa,bb,Bool.false_eq_true,↓reduceIte,map_neg,a,b,pad_neg (p := p)]
      ring

theorem atRoughThree (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (hm : 26 ≤ (z.natAbs.factorization 3 : ℝ)) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p) ∧
        Fintype.card (Fin 4 × Bool) * (reducedGain y B (5/24) p + bonus13 (U+5/24) p + thirdGain p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  by_cases hp : p.val = 3
  · obtain ⟨d,hd,hs⟩ := r.atPoleThree h p σ (by rwa [hp]) hp
    refine ⟨d, fun i => ⟨(hd i).1,(hd i).2.1⟩,le_trans ?_ hs⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [reducedGain,thirdGain,bonus13,e,f,hp]
    norm_num
  simpa only [thirdGain,f,ite_eq_right hp,mul_zero,add_zero] using r.atRough13 h save p σ

end Cover
end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   PricePole13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Binary13.Three
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

private theorem payEval {p : Nat.Primes} {C u H a : ℝ} (hc : 13 ≤ C)
    (hh : H - 3*f p/4 = (C/2 - 3*e p + 3*f p/4)*a) :
    linearPay p C u H =
      (-2*e p - 11/4*f p + 2*u) + (-3*e p - 7/4*f p + 2*u)*a := by
  have hn : C/2 - 3*e p + 3*f p/4 ≠ 0 := by
    linarith [e_nonneg p, f_nonneg p, ef_le p]
  dsimp only [linearPay]
  rw [hh,← mul_assoc,div_mul_cancel₀ _ hn]
  ring

theorem priced_pole {p : Nat.Primes} {t : PadicAlgCl p.val}
    {h d r w C u : ℝ}
    (ht : VExact p.val t h)
    (hd : VExact p.val (t^2-1) d) (hr : VExact p.val (t^2-9) r)
    (hw : VExact p.val ((t^2)^2+18*t^2-27) w)
    (hC : 26 ≤ C)
    (hp3 : p.val = 3) (hu : u ≤ 1/2) (hprice : 24*u + 18 ≤ C)
    (hA : d + 3*r = 6*e p-C+6*h) (hX : 2*w = 6*e p-C+6*h)
    {L : PadicAlgCl p.val} {l : ℝ} (hl : JExact L l (l-1))
    (eq : (t^2-1)*(t^2-9)^3 = L*(t^2)^3) :
    ∃ g : ℝ, Shape.hex.Local p 4 t g ∧ Shape.hex.Local p 4 (-t) g ∧
      correction C h ≤ fee p ∧ -C/2 ≤ h ∧
      linearPay p C u h ≤ g+g+2*correction C h := by
  have h13 : 13 ≤ C := by linarith
  have he3 : e p = 0 := by simp [e,hp3]
  have hf3 : f p = 1 := by simp [f,hp3]
  have hT : VExact p.val (t^2) (2*h) := by simpa only [Nat.cast_ofNat] using ht.pow 2
  have E := e_nonneg p
  have F := f_nonneg p
  have EF := ef_le p
  have hfee : fee p = e p / 2 := by unfold fee e; split <;> norm_num
  have alt : (h < 0 ∧ d = 2*h ∧ r = 2*h) ∨
      (f p < h ∧ d = 0 ∧ r = 2*f p) := by
    rcases lt_or_ge h 0 with h0 | h0
    · exact .inl ⟨h0,hd.unique (hT.sub_of_lt VExact.one.bound (by linarith)),
        hr.unique (hT.sub_of_lt (val_nine p).bound (by linarith))⟩
    have d0 : 0 ≤ d := hd.bound_iff.mp
      ((hT.bound.sub_min VExact.one.bound).mono (le_min (by linarith) le_rfl))
    have r0 : 0 ≤ r := hr.bound_iff.mp
      ((hT.bound.sub_min (val_nine p).bound).mono (le_min (by linarith) (by linarith)))
    have hf : f p < h := by linarith
    have rd := hd.unique (hT.sub_of_ne VExact.one (by linarith))
    have rr := hr.unique (hT.sub_of_ne (val_nine p) (by linarith))
    exact .inr ⟨hf,rd.trans (min_eq_right (by linarith)),rr.trans (min_eq_right (by linarith))⟩
  have hj := jet_plain hT hd hr hw hl eq
    (by rcases alt with ⟨_,h1,_⟩|⟨_,h1,_⟩ <;> linarith)
    (by rcases alt with ⟨_,_,h1⟩|⟨_,_,h1⟩ <;> linarith)
  let v := if h < 0 then (0:ℝ) else f p
  have hv : 0 ≤ v := by unfold v; split <;> linarith
  have hk : JExact (t^2) (2*h) (2*h-(1+v)) := by
    apply hj.mono
    rcases alt with ⟨hh,h1,h2⟩|⟨hh,h1,h2⟩ <;> unfold v <;> split <;> linarith
  have jt : JExact t h (h-((1+v)+e p)) := by
    have hh := hk.of_pow (DegreeSix.two p)
    rw [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    rw [← sub_sub]
    exact hh
  suffices ∃ g : ℝ, g ≤ -(f p/2) ∧
      g ≤ -f p/2 - (1+v+e p) + |h|/3 ∧ correction C h ≤ e p/2 ∧
      -C/2 ≤ h ∧ linearPay p C u h ≤ g+g+2*correction C h by
    obtain ⟨g,hg,hg',hc,hlo,hpay⟩ := this
    have pay : g ≤ min (-Shape.hex.vd p.val)
        (Shape.hex.vd p.val - Shape.hex.wild p.val - (1+v+e p) + |h|/Shape.hex.n) := by
      change g ≤ min (-(f p/2)) (f p/2 - f p - (1+v+e p) + |h|/((3:ℕ):ℝ))
      rw [Nat.cast_ofNat]
      exact le_min hg (by linarith)
    exact ⟨g,.inactive jt (by linarith) pay,.inactive jt.neg (by linarith) pay,
      hc.trans_eq hfee.symm,hlo,hpay⟩
  rcases alt with ⟨h0,hd',hr'⟩|⟨h0,hd',hr'⟩
  · have hc : correction C h = e p/2 := by
      rw [correction,min_eq_left h0.le]
      linarith
    rw [abs_of_neg h0,hc,show v = 0 from ite_eq_left h0,
      payEval (a := -1) h13 (by linarith)]
    exact ⟨-(f p/2),by linarith,by linarith,le_rfl,by linarith,by linarith⟩
  · have hc : correction C h = (e p - f p)/2 := by
      rw [correction,min_eq_right (by linarith)]
      linarith
    rw [abs_of_pos (by linarith : 0 < h),hc,show v = f p from ite_eq_right (by linarith),
      payEval (a := 1/3) h13 (by linarith)]
    refine ⟨-2*e p - 7/6*f p + 4/3*u,by linarith,?_,by linarith,by linarith,by linarith⟩
    linarith

end CubeprimeHeight.Binary13.Three
end
end
