import Conjectures.Goldbach.FnsIrreducibility.Proof044

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   RichRate13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Rich13
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real Cyclic.Shape
open CubeTwentyFive.Price
open FNSBridge.Joint (once repeated once_exact once_mul)
set_option maxHeartbeats 650000 in

def rate (p : Nat.Primes) (y : ℤ) : ℝ :=
  if y.natAbs.factorization p.val = 1 then 0.80076 else 0.89676
set_option maxHeartbeats 650000 in

private theorem score_lower {u i d : ℝ} (hu : 0 < u) (hi : 0 ≤ i)
    (hd : 0 ≤ d*(2*1-d))
    (h8 : (1+i*3/2)^8 * u ≤ 4^4 * (d*(2*1-d))^4) :
    i ≤ score 4 (log u / 4) 1 d := by
  have he : exp (-(log u / 4) / 2) ^ 8 = u⁻¹ := by
    rw [← Real.exp_nat_mul,show (8:ℕ)*(-(log u / 4) / 2) = -log u by push_cast;ring,
      Real.exp_neg,Real.exp_log hu]
  have hp : 1+i*3/2 ≤ exp (-(log u / 4) / 2) * sqrt 4 * sqrt (d*(2*1-d)) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow,mul_pow,he,show (8:ℕ) = 2*4 by decide,pow_mul (sqrt _),pow_mul (sqrt _),
      Real.sq_sqrt (by norm_num),Real.sq_sqrt hd,mul_assoc,← div_eq_inv_mul]
    exact (le_div_iff₀ hu).mpr h8
  rw [score, le_div_iff₀ (by norm_num)]
  linarith only [hp]
set_option maxHeartbeats 650000 in

private theorem target {p : Nat.Primes} {t : PadicAlgCl p.val} {m d i : ℝ}
    (h3 : p.val ≠ 3) (s : Bool)
    (h : JBound (t - ε s) m (m-1)) (hm : 3 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfit : m*d ≤ m-1) (hr : i ≤ score 4 (hex.weightLog s) 1 d) :
    hex.Local p 4 t (m*i) := by
  have hf : hex.vd p.val = 0 := by simp [vd,wild,Shape.n,h3]
  have hw : hex.wild p.val = 0 := by simp [wild,Shape.n,h3]
  have hz : hex.vf p.val s = 0 := by cases s <;> simp [vf,vd,wild,Shape.n,h3]
  apply Local.scaled s m d i h _ _ hd hd' _ _ hr
  · linarith
  · linarith
  · linarith
  · unfold depth; linarith
  · unfold depth; linarith
set_option maxHeartbeats 650000 in

theorem pay {p : Nat.Primes} {t : PadicAlgCl p.val} {m : ℝ}
    (y : ℤ) (h2 : p.val ≠ 2) (h3 : p.val ≠ 3)
    (hm : m = 3 * (y.natAbs.factorization p.val : ℝ)) (hp : 3 ≤ m)
    (hj : JExact (t^2-1) m (m-1)) :
    ∃ a b : ℝ, hex.Local p 4 t a ∧ hex.Local p 4 (-t) b ∧ rate p y * m ≤ a+b := by
  have ht : ∃ d i j : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ m*d ≤ m-1 ∧
      i ≤ score 4 (hex.weightLog true) 1 d ∧ j ≤ score 4 (hex.weightLog false) 1 d ∧
      rate p y = i+j := by
    unfold rate
    split
    · refine ⟨2/3,0.546,0.25476,by norm_num,by norm_num,by linarith,?_,?_,by norm_num⟩
      · exact score_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact score_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    next hn =>
      have hpos : 1 ≤ y.natAbs.factorization p.val := by
        exact_mod_cast (show (1:ℝ) ≤ y.natAbs.factorization p.val by linarith)
      have htwo : (2:ℝ) ≤ y.natAbs.factorization p.val := by
        exact_mod_cast (show 2 ≤ y.natAbs.factorization p.val by omega)
      refine ⟨5/6,0.601,0.29576,by norm_num,by norm_num,by linarith,?_,?_,by norm_num⟩
      · exact score_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact score_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d,i,j,hd,hd',hfit,hi,hj',hk⟩ := ht
  have hv := val_two p
  rw [show CubeTwentyFive.Price.e p = 0 by simp [CubeTwentyFive.Price.e,h2]] at hv
  rcases hj.peel_sq_one hv (by linarith) (by linarith) with ⟨h₁,_⟩|⟨h₁,_⟩
  · simp only [sub_zero] at h₁
    have hn : JBound (-t - ε false) m (m-1) := by
      rw [show -t - ε false = -(t-1) by simp [ε]; ring]
      exact h₁.neg.bound
    exact ⟨_,_,target h3 true h₁.bound hp hd hd' hfit hi,
      target h3 false hn hp hd hd' hfit hj',by rw [hk];exact le_of_eq (by ring)⟩
  simp only [sub_zero] at h₁
  have hn : JBound (-t - ε true) m (m-1) := by
    rw [show -t - ε true = -(t+1) by simp [ε]; ring]
    exact h₁.neg.bound
  have hp' : JBound (t - ε false) m (m-1) := by simpa [ε] using h₁.bound
  exact ⟨_,_,target h3 false hp' hp hd hd' hfit hj',target h3 true hn hp hd hd' hfit hi,
    by rw [hk];exact le_of_eq (by ring)⟩

end CubeprimeHeight.Rich13
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   RichPair13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight.Rich13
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

private theorem near_one {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    (h2 : p.val ≠ 2) (h3 : p.val ≠ 3) (hdy : p.val ∣ y.natAbs)
    {t : PadicAlgCl p.val} (ht : t ≠ 0) (htd : 0 < credit y p t)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val) =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    padVal t = 0 ∧ ∃ a b : ℝ, Shape.hex.Local p 4 t a ∧ Shape.hex.Local p 4 (-t) b ∧
      rate p y * credit y p t ≤ a+b := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,he,_⟩ := h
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

  rw [credit,ite_eq_left hdy,vd.padVal] at htd ⊢
  have he2 : e p = 0 := by simp [e,h2]
  have ht0 : padVal t = 0 := by
    have hT := vt.pow 2
    rw [Nat.cast_ofNat] at hT
    by_contra hn
    have hh := vd.unique (hT.sub_of_ne VExact.one (mul_ne_zero (by norm_num) hn))
    exact htd.not_ge (hh.trans_le (min_le_right ..))
  have h8 : VExact p.val (8 : PadicAlgCl p.val) 0 := by
    have hh := (val_two p).pow 3
    rw [he2,mul_zero] at hh
    norm_num at hh
    exact hh
  have hr0 : r = 0 := by
    have hh := vd.sub_of_ne h8 htd.ne'
    rw [show t^2-1-8=t^2-9 by ring,min_eq_right htd.le] at hh
    exact vr.unique hh
  rw [Nat.factorization_eq_zero_of_not_dvd (not_common p hyz hdy),Nat.cast_zero,he2,ht0] at eqA eqX
  rw [Nat.factorization_eq_zero_of_not_dvd (not_common p hxy.symm hdy),Nat.cast_zero] at eqX
  have hd' : d = 3 * (y.natAbs.factorization p.val : ℝ) := by linarith only [eqA,hr0]
  have hw' : w = 0 := by linarith only [eqX]
  obtain ⟨L,l,hl,eq⟩ := sl
  have vT := vt.pow 2
  rw [Nat.cast_ofNat,ht0,mul_zero] at vT
  have hj := jet_one vT vd vr vw hl eq htd.le (by linarith)
  have ha : (1:ℝ) ≤ y.natAbs.factorization p.val := by
    exact_mod_cast p.property.factorization_pos_of_dvd hy.ne' hdy
  exact ⟨ht0,pay y h2 h3 hd' (by linarith) (hj.mono (by linarith))⟩

def Pair (y z : ℤ) (p : Nat.Primes) (a b : PadicAlgCl p.val) : Prop :=
  ∃ d e : ℝ, Shape.hex.Local p 4 (a / b) d ∧ Shape.hex.Local p 4 (-a / b) e ∧
    Shape.hex.padMin a b ≤ fee p ∧
    -(z.natAbs.factorization p.val : ℝ) / 2 ≤ padVal (a/b) ∧
    rate p y * credit y p (a/b) ≤ d + e + 2 * Shape.hex.padMin a b

theorem pair {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    (h2 : p.val ≠ 2) (h3 : p.val ≠ 3) (hdy : p.val ∣ y.natAbs)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val))
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    Pair y z p a b := by
  obtain ⟨d,g,hd,hg,hc,hlo,hpay⟩ := cheapPair23 h p a b hb hC hA
  have hz0 := Nat.factorization_eq_zero_of_not_dvd (not_common p h.yz hdy)
  rcases le_or_gt (credit y p (a/b)) 0 with hn|hp
  · refine ⟨d,g,hd,hg,hc,hlo,?_⟩
    simp only [hz0,Nat.cast_zero,rootLoss23,rootLoss,ite_eq_right h2,ite_eq_right h3] at hpay
    norm_num at hpay
    unfold rate
    split <;> linarith
  have ha : a ≠ 0 := by
    have hn := (DegreeSix.int_exact p (X := z) rfl h.hz).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1
  obtain ⟨ht0,u,v,hu,hv,hh⟩ := near_one h p h2 h3 hdy (div_ne_zero ha hb) hp
    (cubicEquation hb hC hA)
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vz := (DegreeSix.int_exact p (X := z) rfl h.hz).val
  rw [← hC,hz0,Nat.cast_zero] at vz
  have he := ((va.pow 6).mul (vb.pow 2)).unique vz
  norm_num only [Nat.cast_ofNat] at he
  rw [(va.div vb).padVal] at ht0
  have hm : Shape.hex.padMin a b = 0 := by
    rw [Shape.padMin,show padVal a = 0 by linarith,show padVal b = 0 by linarith,min_self,mul_zero]
  rw [← neg_div] at hv
  exact ⟨u,v,hu,hv,hc,hlo,by rw [hm];linarith only [hh]⟩

end CubeprimeHeight.Rich13
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   RichFinite13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee credit e val_two not_common f val_three)

open FNSBridge.Joint
namespace Rich13

def extra (y : ℤ) (p : Nat.Primes) : ℝ :=
  0.000285*(y.natAbs.factorization p.val : ℝ) +
    0.036*((repeated y.natAbs).factorization p.val : ℝ)

theorem sum_extra (y : ℤ) : HasPrimeSum (extra y)
    (0.000285*Real.log y.natAbs + 0.036*Real.log (repeated y.natAbs)) :=
  ((HasPrimeSum.factorization _).const_mul _).add ((HasPrimeSum.factorization _).const_mul _)

private theorem valuation {n : ℕ} (hn : 0 < n) (p : Nat.Primes) :
    n.factorization p.val =
      (once n).factorization p.val + (repeated n).factorization p.val := by
  have hd := Nat.pos_of_dvd_of_pos (once_dvd n) hn
  have hr := Nat.pos_of_dvd_of_pos (show repeated n ∣ n from
    ⟨_,(once_mul n).trans (mul_comm _ _)⟩) hn
  conv_lhs => rw [once_mul n,Nat.factorization_mul hd.ne' hr.ne',Finsupp.add_apply]

theorem allowance {y : ℤ} (hy : 0 < y.natAbs) (p : Nat.Primes) :
    (Fintype.card (Fin 4 × Bool):ℝ) * (0.3*(y.natAbs.factorization p.val : ℝ)+extra y p)
      ≤ rate p y * (3*(y.natAbs.factorization p.val : ℝ)) := by
  have hv := valuation hy p
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold rate extra
  push_cast
  split
  · next hh =>
      have hd := (once_exact hy.ne' p.val p.property).mp hh
      have hp := p.property.factorization_pos_of_dvd
        (Nat.pos_of_dvd_of_pos (once_dvd _) hy).ne' hd
      rw [show (repeated y.natAbs).factorization p.val = 0 by omega,Nat.cast_zero]
      linarith
  have hle : ((repeated y.natAbs).factorization p.val:ℝ) ≤ y.natAbs.factorization p.val := by
    exact_mod_cast (show (repeated y.natAbs).factorization p.val ≤ y.natAbs.factorization p.val by omega)
  linarith

def value (y : ℤ) (B : ℕ) (U T : ℝ) (p : Nat.Primes) : ℝ :=
  reducedGain y B (5/24) p + bonus13 (U+5/24) p + T*f p + extra y p

theorem sum_value (y : ℤ) (B : ℕ) (U T : ℝ) : HasPrimeSum (value y B U T)
    (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 - 5/24*Real.log B +
    (U+5/24)*Real.log 2 + T*Real.log 3 +
    (0.000285*Real.log y.natAbs+0.036*Real.log (repeated y.natAbs))) :=
  (((sum_reduced y B (5/24)).add (sum_bonus13 (U+5/24))).add
    (HasPrimeSum.three.const_mul T)).add (sum_extra y)

end Rich13
open Rich13

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

private lemma product_one (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∏ i, (1 - (σ (r.a i) / σ (r.b i))^2)) =
      64 * (y : PadicAlgCl p.val)^3 / (z : PadicAlgCl p.val) := by
  have he := congrArg σ (r.split 1)
  simpa only [sub_self, zero_mul, zero_add, one_pow, mul_one, ratio, map_prod, map_sub,
    map_one, map_pow, map_div₀, map_mul, map_intCast, map_ofNat] using he

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

theorem atRich (h : Frame23 x y z) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (h2 : p.val ≠ 2) (h3 : p.val ≠ 3) (hdy : p.val ∣ y.natAbs) :
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * (0.3*(y.natAbs.factorization p.val:ℝ)+Rich13.extra y p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : Rich13.Pair y z p (a i) (b i) := by
    apply Rich13.pair h p h2 h3 hdy
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled23 h i)
  unfold Rich13.Pair at pairs
  choose d e hd he hf hh hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => if i.2 then d i.1 else e i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, u⟩
    cases u
    · simp only [aa, bb, D, Bool.false_eq_true, ↓reduceIte, map_neg]
      refine ⟨he i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i), ?_⟩
      simpa only [neg_div, padVal, norm_neg, a, b] using hh i
    · exact ⟨hd i, hf i, hh i⟩

  have hcredit := credit_sum23 h p (fun i => a i / b i) (r.product_one p σ)
  simp [bonus,CubeTwentyFive.Price.e,h2] at hcredit
  have hr : 0 ≤ rate p y := by unfold rate; split <;> norm_num
  calc
    _ ≤ rate p y * (3*(y.natAbs.factorization p.val : ℝ)) := allowance h.hy p
    _ ≤ rate p y * (∑ i, credit y p (a i / b i)) := mul_le_mul_of_nonneg_left hcredit hr
    _ = ∑ i, (rate p y * credit y p (a i / b i)) := Finset.mul_sum ..
    _ ≤ ∑ i, (d i + e i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, a, b, pad_neg (p := p)]
      ring

theorem atValue (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (h3z : 3 ∣ z.natAbs) {T : ℝ}
    (ht : T = 0 ∨ (26 ≤ (z.natAbs.factorization 3 : ℝ) ∧ T = 1/3)) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * value y B U T p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  by_cases hdy : p.val ∣ y.natAbs
  · have hn := not_common p h.yz hdy
    have h2 : p.val ≠ 2 := by
      intro h2
      apply hn
      rw [h2]
      apply Nat.dvd_of_factorization_pos
      have hm : 13 ≤ z.natAbs.factorization 2 := by exact_mod_cast save.mult
      omega
    have h3 : p.val ≠ 3 := fun e => hn (e.symm ▸ h3z)
    obtain ⟨d,hd,hs⟩ := r.atRich h p σ h2 h3 hdy
    refine ⟨d,hd,le_trans ?_ hs⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp [value,reducedGain,cheapGain,bonus13,e,f,h2,h3]
    linarith [Nat.cast_nonneg (α := ℝ) (B.factorization p.val)]
  have hd : ¬ p.val ∣ repeated y.natAbs := fun hdiv => hdy
    (hdiv.trans ⟨_,(once_mul _).trans (mul_comm _ _)⟩)
  have hz : Rich13.extra y p = 0 := by
    simp [Rich13.extra,Nat.factorization_eq_zero_of_not_dvd hdy,Nat.factorization_eq_zero_of_not_dvd hd]
  rcases ht with rfl | ⟨hm,rfl⟩
  · simpa only [value,hz,zero_mul,add_zero] using r.atStrong13 h save p σ
  simpa only [value,hz,add_zero] using
    r.atFullThree h save hm (T:=1/3) (by norm_num) (by linarith) p σ

end Cover
end CubeprimeHeight
end
end
