import Conjectures.Goldbach.FnsIrreducibility.Proof028
import Conjectures.Goldbach.FnsIrreducibility.Proof031

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   PricePair13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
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
    (hp3 : p.val = 3) (hu : u ≤ 1/2) (hprice : 24*u + 18 ≤ (z.natAbs.factorization p.val : ℝ))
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
  exact priced_pole vt vd vr vw hC hp3 hu hprice (by linarith only [eqA])
    (by linarith only [eqX]) hl eq

theorem priced_pair {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    {u : ℝ} (hc : 26 ≤ (z.natAbs.factorization p.val : ℝ))
    (hp3 : p.val = 3) (hu : u ≤ 1/2) (hprice : 24*u + 18 ≤ (z.natAbs.factorization p.val : ℝ))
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

  obtain ⟨g,hd,hg,hcap,hlo,hpay⟩ := local_at h p hc hp3 hu hprice (div_ne_zero ha hb) (cubicEquation hb hC hA)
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

/- Scale13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee e f factor_pos not_common)
open Binary13

namespace Cover
variable {x y z : ℤ} (r : Cover y z)

private theorem scale_min {p : ℕ} [Fact p.Prime] {a b u : PadicAlgCl p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u^24 = b/a) :
    u ≠ 0 ∧ Shape.hex.padMin (u*a) (u*b) = Shape.hex.padMin a b - padVal (a/b) / 36 := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hu
    exact div_ne_zero hb ha hu.symm
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vu := vExact_padVal hn
  have he := (vu.pow 24).padVal
  rw [hu, (vb.div va).padVal, Nat.cast_ofNat] at he
  refine ⟨hn,?_⟩
  rw [Shape.padMin, Shape.padMin, (vu.mul va).padVal, (vu.mul vb).padVal,
    (va.div vb).padVal, min_add_add_left]
  norm_num only [Shape.n, Nat.cast_ofNat]
  linarith only [he]

theorem atTight13 (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (u : Fin 4 × Bool → Qbar)
    (hu : ∀ i, u i ^ 24 = r.bb i / r.aa i) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (u i * r.aa i) / σ (u i * r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) ≤ tightFee z p) ∧
        Fintype.card (Fin 4 × Bool) * (bandGain y B (5/24) p + bonus13 (U+5/24) p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atStrong13 h save p σ
  have shifted (i : Fin 4 × Bool) : σ (u i) ≠ 0 ∧
      Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) =
        Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) - padVal (σ (r.aa i) / σ (r.bb i)) / 36 := by
    rw [map_mul, map_mul]
    apply scale_min
    · apply (map_ne_zero_iff σ σ.injective).mpr
      have hn : r.a i.1 ≠ 0 := by
        intro h0
        have hsc := r.scale i.1
        rw [h0,zero_pow (by decide),zero_mul] at hsc
        exact (base_nonzero23 h).2 hsc.symm
      unfold aa
      split <;> simp [hn]
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i.1)
    · rw [← map_pow,hu,map_div₀]
  refine ⟨d,?_,?_⟩
  · intro i
    obtain ⟨hl,hf,hv⟩ := hd i
    obtain ⟨hne,he⟩ := shifted i
    rw [he,map_mul,map_mul,mul_div_mul_left _ _ hne]
    refine ⟨hl,?_⟩
    unfold tightFee
    linarith only [hf,hv]
  · simp_rw [fun i => (shifted i).2, ← add_sub_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, r.totalVal]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hs ⊢
    push_cast at hs ⊢
    unfold reducedGain at hs
    unfold bandGain tightGain
    linarith only [hs]

end Cover
end CubeprimeHeight
end
end

/- FullThree13 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee e f factor_pos not_common)
open Binary13

namespace Cover
variable {x y z : ℤ} (r : Cover y z)

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

private theorem atPoleFull (h : Frame23 x y z)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : 26 ≤ (z.natAbs.factorization p.val : ℝ)) (hp3 : p.val = 3)
    {T : ℝ} (ht : T ≤ 1/2) (hw : 24*T + 18 ≤ (z.natAbs.factorization p.val : ℝ)) :
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * (cheapGain y p + T) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  have hz := (factor_pos p h.hz).mp (lt_of_lt_of_le (by norm_num) hp)
  have ny := not_common p h.yz.symm hz
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : ∃ g : ℝ,
      Shape.hex.Local p 4 (a i / b i) g ∧ Shape.hex.Local p 4 (-a i / b i) g ∧
      Shape.hex.padMin (a i) (b i) ≤ fee p ∧
      -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (a i / b i) ∧
      Three.linearPay p (z.natAbs.factorization p.val) T (padVal (a i / b i)) ≤
        g+g+2*Shape.hex.padMin (a i) (b i) := by
    apply Three.priced_pair h p hp hp3 ht hw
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
    _ = ∑ i, Three.linearPay p C T (H i) := by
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

theorem atFullThree (h : Frame23 x y z) {B : ℕ}
    {U : ℝ} (save : Credit13 z.natAbs B U)
    (hm : 26 ≤ (z.natAbs.factorization 3 : ℝ))
    {T : ℝ} (ht : T ≤ 1/2) (hw : 24*T + 18 ≤ (z.natAbs.factorization 3 : ℝ)) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * (reducedGain y B (5/24) p + bonus13 (U+5/24) p + T*f p) ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  by_cases hp : p.val = 3
  · obtain ⟨d,hd,hs⟩ := r.atPoleFull h p σ (by rwa [hp]) hp ht (by rwa [hp])
    refine ⟨d, hd,le_trans ?_ hs⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [reducedGain,bonus13,e,f,hp]
    norm_num
  simpa only [f,ite_eq_right hp,mul_zero,add_zero] using r.atStrong13 h save p σ

end Cover
end CubeprimeHeight
end
end
