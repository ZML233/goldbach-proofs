import Mathlib

/- The crude bound of two points above one abscissa suffices here.
   Nonvanishing at a real point on the left supplies a summable logarithm.
   Absolute summability of the real first-order terms then propagates to
   every point on the right, since the quadratic terms already converge. -/
open Finset WeierstrassCurve Filter Topology

private lemma cardEstimate {F : Type} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    0 < Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let := Fintype.ofFinite F
  have hc (x : F) : ∃ P : W.Point, ∀ Q : W.Point, Q.xRep = ![x,1] → Q = P ∨ Q = -P := by
    by_cases h : ∃ P : W.Point, P.xRep = ![x,1]
    · obtain ⟨P,hP⟩ := h
      exact ⟨P,fun Q hQ => Affine.Point.xRep_eq_xRep_iff.mp (hQ.trans hP.symm)⟩
    · exact ⟨0,fun Q hQ => False.elim (h ⟨Q,hQ⟩)⟩
  choose R hR using hc
  let f : Option (Bool × F) → W.Point := fun u => match u with
    | none => 0
    | some (false,x) => R x
    | some (true,x) => -R x
  have hf : Function.Surjective f := by
    intro P
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      rcases hR x _ (Affine.Point.xRep_some h) with e | e
      · exact ⟨some (false,x), e.symm⟩
      · exact ⟨some (true,x), e.symm⟩
  let := Finite.of_surjective f hf
  exact ⟨Nat.card_pos,by simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hf⟩

private noncomputable def den (E : WeierstrassCurve.Affine ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (p:ℕ).Prime := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s))

set_option maxHeartbeats 1500000 in
private lemma dshape (E : WeierstrassCurve.Affine ℚ) (p : Nat.Primes) :
    ∃ a b : ℝ, |a| ≤ (p:ℕ) ∧ |b| ≤ (p:ℕ) ∧
      ∀ s : ℂ, den E s p = 1 + a * ((p:ℕ):ℂ)^(-s) + b * (((p:ℕ):ℂ)^(-s))^2 := by
  classical
  let : Fact (p:ℕ).Prime := ⟨p.property⟩
  let R := PadicInt (p:ℕ)
  let F := IsLocalRing.ResidueField R
  let W := (E.baseChange (Padic (p : ℕ))).minimal R
  let M := (W.reduction R).toAffine
  have e : F ≃+* ZMod (p:ℕ) := PadicInt.residueField
  have q : Nat.card F = (p:ℕ) := by rw [Nat.card_congr e.toEquiv,Nat.card_zmod]
  let : Finite F := Finite.of_injective e e.injective
  have h := cardEstimate M
  have h1 : 1 ≤ ((p:ℕ):ℝ) := by exact_mod_cast p.property.one_le
  let a : ℤ := (Nat.card F:ℤ) + 1 - (Nat.card M.Point:ℤ)
  have ha : |(a:ℝ)| ≤ (p:ℕ) := by
    have ht : |a| ≤ ((p:ℕ):ℤ) := by
      change 0 < Nat.card M.Point ∧ Nat.card M.Point ≤ 2 * Nat.card F + 1 at h
      unfold a
      rw [abs_le]
      omega
    exact_mod_cast ht
  have hd (s : ℂ) : den E s p = Polynomial.eval₂ (Int.castRingHom ℂ) (((p:ℕ):ℂ)^(-s))
      (if W.HasGoodReduction R then
        1 - Polynomial.C a * Polynomial.X + Polynomial.C (Nat.card F:ℤ) * Polynomial.X^2
       else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
       else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
       else 1) := rfl
  by_cases g : W.HasGoodReduction R
  · refine ⟨-(a:ℝ),(p:ℕ),by simpa using ha,by simp,fun s => ?_⟩
    rw [hd,ite_eq_left g,q]
    simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_one,
      Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
    simp [sub_eq_add_neg]
  · by_cases j : W.HasSplitMultiplicativeReduction R
    · refine ⟨-1,0,by simpa using h1,by simp,fun s => ?_⟩
      simp [hd,g,j,sub_eq_add_neg]
    by_cases k : W.HasMultiplicativeReduction R
    · refine ⟨1,0,by simpa using h1,by simp,fun s => ?_⟩
      simp [hd,g,j,k]
    · refine ⟨0,0,by simp,by simp,fun s => ?_⟩
      simp [hd,g,j,k]


private lemma quadSmall (p : ℝ) (hp : 2 ≤ p) (t : ℝ) (ht : 3/2 < t) :
    p * (p ^ (-t))^2 < p ^ (-(2:ℝ)) := by
  have h : 1 < p := by linarith
  have pp : 0 < p := by linarith
  rw [← Real.rpow_mul_natCast pp.le]
  nth_rw 1 [← Real.rpow_one p]
  rw [← Real.rpow_add pp]
  apply Real.rpow_lt_rpow_of_exponent_lt h
  norm_num
  linarith

private lemma denSmall (E : WeierstrassCurve.Affine ℚ) (p : Nat.Primes)
    (s : ℂ) (hs : 3/2 < s.re) : ‖den E s p - 1‖ < 1 := by
  obtain ⟨a,b,ha,hb,h⟩ := dshape E p
  let x : ℝ := p.val
  have x2 : 2 ≤ x := by unfold x; exact_mod_cast p.property.two_le
  have xp : 0 < x := by linarith
  let r : ℝ := x ^ (-s.re)
  have hr : 0 < r := Real.rpow_pos_of_pos xp _
  have hq : x*r^2 < x^(-(2:ℝ)) := quadSmall x x2 s.re hs
  have q1 : x^(-(2:ℝ)) ≤ 1/4 := by
    rw [Real.rpow_neg xp.le, Real.rpow_two, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have q2 : x*r < 3/4 := by
    have h1 := mul_lt_mul_of_pos_left hq xp
    rw [Real.rpow_neg xp.le, Real.rpow_two, ← div_eq_mul_inv] at h1
    have hh : x/x^2 ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [sq_nonneg (x*r-3/4)]
  rw [h,show ∀ u v : ℂ, 1+u+v-1 = u+v by intros; ring]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  change |a| *r + |b| *r^2 < 1
  have ha' : |a| ≤ x := ha
  have hb' : |b| ≤ x := hb
  linarith [mul_le_mul_of_nonneg_right ha' hr.le, mul_le_mul_of_nonneg_right hb' (sq_nonneg r)]


private lemma dreal (E : WeierstrassCurve.Affine ℚ) (p : Nat.Primes)
    (t : ℝ) (ht : 3/2 < t) :
    ‖den E t p - 1‖ ≤ 2 * ‖Real.log ‖den E t p‖‖ := by
  obtain ⟨a,b,_,_,h⟩ := dshape E p
  let y := 1 + a * ((p:ℕ):ℝ)^(-t) + b * (((p:ℕ):ℝ)^(-t))^2
  have hy : den E t p = (y:ℂ) := by
    rw [h]
    unfold y
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity : 0 ≤ ((p:ℕ):ℝ)),Complex.ofReal_neg,Complex.ofReal_natCast]
  have hd := denSmall E p (t:ℂ) ht
  rw [hy,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hd
  have yp : 0 < y := by linarith [(abs_lt.mp hd).1]
  have yt : y < 2 := by linarith [(abs_lt.mp hd).2]
  rw [hy,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos yp,abs_le]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr yp)
  rw [Real.log_inv] at hi
  have hh := mul_le_mul_of_nonneg_left hi yp.le
  rw [mul_sub,mul_inv_cancel₀ yp.ne'] at hh
  constructor
  · linarith [Real.log_le_sub_one_of_pos yp,neg_le_abs (Real.log y),abs_nonneg (Real.log y)]
  · nlinarith [le_abs_self (Real.log y),abs_nonneg (Real.log y)]

private lemma prodNZ {f : Nat.Primes → ℂ} {z : ℂ} (hz : HasProd (fun p => (f p)⁻¹) z)
    (he : ∀ p, ‖f p - 1‖ < 1) (hs : Summable fun p => ‖f p - 1‖) : z ≠ 0 := by
  have hn (p) : f p ≠ 0 := by
    intro h
    have hl := he p
    simp [h] at hl
  have hm : Multipliable f := by
    simpa using multipliable_one_add_of_summable (f := fun p => f p - 1) hs
  have h : HasProd (fun _ : Nat.Primes => (1:ℂ)) (z * ∏' p, f p) :=
    (hz.mul hm.hasProd).congr_fun (fun p => (inv_mul_cancel₀ (hn p)).symm)
  intro heq
  have ht := h.unique hasProd_one
  simp [heq] at ht

private lemma smAt {E : WeierstrassCurve.Affine ℚ} {t : ℝ} {z : ℂ} (ht : 3/2 < t)
    (hz : HasProd (fun p => (den E t p)⁻¹) z) (hn : z ≠ 0) :
    Summable fun p => ‖den E t p - 1‖ := by
  have hd (p) : den E t p ≠ 0 := by
    intro h
    have hl := denSmall E p (t:ℂ) ht
    simp [h] at hl
  have hp : HasProd (fun p => ‖den E t p‖) ‖z⁻¹‖ := by simpa only [inv_inv] using (hz.inv₀ hn).norm
  have hl : HasSum (fun p => Real.log ‖den E t p‖) (Real.log ‖z⁻¹‖) := by
    have hx : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, ‖den E t p‖) atTop (𝓝 ‖z⁻¹‖) := hp
    have hu := (Real.continuousAt_log (norm_ne_zero_iff.mpr (inv_ne_zero hn))).tendsto.comp hx
    change Tendsto (fun S : Finset Nat.Primes => ∑ p ∈ S, Real.log ‖den E t p‖)
      atTop (𝓝 (Real.log ‖z⁻¹‖))
    apply hu.congr'
    exact Eventually.of_forall fun S => Real.log_prod (fun p _ => norm_ne_zero_iff.mpr (hd p))
  apply (hl.summable.norm.mul_left 2).of_norm_bounded
  intro p
  rw [norm_norm]
  exact dreal E p t ht


private lemma quad (p : Nat.Primes) (s : ℂ) (hs : 3 / 2 < s.re)
    (b : ℝ) (hb : |b| ≤ ((p:ℕ):ℝ)) :
    ‖(b:ℂ) * (((p:ℕ):ℂ)^(-s))^2‖ ≤ ((p:ℕ):ℝ)^(-(2:ℝ)) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
    (quadSmall _ (by exact_mod_cast p.property.two_le) _ hs).le

private lemma farS (E : WeierstrassCurve.Affine ℚ) :
    Summable fun p => ‖den E 3 p - 1‖ := by
  have h : Summable (fun p : Nat.Primes => ((p:ℕ):ℝ)^(-(2:ℝ))) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  apply (h.add h).of_norm_bounded
  intro p
  obtain ⟨a,b,ha,hb,hd⟩ := dshape E p
  rw [norm_norm,hd,show ∀ u v : ℂ, 1+u+v-1 = u+v by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ (quad p 3 (by norm_num) b hb))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ((p:ℕ):ℝ)^(-(3:ℂ).re))).trans ?_
  nth_rw 1 [← Real.rpow_one ((p:ℕ):ℝ)]
  rw [← Real.rpow_add (by exact_mod_cast p.property.pos : (0:ℝ)<(p:ℕ))]
  norm_num

private lemma pushS (E : WeierstrassCurve.Affine ℚ) (s : ℂ) (hs : 3/2 < s.re)
    (t : ℝ) (ht : 3/2 < t) (hts : t < s.re)
    (hf : Summable fun p => ‖den E t p - 1‖) :
    Summable fun p => ‖den E s p - 1‖ := by
  have h : Summable (fun p : Nat.Primes => ((p:ℕ):ℝ)^(-(2:ℝ))) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  apply ((hf.add h).add h).of_norm_bounded
  intro p
  obtain ⟨a,b,ha,hb,hd⟩ := dshape E p
  rw [norm_norm,hd,hd,show ∀ u v : ℂ, 1+u+v-1 = u+v by intros; ring,
    show ∀ u v : ℂ, 1+u+v-1 = u+v by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ (quad p s hs b hb))
  let u := (a:ℂ) * ((p:ℕ):ℂ)^(-(t:ℂ))
  let v := (b:ℂ) * (((p:ℕ):ℂ)^(-(t:ℂ)))^2
  have ht' : 3/2 < (t:ℂ).re := ht
  have hh := norm_sub_le (u+v) v
  rw [add_sub_cancel_right] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl (quad p t ht' b hb)))
  unfold u
  simp only [norm_mul,Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (neg_le_neg hts.le)) (norm_nonneg _)

theorem Conjectures.Bsd.NonvanishingRational : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) := by
  intro localFactor IsL ptRank E _ L hL s hs
  have hf : Differentiable ℂ L := hL.1
  have hp (w : ℂ) (hw : 3/2 < w.re) : HasProd (fun p => (den E w p)⁻¹) (L w) := hL.2 w hw
  have h3 : 3/2 < (3:ℂ).re := by norm_num
  have hn := prodNZ (hp 3 h3) (fun p => denSmall E p 3 h3) (farS E)
  let x : ℝ := 3/2
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (x:ℂ), L z ≠ 0 := by
    rcases (hf.analyticAt (x:ℂ)).eventually_eq_zero_or_eventually_ne_zero with he|he
    · have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ => hf.analyticAt z
      have e : L = fun _ => (0:ℂ) := ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (x:ℂ)) he
      exact False.elim (hn (congrFun e 3))
    · exact he
  have hlim : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => (ne_of_gt ht) (Complex.ofReal_injective he)
  have hI : ∀ᶠ t : ℝ in 𝓝[>] x, t ∈ Set.Ioo x s.re := Ioo_mem_nhdsGT hs
  obtain ⟨t,ht,htn⟩ := (hI.and (hlim.eventually hne)).exists
  exact prodNZ (hp s hs) (fun p => denSmall E p s hs)
    (pushS E s hs t ht.1 ht.2 (smAt ht.1 (hp t ht.1) htn))
