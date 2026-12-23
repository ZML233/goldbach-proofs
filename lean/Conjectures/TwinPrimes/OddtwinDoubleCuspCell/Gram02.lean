import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Horizontal

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGMassNu
section
/-! One-sided count including repeated primes and common factors of P and S.
For the final content step we use the monic box argument of RatioBlocks
in OddtwinSignedSieveProducts, xiao-qiu-qiu, Apache 2.0. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem lifts_relation (hS : S ≠ 0) {e e' f f' : F[X]}
    (h₁ : P*S ∣ (E+S*e)*(A+S*e')-1)
    (h₂ : P*S ∣ (E+S*f)*(A+S*f')-1) :
    P ∣ (A+S*e')*(e-f)+(E+S*f)*(e'-f') := by
  apply (mul_dvd_mul_iff_right hS).mp
  convert dvd_sub h₁ h₂ using 1
  ring

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem lifts_unique (hS : S ≠ 0) {e e' f' : F[X]}
    (h₁ : P*S ∣ (E+S*e)*(A+S*e')-1)
    (h₂ : P*S ∣ (E+S*e)*(A+S*f')-1) :
    P ∣ e'-f' := by
  have hc := inverse_unit ((dvd_mul_right P S).trans h₁)
  have hh := lifts_relation hS h₁ h₂
  rw [sub_self,mul_zero,zero_add] at hh
  exact hc.symm.dvd_of_dvd_mul_left hh

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem lifts_content (hS : S ≠ 0) {e e' f f' : F[X]}
    (h₁ : P*S ∣ (E+S*e)*(A+S*e')-1)
    (h₂ : P*S ∣ (E+S*f)*(A+S*f')-1)
    (ha : P ∣ a*(e-f)) (ha' : P ∣ a'*(e'-f')) :
    P ∣ EuclideanDomain.gcd a a' * (e-f) := by
  have hc : IsCoprime (A+S*e') P := by
    apply inverse_unit (A := E+S*e)
    rw [mul_comm]
    exact (dvd_mul_right P S).trans h₁
  have he : P ∣ a'*(e-f) := by
    apply hc.symm.dvd_of_dvd_mul_left
    have hl := lifts_relation hS h₁ h₂
    convert dvd_sub (dvd_mul_of_dvd_right hl a') (dvd_mul_of_dvd_right ha' (E+S*f)) using 1
    ring
  rw [EuclideanDomain.gcd_eq_gcd_ab a a',add_mul]
  apply dvd_add
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left ha _
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left he _

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem nu_cap (hS : S ≠ 0) (hP : P.Monic) (E A a a' u v : F[X]) :
    nu S E A a a' P u v ≤ Fintype.card F ^ (content P (EuclideanDomain.gcd a a')).natDegree := by
  let T := (lifts S E A P).filter fun p => P ∣ a*p.1.val-u ∧ P ∣ a'*p.2.val-v
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he|⟨x₀,h₀⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨hG,_,l,k,hbez⟩ := content_spec hP (EuclideanDomain.gcd a a')
  have hg := ((mem_monicDivisors_iff hP.ne_zero).mp hG).1
  obtain ⟨hr, he, _⟩ := div_monic_of_mem_monicDivisors hP hG
  have hdeg := congrArg natDegree he
  rw [hg.natDegree_mul hr] at hdeg
  refine le_trans ?_ ((card_V_dvd_sub_le hr.ne_zero x₀.1.val P.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro x hx
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hy,k₁,k₂⟩ := mem_filter.mp h₀
    have hmul := lifts_content hS (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (a := a) (a' := a')
      (by rw [mul_sub]; simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ k₁)
      (by rw [mul_sub]; simpa only [sub_sub_sub_cancel_right] using dvd_sub h₂ k₂)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (mul_dvd_mul_iff_left hg.ne_zero).mp
    rw [he,hbez,add_mul,mul_assoc,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right hmul l)
      (dvd_mul_of_dvd_right (dvd_mul_right P _) k)
  · intro x hx y hy heq
    have hx' := (mem_filter.mp (mem_filter.mp hx).1).2
    have hy' := (mem_filter.mp (mem_filter.mp hy).1).2
    rw [heq] at hx'
    exact Prod.ext heq (low_eq (lifts_unique hS hx' hy') rfl)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem nu_mass (budget : lossAt F (20*n) B) (hS : S ≠ 0)
    (ha : a ≠ 0) (ha0 : a.natDegree ≤ 20*n) (z : ℕ) (E A a' u v : F[X]) :
    (∑ P : M F z, (nu S E A a a' P.val u v : ℝ)) ≤
      (B:ℝ)*(Fintype.card F:ℝ)^z := by
  have hd := EuclideanDomain.gcd_dvd_left a a'
  have hg : EuclideanDomain.gcd a a' ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at hd
    exact ha hd
  refine le_trans ?_ ((FruitG1.Horizontal.content_mass_le hg z).trans ?_)
  · refine sum_le_sum fun P _ => ?_
    exact_mod_cast nu_cap hS P.property.1 E A a a' u v
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (budget _ hg ((natDegree_le_of_dvd hd ha).trans ha0))) (by positivity)

end FruitG1.LeftGain
end
end

-- LGCost
section
/-! Total cost of the correction factors. No primality assumption is made,
even when two moduli have a common factor with the base residue. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}

variable {h : ℕ} {C T : F[X]}
namespace Box
variable {W : Box F}

omit [Fintype F] in
set_option maxHeartbeats 1600000 in
lemma common_dvd (hP : P.Monic) (a a' : F[X]) :
    content P (EuclideanDomain.gcd a a') ∣ content a a' := by
  obtain ⟨_,hp,_⟩ := content_spec hP (EuclideanDomain.gcd a a')
  exact (normalize_associated _).dvd_iff_dvd_right.mpr
    (EuclideanDomain.dvd_gcd (hp.trans (EuclideanDomain.gcd_dvd_right a a'))
      (hp.trans (EuclideanDomain.gcd_dvd_left a a')))

set_option maxHeartbeats 1600000 in
lemma cap_weight (hw : W.Ready n z d m h s r) (hP : P.Monic) (G x y : F[X]) :
    |W.weight G P x y| ≤ (Fintype.card F : ℝ)^W.common := by
  unfold weight guardNu
  split
  · rw [abs_of_nonneg (by positivity)]
    have hd : content W.a W.a' ≠ 0 := ne_zero_of_dvd_ne_zero hw.ha
      ((normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right W.a' W.a))
    have hle := natDegree_le_of_dvd (common_dvd hP W.a W.a') hd
    unfold common
    exact_mod_cast (nu_cap hw.hs hP W.E W.A W.a W.a' (W.lx x) (W.ry y)).trans
      (Nat.pow_le_pow_right Fintype.card_pos hle)
  · rw [abs_zero]
    positivity

set_option maxHeartbeats 1600000 in
lemma cap_adj (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (ha : A.Monic) (hd : A.natDegree ≤ 20*n) (G x y : F[X]) :
    |W.adj G A x y| ≤ (B:ℝ)*(Fintype.card F : ℝ)^W.common := by
  unfold adj swapCoeff
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ monicDivisors A, (Fintype.card F : ℝ)^W.common := by
      apply sum_le_sum
      intro T hT
      have ht := ((mem_monicDivisors_iff ha.ne_zero).mp hT).1
      have hm : |(OddTwin.moebius F (A/T):ℝ)| ≤ 1 := by
        exact OddTwin.Char3Prop26Final.abs_moebius_le_one _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (cap_weight hw ht G x y)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs.loss _ ha.ne_zero hd))
        (by positivity)

set_option maxHeartbeats 1600000 in
lemma det_prob (hs : Scale F n B) (hw : W.Ready n z d m h s r) (hp : P.Monic)
    (hd : P.natDegree ≤ 20*n) (i : ℕ) :
    mean2 i (fun x y => if P ∣ W.Y x y then 1 else 0) ≤
      (B:ℝ)*(Fintype.card F : ℝ)^(W.overlap+2*r)/(Fintype.card F : ℝ)^(min i P.natDegree) := by
  have ht := (det_box_card hw.hs hw.he hw.hd.ne_zero hp W.a W.a' W.β W.γ i).trans
    (Nat.mul_le_mul_right _ (hs.loss _ hp.ne_zero hd))
  rw [hw.hdr] at ht
  have hc : (∑ x : V F i, ∑ y : V F i, if P ∣ W.Y x.val y.val then (1:ℝ) else 0) ≤
      (B:ℝ)*(Fintype.card F : ℝ)^(2*i-min i P.natDegree+2*r+W.overlap) := by
    simp_rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold Y lx ry overlap
    exact_mod_cast ht
  unfold mean2
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans_eq
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
  congr 2
  omega

set_option maxHeartbeats 1600000 in
lemma Hpair_bound (hs : Scale F n B) (hw : W.Ready n z d m h s r) (G : F[X])
    (ha : A.Monic) (hc : C.Monic) (hdeg : (A*C).natDegree ≤ 20*n) :
    |W.Hpair G A C| ≤ (B:ℝ)^2*(Fintype.card F : ℝ)^(W.penalty r)/(Fintype.card F : ℝ)^((A*C).natDegree) := by
  let i := (A*C).natDegree
  have ha' : A.natDegree ≤ 20*n := by rw [ha.natDegree_mul hc] at hdeg; omega
  have hq : 0 < (Fintype.card F : ℝ) := by positivity
  have ht := det_prob hs hw (ha.mul hc) hdeg i
  rw [show min i (A*C).natDegree = i by exact min_self i] at ht
  refine le_trans (b := (B:ℝ)*(Fintype.card F : ℝ)^W.common * mean2 i
    (fun x y => if A*C ∣ W.Y x y then 1 else 0)) ?_ ?_
  · unfold Hpair mean2
    rw [abs_div,abs_of_pos (pow_pos hq _),← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun y _ => ?_
    unfold term
    dsimp only
    split
    · rw [mul_one]
      exact cap_adj hs hw ha ha' _ _ _
    · simp
  · apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
    rw [← mul_div_assoc]
    unfold penalty i
    rw [add_assoc,pow_add (Fintype.card F : ℝ) W.common]
    ring

end Box
end FruitG1.LeftGain
end
end

-- LGSwapSplit
section
/-! Canonical separation of the powers of the marked primes. A maximal
degree divisor in the finite support gives the full bad part, including
multiplicities. No squarefreeness of K, P or Y is used. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {N : ℕ} {K A B P U V : F[X]}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8200 in
theorem swap_coprime (hK : K≠0) (ha : A∈bad K N) (hu : IsCoprime U K) :
    IsCoprime U A := by
  have hpow : IsCoprime U (K^N) := hu.pow_right
  rw [←isRelPrime_iff_isCoprime]
  intro _ hx hy
  exact hpow.isUnit_of_dvd' hx (hy.trans ((swap_bad hK).mp ha).2.1)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8200 in
theorem swap_split (hK : K≠0) (hp : P.Monic) (hn : P.natDegree ≤ N) :
    ∃ A∈bad K N, ∃ U : F[X], U.Monic ∧ IsCoprime U K ∧ A*U=P := by
  let S := (bad K N).filter fun A => A∣P
  have hpos : S.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨(swap_bad hK).mpr ⟨monic_one,one_dvd _,?_⟩,one_dvd _⟩⟩
    simp
  obtain ⟨A,hA,hmax⟩ := S.exists_max_image Polynomial.natDegree hpos
  obtain ⟨ha,hap⟩ := mem_filter.mp hA
  obtain ⟨hm,hd,_⟩ := (swap_bad hK).mp ha
  have hA' := (mem_monicDivisors_iff hp.ne_zero).mpr ⟨hm,hap⟩
  obtain ⟨hu,he,_⟩ := div_monic_of_mem_monicDivisors hp hA'
  refine ⟨A,ha,P/A,hu,?_,he⟩
  rw [←isRelPrime_iff_isCoprime]
  intro G hg hGK
  have hg0 : G≠0 := fun e => hu.ne_zero (zero_dvd_iff.mp (e ▸ hg))
  have hgm := Polynomial.monic_normalize hg0
  have hg' := (normalize_associated G).dvd_iff_dvd_left.mpr hg
  have hgK := (normalize_associated G).dvd_iff_dvd_left.mpr hGK
  have hdiv : A * normalize G ∣ P := (mul_dvd_mul_left A hg').trans (dvd_of_eq he)
  have hbad : A * normalize G ∈ bad K N :=
    swap_bad_of_pow hK (hm.mul hgm) (j:=N+1) (by rw [pow_succ];exact mul_dvd_mul hd hgK)
      ((natDegree_le_of_dvd hdiv hp.ne_zero).trans hn)
  have hb := hmax _ (mem_filter.mpr ⟨hbad,hdiv⟩)
  rw [hm.natDegree_mul hgm] at hb
  have h1 := eq_one_of_monic_natDegree_zero hgm (by omega)
  exact isUnit_of_dvd_one ((normalize_associated G).symm.dvd.trans (dvd_of_eq h1))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8200 in
theorem swap_unique (hK : K≠0) (ha : A∈bad K N) (hb : B∈bad K N)
    (hu : IsCoprime U K) (hv : IsCoprime V K) (he : A*U=B*V) : A=B := by
  apply eq_of_monic_of_associated ((swap_bad hK).mp ha).1 ((swap_bad hK).mp hb).1
  exact associated_of_dvd_dvd
    ((swap_coprime hK ha hv).symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_right A U))
    ((swap_coprime hK hb hu).symm.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right B V))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8200 in
theorem swap_extract (hK : K≠0) (ha : A∈bad K N) (hu : IsCoprime U K) :
    (bad K N).filter (fun X => X∣A*U)=monicDivisors A := by
  have hm := ((swap_bad hK).mp ha).1
  ext X
  rw [mem_filter,mem_monicDivisors_iff hm.ne_zero]
  constructor
  · intro ⟨hx,hx'⟩
    exact ⟨((swap_bad hK).mp hx).1,(swap_coprime hK hx hu).symm.dvd_of_dvd_mul_right hx'⟩
  intro h
  exact ⟨swap_bad_divisor hK ha ((mem_monicDivisors_iff hm.ne_zero).mpr h),
    h.2.trans (dvd_mul_right _ _)⟩

variable [Fintype F]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8200 in
theorem swap_split_sum (K : F[X]) (N : ℕ) (hK : K≠0) (d : ℕ) (hd : d≤N)
    (w : F[X] → ℝ) :
    (∑ P : M F d,w P.val) =
      ∑ B∈bad K N with B.natDegree≤d, ∑ U : M F (d-B.natDegree),
        if IsCoprime U.val K then w (B*U.val) else 0 := by
  symm
  simp_rw [←sum_filter]
  rw [sum_sigma']
  let S := ((bad K N).filter fun B => B.natDegree ≤ d).sigma
    (fun B => (univ : Finset (M F (d-B.natDegree))).filter fun U => IsCoprime U.val K)
  have valid (x : Σ B : F[X], M F (d-B.natDegree)) (hx : x∈S) :
      x.1*x.2.val ∈ M F d := by
    obtain ⟨hb,hdeg⟩ := mem_filter.mp (mem_sigma.mp hx).1
    have hm := ((swap_bad hK).mp hb).1
    exact ⟨hm.mul x.2.property.1,by
      rw [hm.natDegree_mul x.2.property.1,x.2.property.2];omega⟩
  refine sum_bij (fun x hx => ⟨x.1*x.2.val,valid x hx⟩)
    (fun x _ => mem_univ _) (fun x hx y hy e => ?_) (fun P _ => ?_) (fun _ _ => rfl)
  · have hxy := congrArg (fun P : M F d => P.val) e
    obtain ⟨hx₁,hx₂⟩ := mem_sigma.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_sigma.mp hy
    have ha := (mem_filter.mp hx₁).1
    have hb := (mem_filter.mp hy₁).1
    have eq := swap_unique hK ha hb (mem_filter.mp hx₂).2 (mem_filter.mp hy₂).2 hxy
    rcases x with ⟨A,U⟩
    rcases y with ⟨B,V⟩
    change A=B at eq
    subst B
    have eq' : U=V := Subtype.ext (mul_left_cancel₀ ((swap_bad hK).mp ha).1.ne_zero hxy)
    rw [eq']
  obtain ⟨B,hb,U,hu,hc,e⟩ := swap_split hK P.property.1 (P.property.2.trans_le hd)
  have hm := ((swap_bad hK).mp hb).1
  have hn : B.natDegree+U.natDegree=d := by rw [←hm.natDegree_mul hu,e,P.property.2]
  let x : Σ B : F[X],M F (d-B.natDegree) := ⟨B,U,hu,by omega⟩
  have hx : x∈S :=
    mem_sigma.mpr ⟨mem_filter.mpr ⟨hb,by change B.natDegree≤d;omega⟩,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  exact ⟨x,hx,Subtype.ext e⟩

end FruitG1.LeftGain
end
end

-- LGSwapMain
section
/-! Transposition between the monic divisor and its complementary divisor.
A nonmonic determinant is normalized before taking the quotient, without
changing any divisibility test. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {K f : F[X]} {z d N : ℕ}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_expand (W : F[X] → ℝ) (hK : K≠0) (hf : f≠0) (hN : f.natDegree≤N)
    (hW : ∀ P Q : F[X], P.Monic → Q.Monic → Q∣f → IsCoprime Q P →
      IsCoprime Q K → W (P*Q)=W P)
    {P : F[X]} (hp : P.Monic) (hpf : P∣f) :
    W P=∑ A∈bad K N,if A∣P then swapCoeff W A else 0 := by
  obtain ⟨A,ha,U,hu,hc,e⟩ := swap_split hK hp ((natDegree_le_of_dvd hpf hf).trans hN)
  have hm := ((swap_bad hK).mp ha).1
  have hd : U∣f := (dvd_mul_left U A).trans ((dvd_of_eq e).trans hpf)
  rw [←e,hW A U hm hu hd (swap_coprime hK ha hc) hc,←sum_filter,swap_extract hK ha hc,
    swap_inv W hm]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_degree {P : F[X]} (hg : f.Monic) (hzd : f.natDegree=z+d)
    (hp : P∈monicDivisors f) (he : P.natDegree=z) :
    (f/P).natDegree=d := by
  obtain ⟨hm,h,_⟩ := div_monic_of_mem_monicDivisors hg hp
  have hn := ((mem_monicDivisors_iff hg.ne_zero).mp hp).1.natDegree_mul hm
  rw [h,hzd,he] at hn
  exact (Nat.add_left_cancel hn).symm

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_dvd {A P : F[X]} (hg : f.Monic) (hp : P∈monicDivisors f) :
    A*(f/P)∣f ↔ A∣P := by
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hg hp
  calc
    A*(f/P)∣f ↔ A*(f/P)∣P*(f/P) := by rw [he]
    _ ↔ A∣P := mul_dvd_mul_iff_right hm.ne_zero

variable [Fintype F]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_support (W : F[X] → ℝ) (hf : f≠0) (z : ℕ)
    (hs : ∀ P : F[X], P.Monic → W P≠0 → P∣f) :
    (∑ P : M F z,W P.val) = ∑ P∈monicDivisors (normalize f) with P.natDegree=z,W P := by
  have h0 : normalize f≠0 := (Polynomial.monic_normalize hf).ne_zero
  let s := (univ : Finset (M F z)).filter fun P => P.val∣f
  have hw : (∑ P : M F z,W P.val)=∑ P∈s,W P.val := by
    symm
    exact sum_subset (filter_subset _ _) (fun P hp ha =>
      Classical.byContradiction fun h => ha (mem_filter.mpr ⟨hp,hs P.val P.property.1 h⟩))
  rw [hw]
  refine sum_bij (fun P _ => P.val) (fun P hp => ?_) (fun _ _ _ _ e => Subtype.ext e)
    (fun P hp => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨(mem_monicDivisors_iff h0).mpr ⟨P.property.1,
      (normalize_associated f).dvd_iff_dvd_right.mpr (mem_filter.mp hp).2⟩,P.property.2⟩
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  obtain ⟨hm,h⟩ := (mem_monicDivisors_iff h0).mp ha
  exact ⟨⟨P,hm,hd⟩,mem_filter.mpr ⟨mem_univ _,(normalize_associated f).dvd_iff_dvd_right.mp h⟩,rfl⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_complement (W : F[X] → ℝ) (hK : K≠0) (hf : f≠0) (hzd : f.natDegree=z+d)
    (hN : z+d≤N) (hs : ∀ P : F[X], P.Monic → W P≠0 → P∣f)
    (hW : ∀ P Q : F[X], P.Monic → Q.Monic → Q∣f → IsCoprime Q P →
      IsCoprime Q K → W (P*Q)=W P) :
    (∑ P : M F z,W P.val) =
      ∑ B : M F d,∑ A∈bad K N,if A*B.val∣f then swapCoeff W A else 0 := by
  let V := fun B : F[X] => ∑ A∈bad K N,if A*B∣f then swapCoeff W A else 0
  have hv (B : F[X]) (_ : B.Monic) (h : V B≠0) : B∣f := by
    by_contra hn
    exact h (sum_eq_zero (fun A _ => ite_eq_right (fun h => hn ((dvd_mul_left B A).trans h))))
  let g := normalize f
  have hg : g.Monic := Polynomial.monic_normalize hf
  have hgd : g.natDegree=z+d := (Polynomial.natDegree_normalize).trans hzd
  have hgf (B : F[X]) : B∣g ↔ B∣f := (normalize_associated f).dvd_iff_dvd_right
  change (∑ P : M F z,W P.val) = ∑ B : M F d,V B.val
  rw [swap_support W hf z hs,swap_support V hf d hv]
  refine sum_nbij' (fun P => g/P) (fun B => g/B) (fun P hp => ?_) (fun B hb => ?_)
    (fun P hp => div_div_monic_self hg (mem_filter.mp hp).1)
    (fun B hb => div_div_monic_self hg (mem_filter.mp hb).1) (fun P hp => ?_)
  · obtain ⟨hP,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(div_monic_of_mem_monicDivisors hg hP).2.2,
      swap_degree hg hgd hP hp⟩
  · obtain ⟨hB,hb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(div_monic_of_mem_monicDivisors hg hB).2.2,
      swap_degree hg (hgd.trans (Nat.add_comm z d)) hB hb⟩
  obtain ⟨hP,_⟩ := mem_filter.mp hp
  obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff hg.ne_zero).mp hP
  rw [swap_expand W hK hf (hzd.trans_le hN) hW hm ((hgf P).mp hd)]
  exact sum_congr rfl fun A _ => if_congr ((hgf _).symm.trans (swap_dvd hg hP)).symm rfl rfl

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem swap_sum (W : F[X] → ℝ) (hK : K≠0) (hf : f≠0) (hzd : f.natDegree=z+d)
    (hN : z+d≤N) (hs : ∀ P : F[X], P.Monic → W P≠0 → P∣f)
    (hW : ∀ P Q : F[X], P.Monic → Q.Monic → Q∣f → IsCoprime Q P →
      IsCoprime Q K → W (P*Q)=W P) :
    (∑ P : M F z,W P.val) =
      ∑ A∈bad K N,∑ B∈bad K N with B.natDegree≤d,∑ U : M F (d-B.natDegree),
        if IsCoprime U.val K ∧ A*B*U.val∣f then swapCoeff W A else 0 := by
  rw [swap_complement W hK hf hzd hN hs hW,
    swap_split_sum K N hK d (by omega) (fun P => ∑ A∈bad K N,
      if A*P∣f then swapCoeff W A else 0)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : IsCoprime U.val K
  · simp only [hu,ite_true,true_and,mul_assoc]
  simp only [hu,ite_false,false_and,sum_const_zero]

end FruitG1.LeftGain
end
end

-- LGLocalCRT
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg

namespace LocalArith

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma rep_equal (hP : P.Monic) {x y : F[X]}
    (h : rep hP x = rep hP y) : P ∣ x-y := by
  have hx := rep_mod hP x
  rw [h] at hx
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (rep_mod hP y) hx

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
abbrev Box (P : F[X]) := V F P.natDegree × V F P.natDegree

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
def remPair (hP : P.Monic) (x y : F[X]) : Box P := (rep hP x,rep hP y)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
def table (hP : P.Monic) (hQ : Q.Monic) (hc : IsCoprime P Q) :
    Box (P*Q) ≃ (Box P × Box Q) :=
  Equiv.ofBijective (fun z =>
    (remPair hP z.1.val z.2.val, remPair hQ z.1.val z.2.val)) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro x y h
        have hp := congrArg Prod.fst h
        have hq := congrArg Prod.snd h
        exact Prod.ext
          (eq_of_mod (hP.mul hQ) (hc.mul_dvd (rep_equal hP (congrArg Prod.fst hp))
            (rep_equal hQ (congrArg Prod.fst hq))))
          (eq_of_mod (hP.mul hQ) (hc.mul_dvd (rep_equal hP (congrArg Prod.snd hp))
            (rep_equal hQ (congrArg Prod.snd hq))))
      · simp only [Box,Fintype.card_prod,card_V,hP.natDegree_mul hQ,pow_add]
        ring)

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma split_lift (hS : S ≠ 0) (hc : IsCoprime P Q) (z : F[X]) :
    P*Q*S ∣ z ↔ P*S ∣ z ∧ Q*S ∣ z := by
  constructor
  · intro h
    exact ⟨(mul_dvd_mul_right (dvd_mul_right P Q) S).trans h,
      (mul_dvd_mul_right (dvd_mul_left Q P) S).trans h⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨w,hw⟩ := (dvd_mul_left S P).trans hp
    rw [hw,mul_comm S w,mul_dvd_mul_iff_right hS] at hp hq ⊢
    exact hc.mul_dvd hp hq

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma split_linear (hc : IsCoprime P Q) (z : F[X]) :
    P*Q ∣ z ↔ P ∣ z ∧ Q ∣ z :=
  ⟨fun h => ⟨(dvd_mul_right P Q).trans h,(dvd_mul_left Q P).trans h⟩,fun h => hc.mul_dvd h.1 h.2⟩

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma linear_rep (hP : P.Monic) (a x u : F[X]) :
    P ∣ a*(rep hP x).val-u ↔ P ∣ a*x-u := by
  have h : P ∣ (a*(rep hP x).val-u)-(a*x-u) := by
    rw [sub_sub_sub_cancel_right, ← mul_sub]
    exact dvd_mul_of_dvd_right (rep_mod hP x) a
  exact ⟨fun ha => (dvd_sub_right ha).mp h, fun hb => (dvd_sub_left hb).mp h⟩

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lift_rep (hP : P.Monic) (S E A x y : F[X]) :
    P*S ∣ (E+S*(rep hP x).val)*(A+S*(rep hP y).val)-1 ↔
    P*S ∣ (E+S*x)*(A+S*y)-1 := by
  have h : P*S ∣ ((E+S*(rep hP x).val)*(A+S*(rep hP y).val)-1)-
      ((E+S*x)*(A+S*y)-1) := by
    obtain ⟨r,hr⟩ := rep_mod hP x
    obtain ⟨w,hw⟩ := rep_mod hP y
    refine ⟨r*(A+S*(rep hP y).val)+w*(E+S*x), ?_⟩
    linear_combination S*(A+S*(rep hP y).val)*hr + S*(E+S*x)*hw
  exact ⟨fun ha => (dvd_sub_right ha).mp h, fun hb => (dvd_sub_left hb).mp h⟩

end LocalArith

open LocalArith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lifts_mul_core (hS : S ≠ 0) (E A : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hc : IsCoprime P Q) :
    (lifts S E A (P*Q)).card = (lifts S E A P).card * (lifts S E A Q).card := by
  rw [← card_product]
  refine card_equiv (table hP hQ hc) fun z => ?_
  change z ∈ lifts S E A (P*Q) ↔
    (remPair hP z.1.val z.2.val,remPair hQ z.1.val z.2.val) ∈
      lifts S E A P ×ˢ lifts S E A Q
  simp only [mem_product,lifts,mem_filter,mem_univ,true_and,remPair,lift_rep]
  exact split_lift hS hc _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_mul_core (hS : S ≠ 0) (E A : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hc : IsCoprime P Q) (a a' u v : F[X]) :
    nu S E A a a' (P*Q) u v = nu S E A a a' P u v * nu S E A a a' Q u v := by
  unfold nu
  rw [← card_product]
  refine card_equiv (table hP hQ hc) fun z => ?_
  rw [mem_product]
  simp only [lifts,mem_filter,mem_univ,true_and,table,Equiv.ofBijective_apply,remPair,lift_rep,
    linear_rep,split_lift hS hc,split_linear hc]
  tauto

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lifts_mul (hS : S ≠ 0) (_he : S ∣ E*A-1) (hP : P.Monic) (hQ : Q.Monic)
    (hc : IsCoprime P Q) :
    (lifts S E A (P*Q)).card = (lifts S E A P).card * (lifts S E A Q).card :=
  lifts_mul_core hS E A hP hQ hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_mul (hS : S ≠ 0) (_he : S ∣ E*A-1) (hP : P.Monic) (hQ : Q.Monic)
    (hc : IsCoprime P Q) (a a' u v : F[X]) :
    nu S E A a a' (P*Q) u v = nu S E A a a' P u v * nu S E A a a' Q u v :=
  nu_mul_core hS E A hP hQ hc a a' u v


end FruitG1.LeftGain
end
end

-- LGLocalSolve
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg
namespace LocalArith

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma solve (hP : P.Monic) (hc : IsCoprime P a) (u : F[X]) :
    ∃! x : V F P.natDegree, P ∣ a*x.val-u := by
  let y := rep hP (u*polyModInv P a)
  refine ⟨y,?_,?_⟩
  · change P ∣ a*y.val-u
    rw [mul_comm,solve_linear hc.symm]
    exact rep_mod hP _
  · intro x hx
    change P ∣ a*x.val-u at hx
    rw [mul_comm,solve_linear hc.symm] at hx
    exact eq_of_mod hP (by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub hx (show P ∣ y.val-u*polyModInv P a from rep_mod hP _))

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma affine (hP : P.Monic) (hc : IsCoprime P S) (E u : F[X]) :
    ∃! x : V F P.natDegree, P ∣ E+S*x.val-u := by
  simpa only [sub_sub_eq_add_sub,add_comm E] using solve hP hc (u-E)

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lift_iff (he : S ∣ E*A-1) (hc : IsCoprime P S) (x y : F[X]) :
    P*S ∣ (E+S*x)*(A+S*y)-1 ↔ P ∣ (E+S*x)*(A+S*y)-1 := by
  refine ⟨fun h => (dvd_mul_right P S).trans h,fun h => hc.mul_dvd h ?_⟩
  obtain ⟨r,hr⟩ := he
  exact ⟨r+x*A+E*y+S*x*y,by linear_combination hr⟩

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma good_forward {x y : F[X]} (hS : S ≠ 0) (he : S ∣ E*A-1)
    (hg : IsCoprime P (a*a'*S)) (hx : P ∣ a*x-u) (hy : P ∣ a'*y-v)
    (hd : P ∣ detQ S E A a a' u v) :
    P*S ∣ (E+S*x)*(A+S*y)-1 := by
  apply (lift_iff he hg.of_mul_right_right x y).mpr
  apply hg.of_mul_right_left.dvd_of_dvd_mul_left
  have hw := dvd_mul_of_dvd_right hd S
  rw [detQ_mul hS he] at hw
  obtain ⟨r,hr⟩ := hx
  obtain ⟨w,hw'⟩ := hy
  obtain ⟨l,hl⟩ := hw
  refine ⟨l+S*(a'*A+S*v)*r+S*a*(E+S*x)*w,?_⟩
  linear_combination hl + S*(a'*A+S*v)*hr + S*a*(E+S*x)*hw'

end LocalArith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_good (hS : S ≠ 0) (he : S ∣ E*A-1) (hP : P.Monic)
    (hg : IsCoprime P (a*a'*S)) (u v : F[X]) :
    nu S E A a a' P u v = if P ∣ detQ S E A a a' u v then 1 else 0 := by
  split
  next hd =>
    obtain ⟨x,hx,ux⟩ := LocalArith.solve hP hg.of_mul_right_left.of_mul_right_left u
    obtain ⟨y,hy,uy⟩ := LocalArith.solve hP hg.of_mul_right_left.of_mul_right_right v
    have hl := LocalArith.good_forward hS he hg hx hy hd
    apply card_eq_one.mpr
    refine ⟨(x,y),?_⟩
    ext ⟨i,j⟩
    simp only [lifts,mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    exact ⟨fun h => ⟨ux i h.2.1,uy j h.2.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨hl,hx,hy⟩⟩
  next hd => exact by_contra fun hn => hd (nu_dvd hS hn)


end FruitG1.LeftGain
end
end

-- LGSwapGuard
section
/-! Specialization to the protected local count. A factor prime to
aa'SDG only tests divisibility by the determinant. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {K S E A a a' D G u v P Q : F[X]} {z d N : ℕ}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8000 in
theorem swap_guard_iff (hg : IsCoprime Q (a*a'*S*D*G)) :
    (G∣P*Q ∧ IsCoprime (P*Q) D) ↔ G∣P ∧ IsCoprime P D := by
  have hG := hg.of_mul_right_right
  have hD := hg.of_mul_right_left.of_mul_right_right
  rw [IsCoprime.mul_left_iff,and_iff_left hD]
  exact and_congr ⟨fun h => hG.symm.dvd_of_dvd_mul_right h,fun h => h.trans (dvd_mul_right _ _)⟩ Iff.rfl

variable [Fintype F]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8000 in
theorem guard_dvd (hS : S≠0) (h : guardNu S E A a a' D G P u v≠0) :
    P∣detQ S E A a a' u v := by
  unfold guardNu at h
  split at h
  · exact nu_dvd hS (fun e => h (by rw [e,Nat.cast_zero]))
  contradiction

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8000 in
theorem guard_good (hS : S≠0) (he : S∣E*A-1) (hP : P.Monic) (hQ : Q.Monic)
    (hd : Q∣detQ S E A a a' u v) (hc : IsCoprime Q P)
    (hg : IsCoprime Q (a*a'*S*D*G)) :
    guardNu S E A a a' D G (P*Q) u v=guardNu S E A a a' D G P u v := by
  rw [guardNu,guardNu,if_congr (swap_guard_iff (P:=P) hg) rfl rfl,nu_mul hS he hP hQ hc.symm,
    nu_good hS he hQ hg.of_mul_right_left.of_mul_right_left,ite_eq_left hd,mul_one]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8000 in
theorem swap_guard (hS : S≠0) (he : S∣E*A-1) (hK : a*a'*S*D*G≠0)
    (hf : detQ S E A a a' u v≠0)
    (hzd : (detQ S E A a a' u v).natDegree=z+d) (hN : z+d≤N) :
    (∑ P : M F z,guardNu S E A a a' D G P.val u v) =
      ∑ X∈bad (a*a'*S*D*G) N,∑ Y∈bad (a*a'*S*D*G) N with Y.natDegree≤d,
      ∑ Q : M F (d-Y.natDegree),
        if IsCoprime Q.val (a*a'*S*D*G) ∧ X*Y*Q.val∣detQ S E A a a' u v then
          swapCoeff (fun P => guardNu S E A a a' D G P u v) X else 0 :=
  swap_sum (fun P => guardNu S E A a a' D G P u v) hK hf hzd hN (fun _ _ => guard_dvd hS) (fun _ _ => guard_good hS he)

end FruitG1.LeftGain
end
end

-- LGSideBox
section
/- Exact elimination of an unrestricted marked coordinate. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}

namespace Side

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem affine (hP : P.Monic) (hc : IsCoprime P D) (β u : F[X]) :
    ∃! x : V F P.natDegree, P ∣ u-(β+D*x.val) := by
  obtain ⟨s,t,hst⟩ := hc.symm
  let w := rep hP (s*(u-β))
  have hw : P ∣ u-(β+D*w.val) := by
    convert dvd_sub (dvd_mul_right P (t*(u-β)))
      (dvd_mul_of_dvd_right (rep_mod hP (s*(u-β))) D) using 1
    unfold w
    linear_combination -(u-β)*hst
  refine ⟨w,hw,fun x hx => eq_of_mod hP (hc.dvd_of_dvd_mul_left ?_)⟩
  convert dvd_sub hw hx using 1
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem affine_sum (hP : P.Monic) (hc : IsCoprime P D) (β u : F[X]) :
    (∑ x : V F P.natDegree, if P ∣ u-(β+D*x.val) then (1:ℝ) else 0) = 1 := by
  obtain ⟨w,hw,he⟩ := affine hP hc β u
  rw [sum_eq_single_of_mem w (mem_univ _),ite_eq_left hw]
  exact fun x _ hx => ite_eq_right (mt (he x) hx)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem at_left (hP : P.Monic) (hc : IsCoprime P D) (S E A a a' γ u : F[X]) :
    (∑ y : V F P.natDegree, (nu S E A a a' P u (γ+D*y.val):ℝ)) =
    ∑ p ∈ lifts S E A P, if P ∣ a*p.1.val-u then (1:ℝ) else 0 := by
  simp only [nu,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : P ∣ a*p.1.val-u
  · simpa only [hp,true_and,ite_true] using affine_sum hP hc γ (a'*p.2.val)
  simp [hp]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem mirror (S E A a a' P u v : F[X]) :
    nu S E A a a' P u v = nu S A E a' a P v u := by
  unfold nu
  refine card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
  · intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hb,ha⟩
    simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm (A+_)] using (mem_filter.mp hl).2
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  refine ⟨p.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hb,ha⟩,rfl⟩
  simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm (E+_)] using (mem_filter.mp hl).2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem box_mirror (S E A a a' D P β γ : F[X]) (d z : ℕ) :
    boxNu S E A a a' D P β γ z d = boxNu S A E a' a D P γ β d z := by
  unfold boxNu
  rw [sum_comm,add_comm z d]
  refine congrArg (fun t : ℝ => t/_) (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_)
  rw [mirror]

end Side

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem full_box (S E A a a' β γ : F[X]) (hP : P.Monic) (hdeg : P.natDegree=z)
    (hc : IsCoprime P D) :
    boxNu S E A a a' D P β γ z z =
      ((lifts S E A P).card:ℝ)/(Fintype.card F:ℝ)^(2*z) := by
  subst z
  rw [boxNu,two_mul]
  simp_rw [Side.at_left hP hc]
  rw [sum_comm]
  simp_rw [Side.affine_sum hP hc]
  rw [sum_const,nsmul_eq_mul,mul_one]

end FruitG1.LeftGain
end
end
