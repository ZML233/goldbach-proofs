import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram02
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGSwapDensity
section
/-! Combining the two bad factors before taking the complete mean.
The scalar guard is retained even at the zero determinant. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {K G C A T : F[X]} {z d m h s r n B : ℕ}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem goodAvg_nonneg (K : F[X]) (d : ℕ) : 0 ≤ goodAvg K d := by
  unfold goodAvg
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun P _ => ?_
  split <;> positivity

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem goodAvg_le_one (K : F[X]) (d : ℕ) : goodAvg K d ≤ 1 := by
  rw [goodAvg,div_le_iff₀ (by positivity : 0<(Fintype.card F : ℝ)^(2*d)),one_mul]
  calc
    _ ≤ ∑ _P : M F d,(Fintype.card F : ℝ)^d := by
      refine sum_le_sum fun P _ => ?_
      split
      · have hp : phi P.val ≤ Fintype.card F ^ d := by
          unfold phi
          apply (card_filter_le _ _).trans
          rw [card_univ,card_V,P.property.2]
        exact_mod_cast hp
      positivity
    _ = _ := by
      rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,two_mul,pow_add]

namespace Box
variable {W : Box F}

omit [Fintype F] in
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem rad_ne_swap (hw : W.Ready n z d m h s r) (hg : G.Monic) : W.rad G≠0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw.ha hw.hb) hw.hs)
    hw.hd.ne_zero) hg.ne_zero

omit [Fintype F] in
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem rad_deg_swap (hw : W.Ready n z d m h s r) (_hg : G.Monic) (hz : G.natDegree≤z) :
    (W.rad G).natDegree ≤ 20*n := by
  unfold rad
  refine natDegree_mul_le.trans ?_
  have h₁ := natDegree_mul_le (p:=W.a*W.a'*W.S) (q := W.D)
  have h₂ := natDegree_mul_le (p:=W.a*W.a') (q := W.S)
  have h₃ := natDegree_mul_le (p:=W.a) (q := W.a')
  have ho := hw.cut.align
  have hr := hw.cut.room
  have hn := hw.cut.zn
  have ha := hw.hma
  have hb := hw.hmb
  have hs := hw.hsd
  have hd := hw.hdr
  omega

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
def fullDensity (W : Box F) (G C : F[X]) : ℝ :=
  if G∣C ∧ IsCoprime C W.D then
    ((lifts W.S W.E W.A C).card:ℝ) / (Fintype.card F : ℝ)^(2*C.natDegree) else 0

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem full_mean (W : Box F) (G : F[X]) (hc : C.Monic) :
    mean2 C.natDegree (W.weight G C)=W.fullDensity G C := by
  by_cases h : G∣C ∧ IsCoprime C W.D
  · simp only [mean2,weight,guardNu,ite_eq_left h,fullDensity]
    rw [two_mul]
    exact (full_box W.S W.E W.A W.a W.a' W.β W.γ hc rfl h.2).trans
      (by rw [two_mul])
  simp [mean2,weight,guardNu,h,fullDensity]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem term_collapse (hS : W.S≠0) (G : F[X]) (hc : C.Monic) (x y : F[X]) :
    (∑ A∈monicDivisors C,W.term G A C x y)=W.weight G C x y := by
  by_cases h : C∣W.Y x y
  · simp only [term,ite_eq_left h,adj]
    exact swap_inv (fun P => W.weight G P x y) hc
  have hw : W.weight G C x y=0 := by
    by_contra hh
    exact h (guard_dvd hS hh)
  simp [term,h,hw]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem Hpair_collapse (hS : W.S≠0) (G : F[X]) (hc : C.Monic) :
    (∑ A∈monicDivisors C,W.Hpair G A (C/A))=W.fullDensity G C := by
  have e (A : F[X]) (ha : A∈monicDivisors C) :
      W.Hpair G A (C/A)=mean2 C.natDegree (W.term G A C) := by
    rw [Hpair,(div_monic_of_mem_monicDivisors hc ha).2.1]
  rw [sum_congr rfl e,←W.full_mean G hc]
  unfold mean2
  rw [←sum_div]
  refine congrArg (fun t : ℝ => t/_) ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => term_collapse hS G hc x.val y.val

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8200 in
theorem main_eq (hS : W.S≠0) (hK : W.rad G≠0) (z n : ℕ) :
    W.mainDensity G z n=
      ∑ C∈bad (W.rad G) (20*n),W.fullDensity G C * goodAvg (W.rad G) z := by
  rw [mainDensity,swap_regroup (W.rad G) (20*n) hK (W.Hpair G),sum_mul]
  exact sum_congr rfl fun C hc => by rw [Hpair_collapse hS G ((swap_bad hK).mp hc).1]

end Box
end FruitG1.LeftGain
end
end

-- LGShortDensity
section
/-! Replacing the short local density by the full one before summing over
the degree strata. All estimates are for finite sums. -/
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


set_option maxHeartbeats 1600000 in
theorem budget_sum {α : Type} {I : Finset α} (hi : I.card ≤ B)
    {f : α → ℝ} {A : ℝ} (hp : 0 ≤ A) (h : ∀ x ∈ I, f x ≤ A) :
    (∑ x ∈ I, f x) ≤ (B:ℝ)*A := by
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp

set_option maxHeartbeats 1600000 in
theorem budget_abs {α : Type} {I : Finset α} (hi : I.card ≤ B)
    {f : α → ℝ} {A : ℝ} (hp : 0 ≤ A) (h : ∀ x ∈ I, |f x| ≤ A) :
    |∑ x ∈ I, f x| ≤ (B:ℝ)*A :=
  (abs_sum_le_sum_abs _ _).trans (budget_sum hi hp h)

variable {h : ℕ} {C T : F[X]}
namespace Box
variable {W : Box F}

set_option maxHeartbeats 1600000 in
theorem Hpair_diff (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree ≤ z) (hj : j < d-h)
    (ha : A.Monic) (hc : C.Monic) :
    |(if A.natDegree < h ∧ C.natDegree ≤ j then
        W.Hpair G A C * goodAvg (W.rad G) (j-C.natDegree) else 0) -
     (if (A*C).natDegree ≤ 20*n then W.Hpair G A C else 0) * goodAvg (W.rad G) z| ≤
      (B:ℝ)^3 * (Fintype.card F : ℝ)^(W.penalty r) / (Fintype.card F : ℝ)^(min h j) := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hp := zero_lt_one.trans_le hq
  have hd := ha.natDegree_mul hc
  have hn := hw.cut.zn
  have hz' := hw.cut.hz
  by_cases haj : A.natDegree < h ∧ C.natDegree ≤ j
  · have hdeg : (A*C).natDegree ≤ 20*n := by omega
    rw [ite_eq_left haj,ite_eq_left hdeg,← mul_sub,abs_mul]
    have ht := hs.good _ (rad_ne_swap hw hg) (rad_deg_swap hw hg hz)
      (j-C.natDegree) z (by omega) (by omega)
    apply (mul_le_mul (Hpair_bound hs hw G ha hc hdeg) ht (abs_nonneg _)
      (by positivity)).trans
    rw [div_mul_div_comm,← pow_add]
    exact div_le_div₀ (by positivity) (le_of_eq (by ring)) (by positivity)
      (pow_le_pow_right₀ hq (by omega))
  rw [ite_eq_right haj,zero_sub,abs_neg]
  by_cases hdeg : (A*C).natDegree ≤ 20*n
  · rw [ite_eq_left hdeg,abs_mul,abs_of_nonneg (goodAvg_nonneg _ _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (goodAvg_le_one _ _)).trans ?_
    refine (Hpair_bound hs hw G ha hc hdeg).trans ?_
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs.one (by norm_num : 2 ≤ 3)) (by positivity)) (by positivity)
      (pow_le_pow_right₀ hq (by omega))
  rw [ite_eq_right hdeg,zero_mul,abs_zero]
  positivity

set_option maxHeartbeats 1600000 in
theorem short_diff (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree ≤ z) (hj : j < d-h) :
    |W.shortDensity G h j n - W.mainDensity G z n| ≤
      (B:ℝ)^5 * (Fintype.card F : ℝ)^(W.penalty r) / (Fintype.card F : ℝ)^(min h j) := by
  have hk := rad_ne_swap hw hg
  have ht := hs.smooth _ hk (rad_deg_swap hw hg hz)
  rw [shortDensity,mainDensity,sum_mul,←sum_sub_distrib]
  let U := (B:ℝ)^3 * (Fintype.card F : ℝ)^(W.penalty r) / (Fintype.card F : ℝ)^(min h j)
  have hu : 0 ≤ U := by unfold U; positivity
  refine le_trans (b:=(B:ℝ)*(B*U)) ?_ (le_of_eq (by unfold U; ring))
  refine budget_abs ht (by positivity) fun A ha => ?_
  rw [sum_mul,←sum_sub_distrib]
  refine budget_abs ht hu fun C hc => ?_
  exact Hpair_diff hs hw hg hz hj ((swap_bad hk).mp ha).1 ((swap_bad hk).mp hc).1

set_option maxHeartbeats 1600000 in
theorem main_bound (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree ≤ z) :
    |W.mainDensity G z n| ≤ (B:ℝ)^4 * (Fintype.card F : ℝ)^(W.penalty r) := by
  have hk := rad_ne_swap hw hg
  have ht := hs.smooth _ hk (rad_deg_swap hw hg hz)
  have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [mainDensity,abs_mul,abs_of_nonneg (goodAvg_nonneg _ _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (goodAvg_le_one _ _)).trans ?_
  let U := (B:ℝ)^2*(Fintype.card F : ℝ)^(W.penalty r)
  have hu : 0 ≤ U := by unfold U; positivity
  refine le_trans (b:=(B:ℝ)*(B*U)) ?_ (le_of_eq (by unfold U; ring))
  refine budget_abs ht (by positivity) fun A ha => budget_abs ht hu fun C hc => ?_
  split
  · rename_i hd
    exact (Hpair_bound hs hw G ((swap_bad hk).mp ha).1 ((swap_bad hk).mp hc).1 hd).trans
      (div_le_self hu (one_le_pow₀ hq))
  rwa [abs_zero]

end Box
end FruitG1.LeftGain
end
end

-- LGMean
section
/-! Linearity and comparison for finite arithmetic means. -/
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


set_option maxHeartbeats 1600000 in
lemma mean2_congr (f g : F[X] → F[X] → ℝ)
    (he : ∀ x ∈ V F d, ∀ y ∈ V F d, f x y = g x y) :
    mean2 d f = mean2 d g := by
  unfold mean2
  exact congrArg (fun a : ℝ => a / _) (sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => he x.val x.property y.val y.property)

set_option maxHeartbeats 1600000 in
lemma mean2_sum {ι : Type} (d : ℕ) (I : Finset ι) (f : ι → F[X] → F[X] → ℝ) :
    mean2 d (fun x y => ∑ i ∈ I, f i x y) = ∑ i ∈ I, mean2 d (f i) := by
  unfold mean2
  rw [←sum_div]
  congr 1
  rw [sum_comm (s:=I)]
  refine sum_congr rfl fun x _ => sum_comm

set_option maxHeartbeats 1600000 in
lemma mean2_smul (d : ℕ) (r : ℝ) (f : F[X] → F[X] → ℝ) :
    mean2 d (fun x y => r*f x y) = r*mean2 d f := by
  simp only [mean2,←mul_sum,mul_div_assoc]

set_option maxHeartbeats 1600000 in
lemma mean2_abs_diff (f g H : F[X] → F[X] → ℝ)
    (he : ∀ x ∈ V F d, ∀ y ∈ V F d, |f x y - g x y| ≤ H x y) :
    |mean2 d f - mean2 d g| ≤ mean2 d H := by
  unfold mean2
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (Fintype.card F:ℝ)^(2*d))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ =>
    he x.val x.property y.val y.property

namespace Box
variable {W : Box F} {h : ℕ}

set_option maxHeartbeats 1600000 in
lemma disc_eq (W : Box F) (z d : ℕ) (G : F[X]) :
    W.disc z d G = mean2 d (W.total G z) -
      (∑ P : M F z, if G ∣ P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0) := by
  have h (x y : F[X]) : W.total G z x y =
      ∑ P : M F z, if G ∣ P.val ∧ IsCoprime P.val W.D then
        (if W.Y x y ≠ 0 then (nu W.S W.E W.A W.a W.a' P.val (W.lx x) (W.ry y) : ℝ) else 0)
      else 0 := by
    by_cases h : W.Y x y = 0 <;> simp [total,weight,guardNu,h]
  unfold disc
  rw [show W.total G z = _ from funext fun x => funext fun y => h x y,
    mean2_sum d univ (fun P : M F z => fun x y =>
      if G ∣ P.val ∧ IsCoprime P.val W.D then
        if W.Y x y ≠ 0 then (nu W.S W.E W.A W.a W.a' P.val (W.lx x) (W.ry y) : ℝ) else 0
      else 0),← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : G ∣ P.val ∧ IsCoprime P.val W.D
  · simp only [ite_eq_left hp]
    rfl
  · simp [hp,mean2]

omit [Fintype F] in
set_option maxHeartbeats 1600000 in
lemma Ydeg (hw : W.Ready n z d m h s r) {x y : F[X]}
    (hx : x ∈ V F d) (hy : y ∈ V F d) :
    (W.Y x y).natDegree ≤ 20*n := by
  by_cases he : W.Y x y = 0
  · simp [he]
  have hn := hw.cut.zn
  have hv := hw.cut.hz
  have ht := (mem_lt_iff he).mp (hw.high x hx y hy)
  omega

end Box
end FruitG1.LeftGain
end
end

-- LGLocalLift
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg LocalArith

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma LocalArith.isUnit_left {x y : F[X]} (h : P ∣ x*y-1) : IsCoprime P x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k,y, by linear_combination hk⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lifts_first_inj (hS : S ≠ 0) (hP : P.Monic) (E A : F[X]) :
    Set.InjOn Prod.fst (↑(lifts S E A P) : Set (LocalArith.Box P)) := by
  rintro ⟨x,y⟩ hxy ⟨w,z⟩ hwz h
  change x=w at h
  subst w
  have hy : P*S ∣ (E+S*x.val)*(A+S*y.val)-1 := (mem_filter.mp hxy).2
  have hz : P*S ∣ (E+S*x.val)*(A+S*z.val)-1 := (mem_filter.mp hwz).2
  have hu := isUnit_left ((dvd_mul_right P S).trans hy)
  have d := dvd_sub hy hz
  rw [sub_sub_sub_cancel_right, ← mul_sub,add_sub_add_left_eq_sub,← mul_sub,
      mul_left_comm _ S,mul_comm S,mul_dvd_mul_iff_right hS] at d
  exact Prod.ext rfl (eq_of_mod hP (hu.dvd_of_dvd_mul_left d))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lifts_le (hS : S ≠ 0) (hP : P.Monic) (E A : F[X]) :
    (lifts S E A P).card ≤ Fintype.card F ^ P.natDegree := by
  rw [← card_V F P.natDegree, ← card_univ]
  exact card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) (lifts_first_inj hS hP E A)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lifts_good (hS : S ≠ 0) (he : S ∣ E*A-1) (hP : P.Monic) (hg : IsCoprime P S) :
    (lifts S E A P).card = phi P := by
  unfold phi
  refine card_bij (fun p _ => rep hP (E+S*p.1.val)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    have hx : P*S ∣ (E+S*x.val)*(A+S*y.val)-1 := (mem_filter.mp h).2
    have hr := dvd_mul_of_dvd_left (rep_mod hP (E+S*x.val)) (A+S*y.val)
    have hi := dvd_add hr ((dvd_mul_right P S).trans hx)
    rw [sub_mul,sub_add_sub_cancel] at hi
    exact mem_filter.mpr ⟨mem_univ _,(isUnit_left hi).symm⟩
  · intro p hp q hq h
    apply lifts_first_inj hS hP E A hp hq
    have h' := rep_equal hP (x := E+S*p.1.val) (y := E+S*q.1.val) h
    rw [add_sub_add_left_eq_sub,← mul_sub] at h'
    exact eq_of_mod hP (hg.dvd_of_dvd_mul_left h')
  · intro r hr
    have hunit : IsCoprime P r.val := (mem_filter.mp hr).2.symm
    obtain ⟨x,hx,_⟩ := affine hP hg E r.val
    obtain ⟨y,hy,_⟩ := LocalArith.solve hP (hunit.mul_right hg) (1-r.val*A)
    have hl : P ∣ (E+S*x.val)*(A+S*y.val)-1 := by
      obtain ⟨w,hw⟩ := hx
      obtain ⟨z,hz⟩ := hy
      refine ⟨w*(A+S*y.val)+z,?_⟩
      linear_combination (A+S*y.val)*hw + hz
    refine ⟨(x,y),mem_filter.mpr ⟨mem_univ _,(lift_iff he hg x.val y.val).mpr hl⟩,?_⟩
    exact eq_of_mod hP (by
      simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hP (E+S*x.val)) hx)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_total (S E A a a' : F[X]) (hP : P.Monic) :
    (∑ p : LocalArith.Box P, nu S E A a a' P p.1.val p.2.val) = (lifts S E A P).card := by
  simp only [nu,card_filter]
  rw [sum_comm]
  trans ∑ _x ∈ lifts S E A P, 1
  · refine sum_congr rfl fun x _ => ?_
    let y : LocalArith.Box P := (rep hP (a*x.1.val),rep hP (a'*x.2.val))
    rw [sum_eq_single y]
    · exact ite_eq_left ⟨(dvd_sub_comm.mp (rep_mod hP _)),(dvd_sub_comm.mp (rep_mod hP _))⟩
    · intro z _ hz
      apply ite_eq_right
      intro h
      apply hz
      symm
      exact Prod.ext (eq_of_mod hP (by
        simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hP (a*x.1.val)) h.1))
        (eq_of_mod hP (by
          simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hP (a'*x.2.val)) h.2))
    · simp
  · simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_good (hS : S ≠ 0) (he : S ∣ E*A-1) (hP : P.Monic)
    (hg : IsCoprime P (a*a'*S)) :
    ((univ : Finset (V F P.natDegree × V F P.natDegree)).filter
      fun p => P ∣ detQ S E A a a' p.1.val p.2.val).card = phi P := by
  rw [card_filter, ← lifts_good hS he hP hg.of_mul_right_right,
    ← nu_total S E A a a' hP]
  exact sum_congr rfl fun p _ => (nu_good hS he hP hg _ _).symm


end FruitG1.LeftGain
end
end

-- LGSwapClose
section
/-! Exact full-width density after splitting the bad factors.
The only cost in passing to the common density comes from the
totient average and the missing high-degree bad factors. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough
noncomputable section
namespace FruitG1.LeftGain.Box
variable {F : Type} [Field F] [Fintype F] {G C T : F[X]} {z d m h s r n B : ℕ}
variable {W : Box F}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem full_density_le (hS : W.S≠0) (G : F[X]) (hc : C.Monic) :
    |W.fullDensity G C| ≤ 1/(Fintype.card F : ℝ)^C.natDegree := by
  have hq : 0<(Fintype.card F : ℝ) := by positivity
  unfold fullDensity
  split
  · rw [abs_of_nonneg (by positivity : 0 ≤ ((lifts W.S W.E W.A C).card:ℝ)/(Fintype.card F : ℝ)^(2*C.natDegree))]
    refine (div_le_div_of_nonneg_right
      (show ((lifts W.S W.E W.A C).card:ℝ) ≤ (Fintype.card F : ℝ)^C.natDegree by
        exact_mod_cast lifts_le hS hc W.E W.A) (by positivity)).trans_eq ?_
    rw [two_mul,pow_add]
    field_simp
  rw [abs_zero]
  positivity

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem full_density_mul (hS : W.S≠0) (he : W.S∣W.E*W.A-1) (hc : C.Monic)
    (ht : T.Monic) (hct : IsCoprime C T) (hg : IsCoprime T (W.rad G)) :
    W.fullDensity G (C*T)=W.fullDensity G C*((phi T:ℝ)/(Fintype.card F : ℝ)^(2*T.natDegree)) := by
  unfold rad at hg
  have hs := hg.of_mul_right_left.of_mul_right_left.of_mul_right_right
  rw [fullDensity,fullDensity,if_congr (swap_guard_iff (P:=C) hg) rfl rfl,
    lifts_mul hS he hc ht hct,lifts_good hS he ht hs,hc.natDegree_mul ht,
    Nat.mul_add,pow_add,Nat.cast_mul]
  split
  · rw [div_mul_div_comm]
  rw [zero_mul]

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem full_sum (hS : W.S≠0) (he : W.S∣W.E*W.A-1) (hK : W.rad G≠0)
    (hz : z≤20*n) :
    (∑ P : M F z,if G∣P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0) =
      ∑ C∈bad (W.rad G) (20*n),if C.natDegree≤z then
        W.fullDensity G C * goodAvg (W.rad G) (z-C.natDegree) else 0 := by
  have e (P : M F z) :
      (if G∣P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0)=
        W.fullDensity G P.val := by
    rw [fullDensity]
    split
    · next h =>
        refine (full_box W.S W.E W.A W.a W.a' W.β W.γ P.property.1 P.property.2 h.2).trans ?_
        exact congrArg (fun t : ℕ => ((lifts W.S W.E W.A P.val).card:ℝ)/(Fintype.card F : ℝ)^(2*t))
          P.property.2.symm
    rfl
  simp_rw [e]
  rw [swap_split_sum (W.rad G) (20*n) hK z hz (W.fullDensity G),sum_filter]
  refine sum_congr rfl fun C ha => ?_
  have hc := ((swap_bad hK).mp ha).1
  split
  · rw [goodAvg,sum_div,mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : IsCoprime T.val (W.rad G)
    · rw [ite_eq_left ht,ite_eq_left ht,
        full_density_mul hS he hc T.property.1 (swap_coprime hK ha ht).symm ht,T.property.2]
    rw [ite_eq_right ht,ite_eq_right ht,zero_div,mul_zero]
  rfl

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem full_term_bound (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree≤z) (hc : C.Monic) :
    |W.fullDensity G C * goodAvg (W.rad G) z -
      (if C.natDegree≤z then W.fullDensity G C*goodAvg (W.rad G) (z-C.natDegree) else 0)| ≤
      (B:ℝ)/(Fintype.card F : ℝ)^z := by
  have hq : 1≤(Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hp := zero_lt_one.trans_le hq
  have h := full_density_le hw.hs G hc
  by_cases hdeg : C.natDegree≤z
  · rw [ite_eq_left hdeg,←mul_sub,abs_mul]
    have hn : z≤20*n := by have := hw.cut.zn; omega
    have hv := hs.good _ (rad_ne_swap hw hg) (rad_deg_swap hw hg hz) z (z-C.natDegree) hn
      ((Nat.sub_le _ _).trans hn)
    rw [min_eq_right (Nat.sub_le ..)] at hv
    refine (mul_le_mul h hv (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le hdeg,one_mul]
  rw [ite_eq_right hdeg,sub_zero,abs_mul,abs_of_nonneg (goodAvg_nonneg _ _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (goodAvg_le_one _ _)).trans (h.trans ?_)
  exact (div_le_div_of_nonneg_left zero_le_one (pow_pos hp z)
    (pow_le_pow_right₀ hq (le_of_not_ge hdeg))).trans
      (div_le_div_of_nonneg_right hs.one (by positivity))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem main_close_sq (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree≤z) :
    |W.mainDensity G z n -
      ∑ P : M F z,if G∣P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0| ≤
      (B:ℝ)^2/(Fintype.card F : ℝ)^z := by
  have hk := rad_ne_swap hw hg
  have hc := hs.smooth _ hk (rad_deg_swap hw hg hz)
  have hn : z≤20*n := by have := hw.cut.zn; omega
  rw [main_eq hw.hs hk,full_sum hw.hs hw.he hk hn,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun C hC =>
    full_term_bound hs hw hg hz ((swap_bad hk).mp hC).1).trans ?_)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,pow_two]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity)) (by positivity)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 9200 in
theorem main_close (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree≤z) :
    |W.mainDensity G z n -
      ∑ P : M F z,if G∣P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0| ≤
      (B:ℝ)^6/(Fintype.card F : ℝ)^z :=
  (main_close_sq hs hw hg hz).trans
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hs.one (by decide)) (by positivity))

end FruitG1.LeftGain.Box
end
end

-- LGSwapLong
section
/-! The discarded large first divisor is detected by a divisor of Y.
Counting the second bad factor only among divisors of Y avoids any
degree restriction on the guard G. The case Y = 0 is excluded exactly. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough
noncomputable section
namespace FruitG1.LeftGain.Box
variable {F : Type} [Field F] [Fintype F] {G A C x y : F[X]}
variable {z d m h s r n B j : ℕ} {W : Box F}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 9200 in
theorem long_exact (hw : W.Ready n z d m h s r) (hg : G.Monic)
    (hj : j<d-h) (hy : W.stratum z j x y) :
    W.total G z x y =
      ∑ A ∈ bad (W.rad G) (20*n), ∑ C ∈ bad (W.rad G) (20*n),
        if C.natDegree≤j then W.splitTerm G A C j x y else 0 := by
  have hn : z+j≤20*n := by have := hw.cut.zn;have := hw.cut.hz;omega
  have h0 : detQ W.S W.E W.A W.a W.a' (W.lx x) (W.ry y)≠0 := hy.1
  have he := swap_guard hw.hs hw.he (rad_ne_swap hw hg) h0 hy.2 hn
  rw [total,ite_eq_left hy.1]
  refine he.trans ?_
  refine sum_congr rfl fun A _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun C _ => ?_
  by_cases hc : C.natDegree≤j
  · rw [ite_eq_left hc,ite_eq_left hc,splitTerm]
    refine sum_congr rfl fun T _ => ?_
    simp only [term,Y,adj,weight,rad,ite_and]
    refine if_congr Iff.rfl ?_ rfl
    exact if_congr Iff.rfl rfl rfl
  rw [ite_eq_right hc,ite_eq_right hc]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 9200 in
theorem long_split_cap (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (ha : A.Monic) (had : A.natDegree≤20*n)
    (hy : W.Y x y≠0) (hy' : (W.Y x y).natDegree≤20*n) (G C : F[X]) (j : ℕ) :
    |W.splitTerm G A C j x y| ≤
      if A∣W.Y x y ∧ C∣W.Y x y then (B:ℝ)^2*(Fintype.card F : ℝ)^W.common else 0 := by
  let D := W.Y x y
  let T := (univ : Finset (M F (j-C.natDegree))).filter
    (fun U => IsCoprime U.val (W.rad G) ∧ A*C*U.val∣D)
  have hv (U : M F (j-C.natDegree)) (hu : U∈T) : A*C*U.val∣D :=
    (mem_filter.mp hu).2.2
  have hcard : T.card≤B := by
    refine (card_le_card_of_injOn (fun U => U.val) ?_
      (fun _ _ _ _ e => Subtype.ext e)).trans (hs.loss D hy hy')
    intro U hu
    exact (mem_monicDivisors_iff hy).mpr ⟨U.property.1,(dvd_mul_left U.val (A*C)).trans (hv U hu)⟩
  have he : W.splitTerm G A C j x y=∑ _ ∈ T,W.adj G A x y := by
    unfold T splitTerm D
    rw [sum_filter]
    simp only [term,ite_and]
  rw [he]
  split
  · rw [sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (Nat.cast_le.mpr hcard) (cap_adj hs hw ha had G x y)
      (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  next hn =>
    have hempty : T=∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      have hdiv := (dvd_mul_right (A*C) U.val).trans (hv U hu)
      exact hn ⟨(dvd_mul_right _ _).trans hdiv,(dvd_mul_left _ _).trans hdiv⟩
    rw [hempty,sum_empty,abs_zero]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 9200 in
theorem long_layer (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hj : j<d-h) (hy : W.stratum z j x y) :
    |W.total G z x y-W.shortTotal G h j n x y| ≤
      (B:ℝ)^3*(Fintype.card F : ℝ)^W.common*(∑ A∈bad (W.rad G) (20*n),
        if h≤A.natDegree ∧ A∣W.Y x y then (1:ℝ) else 0) := by
  have hk := rad_ne_swap hw hg
  have hyn : (W.Y x y).natDegree≤20*n := by
    rw [hy.2];have := hw.cut.zn;have := hw.cut.hz;omega
  let K := bad (W.rad G) (20*n)
  have hcnt : (K.filter (fun C => C∣W.Y x y)).card ≤ B := by
    refine (card_le_card ?_).trans (hs.loss (W.Y x y) hy.1 hyn)
    intro C hc
    obtain ⟨hC,hcov⟩ := mem_filter.mp hc
    exact (mem_monicDivisors_iff hy.1).mpr ⟨((swap_bad hk).mp hC).1,hcov⟩
  rw [long_exact hw hg hj hy,shortTotal,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A ha => ?_)
  obtain ⟨hm,_,hn⟩ := (swap_bad hk).mp ha
  rw [←sum_sub_distrib]
  by_cases hA : A.natDegree<h
  · simp [hA,not_le.mpr hA]
  have hle := le_of_not_gt hA
  by_cases hd : A∣W.Y x y
  · rw [ite_eq_left ⟨hle,hd⟩,mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ C ∈ K, if C∣W.Y x y then (B:ℝ)^2*(Fintype.card F : ℝ)^W.common else 0 := by
        refine sum_le_sum fun C _ => ?_
        have hc := long_split_cap hs hw hm hn hy.1 hyn G C j
        by_cases hC : C.natDegree≤j
        · simpa only [hC,hA,hd,true_and,false_and,ite_true,ite_false,sub_zero] using hc
        simp only [hC,and_false,ite_false,sub_zero,abs_zero]
        split <;> positivity
      _ ≤ _ := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt)
          (by positivity : 0≤(B:ℝ)^2*(Fintype.card F : ℝ)^W.common)).trans_eq (by ring)
  have hempty (C : F[X]) : W.splitTerm G A C j x y=0 := by
    have e := long_split_cap hs hw hm hn hy.1 hyn G C j
    rw [ite_eq_right (fun h => hd h.1)] at e
    exact abs_nonpos_iff.mp e
  simp [hempty,hd]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 9200 in
theorem long_point (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hx : x∈V F d) (hy : y∈V F d) :
    |W.total G z x y -
       (∑ j ∈ range (d-h),if W.stratum z j x y then W.shortTotal G h j n x y else 0)| ≤
      (B:ℝ)^3*(Fintype.card F : ℝ)^W.common*(∑ A∈bad (W.rad G) (20*n),
        if h≤A.natDegree ∧ A∣W.Y x y then (1:ℝ) else 0) := by
  by_cases hex : ∃ j∈range (d-h),W.stratum z j x y
  · obtain ⟨j,hj,hf⟩ := hex
    rw [sum_eq_single_of_mem j hj,ite_eq_left hf]
    · exact long_layer hs hw hg (mem_range.mp hj) hf
    intro k _ hk
    exact ite_eq_right (fun he => hk (Nat.add_left_cancel (he.2.symm.trans hf.2)))
  have ht : W.total G z x y=0 := by
    rw [total]
    split
    · next hf =>
        have hy' : (W.Y x y).natDegree < z+(d-h) :=
          (natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp (hw.high x hx y hy))
        refine sum_eq_zero fun P _ => ?_
        by_contra hn
        have hcov := natDegree_le_of_dvd (guard_dvd hw.hs hn) hf
        rw [P.property.2] at hcov
        change z ≤ (W.Y x y).natDegree at hcov
        exact hex ⟨(W.Y x y).natDegree-z,mem_range.mpr (by omega),hf,by omega⟩
    rfl
  rw [ht,sum_eq_zero (fun j hj => ite_eq_right (fun h => hex ⟨j,hj,h⟩)),sub_zero,abs_zero]
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => ?_)
  split <;> norm_num

end FruitG1.LeftGain.Box
end
end

-- LGLocalNu
section
/-! Summary of the exact local CRT and divisibility criterion. -/
end

-- LGLocalDense
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg LocalArith

variable {C T D : F[X]}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma dense_crt (hC : C.Monic) (hT : T.Monic) (hc : IsCoprime C T)
    (f g : F[X] → F[X] → ℝ)
    (hf : ∀ {x y z w}, C ∣ x-z → C ∣ y-w → f x y = f z w)
    (hg : ∀ {x y z w}, T ∣ x-z → T ∣ y-w → g x y = g z w) :
    (∑ x : V F (C*T).natDegree, ∑ y : V F (C*T).natDegree,
      f x.val y.val * g x.val y.val) =
    (∑ x : V F C.natDegree, ∑ y : V F C.natDegree, f x.val y.val) *
      (∑ x : V F T.natDegree, ∑ y : V F T.natDegree, g x.val y.val) := by
  calc
    _ = ∑ z : LocalArith.Box C × LocalArith.Box T, f z.1.1.val z.1.2.val * g z.2.1.val z.2.2.val := by
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (table hC hT hc)
      intro z
      exact congrArg₂ (· * ·) (hf (rep_mod hC z.1.val) (rep_mod hC z.2.val)).symm
        (hg (rep_mod hT z.1.val) (rep_mod hT z.2.val)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum]
      rw [← sum_mul,Fintype.sum_prod_type,Fintype.sum_prod_type]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
def LocalArith.affinePerm (hC : C.Monic) (hc : IsCoprime D C) (β : F[X]) :
    V F C.natDegree ≃ V F C.natDegree :=
  Equiv.ofBijective (fun x => rep hC (β+D*x.val)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro x y he
    have h := rep_equal hC (x := β+D*x.val) (y := β+D*y.val) he
    rw [add_sub_add_left_eq_sub, ← mul_sub] at h
    exact eq_of_mod hC (hc.symm.dvd_of_dvd_mul_left h))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma dense_affine (hC : C.Monic) (hc : IsCoprime D C)
    (f : F[X] → F[X] → ℝ)
    (hf : ∀ {x y z w}, C ∣ x-z → C ∣ y-w → f x y = f z w)
    (β γ : F[X]) :
    (∑ x : V F C.natDegree, ∑ y : V F C.natDegree, f (β+D*x.val) (γ+D*y.val)) =
      ∑ x : V F C.natDegree, ∑ y : V F C.natDegree, f x.val y.val := by
  apply Fintype.sum_equiv (affinePerm hC hc β)
  intro x
  apply Fintype.sum_equiv (affinePerm hC hc γ)
  intro y
  exact (hf (rep_mod hC (β+D*x.val)) (rep_mod hC (γ+D*y.val))).symm

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_congr (hS : S ≠ 0) (he : S ∣ E*A-1) (a a' : F[X]) {w z : F[X]}
    (hx : P ∣ u-w) (hy : P ∣ v-z) :
    P ∣ detQ S E A a a' u v - detQ S E A a a' w z := by
  rw [detQ_expand hS he,detQ_expand hS he]
  obtain ⟨r,hr⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨(S*v+a'*A)*r + (a*E+S*w)*l,?_⟩
  linear_combination (S*v+a'*A)*hr + (a*E+S*w)*hl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_congr (S E A a a' : F[X]) {w z : F[X]}
    (hx : P ∣ u-w) (hy : P ∣ v-z) :
    nu S E A a a' P u v = nu S E A a a' P w z := by
  have H {a b : F[X]} (h : P ∣ a-b) (x : F[X]) : P ∣ x-a ↔ P ∣ x-b := by
    rw [show x-b=x-a+(a-b) by ring,dvd_add_left h]
  unfold nu
  exact congrArg Finset.card (filter_congr fun _ _ => and_congr (H hx _) (H hy _))


end FruitG1.LeftGain
end
end

-- LGLocalGood
section
/-! Public entry points for the coprime density identities. -/
end

-- LGLocalFilter
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg

variable {C T D : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_period (hS : S ≠ 0) (he : S ∣ E*A-1) (a a' β γ D : F[X])
    {x y z w : F[X]} (hx : C ∣ x-z) (hy : C ∣ y-w) :
    C ∣ detQ S E A a a' (β+D*x) (γ+D*y) ↔ C ∣ detQ S E A a a' (β+D*z) (γ+D*w) := by
  have hd : C ∣ detQ S E A a a' (β+D*x) (γ+D*y) - detQ S E A a a' (β+D*z) (γ+D*w) :=
    detQ_congr hS he a a' (by rw [add_sub_add_left_eq_sub,← mul_sub]; exact dvd_mul_of_dvd_right hx D)
      (by rw [add_sub_add_left_eq_sub,← mul_sub]; exact dvd_mul_of_dvd_right hy D)
  exact ⟨fun h => (dvd_sub_right h).mp hd,fun h => (dvd_sub_left h).mp hd⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_uniform (hS : S ≠ 0) (he : S ∣ E*A-1) (hT : T.Monic)
    (hg : IsCoprime T (a*a'*S)) (hD : IsCoprime T D) (β γ : F[X]) :
    (∑ x : V F T.natDegree, ∑ y : V F T.natDegree,
      if T ∣ detQ S E A a a' (β+D*x.val) (γ+D*y.val) then (1:ℝ) else 0) = phi T := by
  let g := fun u v => if T ∣ detQ S E A a a' u v then (1:ℝ) else 0
  have hp : ∀ {x y z w}, T ∣ x-z → T ∣ y-w → g x y = g z w := by
    intro x y z w hx hy
    have hd := detQ_congr hS he a a' hx hy
    have iff : T ∣ detQ S E A a a' x y ↔ T ∣ detQ S E A a a' z w :=
      ⟨fun h => (dvd_sub_right h).mp hd,fun h => (dvd_sub_left h).mp hd⟩
    unfold g
    rw [iff]
  refine (dense_affine hT hD.symm g hp β γ).trans ?_
  rw [← detQ_good hS he hT hg,card_filter]
  push_cast
  rw [Fintype.sum_prod_type]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma dense_filter (hS : S ≠ 0) (he : S ∣ E*A-1) (hC : C.Monic) (hT : T.Monic)
    (hc : IsCoprime C T) (hg : IsCoprime T (a*a'*S)) (hD : IsCoprime T D)
    (β γ : F[X]) (f : F[X] → F[X] → ℝ)
    (hf : ∀ {x y z w}, C ∣ x-z → C ∣ y-w → f x y = f z w) :
    (∑ x : V F (C*T).natDegree, ∑ y : V F (C*T).natDegree,
      if C*T ∣ detQ S E A a a' (β+D*x.val) (γ+D*y.val) then f x.val y.val else 0) =
      (∑ x : V F C.natDegree, ∑ y : V F C.natDegree,
        if C ∣ detQ S E A a a' (β+D*x.val) (γ+D*y.val) then f x.val y.val else 0) *
          phi T := by
  let Y := fun x y => detQ S E A a a' (β+D*x) (γ+D*y)
  let p := fun x y => if C ∣ Y x y then f x y else 0
  let g := fun x y => if T ∣ Y x y then (1:ℝ) else 0
  have hp : ∀ {x y z w}, C ∣ x-z → C ∣ y-w → p x y = p z w := by
    intro x y z w hx hy
    unfold p Y
    rw [detQ_period hS he a a' β γ D hx hy,hf hx hy]
  have ht : ∀ {x y z w}, T ∣ x-z → T ∣ y-w → g x y = g z w := by
    intro x y z w hx hy
    unfold g Y
    rw [detQ_period hS he a a' β γ D hx hy]
  rw [← detQ_uniform hS he hT hg hD β γ]
  refine Eq.trans ?_ (dense_crt hC hT hc p g hp ht)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (if C*T ∣ Y x.val y.val then f x.val y.val else 0) = p x.val y.val * g x.val y.val
  rw [LocalArith.split_linear hc]
  by_cases h : C ∣ Y x.val y.val <;> by_cases k : T ∣ Y x.val y.val <;> simp [p,g,h,k]


end FruitG1.LeftGain
end
end
