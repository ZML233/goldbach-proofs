import Mathlib
import Conjectures.Goldbach.RoughOddCotangentTail
import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions
import Conjectures.Goldbach.RoughOddSignedFourier
import Conjectures.Goldbach.RoughAbsoluteSimplexMajorant
import Conjectures.Goldbach.RoughWeightedDifferenceEnergy
import Conjectures.Goldbach.RoughEvenEnergySeriesCap

/-! # Signed cancellation and absolute tail -/

section OBTrigPart

/- Taylor inequality argument adapted from CotCap.lo in the approved
   Conjectures.Goldbach.RoughEvenEnergySeriesCap (Goldbach community contributors). -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology Interval
namespace OTail.OB

def P (k : ℕ) (z : ℝ) := z^k * (cos (z/2)/sin (z/2))^2

def C (k : ℕ) : ℝ := (-1:ℝ)^((k-2)/2)/(π*k.factorial) * ∫ z in Icc 0 π, P k z

def A (j : ℕ) : ℝ := (∫ z in Icc 0 π, P (2*j+8) z)/(π*(2*j+8).factorial)

lemma nonneg_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f) (h0 : f 0=0)
    (hd : ∀ t, 0≤t → 0≤deriv f t) {t : ℝ} (ht : 0≤t) : 0≤f t := by
  rw [← h0]
  exact monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuous.continuousOn
    hf.differentiableOn (fun y hy => hd _ (interior_subset hy)) (mem_Ici.mpr le_rfl) ht ht

lemma cos_upper (t : ℝ) (ht : 0≤t) : cos t ≤ 1-t^2/2+t^4/24 := by
  have h : 0 ≤ 1-t^2/2+t^4/24-cos t := by
    apply nonneg_deriv (fun x => 1-x^2/2+x^4/24-cos x) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [sin_ge_sub_cube hy]
  linarith

lemma sin_upper (t : ℝ) (ht : 0≤t) : sin t ≤ t-t^3/6+t^5/120 := by
  have h : 0 ≤ t-t^3/6+t^5/120-sin t := by
    apply nonneg_deriv (fun x => x-x^3/6+x^5/120-sin x) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [cos_upper y hy]
  linarith

lemma cos_lower (t : ℝ) (ht : 0≤t) : 1-t^2/2+t^4/24-t^6/720 ≤ cos t := by
  have h : 0 ≤ cos t-(1-t^2/2+t^4/24-t^6/720) := by
    apply nonneg_deriv (fun x => cos x-(1-x^2/2+x^4/24-x^6/720)) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [sin_upper y hy]
  linarith

def q (t : ℝ) := 1-t^2/3-t^4/45-t^6/300

lemma q_nonneg {t : ℝ} (ht : 0≤t) (hu : t≤3/2) : 0≤q t := by
  have h2 := pow_le_pow_left₀ ht hu 2
  have h4 := pow_le_pow_left₀ ht hu 4
  have h6 := pow_le_pow_left₀ ht hu 6
  unfold q
  norm_num at h2 h4 h6
  linarith

lemma q_mul_sin {t : ℝ} (ht : 0≤t) (hu : t≤3/2) : q t * sin t ≤ t*cos t := by
  have hq := q_nonneg ht hu
  have hsq := pow_le_pow_left₀ ht hu 2
  have hpoly :
      q t * (t-t^3/6+t^5/120) ≤ t*(1-t^2/2+t^4/24-t^6/720) := by
    have hb : 0≤11/10800-(t^2)/2700 := by linarith
    have hh : 0≤t^7*(11/10800-t^2/2700)+t^11/36000 := by positivity
    unfold q
    nlinarith only [hh]
  calc
    _ ≤ q t*(t-t^3/6+t^5/120) := mul_le_mul_of_nonneg_left (sin_upper t ht) hq
    _ ≤ _ := hpoly
    _ ≤ _ := mul_le_mul_of_nonneg_left (cos_lower t ht) ht

lemma q_le_cot {t : ℝ} (ht : 0<t) (hu : t≤3/2) : q t ≤ t*(cos t/sin t) := by
  have hsin : 0<sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_gt_three])
  rw [← mul_div_assoc,le_div_iff₀ hsin]
  exact q_mul_sin ht.le hu

def poly (z : ℝ) : ℝ := 4*z^6*(q (z/2))^2

lemma poly_le_P {z : ℝ} (hz : z ∈ Icc 0 3) : poly z ≤ P 8 z := by
  rcases eq_or_lt_of_le hz.1 with h|h
  · subst z
    norm_num [poly,P]
  · have ht : 0<z/2 := by positivity
    have htop : z/2≤3/2 := by linarith [hz.2]
    have hh := pow_le_pow_left₀ (q_nonneg ht.le htop) (q_le_cot ht htop) 2
    unfold poly P
    calc
      _ ≤ 4*z^6*((z/2)*(cos (z/2)/sin (z/2)))^2 :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring

lemma P_nonneg (k : ℕ) {z : ℝ} (hz : z∈Icc 0 π) : 0≤P k z :=
  mul_nonneg (pow_nonneg hz.1 k) (sq_nonneg _)

lemma A_nonneg (j : ℕ) : 0≤ A j := by
  unfold A
  exact div_nonneg (setIntegral_nonneg measurableSet_Icc (fun _ hz => P_nonneg _ hz)) (by positivity)

end OTail.OB
end

end OBTrigPart

section OBNumericPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology Interval
namespace OTail.OB

lemma poly_eq (z : ℝ) : poly z =
    4*z^6-(2/3)*z^8+(1/60)*z^10+(11/21600)*z^12+
    (11/259200)*z^14+(1/1728000)*z^16+(1/92160000)*z^18 := by
  unfold poly q
  ring

def anti (z : ℝ) :=
    (4/7)*z^7-(2/27)*z^9+(1/660)*z^11+(11/280800)*z^13+
    (11/3888000)*z^15+(1/29376000)*z^17+(1/1751040000)*z^19

lemma anti_deriv (z : ℝ) : HasDerivAt anti (poly z) z := by
  rw [poly_eq]
  unfold anti
  have h7 := (hasDerivAt_pow 7 z).const_mul (4/7 : ℝ)
  have h9 := (hasDerivAt_pow 9 z).const_mul (2/27 : ℝ)
  have h11 := (hasDerivAt_pow 11 z).const_mul (1/660 : ℝ)
  have h13 := (hasDerivAt_pow 13 z).const_mul (11/280800 : ℝ)
  have h15 := (hasDerivAt_pow 15 z).const_mul (11/3888000 : ℝ)
  have h17 := (hasDerivAt_pow 17 z).const_mul (1/29376000 : ℝ)
  have h19 := (hasDerivAt_pow 19 z).const_mul (1/1751040000 : ℝ)
  convert (((((h7.sub h9).add h11).add h13).add h15).add h17).add h19 using 1
  ring

lemma poly_int : (∫ z in Icc (0:ℝ) 3, poly z) = (556982360828811:ℝ)/3310827520000 := by
  have hc : Continuous poly := by unfold poly q; fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤3),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => anti_deriv x) (hc.intervalIntegrable _ _)]
  norm_num [anti]

lemma A0_lower (hInt : IntegrableOn (P 8) (Icc 0 π)) : 0.00132 ≤ A 0 := by
  have hsub : Icc (0:ℝ) 3 ⊆ Icc 0 π := Icc_subset_Icc_right pi_gt_three.le
  have hc : Continuous poly := by unfold poly q; fun_prop
  have hP : (∫ z in Icc (0:ℝ) 3, poly z) ≤ ∫ z in Icc 0 π, P 8 z := by
    calc
      _ ≤ ∫ z in Icc (0:ℝ) 3, P 8 z :=
        setIntegral_mono_on hc.integrableOn_Icc (hInt.mono_set hsub) measurableSet_Icc (fun _ hz => poly_le_P hz)
      _ ≤ _ := setIntegral_mono_set hInt (ae_restrict_mem measurableSet_Icc |>.mono (fun _ hz => P_nonneg 8 hz))
        (Filter.Eventually.of_forall fun _ hz => hsub hz)
  rw [poly_int] at hP
  unfold A
  norm_num
  rw [le_div_iff₀ (by positivity)]
  have hp : π < (3.1416:ℝ) := by linarith [pi_lt_d6]
  linarith only [hP,hp]

end OTail.OB
end

end OBNumericPart

section OBSignedPart

/- A_succ_le and even/odd pairing adapted from the approved
   Conjectures.Goldbach.RoughOddCotangentTail, Goldbach community contributors. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology
namespace OTail.OB

lemma A_succ_le (hInt : ∀ k : ℕ, 8 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi))
    (j : ℕ) : A (j + 1) ≤ (Real.pi ^ 2 / 90) * A j := by
  have hk_ge : 8 ≤ 2 * j + 8 := by omega
  have hk_even : Even (2 * j + 8) := ⟨j + 4, by omega⟩
  have hk2_ge : 8 ≤ 2 * (j + 1) + 8 := by omega
  have hk2_even : Even (2 * (j + 1) + 8) := ⟨j + 5, by omega⟩
  have h_pt : ∀ z ∈ Set.Icc 0 Real.pi,
      P (2 * (j + 1) + 8) z ≤ Real.pi ^ 2 * P (2 * j + 8) z := by
    intro z hz
    unfold P
    have heq : 2 * (j + 1) + 8 = 2 * j + 8 + 2 := by omega
    rw [heq, pow_add]
    have hsq : z ^ 2 ≤ Real.pi ^ 2 := by nlinarith [hz.1, hz.2]
    have h1 : z ^ (2 * j + 8) * z ^ 2 ≤ Real.pi ^ 2 * z ^ (2 * j + 8) := by
      have := mul_le_mul_of_nonneg_left hsq (pow_nonneg hz.1 (2 * j + 8))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos (z / 2) / Real.sin (z / 2)))
    linarith
  have h_int : ∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 8) z ≤
      Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z := by
    calc ∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 8) z
        ≤ ∫ z in Set.Icc 0 Real.pi, Real.pi ^ 2 * P (2 * j + 8) z :=
          setIntegral_mono_on (hInt _ hk2_ge hk2_even)
            ((hInt _ hk_ge hk_even).const_mul (Real.pi ^ 2)) measurableSet_Icc h_pt
      _ = Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z :=
          integral_const_mul _ _
  have hfac : ((2 * (j + 1) + 8).factorial : ℝ) ≥ 90 * ((2 * j + 8).factorial : ℝ) := by
    have heq : 2 * (j + 1) + 8 = (2 * j + 8) + 2 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hfac_pos : (0 : ℝ) < (2 * j + 8).factorial := by positivity
    have hmul : (2 * j + 8 + 2 : ℝ) * (2 * j + 8 + 1 : ℝ) ≥ 90 := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    nlinarith
  unfold A
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf1 : (0 : ℝ) < (2 * j + 8).factorial := by positivity
  have hf2 : (0 : ℝ) < (2 * (j + 1) + 8).factorial := by positivity
  have hI : 0 ≤ ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z := setIntegral_nonneg measurableSet_Icc (fun _ hz => P_nonneg _ hz)
  have h1 : (∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 8) z) /
      (Real.pi * (2 * (j + 1) + 8).factorial) ≤
      (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z) /
      (Real.pi * (2 * (j + 1) + 8).factorial) :=
    div_le_div_of_nonneg_right h_int (by positivity)
  have h2 : (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z) /
      (Real.pi * (2 * (j + 1) + 8).factorial) ≤
      (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z) /
      (Real.pi * (90 * (2 * j + 8).factorial)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc (∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 8) z) /
          (Real.pi * (2 * (j + 1) + 8).factorial)
      ≤ (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z) /
          (Real.pi * (90 * (2 * j + 8).factorial)) := le_trans h1 h2
    _ = (Real.pi ^ 2 / 90) *
          ((∫ z in Set.Icc 0 Real.pi, P (2 * j + 8) z) /
          (Real.pi * (2 * j + 8).factorial)) := by field_simp

lemma A_step (hInt : ∀ k : ℕ, 6≤k → Even k → IntegrableOn (P k) (Icc 0 π)) (j : ℕ) :
    A (j+1) ≤ (0.11:ℝ)*A j := by
  have hp : π < 3.1416 := by linarith [pi_lt_d6]
  have h2 : π^2/90 ≤ (0.11:ℝ) := by nlinarith [pi_pos]
  exact (A_succ_le (fun k hk he => hInt k (by omega) he) j).trans
    (mul_le_mul_of_nonneg_right h2 (A_nonneg j))

lemma C_sign (j : ℕ) : C (2*j+8) = -((-1:ℝ)^j)*A j := by
  unfold C A
  rw [show (2*j+8-2)/2=j+3 by omega,pow_add]
  norm_num
  ring

lemma signed_summable (hInt : ∀ k : ℕ, 6≤k → Even k → IntegrableOn (P k) (Icc 0 π)) :
    Summable (fun j : ℕ => C (2*j+8)) := by
  have h := (Conjectures.Goldbach.RoughOddCotangentTail hInt).1
  change Summable (fun j : ℕ => |C (2*j+6)|) at h
  have hshift := (summable_nat_add_iff 1).mpr h
  apply Summable.of_abs
  refine hshift.congr ?_
  intro j
  rw [show 2*(j+1)+6=2*j+8 by omega]

lemma pair_nonpos (hInt : ∀ k : ℕ, 6≤k → Even k → IntegrableOn (P k) (Icc 0 π)) (j : ℕ) :
    C (2*(2*j)+8) + C (2*(2*j+1)+8) ≤ 0 := by
  rw [C_sign,C_sign,pow_add,pow_mul]
  norm_num
  have h := A_step hInt (2*j)
  linarith [A_nonneg (2*j)]

lemma signed_bound (hInt : ∀ k : ℕ, 6≤k → Even k → IntegrableOn (P k) (Icc 0 π)) :
    (∑' j : ℕ, C (2*j+8)) ≤ -0.00117 := by
  let f := fun j : ℕ => C (2*j+8)
  have hs : Summable f := signed_summable hInt
  have he : Summable (fun j : ℕ => f (2*j)) := hs.comp_injective (by intro i j h; change 2*i=2*j at h; omega)
  have ho : Summable (fun j : ℕ => f (2*j+1)) := hs.comp_injective (by intro i j h; change 2*i+1=2*j+1 at h; omega)
  have hb := he.add ho
  have htail : (∑' j : ℕ, (f (2*(j+1)) + f (2*(j+1)+1))) ≤ 0 :=
    tsum_nonpos fun j => pair_nonpos hInt (j+1)
  change (∑' j, f j) ≤ _
  rw [← tsum_even_add_odd (f:=f) he ho,← he.tsum_add ho] -- adjusted below
  have htotal := hb.sum_add_tsum_nat_add 1
  rw [← htotal,Finset.sum_range_one]
  have h0 := A0_lower (hInt 8 (by omega) (by decide))
  have h1 := A_step hInt 0
  have hfirst : f 0+f 1 ≤ -(0.89:ℝ)*A 0 := by
    change C (2*0+8)+C (2*1+8) ≤ -(0.89:ℝ)*A 0
    rw [C_sign,C_sign]
    norm_num
    linarith
  change f 0+f 1+(∑' j : ℕ, (f (2*(j+1))+f (2*(j+1)+1))) ≤ _
  linarith only [hfirst,htail,h0]

end OTail.OB
end

end OBSignedPart

section OBMassPart

noncomputable section
open Real MeasureTheory Set Filter
open scoped Classical Topology
namespace OTail.OB

def signed (k : ℕ) := mass (k:=k) (fun x => v x)

lemma signed_data (k : ℕ) (hk : 6≤k) (he : Even k) :
    Integrable (signed k) ∧ IntegrableOn (P k) (Icc 0 π) ∧ (∫ y, signed k y)=C k :=
  Conjectures.Goldbach.RoughOddSignedFourier k hk he

lemma absolute_data (k : ℕ) (hk : 6≤k) (he : Even k) :
    Integrable (absolute k) ∧ (∫ y, absolute k y)≤CotCap.Q k :=
  Conjectures.Goldbach.RoughAbsoluteSimplexMajorant
    Conjectures.Goldbach.RoughWeightedDifferenceEnergy k hk he

lemma abs_nn (k : ℕ) (y : Fin k → ℝ) : 0≤absolute k y := by
  simp only [absolute,mass]
  split_ifs with h
  · exact div_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (h i).le))
  · rfl

lemma pos_nn (k : ℕ) (y : Fin k → ℝ) : 0≤positive k y := by
  simp only [positive,mass]
  split_ifs with h
  · exact div_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (h i).le))
  · rfl

lemma pos_eq (k : ℕ) (y : Fin k → ℝ) :
    positive k y = (absolute k y+signed k y)/2 := by
  simp only [positive,absolute,signed,mass]
  split_ifs
  · rcases le_total 0 (v (vec y)) with h|h
    · rw [max_eq_left h,abs_of_nonneg h]
      ring
    · rw [max_eq_right h,abs_of_nonpos h]
      ring
  · ring

lemma pos_int (k : ℕ) (hk : 6≤k) (he : Even k) :
    Integrable (positive k) := by
  have h := ((absolute_data k hk he).1.add (signed_data k hk he).1).div_const 2
  convert h using 1
  funext y
  exact pos_eq k y

lemma pos_integral (k : ℕ) (hk : 6≤k) (he : Even k) :
    (∫ y, positive k y) = ((∫ y, absolute k y)+C k)/2 := by
  simp_rw [pos_eq]
  rw [integral_div,integral_add (absolute_data k hk he).1 (signed_data k hk he).1,
    (signed_data k hk he).2.2]

def absSeq (j : ℕ) : ℝ := ∫ y, absolute (2*j+8) y

def posSeq (j : ℕ) : ℝ := ∫ y, positive (2*j+8) y

lemma absSeq_nn (j : ℕ) : 0≤absSeq j := integral_nonneg (abs_nn _)

lemma posSeq_nn (j : ℕ) : 0≤posSeq j := integral_nonneg (pos_nn _)

lemma absSeq_le (j : ℕ) : absSeq j≤CotCap.Q (2*j+8) :=
  (absolute_data _ (by omega) ⟨j+4,by omega⟩).2

lemma Q_summable : Summable (fun j : ℕ => CotCap.Q (2*j+8)) := by
  have h := (summable_nat_add_iff 1).mpr CotCap.result.1
  refine h.congr ?_
  intro j
  rw [show 2*(j+1)+6=2*j+8 by omega]

lemma absSeq_summable : Summable absSeq :=
  Summable.of_nonneg_of_le absSeq_nn absSeq_le Q_summable

lemma abs_tail : (∑' j : ℕ, absSeq (j+9))≤0.00024 := by
  have hsum := (summable_nat_add_iff 9).mpr absSeq_summable
  have hle (j : ℕ) : absSeq (j+9) ≤ 0.000091*(0.61:ℝ)^j := by
    apply (absSeq_le (j+9)).trans
    rw [show 2*(j+9)+8=2*(j+10)+6 by omega]
    exact CotCap.upper j
  have sg := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤0.61) (by norm_num)
  have h := hsum.tsum_le_tsum hle (sg.mul_left (0.000091:ℝ))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤0.61) (by norm_num)] at h
  exact h.trans (by norm_num)

lemma abs_total (hhead : (∑ j ∈ Finset.range 9, ∫ y, absolute (2*j+8) y)≤0.02635) :
    (∑' j : ℕ, absSeq j)≤0.02635+0.00024 := by
  rw [← absSeq_summable.sum_add_tsum_nat_add 9]
  exact add_le_add hhead abs_tail

lemma allP_int (k : ℕ) (hk : 6≤k) (he : Even k) : IntegrableOn (P k) (Icc 0 π) :=
  (signed_data k hk he).2.1

lemma posSeq_eq (j : ℕ) : posSeq j=(absSeq j+C (2*j+8))/2 :=
  pos_integral _ (by omega) ⟨j+4,by omega⟩

end OTail.OB
end

end OBMassPart

section OBPart

noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Classical Topology
namespace OTail

theorem cap_of_head :
    (∑ j ∈ Finset.range 9, ∫ y, absolute (2*j+8) y) ≤ 0.02635 → Cap := by
  intro hhead
  refine ⟨fun k hk he => OB.pos_int k (by omega) he,?_⟩
  intro n
  have ha := OB.absSeq_summable
  have hc := OB.signed_summable OB.allP_int
  have hp : Summable OB.posSeq := by
    have h := (ha.add hc).mul_right ((2:ℝ)⁻¹)
    refine h.congr ?_
    intro j
    rw [OB.posSeq_eq,div_eq_mul_inv]
  have htotal : (∑' j : ℕ, OB.posSeq j) =
      ((∑' j : ℕ, OB.absSeq j)+(∑' j : ℕ, OB.C (2*j+8)))/2 := by
    simp_rw [OB.posSeq_eq,div_eq_mul_inv]
    rw [tsum_mul_right,ha.tsum_add hc]
  have habs := OB.abs_total hhead
  have hsign := OB.signed_bound OB.allP_int
  change ∑ j ∈ range n, OB.posSeq j ≤ _
  calc
    _ ≤ ∑' j : ℕ, OB.posSeq j := hp.sum_le_tsum _ (fun j _ => OB.posSeq_nn j)
    _ ≤ _ := by rw [htotal]; linarith only [habs,hsign]

end OTail
end

end OBPart
