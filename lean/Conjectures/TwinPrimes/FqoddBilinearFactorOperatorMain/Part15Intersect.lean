import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part14Affine
-- SPDX-License-Identifier: Apache-2.0

-- Intersect
namespace ShiftFactor
open Polynomial
open Finset hiding lcm_dvd_iff lcm_ne_zero_iff
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {D G F X₀ P : K[X]} {n l j : ℕ}

lemma Agree.refl (D F : K[X]) (j l : ℕ) : Agree D j l F F := by simp [Agree]

lemma Agree.symm (h : Agree D j l F G) : Agree D j l G F := by
  unfold Agree
  rw [←neg_sub F G,dvd_neg,degree_neg]
  exact h

lemma Agree.trans (h : Agree D j l F G) (h' : Agree D j l G X₀) : Agree D j l F X₀ := by
  unfold Agree
  rw [←sub_add_sub_cancel F G X₀]
  exact ⟨dvd_add h.1 h'.1,(degree_add_le ..).trans_lt (max_lt h.2 h'.2)⟩

lemma Agree.to_dvd (h : Agree D j l F G) (hg : D ∣ G) : D ∣ F :=
  (dvd_sub_left hg).mp h.1

variable [Fintype K] [DecidableEq K]

lemma mem_class : F ∈ classSet D G j l ↔ F ∈ monics K j ∧ Agree D j l F G := mem_filter

lemma class_intersect (hf : X₀ ∈ classSet D G j l) (hp : P ∣ X₀) :
    (classSet D G j l).filter (P ∣ ·) = classSet (GCDMonoid.lcm D P) X₀ j l := by
  have he := (mem_class.mp hf).2
  ext f
  rw [mem_filter,mem_class,mem_class]
  constructor
  · rintro ⟨⟨hm,ha⟩,hd⟩
    have hh := ha.trans he.symm
    exact ⟨hm,lcm_dvd_iff.mpr ⟨hh.1,dvd_sub hd hp⟩,hh.2⟩
  rintro ⟨hm,hc,hl⟩
  obtain ⟨hD,hP⟩ := lcm_dvd_iff.mp hc
  exact ⟨⟨hm,(show Agree D j l f X₀ from ⟨hD,hl⟩).trans he⟩,(dvd_sub_left hp).mp hP⟩

def Uniform (f : K[X] → ℝ) (j n : ℕ) (B : ℝ) :=
  ∀ (D G : K[X]) (l : ℕ), D ≠ 0 → G ∈ monics K j → D.natDegree+l ≤ n →
    |∑ F ∈ classSet D G j l, f F| ≤ B

lemma Uniform.restrict {f : K[X] → ℝ} {B : ℝ} (h : Uniform f j n B) (hb : 0 ≤ B)
    (hd : D ≠ 0) (hp : P ≠ 0) (hl : D.natDegree+l+P.natDegree ≤ n) (G : K[X]) :
    |∑ F ∈ (classSet D G j l).filter (P ∣ ·), f F| ≤ B := by
  rcases eq_empty_or_nonempty ((classSet D G j l).filter (P ∣ ·)) with he|⟨F,hF⟩
  · rwa [he,sum_empty,abs_zero]
  obtain ⟨hf,hP⟩ := mem_filter.mp hF
  rw [class_intersect hf hP]
  refine h _ _ _ (lcm_ne_zero_iff.mpr ⟨hd,hp⟩) (mem_class.mp hf).1 ?_
  have h' := natDegree_le_of_dvd (lcm_dvd (dvd_mul_right D P) (dvd_mul_left P D))
    (mul_ne_zero hd hp)
  rw [natDegree_mul hd hp] at h'
  omega

lemma class_multiple_triv {f : K[X] → ℝ} (hf : ∀ F ∈ monics K j, |f F| ≤ 1) (hp : P.Monic)
    (D G : K[X]) (l : ℕ) :
    |∑ F ∈ (classSet D G j l).filter (P ∣ ·), f F| ≤ (Fintype.card K:ℝ)^j / normP P := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (show (classSet D G j l).filter (P ∣ ·) ⊆
    (monics K j).filter (P ∣ ·) from filter_subset_filter _ (filter_subset _ _))
    (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (sum_le_sum fun F hF => hf _ (mem_filter.mp hF).1).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,normP]
  by_cases hj : j < P.natDegree
  · rw [empty_multiples K hj,card_empty,Nat.cast_zero]
    positivity
  have hh := le_of_not_gt hj
  rw [count_multiple hp hh,Nat.cast_pow,le_div_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel hh]

end
end ShiftFactor

-- Rankin
namespace ShiftFactor
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

lemma tilt_constant {q : ℝ} (hq : 1 < q) {Z : ℕ} (hz : 0 < Z) (C : ℕ) :
    ∀ᶠ u : ℕ in atTop, exp (4*((C:ℝ)*(1+log ↑(u*Z))+1)) ≤ q^u := by
  let B := exp (4*((C:ℝ)+1)) * (Z:ℝ)^(4*C)
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [Plan.powers_vs_exp hb hq zero_lt_one (4*C),eventually_ge_atTop 1] with u hu hu'
  have he : exp (4*((C:ℝ)*(1+log ↑(u*Z))+1)) = B*(u:ℝ)^(4*C) := by
    unfold B
    rw [mul_assoc,←mul_pow,mul_comm (Z:ℝ),←Nat.cast_mul,
      ←exp_log (by positivity : (0:ℝ)<↑(u*Z)^(4*C)),log_pow,←exp_add]
    congr 1
    push_cast
    ring
  rw [one_mul] at hu
  exact he.le.trans (hu.trans (pow_le_pow_right₀ hq.le (Nat.div_le_self _ _)))

lemma tilt_exists {q : ℝ} (hq : 1 ≤ q) (D : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ R : ℝ, 1 ≤ R ∧ R ≤ 3/2 ∧ R^u = q^D := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3/2)).eventually
      (eventually_ge_atTop (q^D))] with u hu hq'
  let R := (q^D)^((u:ℝ)⁻¹)
  have he : R^u = q^D := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  refine ⟨R,Real.one_le_rpow (one_le_pow₀ hq) (by positivity),?_,he⟩
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (by positivity) (by omega : u ≠ 0)).not_ge
    (he.le.trans hq')

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Sifted (U : Finset (K[X])) (u D : ℕ) :=
  ∀ (v r e d : ℕ), v+u ≤ D*r → u*r ≤ e →
    (Fintype.card K:ℝ)^v * tailMass U d e ≤ 1

theorem sifted_eventually (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {Z : ℕ} (hz : 0 < Z) (D : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ (n : ℕ) (H : K[X]), H ≠ 0 → H.natDegree ≤ n →
      (n:ℝ)*(3/4:ℝ)^(u*Z) ≤ 1 → Sifted (obstacle H (u*Z)) u D := by
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α:=K)
  filter_upwards [tilt_exists hq.le D,tilt_constant hq hz (((Fintype.card K)^D)^Z)]
    with u hu he n H hh hn hN v r e d hv hr
  obtain ⟨R,hr1,hr2,heq⟩ := hu
  have hs := tilted_bound hh hn hr1 hr2 hN d
  rw [pow_mul R,heq] at hs
  simp only [Nat.cast_pow] at he
  refine tail_scaled (v:=v) hr1 (obstacle H (u*Z)) d e ((mul_le_mul_of_nonneg_left (hs.trans he) (by positivity)).trans ?_)
  rw [←pow_add]
  refine (pow_le_pow_right₀ hq.le hv).trans ?_
  rw [pow_mul,←heq,←pow_mul]
  exact pow_le_pow_right₀ hr1 hr

end
end ShiftFactor

-- RoughAP
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {U : Finset (K[X])}
  {j n l e : ℕ} {D G : K[X]} {f : K[X] → ℝ} {B : ℝ}

lemma upto_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (upto K n).card ≤ (n+1)*Fintype.card K^n := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), Fintype.card K^n := by
      refine sum_le_sum fun i hi => ?_
      rw [monics_card]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp

def sift (U : Finset (K[X])) (f : K[X] → ℝ) (F : K[X]) := if Rough U F then f F else 0

omit [Fintype K] [DecidableEq K] in
lemma rough_sum (hu : PrimeSet U) (X : Finset (K[X])) (f : K[X] → ℝ) :
    |∑ F ∈ X, sift U f F| ≤ ∑ S ∈ U.powerset, |∑ F ∈ X.filter (block S ∣ ·), f F| := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  have h : ∀ F : K[X], (sift U f F:ℂ) = if avoidsPowers U 1 F then (f F:ℂ) else 0 :=
    fun F => by simp [sift,rough_iff];split <;> simp
  simp_rw [h]
  rw [exclusion_sum hu]
  refine (norm_sum_le _ _).trans ?_
  simp only [pow_one,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,le_refl]

lemma to_soft {X : Finset (K[X])} (hu : PrimeSet U) (hX : ∀ F ∈ X, F ∈ monics K j) (f : K[X] → ℝ) :
    |∑ F ∈ X, sift U f F| ≤ ∑ A ∈ soft U j, |∑ F ∈ X.filter (A ∣ ·), f F| := by
  refine (rough_sum hu X f).trans ?_
  let S := U.powerset.filter fun s => (block s).natDegree ≤ j
  have he : (∑ s ∈ S, |∑ F ∈ X.filter (block s ∣ ·), f F|) =
      ∑ s ∈ U.powerset, |∑ F ∈ X.filter (block s ∣ ·), f F| := by
    refine sum_subset (filter_subset _ _) fun s hs hsn => ?_
    rw [sum_eq_zero,abs_zero]
    intro F hF
    obtain ⟨hf,hd⟩ := mem_filter.mp hF
    obtain ⟨hm,hj⟩ := mem_monics.mp (hX F hf)
    exact (hsn (mem_filter.mpr ⟨hs,(natDegree_le_of_dvd hd hm.ne_zero).trans_eq hj⟩)).elim
  rw [←he]
  have hs (s) (h : s ∈ S) : PrimeSet s := hu.sub (mem_powerset.mp (mem_filter.mp h).1)
  refine sum_le_sum_of_injOn block (fun s h t k => (hs s h).inj (hs t k)) ?_
    (fun _ _ => le_rfl) (fun _ _ _ => abs_nonneg _)
  intro A ha
  obtain ⟨s,h,rfl⟩ := mem_image.mp ha
  exact mem_soft.mpr ⟨(hs s h).monic,(mem_filter.mp h).2,fun P hp hd =>
    mem_powerset.mp (mem_filter.mp h).1 ((hs s h).block_smooth P hp hd)⟩

lemma Uniform.sifted (hu : PrimeSet U) (hf : ∀ F ∈ monics K j, |f F| ≤ 1)
    (h : Uniform f j n B) (hb : 0 ≤ B) (e : ℕ) (he : e ≤ n) :
    Uniform (sift U f) j (n-e)
      (((e:ℝ)+1) * (Fintype.card K:ℝ)^e * B + (Fintype.card K:ℝ)^j * tailMass U j e)
      := by
  intro D G l hd _ hl
  refine (to_soft hu (fun _ hF => (mem_class.mp hF).1) f).trans ?_
  rw [←sum_filter_add_sum_filter_not _ (fun A => A.natDegree ≤ e)]
  apply add_le_add
  · refine (sum_le_sum fun A ha => h.restrict hb hd
      (mem_soft.mp (mem_filter.mp ha).1).1.ne_zero (by have := (mem_filter.mp ha).2;omega) G).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hS : (soft U j).filter (fun A => A.natDegree ≤ e) ⊆ upto K e :=
      fun A ha => mem_upto.mpr ⟨(mem_soft.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((card_le_card hS).trans (upto_bound K e))) hb
  simp only [not_le,tailMass,mul_sum,←mul_div_assoc,mul_one]
  exact sum_le_sum fun A ha => class_multiple_triv hf (mem_soft.mp (mem_filter.mp ha).1).1 D G l

end
end ShiftFactor

-- APSaving
namespace ShiftFactor
open Polynomial Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {n v e j : ℕ} {T q c : ℝ}

lemma pay_poly (hq : 1 < q) (ht : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ e ≤ n, ((e:ℝ)+1)*(n+1:ℝ)*(1+q) ≤ T^n := by
  filter_upwards [eventually_ge_atTop 1,Plan.powers_vs_exp
    (by positivity : 0 < 4*(1+q)) ht zero_lt_one 2] with n hn h e he
  rw [one_mul] at h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he' : (e:ℝ) ≤ n := by exact_mod_cast he
  calc
    _ ≤ (2*(n:ℝ))*(2*(n:ℝ))*(1+q) := by gcongr <;> linarith
    _ = 4*(1+q)*(n:ℝ)^2 := by ring
    _ ≤ _ := h.trans (pow_le_pow_right₀ ht.le (Nat.div_le_self n 2))

lemma pay_powers (hq : 1 < q) (hT : T=q^(c/16)) (h : (v:ℝ)+e+(1/2+c/4)*n ≤ j) :
    q^v*q^e*(Real.sqrt q)^n * (T^n)^4 ≤ q^j := by
  subst T
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity),
    ←pow_add,←Real.rpow_natCast q (v+e),←Real.rpow_natCast q j,
    ←Real.rpow_add (by positivity),←Real.rpow_add (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith

lemma pay_budget (K : Type) [Field K] [Fintype K] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (v e j : ℕ), e ≤ n → (v:ℝ)+e+(1/2+c/4)*n ≤ j →
      (Fintype.card K:ℝ)^v * (((e:ℝ)+1)*(Fintype.card K:ℝ)^e *
        charBudget K n ((Fintype.card K:ℝ)^(c/16))) ≤ (Fintype.card K:ℝ)^j := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q;exact_mod_cast Fintype.one_lt_card (α:=K)
  let T := q^(c/16)
  have ht : 1 < T := Real.one_lt_rpow hq (by positivity)
  filter_upwards [pay_poly hq ht] with n hn v e j he hj
  refine le_trans ?_ (pay_powers hq (show T=q^(c/16) from rfl) hj)
  unfold charBudget
  change q^v * (((e:ℝ)+1)*q^e * (((n:ℝ)+1)*((1+q)*T^n*(Real.sqrt q*T^2)^n))) ≤ _
  rw [mul_pow (Real.sqrt q),←pow_mul, mul_comm 2 n,pow_mul]
  calc
    _ = q^v*q^e*Real.sqrt q^n*(T^n)^3 * (((e:ℝ)+1)*(n+1:ℝ)*(1+q)) := by ring
    _ ≤ q^v*q^e*Real.sqrt q^n*(T^n)^3 * T^n := mul_le_mul_of_nonneg_left (hn e he) (by positivity)
    _ = _ := by ring

lemma add_savings {B C : ℝ} (hq : 2 ≤ q) (h : q^(v+1)*B ≤ q^j) (h' : q^(v+1)*C ≤ 1) :
    B + q^j*C ≤ q^j/q^v := by
  rw [le_div_iff₀ (by positivity)]
  rw [pow_succ] at h h'
  apply le_of_mul_le_mul_right _ (show 0 < q by positivity)
  calc
    _ = q^v*q*B + q^j*(q^v*q*C) := by ring
    _ ≤ q^j+q^j*1 := add_le_add h (mul_le_mul_of_nonneg_left h' (by positivity))
    _ ≤ _ := by nlinarith [show 0 ≤ q^j by positivity]

end
end ShiftFactor
