import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram07
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram02
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram06

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGBadPhi
section
/-! Exact degree-split expansion of the totient average. No squarefree
or monicity assumption on the fixed excluded modulus is required. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

open Conjectures.Goldbach.DswProp26Analytic

omit [Fintype F] in
set_option maxHeartbeats 750000 in
theorem mu_filter (hK : K≠0) (P : F[X]) :
    (if IsCoprime P K then (1:ℝ) else 0)=
      ∑ G ∈ monicDivisors K, if G∣P then (moebius F G:ℝ) else 0 := by
  have n := monic_normalize hK
  have e : monicDivisors K=monicDivisors (normalize K) := by
    ext G
    rw [mem_monicDivisors_iff hK,mem_monicDivisors_iff n.ne_zero,
      (normalize_associated K).dvd_iff_dvd_right]
  rw [e,←coprime_indicator_eq_sum_monicDivisors n]
  refine if_congr ⟨fun h => h.of_isCoprime_of_dvd_right ?_,fun h => h.of_isCoprime_of_dvd_right ?_⟩ rfl rfl
  · exact (normalize_associated K).dvd
  exact (normalize_associated K).symm.dvd

set_option maxHeartbeats 750000 in
def lowMultipleEquiv (hG : G.Monic) (d : ℕ) (hd : G.natDegree≤d) :
    V F (d-G.natDegree) ≃ {x : V F d // G∣x.val} := by
  have e (x : F[X]) : x.degree<↑(d-G.natDegree) ↔ (G*x).degree<↑d := by
    by_cases h : x=0
    · simp [h]
    rw [←natDegree_lt_iff_degree_lt h,←natDegree_lt_iff_degree_lt (mul_ne_zero hG.ne_zero h),
      natDegree_mul hG.ne_zero h]
    omega
  let f : V F (d-G.natDegree) → {x : V F d // G∣x.val} :=
    fun x => ⟨⟨G*x.val,mem_degreeLT.mpr ((e _).mp (mem_degreeLT.mp x.property))⟩,dvd_mul_right _ _⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (mul_left_cancel₀ hG.ne_zero (congrArg (fun z => z.val.val) h))
  rintro ⟨v,⟨x,h⟩⟩
  have t : (G*x).degree<↑d := by rw [←h];exact mem_degreeLT.mp v.property
  exact ⟨⟨x,mem_degreeLT.mpr ((e _).mpr t)⟩,Subtype.ext (Subtype.ext h.symm)⟩

set_option maxHeartbeats 750000 in
theorem lowMultiple_card (hG : G.Monic) (d : ℕ) (hd : G.natDegree≤d) :
    (univ.filter (fun x : V F d => G∣x.val)).card=Fintype.card F^(d-G.natDegree) := by
  rw [←Fintype.card_subtype,←Fintype.card_congr (lowMultipleEquiv hG d hd),card_V]

set_option maxHeartbeats 750000 in
def unitMask (K P : F[X]) : ℝ := if IsCoprime P K then 1 else 0
set_option maxHeartbeats 750000 in
def unitCount (K : F[X]) (d : ℕ) : ℝ := ∑ P : M F d, unitMask K P.val
set_option maxHeartbeats 750000 in
def signedCount (K : F[X]) (d : ℕ) : ℝ :=
  ∑ P : M F d, (moebius F P.val:ℝ)*unitMask K P.val

omit [Fintype F] in
set_option maxHeartbeats 750000 in
theorem unitMask_mul (K P R : F[X]) : unitMask K (P*R)=unitMask K P*unitMask K R := by
  simp only [unitMask,IsCoprime.mul_left_iff]
  by_cases h : IsCoprime P K <;> simp [h]

set_option maxHeartbeats 750000 in
theorem phi_dirConv (hP : P.Monic) :
    (phi P:ℝ)=dirConv (fun G => (moebius F G:ℝ))
      (fun T => (Fintype.card F:ℝ)^T.natDegree) P := by
  have e : (phi P:ℝ)=∑ x : V F P.natDegree, if IsCoprime x.val P then (1:ℝ) else 0 := by
    rw [phi,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [e,dirConv,ite_eq_left hP]
  simp only [coprime_indicator_eq_sum_monicDivisors hP]
  rw [sum_comm]
  refine sum_congr rfl fun G hG => ?_
  obtain ⟨m,t⟩ := (mem_monicDivisors_iff hP.ne_zero).mp hG
  have r := natDegree_le_of_dvd t hP.ne_zero
  have u := div_monic_of_mem_monicDivisors hP hG
  have k : (P/G).natDegree=P.natDegree-G.natDegree := by
    have b := congrArg natDegree (EuclideanDomain.mul_div_cancel' m.ne_zero t)
    rw [natDegree_mul m.ne_zero u.1.ne_zero] at b
    omega
  rw [←sum_filter,sum_const,nsmul_eq_mul,lowMultiple_card m _ r,Nat.cast_pow,k,mul_comm]

set_option maxHeartbeats 750000 in
theorem unitCount_formula (hK : K≠0) (d : ℕ) :
    unitCount K d=∑ G ∈ monicDivisors K, if G.natDegree≤d then
      (moebius F G:ℝ)*(Fintype.card F:ℝ)^(d-G.natDegree) else 0 := by
  simp only [unitCount,unitMask,mu_filter hK]
  rw [sum_comm]
  refine sum_congr rfl fun G hG => ?_
  obtain ⟨m,_⟩ := (mem_monicDivisors_iff hK).mp hG
  by_cases a : G.natDegree≤d
  · rw [ite_eq_left a,←sum_filter,sum_const,nsmul_eq_mul,card_M_dvd_eq m a,Nat.cast_pow,mul_comm]
  have h (R : M F d) : ¬G∣R.val := fun t =>
    a ((natDegree_le_of_dvd t R.property.1.ne_zero).trans_eq R.property.2)
  simp only [h,a,↓reduceIte,sum_const_zero]

set_option maxHeartbeats 750000 in
theorem goodAvg_split (K : F[X]) (d : ℕ) :
    goodAvg K d=(∑ i ∈ range (d+1),
      signedCount K i*(Fintype.card F:ℝ)^(d-i)*unitCount K (d-i))/(Fintype.card F:ℝ)^(2*d) := by
  rw [goodAvg]
  congr 1
  have h (P : M F d) :
      (if IsCoprime P.val K then (phi P.val:ℝ) else 0)=
      dirConv (fun G => (moebius F G:ℝ)) (fun T => (Fintype.card F:ℝ)^T.natDegree) P.val*
        unitMask K P.val := by
    rw [←phi_dirConv P.property.1,unitMask]
    split <;> simp
  simp only [h]
  rw [sum_M_dirConv_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [signedCount,unitCount,sum_mul,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun B _ => by rw [B.property.2,unitMask_mul];ring

end FruitG1.LeftGain
end
end

-- LGBadMain
section
/-! Only indices i + deg G above the smaller cutoff can contribute
to the difference of the two totient averages. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

open OddTwin.Char3Prop26Final

set_option maxHeartbeats 750000 in
def meanTerm (K G : F[X]) (i : ℕ) : ℝ :=
  signedCount K i*(moebius F G:ℝ)/(Fintype.card F:ℝ)^(2*i+G.natDegree)

set_option maxHeartbeats 750000 in
def meanTrunc (K G : F[X]) (i d : ℕ) : ℝ :=
  if i+G.natDegree≤d then meanTerm K G i else 0

set_option maxHeartbeats 750000 in
theorem meanTerm_eq (K G : F[X]) (hi : i≤d) :
    let q := (Fintype.card F:ℝ)
    (signedCount K i*q^(d-i)*(if G.natDegree≤d-i then
       (moebius F G:ℝ)*q^(d-i-G.natDegree) else 0))/q^(2*d)=meanTrunc K G i d := by
  let q := (Fintype.card F:ℝ)
  have hq : 0<q := by unfold q;positivity
  dsimp only
  rw [meanTrunc]
  by_cases h : G.natDegree≤d-i
  · rw [ite_eq_left h,ite_eq_left (by omega),meanTerm,div_eq_div_iff (by positivity) (by positivity)]
    have t : q^(d-i)*q^(d-i-G.natDegree)*q^(2*i+G.natDegree)=q^(2*d) := by
      rw [←pow_add,←pow_add,show d-i+(d-i-G.natDegree)+(2*i+G.natDegree)=2*d by omega]
    linear_combination signedCount K i*(moebius F G:ℝ)*t
  rw [ite_eq_right h,ite_eq_right (by omega),mul_zero,zero_div]

set_option maxHeartbeats 750000 in
theorem goodAvg_formula (hK : K≠0) (hd : d≤N) :
    goodAvg K d=∑ i ∈ range (N+1), ∑ G ∈ monicDivisors K, meanTrunc K G i d := by
  rw [goodAvg_split,sum_div]
  refine Eq.trans (b:=∑ i ∈ range (d+1), ∑ G ∈ monicDivisors K, meanTrunc K G i d) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    rw [unitCount_formula hK,mul_sum,sum_div]
    exact sum_congr rfl fun G _ => meanTerm_eq K G (Nat.le_of_lt_succ (mem_range.mp hi))
  apply sum_subset (range_mono (Nat.succ_le_succ hd))
  intro i _ hi
  rw [mem_range] at hi
  exact sum_eq_zero fun G _ => ite_eq_right (show ¬(i+G.natDegree≤d) by omega)

set_option maxHeartbeats 750000 in
theorem signedCount_bound (K : F[X]) (i : ℕ) :
    |signedCount K i|≤(Fintype.card F:ℝ)^i := by
  rw [signedCount]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _ : M F i, (1:ℝ)) (sum_le_sum fun A _ => ?_) ?_
  · rw [unitMask]
    split
    · rw [mul_one];exact abs_moebius_le_one _
    simp
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,mul_one,Nat.cast_pow]

set_option maxHeartbeats 750000 in
theorem meanTerm_bound (K G : F[X]) (i t : ℕ) (h : t ≤ i + G.natDegree) :
    |meanTerm K G i|≤1/(Fintype.card F:ℝ)^t := by
  let q := (Fintype.card F:ℝ)
  have hq : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  rw [meanTerm,abs_div,abs_of_nonneg (by positivity : 0≤(Fintype.card F:ℝ)^(2*i+G.natDegree)),
    abs_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_moebius_le_one G)).trans (signedCount_bound K i))
    (by positivity)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ hq (by omega)

set_option maxHeartbeats 750000 in
theorem meanTrunc_difference (K G : F[X]) (i d j : ℕ) :
    |meanTrunc K G i d-meanTrunc K G i j|≤1/(Fintype.card F:ℝ)^(min d j) := by
  rw [meanTrunc,meanTrunc]
  split <;> split
  · rw [sub_self,abs_zero];positivity
  · rw [sub_zero];exact meanTerm_bound K G i (min d j) (by omega)
  · rw [zero_sub,abs_neg];exact meanTerm_bound K G i (min d j) (by omega)
  rw [sub_self,abs_zero];positivity

set_option maxHeartbeats 750000 in
theorem goodAvg_difference (hK : K≠0) (hd : d≤N) (hj : j≤N) :
    |goodAvg K d-goodAvg K j|≤
      ((N+1:ℕ):ℝ)*((monicDivisors K).card:ℝ)/(Fintype.card F:ℝ)^(min d j) := by
  rw [goodAvg_formula hK hd,goodAvg_formula hK hj,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _ ∈ range (N+1), ∑ _ ∈ monicDivisors K,
      1/(Fintype.card F:ℝ)^(min d j)) (sum_le_sum fun i _ => ?_) ?_
  · rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => meanTrunc_difference _ _ _ _ _)
  rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

set_option maxHeartbeats 750000 in
theorem goodAvg_eventually (F : Type) [Field F] [Fintype F] {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : F[X], K≠0 → K.natDegree≤20*n →
      ∀ d j : ℕ, d≤20*n → j≤20*n →
      |goodAvg K d-goodAvg K j|≤
        (Fintype.card F:ℝ)^(ε*(n:ℝ))/(Fintype.card F:ℝ)^(min d j) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1<q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  filter_upwards [FruitG1.Reduction.eventually_linear hq (half_pos he) 21,
    eventually_budget F (half_pos he),eventually_ge_atTop (1:ℕ)] with n hn hb hl
  intro K hK hk d j hd hj
  obtain ⟨B,b⟩ := hb
  have p : ((20*n+1:ℕ):ℝ)≤q^(ε/2*(n:ℝ)) := by
    have w : (1:ℝ)≤n := by exact_mod_cast hl
    push_cast
    linarith only [w,hn]
  have t : ((monicDivisors K).card:ℝ)≤q^(ε/2*(n:ℝ)) :=
    (Nat.cast_le.mpr (b.loss K hK hk)).trans b.bound
  apply (goodAvg_difference hK hd hj).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul p t (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_add hp,show ε/2*(n:ℝ)+ε/2*(n:ℝ)=ε*(n:ℝ) by ring]

end FruitG1.LeftGain
end
end

-- LGBadPairs
section
/-! Transfer signed discrepancy at one modulus against unsigned mass
at the other. The coprimality test between the two moduli is exact. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset Filter OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d i j n N : ℕ}
variable {P G K R : F[X]}

open OddTwin.Char3Prop26Final
variable {D : F[X]} {z B : ℕ} {T : ℝ}

set_option maxHeartbeats 750000 in
def divTest (D G : F[X]) (f : M F z → ℝ) :=
  ∑ P : M F z, if G ∣ P.val ∧ IsCoprime P.val D then f P else 0

set_option maxHeartbeats 750000 in
theorem pair_decompose (D : F[X]) (f g : M F z → ℝ) :
    (∑ p ∈ allPairs z D, f p.1*g p.2)=
    ∑ R : M F z, if IsCoprime R.val D then
      g R*(∑ G ∈ monicDivisors R.val, (moebius F G:ℝ)*divTest D G f) else 0 := by
  rw [allPairs,sum_filter,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro R _
  by_cases r : IsCoprime R.val D
  · rw [ite_eq_left r]
    simp only [divTest,Finset.mul_sum]
    rw [sum_comm (s:=monicDivisors R.val)]
    refine sum_congr rfl fun P _ => ?_
    by_cases h : IsCoprime P.val D
    · have e (G : F[X]) :
          g R*((moebius F G:ℝ)*(if G∣P.val ∧ IsCoprime P.val D then f P else 0))=
          f P*g R*(if G∣P.val then (moebius F G:ℝ) else 0) := by
        by_cases u : G∣P.val <;> simp [u,h]
        ring
      simp only [e,←mul_sum,mu_coprime R.property.1]
      by_cases t : IsCoprime P.val R.val
      · simp [h,r,t,t.symm]
      simp [h,r,t,show ¬IsCoprime R.val P.val from fun m => t m.symm]
    simp [h]
  simp [r]

set_option maxHeartbeats 750000 in
theorem divTest_bound {f : M F z → ℝ} (hT : 0≤T)
    (hf : ∀ G : F[X], G.Monic → G.natDegree≤z → |divTest D G f|≤T)
    (budget : ∀ R : M F z, (monicDivisors R.val).card≤B) (R : M F z) :
    |∑ G ∈ monicDivisors R.val, (moebius F G:ℝ)*divTest D G f|≤(B:ℝ)*T := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _ ∈ monicDivisors R.val, T) (sum_le_sum fun G hG => ?_) ?_
  · obtain ⟨m,t⟩ := (mem_monicDivisors_iff R.property.1.ne_zero).mp hG
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one _)).trans
      (hf G m ((natDegree_le_of_dvd t R.property.1.ne_zero).trans_eq R.property.2))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (budget R)) hT

set_option maxHeartbeats 750000 in
theorem pair_transfer {f g : M F z → ℝ} (hT : 0≤T)
    (hf : ∀ G : F[X], G.Monic → G.natDegree≤z → |divTest D G f|≤T)
    (budget : ∀ R : M F z, (monicDivisors R.val).card≤B) :
    |∑ p ∈ allPairs z D, f p.1*g p.2|≤
      (B:ℝ)*T*(∑ R : M F z, if IsCoprime R.val D then |g R| else 0) := by
  rw [pair_decompose,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun R _ => ?_
  split
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (divTest_bound hT hf budget R) (abs_nonneg _)
  simp

set_option maxHeartbeats 750000 in
theorem mu_transport (hs : Scale F n B) (hz : z≤n) (f g : M F z → ℝ)
    {T : ℝ} (hT : 0≤T) (hf : ∀ G : F[X], G.Monic → G.natDegree≤z →
      |∑ P : M F z, if G∣P.val ∧ IsCoprime P.val D then f P else 0| ≤ T) :
    |∑ p ∈ allPairs z D, f p.1*g p.2| ≤
      (B:ℝ)*T*(∑ R : M F z, if IsCoprime R.val D then |g R| else 0) := by
  apply pair_transfer hT hf
  intro R
  exact hs.loss R.val R.property.1.ne_zero (by rw [R.property.2];omega)

set_option maxHeartbeats 750000 in
theorem eventual_scale (F : Type) [Field F] [Fintype F] {η : ℝ} (he : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∃ B : ℕ, Scale F n B ∧ (B:ℝ) ≤ (Fintype.card F:ℝ)^(η*(n:ℝ)) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1<q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  filter_upwards [FruitG1.Reduction.eventually_linear hq (half_pos he) (40+q),
    eventually_budget F (half_pos he),bad_card_eventually F (half_pos he),
    goodAvg_eventually F (half_pos he),eventually_ge_atTop (1:ℕ)] with n hn hb hs hg h1
  obtain ⟨A,ha⟩ := hb
  let x := q^(η/2*(n:ℝ))
  let B := ⌈x⌉₊
  have h1' : (1:ℝ)≤n := by exact_mod_cast h1
  have h : x≤(B:ℝ) := Nat.le_ceil x
  have t : 20*((n:ℝ)+1)≤x := by
    unfold x
    nlinarith only [hn,h1',mul_le_mul_of_nonneg_left h1' hp.le,hp]
  have u : q≤x := by
    unfold x
    nlinarith only [hn,h1',mul_le_mul_of_nonneg_left h1' hp.le]
  have hA : A≤B := Nat.cast_le.mp (ha.bound.trans h)
  refine ⟨B,⟨?_,?_,fun K k d => (ha.loss K k d).trans hA,?_,?_⟩,?_⟩
  · exact_mod_cast t.trans h
  · exact Nat.cast_le.mp (u.trans h)
  · intro K k d
    exact Nat.cast_le.mp ((hs K k d).trans h)
  · intro K k d i j hi hj
    exact (hg K k d i j hi hj).trans (div_le_div_of_nonneg_right h (by positivity))
  have a : 2≤x := by linarith only [t,h1']
  have r : x*x=q^(η*(n:ℝ)) := by
    unfold x
    rw [←Real.rpow_add hp,show η/2*(n:ℝ)+η/2*(n:ℝ)=η*(n:ℝ) by ring]
  refine (Nat.ceil_lt_add_one (by linarith only [a] : 0≤x)).le.trans ?_
  exact (show x+1≤x*x by nlinarith only [a]).trans_eq r

end FruitG1.LeftGain
end
end

-- LGSideFiber
section
/- A fixed inclusion-exclusion divisor gives a single residue class.
   Its multiplicity can be charged to the content of a and P alone. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}

namespace Side

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def fiber (S E a D P β J x : F[X]) : Finset (V F P.natDegree) :=
  univ.filter fun e => J ∣ E+S*e.val ∧ P ∣ a*e.val-(β+D*x)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem cap (hP : P.Monic) (S E a D β J x : F[X]) :
    (fiber S E a D P β J x).card ≤ Fintype.card F ^ (content P a).natDegree := by
  let T := fiber S E a D P β J x
  rcases T.eq_empty_or_nonempty with hh|⟨x₀,h₀⟩
  · exact (show T.card ≤ _ by rw [hh,card_empty];exact Nat.zero_le _)
  obtain ⟨hG,_,l,k,hbez⟩ := content_spec hP a
  have hg := ((mem_monicDivisors_iff hP.ne_zero).mp hG).1
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hP hG
  have hdeg := congrArg natDegree he
  rw [hg.natDegree_mul hr] at hdeg
  refine le_trans ?_ ((card_V_dvd_sub_le hr.ne_zero x₀.val P.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card fun e h => mem_filter.mpr ⟨mem_univ _,?_⟩
  have hl : P ∣ a*(e.val-x₀.val) := by
    rw [mul_sub]
    simpa only [sub_sub_sub_cancel_right] using
      dvd_sub (mem_filter.mp h).2.2 (mem_filter.mp h₀).2.2
  apply (mul_dvd_mul_iff_left hg.ne_zero).mp
  rw [he,hbez,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hl l) (dvd_mul_of_dvd_right (dvd_mul_right P _) k)

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem shift (hP : P.Monic) (D : F[X]) (hw : content P (a*J) ∣ y-x) :
    ∃ t : F[X], J ∣ t ∧ P ∣ a*t-D*(y-x) := by
  obtain ⟨w,h⟩ := hw
  obtain ⟨_,_,l,k,hbez⟩ := content_spec hP (a*J)
  refine ⟨J*(l*(D*w)),dvd_mul_right ..,-k*(D*w),?_⟩
  rw [h,hbez]
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem translate_le (hP : P.Monic) (hJ : J ∣ P)
    (hw : content P (a*J) ∣ y-x) (S E D β : F[X]) :
    (fiber S E a D P β J x).card ≤ (fiber S E a D P β J y).card := by
  obtain ⟨t,ht,he⟩ := shift hP D hw
  let f (e : V F P.natDegree) := rep hP (e.val+t)
  have hf (e : V F P.natDegree) : P ∣ (f e).val-(e.val+t) := rep_mod hP _
  refine card_le_card_of_injOn f ?_ ?_
  · intro e h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · convert dvd_add h₁ (dvd_mul_of_dvd_right (dvd_add (hJ.trans (hf e)) ht) S) using 1
      ring
    convert dvd_add h₂ (dvd_add (dvd_mul_of_dvd_right (hf e) a) he) using 1
    ring
  intro e _ e' _ h
  have hh := hf e
  rw [h] at hh
  apply eq_of_mod hP
  convert dvd_sub (hf e') hh using 1
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem translate (hP : P.Monic) (hJ : J ∣ P)
    (hw : content P (a*J) ∣ y-x) (S E D β : F[X]) :
    (fiber S E a D P β J x).card = (fiber S E a D P β J y).card :=
  le_antisymm (translate_le hP hJ hw S E D β)
    (translate_le hP hJ (by simpa only [neg_sub] using dvd_neg.mpr hw) S E D β)

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem coprime_mark (he : S ∣ E*A-1) {e : F[X]} (h : J ∣ E+S*e) : IsCoprime J S := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := h
  refine ⟨j*A,-(i+e*A),?_⟩
  linear_combination hi-A*hj

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem support (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1)
    (hx : (fiber S E a D P β J x).Nonempty) (hy : (fiber S E a D P β J y).Nonempty) :
    content P (a*J) ∣ x-y := by
  obtain ⟨e,he'⟩ := hx
  obtain ⟨f,hf'⟩ := hy
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp he').2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hf').2
  have hd : J ∣ e.val-f.val := by
    apply (coprime_mark he h₁).dvd_of_dvd_mul_left
    rw [mul_sub]
    simpa only [add_sub_add_left_eq_sub] using dvd_sub h₁ h₃
  have hw := content_spec hP (a*J)
  have hp := ((mem_monicDivisors_iff hP.ne_zero).mp hw.1).2
  apply (hc.of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_left
  convert dvd_sub (hw.2.1.trans (mul_dvd_mul_left a hd)) (hp.trans (dvd_sub h₂ h₄)) using 1
  ring

end Side
end FruitG1.LeftGain
end
end

-- LGSideLift
section
/- Project the inverse graph, then impose invertibility by inclusion-exclusion. -/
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
theorem lift_exists (hP : P.Monic) (he : S ∣ E*A-1) {e : F[X]}
    (h : IsCoprime (E+S*e) P) :
    ∃ f : V F P.natDegree, P*S ∣ (E+S*e)*(A+S*f.val)-1 := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨f,hf,_⟩ := affine hP h.symm 0 (-(c+e*A))
  refine ⟨f,?_⟩
  convert dvd_neg.mpr (mul_dvd_mul_right hf S) using 1
  linear_combination hc

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem project (hS : S ≠ 0) (hP : P.Monic) (he : S ∣ E*A-1) (a u : F[X]) :
    (∑ p ∈ lifts S E A P, if P ∣ a*p.1.val-u then (1:ℝ) else 0) =
    ∑ e ∈ (univ : Finset (V F P.natDegree)).filter (fun e => IsCoprime (E+S*e.val) P),
      if P ∣ a*e.val-u then (1:ℝ) else 0 := by
  refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,inverse_unit
      ((dvd_mul_right P S).trans (mem_filter.mp hp).2)⟩
  · intro p hp p' hp' heq
    have hh := (mem_filter.mp hp).2
    rw [heq] at hh
    exact Prod.ext heq (eq_of_mod hP (lifts_unique hS hh (mem_filter.mp hp').2))
  intro e he'
  obtain ⟨f,hf⟩ := lift_exists hP he (mem_filter.mp he').2
  exact ⟨(e,f),mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem marked (hS : S ≠ 0) (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1)
    (a a' β γ x : F[X]) :
    (∑ y : V F P.natDegree, (nu S E A a a' P (β+D*x) (γ+D*y.val):ℝ)) =
    ∑ J ∈ monicDivisors P, (moebius F J:ℝ) * (fiber S E a D P β J x).card := by
  rw [at_left hP hc,project hS hP he,sum_filter]
  have hh (e : V F P.natDegree) :
      (if IsCoprime (E+S*e.val) P then
        (if P ∣ a*e.val-(β+D*x) then (1:ℝ) else 0) else 0) =
      ∑ J ∈ monicDivisors P,
        if J ∣ E+S*e.val ∧ P ∣ a*e.val-(β+D*x) then (moebius F J:ℝ) else 0 := by
    by_cases hn : P ∣ a*e.val-(β+D*x)
    · simpa only [hn,ite_true,and_true] using
        (coprime_indicator_eq_sum_monicDivisors (R:=ℝ) hP (E+S*e.val))
    simp [hn]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem mob_bound (J : F[X]) : |(moebius F J:ℝ)| ≤ 1 := by
  unfold moebius
  by_cases hsq : Squarefree J
  · rw [hsq.moebius_eq]
    push_cast
    rw [abs_pow,abs_neg,abs_one,one_pow]
  simp [UniqueFactorizationMonoid.moebius,hsq]

end Side
end FruitG1.LeftGain
end
end

-- LGSideAverage
section
/- Uniform averages on every complete digit length. Shorter lengths can
   contain at most one point of the prescribed support. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}

namespace Side
variable {W : F[X]}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def avg (f : F[X] → ℝ) (d : ℕ) := (∑ x : V F d, f x.val)/(Fintype.card F:ℝ)^d

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem avg_const (hW : W.Monic) (hd : W.natDegree ≤ d)
    (f : F[X] → ℝ) (hf : ∀ x y : F[X], W ∣ y-x → f x = f y) (t : F[X]) :
    ∑ x : V F d, f (x.val+t) = ∑ x : V F d, f x.val := by
  let v : V F d := ⟨(rep hW t).val,mem_degreeLT.mpr (lt_of_lt_of_le
    (mem_degreeLT.mp (rep hW t).property) (by exact_mod_cast hd))⟩
  have h : ∀ x : V F d, f (x.val+t) = f (x+v).val := by
    intro x
    apply hf
    change W ∣ x.val+(rep hW t).val-(x.val+t)
    rw [add_sub_add_left_eq_sub]
    exact rep_mod hW t
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.addRight v) (fun x => f x.val)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem avg_eq (hW : W.Monic) (hd : W.natDegree ≤ d) (hz : W.natDegree ≤ z)
    (f : F[X] → ℝ) (hf : ∀ x y : F[X], W ∣ y-x → f x = f y) :
    avg f d = avg f z := by
  have hq : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold avg
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ ((Fintype.card F:ℝ)^z),
    mul_comm _ ((Fintype.card F:ℝ)^d)]
  calc
    _ = ∑ y : V F z, ∑ x : V F d, f (x.val+y.val) := by
      simp_rw [avg_const hW hd f hf,sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]
    _ = ∑ x : V F d, ∑ y : V F z, f (y.val+x.val) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg f (add_comm ..)
    _ = _ := by
      simp_rw [avg_const hW hz f hf,sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def profile (S E a D P β J x : F[X]) : ℝ := (fiber S E a D P β J x).card

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem avg_cap (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1)
    (a β J : F[X]) (i : ℕ) (hi : d ≤ i) (hd : d ≤ (content P (a*J)).natDegree) :
    |avg (profile S E a D P β J) i| ≤
      (Fintype.card F:ℝ)^(content P a).natDegree/(Fintype.card F:ℝ)^d := by
  let f := profile S E a D P β J
  let W := content P (a*J)
  let T := (univ : Finset (V F i)).filter fun x => (fiber S E a D P β J x.val).Nonempty
  let q := (Fintype.card F:ℝ)
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have heq : ∑ x : V F i, f x.val = ∑ x ∈ T, f x.val := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro x hx h
    have hh : ¬ (fiber S E a D P β J x.val).Nonempty :=
      fun he' => h (mem_filter.mpr ⟨hx,he'⟩)
    simp [f,profile,not_nonempty_iff_eq_empty.mp hh]
  have ht : (T.card:ℝ) ≤ q^(i-d) := by
    rcases T.eq_empty_or_nonempty with hz|⟨x₀,h₀⟩
    · rw [hz,card_empty,Nat.cast_zero];positivity
    have hw : W.Monic := ((mem_monicDivisors_iff hP.ne_zero).mp
      (content_spec hP (a*J)).1).1
    have hbound : T.card ≤ Fintype.card F^(i-d) := by
      refine le_trans ?_ ((card_V_dvd_sub_le hw.ne_zero x₀.val i).trans
        (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left hd i)))
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,
        support hP hc he (mem_filter.mp hx).2 (mem_filter.mp h₀).2⟩
    unfold q
    exact_mod_cast hbound
  have hf (x : V F i) : f x.val ≤ q^(content P a).natDegree := by
    unfold f profile q
    exact_mod_cast cap hP S E a D β J x.val
  change |(∑ x : V F i, f x.val)/q^i| ≤ q^_/q^d
  rw [abs_of_nonneg (div_nonneg (sum_nonneg (fun x _ => Nat.cast_nonneg _)) (by positivity)),heq]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => hf x)) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (by positivity)).trans_eq ?_
  have hp : q^i = q^(i-d)*q^d := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [hp]
  field_simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem avg_diff (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1) (hJ : J ∣ P)
    (a β : F[X]) (hd : d ≤ P.natDegree) :
    |avg (profile S E a D P β J) d - avg (profile S E a D P β J) P.natDegree| ≤
      2*((Fintype.card F:ℝ)^(content P a).natDegree/(Fintype.card F:ℝ)^d) := by
  rcases le_total (content P (a*J)).natDegree d with h|h
  · have hw := ((mem_monicDivisors_iff hP.ne_zero).mp (content_spec hP (a*J)).1).1
    rw [avg_eq hw h (h.trans hd) (profile S E a D P β J) (fun _ _ hxy => congrArg Nat.cast (translate hP hJ hxy S E D β)),
      sub_self,abs_zero]
    positivity
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (avg_cap hP hc he a β J _ le_rfl h)
    (avg_cap hP hc he a β J _ hd h))

end Side
end FruitG1.LeftGain
end
end

-- LGSide
section
/- Total variation estimates with arbitrary composite moduli. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}

namespace Side

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem expand (hS : S ≠ 0) (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1)
    (a a' β γ : F[X]) (d : ℕ) :
    boxNu S E A a a' D P β γ d P.natDegree =
    (∑ J ∈ monicDivisors P, (moebius F J:ℝ) * avg (profile S E a D P β J) d) /
      (Fintype.card F:ℝ)^P.natDegree := by
  unfold boxNu
  simp_rw [marked hS hP hc he]
  rw [sum_comm,pow_add,← div_div,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum,avg,mul_div_assoc]
  rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem local_bound (hS : S ≠ 0) (hP : P.Monic) (hc : IsCoprime P D) (he : S ∣ E*A-1)
    (a a' β γ : F[X]) (hd : d ≤ P.natDegree) :
    |boxNu S E A a a' D P β γ d P.natDegree -
     boxNu S E A a a' D P β γ P.natDegree P.natDegree| ≤
    (monicDivisors P).card * (2*((Fintype.card F:ℝ)^(content P a).natDegree /
      (Fintype.card F:ℝ)^d)) / (Fintype.card F:ℝ)^P.natDegree := by
  rw [expand hS hP hc he,expand hS hP hc he,← sub_div,abs_div,abs_of_nonneg
    (by positivity : 0 ≤ (Fintype.card F:ℝ)^P.natDegree),← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mob_bound J)).trans
    (avg_diff hP hc he ((mem_monicDivisors_iff hP.ne_zero).mp hJ).2 a β hd)

end Side

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem side_left (budget : lossAt F (20*n) B) (hS : S ≠ 0) (he : S ∣ E*A-1)
    (ha : a ≠ 0) (ha0 : a.natDegree ≤ 20*n) (hz : z ≤ n) (hd : d ≤ z)
    (a' D β γ : F[X]) :
    (∑ P : M F z, if IsCoprime P.val D then
      |boxNu S E A a a' D P.val β γ d z - boxNu S E A a a' D P.val β γ z z| else 0) ≤
      (B:ℝ)^2 * 2 / (Fintype.card F:ℝ)^d := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hp (P : M F z) :
      (if IsCoprime P.val D then
        |boxNu S E A a a' D P.val β γ d z - boxNu S E A a a' D P.val β γ z z| else 0) ≤
      (B:ℝ)*(2*(q^(content P.val a).natDegree/q^d))/q^z := by
    split
    · rename_i hc
      have h := Side.local_bound hS P.2.1 hc he a a' β γ (hd.trans_eq P.2.2.symm)
      rw [P.2.2] at h
      exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (budget _ P.2.1.ne_zero (by rw [P.2.2];omega))) (by positivity))
        (by positivity))
    positivity
  refine (sum_le_sum (fun P _ => hp P)).trans ?_
  rw [← sum_div,← mul_sum,← mul_sum,← sum_div]
  have hm : ∑ P : M F z, q^(content P.val a).natDegree ≤ (B:ℝ)*q^z :=
    (FruitG1.Horizontal.content_mass_le ha z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (budget a ha ha0)) (by positivity))
  calc
    _ ≤ (B:ℝ)*(2*((B*q^z)/q^d))/q^z := by gcongr
    _ = (B:ℝ)^2*2/q^d := by field_simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem side_right (budget : lossAt F (20*n) B) (hS : S ≠ 0) (he : S ∣ E*A-1)
    (ha' : a' ≠ 0) (ha0' : a'.natDegree ≤ 20*n) (hz : z ≤ n) (hd : d ≤ z)
    (a D β γ : F[X]) :
    (∑ P : M F z, if IsCoprime P.val D then
      |boxNu S E A a a' D P.val β γ z d - boxNu S E A a a' D P.val β γ z z| else 0) ≤
      (B:ℝ)^2 * 2 / (Fintype.card F:ℝ)^d := by
  have he' : S ∣ A*E-1 := by rw [mul_comm];exact he
  refine le_trans ?_ (side_left budget hS he' ha' ha0' hz hd a D γ β)
  refine (sum_congr rfl fun P _ => ?_).le
  rw [Side.box_mirror,Side.box_mirror S E A]

end FruitG1.LeftGain
end
end

-- LGMassRegular
section
/-! In the two short variables the common factor costs g digits.
Averaging both congruences recovers min(d,g) digits from each, so the
estimate remains lossless for the entire range deg a ≤ 2d. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem linear_count {G : F[X]} (hG : G ≠ 0) (hc : IsCoprime G D) (β : F[X]) (d : ℕ) :
    ((univ : Finset (V F d)).filter fun x => G ∣ β+D*x.val).card ≤
      Fintype.card F ^ (d-G.natDegree) := by
  let T := (univ : Finset (V F d)).filter fun x => G ∣ β+D*x.val
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨x₀,hx₀⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  apply le_trans _ (card_V_dvd_sub_le hG x₀.val d)
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩
  apply hc.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [add_sub_add_left_eq_sub] using dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hx₀).2

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem paired_count {G : F[X]} (hG : G ≠ 0) (hg : G.natDegree ≤ 2*d)
    (D β γ : F[X]) :
    (∑ x : V F d, ∑ y : V F d,
     if IsCoprime G D ∧ G ∣ β+D*x.val ∧ G ∣ γ+D*y.val
       then Fintype.card F ^ G.natDegree else 0) ≤ Fintype.card F ^ (2*d) := by
  by_cases hc : IsCoprime G D
  · simp only [hc,true_and]
    let Tx := (univ : Finset (V F d)).filter fun x => G ∣ β+D*x.val
    let Ty := (univ : Finset (V F d)).filter fun y => G ∣ γ+D*y.val
    have he : (univ ×ˢ univ : Finset (V F d × V F d)).filter
        (fun p => G ∣ β+D*p.1.val ∧ G ∣ γ+D*p.2.val) = Tx ×ˢ Ty := by
      ext p
      simp only [Tx,Ty,mem_filter,mem_product,mem_univ,true_and]
    rw [← sum_product',← sum_filter,he,sum_const,smul_eq_mul,card_product]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (linear_count hG hc β d) (linear_count hG hc γ d))).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · simp [hc]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem cost_sum (budget : lossAt F (20*n) B) (ha : a ≠ 0)
    (ha0 : a.natDegree ≤ 20*n) (ha2 : a.natDegree ≤ 2*d) (D β γ : F[X]) :
    (∑ x : V F d, ∑ y : V F d, contentCost a D (β+D*x.val) (γ+D*y.val)) ≤
      B * Fintype.card F ^ (2*d) := by
  unfold contentCost
  rw [← sum_product',sum_comm]
  apply le_trans (b := ∑ _G ∈ monicDivisors a, Fintype.card F ^ (2*d))
  · refine sum_le_sum fun G hG => ?_
    obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff ha).mp hG
    rw [sum_product]
    exact paired_count hm.ne_zero ((natDegree_le_of_dvd hd ha).trans ha2) D β γ
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (budget _ ha ha0)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem regular_mass (budget : lossAt F (20*n) B) (hS : S ≠ 0)
    (ha : a ≠ 0) (ha0 : a.natDegree ≤ 20*n) (ha2 : a.natDegree ≤ 2*d)
    (z : ℕ) (E A a' D β γ : F[X])
    (hdet : ∀ x y : V F d, (detQ S E A a a' (β+D*x.val) (γ+D*y.val)).natDegree ≤ 20*n) :
    (∑ P : M F z, if IsCoprime P.val D then regular S E A a a' D P.val β γ d else 0)
    ≤ (B:ℝ)^2 := by
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcost : (∑ x : V F d, ∑ y : V F d,
      (contentCost a D (β+D*x.val) (γ+D*y.val):ℝ)) ≤
        (B:ℝ)*(Fintype.card F:ℝ)^(2*d) := by
    exact_mod_cast cost_sum budget ha ha0 ha2 D β γ
  unfold regular
  rw [← sum_filter,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [sum_comm]
  rw [sq,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))
  simp only [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_filter]
  exact regular_point budget hS ha (hdet x y) z D

end FruitG1.LeftGain
end
end
