import Conjectures.Goldbach.DswCubic.Prop33Bridge
import Conjectures.Goldbach.DswCartierPelletOddRows
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
open Conjectures.Goldbach.DswCubic.Prop33Bridge
namespace FwwFive
noncomputable section
theorem five_two_lt_card (F:Type*) [Field F] [Fintype F] [CharP F 5]:2<Fintype.card F:=by
 have:Fact (Nat.Prime 5):=⟨by norm_num⟩
 obtain ⟨a,_,lG⟩:=FiniteField.card F 5
 have h5:5≤5^(a:ℕ):=by
  calc 5=5^1:=(pow_one 5).symm
   _≤5^(a:ℕ):=Nat.pow_le_pow_right (by decide) a.pos
 omega
theorem oddAvoid_eq_roughDensity_five (K:Type) [Field K] [Fintype K] [CharP K 5]
  (y:ℕ) (h:K[X]):
  letI:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
  OddGoldbach.avoid y h=roughDensity K y h:=by
 let _:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
 unfold OddGoldbach.avoid roughDensity
 refine Finset.prod_congr ?_ fun P _=>?_
 ·ext P
  simp only [OddGoldbach.mem_primeSet,DswCubicOT.AsymmetricRough.mem_smallPrimes]
 ·unfold OddGoldbach.localWeight
  rfl
private theorem card_large_squareful_le_five {K:Type} [Field K] [Fintype K]
  (hq:3≤Fintype.card K) (n y:ℕ):
  (((Finset.univ:Finset (DswCubicOT.M K n)).filter fun F=>
    ∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣F.1).card:ℝ)≤
   (Fintype.card K:ℝ)^(n-y):=by
 let q:ℝ:=(Fintype.card K:ℝ)
 have fB:(3:ℝ)≤q:=by dsimp only [q];exact_mod_cast hq
 have aQ:0<q:=by linarith
 by_cases gI:n<2*(y+1)
 ·have jG:((Finset.univ:Finset (DswCubicOT.M K n)).filter fun F=>
    ∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣F.1)=∅:=by
   rw [Finset.filter_eq_empty_iff]
   intro F _ ⟨P,aE,_,aP,hP2⟩
   have eC:=Polynomial.natDegree_le_of_dvd hP2 F.2.1.ne_zero
   rw [Polynomial.natDegree_pow,F.2.2] at eC
   omega
  rw [jG,Finset.card_empty,Nat.cast_zero]
  positivity
 ·push Not at gI
  let i4:=(Finset.Icc (y+1) (n/2)).sigma fun d=>
   (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d)×ˢ
    (Finset.univ:Finset (DswCubicOT.M K (n-2*d)))
  have eD:((Finset.univ:Finset (DswCubicOT.M K n)).filter fun F=>
    ∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣F.1).card≤ i4.card:=by
   refine Finset.card_le_card_of_injOn (fun F=>
    if h:∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣F.1 then
     let P:=Classical.choose h
     let hP:=Classical.choose_spec h
     let d:=P.natDegree
     ⟨d,P,⟨F.1/P^2,
      by
       have hmul:=EuclideanDomain.mul_div_cancel' (hP.1.pow 2).ne_zero hP.2.2.2
       have b1:=congrArg Polynomial.leadingCoeff hmul
       rw [Polynomial.leadingCoeff_mul,(hP.1.pow 2).leadingCoeff,one_mul,F.2.1.leadingCoeff] at b1
       exact b1,
      by
       have hmul:=EuclideanDomain.mul_div_cancel' (hP.1.pow 2).ne_zero hP.2.2.2
       have kI:F.1/P^2≠0:=fun h0=>F.2.1.ne_zero (by rw [←hmul,h0,mul_zero])
       have eC:=congrArg Polynomial.natDegree hmul
       rw [Polynomial.natDegree_mul (hP.1.pow 2).ne_zero kI,Polynomial.natDegree_pow,F.2.2] at eC
       dsimp only [d,P] at*
       omega⟩⟩
    else ⟨y+1,1,⟨X^(n-2*(y+1)),Polynomial.monic_X_pow _,Polynomial.natDegree_X_pow _⟩⟩) ?_ ?_
   ·intro F hF
    have h:=(Finset.mem_filter.mp hF).2
    simp only [dite_eq_left h]
    set P:=Classical.choose h
    have hP:=Classical.choose_spec h
    have bT:2*P.natDegree≤n:=by
     have:=Polynomial.natDegree_le_of_dvd hP.2.2.2 F.2.1.ne_zero
     rw [Polynomial.natDegree_pow,F.2.2] at this
     exact this
    have dS:y<P.natDegree:=hP.2.2.1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ?_,
     Finset.mem_product.mpr ⟨DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mpr
      ⟨hP.1,rfl,hP.2.1⟩,Finset.mem_univ _⟩⟩
    change y+1≤P.natDegree∧P.natDegree≤n/2
    omega
   ·intro F₁ hU F₂ hV heq
    have h1:=(Finset.mem_filter.mp hU).2
    have h2:=(Finset.mem_filter.mp hV).2
    simp only [dite_eq_left h1,dite_eq_left h2] at heq
    set c4:=Classical.choose h1
    set c5:=Classical.choose h2
    have i5:=Classical.choose_spec h1
    have hP2:=Classical.choose_spec h2
    have hX:c4=c5:=
     congrArg (fun z:(d:ℕ)×K[X]×DswCubicOT.M K (n-2*d)=>z.2.1) heq
    have c6:F₁.1/c4^2=F₂.1/c5^2:=
     congrArg (fun z:(d:ℕ)×K[X]×DswCubicOT.M K (n-2*d)=>z.2.2.1) heq
    apply Subtype.ext
    rw [←EuclideanDomain.mul_div_cancel' (i5.1.pow 2).ne_zero i5.2.2.2,
      ←EuclideanDomain.mul_div_cancel' (hP2.1.pow 2).ne_zero hP2.2.2.2]
    change c4^2*(F₁.1/c4^2)=c5^2*(F₂.1/c5^2)
    rw [c6,hX]
  have jH:(i4.card:ℝ)≤q^(n-y):=by
   rw [Finset.card_sigma,Nat.cast_sum]
   calc
    ∑ d∈Finset.Icc (y+1) (n/2),
      (((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d)×ˢ
       (Finset.univ:Finset (DswCubicOT.M K (n-2*d)))).card:ℝ)
     =∑ d∈Finset.Icc (y+1) (n/2),
       ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d).card:ℝ)*
        q^(n-2*d):=by
      refine Finset.sum_congr rfl fun d _=>?_
      rw [Finset.card_product,Finset.card_univ,DswCubicOT.card_M,Nat.cast_mul,Nat.cast_pow]
    _≤∑ d∈Finset.Icc (y+1) (n/2),q^d*q^(n-2*d):=by
      refine Finset.sum_le_sum fun d hd=>?_
      have b8:1≤d:=by have:=(Finset.mem_Icc.mp hd).1;omega
      have hp:=DswCubicOT.DoubleEmptyBoundedRoughCRT.primeDegreeMass_le (F:=K) d b8
      have hle:((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d).card:ℝ)≤q^d:=by
       have h1:(DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d).card≤
         (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F:=K) d).card*d:=
        Nat.le_mul_of_pos_right _ (by omega)
       dsimp only [q]
       exact_mod_cast h1.trans hp
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    _=∑ d∈Finset.Icc (y+1) (n/2),q^(n-d):=by
      refine Finset.sum_congr rfl fun d hd=>?_
      have lH:2*d≤n:=by have:=(Finset.mem_Icc.mp hd).2;omega
      rw [←pow_add,show d+(n-2*d)=n-d by omega]
    _≤∑ k∈Finset.range (n-y),q^k:=by
      have hinj:Set.InjOn (fun d=>n-d) (Finset.Icc (y+1) (n/2):Set ℕ):=by
       intro a ha b hb heq
       have l0:=(Finset.mem_Icc.mp ha).2
       have l1:=(Finset.mem_Icc.mp hb).2
       dsimp only at heq
       omega
      rw [←Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk=>?_) (fun _ _ _=>by positivity)
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hk
      have b8:=(Finset.mem_Icc.mp hd).1
      exact Finset.mem_range.mpr (by omega)
    _≤q^(n-y):=by
      have hY:=geom_sum_eq (by linarith:q≠1) (n-y)
      rw [hY]
      have l2:(1:ℝ)≤q-1:=by linarith
      rw [div_le_iff₀ (by linarith:(0:ℝ)<q-1)]
      nlinarith [pow_nonneg aQ.le (n-y)]
  exact (Nat.cast_le.mpr eD).trans jH
private theorem card_squarefreeMonicDivisors_le_of_rough_five {K:Type} [Field K] [Fintype K]
  {n y:ℕ} {F:K[X]} (hFm:F.Monic) (hFd:F.natDegree=n)
  (hrough:∀ P∈smallPrimes (F:=K) y,¬ P∣F):
  (squarefreeMonicDivisors F).card≤2^(n/(y+1)):=by
 have eE:(normalizedFactors F).toFinset.card≤n/(y+1):=by
  have hmul:(normalizedFactors F).toFinset.card*(y+1)≤n:=by
   have fQ:(normalizedFactors F).toFinset.card*(y+1)≤
     ∑ P∈(normalizedFactors F).toFinset,P.natDegree:=by
    calc
     (normalizedFactors F).toFinset.card*(y+1)
      =∑ _P∈(normalizedFactors F).toFinset,(y+1):=by simp
     _≤∑ P∈(normalizedFactors F).toFinset,P.natDegree:=by
       refine Finset.sum_le_sum fun P hP=>?_
       have aE:=(Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)
       by_contra gJ
       exact hrough P (mem_smallPrimes.mpr ⟨aE.2.1,aE.1,by omega⟩) aE.2.2
   have dT:(∏ P∈(normalizedFactors F).toFinset,P)∣F:=by
    refine (dvd_iff_normalizedFactors_le_normalizedFactors ?_ hFm.ne_zero).mpr ?_
    ·exact (Polynomial.monic_prod_of_monic _ id fun P hP=>
      ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1).ne_zero
    ·have kJ:normalizedFactors (∏ P∈(normalizedFactors F).toFinset,P)=
       (normalizedFactors F).toFinset.val:=by
      rw [show (∏ P∈(normalizedFactors F).toFinset,P)=(normalizedFactors F).toFinset.val.prod
       by simp [Finset.prod_val]]
      rw [normalizedFactors_prod_eq _ fun P hP=>
       ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).1]
      calc
       _=(normalizedFactors F).toFinset.val.map id:=
        Multiset.map_congr rfl fun P hP=>
         ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1.normalize_eq_self
       _=_:=Multiset.map_id _
     rw [kJ]
     exact Multiset.dedup_le (normalizedFactors F)
   have bT:(∏ P∈(normalizedFactors F).toFinset,P).natDegree≤n:=
    (Polynomial.natDegree_le_of_dvd dT hFm.ne_zero).trans_eq hFd
   rw [Polynomial.natDegree_prod_of_monic _ (fun P=>P) fun P hP=>
    ((Polynomial.mem_normalizedFactors_iff hFm.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1] at bT
   exact fQ.trans bT
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr hmul
 calc
  (squarefreeMonicDivisors F).card
   ≤((normalizedFactors F).toFinset.powerset).card:=Finset.card_image_le
  _=2^(normalizedFactors F).toFinset.card:=Finset.card_powerset _
  _≤2^(n/(y+1)):=Nat.pow_le_pow_right (by decide:0<2) eE
private theorem mem_squarefreeMonicDivisors_of_squarefree_dvd_five {K:Type} [Field K]
  {F D:K[X]} (hF0:F≠0) (hDm:D.Monic) (hDsq:Squarefree D) (hDF:D∣F):
  D∈squarefreeMonicDivisors F:=by
 have hle:=(dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero hF0).mp hDF
 have kK:=(squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq
 refine Finset.mem_image.mpr ⟨(normalizedFactors D).toFinset,Finset.mem_powerset.mpr ?_,?_⟩
 ·intro p hp
  exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
 ·rw [show factorProduct (normalizedFactors D).toFinset=(normalizedFactors D).toFinset.val.prod
     by simp [factorProduct,Finset.prod_val],
    Multiset.toFinset_val,Multiset.dedup_eq_self.mpr kK,
    prod_normalizedFactors_eq hDm.ne_zero,hDm.normalize_eq_self]
theorem near_rough_card_le_five (K:Type) [Field K] [Fintype K] [CharP K 5]
  {m y:ℕ} {a:K} (ha:a≠0) {h E J A₀ C₀:K[X]}
  (hy:1≤y) (hm:3+8*y≤ m)
  (heq:J*C₀=C a*E*A₀+h):
  letI:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
  OddGoldbach.rough y E→OddGoldbach.rough y J→
  (((OddGoldbach.vectors m).filter fun x=>
    OddGoldbach.rough y (A₀+J*x)∧OddGoldbach.rough y (C₀+C a*E*x)).card:ℝ)≤
   (Fintype.card K:ℝ)^m*roughDensity K y h*(1+rate 2 0):=by
 let _:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
 intro gK gL
 have gM:-a≠0:=neg_ne_zero.mpr ha
 have eF:
   ((OddGoldbach.vectors m).filter fun x=>
    OddGoldbach.rough y (A₀+J*x)∧OddGoldbach.rough y (C₀+C a*E*x)).card=
   (OddGoldbach.sifted m y h (C (-a)*E*A₀) (E*J)).card:=by
  refine Finset.card_bij (fun x _=>C (-a)*x) ?_ ?_ ?_
  ·intro x hx
   obtain ⟨kL,kM,kN⟩:=Finset.mem_filter.mp hx
   refine Finset.mem_filter.mpr ⟨scale_mem_vectors (-a) kL,?_,?_⟩
   ·have h1:C (-a)*E*A₀+E*J*(C (-a)*x)=C (-a)*(E*(A₀+J*x)):=by ring
    rw [h1,rough_C_mul gM,rough_unit_factor gK]
    exact kM
   ·have h2:h-(C (-a)*E*A₀+E*J*(C (-a)*x))=J*(C₀+C a*E*x):=by
     rw [C_neg];linear_combination-heq
    rw [h2,rough_unit_factor gL]
    exact kN
  ·intro x₁ _ lT _ he
   exact mul_left_cancel₀ (C_ne_zero.mpr gM) he
  ·intro x' kO
   obtain ⟨jI,dU,dV⟩:=Finset.mem_filter.mp kO
   have c7:C (-a)*(C (-a⁻¹)*x')=x':=by
    rw [←mul_assoc,←C_mul,neg_mul_neg,mul_inv_cancel₀ ha,C_1,one_mul]
   refine ⟨C (-a⁻¹)*x',Finset.mem_filter.mpr ⟨scale_mem_vectors (-a⁻¹) jI,?_,?_⟩,c7⟩
   ·have h1:C (-a)*E*A₀+E*J*x'=C (-a)*(E*(A₀+J*(C (-a⁻¹)*x'))):=by
     calc
      C (-a)*E*A₀+E*J*x'
       =C (-a)*E*A₀+E*J*(C (-a)*(C (-a⁻¹)*x')):=by rw [c7]
      _=C (-a)*(E*(A₀+J*(C (-a⁻¹)*x'))):=by ring
    rw [h1,rough_C_mul gM,rough_unit_factor gK] at dU
    exact dU
   ·have h2:h-(C (-a)*E*A₀+E*J*x')=J*(C₀+C a*E*(C (-a⁻¹)*x')):=by
     calc
      h-(C (-a)*E*A₀+E*J*x')
       =h-(C (-a)*E*A₀+E*J*(C (-a)*(C (-a⁻¹)*x'))):=by rw [c7]
      _=J*(C₀+C a*E*(C (-a⁻¹)*x')):=by rw [C_neg];linear_combination-heq
    rw [h2,rough_unit_factor gL] at dV
    exact dV
 rw [eF,←oddAvoid_eq_roughDensity_five K y h]
 have hZ:=(le_abs_self _).trans
  (OddGoldbach.sifted_count m y 0 h (C (-a)*E*A₀) (E*J) hy hm (OddGoldbach.rough_mul.mpr ⟨gK,gL⟩))
 change _≤(OddCarrier.𝓺:ℝ)^m*OddGoldbach.avoid y h*(1+rate 2 0)
 linarith [hZ]
theorem sliceSum_sub_wideSum_le_five (K:Type) [Field K] [Fintype K] [CharP K 5]
  {n y v u:ℕ} {slope:Kˣ} {h:K[X]} (hh:h∈admissibleShift K n slope)
  (huv:u+v≤n):
  letI:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
  let R:=(Slice.marks y v h×ˢ Slice.marks y u h).filter
   fun r=>IsCoprime r.1 r.2∧(DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u)).Nonempty
  ∀ (A₀ C₀:K[X]×K[X]→K[X]),
   (∀ r∈R,(A₀ r,C₀ r)∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u))→
   |sliceSum n y slope h v u-
    ∑ r∈R,∑ x∈OddGoldbach.vectors (n-u-v),
     let A:=A₀ r+r.2*x
     let C_val:=C₀ r+C (slope:K)*r.1*x
     if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
      (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
     else 0| ≤
    (2^(n/(y+1)):ℝ)^2*(2*(Fintype.card K:ℝ)^(n-y)):=by
 let _:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 K 5 (by decide)
 intro R A₀ C₀ b9
 have fB:3≤Fintype.card K:=five_two_lt_card K
 have aC:∀ f:K[X],(∀ P∈smallPrimes (F:=K) y,¬ P∣f)↔OddGoldbach.rough y f:=fun f=>by
  unfold OddGoldbach.rough
  constructor
  ·intro hf P hP;exact hf P (mem_smallPrimes.mpr (by have:=OddGoldbach.mem_primeSet.mp hP;exact ⟨this.1,this.2.1,this.2.2⟩))
  ·intro hf P hP;exact hf P (OddGoldbach.mem_primeSet.mpr (by have:=mem_smallPrimes.mp hP;exact ⟨this.1,this.2.1,this.2.2⟩))
 have dW:
   sliceSum n y slope h v u=
    ∑ r∈R,∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
     if Squarefree ((r.1*p.1)*(r.2*p.2))∧OddGoldbach.rough y (p.1*p.2) then
      (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
     else 0:=by
  unfold sliceSum
  let SL:=((Finset.univ:Finset (DswCubicOT.M K n)).sigma fun F=>
   (squarefreeMonicDivisors F.1).filter (fun D=>D.natDegree=v)×ˢ
   (squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)).filter (fun E=>E.natDegree=u)).filter
   fun t=>t.1.1∈DswCubicOT.Rough K n y∧
    DswCubicOT.affine K slope h t.1.1∈DswCubicOT.Rough K n y∧
    Squarefree (t.1.1*DswCubicOT.affine K slope h t.1.1)
  let SR:=(R.sigma fun r=>DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u)).filter
   fun t=>Squarefree ((t.1.1*t.2.1)*(t.1.2*t.2.2))∧OddGoldbach.rough y (t.2.1*t.2.2)
  have hL:
    (∑ A:DswCubicOT.M K n,
     let X:K[X]:=A.1
     let Y:=DswCubicOT.affine K slope h X
     if X∈DswCubicOT.Rough K n y∧Y∈DswCubicOT.Rough K n y∧Squarefree (X*Y) then
      (∑ D∈squarefreeMonicDivisors X,
        if D.natDegree=v then (-1:ℝ)^(normalizedFactors (X/D)).card else 0)*
      (∑ E∈squarefreeMonicDivisors Y,
        if E.natDegree=u then (-1:ℝ)^(normalizedFactors (Y/E)).card else 0)
     else 0)=
    ∑ t∈SL,
     (-1:ℝ)^(normalizedFactors (t.1.1/t.2.1)).card*
     (-1:ℝ)^(normalizedFactors (DswCubicOT.affine K slope h t.1.1/t.2.2)).card:=by
   rw [Finset.sum_filter,Finset.sum_sigma]
   refine Finset.sum_congr rfl fun A _=>?_
   dsimp only
   rw [Finset.sum_product]
   by_cases hr:A.1∈DswCubicOT.Rough K n y∧
     DswCubicOT.affine K slope h A.1∈DswCubicOT.Rough K n y∧
     Squarefree (A.1*DswCubicOT.affine K slope h A.1)
   ·rw [ite_eq_left hr]
    simp_rw [ite_eq_left hr,←Finset.sum_filter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _=>?_
    rw [Finset.mul_sum]
   ·rw [ite_eq_right hr]
    exact (Finset.sum_eq_zero fun _ _=>Finset.sum_eq_zero fun _ _=>by rw [ite_eq_right hr]).symm
  have hR:
    (∑ r∈R,∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
     if Squarefree ((r.1*p.1)*(r.2*p.2))∧OddGoldbach.rough y (p.1*p.2) then
      (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
     else 0)=
    ∑ t∈SR,(-1:ℝ)^(normalizedFactors t.2.1).card*(-1:ℝ)^(normalizedFactors t.2.2).card:=by
   conv_rhs=>
    dsimp only [SR]
    rw [Finset.sum_filter,Finset.sum_sigma]
  rw [hL,hR]
  refine Finset.sum_bij
   (fun t _=>⟨(t.2.1,t.2.2),(t.1.1/t.2.1,DswCubicOT.affine K slope h t.1.1/t.2.2)⟩)
   ?_ ?_ ?_ ?_
  ·intro t ht
   obtain ⟨jK,hXr,cT,hsq⟩:=Finset.mem_filter.mp ht
   obtain ⟨_,kQ⟩:=Finset.mem_sigma.mp jK
   obtain ⟨hD,hE⟩:=Finset.mem_product.mp kQ
   obtain ⟨h6,i6⟩:=Finset.mem_filter.mp hD
   obtain ⟨h7,i7⟩:=Finset.mem_filter.mp hE
   have bG:Squarefree t.1.1:=hsq.squarefree_of_dvd (dvd_mul_right _ _)
   have bH:Squarefree (DswCubicOT.affine K slope h t.1.1):=hsq.squarefree_of_dvd (dvd_mul_left _ _)
   obtain ⟨hDm,dY⟩:=(mem_squarefreeMonicDivisors bG).mp h6
   obtain ⟨aM,dZ⟩:=(mem_squarefreeMonicDivisors bH).mp h7
   have bI:=EuclideanDomain.mul_div_cancel' hDm.ne_zero dY
   have bJ:=EuclideanDomain.mul_div_cancel' aM.ne_zero dZ
   have cU:=(DswCubicOT.affine_mem_M_iff K hh).mpr t.1.2
   have bE:(t.1.1/t.2.1).Monic:=by
    have b1:=congrArg Polynomial.leadingCoeff bI
    rw [Polynomial.leadingCoeff_mul,hDm.leadingCoeff,one_mul,t.1.2.1.leadingCoeff] at b1
    exact b1
   have d0:(DswCubicOT.affine K slope h t.1.1/t.2.2).Monic:=by
    have b1:=congrArg Polynomial.leadingCoeff bJ
    rw [Polynomial.leadingCoeff_mul,aM.leadingCoeff,one_mul,cU.1.leadingCoeff] at b1
    exact b1
   have kR:(t.1.1/t.2.1).natDegree=n-v:=by
    have hd:=congrArg Polynomial.natDegree bI
    rw [Polynomial.natDegree_mul hDm.ne_zero bE.ne_zero,i6,t.1.2.2] at hd;omega
   have kS:(DswCubicOT.affine K slope h t.1.1/t.2.2).natDegree=n-u:=by
    have hd:=congrArg Polynomial.natDegree bJ
    rw [Polynomial.natDegree_mul aM.ne_zero d0.ne_zero,i7,cU.2] at hd;omega
   have aO:t.2.2*(DswCubicOT.affine K slope h t.1.1/t.2.2)=
     C (slope:K)*t.2.1*(t.1.1/t.2.1)+h:=by
    rw [bJ,mul_assoc,bI];rfl
   have cA:IsCoprime t.1.1 (DswCubicOT.affine K slope h t.1.1):=
    isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hsq).1
   have cB:IsCoprime t.2.1 t.2.2:=by
    obtain ⟨u₁,u₂,hu⟩:=cA
    obtain ⟨eG,c8⟩:=dY
    obtain ⟨bV,c9⟩:=dZ
    exact ⟨u₁*eG,u₂*bV,by rw [c9,c8] at hu;linear_combination hu⟩
   have gN:IsCoprime t.2.1 h:=by
    obtain ⟨u₁,u₂,hu⟩:=cA
    obtain ⟨eG,c8⟩:=dY
    exact ⟨(u₁+u₂*C (slope:K))*eG,u₂,by
     have:u₁*t.1.1+u₂*(C (slope:K)*t.1.1+h)=1:=hu
     rw [c8] at this;linear_combination this⟩
   have gO:IsCoprime t.2.2 h:=by
    obtain ⟨u₁,u₂,hu⟩:=cA
    obtain ⟨bV,c9⟩:=dZ
    refine ⟨(u₂+u₁*C ((slope⁻¹ :Kˣ):K))*bV,-u₁*C ((slope⁻¹ :Kˣ):K),?_⟩
    have hs:C ((slope⁻¹ :Kˣ):K)*C (slope:K)=1:=by
     rw [←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
    have h1:u₁*t.1.1+u₂*(C (slope:K)*t.1.1+h)=1:=hu
    have h2:t.2.2*bV=C (slope:K)*t.1.1+h:=c9.symm
    calc
     (u₂+u₁*C ((slope⁻¹ :Kˣ):K))*bV*t.2.2+(-u₁*C ((slope⁻¹ :Kˣ):K))*h
      =(u₂+u₁*C ((slope⁻¹ :Kˣ):K))*(t.2.2*bV)+(-u₁*C ((slope⁻¹ :Kˣ):K))*h:=by ring
     _=(u₂+u₁*C ((slope⁻¹ :Kˣ):K))*(C (slope:K)*t.1.1+h)+(-u₁*C ((slope⁻¹ :Kˣ):K))*h:=by rw [h2]
     _=u₂*(C (slope:K)*t.1.1+h)+u₁*((C ((slope⁻¹ :Kˣ):K)*C (slope:K))*t.1.1):=by ring
     _=u₁*t.1.1+u₂*(C (slope:K)*t.1.1+h):=by rw [hs,one_mul];ring
     _=1:=h1
   have fT:OddGoldbach.rough y t.2.1:=
    (aC _).mp fun P hP d1=>
     not_lt.mpr (mem_smallPrimes.mp hP).2.2
      (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1,(mem_smallPrimes.mp hP).2.1⟩ (d1.trans dY))
   have fU:OddGoldbach.rough y t.2.2:=
    (aC _).mp fun P hP hPE=>
     not_lt.mpr (mem_smallPrimes.mp hP).2.2
      (cT.2.2 P ⟨(mem_smallPrimes.mp hP).1,(mem_smallPrimes.mp hP).2.1⟩ (hPE.trans dZ))
   have aY:OddGoldbach.rough y ((t.1.1/t.2.1)*(DswCubicOT.affine K slope h t.1.1/t.2.2)):=by
    refine OddGoldbach.rough_mul.mpr ⟨?_,?_⟩
    ·exact (aC _).mp fun P hP d2=>
      not_lt.mpr (mem_smallPrimes.mp hP).2.2
       (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1,(mem_smallPrimes.mp hP).2.1⟩
        (d2.trans ⟨t.2.1,by rw [mul_comm];exact bI.symm⟩))
    ·exact (aC _).mp fun P hP hPC=>
      not_lt.mpr (mem_smallPrimes.mp hP).2.2
       (cT.2.2 P ⟨(mem_smallPrimes.mp hP).1,(mem_smallPrimes.mp hP).2.1⟩
        (hPC.trans ⟨t.2.2,by rw [mul_comm];exact bJ.symm⟩))
   have b2:(t.1.1/t.2.1,DswCubicOT.affine K slope h t.1.1/t.2.2)∈
     DswLeastPrime.originA (slope:K) h t.2.1 t.2.2 (n-v) (n-u):=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨OddGoldbach.mem_monics.mpr ⟨bE,kR⟩,OddGoldbach.mem_monics.mpr ⟨d0,kS⟩⟩,aO⟩
   have eH:t.2.1∈Slice.marks y v h:=by
    refine Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨hDm,i6,fT,
     (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp (bG.squarefree_of_dvd dY)⟩,gN⟩
   have eI:t.2.2∈Slice.marks y u h:=by
    refine Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨aM,i7,fU,
     (squarefree_iff_nodup_normalizedFactors aM.ne_zero).mp (bH.squarefree_of_dvd dZ)⟩,gO⟩
   have gP:(t.2.1,t.2.2)∈R:=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨eH,eI⟩,cB,⟨_,b2⟩⟩
   refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨gP,b2⟩,?_,aY⟩
   rw [bI,bJ];exact hsq
  ·intro aF dA aG dB heq
   have h1:=Finset.mem_filter.mp dA
   have h2:=Finset.mem_filter.mp dB
   have fC:(aF.2.1,aF.2.2)=(aG.2.1,aG.2.2):=congrArg Sigma.fst heq
   have aZ:aF.2.1=aG.2.1:=congrArg Prod.fst fC
   have bC:aF.2.2=aG.2.2:=congrArg Prod.snd fC
   have c6:aF.1.1/aF.2.1=aG.1.1/aG.2.1:=
    congrArg (fun z:(_:K[X]×K[X])×K[X]×K[X]=>z.2.1) heq
   have h8:Squarefree aF.1.1:=h1.2.2.2.squarefree_of_dvd (dvd_mul_right _ _)
   have h9:Squarefree aG.1.1:=h2.2.2.2.squarefree_of_dvd (dvd_mul_right _ _)
   have gQ:=(mem_squarefreeMonicDivisors h8).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp h1.1).2).1).1
   have gR:=(mem_squarefreeMonicDivisors h9).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp h2.1).2).1).1
   have b5:aF.1=aG.1:=Subtype.ext (by
    rw [←EuclideanDomain.mul_div_cancel' gQ.1.ne_zero gQ.2,
      ←EuclideanDomain.mul_div_cancel' gR.1.ne_zero gR.2,c6,aZ])
   rcases aF with ⟨X₁,D₁,jL⟩
   rcases aG with ⟨X₂,D₂,jM⟩
   dsimp only at b5 aZ bC
   subst b5;subst aZ;subst bC;rfl
  ·intro z hz
   obtain ⟨kT,hsq,aY⟩:=Finset.mem_filter.mp hz
   obtain ⟨hr,hp⟩:=Finset.mem_sigma.mp kT
   obtain ⟨aK,_,_⟩:=Finset.mem_filter.mp hr
   obtain ⟨a5,a6⟩:=Finset.mem_product.mp aK
   obtain ⟨bW,aO⟩:=Finset.mem_filter.mp hp
   obtain ⟨eJ,eK⟩:=Finset.mem_product.mp bW
   have hDm:=Slice.marks_monic a5
   have aM:=Slice.marks_monic a6
   have bE:=OddGoldbach.mem_monics.mp eJ
   have d0:=OddGoldbach.mem_monics.mp eK
   have gS:z.1.1*z.2.1∈DswCubicOT.M K n:=
    ⟨hDm.1.mul bE.1,by rw [hDm.1.natDegree_mul bE.1,hDm.2,bE.2];omega⟩
   have bK:DswCubicOT.affine K slope h (z.1.1*z.2.1)=z.1.2*z.2.2:=by
    unfold DswCubicOT.affine;linear_combination-aO
   have cU:z.1.2*z.2.2∈DswCubicOT.M K n:=bK ▸ (DswCubicOT.affine_mem_M_iff K hh).mpr gS
   have bG:Squarefree (z.1.1*z.2.1):=hsq.squarefree_of_dvd (dvd_mul_right _ _)
   have bH:Squarefree (z.1.2*z.2.2):=hsq.squarefree_of_dvd (dvd_mul_left _ _)
   have hXr:z.1.1*z.2.1∈DswCubicOT.Rough K n y:=by
    refine ⟨gS,bG,fun P ⟨aE,aD⟩ hP=>lt_of_not_ge fun aP=>?_⟩
    exact ((aC _).mpr ((Slice.marks_rough a5).mul (OddGoldbach.rough_mul.mp aY).1))
     P (mem_smallPrimes.mpr ⟨aE,aD,aP⟩) hP
   have cT:z.1.2*z.2.2∈DswCubicOT.Rough K n y:=by
    refine ⟨cU,bH,fun P ⟨aE,aD⟩ hP=>lt_of_not_ge fun aP=>?_⟩
    exact ((aC _).mpr ((Slice.marks_rough a6).mul (OddGoldbach.rough_mul.mp aY).2))
     P (mem_smallPrimes.mpr ⟨aE,aD,aP⟩) hP
   refine ⟨⟨⟨z.1.1*z.2.1,gS⟩,(z.1.1,z.1.2)⟩,?_,?_⟩
   ·refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨?_,?_⟩⟩,
     hXr,bK.symm ▸ cT,bK.symm ▸ hsq⟩
    ·exact Finset.mem_filter.mpr ⟨(mem_squarefreeMonicDivisors bG).mpr ⟨hDm.1,dvd_mul_right _ _⟩,hDm.2⟩
    ·rw [bK]
     exact Finset.mem_filter.mpr ⟨(mem_squarefreeMonicDivisors bH).mpr ⟨aM.1,dvd_mul_right _ _⟩,aM.2⟩
   ·refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    ·exact mul_left_cancel₀ hDm.1.ne_zero (EuclideanDomain.mul_div_cancel' hDm.1.ne_zero (dvd_mul_right _ _))
    ·rw [bK]
     exact mul_left_cancel₀ aM.1.ne_zero (EuclideanDomain.mul_div_cancel' aM.1.ne_zero (dvd_mul_right _ _))
  ·intro _ _;rfl
 have eL:
   (∑ r∈R,∑ x∈OddGoldbach.vectors (n-u-v),
     let A:=A₀ r+r.2*x
     let C_val:=C₀ r+C (slope:K)*r.1*x
     if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
      (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
     else 0)=
   ∑ r∈R,∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
    if Squarefree (p.1*p.2)∧OddGoldbach.rough y (p.1*p.2) then
     (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
    else 0:=by
  refine Finset.sum_congr rfl fun r hr=>?_
  obtain ⟨aK,eM,_⟩:=Finset.mem_filter.mp hr
  obtain ⟨hDm,aM⟩:=Finset.mem_product.mp aK
  exact (DswLeastPrime.originA_bij slope.ne_zero huv (Slice.marks_monic hDm)
   (Slice.marks_monic aM) eM (b9 r hr)
   (fun A C_val=>if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
    (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card else 0)).symm
 rw [dW,eL]
 let gT:=(R.sigma fun r=>DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u)).filter
  fun t=>Squarefree (t.2.1*t.2.2)∧OddGoldbach.rough y (t.2.1*t.2.2)∧
   ¬ Squarefree ((t.1.1*t.2.1)*(t.1.2*t.2.2))
 have eN:
   |∑ r∈R,∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
     (if Squarefree ((r.1*p.1)*(r.2*p.2))∧OddGoldbach.rough y (p.1*p.2) then
      (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
     else 0)-
    ∑ r∈R,∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
     (if Squarefree (p.1*p.2)∧OddGoldbach.rough y (p.1*p.2) then
      (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
     else 0)| ≤(gT.card:ℝ):=by
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1:∀ r∈R,
    |∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
      (if Squarefree ((r.1*p.1)*(r.2*p.2))∧OddGoldbach.rough y (p.1*p.2) then
       (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
      else 0)-
     ∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
      (if Squarefree (p.1*p.2)∧OddGoldbach.rough y (p.1*p.2) then
       (-1:ℝ)^(normalizedFactors p.1).card*(-1:ℝ)^(normalizedFactors p.2).card
      else 0)| ≤
    ∑ p∈DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u),
     if Squarefree (p.1*p.2)∧OddGoldbach.rough y (p.1*p.2)∧
       ¬ Squarefree ((r.1*p.1)*(r.2*p.2)) then (1:ℝ) else 0:=by
   intro r _
   rw [←Finset.sum_sub_distrib]
   refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _=>?_)
   by_cases hsq1:Squarefree ((r.1*p.1)*(r.2*p.2))
   ·have bX:Squarefree (p.1*p.2):=
     hsq1.squarefree_of_dvd ⟨r.1*r.2,by ring⟩
    by_cases hr:OddGoldbach.rough y (p.1*p.2)
    ·simp [hsq1,bX,hr]
    ·simp [hsq1,bX,hr]
   ·by_cases bX:Squarefree (p.1*p.2)
    ·by_cases hr:OddGoldbach.rough y (p.1*p.2)
     ·simp [hsq1,bX,hr]
     ·simp [hsq1,bX,hr]
    ·simp [hsq1,bX]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [←Finset.sum_sigma (R) (fun r=>DswLeastPrime.originA (slope:K) h r.1 r.2 (n-v) (n-u))
   (fun t=>if Squarefree (t.2.1*t.2.2)∧OddGoldbach.rough y (t.2.1*t.2.2)∧
    ¬ Squarefree ((t.1.1*t.2.1)*(t.1.2*t.2.2)) then (1:ℝ) else 0),
   ←Finset.sum_filter]
  simp [gT]
 refine eN.trans ?_
 let aW:=((Finset.univ:Finset (DswCubicOT.M K n)).filter fun F=>
   (∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣F.1)∧
   (∀ P∈smallPrimes (F:=K) y,¬ P∣F.1)∧
   (∀ P∈smallPrimes (F:=K) y,¬ P∣DswCubicOT.affine K slope h F.1))
 let aU:=((Finset.univ:Finset (DswCubicOT.M K n)).filter fun F=>
   (∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣DswCubicOT.affine K slope h F.1)∧
   (∀ P∈smallPrimes (F:=K) y,¬ P∣F.1)∧
   (∀ P∈smallPrimes (F:=K) y,¬ P∣DswCubicOT.affine K slope h F.1))
 let Target:=(aW∪aU).sigma fun F=>
  squarefreeMonicDivisors F.1×ˢ squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)
 have fW:gT.card≤Target.card:=by
  refine Finset.card_le_card_of_injOn
   (fun t=>
    let F:=t.1.1*t.2.1
    if hF:F∈DswCubicOT.M K n then ⟨⟨F,hF⟩,(t.1.1,t.1.2)⟩
    else ⟨⟨X^n,Polynomial.monic_X_pow n,Polynomial.natDegree_X_pow n⟩,(1,1)⟩) ?_ ?_
  ·intro t ht
   obtain ⟨kU,iA,cC,jO⟩:=Finset.mem_filter.mp ht
   obtain ⟨hr,hp⟩:=Finset.mem_sigma.mp kU
   obtain ⟨aK,cB,_⟩:=Finset.mem_filter.mp hr
   obtain ⟨a5,a6⟩:=Finset.mem_product.mp aK
   obtain ⟨bW,aO⟩:=Finset.mem_filter.mp hp
   obtain ⟨eJ,eK⟩:=Finset.mem_product.mp bW
   have hDm:=Slice.marks_monic a5
   have aM:=Slice.marks_monic a6
   have bE:=OddGoldbach.mem_monics.mp eJ
   have d0:=OddGoldbach.mem_monics.mp eK
   have hFm:t.1.1*t.2.1∈DswCubicOT.M K n:=
    ⟨hDm.1.mul bE.1,by rw [hDm.1.natDegree_mul bE.1,hDm.2,bE.2];omega⟩
   have bL:DswCubicOT.affine K slope h (t.1.1*t.2.1)=t.1.2*t.2.2:=by
    unfold DswCubicOT.affine;linear_combination-aO
   have iB:=OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp a5).1
   have iC:=OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp a6).1
   have hDsq:Squarefree t.1.1:=(squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr iB.2.2.2
   have dC:Squarefree t.1.2:=(squarefree_iff_nodup_normalizedFactors aM.1.ne_zero).mpr iC.2.2.2
   have cD:∀ P∈smallPrimes (F:=K) y,¬ P∣t.1.1*t.2.1:=
    (aC _).mpr ((Slice.marks_rough a5).mul (OddGoldbach.rough_mul.mp cC).1)
   have cE:∀ P∈smallPrimes (F:=K) y,¬ P∣DswCubicOT.affine K slope h (t.1.1*t.2.1):=by
    rw [bL]
    exact (aC _).mpr ((Slice.marks_rough a6).mul (OddGoldbach.rough_mul.mp cC).2)
   have iD:Squarefree (t.1.1*t.1.2):=squarefree_mul_of_coprime_aux hDsq dC cB
   have iE:¬ IsCoprime (t.1.1*t.1.2) (t.2.1*t.2.2):=by
    intro eO
    apply jO
    have kV:(t.1.1*t.2.1)*(t.1.2*t.2.2)=(t.1.1*t.1.2)*(t.2.1*t.2.2):=by ring
    rw [kV]
    exact squarefree_mul_of_coprime_aux iD iA eO
   have d3:∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧
     (P^2∣t.1.1*t.2.1∨P^2∣DswCubicOT.affine K slope h (t.1.1*t.2.1)):=by
    have iF:¬ IsUnit (EuclideanDomain.gcd (t.1.1*t.1.2) (t.2.1*t.2.2)):=
     fun hu=>iE (EuclideanDomain.gcd_isUnit_iff.mp hu)
    have gU:EuclideanDomain.gcd (t.1.1*t.1.2) (t.2.1*t.2.2)≠0:=fun h0=>
     (hDm.1.mul aM.1).ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
    obtain ⟨r0,d4,cV⟩:=WfDvdMonoid.exists_irreducible_factor iF gU
    let P:K[X]:=normalize r0
    have aE:P.Monic:=Polynomial.monic_normalize d4.ne_zero
    have aD:Irreducible P:=(associated_normalize r0).irreducible d4
    have fD:P∣t.1.1*t.1.2:=(associated_normalize r0).dvd_iff_dvd_left.mp
     (dvd_trans cV (EuclideanDomain.gcd_dvd_left _ _))
    have fE:P∣t.2.1*t.2.2:=(associated_normalize r0).dvd_iff_dvd_left.mp
     (dvd_trans cV (EuclideanDomain.gcd_dvd_right _ _))
    have dS:y<P.natDegree:=by
     by_contra hle
     exact ((aC _).mpr ((Slice.marks_rough a5).mul (Slice.marks_rough a6)))
      P (mem_smallPrimes.mpr ⟨aE,aD,by omega⟩) fD
    have kW:IsCoprime t.1.1 h:=(Finset.mem_filter.mp a5).2
    have kX:IsCoprime t.1.2 h:=(Finset.mem_filter.mp a6).2
    refine ⟨P,aE,aD,dS,?_⟩
    rcases aD.prime.dvd_mul.mp fD with d1 | hPE
    ·rcases aD.prime.dvd_mul.mp fE with d2 | hPC
     ·left;rw [sq];exact mul_dvd_mul d1 d2
     ·exfalso
      have gV:P∣h:=by
       have dD:h=t.1.2*t.2.2-C (slope:K)*t.1.1*t.2.1:=by linear_combination-aO
       rw [dD]
       exact dvd_sub (dvd_mul_of_dvd_right hPC _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d1 _) _)
      exact aD.not_isUnit (kW.isUnit_of_dvd' d1 gV)
    ·rcases aD.prime.dvd_mul.mp fE with d2 | hPC
     ·exfalso
      have gV:P∣h:=by
       have dD:h=t.1.2*t.2.2-C (slope:K)*t.1.1*t.2.1:=by linear_combination-aO
       rw [dD]
       exact dvd_sub (dvd_mul_of_dvd_left hPE _) (dvd_mul_of_dvd_right d2 _)
      exact aD.not_isUnit (kX.isUnit_of_dvd' hPE gV)
     ·right;rw [bL,sq];exact mul_dvd_mul hPE hPC
   simp only [dite_eq_left hFm]
   refine Finset.mem_sigma.mpr ⟨?_,Finset.mem_product.mpr ⟨?_,?_⟩⟩
   ·rcases d3 with ⟨P,aE,aD,dS,hP2 | hP2⟩
    ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨P,aE,aD,dS,hP2⟩,cD,cE⟩)
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨P,aE,aD,dS,hP2⟩,cD,cE⟩)
   ·exact mem_squarefreeMonicDivisors_of_squarefree_dvd_five hFm.1.ne_zero hDm.1 hDsq (dvd_mul_right _ _)
   ·rw [bL]
    exact mem_squarefreeMonicDivisors_of_squarefree_dvd_five (aM.1.mul d0.1).ne_zero aM.1 dC (dvd_mul_right _ _)
  ·intro aF dA aG dB heq
   have h1:=Finset.mem_filter.mp dA
   have h2:=Finset.mem_filter.mp dB
   obtain ⟨dU,fF⟩:=Finset.mem_sigma.mp h1.1
   obtain ⟨dV,cF⟩:=Finset.mem_sigma.mp h2.1
   have dE:=Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp dU).1).1
   have jP:=Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp dU).1).2
   have eP:=OddGoldbach.mem_monics.mp (Finset.mem_product.mp (Finset.mem_filter.mp fF).1).1
   have eQ:=Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp dV).1).1
   have lW:=Slice.marks_monic (Finset.mem_product.mp (Finset.mem_filter.mp dV).1).2
   have eR:=OddGoldbach.mem_monics.mp (Finset.mem_product.mp (Finset.mem_filter.mp cF).1).1
   have jQ:aF.1.1*aF.2.1∈DswCubicOT.M K n:=
    ⟨dE.1.mul eP.1,by rw [dE.1.natDegree_mul eP.1,dE.2,eP.2];omega⟩
   have jR:aG.1.1*aG.2.1∈DswCubicOT.M K n:=
    ⟨eQ.1.mul eR.1,by rw [eQ.1.natDegree_mul eR.1,eQ.2,eR.2];omega⟩
   simp only [dite_eq_left jQ,dite_eq_left jR] at heq
   have fG:aF.1.1*aF.2.1=aG.1.1*aG.2.1:=congrArg (fun z:(_:DswCubicOT.M K n)×K[X]×K[X]=>z.1.1) heq
   have aZ:aF.1.1=aG.1.1:=congrArg (fun z:(_:DswCubicOT.M K n)×K[X]×K[X]=>z.2.1) heq
   have bC:aF.1.2=aG.1.2:=congrArg (fun z:(_:DswCubicOT.M K n)×K[X]×K[X]=>z.2.2) heq
   have fH:aF.2.1=aG.2.1:=mul_left_cancel₀ dE.1.ne_zero (fG.trans (by rw [aZ]))
   have bL:aF.1.2*aF.2.2=aG.1.2*aG.2.2:=by
    rw [(Finset.mem_filter.mp fF).2,(Finset.mem_filter.mp cF).2,mul_assoc,mul_assoc,fG]
   have fI:aF.2.2=aG.2.2:=mul_left_cancel₀ jP.1.ne_zero (bL.trans (by rw [bC]))
   rcases aF with ⟨⟨D₁,jL⟩,⟨jS,lX⟩⟩
   rcases aG with ⟨⟨D₂,jM⟩,⟨jT,lY⟩⟩
   dsimp only at aZ bC fH fI
   subst aZ;subst bC;subst fH;subst fI;rfl
 have dF:(Target.card:ℝ)≤(2^(n/(y+1)):ℝ)^2*(2*(Fintype.card K:ℝ)^(n-y)):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  have gW:∀ F∈aW∪aU,
    (((squarefreeMonicDivisors F.1×ˢ squarefreeMonicDivisors (DswCubicOT.affine K slope h F.1)).card:ℕ):ℝ)≤
    (2^(n/(y+1)):ℝ)^2:=by
   intro F hF
   have bF:(∀ P∈smallPrimes (F:=K) y,¬ P∣F.1)∧
     (∀ P∈smallPrimes (F:=K) y,¬ P∣DswCubicOT.affine K slope h F.1):=by
    rcases Finset.mem_union.mp hF with h1 | h2
    ·exact (Finset.mem_filter.mp h1).2.2
    ·exact (Finset.mem_filter.mp h2).2.2
   have i8:=(DswCubicOT.affine_mem_M_iff K hh).mpr F.2
   have h1:=card_squarefreeMonicDivisors_le_of_rough_five F.2.1 F.2.2 bF.1
   have h2:=card_squarefreeMonicDivisors_le_of_rough_five i8.1 i8.2 bF.2
   rw [Finset.card_product,Nat.cast_mul,sq]
   exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2) (Nat.cast_nonneg _) (by positivity)
  calc
   ∑ F∈aW∪aU,_
    ≤∑ _F∈aW∪aU,(2^(n/(y+1)):ℝ)^2:=Finset.sum_le_sum gW
   _=((aW∪aU).card:ℝ)*(2^(n/(y+1)):ℝ)^2:=by simp
   _=(2^(n/(y+1)):ℝ)^2*((aW∪aU).card:ℝ):=by ring
   _≤(2^(n/(y+1)):ℝ)^2*(2*(Fintype.card K:ℝ)^(n-y)):=by
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     have kC:((aW∪aU).card:ℝ)≤(aW.card:ℝ)+(aU.card:ℝ):=by
      exact_mod_cast Finset.card_union_le aW aU
     have lI:(aW.card:ℝ)≤(Fintype.card K:ℝ)^(n-y):=by
      refine (Nat.cast_le.mpr (Finset.card_le_card fun F hF=>
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hF).2.1⟩)).trans
        (card_large_squareful_le_five fB n y)
     have lJ:(aU.card:ℝ)≤(Fintype.card K:ℝ)^(n-y):=by
      let e:=DswCubicOT.affineMonicEquiv K hh
      have hle:aU.card≤((Finset.univ:Finset (DswCubicOT.M K n)).filter fun G=>
        ∃ P:K[X],P.Monic∧Irreducible P∧y<P.natDegree∧P^2∣G.1).card:=by
       refine Finset.card_le_card_of_injOn e (fun F hF=>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hF).2.1⟩)
        (fun _ _ _ _ h=>e.injective h)
      exact (Nat.cast_le.mpr hle).trans (card_large_squareful_le_five fB n y)
     linarith
 exact (Nat.cast_le.mpr fW).trans dF
set_option maxHeartbeats 2000000 in
theorem five_half_empirical_vanish {F:Type} [Field F] [Fintype F] [CharP F 5]
  (uLo uHi vLo vHi δ:ℚ) (I J:Set ℝ)
  (Q:ℕ→ℕ→Prop) [DecidableRel Q] (hQ:∀ d₁ d₂,Q d₁ d₂→d₂≤d₁)
  (hδ:0<δ)
  (hI:∀ t∈I,(uLo:ℝ)≤t∧t≤(uHi:ℝ))
  (hJ:∀ t∈J,(vLo:ℝ)≤t∧t≤(vHi:ℝ))
  (hM:∀ u v:ℚ,uLo≤u→u≤uHi→vLo≤v→v≤vHi→
   0≤u∧0≤v∧δ≤1-5*max u v+3*min u v∧δ≤1-u-v):
  ∀ ε>0,∃ κ₀>0,∀ κ,0<κ→κ≤κ₀→∀ᶠ n in atTop,
   ∀ (slope:Fˣ) (h:F[X]),h∈admissibleShift F n slope→
   ∀ (f g:ℝ→ℝ),(∀ t∈I, |f t| ≤1)→(∀ t∈J, |g t| ≤1)→
    (n:ℝ)^2/((Fintype.card F:ℝ)^n*singularSeries F h)*
     |∑ d₁∈(Finset.range (n+1)).filter (fun d:ℕ=>((d:ℝ)/(n:ℝ))∈I),
      ∑ d₂∈((Finset.range (n+1)).filter (fun d:ℕ=>((d:ℝ)/(n:ℝ))∈J)).filter (fun d₂=>Q d₁ d₂),
       f ((d₁:ℝ)/(n:ℝ))*g ((d₂:ℝ)/(n:ℝ))*
        sliceSum n (roughCutoff κ n) slope h d₁ d₂| ≤ε:=by
 let _:OddCarrier.Data 5:=DswLeastPrime.mkOddData3 F 5 (by decide)
 have cW:3≤Fintype.card F:=five_two_lt_card F
 have gX:2<Fintype.card F:=by omega
 let q:ℝ:=(Fintype.card F:ℝ)
 have fB:(3:ℝ)≤q:=by dsimp only [q];exact_mod_cast cW
 have aQ:0<q:=by linarith
 have cX:0<singularSeries F 1:=singularSeries_pos F gX one_ne_zero
 let aA:ℝ:=3*(Real.exp (2*q))^2
 have dG:0<aA:=by positivity
 have cG:(0:ℝ)<(δ:ℝ):=by exact_mod_cast hδ
 obtain ⟨B_wide,iH,bO,iI,d5⟩:=
  Conjectures.Goldbach.DswCartierPelletOddRows F 5 (by norm_num) (δ:ℝ) cG 6 (by decide)
 obtain ⟨B_emp,i9,b6,jA,eS⟩:=
  Conjectures.Goldbach.DswRoughEmptyMarkTwist F 5 (by norm_num) 4 (by decide)
 intro ε hε
 let cH:ℝ:=min (min (bO/2) (b6/2))
  (min (min (1/4) ((δ:ℝ)/16))
   (min (Real.sqrt ((ε/8)/(16*B_wide*aA+1)))
    (Real.sqrt ((ε/8)/(B_emp*aA+1)))))
 have eT:0<cH:=by
  have:0<bO/2:=by positivity
  have:0<b6/2:=by positivity
  have:0<(δ:ℝ)/16:=by positivity
  have:0<Real.sqrt ((ε/8)/(16*B_wide*aA+1)):=Real.sqrt_pos.mpr (by positivity)
  have:0<Real.sqrt ((ε/8)/(B_emp*aA+1)):=Real.sqrt_pos.mpr (by positivity)
  exact lt_min (lt_min ‹_› ‹_›) (lt_min (lt_min (by norm_num) ‹_›) (lt_min ‹_› ‹_›))
 refine ⟨cH,eT,fun κ aT hκle=>?_⟩
 have eU:κ<bO:=by
  have h1:κ≤bO/2:=hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  linarith
 have fX:κ<b6:=by
  have h1:κ≤b6/2:=hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  linarith
 have hT:κ≤1/4:=hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
 have jU:κ≤(δ:ℝ)/16:=hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
 have cY:κ^2≤(ε/8)/(16*B_wide*aA+1):=by
  have h1:κ≤Real.sqrt ((ε/8)/(16*B_wide*aA+1)):=
   hκle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  calc
   κ^2≤(Real.sqrt ((ε/8)/(16*B_wide*aA+1)))^2:=pow_le_pow_left₀ aT.le h1 2
   _=(ε/8)/(16*B_wide*aA+1):=Real.sq_sqrt (by positivity)
 have fY:κ^2≤(ε/8)/(B_emp*aA+1):=by
  have h1:κ≤Real.sqrt ((ε/8)/(B_emp*aA+1)):=
   hκle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  calc
   κ^2≤(Real.sqrt ((ε/8)/(B_emp*aA+1)))^2:=pow_le_pow_left₀ aT.le h1 2
   _=(ε/8)/(B_emp*aA+1):=Real.sq_sqrt (by positivity)
 obtain ⟨aB,iJ,d6,fZ⟩:=d5 κ aT eU
 obtain ⟨fJ,gY⟩:=eS κ aT fX
 have d7:∀ᶠ n:ℕ in atTop,
   ((n:ℝ)+1)^4*q^(-(aB*(n:ℝ)^(1/10:ℝ)))≤
    (ε/8)*singularSeries F 1:=by
  have bP:Filter.Tendsto (fun n:ℕ=>
    ((n:ℝ)+1)^4*q^(-(aB*(n:ℝ)^(1/10:ℝ))))
    atTop (nhds 0):=by
   refine squeeze_zero_norm' (a:=fun n:ℕ=>
     ((n:ℝ)+1)^4*((Nat.factorial 50:ℝ)/(aB*(n:ℝ)^(1/10:ℝ))^50)) ?_ ?_
   ·filter_upwards [eventually_ge_atTop 1] with n hn
    have aJ:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have bQ:Real.exp 1≤q:=Real.exp_one_lt_d9.le.trans (by linarith)
    set x:ℝ:=aB*(n:ℝ)^(1/10:ℝ)
    have aR:0<x:=by positivity
    have bR:Real.exp x≤q^x:=by
     rw [show Real.exp x=(Real.exp 1)^x by rw [←Real.exp_mul,one_mul]]
     exact Real.rpow_le_rpow (Real.exp_pos 1).le bQ aR.le
    have h1:q^(-x)≤Real.exp (-x):=by
     rw [Real.rpow_neg aQ.le,Real.exp_neg]
     exact inv_anti₀ (Real.exp_pos x) bR
    have h2:x^50/(Nat.factorial 50:ℝ)≤Real.exp x:=
     Real.pow_div_factorial_le_exp x aR.le 50
    have h3:Real.exp (-x)≤(Nat.factorial 50:ℝ)/x^50:=by
     rw [Real.exp_neg,le_div_iff₀ (pow_pos aR 50),inv_mul_le_iff₀ (Real.exp_pos x)]
     have eV:(0:ℝ)<Nat.factorial 50:=by positivity
     have:=(div_le_iff₀ eV).mp h2
     linarith
    exact h1.trans h3
   ·have bY:∀ᶠ n:ℕ in atTop,
      ((n:ℝ)+1)^4*((Nat.factorial 50:ℝ)/(aB*(n:ℝ)^(1/10:ℝ))^50)≤
       (16*(Nat.factorial 50:ℝ)/aB^50)*((n:ℝ)⁻¹):=by
     filter_upwards [eventually_ge_atTop 1] with n hn
     have kY:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
     have aN:(0:ℝ)<(n:ℝ):=by linarith
     have jV:((n:ℝ)^(1/10:ℝ))^50=(n:ℝ)^5:=by
      rw [←Real.rpow_natCast ((n:ℝ)^(1/10:ℝ)) 50,←Real.rpow_mul aN.le]
      norm_num
     rw [mul_pow,jV]
     have h4:((n:ℝ)+1)^4≤16*(n:ℝ)^4:=by
      have h2:(n:ℝ)+1≤2*(n:ℝ):=by linarith
      calc ((n:ℝ)+1)^4≤(2*(n:ℝ))^4:=pow_le_pow_left₀ (by positivity) h2 4
       _=16*(n:ℝ)^4:=by ring
     calc
      ((n:ℝ)+1)^4*((Nat.factorial 50:ℝ)/(aB^50*(n:ℝ)^5))
       ≤(16*(n:ℝ)^4)*((Nat.factorial 50:ℝ)/(aB^50*(n:ℝ)^5)):=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _=(16*(Nat.factorial 50:ℝ)/aB^50)*(n:ℝ)⁻¹ :=by
        field_simp [aN.ne']
    refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) bY ?_
    have bS:=(tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
     (16*(Nat.factorial 50:ℝ)/aB^50)
    rw [mul_zero] at bS
    exact bS
  exact (bP.eventually (gt_mem_nhds (by positivity:(0:ℝ)<(ε/8)*singularSeries F 1))).mono
   fun _ h=>h.le
 have f0:∀ᶠ n:ℕ in atTop,
   ((n:ℝ)+1)^4*((2^(n/(roughCutoff κ n+1)):ℝ)^2*(2*q^(n-roughCutoff κ n)))/
    (q^n*singularSeries F 1)≤ε/8:=by
  let bD:ℕ:=⌊1/κ⌋₊+1
  let C_sq:ℝ:=(2^bD:ℝ)^2*2*q/singularSeries F 1
  have bP:Filter.Tendsto (fun n:ℕ=>C_sq*((n:ℝ)+1)^4*q^(-(κ*(n:ℝ)))) atTop (nhds 0):=by
   refine squeeze_zero_norm' (a:=fun n:ℕ=>
     C_sq*((n:ℝ)+1)^4*((Nat.factorial 5:ℝ)/(κ*(n:ℝ))^5)) ?_ ?_
   ·filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have bQ:Real.exp 1≤q:=Real.exp_one_lt_d9.le.trans (by linarith)
    set x:ℝ:=κ*(n:ℝ)
    have aR:0<x:=by positivity
    have bR:Real.exp x≤q^x:=by
     rw [show Real.exp x=(Real.exp 1)^x by rw [←Real.exp_mul,one_mul]]
     exact Real.rpow_le_rpow (Real.exp_pos 1).le bQ aR.le
    have h1:q^(-x)≤Real.exp (-x):=by
     rw [Real.rpow_neg aQ.le,Real.exp_neg]
     exact inv_anti₀ (Real.exp_pos x) bR
    have h2:x^5/(Nat.factorial 5:ℝ)≤Real.exp x:=
     Real.pow_div_factorial_le_exp x aR.le 5
    have h3:Real.exp (-x)≤(Nat.factorial 5:ℝ)/x^5:=by
     rw [Real.exp_neg,le_div_iff₀ (pow_pos aR 5),inv_mul_le_iff₀ (Real.exp_pos x)]
     have eV:(0:ℝ)<Nat.factorial 5:=by positivity
     have:=(div_le_iff₀ eV).mp h2
     linarith
    exact h1.trans h3
   ·have bY:∀ᶠ n:ℕ in atTop,
      C_sq*((n:ℝ)+1)^4*((Nat.factorial 5:ℝ)/(κ*(n:ℝ))^5)≤
       (C_sq*16*(Nat.factorial 5:ℝ)/κ^5)*(n:ℝ)⁻¹ :=by
     filter_upwards [eventually_ge_atTop 1] with n hn
     have kY:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
     have aN:(0:ℝ)<(n:ℝ):=by linarith
     have h4:((n:ℝ)+1)^4≤16*(n:ℝ)^4:=by
      calc ((n:ℝ)+1)^4≤(2*(n:ℝ))^4:=pow_le_pow_left₀ (by positivity) (by linarith) 4
       _=16*(n:ℝ)^4:=by ring
     rw [mul_pow]
     calc
      C_sq*((n:ℝ)+1)^4*((Nat.factorial 5:ℝ)/(κ^5*(n:ℝ)^5))
       ≤C_sq*(16*(n:ℝ)^4)*((Nat.factorial 5:ℝ)/(κ^5*(n:ℝ)^5)):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _=(C_sq*16*(Nat.factorial 5:ℝ)/κ^5)*(n:ℝ)⁻¹ :=by
        field_simp [aN.ne']
    refine squeeze_zero' (Eventually.of_forall fun _=>by positivity) bY ?_
    have bS:=(tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
     (C_sq*16*(Nat.factorial 5:ℝ)/κ^5)
    rw [mul_zero] at bS
    exact bS
  filter_upwards [bP.eventually (gt_mem_nhds (by positivity:(0:ℝ)<ε/8)),
   eventually_ge_atTop (⌈2/κ⌉₊+2)] with n gZ l3
  have aN:0<n:=by omega
  set y:=roughCutoff κ n
  have aL:y=⌊κ*(n:ℝ)⌋₊:=roughCutoff_eq_floor (by linarith) aN
  have gI:y≤n:=by
   rw [aL];exact Nat.floor_le_of_le (by nlinarith)
  have f1:n/(y+1)≤bD:=by
   have fK:κ*(n:ℝ)<(y:ℝ)+1:=by rw [aL];exact Nat.lt_floor_add_one _
   have h1:((n/(y+1):ℕ):ℝ)≤(n:ℝ)/((y:ℝ)+1):=by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (y+1)
   have h2:(n:ℝ)/((y:ℝ)+1)≤1/κ:=by
    rw [div_le_div_iff₀ (by positivity) aT,one_mul,mul_comm];exact fK.le
   have h3:1/κ<(bD:ℝ):=by
    dsimp only [bD];push_cast;exact Nat.lt_floor_add_one _
   exact_mod_cast (h1.trans h2).trans h3.le
  have iL:((2^(n/(y+1)):ℝ)^2)≤(2^bD:ℝ)^2:=
   pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) f1) 2
  have hq_ratio:q^(n-y)/q^n≤q*q^(-(κ*(n:ℝ))):=by
   have hcast:((n-y:ℕ):ℝ)=(n:ℝ)-(y:ℝ):=Nat.cast_sub gI
   have lK:κ*(n:ℝ)-1<(y:ℝ):=by rw [aL];exact Nat.sub_one_lt_floor _
   rw [←Real.rpow_natCast q (n-y),←Real.rpow_natCast q n,←Real.rpow_sub aQ,hcast]
   have cI:(n:ℝ)-(y:ℝ)-(n:ℝ)=-(y:ℝ):=by ring
   rw [cI,show q*q^(-(κ*(n:ℝ)))=q^(1+-(κ*(n:ℝ))) by
    rw [Real.rpow_add aQ,Real.rpow_one]]
   exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
   ((n:ℝ)+1)^4*((2^(n/(y+1)):ℝ)^2*(2*q^(n-y)))/(q^n*singularSeries F 1)
    =((n:ℝ)+1)^4*((2^(n/(y+1)):ℝ)^2*2/singularSeries F 1)*(q^(n-y)/q^n):=by ring
   _≤((n:ℝ)+1)^4*((2^bD:ℝ)^2*2/singularSeries F 1)*(q*q^(-(κ*(n:ℝ)))):=
     mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right iL (by norm_num)) cX.le) (by positivity))
      hq_ratio (by positivity) (by positivity)
   _=C_sq*((n:ℝ)+1)^4*q^(-(κ*(n:ℝ))):=by dsimp only [C_sq];ring
   _≤ε/8:=gZ.le
 have f2:∀ᶠ n:ℕ in atTop,
   (16+2/κ)/q^(roughCutoff κ n+1)≤1:=by
  have bP:Filter.Tendsto (fun n:ℕ=>(16+2/κ)*q^(-(κ*(n:ℝ)))) atTop (nhds 0):=by
   refine squeeze_zero_norm' (a:=fun n:ℕ=>(16+2/κ)*(1/(κ*(n:ℝ)))) ?_ ?_
   ·filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have bQ:Real.exp 1≤q:=Real.exp_one_lt_d9.le.trans (by linarith)
    set x:ℝ:=κ*(n:ℝ)
    have aR:0<x:=by positivity
    have bR:Real.exp x≤q^x:=by
     rw [show Real.exp x=(Real.exp 1)^x by rw [←Real.exp_mul,one_mul]]
     exact Real.rpow_le_rpow (Real.exp_pos 1).le bQ aR.le
    have h1:q^(-x)≤Real.exp (-x):=by
     rw [Real.rpow_neg aQ.le,Real.exp_neg]
     exact inv_anti₀ (Real.exp_pos x) bR
    have h2:x≤Real.exp x:=by linarith [Real.add_one_le_exp x]
    have h3:Real.exp (-x)≤1/x:=by
     rw [Real.exp_neg,one_div];exact inv_anti₀ aR h2
    exact h1.trans h3
   ·have h1:(fun n:ℕ=>(16+2/κ)*(1/(κ*(n:ℝ))))=
      fun n:ℕ=>((16+2/κ)/κ)*(n:ℝ)⁻¹ :=by ext n;ring
    rw [h1]
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((16+2/κ)/κ)
  filter_upwards [bP.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n gZ l4
  set y:=roughCutoff κ n
  have aL:y=⌊κ*(n:ℝ)⌋₊:=roughCutoff_eq_floor (by linarith) (by omega)
  have g0:κ*(n:ℝ)≤((y+1:ℕ):ℝ):=by
   rw [aL];push_cast;exact (Nat.lt_floor_add_one _).le
  have iM:q^(κ*(n:ℝ))≤q^(y+1):=by
   rw [←Real.rpow_natCast q (y+1)]
   exact Real.rpow_le_rpow_of_exponent_le (by linarith) g0
  calc
   (16+2/κ)/q^(y+1)=(16+2/κ)*(q^(y+1))⁻¹ :=div_eq_mul_inv _ _
   _≤(16+2/κ)*q^(-(κ*(n:ℝ))):=by
     rw [Real.rpow_neg aQ.le]
     exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) iM) (by positivity)
   _≤1:=gZ.le
 let aX:ℕ:=⌈(16*aA*(1+rate 2 0)/(κ^4*(ε/8)))^2⌉₊+1
 let iN:ℕ:=max (max d6 fJ) (max aX (max (⌈4/κ^2⌉₊+1) (max (⌈2/κ⌉₊+2) (⌈12/(δ:ℝ)⌉₊+10))))
 filter_upwards [d7,f0,f2,eventually_ge_atTop iN] with n f3 iO iP hn
 have f4:d6≤n:=((le_max_left _ _).trans (le_max_left _ _)).trans hn
 have g1:fJ≤n:=((le_max_right _ _).trans (le_max_left _ _)).trans hn
 have f5:aX≤n:=((le_max_left _ _).trans (le_max_right _ _)).trans hn
 have lL:⌈4/κ^2⌉₊+1≤n:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
 have lZ:⌈2/κ⌉₊+2≤n:=((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
 have lM:⌈12/(δ:ℝ)⌉₊+10≤n:=((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
 have aN:0<n:=by omega
 have aJ:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr aN
 set y:ℕ:=roughCutoff κ n
 have aL:y=⌊κ*(n:ℝ)⌋₊:=roughCutoff_eq_floor (by linarith) aN
 have jW:(2:ℝ)≤κ*(n:ℝ):=by
  have hc:2/κ≤(⌈2/κ⌉₊:ℝ):=Nat.le_ceil _
  have hle:(⌈2/κ⌉₊:ℝ)≤(n:ℝ):=by exact_mod_cast (show ⌈2/κ⌉₊≤n by omega)
  have h3:2/κ≤(n:ℝ):=hc.trans hle
  rwa [div_le_iff₀ aT,mul_comm] at h3
 have fK:1≤y:=by rw [aL];exact Nat.le_floor (by push_cast;linarith)
 have cJ:(0:ℝ)<(y:ℝ):=Nat.cast_pos.mpr fK
 have f6:(κ/2)*(n:ℝ)≤(y:ℝ):=by
  have gJ:κ*(n:ℝ)-1<(y:ℝ):=by rw [aL];exact Nat.sub_one_lt_floor _
  linarith
 have jB:(y:ℝ)≤κ*(n:ℝ):=by rw [aL];exact Nat.floor_le (by positivity)
 have eW:n≤y^2:=by
  have hc:4/κ^2≤(⌈4/κ^2⌉₊:ℝ):=Nat.le_ceil _
  have hle:(⌈4/κ^2⌉₊:ℝ)≤(n:ℝ):=by exact_mod_cast (show ⌈4/κ^2⌉₊≤n by omega)
  have h4:(4:ℝ)≤κ^2*(n:ℝ):=by
   have:=hc.trans hle
   rwa [div_le_iff₀ (by positivity),mul_comm] at this
  have h1:(n:ℝ)≤((κ/2)*(n:ℝ))^2:=by nlinarith
  exact_mod_cast h1.trans (pow_le_pow_left₀ (by positivity) f6 2)
 have cK:(n:ℝ)/(y:ℝ)≤2/κ:=by
  rw [div_le_div_iff₀ cJ aT];linarith
 have f7:(n:ℝ)/((y:ℝ)+1)≤1/κ:=by
  have gJ:κ*(n:ℝ)<(y:ℝ)+1:=by rw [aL];exact Nat.lt_floor_add_one _
  rw [div_le_div_iff₀ (by positivity) aT,one_mul,mul_comm];exact gJ.le
 intro slope h hh f g hf hg
 have bZ:0<singularSeries F h:=singularSeries_pos F gX hh.1
 have kZ:singularSeries F 1≤ singularSeries F h:=singularSeries_one_le F gX hh.1
 have eX:=roughDensity_le_const_mul_singularSeries cW aT (by linarith) aN hh iP
 have eY:0≤roughDensity F y h:=by
  rw [←oddAvoid_eq_roughDensity_five F y h]
  exact (OddGoldbach.avoid_positive y h).le
 have cZ:h-C (1-(slope:F))*X^n∈
   (Finset.univ:Finset (Fin n→F)).image
    (fun a=>∑ i:Fin n,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val):=
  mem_dswV_iff_V.mpr hh.2
 let D1:=(Finset.range (n+1)).filter fun d:ℕ=>((d:ℝ)/(n:ℝ))∈I
 let D2:=(Finset.range (n+1)).filter fun d:ℕ=>((d:ℝ)/(n:ℝ))∈J
 have g2: |sliceSum n y slope h 0 0| ≤B_emp*κ^4*q^n*roughDensity F y h:=by
  have a7:=gY n g1 (slope:F) slope.ne_zero h hh.1 cZ
   (fun _=>(1:ℂ)) (fun _ _=>by simp) (fun _ _ _ _=>by simp)
  dsimp only at a7
  rw [←aL,dswDensity_eq_roughDensity] at a7
  have iQ:(sliceSum n y slope h 0 0:ℂ)=
    ∑ x∈(Finset.univ:Finset (Fin n→F)).image
      (fun a=>∑ i:Fin n,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val),
     let X:=Polynomial.X^n+x
     let Y:=Polynomial.C (slope:F)*X+h
     if Squarefree (X*Y)∧
       ∀ P∈((Finset.range (y+1)).biUnion (fun k=>
        ((Finset.univ:Finset (Fin k→F)).image
         (fun a=>∑ i:Fin k,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
         (fun z=>(Polynomial.X:Polynomial F)^k+z))),Irreducible P→¬ P∣X*Y
     then ((-1:ℂ)^(normalizedFactors X).card)*((-1:ℂ)^(normalizedFactors Y).card)*1
     else 0:=by
   unfold sliceSum
   rw [Complex.ofReal_sum]
   refine Finset.sum_bij (fun (A:DswCubicOT.M F n) _=>A.1-Polynomial.X^n)
    (fun A _=>mem_dswV_iff_V.mpr ((DswCubicOT.mem_M_iff_sub_X_pow_mem_V F).mp A.2))
    (fun jS _ jT _ heq=>Subtype.ext (by linear_combination heq))
    (fun x hx=>⟨⟨Polynomial.X^n+x,(DswCubicOT.mem_M_iff_sub_X_pow_mem_V F).mpr (by simpa using mem_dswV_iff_V.mp hx)⟩,
     Finset.mem_univ _,by ring⟩)
    (fun A _=>?_)
   have b5:Polynomial.X^n+(A.1-Polynomial.X^n)=A.1:=by ring
   dsimp only
   rw [b5]
   have b3:
     (A.1∈DswCubicOT.Rough F n y∧
      DswCubicOT.affine F slope h A.1∈DswCubicOT.Rough F n y∧
      Squarefree (A.1*DswCubicOT.affine F slope h A.1))↔
     (Squarefree (A.1*(C (slope:F)*A.1+h))∧
      ∀ P∈((Finset.range (y+1)).biUnion (fun k=>
       ((Finset.univ:Finset (Fin k→F)).image
        (fun a=>∑ i:Fin k,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
        (fun z=>(Polynomial.X:Polynomial F)^k+z))),
       Irreducible P→¬ P∣A.1*(C (slope:F)*A.1+h)):=by
    have cU:=(DswCubicOT.affine_mem_M_iff F hh).mpr A.2
    constructor
    ·rintro ⟨hXr,cT,hsq⟩
     refine ⟨hsq,fun P d8 aD eZ=>?_⟩
     obtain ⟨aE,aP⟩:=mem_dswUpto_iff.mp d8
     rcases aD.prime.dvd_mul.mp eZ with g3 | hPY
     ·exact not_lt.mpr aP (hXr.2.2 P ⟨aE,aD⟩ g3)
     ·exact not_lt.mpr aP (cT.2.2 P ⟨aE,aD⟩ hPY)
    ·rintro ⟨hsq,hav⟩
     refine ⟨⟨A.2,hsq.squarefree_of_dvd (dvd_mul_right _ _),
      fun P ⟨aE,aD⟩ g3=>lt_of_not_ge fun aP=>
       hav P (mem_dswUpto_iff.mpr ⟨aE,aP⟩) aD (dvd_mul_of_dvd_left g3 _)⟩,
      ⟨cU,hsq.squarefree_of_dvd (dvd_mul_left _ _),
       fun P ⟨aE,aD⟩ hPY=>lt_of_not_ge fun aP=>
        hav P (mem_dswUpto_iff.mpr ⟨aE,aP⟩) aD (dvd_mul_of_dvd_right hPY _)⟩,
      hsq⟩
   by_cases hr:A.1∈DswCubicOT.Rough F n y∧
     DswCubicOT.affine F slope h A.1∈DswCubicOT.Rough F n y∧
     Squarefree (A.1*DswCubicOT.affine F slope h A.1)
   ·rw [ite_eq_left hr,ite_eq_left (b3.mp hr),mul_one]
    have bG:Squarefree A.1:=hr.2.2.squarefree_of_dvd (dvd_mul_right _ _)
    have bH:Squarefree (DswCubicOT.affine F slope h A.1):=hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
    have fL:∀ (Z:F[X]),Squarefree Z→
      (∑ D∈squarefreeMonicDivisors Z,if D.natDegree=0 then (-1:ℝ)^(normalizedFactors (Z/D)).card else 0)=
      (-1:ℝ)^(normalizedFactors Z).card:=fun Z g4=>by
     rw [Finset.sum_eq_single (1:F[X])]
     ·simp
     ·intro D hD k0
      have hDm:=((mem_squarefreeMonicDivisors g4).mp hD).1
      have jX:D.natDegree≠0:=fun hz=>k0 (Polynomial.eq_one_of_monic_natDegree_zero hDm hz)
      rw [ite_eq_right jX]
     ·intro h1
      exact absurd ((mem_squarefreeMonicDivisors g4).mpr ⟨Polynomial.monic_one,one_dvd Z⟩) h1
    rw [fL A.1 bG,fL _ bH]
    change (((-1:ℝ)^(normalizedFactors A.1).card*(-1:ℝ)^(normalizedFactors (C (slope:F)*A.1+h)).card:ℝ):ℂ)=_
    push_cast;rfl
   ·rw [ite_eq_right hr,ite_eq_right (fun h'=>hr (b3.mpr h')),Complex.ofReal_zero]
  rw [←Real.norm_eq_abs,←Complex.norm_real,iQ]
  exact a7
 let E_sq:ℝ:=(2^(n/(y+1)):ℝ)^2*(2*q^(n-y))
 have cR:∀ d₁∈D1,∀ d₂∈D2,d₂≤d₁→¬ n≤(d₁-d₂)^2→(d₁=0∧d₂=0→False)→
   |sliceSum n y slope h d₁ d₂| ≤
    E_sq+(1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2:=by
  intro d₁ a0 d₂ a1 a2 c0 k1
  have a8:=(Finset.mem_filter.mp a0).2
  have a9:=(Finset.mem_filter.mp a1).2
  have bA:uLo≤(d₁:ℚ)/(n:ℚ)∧(d₁:ℚ)/(n:ℚ)≤uHi:=
   ⟨by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hI _ a8).1,by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hI _ a8).2⟩
  have bB:vLo≤(d₂:ℚ)/(n:ℚ)∧(d₂:ℚ)/(n:ℚ)≤vHi:=
   ⟨by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hJ _ a9).1,by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hJ _ a9).2⟩
  obtain ⟨_,_,_,dH⟩:=hM _ _ bA.1 bA.2 bB.1 bB.2
  have kD:(δ:ℝ)*(n:ℝ)≤(n:ℝ)-(d₁:ℝ)-(d₂:ℝ):=by
   have h1:(δ:ℝ)≤1-(d₁:ℝ)/(n:ℝ)-(d₂:ℝ)/(n:ℝ):=by have hq:=(Rat.cast_le (K:=ℝ)).mpr dH;push_cast at hq;exact hq
   have h2:=mul_le_mul_of_nonneg_right h1 aJ.le
   have h3:(1-(d₁:ℝ)/(n:ℝ)-(d₂:ℝ)/(n:ℝ))*(n:ℝ)=(n:ℝ)-(d₁:ℝ)-(d₂:ℝ):=by field_simp
   linarith
  have cL:d₂+d₁≤n:=by
   have:((d₂+d₁:ℕ):ℝ)≤(n:ℝ):=by push_cast;linarith [mul_pos cG aJ]
   exact_mod_cast this
  let R:=(Slice.marks y d₁ h×ˢ Slice.marks y d₂ h).filter
   fun r=>IsCoprime r.1 r.2∧(DswLeastPrime.originA (slope:F) h r.1 r.2 (n-d₁) (n-d₂)).Nonempty
  have g5:∀ r:F[X]×F[X],∃ p1 p2:F[X],
    r∈R→(p1,p2)∈DswLeastPrime.originA (slope:F) h r.1 r.2 (n-d₁) (n-d₂):=fun r=>by
   by_cases hr:r∈R
   ·obtain ⟨⟨p1,p2⟩,hp⟩:=(Finset.mem_filter.mp hr).2.2;exact ⟨p1,p2,fun _=>hp⟩
   ·exact ⟨0,0,fun hm=>(hr hm).elim⟩
  choose A₀ C₀ b9 using g5
  have b7:=sliceSum_sub_wideSum_le_five F hh cL A₀ C₀ b9
  by_cases c1:R=∅
  ·change |sliceSum n y slope h d₁ d₂-∑ r∈R,_| ≤_ at b7
   rw [c1,Finset.sum_empty,sub_zero] at b7
   exact b7.trans (le_add_of_nonneg_right (by have:=(positive_rate 0).le;positivity))
  ·obtain ⟨e3,iR⟩:=Finset.nonempty_iff_ne_empty.mpr c1
   have e4:y<d₁:=by
    have c2:0<d₁:=by
     by_contra h0
     exact k1 ⟨by omega,by omega⟩
    have jC:=(Finset.mem_product.mp (Finset.mem_filter.mp iR).1).1
    have cM:=Slice.marks_monic jC
    have jY:=Slice.marks_rough jC
    by_contra hle
    have jZ:e3.1≠1:=fun h1=>by have hd:=cM.2;rw [h1,Polynomial.natDegree_one] at hd;omega
    have k2:¬ IsUnit e3.1:=fun hu=>jZ (Polynomial.eq_one_of_monic_natDegree_zero cM.1 (Polynomial.natDegree_eq_zero_of_isUnit hu))
    obtain ⟨p0,d9,f8⟩:=WfDvdMonoid.exists_irreducible_factor k2 cM.1.ne_zero
    let P:=normalize p0
    have aE:P.Monic:=Polynomial.monic_normalize d9.ne_zero
    have aD:Irreducible P:=(associated_normalize p0).irreducible d9
    have fM:P∣e3.1:=(associated_normalize p0).dvd_iff_dvd_left.mp f8
    have iS:P.natDegree≤y:=(Polynomial.natDegree_le_of_dvd fM cM.1.ne_zero).trans (by rw [cM.2];omega)
    exact jY P (OddGoldbach.mem_primeSet.mpr ⟨aE,aD,iS⟩) fM
   have f9:0<d₂:=by
    by_contra h0
    have k3:d₂=0:=by omega
    apply c0;rw [k3,Nat.sub_zero]
    exact eW.trans (Nat.pow_le_pow_left e4.le 2)
   have gA:3+8*y≤n-d₂-d₁:=by
    have l5:(12:ℝ)≤(δ:ℝ)*(n:ℝ):=by
     have hc:12/(δ:ℝ)≤(⌈12/(δ:ℝ)⌉₊:ℝ):=Nat.le_ceil _
     have hle:(⌈12/(δ:ℝ)⌉₊:ℝ)≤(n:ℝ):=by exact_mod_cast (show ⌈12/(δ:ℝ)⌉₊≤n by omega)
     have:=hc.trans hle
     rwa [div_le_iff₀ cG,mul_comm] at this
    have hcast:((n-d₂-d₁:ℕ):ℝ)=(n:ℝ)-(d₁:ℝ)-(d₂:ℝ):=by
     rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];ring
    have:((3+8*y:ℕ):ℝ)≤((n-d₂-d₁:ℕ):ℝ):=by
     push_cast;rw [hcast];nlinarith
    exact_mod_cast this
   have j1:
     |∑ r∈R,∑ x∈OddGoldbach.vectors (n-d₂-d₁),
      let A:=A₀ r+r.2*x
      let C_val:=C₀ r+C (slope:F)*r.1*x
      if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
       (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
      else 0| ≤
     (1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have iT:∀ r∈R,
      |∑ x∈OddGoldbach.vectors (n-d₂-d₁),
       let A:=A₀ r+r.2*x
       let C_val:=C₀ r+C (slope:F)*r.1*x
       if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
        (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
       else 0| ≤
      q^(n-d₂-d₁)*roughDensity F y h*(1+rate 2 0):=by
     intro r hr
     obtain ⟨aK,_,_⟩:=Finset.mem_filter.mp hr
     obtain ⟨hDm,aM⟩:=Finset.mem_product.mp aK
     refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
     have gW:∀ x∈OddGoldbach.vectors (n-d₂-d₁),
       |let A:=A₀ r+r.2*x
        let C_val:=C₀ r+C (slope:F)*r.1*x
        if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
         (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
        else 0| ≤
       if OddGoldbach.rough y (A₀ r+r.2*x)∧OddGoldbach.rough y (C₀ r+C (slope:F)*r.1*x)
       then (1:ℝ) else 0:=fun x _=>by
      dsimp only
      by_cases h1:Squarefree ((A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x))∧
        OddGoldbach.rough y ((A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x))
      ·rw [ite_eq_left h1,ite_eq_left (OddGoldbach.rough_mul.mp h1.2)]
       simp [abs_mul]
      ·rw [ite_eq_right h1,abs_zero]
       split_ifs<;>norm_num
     refine (Finset.sum_le_sum gW).trans ?_
     rw [Finset.sum_boole]
     exact near_rough_card_le_five F slope.ne_zero fK gA (Finset.mem_filter.mp (b9 r hr)).2
      (Slice.marks_rough hDm) (Slice.marks_rough aM)
    refine (Finset.sum_le_sum iT).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have g6:(R.card:ℝ)≤q^(d₁+d₂)/(y:ℝ)^2:=by
     have cI:R⊆Slice.marks y d₁ h×ˢ Slice.marks y d₂ h:=Finset.filter_subset _ _
     have dI:R.card≤(Slice.marks y d₁ h).card*(Slice.marks y d₂ h).card:=
      (Finset.card_le_card cI).trans_eq (Finset.card_product _ _)
     have h1:=Slice.marks_size h (by omega:0<y) (by omega:0<d₁)
     have h2:=Slice.marks_size h (by omega:0<y) f9
     calc
      (R.card:ℝ)≤((Slice.marks y d₁ h).card:ℝ)*((Slice.marks y d₂ h).card:ℝ):=by exact_mod_cast dI
      _≤(q^d₁/(y:ℝ))*(q^d₂/(y:ℝ)):=mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _=q^(d₁+d₂)/(y:ℝ)^2:=by rw [pow_add];ring
    have hpow:q^(d₁+d₂)*q^(n-d₂-d₁)=q^n:=by
     rw [←pow_add,show d₁+d₂+(n-d₂-d₁)=n by omega]
    calc
     (R.card:ℝ)*(q^(n-d₂-d₁)*roughDensity F y h*(1+rate 2 0))
      ≤(q^(d₁+d₂)/(y:ℝ)^2)*(q^(n-d₂-d₁)*roughDensity F y h*(1+rate 2 0)):=
       mul_le_mul_of_nonneg_right g6 (mul_nonneg (mul_nonneg (by positivity) eY) (add_nonneg zero_le_one (positive_rate 0).le))
     _=(1+rate 2 0)*(q^(d₁+d₂)*q^(n-d₂-d₁))*roughDensity F y h/(y:ℝ)^2:=by ring
     _=(1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2:=by rw [hpow]
   have e5:=abs_sub_le (sliceSum n y slope h d₁ d₂)
    (∑ r∈R,∑ x∈OddGoldbach.vectors (n-d₂-d₁),
     let A:=A₀ r+r.2*x
     let C_val:=C₀ r+C (slope:F)*r.1*x
     if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
      (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
     else 0) 0
   simp only [sub_zero] at e5
   linarith
 have dJ:∀ d₁∈D1,∀ d₂∈D2,d₂≤d₁→n≤(d₁-d₂)^2→
   |sliceSum n y slope h d₁ d₂| ≤
    E_sq+
    (if d₂=0 then B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)
     else B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2)+
    q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by
  intro d₁ a0 d₂ a1 a2 b0
  have a8:=(Finset.mem_filter.mp a0).2
  have a9:=(Finset.mem_filter.mp a1).2
  have bA:uLo≤(d₁:ℚ)/(n:ℚ)∧(d₁:ℚ)/(n:ℚ)≤uHi:=
   ⟨by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hI _ a8).1,by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hI _ a8).2⟩
  have bB:vLo≤(d₂:ℚ)/(n:ℚ)∧(d₂:ℚ)/(n:ℚ)≤vHi:=
   ⟨by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hJ _ a9).1,by rw [←Rat.cast_le (K:=ℝ)];push_cast;exact (hJ _ a9).2⟩
  obtain ⟨_,_,jD,dH⟩:=hM _ _ bA.1 bA.2 bB.1 bB.2
  have iU:max ((d₁:ℚ)/(n:ℚ)) ((d₂:ℚ)/(n:ℚ))=(d₁:ℚ)/(n:ℚ):=
   max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast a2) (Nat.cast_nonneg n))
  have iV:min ((d₁:ℚ)/(n:ℚ)) ((d₂:ℚ)/(n:ℚ))=(d₂:ℚ)/(n:ℚ):=
   min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast a2) (Nat.cast_nonneg n))
  rw [iU,iV] at jD
  have l6:5*(d₁:ℝ)+(δ:ℝ)*(n:ℝ)≤(n:ℝ)+3*(d₂:ℝ):=by
   have h1:(δ:ℝ)≤1-5*((d₁:ℝ)/(n:ℝ))+3*((d₂:ℝ)/(n:ℝ)):=by have hq:=(Rat.cast_le (K:=ℝ)).mpr jD;push_cast at hq;exact hq
   have h2:=mul_le_mul_of_nonneg_right h1 aJ.le
   have h3:(1-5*((d₁:ℝ)/(n:ℝ))+3*((d₂:ℝ)/(n:ℝ)))*(n:ℝ)=
     (n:ℝ)-5*(d₁:ℝ)+3*(d₂:ℝ):=by field_simp
   linarith
  have lN:(δ:ℝ)*(n:ℝ)≤(n:ℝ)-(d₁:ℝ)-(d₂:ℝ):=by
   have h1:(δ:ℝ)≤1-(d₁:ℝ)/(n:ℝ)-(d₂:ℝ)/(n:ℝ):=by have hq:=(Rat.cast_le (K:=ℝ)).mpr dH;push_cast at hq;exact hq
   have h2:=mul_le_mul_of_nonneg_right h1 aJ.le
   have h3:(1-(d₁:ℝ)/(n:ℝ)-(d₂:ℝ)/(n:ℝ))*(n:ℝ)=
     (n:ℝ)-(d₁:ℝ)-(d₂:ℝ):=by field_simp
   linarith
  have cL:d₂+d₁≤n:=by
   have:((d₂+d₁:ℕ):ℝ)≤(n:ℝ):=by push_cast;linarith [mul_pos cG aJ]
   exact_mod_cast this
  have k4:2*d₁≤n:=by
   have:(2*(d₁:ℝ))≤(n:ℝ):=by
    have lO:(d₂:ℝ)≤(d₁:ℝ):=by exact_mod_cast a2
    linarith [mul_pos cG aJ]
   exact_mod_cast this
  have lP:(δ:ℝ)*(n:ℝ)≤((n-d₂-d₁:ℕ):ℝ):=by
   rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];linarith
  have k5:(((5:ℕ):ℝ)-1)*((d₁-d₂:ℕ):ℝ)+(δ:ℝ)*(n:ℝ)≤((n-d₂-d₁:ℕ):ℝ):=by
   have e1:((d₁-d₂:ℕ):ℝ)=(d₁:ℝ)-(d₂:ℝ):=by rw [Nat.cast_sub a2]
   have e2:((n-d₂-d₁:ℕ):ℝ)=(n:ℝ)-(d₂:ℝ)-(d₁:ℝ):=by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
   rw [e1,e2];norm_num;linarith
  have c2:0<d₁:=by
   by_contra h0;have:d₁=0:=by omega
   have:d₂=0:=by omega
   simp [‹d₁=0›,‹d₂=0›] at b0;omega
  let R:=(Slice.marks y d₁ h×ˢ Slice.marks y d₂ h).filter
   fun r=>IsCoprime r.1 r.2∧(DswLeastPrime.originA (slope:F) h r.1 r.2 (n-d₁) (n-d₂)).Nonempty
  have g5:∀ r:F[X]×F[X],∃ p1 p2:F[X],
    r∈R→(p1,p2)∈DswLeastPrime.originA (slope:F) h r.1 r.2 (n-d₁) (n-d₂):=fun r=>by
   by_cases hr:r∈R
   ·obtain ⟨⟨p1,p2⟩,hp⟩:=(Finset.mem_filter.mp hr).2.2;exact ⟨p1,p2,fun _=>hp⟩
   ·exact ⟨0,0,fun hm=>(hr hm).elim⟩
  choose A₀ C₀ b9 using g5
  have b7:=sliceSum_sub_wideSum_le_five F hh cL A₀ C₀ b9
  have g7:∀ r∈R,
    r.1∈((Finset.univ:Finset (Fin d₁→F)).image
     (fun a=>∑ i:Fin d₁,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
     (fun x=>(Polynomial.X:Polynomial F)^d₁+x)∧
    r.2∈((Finset.univ:Finset (Fin d₂→F)).image
     (fun a=>∑ i:Fin d₂,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
     (fun x=>(Polynomial.X:Polynomial F)^d₂+x)∧
    (Squarefree (r.1*r.2)∧
     ∀ P∈(Finset.range (⌊κ*(n:ℝ)⌋₊+1)).biUnion (fun k=>
      ((Finset.univ:Finset (Fin k→F)).image
       (fun a=>∑ i:Fin k,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
       (fun x=>(Polynomial.X:Polynomial F)^k+x)),
      Irreducible P→¬ P∣r.1*r.2)∧
    IsCoprime (r.1*r.2) h:=by
   intro r hr
   obtain ⟨aK,eM,_⟩:=Finset.mem_filter.mp hr
   obtain ⟨hD,hE⟩:=Finset.mem_product.mp aK
   have hDm:=Slice.marks_monic hD
   have aM:=Slice.marks_monic hE
   have j2:=OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD).1
   have j3:=OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hE).1
   have hDsq:Squarefree r.1:=(squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr j2.2.2.2
   have dC:Squarefree r.2:=(squarefree_iff_nodup_normalizedFactors aM.1.ne_zero).mpr j3.2.2.2
   refine ⟨mem_dswM_iff_M.mpr hDm,mem_dswM_iff_M.mpr aM,
    ⟨squarefree_mul_of_coprime_aux hDsq dC eM,fun P d8 aD eZ=>?_⟩,
    (Finset.mem_filter.mp hD).2.mul_left (Finset.mem_filter.mp hE).2⟩
   obtain ⟨aE,aP⟩:=mem_dswUpto_iff.mp d8
   rw [←aL] at aP
   exact ((Slice.marks_rough hD).mul (Slice.marks_rough hE))
    P (OddGoldbach.mem_primeSet.mpr ⟨aE,aD,aP⟩) eZ
  have gB:∀ r∈R,
    A₀ r∈((Finset.univ:Finset (Fin (n-d₁)→F)).image
     (fun a=>∑ i:Fin (n-d₁),Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
     (fun x=>(Polynomial.X:Polynomial F)^(n-d₁)+x)∧
    C₀ r∈((Finset.univ:Finset (Fin (n-d₂)→F)).image
     (fun a=>∑ i:Fin (n-d₂),Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
     (fun x=>(Polynomial.X:Polynomial F)^(n-d₂)+x)∧
    r.2*C₀ r=C (slope:F)*r.1*A₀ r+h:=by
   intro r hr
   obtain ⟨hm,he⟩:=Finset.mem_filter.mp (b9 r hr)
   obtain ⟨h1,h2⟩:=Finset.mem_product.mp hm
   exact ⟨mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h1),
       mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h2),he⟩
  have a3:=fZ n f4 (slope:F) slope.ne_zero h hh.1 cZ
   d₂ d₁ a2 k4 b0 (Or.inl k5) R g7 A₀ C₀ gB
   (fun A _=>(-1:ℂ)^(normalizedFactors A).card) (fun A _=>by simp)
   (fun _ _=>(1:ℂ)) (fun _ _=>⟨fun _ _=>by simp,fun _ _ _ _=>by simp⟩)
  dsimp only at a3
  rw [←aL,dswDensity_eq_roughDensity] at a3
  have j4:
    |∑ r∈R,∑ x∈OddGoldbach.vectors (n-d₂-d₁),
     let A:=A₀ r+r.2*x
     let C_val:=C₀ r+C (slope:F)*r.1*x
     if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
      (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
     else 0| ≤
    B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*q^(n-d₂-d₁)+
    q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by
   have iW:OddGoldbach.vectors (n-d₂-d₁)=
     (Finset.univ:Finset (Fin (n-d₂-d₁)→F)).image
      (fun a=>∑ i:Fin (n-d₂-d₁),Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val):=by
    ext x
    rw [mem_dswV_iff_V,OddGoldbach.mem_vectors]
    simp [DswCubicOT.V,Polynomial.mem_degreeLT]
   have e6:∀ r∈R,
     |∑ x∈OddGoldbach.vectors (n-d₂-d₁),
      let A:=A₀ r+r.2*x
      let C_val:=C₀ r+C (slope:F)*r.1*x
      if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
       (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
      else 0| =
     ‖∑ x∈(Finset.univ:Finset (Fin (n-d₂-d₁)→F)).image
       (fun a=>∑ i:Fin (n-d₂-d₁),Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val),
      let A:=A₀ r+r.2*x
      let C_val:=C₀ r+C (slope:F)*r.1*x
      if Squarefree (A*C_val)∧
        ∀ P∈(Finset.range (y+1)).biUnion (fun k=>
         ((Finset.univ:Finset (Fin k→F)).image
          (fun a=>∑ i:Fin k,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
          (fun z=>(Polynomial.X:Polynomial F)^k+z)),
         Irreducible P→¬ P∣A*C_val
      then ((-1:ℂ)^(normalizedFactors A).card)*((-1:ℂ)^(normalizedFactors C_val).card)*1
      else 0‖:=by
    intro r _
    rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum,iW]
    congr 1
    refine Finset.sum_congr rfl fun x _=>?_
    dsimp only
    have eA:OddGoldbach.rough y ((A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x))↔
      ∀ P∈(Finset.range (y+1)).biUnion (fun k=>
       ((Finset.univ:Finset (Fin k→F)).image
        (fun a=>∑ i:Fin k,Polynomial.C (a i)*(Polynomial.X:Polynomial F)^i.val)).image
        (fun z=>(Polynomial.X:Polynomial F)^k+z)),
       Irreducible P→¬ P∣(A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x):=by
     unfold OddGoldbach.rough
     constructor
     ·intro hr P d8 aD;obtain ⟨aE,aP⟩:=mem_dswUpto_iff.mp d8
      exact hr P (OddGoldbach.mem_primeSet.mpr ⟨aE,aD,aP⟩)
     ·intro hr P hP;obtain ⟨aE,aD,aP⟩:=OddGoldbach.mem_primeSet.mp hP
      exact hr P (mem_dswUpto_iff.mpr ⟨aE,aP⟩) aD
    by_cases hc:Squarefree ((A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x))∧
      OddGoldbach.rough y ((A₀ r+r.2*x)*(C₀ r+C (slope:F)*r.1*x))
    ·rw [ite_eq_left hc,ite_eq_left ⟨hc.1,eA.mp hc.2⟩,mul_one]
     push_cast;rfl
    ·rw [ite_eq_right hc,ite_eq_right (fun h'=>hc ⟨h'.1,eA.mpr h'.2⟩),Complex.ofReal_zero]
   have gC:=(div_le_iff₀ (by positivity:(0:ℝ)<q^n)).mp a3
   have e7:q^n/q^(d₂+d₁)=q^(n-d₂-d₁):=by
    rw [div_eq_iff (by positivity:q^(d₂+d₁)≠0),←pow_add,show n-d₂-d₁+(d₂+d₁)=n by omega]
   calc
    |∑ r∈R,_|
     ≤∑ r∈R, |∑ x∈OddGoldbach.vectors (n-d₂-d₁),_| :=Finset.abs_sum_le_sum_abs _ _
    _=∑ r∈R,‖_‖:=Finset.sum_congr rfl e6
    _≤(B_wide*κ^6*(R.card:ℝ)*roughDensity F y h/q^(d₂+d₁)+
       q^(-(aB*(n:ℝ)^(1/10:ℝ))))*q^n:=gC
    _=B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*(q^n/q^(d₂+d₁))+
       q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by ring
    _=B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*q^(n-d₂-d₁)+
       q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by rw [e7]
  have cI:R⊆Slice.marks y d₁ h×ˢ Slice.marks y d₂ h:=Finset.filter_subset _ _
  have dI:R.card≤(Slice.marks y d₁ h).card*(Slice.marks y d₂ h).card:=
   (Finset.card_le_card cI).trans_eq (Finset.card_product _ _)
  have fN:=Slice.marks_size h (by omega:0<y) c2
  have lQ:
    B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*q^(n-d₂-d₁)≤
    if d₂=0 then B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)
    else B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2:=by
   by_cases dK:d₂=0
   ·rw [ite_eq_left dK]
    have k6:((Slice.marks y d₂ h).card:ℝ)≤1:=by
     have iX:Slice.marks y d₂ h⊆OddGoldbach.monics 0:=fun E hE=>
      OddGoldbach.mem_monics.mpr (dK ▸ Slice.marks_monic hE)
     exact_mod_cast (Finset.card_le_card iX).trans_eq (by rw [OddGoldbach.card_monics,pow_zero])
    have l7:(R.card:ℝ)≤q^d₁/(y:ℝ):=by
     calc
      (R.card:ℝ)≤((Slice.marks y d₁ h).card:ℝ)*((Slice.marks y d₂ h).card:ℝ):=by exact_mod_cast dI
      _≤(q^d₁/(y:ℝ))*1:=mul_le_mul fN k6 (Nat.cast_nonneg _) (by positivity)
      _=q^d₁/(y:ℝ):=mul_one _
    have iY:q^d₁*q^(n-d₂-d₁)=q^n:=by
     rw [←pow_add,show d₁+(n-d₂-d₁)=n by omega]
    calc
     B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*q^(n-d₂-d₁)
      ≤B_wide*κ^6*(q^d₁/(y:ℝ))*roughDensity F y h*q^(n-d₂-d₁):=by
       have k7:0≤B_wide*κ^6:=by positivity
       gcongr
     _=B_wide*κ^6*(q^d₁*q^(n-d₂-d₁))*roughDensity F y h/(y:ℝ):=by ring
     _=B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ):=by rw [iY]
   ·rw [ite_eq_right dK]
    have iZ:=Slice.marks_size h (by omega:0<y) (Nat.pos_of_ne_zero dK)
    have l8:(R.card:ℝ)≤q^(d₁+d₂)/(y:ℝ)^2:=by
     calc
      (R.card:ℝ)≤((Slice.marks y d₁ h).card:ℝ)*((Slice.marks y d₂ h).card:ℝ):=by exact_mod_cast dI
      _≤(q^d₁/(y:ℝ))*(q^d₂/(y:ℝ)):=mul_le_mul fN iZ (Nat.cast_nonneg _) (by positivity)
      _=q^(d₁+d₂)/(y:ℝ)^2:=by rw [pow_add];ring
    have i0:q^(d₁+d₂)*q^(n-d₂-d₁)=q^n:=by
     rw [←pow_add,show d₁+d₂+(n-d₂-d₁)=n by omega]
    calc
     B_wide*κ^6*(R.card:ℝ)*roughDensity F y h*q^(n-d₂-d₁)
      ≤B_wide*κ^6*(q^(d₁+d₂)/(y:ℝ)^2)*roughDensity F y h*q^(n-d₂-d₁):=by
       have k7:0≤B_wide*κ^6:=by positivity
       gcongr
     _=B_wide*κ^6*(q^(d₁+d₂)*q^(n-d₂-d₁))*roughDensity F y h/(y:ℝ)^2:=by ring
     _=B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2:=by rw [i0]
  have e5:=abs_sub_le (sliceSum n y slope h d₁ d₂)
   (∑ r∈R,∑ x∈OddGoldbach.vectors (n-d₂-d₁),
    let A:=A₀ r+r.2*x
    let C_val:=C₀ r+C (slope:F)*r.1*x
    if Squarefree (A*C_val)∧OddGoldbach.rough y (A*C_val) then
     (-1:ℝ)^(normalizedFactors A).card*(-1:ℝ)^(normalizedFactors C_val).card
    else 0) 0
  simp only [sub_zero] at e5
  linarith
 have gD:
   |∑ d₁∈D1,∑ d₂∈D2.filter (fun d₂=>Q d₁ d₂),
     f ((d₁:ℝ)/(n:ℝ))*g ((d₂:ℝ)/(n:ℝ))*sliceSum n y slope h d₁ d₂| ≤
    B_emp*κ^4*q^n*roughDensity F y h+
    ((n:ℝ)+1)^2*E_sq+
    ((n:ℝ)+1)^2*q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ)))+
    ((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)*((1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2)+
    ((n:ℝ)+1)*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ))+
    ((n:ℝ)+1)^2*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2):=by
  have g8:∀ d₁∈D1,∀ d₂∈D2.filter (fun d₂=>Q d₁ d₂),
    |f ((d₁:ℝ)/(n:ℝ))*g ((d₂:ℝ)/(n:ℝ))*sliceSum n y slope h d₁ d₂| ≤
    |sliceSum n y slope h d₁ d₂| :=fun d₁ a0 d₂ a1=>by
   rw [abs_mul,abs_mul]
   have h1: |f ((d₁:ℝ)/(n:ℝ))| * |g ((d₂:ℝ)/(n:ℝ))| ≤1:=
    (mul_le_mul (hf _ (Finset.mem_filter.mp a0).2)
     (hg _ (Finset.mem_filter.mp (Finset.mem_filter.mp a1).1).2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
   exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
  have e8:(D1.card:ℝ)≤(n:ℝ)+1:=by
   exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n+1))
  have e9:∀ d₁,((D2.filter (fun d₂=>Q d₁ d₂)).card:ℝ)≤(n:ℝ)+1:=fun d₁=>by
   exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_range (n+1))
  let aH:=(D1.sigma fun d₁=>D2.filter (fun d₂=>Q d₁ d₂))
  have i1:
    |∑ d₁∈D1,∑ d₂∈D2.filter (fun d₂=>Q d₁ d₂),
      f ((d₁:ℝ)/(n:ℝ))*g ((d₂:ℝ)/(n:ℝ))*sliceSum n y slope h d₁ d₂| ≤
    ∑ p∈aH, |sliceSum n y slope h p.1 p.2| :=by
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   refine (Finset.sum_le_sum fun d₁ a0=>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ a1=>g8 d₁ a0 d₂ a1)).trans_eq ?_
   rw [Finset.sum_sigma]
  have eB:∀ p∈aH,
    |sliceSum n y slope h p.1 p.2| ≤
     (if p.1=0∧p.2=0 then B_emp*κ^4*q^n*roughDensity F y h else 0)+
     E_sq+
     q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ)))+
     (if ¬ n≤(p.1-p.2)^2 then (1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2 else 0)+
     (if p.2=0 then B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ) else 0)+
     (B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2):=by
   intro p hp
   obtain ⟨b8,j5⟩:=Finset.mem_sigma.mp hp
   obtain ⟨jE,j6⟩:=Finset.mem_filter.mp j5
   have a2:p.2≤p.1:=hQ p.1 p.2 j6
   have dL:0≤B_emp*κ^4*q^n*roughDensity F y h:=by positivity
   have dM:0≤E_sq:=by positivity
   have dN:0≤q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by positivity
   have dO:0≤(1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2:=by
    have:=(positive_rate 0).le;positivity
   have dP:0≤B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ):=by positivity
   have dQ:0≤B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2:=by positivity
   by_cases fO:p.1=0∧p.2=0
   ·rw [fO.1,fO.2]
    have h1:=g2
    simp only [and_self,ite_true]
    split_ifs<;>linarith [h1,dL,dM,dN,dO,dP,dQ]
   ·by_cases b0:n≤(p.1-p.2)^2
    ·have h1:=dJ p.1 b8 p.2 jE a2 b0
     by_cases cF:p.2=0
     ·rw [ite_eq_left cF] at h1
      split_ifs<;>linarith [h1,dL,dM,dN,dO,dP,dQ]
     ·rw [ite_eq_right cF] at h1
      split_ifs<;>linarith [h1,dL,dM,dN,dO,dP,dQ]
    ·have h1:=cR p.1 b8 p.2 jE a2 b0 fO
     simp only [fO,b0,not_false_eq_true,ite_false,ite_true]
     split_ifs<;>linarith [h1,dL,dM,dN,dO,dP,dQ]
  refine i1.trans ((Finset.sum_le_sum eB).trans ?_)
  simp only [Finset.sum_add_distrib]
  have a4:(aH.card:ℝ)≤((n:ℝ)+1)^2:=by
   rw [Finset.card_sigma,Nat.cast_sum]
   calc
    ∑ d₁∈D1,((D2.filter (fun d₂=>Q d₁ d₂)).card:ℝ)
     ≤∑ lR∈D1,((n:ℝ)+1):=Finset.sum_le_sum fun d₁ _=>e9 d₁
    _=(D1.card:ℝ)*((n:ℝ)+1):=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤((n:ℝ)+1)*((n:ℝ)+1):=mul_le_mul_of_nonneg_right e8 (by positivity)
    _=((n:ℝ)+1)^2:=by ring
  have k8:(∑ p∈aH,if p.1=0∧p.2=0 then B_emp*κ^4*q^n*roughDensity F y h else 0)≤
    B_emp*κ^4*q^n*roughDensity F y h:=by
   rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   have g9:(aH.filter (fun p=>p.1=0∧p.2=0)).card≤1:=by
    refine Finset.card_le_one.mpr fun a ha b hb=>?_
    have hA:=(Finset.mem_filter.mp ha).2
    have hB:=(Finset.mem_filter.mp hb).2
    cases a;cases b;dsimp only at hA hB
    rw [hA.1,hA.2,hB.1,hB.2]
   exact (mul_le_mul_of_nonneg_right (by exact_mod_cast g9:((aH.filter _).card:ℝ)≤1) (by positivity)).trans_eq (one_mul _)
  have jF:(∑ p∈aH,if ¬ n≤(p.1-p.2)^2 then (1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2 else 0)≤
    ((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)*((1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2):=by
   rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   have dR:((aH.filter (fun p=>¬ n≤(p.1-p.2)^2)).card:ℝ)≤((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1):=by
    let cN:ℕ:=⌊Real.sqrt (n:ℝ)⌋₊
    have hC:(aH.filter (fun p=>¬ n≤(p.1-p.2)^2)).card≤
      (Finset.range (n+1)×ˢ Finset.range (cN+1)).card:=by
     refine Finset.card_le_card_of_injOn (fun p=>(p.1,p.1-p.2)) ?_ ?_
     ·intro p hp
      obtain ⟨fF,c0⟩:=Finset.mem_filter.mp hp
      obtain ⟨b8,_⟩:=Finset.mem_sigma.mp fF
      have i2:=(Finset.mem_filter.mp b8).1
      have hH:(p.1-p.2)^2<n:=by omega
      have hK:((p.1-p.2:ℕ):ℝ)<Real.sqrt (n:ℝ):=by
       rw [Real.lt_sqrt (Nat.cast_nonneg _)];exact_mod_cast hH
      have i3:p.1-p.2≤cN:=Nat.le_floor hK.le
      exact Finset.mem_product.mpr ⟨i2,Finset.mem_range.mpr (Nat.lt_succ_of_le i3)⟩
     ·intro p₁ hp₁ p₂ hp₂ heq
      have h1:p₁.2≤p₁.1:=hQ p₁.1 p₁.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2).2
      have h2:p₂.2≤p₂.1:=hQ p₂.1 p₂.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2).2
      have fC:p₁.1=p₂.1:=congrArg Prod.fst heq
      have l9:p₁.1-p₁.2=p₂.1-p₂.2:=congrArg Prod.snd heq
      have cF:p₁.2=p₂.2:=by omega
      exact Sigma.ext fC (heq_of_eq cF)
    have lS:(cN:ℝ)≤Real.sqrt (n:ℝ):=Nat.floor_le (Real.sqrt_nonneg _)
    calc
     ((aH.filter _).card:ℝ)
      ≤((Finset.range (n+1)×ˢ Finset.range (cN+1)).card:ℝ):=by exact_mod_cast hC
     _=((n:ℝ)+1)*((cN:ℝ)+1):=by rw [Finset.card_product,Finset.card_range,Finset.card_range];push_cast;ring
     _≤((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   exact mul_le_mul_of_nonneg_right dR (by have:=(positive_rate 0).le;positivity)
  have kE:(∑ p∈aH,if p.2=0 then B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ) else 0)≤
    ((n:ℝ)+1)*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)):=by
   rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   have fA:(aH.filter (fun p=>p.2=0)).card≤n+1:=by
    have hle:(aH.filter (fun p=>p.2=0)).card≤(Finset.range (n+1)).card:=by
     refine Finset.card_le_card_of_injOn (fun p=>p.1) ?_ ?_
     ·intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1).1
     ·intro p₁ hp₁ p₂ hp₂ heq
      have h1:=(Finset.mem_filter.mp hp₁).2
      have h2:=(Finset.mem_filter.mp hp₂).2
      cases p₁;cases p₂;dsimp only at h1 h2 heq;rw [heq,h1,h2]
    exact hle.trans_eq (Finset.card_range (n+1))
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast fA) (by positivity)
  have kF:(∑ _p∈aH,E_sq)≤((n:ℝ)+1)^2*E_sq:=by
   rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right a4 (by positivity)
  have kG:(∑ _p∈aH,q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))))≤
    ((n:ℝ)+1)^2*q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))):=by
   rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
   exact (mul_le_mul_of_nonneg_right a4 (by positivity)).trans_eq (by ring)
  have kH:(∑ _p∈aH,B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2)≤
    ((n:ℝ)+1)^2*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2):=by
   rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right a4 (by positivity)
  linarith
 let fac:ℝ:=(n:ℝ)^2/(q^n*singularSeries F h)
 have gE:0≤fac:=by positivity
 have cO:(n:ℝ)+1≤2*(n:ℝ):=by
  have:(1:ℝ)≤(n:ℝ):=by exact_mod_cast aN
  linarith
 have aV:fac*(q^n*roughDensity F y h)≤aA/κ^2:=by
  have h1:fac*(q^n*roughDensity F y h)=(n:ℝ)^2/singularSeries F h*roughDensity F y h:=by
   dsimp only [fac];field_simp [aQ.ne',bZ.ne']
  rw [h1]
  calc
   (n:ℝ)^2/singularSeries F h*roughDensity F y h
    ≤(n:ℝ)^2/singularSeries F h*(aA*singularSeries F h/((y:ℝ)+1)^2):=
     mul_le_mul_of_nonneg_left eX (by positivity)
   _=aA*((n:ℝ)/((y:ℝ)+1))^2:=by
     have j7:(y:ℝ)+1≠0:=by positivity
     field_simp [bZ.ne',j7]
   _≤aA*(1/κ)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f7 2) dG.le
   _=aA/κ^2:=by rw [div_pow,one_pow];ring
 have lA:fac*(B_emp*κ^4*q^n*roughDensity F y h)≤ε/8:=by
  have heq:fac*(B_emp*κ^4*q^n*roughDensity F y h)=
    B_emp*κ^4*(fac*(q^n*roughDensity F y h)):=by ring
  rw [heq]
  calc
   B_emp*κ^4*(fac*(q^n*roughDensity F y h))
    ≤B_emp*κ^4*(aA/κ^2):=mul_le_mul_of_nonneg_left aV (by positivity)
   _=B_emp*aA*κ^2:=by field_simp [aT.ne']
   _≤(B_emp*aA+1)*((ε/8)/(B_emp*aA+1)):=
     mul_le_mul (by linarith) fY (by positivity) (by positivity)
   _=ε/8:=mul_div_cancel₀ (ε/8) (by positivity)
 have lB:fac*(((n:ℝ)+1)^2*E_sq)≤ε/8:=by
  have hN:(n:ℝ)^2≤((n:ℝ)+1)^2:=pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
  calc
   fac*(((n:ℝ)+1)^2*E_sq)
    =(n:ℝ)^2*((n:ℝ)+1)^2*E_sq/(q^n*singularSeries F h):=by dsimp only [fac];ring
   _≤((n:ℝ)+1)^2*((n:ℝ)+1)^2*E_sq/(q^n*singularSeries F 1):=by
     gcongr
   _=((n:ℝ)+1)^4*E_sq/(q^n*singularSeries F 1):=by ring
   _≤ε/8:=iO
 have lC:fac*(((n:ℝ)+1)^2*q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))))≤ε/8:=by
  have hN:(n:ℝ)^2≤((n:ℝ)+1)^2:=pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
  calc
   fac*(((n:ℝ)+1)^2*q^n*q^(-(aB*(n:ℝ)^(1/10:ℝ))))
    =(n:ℝ)^2*((n:ℝ)+1)^2*q^(-(aB*(n:ℝ)^(1/10:ℝ)))/singularSeries F h:=by
     dsimp only [fac];field_simp [aQ.ne',bZ.ne']
   _≤((n:ℝ)+1)^4*q^(-(aB*(n:ℝ)^(1/10:ℝ)))/singularSeries F 1:=by
     rw [show ((n:ℝ)+1)^4=((n:ℝ)+1)^2*((n:ℝ)+1)^2 by ring]
     gcongr
   _≤ε/8:=(div_le_iff₀ cX).mpr f3
 have lD:fac*(((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)*
   ((1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2))≤ε/8:=by
  have j8:Real.sqrt (n:ℝ)+1≤2*Real.sqrt (n:ℝ):=by
   have:(1:ℝ)≤Real.sqrt (n:ℝ):=by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)];norm_num;exact_mod_cast aN
   linarith
  have gF:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr aJ
  have hO:16*aA*(1+rate 2 0)/(κ^4*(ε/8))≤Real.sqrt (n:ℝ):=by
   have hc:(16*aA*(1+rate 2 0)/(κ^4*(ε/8)))^2≤(aX:ℝ):=by
    have h1:=Nat.le_ceil ((16*aA*(1+rate 2 0)/(κ^4*(ε/8)))^2)
    have h2:(⌈(16*aA*(1+rate 2 0)/(κ^4*(ε/8)))^2⌉₊:ℝ)≤(aX:ℝ):=by
     dsimp only [aX];push_cast;linarith
    exact h1.trans h2
   have h2:(aX:ℝ)≤(n:ℝ):=by exact_mod_cast f5
   rw [Real.le_sqrt (by have:=(positive_rate 0).le;positivity) aJ.le]
   exact hc.trans h2
  have gG:((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)/(y:ℝ)^2≤16/(κ^2*Real.sqrt (n:ℝ)):=by
   have j9:((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)≤4*(n:ℝ)*Real.sqrt (n:ℝ):=by
    calc ((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)
     ≤(2*(n:ℝ))*(2*Real.sqrt (n:ℝ)):=mul_le_mul cO j8 (by positivity) (by positivity)
     _=4*(n:ℝ)*Real.sqrt (n:ℝ):=by ring
   have hsq:(n:ℝ)=Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ):=(Real.mul_self_sqrt aJ.le).symm
   calc
    ((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)/(y:ℝ)^2
     ≤4*(n:ℝ)*Real.sqrt (n:ℝ)/(y:ℝ)^2:=div_le_div_of_nonneg_right j9 (by positivity)
    _=4*((n:ℝ)/(y:ℝ))^2/Real.sqrt (n:ℝ):=by
      rw [div_pow,mul_div_assoc',div_div,div_eq_div_iff (by positivity) (by positivity)]
      have gH:4*(n:ℝ)*Real.sqrt (n:ℝ)*((y:ℝ)^2*Real.sqrt (n:ℝ))=
        4*(n:ℝ)*(Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ))*(y:ℝ)^2:=by ring
      rw [gH,Real.mul_self_sqrt aJ.le];ring
    _≤4*(2/κ)^2/Real.sqrt (n:ℝ):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cK 2) (by norm_num)) gF.le
    _=16/(κ^2*Real.sqrt (n:ℝ)):=by ring
  have heq:fac*(((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)*
    ((1+rate 2 0)*q^n*roughDensity F y h/(y:ℝ)^2))=
    (((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)/(y:ℝ)^2)*(1+rate 2 0)*
     (fac*(q^n*roughDensity F y h)):=by ring
  rw [heq]
  calc
   (((n:ℝ)+1)*(Real.sqrt (n:ℝ)+1)/(y:ℝ)^2)*(1+rate 2 0)*
     (fac*(q^n*roughDensity F y h))
    ≤(16/(κ^2*Real.sqrt (n:ℝ)))*(1+rate 2 0)*(aA/κ^2):=by
     have mA:=(positive_rate 0).le
     exact mul_le_mul (mul_le_mul_of_nonneg_right gG (by linarith)) aV (by positivity) (by positivity)
   _=16*aA*(1+rate 2 0)/(κ^4*Real.sqrt (n:ℝ)):=by ring
   _≤ε/8:=by
     rw [div_le_iff₀ (by positivity)]
     have h1:=(div_le_iff₀ (by positivity:(0:ℝ)<κ^4*(ε/8))).mp hO
     linarith
 have lE:fac*(((n:ℝ)+1)*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)))≤ε/8:=by
  have kA:((n:ℝ)+1)/(y:ℝ)≤4/κ:=by
   calc ((n:ℝ)+1)/(y:ℝ)≤(2*(n:ℝ))/(y:ℝ):=div_le_div_of_nonneg_right cO cJ.le
    _=2*((n:ℝ)/(y:ℝ)):=by ring
    _≤2*(2/κ):=mul_le_mul_of_nonneg_left cK (by norm_num)
    _=4/κ:=by ring
  have heq:fac*(((n:ℝ)+1)*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)))=
    B_wide*κ^6*(((n:ℝ)+1)/(y:ℝ))*(fac*(q^n*roughDensity F y h)):=by ring
  rw [heq]
  calc
   B_wide*κ^6*(((n:ℝ)+1)/(y:ℝ))*(fac*(q^n*roughDensity F y h))
    ≤B_wide*κ^6*(4/κ)*(aA/κ^2):=
     mul_le_mul (mul_le_mul_of_nonneg_left kA (by positivity)) aV (by positivity) (by positivity)
   _=(4*B_wide*aA)*(κ*κ^2):=by field_simp [aT.ne']
   _≤(16*B_wide*aA+1)*κ^2:=by
     have h1:κ*κ^2≤κ^2:=by nlinarith
     nlinarith [mul_nonneg (show 0≤4*B_wide*aA by positivity) (sq_nonneg κ),
      mul_nonneg (show 0≤12*B_wide*aA by positivity) (sq_nonneg κ)]
   _≤(16*B_wide*aA+1)*((ε/8)/(16*B_wide*aA+1)):=
     mul_le_mul_of_nonneg_left cY (by positivity)
   _=ε/8:=mul_div_cancel₀ (ε/8) (by positivity)
 have lF:fac*(((n:ℝ)+1)^2*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2))≤ε/8:=by
  have kB:((n:ℝ)+1)^2/(y:ℝ)^2≤16/κ^2:=by
   have h1:((n:ℝ)+1)/(y:ℝ)≤4/κ:=by
    calc ((n:ℝ)+1)/(y:ℝ)≤(2*(n:ℝ))/(y:ℝ):=div_le_div_of_nonneg_right cO cJ.le
     _=2*((n:ℝ)/(y:ℝ)):=by ring
     _≤2*(2/κ):=mul_le_mul_of_nonneg_left cK (by norm_num)
     _=4/κ:=by ring
   calc
    ((n:ℝ)+1)^2/(y:ℝ)^2=(((n:ℝ)+1)/(y:ℝ))^2:=(div_pow _ _ 2).symm
    _≤(4/κ)^2:=pow_le_pow_left₀ (by positivity) h1 2
    _=16/κ^2:=by ring
  have heq:fac*(((n:ℝ)+1)^2*(B_wide*κ^6*q^n*roughDensity F y h/(y:ℝ)^2))=
    B_wide*κ^6*(((n:ℝ)+1)^2/(y:ℝ)^2)*(fac*(q^n*roughDensity F y h)):=by ring
  rw [heq]
  calc
   B_wide*κ^6*(((n:ℝ)+1)^2/(y:ℝ)^2)*(fac*(q^n*roughDensity F y h))
    ≤B_wide*κ^6*(16/κ^2)*(aA/κ^2):=
     mul_le_mul (mul_le_mul_of_nonneg_left kB (by positivity)) aV (by positivity) (by positivity)
   _=(16*B_wide*aA)*κ^2:=by field_simp [aT.ne']
   _≤(16*B_wide*aA+1)*((ε/8)/(16*B_wide*aA+1)):=
     mul_le_mul (by linarith) cY (by positivity) (by positivity)
   _=ε/8:=mul_div_cancel₀ (ε/8) (by positivity)
 have hS:=mul_le_mul_of_nonneg_left gD gE
 change fac*_≤_
 linarith [hS,lA,lB,lC,lD,lE,lF]
end
end FwwFive


namespace Fww

noncomputable section

theorem bridge_sum_fin_eq {K : Type} [Field K] (n : ℕ) (a : Fin n → K) :
    (∑ i : Fin n, Polynomial.C (a i) * (Polynomial.X : K[X]) ^ i.val) =
      ((Polynomial.degreeLTEquiv K n).symm a).val := by
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  rfl

theorem bridge_mem_Mfin {K : Type} [Field K] [Fintype K] (n : ℕ) (Y : K[X]) :
    Y ∈ (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    ↔ Y ∈ DswCubicOT.M K n := by
  rw [DswCubicOT.mem_M_iff_sub_X_pow_mem_V, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    rw [add_sub_cancel_left, bridge_sum_fin_eq]
    exact ((Polynomial.degreeLTEquiv K n).symm a).property
  · intro hY
    refine ⟨Polynomial.degreeLTEquiv K n ⟨Y - Polynomial.X ^ n, hY⟩, Finset.mem_univ _, ?_⟩
    rw [bridge_sum_fin_eq, LinearEquiv.symm_apply_apply]
    simp

theorem bridge_mem_upto {K : Type} [Field K] [Fintype K] (y : ℕ) (P : K[X]) :
    P ∈ (Finset.range (y+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))
    ↔ P.Monic ∧ P.natDegree ≤ y := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hP⟩
    have h1 := (bridge_mem_Mfin k P).mp hP
    exact ⟨h1.1, h1.2 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  · rintro ⟨hm, hd⟩
    exact ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      (bridge_mem_Mfin _ P).mpr ⟨hm, rfl⟩⟩

theorem bridge_rough_iff {K : Type} [Field K] [Fintype K] (n y : ℕ) (X Y : K[X])
    (hX : X ∈ DswCubicOT.M K n) (hY : Y ∈ DswCubicOT.M K n) :
    (Squarefree (X*Y) ∧ ∀ P ∈ (Finset.range (y+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)),
        Irreducible P → ¬ P ∣ X*Y) ↔
    (X ∈ DswCubicOT.Rough K n y ∧ Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X*Y)) := by
  constructor
  · rintro ⟨hsq, hP⟩
    refine ⟨⟨hX, hsq.squarefree_of_dvd (dvd_mul_right _ _), ?_⟩,
      ⟨hY, hsq.squarefree_of_dvd (dvd_mul_left _ _), ?_⟩, hsq⟩
    · intro π hπ hdvd
      by_contra hle
      exact hP π ((bridge_mem_upto y π).mpr ⟨hπ.1, Nat.le_of_not_lt hle⟩) hπ.2
        (hdvd.trans (dvd_mul_right _ _))
    · intro π hπ hdvd
      by_contra hle
      exact hP π ((bridge_mem_upto y π).mpr ⟨hπ.1, Nat.le_of_not_lt hle⟩) hπ.2
        (hdvd.trans (dvd_mul_left _ _))
  · rintro ⟨hXr, hYr, hsq⟩
    refine ⟨hsq, fun P hP hirr hdvd => ?_⟩
    obtain ⟨hm, hd⟩ := (bridge_mem_upto y P).mp hP
    rcases hirr.prime.dvd_or_dvd hdvd with h1 | h1
    · have := hXr.2.2 P ⟨hm, hirr⟩ h1
      omega
    · have := hYr.2.2 P ⟨hm, hirr⟩ h1
      omega

theorem bridge_Z_split {K : Type} [Field K] [Fintype K] (n : ℕ) (hn : 1 ≤ n) (X : K[X])
    (hX : X ∈ DswCubicOT.M K n) (hXsq : Squarefree X) (s t : ℝ) (w : ℝ → ℝ) :
    (∑ D ∈ ((Finset.range (n+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))).filter
        (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
      w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card) =
    ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico s t),
      w ((d : ℝ) / (n : ℝ)) *
        (∑ D ∈ squarefreeMonicDivisors X,
          if D.natDegree = d then (-1 : ℝ) ^ (normalizedFactors (X / D)).card else 0) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hX0 : X ≠ 0 := hX.1.ne_zero
  have hcond : ∀ D : K[X], (s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n) ↔
      ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico s t := by
    intro D
    rw [Set.mem_Ico, le_div_iff₀ hnR, div_lt_iff₀ hnR]
  have hset : ((Finset.range (n+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))).filter
        (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n) =
      (squarefreeMonicDivisors X).filter
        (fun D => ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico s t) := by
    ext D
    rw [Finset.mem_filter, Finset.mem_filter, bridge_mem_upto, mem_squarefreeMonicDivisors hXsq,
      ← hcond]
    constructor
    · rintro ⟨⟨hm, -⟩, hd, hc⟩
      exact ⟨⟨hm, hd⟩, hc⟩
    · rintro ⟨⟨hm, hd⟩, hc⟩
      refine ⟨⟨hm, ?_⟩, hd, hc⟩
      have := Polynomial.natDegree_le_of_dvd hd hX0
      rw [hX.2] at this
      exact this
  rw [hset, Finset.sum_filter]
  have hstep :
      (∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico s t),
        w ((d : ℝ) / (n : ℝ)) *
          (∑ D ∈ squarefreeMonicDivisors X,
            if D.natDegree = d then (-1 : ℝ) ^ (normalizedFactors (X / D)).card else 0)) =
      ∑ D ∈ squarefreeMonicDivisors X,
        ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico s t),
          if D.natDegree = d then w ((d : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (X / D)).card
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hstep]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD_le : D.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd ((mem_squarefreeMonicDivisors hXsq).mp hD).2 hX0).trans_eq hX.2
  by_cases hS : ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico s t
  · rw [if_pos hS, Finset.sum_eq_single D.natDegree]
    · simp
    · intro d _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS⟩) hnot
  · rw [if_neg hS, Finset.sum_eq_zero]
    intro d hd
    have hne : D.natDegree ≠ d := fun heq => hS (heq ▸ (Finset.mem_filter.mp hd).2)
    rw [if_neg hne]

theorem bridge_S_eq {K : Type} [Field K] [Fintype K] (h : K[X]) :
    (∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (Fintype.card K : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1/x)⁻¹ else 1 - 1/(x-1)^2) = singularSeries K h := by
  unfold singularSeries singularLocalFactor
  refine tprod_congr fun π => ?_
  have hpn : (polyNorm K π.val : ℝ) = (Fintype.card K : ℝ) ^ π.val.natDegree := by
    unfold polyNorm
    rw [if_neg π.2.1.ne_zero]
    push_cast
    rfl
  simp only [hpn, one_div, inv_pow]

theorem fww_bridge {K : Type} [Field K] [Fintype K] (n : ℕ) (hn : 1 ≤ n)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (a : K) (ha : a ≠ 0) (h : K[X]) (hh0 : h ≠ 0)
    (hdeg : (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n)
    (u U v V : ℝ) (hUv : U ≤ v) (f g : ℝ → ℝ) :
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let upto := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let rough := fun y (X : Polynomial K) => Squarefree X ∧ ∀ P ∈ upto y, Irreducible P → ¬ P ∣ X
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := q ^ P.val.natDegree
      if P.val ∣ h then (1 - 1/x)⁻¹ else 1 - 1/(x-1)^2
    let Z := fun (n : ℕ) (s t : ℝ) (w : ℝ → ℝ) (X : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
        w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card
    let D := fun (f g : Polynomial K → ℝ) => ((n:ℝ)^2 / (q^n * S h)) *
        ∑ X ∈ M n, let Y := Polynomial.C a * X + h
                   if rough ⌊κ*n⌋₊ (X*Y) then f X * g Y else 0
    h ∈ admissibleShift K n (Units.mk0 a ha) ∧
    D (Z n v V f) (Z n u U g) =
      (n : ℝ) ^ 2 / ((Fintype.card K : ℝ) ^ n * singularSeries K h) *
        ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico v V),
          ∑ d₂ ∈ ((Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico u U)).filter (fun d₂ => d₂ ≤ d₁),
            f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) *
              sliceSum n (roughCutoff κ n) (Units.mk0 a ha) h d₁ d₂ := by
  intro q M upto rough S Z D
  have hsl : (((Units.mk0 a ha : Kˣ)) : K) = a := Units.val_mk0 ha
  have hadm : h ∈ admissibleShift K n (Units.mk0 a ha) := by
    refine ⟨hh0, ?_⟩
    rw [hsl]
    show _ ∈ Polynomial.degreeLT K n
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  refine ⟨hadm, ?_⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hy : roughCutoff κ n = ⌊κ * n⌋₊ := roughCutoff_eq_floor hκ1 (by omega)
  have hS : S h = singularSeries K h := bridge_S_eq h
  have haff : ∀ X : K[X], Polynomial.C a * X + h = DswCubicOT.affine K (Units.mk0 a ha) h X := by
    intro X
    unfold DswCubicOT.affine
    rw [hsl]
  -- the sum over the image Finset is the sum over the subtype `M K n`
  have hsub : ∀ G : K[X] → ℝ, (∑ X ∈ M n, G X) = ∑ A : DswCubicOT.M K n, G A.1 := by
    intro G
    exact Finset.sum_subtype _ (fun X => bridge_mem_Mfin n X) G
  -- pointwise expansion
  have hinner : ∀ A : DswCubicOT.M K n,
      (let Y := Polynomial.C a * A.1 + h
       if rough ⌊κ*n⌋₊ (A.1*Y) then Z n v V f A.1 * Z n u U g Y else 0) =
      ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico v V),
        ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico u U),
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) *
            (if A.1 ∈ DswCubicOT.Rough K n (roughCutoff κ n) ∧
                DswCubicOT.affine K (Units.mk0 a ha) h A.1 ∈ DswCubicOT.Rough K n (roughCutoff κ n) ∧
                Squarefree (A.1 * DswCubicOT.affine K (Units.mk0 a ha) h A.1) then
              (∑ D ∈ squarefreeMonicDivisors A.1,
                  if D.natDegree = d₁ then (-1 : ℝ) ^ (normalizedFactors (A.1 / D)).card else 0) *
              (∑ E ∈ squarefreeMonicDivisors (DswCubicOT.affine K (Units.mk0 a ha) h A.1),
                  if E.natDegree = d₂ then
                    (-1 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K (Units.mk0 a ha) h A.1 / E)).card
                  else 0)
            else 0) := by
    intro A
    simp only []
    rw [haff A.1, hy]
    have hYm : DswCubicOT.affine K (Units.mk0 a ha) h A.1 ∈ DswCubicOT.M K n :=
      (DswCubicOT.affine_mem_M_iff K hadm).mpr A.2
    have hiff := bridge_rough_iff n ⌊κ * n⌋₊ A.1 (DswCubicOT.affine K (Units.mk0 a ha) h A.1) A.2 hYm
    by_cases hr : A.1 ∈ DswCubicOT.Rough K n ⌊κ * n⌋₊ ∧
        DswCubicOT.affine K (Units.mk0 a ha) h A.1 ∈ DswCubicOT.Rough K n ⌊κ * n⌋₊ ∧
        Squarefree (A.1 * DswCubicOT.affine K (Units.mk0 a ha) h A.1)
    · have hr' : rough ⌊κ*n⌋₊ (A.1 * DswCubicOT.affine K (Units.mk0 a ha) h A.1) := hiff.mpr hr
      rw [if_pos hr']
      simp_rw [if_pos hr]
      have hXsq : Squarefree A.1 := hr.2.2.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (DswCubicOT.affine K (Units.mk0 a ha) h A.1) :=
        hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
      have e1 := bridge_Z_split n hn A.1 A.2 hXsq v V f
      have e2 := bridge_Z_split n hn _ hYm hYsq u U g
      simp only [Z, upto, M]
      rw [e1, e2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    · have hr' : ¬ rough ⌊κ*n⌋₊ (A.1 * DswCubicOT.affine K (Units.mk0 a ha) h A.1) :=
        fun h' => hr (hiff.mp h')
      rw [if_neg hr']
      simp_rw [if_neg hr, mul_zero, Finset.sum_const_zero]
  simp only [D]
  rw [hS, hsub]
  congr 1
  rw [Finset.sum_congr rfl (fun A _ => hinner A)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  have hfilt : ((Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico u U)).filter
      (fun d₂ => d₂ ≤ d₁) = (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico u U) := by
    apply Finset.filter_true_of_mem
    intro d₂ hd₂
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    have hlt : (d₂ : ℝ) / n < (d₁ : ℝ) / n := lt_of_lt_of_le h2.2 (hUv.trans h1.1)
    have : (d₂ : ℝ) < d₁ := by
      have := (div_lt_div_iff_of_pos_right hnR).mp hlt
      exact this
    exact_mod_cast this.le
  rw [hfilt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  unfold sliceSum
  rw [Finset.mul_sum]

end

end Fww


theorem Conjectures.Goldbach.DswStepFiveWeightedWedge : (
by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let upto := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let rough := fun y (X : Polynomial K) => Squarefree X ∧ ∀ P ∈ upto y, Irreducible P → ¬ P ∣ X
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := q ^ P.val.natDegree
      if P.val ∣ h then (1 - 1/x)⁻¹ else 1 - 1/(x-1)^2
    let Z := fun (n : ℕ) (s t : ℝ) (w : ℝ → ℝ) (X : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
        w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card
    ringChar K = 5 → ∀ u U v V : ℝ, 1/3 ≤ u → u < U → U ≤ v → v < V → V ≤ 19/40 →
    5*V-3*u < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
      let D := fun (f g : Polynomial K → ℝ) => ((n:ℝ)^2 / (q^n * S h)) *
        ∑ X ∈ M n, let Y := Polynomial.C a * X + h
                   if rough ⌊κ*n⌋₊ (X*Y) then f X * g Y else 0
      ∀ f g : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
        |D (Z n v V f) (Z n u U g)| ≤ ε
) := by
  classical
  intro K _ _ q M upto rough S Z hchar u U v V hu13 huU hUv hvV hV40 hwedge ε hε
  have : CharP K 5 := ringChar.of_eq hchar
  have hcard : 2 < Fintype.card K := FwwFive.five_two_lt_card K
  have hs : 0 < 1 - (5*V - 3*u) := by linarith
  have hsmall : 1 - (5*V - 3*u) < 1/3 := by linarith
  obtain ⟨V₀, hV₀lo, hV₀hi⟩ :=
    exists_rat_btwn (show V < V + (1 - (5*V - 3*u))/100 by linarith)
  obtain ⟨u₀, hu₀lo, hu₀hi⟩ :=
    exists_rat_btwn (show u - (1 - (5*V - 3*u))/100 < u by linarith)
  have hu₀pos : (0:ℝ) < (u₀ : ℝ) := by linarith
  have hV₀half : ((V₀ : ℚ) : ℝ) < 1/2 := by linarith
  have hA : (0:ℚ) < 1 - 5*V₀ + 3*u₀ := by
    have hAR : (0:ℝ) < 1 - 5*((V₀ : ℚ) : ℝ) + 3*((u₀ : ℚ) : ℝ) := by linarith
    exact_mod_cast hAR
  have hB : (0:ℚ) < 1 - 2*V₀ := by
    have hBR : (0:ℝ) < 1 - 2*((V₀ : ℚ) : ℝ) := by linarith
    exact_mod_cast hBR
  set δ : ℚ := min (1 - 5*V₀ + 3*u₀) (1 - 2*V₀) / 2 with hδdef
  have hδpos : 0 < δ := by
    have hmin := lt_min hA hB
    rw [hδdef]
    linarith
  have hMbox : ∀ x y : ℚ, u₀ ≤ x → x ≤ V₀ → u₀ ≤ y → y ≤ V₀ →
      0 ≤ x ∧ 0 ≤ y ∧ δ ≤ 1 - 5 * max x y + 3 * min x y ∧ δ ≤ 1 - x - y := by
    intro x y hx1 hx2 hy1 hy2
    have hmax : max x y ≤ V₀ := max_le hx2 hy2
    have hmin : u₀ ≤ min x y := le_min hx1 hy1
    have hu₀posQ : (0:ℚ) < u₀ := by exact_mod_cast hu₀pos
    have h1 : δ ≤ (1 - 5*V₀ + 3*u₀) / 2 := by
      have := min_le_left (1 - 5*V₀ + 3*u₀) (1 - 2*V₀)
      rw [hδdef]
      linarith
    have h2 : δ ≤ (1 - 2*V₀) / 2 := by
      have := min_le_right (1 - 5*V₀ + 3*u₀) (1 - 2*V₀)
      rw [hδdef]
      linarith
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hIbox : ∀ t ∈ Set.Ico v V, ((u₀ : ℚ) : ℝ) ≤ t ∧ t ≤ ((V₀ : ℚ) : ℝ) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJbox : ∀ t ∈ Set.Ico u U, ((u₀ : ℚ) : ℝ) ≤ t ∧ t ≤ ((V₀ : ℚ) : ℝ) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨κ₀, hκ₀pos, hvan⟩ :=
    FwwFive.five_half_empirical_vanish (F := K) u₀ V₀ u₀ V₀ δ (Set.Ico v V) (Set.Ico u U)
      (fun d₁ d₂ => d₂ ≤ d₁) (fun _ _ hd => hd) hδpos hIbox hJbox hMbox ε hε
  refine ⟨min κ₀ 1, lt_min hκ₀pos one_pos, ?_⟩
  intro κ hκ0 hκk
  have hκle : κ ≤ κ₀ := le_of_lt (lt_of_lt_of_le hκk (min_le_left _ _))
  have hκ1 : κ < 1 := lt_of_lt_of_le hκk (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hvan κ hκ0 hκle)
  refine ⟨max N₀ 1, ?_⟩
  intro n hn a ha h hh0 hdeg D f g hf hg
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hadm, heq⟩ :=
    Fww.fww_bridge (K := K) n hn1 κ hκ0 hκ1 a ha h hh0 hdeg u U v V hUv f g
  have hbound := hN₀ n hn0 (Units.mk0 a ha) h hadm f g
    (fun t _ => hf t) (fun t _ => hg t)
  have hSpos : 0 < singularSeries K h := singularSeries_pos K hcard hh0
  have hfac : 0 ≤ (n : ℝ) ^ 2 / ((Fintype.card K : ℝ) ^ n * singularSeries K h) := by
    have hq : (0:ℝ) < (Fintype.card K : ℝ) := by
      have hcpos : 0 < Fintype.card K := Fintype.card_pos
      exact_mod_cast hcpos
    positivity
  have hDeq : D (Z n v V f) (Z n u U g)
      = (n : ℝ) ^ 2 / ((Fintype.card K : ℝ) ^ n * singularSeries K h) *
        ∑ d₁ ∈ (Finset.range (n + 1)).filter
            (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico v V),
          ∑ d₂ ∈ ((Finset.range (n + 1)).filter
              (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico u U)).filter
              (fun d₂ => d₂ ≤ d₁),
            f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) *
              sliceSum n (roughCutoff κ n) (Units.mk0 a ha) h d₁ d₂ := heq
  rw [hDeq, abs_mul, abs_of_nonneg hfac]
  refine le_trans (le_of_eq ?_) hbound
  congr!
