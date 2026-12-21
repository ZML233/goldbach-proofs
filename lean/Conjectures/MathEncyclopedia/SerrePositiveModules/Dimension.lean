import Conjectures.MathEncyclopedia.SerrePositiveModules.Additivity
import Conjectures.MathEncyclopedia.SerrePositiveModules.Koszul

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H4.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre

section DimensionInequality
lemma dim_integral_injective {A B:Type*} [CommRing A] [CommRing B]
  [Algebra A B] [Algebra.IsIntegral A B] (q0:Injective (algebraMap A B)) :
  ringKrullDim B=ringKrullDim A:=by
 have q1:ringKrullDim B ≤ ringKrullDim A:=by
  rw [ringKrullDim,ringKrullDim,Order.krullDim,Order.krullDim]
  refine iSup_le fun c => ?_
  let c':LTSeries (PrimeSpectrum A) :=
   {
    length:=c.length
    toFun:=fun i=>PrimeSpectrum.comap (algebraMap A B) (c i)
    step:=fun i=>IsIntegral.under_lt_under (c.step i) }
  exact le_iSup (fun s:LTSeries (PrimeSpectrum A)=>(s.length:WithBot ℕ∞)) c'
 have q2:ringKrullDim A ≤ ringKrullDim B:=by
  rw [ringKrullDim,ringKrullDim,Order.krullDim,Order.krullDim]
  refine iSup_le fun c => ?_
  obtain ⟨Q₀,_,hQ₀_prime,hQ₀_over⟩ :=
   Ideal.exists_ideal_over_prime_of_isIntegral (c 0).asIdeal (⊥ : Ideal B)
    (by
     change (⊥ : Ideal B).comap (algebraMap A B) ≤ (c 0).asIdeal
     rw [← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp q0]
     exact bot_le)
  have : Q₀.IsPrime:=hQ₀_prime;have : Q₀.LiesOver (RelSeries.head c).asIdeal:=⟨hQ₀_over.symm⟩;obtain ⟨cB,hcB_len,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp (R:=A) (S:=B) c Q₀;rw [← hcB_len]
  exact le_iSup (fun s:LTSeries (PrimeSpectrum B)=>(s.length:WithBot ℕ∞)) cB
 exact le_antisymm q1 q2
lemma dim_drop_quot {A:Type*} [CommRing A] [IsDomain A]
  [IsLocalRing A] [IsNoetherianRing A] {I:Ideal A} (q4:I ≠ ⊥) (q3:I ≠ ⊤) :
  ringKrullDim (A⧸I) < ringKrullDim A:=by
 obtain ⟨r,hr⟩ :=
  ringKrullDim_quotient_eq_natCast
   I q3
 obtain ⟨n,hn⟩ :=
  ringKrullDim_quotient_eq_natCast
   (⊥ : Ideal A) bot_ne_top
 have q5:ringKrullDim A=(n:WithBot ℕ∞):=by
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A),hn]
 have hkd:Order.krullDim (PrimeSpectrum.zeroLocus (I:Set A))=(r:WithBot ℕ∞):=by
  rw [← ringKrullDim_quotient,hr]
 obtain ⟨c,hc⟩ :=
  exists_ltSeries_of_krullDim_eq_natCast
   hkd
 have q0:(⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum A) < (c 0).1:=by
  refine lt_of_le_of_ne bot_le fun heq=>q4 ?_
  have hle:I ≤ (c 0).1.asIdeal:=(c 0).2;rw [← heq] at hle;exact le_bot_iff.mp hle
 let c':LTSeries (PrimeSpectrum A) :=
  {
   length:=c.length+1
   toFun:=Fin.cons ⟨⊥,Ideal.isPrime_bot⟩ (fun i=>(c i).1)
   step:=fun i=>by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using q0
    · simpa using c.step j }
 have q2:(c'.length:WithBot ℕ∞) ≤ ringKrullDim A:=by
  rw [ringKrullDim,Order.krullDim]
  exact le_iSup (fun s:LTSeries (PrimeSpectrum A)=>(s.length:WithBot ℕ∞)) c'
 rw [hr,q5]
 have q6:c'.length=r+1:=by simp [c',hc]
 rw [q6,q5] at q2
 have hnat:r+1 ≤ n:=by exact_mod_cast q2
 have q1:r < n:=by omega
 exact_mod_cast q1
lemma exists_parameters :
  ∀ (r : ℕ) (D:Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D],
   ringKrullDim D=(r:WithBot ℕ∞) →
   ∃ us:Fin r→D,(∀ i,us i∈maximalIdeal D)∧(span (Set.range us)).radical=maximalIdeal D:=by
 intro r
 induction r with
 | zero =>
  intro D _ _ _ hdim
  refine ⟨Fin.elim0,fun i=>Fin.elim0 i,?_⟩
  rw [Set.range_eq_empty,Ideal.span_empty]
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal D).isPrime.radical];exact Ideal.radical_mono bot_le
  ·
   rw [Ideal.radical_eq_sInf,le_sInf_iff];intro P ⟨_,hP⟩;have hzero:Ring.KrullDimLE 0 D:=(Ring.krullDimLE_iff (n:=0) (R:=D)).mpr (by rw [hdim]);have q23:P.IsMaximal:=Ideal.isMaximal_iff_isPrime.mpr hP;rw [eq_maximalIdeal q23]
 | succ r ih =>
  intro D _ _ _ hdim;have q22:(minimalPrimes D).Finite:=Ideal.finite_minimalPrimes_of_isNoetherianRing D ⊥
  have q6 : ¬ ((maximalIdeal D:Set D) ⊆ ⋃ p∈minimalPrimes D,(p:Set D)):=by
   intro q19
   obtain ⟨p,hp_mem,hle⟩:=(Ideal.subset_union_prime_finite q22 ⊥ ⊥ fun q hq _ _=>hq.1.1).mp q19
   have q14:p=maximalIdeal D:=le_antisymm (le_maximalIdeal hp_mem.1.1.ne_top) hle
   have q15:ringKrullDim D ≤ 0:=by
    rw [ringKrullDim,Order.krullDim]
    refine iSup_le fun c => ?_
    by_cases hlen:c.length=0
    · simp [hlen]
    ·
     exfalso;have q13:(c 0).asIdeal < (c ⟨1,by omega⟩).asIdeal:=c.strictMono (by simp [Fin.lt_def]);obtain ⟨q,hq_min,hq_le⟩:=Ideal.exists_minimalPrimes_le (I := ⊥) (J:=(c 0).asIdeal) bot_le;have q3:q ≤ maximalIdeal D:=le_maximalIdeal hq_min.1.1.ne_top
     have q17:q=maximalIdeal D:=by
      have q18:q ≤ p:=q14.symm▸q3;have q7:p ≤ q:=hp_mem.2 ⟨hq_min.1.1,bot_le⟩ q18;exact q14▸le_antisymm q18 q7
     have q16:(c 0).asIdeal=maximalIdeal D:=le_antisymm (le_maximalIdeal (c 0).isPrime.ne_top) (q17▸hq_le);have q12:(c ⟨1,by omega⟩).asIdeal ≤ maximalIdeal D:=le_maximalIdeal (c ⟨1,by omega⟩).isPrime.ne_top;rw [q16] at q13;exact not_lt_of_ge q12 q13
   rw [hdim] at q15
   have : r+1 ≤ 0:=by exact_mod_cast q15
   omega
  obtain ⟨u0,hu0_mem,hu0_not⟩:=Set.not_subset.mp q6
  have q1:∀ p∈(annihilator D D).minimalPrimes,u0∉p:=by
   intro p hp hmem
   have q21:annihilator D D = ⊥ := by
    ext x;simp only [Module.mem_annihilator,Submodule.mem_bot]
    exact ⟨fun h=>by simpa using h 1,fun h y=>by simp [h]⟩
   rw [q21] at hp;exact hu0_not (Set.mem_biUnion hp hmem)
  have q10:span {u0} ≠ ⊤ :=
   ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top
    ((span_singleton_le_iff_mem _).mpr hu0_mem)
  have q4:ringKrullDim (D⧸span {u0})=(r:WithBot ℕ∞):=by
   have h1:=Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (R:=D) (M:=D) q1 hu0_mem
   have hsp:span {u0} = (u0•(⊤ : Ideal D)):=by
    ext x;simp only [mem_span_singleton,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and,smul_eq_mul,dvd_def]
    exact ⟨fun ⟨a,ha⟩=>⟨a,ha.symm⟩,fun ⟨a,ha⟩=>⟨a,ha.symm⟩⟩
   rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq D hsp).toRingEquiv];rw [Module.supportDim_self_eq_ringKrullDim,hdim] at h1;have q11:(u0•(⊤ : Ideal D)) ≠ ⊤ := hsp▸q10
   obtain ⟨m,hm⟩ :=
    ringKrullDim_quotient_eq_natCast
     (u0•(⊤ : Ideal D)) q11
   have hsd:supportDim D (QuotSMulTop u0 D)=ringKrullDim (D⧸(u0•(⊤ : Ideal D))):=Module.supportDim_quotient_eq_ringKrullDim (R:=D) (I:=u0•(⊤ : Ideal D));rw [hsd,hm] at h1;rw [hm]
   have hnat:m+1=r+1:=by exact_mod_cast h1
   have : m=r:=by omega
   exact_mod_cast this
  let D':=D⧸span {u0};have : Nontrivial D':=Ideal.Quotient.nontrivial_iff.mpr q10;have : IsLocalRing D':=local_quot (span {u0});obtain ⟨us',hus'_mem,hus'_rad⟩:=ih D' q4
  let q8:Fin r→D:=fun j=>(Ideal.Quotient.mk_surjective (us' j)).choose
  have q0:∀ j,Ideal.Quotient.mk (span {u0}) (q8 j)=us' j:=fun j=>(Ideal.Quotient.mk_surjective (us' j)).choose_spec
  have q2:(maximalIdeal D').comap (Ideal.Quotient.mk (span {u0}))=maximalIdeal D :=
   eq_maximalIdeal
    (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  let us:Fin (r+1)→D:=Fin.cons u0 q8
  refine ⟨us,?_,?_⟩
  ·
   intro i
   refine Fin.cases hu0_mem (fun j => ?_) i
   change q8 j∈maximalIdeal D;rw [← q2,mem_comap,q0 j];exact hus'_mem j
  ·
   refine le_antisymm ?_ ?_
   ·
    rw [← (maximalIdeal.isMaximal D).isPrime.radical]
    refine Ideal.radical_mono (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    refine Fin.cases hu0_mem (fun j => ?_) i
    change q8 j∈maximalIdeal D;rw [← q2,mem_comap,q0 j];exact hus'_mem j
   ·
    intro x hx
    have hx':Ideal.Quotient.mk (span {u0}) x∈maximalIdeal D':=by
     rw [← q2] at hx;exact hx
    rw [← hus'_rad] at hx';obtain ⟨k,hk⟩:=hx';rw [← map_pow] at hk
    have q5:span (Set.range us')=(span (Set.range us)).map (Ideal.Quotient.mk (span {u0})):=by
     rw [map_span]
     refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
     ·
      rintro _ ⟨j,rfl⟩;exact subset_span ⟨us j.succ,⟨j.succ,rfl⟩,q0 j⟩
     ·
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      ·
       change Ideal.Quotient.mk (span {u0}) u0∈span (Set.range us');have h0:Ideal.Quotient.mk (span {u0}) u0=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl);rw [h0];exact Ideal.zero_mem _
      ·
       change Ideal.Quotient.mk (span {u0}) (q8 j)∈span (Set.range us');rw [q0 j];exact subset_span ⟨j,rfl⟩
    rw [q5,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨y,hy_span,hy_eq⟩:=hk
    have q19:x ^ k - y∈span {u0}:=by
     rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy_eq,sub_self]
    have q9:span {u0} ≤ span (Set.range us):=(span_singleton_le_iff_mem _).mpr (subset_span ⟨0,rfl⟩)
    refine ⟨k,?_⟩
    have q20:=Ideal.add_mem _ hy_span (q9 q19);simpa using q20
lemma finite_of_primary {B D:Type*} [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
  [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
  [Algebra B D] (q22:∀ b∈maximalIdeal B,algebraMap B D b∈maximalIdeal D)
  (q17:Surjective ((residue D).comp (algebraMap B D)))
  (q20:((maximalIdeal B).map (algebraMap B D)).radical=maximalIdeal D) :
  Module.Finite B D:=by
 let I:Ideal D:=(maximalIdeal B).map (algebraMap B D)
 have q13:∃ N : ℕ,maximalIdeal D ^ N ≤ I:=by
  have hfg:(maximalIdeal D).FG:=IsNoetherian.noetherian _;have hle:maximalIdeal D ≤ I.radical:=q20.symm.le;exact Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
 obtain ⟨N,hN⟩:=q13
 have q3:∀ k : ℕ,∃ S:Finset D,
   ((maximalIdeal D ^ k:Ideal D).restrictScalars B) ≤ Submodule.span B (S:Set D)⊔((maximalIdeal D ^ (k+1) : Ideal D).restrictScalars B):=by
  intro k;obtain ⟨T,hT⟩:=IsNoetherian.noetherian (maximalIdeal D ^ k)
  refine ⟨T,?_⟩
  intro x hx;have hx':x∈Submodule.span D (T:Set D):=hT▸hx;rw [Submodule.mem_span_finset] at hx';obtain ⟨g,_,rfl⟩:=hx'
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨b,hb⟩:=q17 (residue D (g t))
  have q15:g t - algebraMap B D b∈maximalIdeal D:=by
   rw [← residue_eq_zero_iff,map_sub];change residue D (g t) - ((residue D).comp (algebraMap B D)) b=0;rw [hb,sub_self]
  have q8:g t•t=b•t+(g t - algebraMap B D b)*t:=by
   simp only [smul_eq_mul,Algebra.smul_def];ring
  rw [q8]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ b (Submodule.subset_span ht))
  ·
   refine Submodule.mem_sup_right ?_
   change (g t - algebraMap B D b)*t∈maximalIdeal D ^ (k+1);rw [pow_succ'];exact mul_mem_mul q15 (hT▸subset_span ht)
 have q2:∀ k : ℕ,∃ S:Finset D,
   (⊤ : Submodule B D) ≤ Submodule.span B (S:Set D)⊔((maximalIdeal D ^ k:Ideal D).restrictScalars B):=by
  intro k
  induction k with
  | zero =>
   refine ⟨∅,fun x _=>Submodule.mem_sup_right ?_⟩
   change x∈maximalIdeal D ^ 0;rw [pow_zero,Ideal.one_eq_top];exact Submodule.mem_top
  | succ k ih =>
   obtain ⟨S1,hS1⟩:=ih;obtain ⟨S2,hS2⟩:=q3 k
   classical
   refine ⟨S1 ∪ S2,fun x _ => ?_⟩
   obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (hS1 (Submodule.mem_top:x∈(⊤ : Submodule B D)));obtain ⟨b,hb,z,hz,hyz⟩:=Submodule.mem_sup.mp (hS2 hy)
   have q11:x=(a+b)+z:=by rw [← hxy,← hyz,add_assoc]
   rw [q11]
   refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right hz)
   exact Submodule.add_mem _
    (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
    (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb)
 obtain ⟨S,hS⟩:=q2 N
 have q9:∀ x:D,x∈Submodule.span B (S:Set D)⊔(I.restrictScalars B):=fun x=>by
  obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (hS (Submodule.mem_top:x∈(⊤ : Submodule B D)));rw [← hxy];exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right (hN hy))
 obtain ⟨G,hG⟩:=IsNoetherian.noetherian (maximalIdeal B)
 have q7:∀ k : ℕ,∀ x∈I ^ k,
   ∃ c:S→B,(∀ s,c s∈maximalIdeal B ^ k)∧x - ∑ s:S,c s•(s:D)∈I ^ (k+1):=by
  intro k
  induction k with
  | zero =>
   intro x _;obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (q9 x);rw [Submodule.mem_span_finset] at ha;obtain ⟨f,_,rfl⟩:=ha
   refine ⟨fun s=>f s.1,fun _=>by simp,?_⟩
   have q19 : ∑ s:S,f s.1•(s:D) = ∑ s∈S,f s•s:=Finset.sum_coe_sort S (fun s=>f s•s)
   rw [q19,← hxy,add_sub_cancel_left,pow_one];exact hy
  | succ k ih =>
   intro x hx;rw [pow_succ] at hx
   refine Submodule.mul_induction_on hx ?_ ?_
   ·
    intro a ha b hb
    have hb':b∈Submodule.span D (Set.range (fun g:G=>algebraMap B D (g:B))):=by
     have q16:I=span (Set.range (fun g:G=>algebraMap B D (g:B))):=by
      dsimp only [I];rw [← hG,map_span];congr 1;ext y;simp
     rw [q16] at hb;exact hb
    rw [Submodule.mem_span_range_iff_exists_fun] at hb';obtain ⟨u,hu⟩:=hb'
    have q12:∀ g:G,∃ c:S→B,(∀ s,c s∈maximalIdeal B ^ k)∧a*u g - ∑ s:S,c s•(s:D)∈I ^ (k+1):=fun g =>
     ih (a*u g) ((I ^ k).mul_mem_right (u g) ha)
    let c:S→B:=fun s => ∑ g:G,(q12 g).choose s*(g:B)
    refine ⟨c,?_,?_⟩
    ·
     intro s
     refine Ideal.sum_mem _ fun g _ => ?_
     rw [pow_succ];exact mul_mem_mul ((q12 g).choose_spec.1 s) (hG▸subset_span g.2)
    ·
     have hab:a*b = ∑ g:G,(a*u g)*algebraMap B D (g:B):=by
      rw [← hu,Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [smul_eq_mul,mul_assoc]
     have q10 : ∑ s:S,c s•(s:D) = ∑ g:G,(∑ s:S,(q12 g).choose s•(s:D))*algebraMap B D (g:B):=by
      simp only [c,Finset.sum_smul];rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Algebra.smul_def,map_mul];ring
     rw [hab,q10,← Finset.sum_sub_distrib]
     refine Ideal.sum_mem _ fun g _ => ?_
     rw [← sub_mul,pow_succ]
     exact mul_mem_mul ((q12 g).choose_spec.2)
      (mem_map_of_mem (algebraMap B D) (hG▸subset_span g.2))
   ·
    intro a b ⟨ca,hca_mem,hca_diff⟩ ⟨cb,hcb_mem,hcb_diff⟩
    refine ⟨fun s=>ca s+cb s,fun s=>Ideal.add_mem _ (hca_mem s) (hcb_mem s),?_⟩
    simp only [add_smul,Finset.sum_add_distrib]
    have q8:a+b - (∑ s:S,ca s•(s:D) + ∑ s:S,cb s•(s:D))=(a - ∑ s:S,ca s•(s:D))+(b - ∑ s:S,cb s•(s:D)):=by ring
    rw [q8];exact Ideal.add_mem _ hca_diff hcb_diff
 have q1:I ≤ maximalIdeal D:=map_le_iff_le_comap.mpr q22
 refine ⟨⟨S,?_⟩⟩
 rw [eq_top_iff];intro x _
 let step:(k : ℕ)→{ p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ k } →
   { p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ (k+1) }:=fun k prev =>
  let c:=(q7 k (x - ∑ s:S,prev.1 s•(s:D)) prev.2).choose
  ⟨fun s=>prev.1 s+c s,by
   have q15:=(q7 k (x - ∑ s:S,prev.1 s•(s:D)) prev.2).choose_spec.2;simp only [add_smul,Finset.sum_add_distrib]
   have q8:x - (∑ s:S,prev.1 s•(s:D) + ∑ s:S,c s•(s:D))=(x - ∑ s:S,prev.1 s•(s:D)) - ∑ s:S,c s•(s:D):=by ring
   rw [q8]
   exact q15⟩
 let seq:(k : ℕ)→{ p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ k }:=Nat.rec ⟨fun _=>0,by simp⟩ step
 have q0:∀ (k : ℕ) (s:S),(seq (k+1)).1 s - (seq k).1 s∈maximalIdeal B ^ k :=
  fun k s=>by
   change ((seq k).1 s+(q7 k _ (seq k).2).choose s) - (seq k).1 s∈maximalIdeal B ^ k;rw [add_sub_cancel_left];exact (q7 k _ (seq k).2).choose_spec.1 s
 have q6:∀ (s:S) {a b : ℕ},a ≤ b→(seq a).1 s ≡ (seq b).1 s [SMOD (maximalIdeal B ^ a•(⊤ : Submodule B B))]:=by
  intro s a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top]
  induction b,hab using Nat.le_induction with
  | base=>simp
  | succ b hab ih =>
   have h1:(seq a).1 s - (seq (b+1)).1 s=((seq a).1 s - (seq b).1 s) - ((seq (b+1)).1 s - (seq b).1 s):=by ring
   rw [h1];exact Ideal.sub_mem _ ih (pow_le_pow_right hab (q0 b s))
 let q21:S→B:=fun s =>
  (IsPrecomplete.prec' (I:=maximalIdeal B) (M:=B) (fun k=>(seq k).1 s) (q6 s)).choose
 have q14:∀ (s:S) (k : ℕ),(seq k).1 s - q21 s∈maximalIdeal B ^ k:=fun s k=>by
  have h:=(IsPrecomplete.prec' (I:=maximalIdeal B) (M:=B)
   (fun k=>(seq k).1 s) (q6 s)).choose_spec k
  rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h;exact h
 have q11:x = ∑ s:S,q21 s•(s:D):=by
  refine sub_eq_zero.mp ?_
  have q5:x - ∑ s:S,q21 s•(s:D) ∈
    ⨅ k : ℕ,(maximalIdeal D ^ k•(⊤ : Submodule D D)):=by
   rw [Submodule.mem_iInf];intro k;rw [smul_eq_mul,mul_top]
   refine pow_mono q1 k ?_
   have q8:x - ∑ s:S,q21 s•(s:D)=(x - ∑ s:S,(seq k).1 s•(s:D)) + ∑ s:S,((seq k).1 s - q21 s)•(s:D):=by
    simp only [sub_smul,Finset.sum_sub_distrib];ring
   rw [q8]
   refine Ideal.add_mem _ (seq k).2 (Ideal.sum_mem _ fun s _ => ?_)
   rw [Algebra.smul_def]
   refine (I ^ k).mul_mem_right (s:D) ?_
   have q4:(algebraMap B D) ((seq k).1 s - q21 s) ∈
     (maximalIdeal B ^ k).map (algebraMap B D) :=
    mem_map_of_mem (algebraMap B D) (q14 s k)
   rwa [Ideal.map_pow] at q4
  have q18:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=D) (M:=D)
   (maximalIdeal D) (maximalIdeal.isMaximal D).ne_top
  rw [q18] at q5;exact q5
 rw [q11]
 exact Submodule.sum_mem _ fun s _=>Submodule.smul_mem _ (q21 s) (Submodule.subset_span s.2)
lemma tensor_ne_zero_field (K:Type*) [Field K]
  (V W:Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Nontrivial V] [Nontrivial W] :
  Nontrivial (V ⊗[K] W):=by
 obtain ⟨u,hu⟩:=exists_ne (0:V);obtain ⟨v,hv⟩:=exists_ne (0:W);let bV:=Module.Basis.ofVectorSpace K V;let bW:=Module.Basis.ofVectorSpace K W
 have q0:∃ i,bV.repr u i≠0:=by
  by_contra h;push Not at h
  exact hu (bV.repr.injective (by ext i;simp [h i]))
 obtain ⟨i,hi⟩:=q0
 have q1:∃ j,bW.repr v j≠0:=by
  by_contra h;push Not at h
  exact hv (bW.repr.injective (by ext j;simp [h j]))
 obtain ⟨j,hj⟩:=q1
 let B:V ⊗[K] W →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y=>bV.coord i x*bW.coord j y)
   (fun _ _ _=>by simp [add_mul])
   (fun _ _ _=>by simp [mul_assoc])
   (fun _ _ _=>by simp [mul_add])
   (fun _ _ _=>by simp [mul_left_comm]))
 refine ⟨⟨u ⊗ₜ[K] v,0,fun h => ?_⟩⟩
 have hB:B (u ⊗ₜ[K] v)=B 0:=congrArg B h;simp only [B,TensorProduct.lift.tmul,LinearMap.mk₂_apply,map_zero,mul_eq_zero] at hB
 rcases hB with h1 | h2
 · exact hi h1
 · exact hj h2
lemma tensor_ne_zero_injective {B₁ D₁ K:Type*}
  [CommRing B₁] [IsDomain B₁] [CommRing D₁] [Field K]
  [Algebra B₁ D₁] [Algebra B₁ K]
  (hD:Injective (algebraMap B₁ D₁))
  (hK:Injective (algebraMap B₁ K)) :
  Nontrivial (K ⊗[B₁] D₁):=by
 let K₁ := FractionRing B₁
 let q1:K₁ →+* K:=IsLocalization.lift (M:=nonZeroDivisors B₁) (g:=algebraMap B₁ K)
  (fun y=>by
   have hy0:(y:B₁)≠0:=nonZeroDivisors.ne_zero y.2
   exact isUnit_iff_ne_zero.mpr fun h0=>hy0 (hK (by simpa using h0)))
 let _:Algebra K₁ K:=q1.toAlgebra
 have : IsScalarTower B₁ K₁ K:=IsScalarTower.of_algebraMap_eq fun b=>by
  change algebraMap B₁ K b=q1 (algebraMap B₁ K₁ b);exact (IsLocalization.lift_eq _ b).symm
 have q0:Injective ((Algebra.linearMap B₁ D₁).lTensor K₁):=Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap B₁ D₁) hD
 have hK₁D_nt:Nontrivial (K₁ ⊗[B₁] D₁):=by
  refine ⟨⟨1 ⊗ₜ[B₁] 1,0,fun h => ?_⟩⟩
  have h0:((Algebra.linearMap B₁ D₁).lTensor K₁) (1 ⊗ₜ[B₁] 1)=((Algebra.linearMap B₁ D₁).lTensor K₁) 0:=by
   simpa [LinearMap.lTensor_tmul] using h
  have h10:(1:K₁) ⊗ₜ[B₁] (1:B₁)=0:=q0 h0;let e:=TensorProduct.rid B₁ K₁;have h1:e (1 ⊗ₜ[B₁] 1)=e 0:=congrArg e h10;simp only [e,TensorProduct.rid_tmul,one_smul,map_zero] at h1;exact one_ne_zero h1
 let e:K ⊗[B₁] D₁ ≃ₗ[K₁] K ⊗[K₁] (K₁ ⊗[B₁] D₁):=(TensorProduct.AlgebraTensorModule.cancelBaseChange B₁ K₁ K₁ K D₁).symm;exact e.toEquiv.nontrivial_congr.mpr (tensor_ne_zero_field K₁ K (K₁ ⊗[B₁] D₁))
lemma complete_quotient {S:Type*} [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] (I:Ideal S)
  [IsLocalRing (S⧸I)] :
  IsAdicComplete (maximalIdeal (S⧸I)) (S⧸I):=by
 have q1:maximalIdeal (S⧸I)=(maximalIdeal S).map (Ideal.Quotient.mk I):=by
  have q4:(maximalIdeal (S⧸I)).comap (Ideal.Quotient.mk I)=maximalIdeal S:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);rw [← q4,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
 refine { haus' := ?_,prec' := ?_ }
 ·
  intro x hx
  have q6:x ∈ ⨅ k : ℕ,(maximalIdeal (S⧸I) ^ k•(⊤ : Submodule (S⧸I) (S⧸I))):=by
   rw [Submodule.mem_iInf];intro k;simpa [SModEq.zero] using hx k
  have q7:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=S⧸I) (M:=S⧸I)
   (maximalIdeal (S⧸I)) (maximalIdeal.isMaximal (S⧸I)).ne_top
  rw [q7] at q6;exact q6
 ·
  intro seq hseq
  have q5:∀ k : ℕ,∃ d:S,d∈maximalIdeal S ^ k∧Ideal.Quotient.mk I d=seq (k+1) - seq k:=fun k=>by
   have hk:=hseq (Nat.le_succ k);rw [SModEq.sub_mem,smul_eq_mul,mul_top,q1,← Ideal.map_pow,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨d,hd,hdeq⟩:=hk
   refine ⟨-d,(maximalIdeal S ^ k).neg_mem hd,?_⟩
   rw [map_neg,hdeq,neg_sub]
  let a0:S:=(Ideal.Quotient.mk_surjective (seq 0)).choose;have ha0:Ideal.Quotient.mk I a0=seq 0:=(Ideal.Quotient.mk_surjective (seq 0)).choose_spec
  let q3 : ℕ → S:=fun k=>a0 + ∑ j∈Finset.range k,(q5 j).choose
  have q0:∀ k : ℕ,Ideal.Quotient.mk I (q3 k)=seq k:=fun k=>by
   induction k with
   | zero=>simp [q3,ha0]
   | succ k ih =>
    dsimp only [q3] at ih ⊢;rw [Finset.sum_range_succ,← add_assoc,map_add,ih,(q5 k).choose_spec.2];ring
  have q2:∀ {a b : ℕ},a ≤ b→q3 a ≡ q3 b [SMOD (maximalIdeal S ^ a•(⊤ : Submodule S S))]:=by
   intro a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top]
   induction b,hab using Nat.le_induction with
   | base=>simp
   | succ b hab ih =>
    have h1:q3 a - q3 (b+1)=(q3 a - q3 b) - (q5 b).choose:=by
     dsimp only [q3];rw [Finset.sum_range_succ];ring
    rw [h1];exact Ideal.sub_mem _ ih (pow_le_pow_right hab (q5 b).choose_spec.1)
  obtain ⟨L,hL⟩:=IsPrecomplete.prec' (I:=maximalIdeal S) (M:=S) q3 q2
  refine ⟨Ideal.Quotient.mk I L,fun k => ?_⟩
  rw [SModEq.sub_mem,smul_eq_mul,mul_top,q1,← Ideal.map_pow,← q0 k,← map_sub];have hLk:=hL k;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hLk;exact mem_map_of_mem (Ideal.Quotient.mk I) hLk
set_option maxHeartbeats 800000 in
lemma dim_completed_tensor_lower {Λ : Type u} [CommRing Λ] [IsRegularLocalRing Λ] [IsDomain Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ]
  (n : ℕ) (P Q:Ideal (IterPS Λ n)) [P.IsPrime] [Q.IsPrime]
  (r' s' : ℕ)
  (u:Fin r'→IterPS Λ n) (q25:∀ i,u i∈maximalIdeal (IterPS Λ n))
  (v:Fin s'→IterPS Λ n) (q18:∀ j,v j∈maximalIdeal (IterPS Λ n))
  (q21:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range u)⊔P).radical=maximalIdeal (IterPS Λ n))
  (q24:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range v)⊔Q).radical=maximalIdeal (IterPS Λ n))
  (q12:∀ f:IterPS Λ r' →+* (IterPS Λ n⧸P),(∀ c,f (iterC Λ r' c)=Ideal.Quotient.mk P (iterC Λ n c))→(∀ i,f (iterX Λ i)=Ideal.Quotient.mk P (u i))→Injective f)
  (q14:∀ f:IterPS Λ s' →+* (IterPS Λ n⧸Q),(∀ c,f (iterC Λ s' c)=Ideal.Quotient.mk Q (iterC Λ n c))→(∀ j,f (iterX Λ j)=Ideal.Quotient.mk Q (v j))→Injective f) :
  let R:=IterPS Λ n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC Λ n) n;let i₂ : R →+* T:=iterC R n
  ringKrullDim Λ + (s':WithBot ℕ∞)+(r':WithBot ℕ∞) ≤
   ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
 intro R T i₁ i₂;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂
 have q4:I ≤ maximalIdeal T:=by
  refine sup_le ?_ ?_
  ·
   rw [map_le_iff_le_comap];intro x hx
   exact iterMap_mem_max (fun c hc=>iterC_mem_max n hc) n
    (le_maximalIdeal ‹P.IsPrime›.ne_top hx)
  ·
   rw [map_le_iff_le_comap];intro x hx;exact iterC_mem_max n (le_maximalIdeal ‹Q.IsPrime›.ne_top hx)
 have q3:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q4;let A:=T⧸I;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q3;have : IsLocalRing A:=local_quot I;have : IsLocalRing (R⧸P):=local_quot P;have : IsLocalRing (R⧸Q):=local_quot Q;have : IsAdicComplete (maximalIdeal A) A:=complete_quotient I;have : IsAdicComplete (maximalIdeal (R⧸P)) (R⧸P):=complete_quotient P
 have : IsAdicComplete (maximalIdeal (R⧸Q)) (R⧸Q):=complete_quotient Q;have q1:(maximalIdeal (R⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);have q2:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
 have q0:(maximalIdeal A).comap (Ideal.Quotient.mk I)=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);let B₁ := IterPS Λ r';let B₂ := IterPS Λ s';let B:=IterPS B₂ r'
 obtain ⟨f₁,hf₁_C,hf₁_var,hf₁_loc⟩ :=
  iter_eval (C := Λ) (R:=R⧸P)
   ((Ideal.Quotient.mk P).comp (iterC Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,← mem_comap,q1]
    exact iterC_mem_max n hc)
   r' (fun i=>Ideal.Quotient.mk P (u i))
   (fun i=>by rw [← mem_comap,q1];exact q25 i)
 obtain ⟨f₂,hf₂_C,hf₂_var,hf₂_loc⟩ :=
  iter_eval (C := Λ) (R:=R⧸Q)
   ((Ideal.Quotient.mk Q).comp (iterC Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,← mem_comap,q2]
    exact iterC_mem_max n hc)
   s' (fun j=>Ideal.Quotient.mk Q (v j))
   (fun j=>by rw [← mem_comap,q2];exact q18 j)
 have hf₁_inj:Injective f₁ := q12 f₁ hf₁_C hf₁_var;have hf₂_inj:Injective f₂ := q14 f₂ hf₂_C hf₂_var;let j₁ : B₁ →+* B:=iterMap (iterC Λ s') r';let j₂ : B₂ →+* B:=iterC B₂ r';have hj₁_inj:Injective j₁ := iterMap_inj (iterC_injective Λ s') r';have hj₂_inj:Injective j₂ := iterC_injective B₂ r'
 obtain ⟨β₂,hβ₂_C,hβ₂_var,hβ₂_loc⟩ :=
  iter_eval (C := Λ) (R:=A)
   (((Ideal.Quotient.mk I).comp i₂).comp (iterC Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,RingHom.comp_apply,← mem_comap,q0]
    exact iterC_mem_max n (iterC_mem_max n hc))
   s' (fun j=>Ideal.Quotient.mk I (i₂ (v j)))
   (fun j=>by
    rw [← mem_comap,q0]
    exact iterC_mem_max n (q18 j))
 obtain ⟨β,hβ_C,hβ_var,hβ_loc⟩ :=
  iter_eval (C:=B₂) (R:=A) β₂ hβ₂_loc
   r' (fun i=>Ideal.Quotient.mk I (i₁ (u i)))
   (fun i=>by
    rw [← mem_comap,q0]
    exact iterMap_mem_max (fun c hc=>iterC_mem_max n hc) n (q25 i))
 have hrad₁ : ((maximalIdeal B₁).map f₁).radical=maximalIdeal (R⧸P):=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal (R⧸P)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hf₁_loc)
  ·
   intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q1▸hx;rw [← q21] at hy;obtain ⟨k,hk⟩:=hy
   refine ⟨k,?_⟩
   rw [← map_pow]
   have q13:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range u)⊔P).map
     (Ideal.Quotient.mk P) ≤ (maximalIdeal B₁).map f₁ := by
    rw [Ideal.map_sup,Ideal.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    ·
     rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];have q35:Ideal.Quotient.mk P (iterC Λ n c)=f₁ (iterC Λ r' c):=(hf₁_C c).symm;rw [q35];exact mem_map_of_mem f₁ (iterC_mem_max r' hc)
    ·
     rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;rw [← hf₁_var i];exact mem_map_of_mem f₁ (iterX_mem_max i)
    ·
     rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hp];exact Ideal.zero_mem _
   exact q13 (mem_map_of_mem (Ideal.Quotient.mk P) hk)
 have hrad₂ : ((maximalIdeal B₂).map f₂).radical=maximalIdeal (R⧸Q):=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal (R⧸Q)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hf₂_loc)
  ·
   intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q2▸hx;rw [← q24] at hy;obtain ⟨k,hk⟩:=hy
   refine ⟨k,?_⟩
   rw [← map_pow]
   have q13:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range v)⊔Q).map
     (Ideal.Quotient.mk Q) ≤ (maximalIdeal B₂).map f₂ := by
    rw [Ideal.map_sup,Ideal.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    ·
     rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];have q35:Ideal.Quotient.mk Q (iterC Λ n c)=f₂ (iterC Λ s' c):=(hf₂_C c).symm;rw [q35];exact mem_map_of_mem f₂ (iterC_mem_max s' hc)
    ·
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;rw [← hf₂_var j];exact mem_map_of_mem f₂ (iterX_mem_max j)
    ·
     rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hq];exact Ideal.zero_mem _
   exact q13 (mem_map_of_mem (Ideal.Quotient.mk Q) hk)
 have q33:((maximalIdeal B).map β).radical=maximalIdeal A:=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal A).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hβ_loc)
  ·
   have q9:maximalIdeal A=(maximalIdeal T).map (Ideal.Quotient.mk I):=by
    rw [← q0,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
   rw [q9,iter_maximalIdeal n,Ideal.map_sup]
   refine sup_le ?_ ?_
   ·
    rw [Ideal.map_map,map_le_iff_le_comap];intro y hy;rw [← q24] at hy;obtain ⟨k,hk⟩:=hy
    refine ⟨k,?_⟩
    rw [RingHom.comp_apply,← map_pow,← map_pow]
    have q13:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range v)⊔Q).map
      ((Ideal.Quotient.mk I).comp i₂) ≤ (maximalIdeal B).map β := by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];change Ideal.Quotient.mk I (i₂ (iterC Λ n c))∈(maximalIdeal B).map β
      have q31:Ideal.Quotient.mk I (i₂ (iterC Λ n c)) = β (j₂ (iterC Λ s' c)):=by
       rw [hβ_C,hβ₂_C];rfl
      rw [q31];exact mem_map_of_mem β (iterC_mem_max r' (iterC_mem_max s' hc))
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;change Ideal.Quotient.mk I (i₂ (v j))∈(maximalIdeal B).map β;rw [← hβ₂_var j,← hβ_C];exact mem_map_of_mem β (iterC_mem_max r' (iterX_mem_max j))
     ·
      rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.comp_apply];have hqI:i₂ q∈I:=mem_sup_right (mem_map_of_mem i₂ hq);rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqI];exact Ideal.zero_mem _
    exact q13 (mem_map_of_mem ((Ideal.Quotient.mk I).comp i₂) hk)
   ·
    rw [map_span,span_le];rintro _ ⟨_,⟨k,rfl⟩,rfl⟩;have q16:iterX R k=i₁ (iterX Λ k):=(iterMap_X (iterC Λ n) k).symm;rw [q16];have hy:iterX Λ k∈maximalIdeal R:=iterX_mem_max k;rw [← q21] at hy;obtain ⟨m,hm⟩:=hy
    refine ⟨m,?_⟩
    rw [← map_pow,← map_pow]
    have q13:((maximalIdeal Λ).map (iterC Λ n)⊔span (Set.range u)⊔P).map
      ((Ideal.Quotient.mk I).comp i₁) ≤ (maximalIdeal B).map β := by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,RingHom.comp_apply];have h12:i₁ (iterC Λ n c)=i₂ (iterC Λ n c):=iterMap_C (iterC Λ n) n c;rw [h12]
      have q31:Ideal.Quotient.mk I (i₂ (iterC Λ n c)) = β (j₂ (iterC Λ s' c)):=by
       rw [hβ_C,hβ₂_C];rfl
      rw [q31];exact mem_map_of_mem β (iterC_mem_max r' (iterC_mem_max s' hc))
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;change Ideal.Quotient.mk I (i₁ (u i))∈(maximalIdeal B).map β;rw [← hβ_var i];exact mem_map_of_mem β (iterX_mem_max i)
     ·
      rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,RingHom.comp_apply];have hpI:i₁ p∈I:=mem_sup_left (mem_map_of_mem i₁ hp);rw [Ideal.Quotient.eq_zero_iff_mem.mpr hpI];exact Ideal.zero_mem _
    exact q13 (mem_map_of_mem ((Ideal.Quotient.mk I).comp i₁) hm)
 letI : Algebra B₁ (R⧸P):=f₁.toAlgebra
 letI : Algebra B₂ (R⧸Q):=f₂.toAlgebra
 letI : Algebra B₁ B:=j₁.toAlgebra
 letI : Algebra B₂ B:=j₂.toAlgebra
 letI : Algebra B A := β.toAlgebra
 have q29:Surjective ((residue (R⧸P)).comp f₁):=by
  intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=iter_residue_surj n (residue R x)
  refine ⟨iterC Λ r' c,?_⟩
  rw [RingHom.comp_apply,hf₁_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,RingHom.comp_apply,← map_sub,← mem_comap,q1,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (iterC Λ n)) c=0;rw [hc,sub_self]
 have q32:Surjective ((residue (R⧸Q)).comp f₂):=by
  intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=iter_residue_surj n (residue R x)
  refine ⟨iterC Λ s' c,?_⟩
  rw [RingHom.comp_apply,hf₂_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,RingHom.comp_apply,← map_sub,← mem_comap,q2,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (iterC Λ n)) c=0;rw [hc,sub_self]
 have q30:Surjective ((residue A).comp β):=by
  intro y;obtain ⟨a,rfl⟩:=residue_surjective y;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨x,hx⟩:=iter_residue_surj n (residue T t);obtain ⟨c,hc⟩:=iter_residue_surj n (residue R x)
  refine ⟨j₂ (iterC Λ s' c),?_⟩
  rw [RingHom.comp_apply,hβ_C,hβ₂_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff];change Ideal.Quotient.mk I t - Ideal.Quotient.mk I (i₂ (iterC Λ n c))∈maximalIdeal A;rw [← map_sub,← mem_comap,q0]
  have ht1:t - i₂ x∈maximalIdeal T:=by
   rw [← residue_eq_zero_iff,map_sub];change residue T t - ((residue T).comp (iterC R n)) x=0;rw [hx,sub_self]
  have ht2:x - iterC Λ n c∈maximalIdeal R:=by
   rw [← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (iterC Λ n)) c=0;rw [hc,sub_self]
  have q19:t - i₂ (iterC Λ n c)=(t - i₂ x)+i₂ (x - iterC Λ n c):=by
   rw [map_sub];ring
  rw [q19];exact (maximalIdeal T).add_mem ht1 (iterC_mem_max n ht2)
 have : Module.Finite B₁ (R⧸P):=finite_of_primary hf₁_loc q29 hrad₁;have : Module.Finite B₂ (R⧸Q):=finite_of_primary hf₂_loc q32 hrad₂;have : Module.Finite B A:=finite_of_primary hβ_loc q30 q33;let A₁ := B ⊗[B₁] (R⧸P);let A₂ := B ⊗[B₂] (R⧸Q)
 letI : Algebra B A₁ := Algebra.TensorProduct.leftAlgebra
 letI : Algebra B A₂ := Algebra.TensorProduct.leftAlgebra
 let M:=A₁ ⊗[B] A₂
 letI : CommRing M:=inferInstanceAs (CommRing (A₁ ⊗[B] A₂))
 letI : Algebra B M:=inferInstanceAs (Algebra B (A₁ ⊗[B] A₂))
 have : Module.Finite B A₁ := inferInstance;have : Module.Finite B A₂ := inferInstance;have : Module.Finite B M:=inferInstance
 have hβ_inj:Injective β := by
  rw [injective_iff_map_eq_zero];intro b hb
  have q7:(algebraMap B M) b ∈ ⨅ t : ℕ,(maximalIdeal B ^ t•(⊤ : Submodule B M)):=by
   rw [Submodule.mem_iInf];intro t;let Jt:Ideal M:=(maximalIdeal B ^ t).map (algebraMap B M);let Mt:=M⧸Jt;let q41:M →+* Mt:=Ideal.Quotient.mk Jt;let toA₁ : (R⧸P) →+* A₁ := Algebra.TensorProduct.includeRight.toRingHom;let toA₂ : (R⧸Q) →+* A₂ := Algebra.TensorProduct.includeRight.toRingHom;let q39:A₁ →+* M:=Algebra.TensorProduct.includeLeftRingHom
   let q34:A₂ →+* M:=Algebra.TensorProduct.includeRight.toRingHom;let φ₁ : R →+* Mt:=q41.comp (q39.comp (toA₁.comp (Ideal.Quotient.mk P)));let φ₂ : R →+* Mt:=q41.comp (q34.comp (toA₂.comp (Ideal.Quotient.mk Q)))
   have q10:∀ z∈maximalIdeal B,(q41 (algebraMap B M z)) ^ t=0:=fun z hz=>by
    rw [← map_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem];exact mem_map_of_mem (algebraMap B M) (Ideal.pow_mem_pow hz t)
   have q8:∀ z:B₁,toA₁ (f₁ z)=algebraMap B A₁ (j₁ z):=fun z=>by
    change (1:B) ⊗ₜ[B₁] (f₁ z)=(j₁ z) ⊗ₜ[B₁] (1:R⧸P)
    have hz1:f₁ z=z•(1:R⧸P):=by rw [Algebra.smul_def,mul_one];rfl
    have hz2:j₁ z=z•(1:B):=by rw [Algebra.smul_def,mul_one];rfl
    rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have q11:∀ z:B₂,toA₂ (f₂ z)=algebraMap B A₂ (j₂ z):=fun z=>by
    change (1:B) ⊗ₜ[B₂] (f₂ z)=(j₂ z) ⊗ₜ[B₂] (1:R⧸Q)
    have hz1:f₂ z=z•(1:R⧸Q):=by rw [Algebra.smul_def,mul_one];rfl
    have hz2:j₂ z=z•(1:B):=by rw [Algebra.smul_def,mul_one];rfl
    rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have q6:∀ z:B,q39 (algebraMap B A₁ z)=q34 (algebraMap B A₂ z):=fun z=>by
    change (algebraMap B A₁ z) ⊗ₜ[B] (1:A₂)=(1:A₁) ⊗ₜ[B] (algebraMap B A₂ z);have hz1:algebraMap B A₁ z=z•(1:A₁):=Algebra.algebraMap_eq_smul_one z;have hz2:algebraMap B A₂ z=z•(1:A₂):=Algebra.algebraMap_eq_smul_one z;rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have hφ₁_nilp:∀ x∈maximalIdeal R,∃ k : ℕ,φ₁ x ^ k=0:=fun x hx=>by
    have hx':Ideal.Quotient.mk P x∈((maximalIdeal B₁).map f₁).radical:=by
     rw [hrad₁,← mem_comap,q1];exact hx
    obtain ⟨k,hk⟩:=hx'
    refine ⟨k*t,?_⟩
    rw [pow_mul,← map_pow];have q5:(Ideal.Quotient.mk P x) ^ k∈(maximalIdeal B₁).map f₁ := hk
    have hJt:toA₁ ((Ideal.Quotient.mk P x) ^ k)∈(maximalIdeal B).map (algebraMap B A₁):=by
     have hle:((maximalIdeal B₁).map f₁).map toA₁ ≤ (maximalIdeal B).map (algebraMap B A₁):=by
      rw [Ideal.map_map,map_le_iff_le_comap];intro z hz;rw [mem_comap,RingHom.comp_apply,q8 z]
      exact mem_map_of_mem (algebraMap B A₁)
       (iterMap_mem_max (fun c hc=>iterC_mem_max s' hc) r' hz)
     exact hle (mem_map_of_mem toA₁ q5)
    have q17:q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k)) ∈
      (maximalIdeal B).map (algebraMap B M):=by
     have hle:((maximalIdeal B).map (algebraMap B A₁)).map q39 ≤ (maximalIdeal B).map (algebraMap B M):=by
      rw [Ideal.map_map];exact le_of_eq rfl
     exact hle (mem_map_of_mem q39 hJt)
    have q37:(q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k))) ^ t∈Jt:=by
     have h1:(q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k))) ^ t ∈
       ((maximalIdeal B).map (algebraMap B M)) ^ t:=Ideal.pow_mem_pow q17 t
     rwa [← Ideal.map_pow] at h1
    change (q41 (q39 (toA₁ (Ideal.Quotient.mk P (x ^ k))))) ^ t=0;rw [map_pow (Ideal.Quotient.mk P),← map_pow q41];exact Ideal.Quotient.eq_zero_iff_mem.mpr q37
   obtain ⟨Ψ,hΨ_C,hΨ_var⟩:=iter_eval_nil φ₂ n
    (fun k => φ₁ (iterX Λ k))
    (fun k=>hφ₁_nilp (iterX Λ k) (iterX_mem_max k))
   have hφ12_C:∀ c : Λ,φ₁ (iterC Λ n c) = φ₂ (iterC Λ n c):=fun c=>by
    have h1:toA₁ (Ideal.Quotient.mk P (iterC Λ n c))=algebraMap B A₁ (j₁ (iterC Λ r' c)):=by
     have hc:Ideal.Quotient.mk P (iterC Λ n c)=f₁ (iterC Λ r' c):=(hf₁_C c).symm;rw [hc,q8]
    have h2:toA₂ (Ideal.Quotient.mk Q (iterC Λ n c))=algebraMap B A₂ (j₂ (iterC Λ s' c)):=by
     have hc:Ideal.Quotient.mk Q (iterC Λ n c)=f₂ (iterC Λ s' c):=(hf₂_C c).symm;rw [hc,q11]
    have q42:j₁ (iterC Λ r' c)=j₂ (iterC Λ s' c):=iterMap_C (iterC Λ s') r' c;dsimp only [φ₁,φ₂];simp only [RingHom.comp_apply,h1,h2,q42];rw [q6]
   have hΨ_i₁ : Ψ.comp i₁ = φ₁ := by
    refine iter_ext_nil (Ψ.comp i₁) φ₁ ?_ ?_ ?_
    ·
     intro c;rw [RingHom.comp_apply,iterMap_C (iterC Λ n) n c];change Ψ (iterC R n (iterC Λ n c)) = φ₁ (iterC Λ n c);rw [hΨ_C,hφ12_C]
    ·
     intro k;rw [RingHom.comp_apply,iterMap_X (iterC Λ n) k];exact hΨ_var k
    ·
     intro k;rw [RingHom.comp_apply,iterMap_X (iterC Λ n) k,hΨ_var k];exact hφ₁_nilp (iterX Λ k) (iterX_mem_max k)
   have q28:I ≤ RingHom.ker Ψ := by
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,RingHom.mem_ker];change (Ψ.comp i₁) p=0;rw [hΨ_i₁];dsimp only [φ₁];simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    ·
     rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.mem_ker];change Ψ (iterC R n q)=0;rw [hΨ_C];dsimp only [φ₂];simp [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
   let barΨ : A →+* Mt:=Ideal.Quotient.lift I Ψ q28
   have hbarΨ_mk:∀ x:T,barΨ (Ideal.Quotient.mk I x) = Ψ x:=fun x =>
    Ideal.Quotient.lift_mk I Ψ q28
   have hbarΨ_β : barΨ.comp β = q41.comp (algebraMap B M):=by
    have q20:(barΨ.comp β).comp j₂ = (q41.comp (algebraMap B M)).comp j₂ := by
     refine iter_ext_nil _ _ ?_ ?_ ?_
     ·
      intro c;dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_C];change barΨ (Ideal.Quotient.mk I (i₂ (iterC Λ n c)))=q41 (algebraMap B M (j₂ (iterC Λ s' c)));rw [hbarΨ_mk];change Ψ (iterC R n (iterC Λ n c))=_;rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
      have h2:toA₂ (Ideal.Quotient.mk Q (iterC Λ n c))=algebraMap B A₂ (j₂ (iterC Λ s' c)):=by
       have hc:Ideal.Quotient.mk Q (iterC Λ n c)=f₂ (iterC Λ s' c):=(hf₂_C c).symm;rw [hc,q11]
      rw [h2,← q6];rfl
     ·
      intro j;dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_var];change barΨ (Ideal.Quotient.mk I (i₂ (v j)))=q41 (algebraMap B M (j₂ (iterX Λ j)));rw [hbarΨ_mk];change Ψ (iterC R n (v j))=q41 (algebraMap B M (j₂ (iterX Λ j)));rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
      have h2:toA₂ (Ideal.Quotient.mk Q (v j))=algebraMap B A₂ (j₂ (iterX Λ j)):=by
       rw [← hf₂_var j,q11]
      rw [h2,← q6];rfl
     ·
      intro j
      refine ⟨t,?_⟩
      have q40:((barΨ.comp β).comp j₂) (iterX Λ j)=q41 (algebraMap B M (j₂ (iterX Λ j))):=by
       dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_var];change barΨ (Ideal.Quotient.mk I (i₂ (v j)))=q41 (algebraMap B M (j₂ (iterX Λ j)));rw [hbarΨ_mk];change Ψ (iterC R n (v j))=q41 (algebraMap B M (j₂ (iterX Λ j)));rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
       have h2:toA₂ (Ideal.Quotient.mk Q (v j))=algebraMap B A₂ (j₂ (iterX Λ j)):=by
        rw [← hf₂_var j,q11]
       rw [h2,← q6];rfl
      rw [q40];exact q10 _ (iterC_mem_max r' (iterX_mem_max j))
    refine iter_ext_nil (barΨ.comp β) (q41.comp (algebraMap B M))
     (fun c=>RingHom.congr_fun q20 c) ?_ ?_
    ·
     intro i;simp only [RingHom.comp_apply,hβ_var];change barΨ (Ideal.Quotient.mk I (i₁ (u i)))=q41 (algebraMap B M (iterX B₂ i));rw [hbarΨ_mk];change (Ψ.comp i₁) (u i)=q41 (algebraMap B M (iterX B₂ i));rw [hΨ_i₁];dsimp only [φ₁];simp only [RingHom.comp_apply]
     have h1:toA₁ (Ideal.Quotient.mk P (u i))=algebraMap B A₁ (iterX B₂ i):=by
      rw [← hf₁_var i,← iterMap_X (iterC Λ s') i];exact q8 (iterX Λ i)
     rw [h1];rfl
    ·
     intro i
     refine ⟨t,?_⟩
     have q40:(barΨ.comp β) (iterX B₂ i)=q41 (algebraMap B M (iterX B₂ i)):=by
      simp only [RingHom.comp_apply,hβ_var];change barΨ (Ideal.Quotient.mk I (i₁ (u i)))=q41 (algebraMap B M (iterX B₂ i));rw [hbarΨ_mk];change (Ψ.comp i₁) (u i)=q41 (algebraMap B M (iterX B₂ i));rw [hΨ_i₁];dsimp only [φ₁];simp only [RingHom.comp_apply]
      have h1:toA₁ (Ideal.Quotient.mk P (u i))=algebraMap B A₁ (iterX B₂ i):=by
       rw [← hf₁_var i,← iterMap_X (iterC Λ s') i];exact q8 (iterX Λ i)
      rw [h1];rfl
     rw [q40];exact q10 _ (iterX_mem_max i)
   have h0:q41 (algebraMap B M b)=0:=by
    have:=RingHom.congr_fun hbarΨ_β b;simp only [RingHom.comp_apply,hb,map_zero] at this;exact this.symm
   rw [Ideal.Quotient.eq_zero_iff_mem] at h0
   have q22:(Jt:Set M)⊆(((maximalIdeal B ^ t•(⊤ : Submodule B M)) : Submodule B M) : Set M):=by
    intro m hm
    have hle:(Jt.restrictScalars B) ≤ maximalIdeal B ^ t•(⊤ : Submodule B M):=by
     intro x hx;have hx':x∈span (algebraMap B M '' ((maximalIdeal B ^ t:Ideal B) : Set B)):=hx
     refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _=>Submodule.add_mem _)
      (fun r y _ hy => ?_) hx'
     ·
      rintro _ ⟨a,ha,rfl⟩
      have : algebraMap B M a=a•(1:M):=by rw [Algebra.smul_def,mul_one]
      rw [this];exact Submodule.smul_mem_smul ha Submodule.mem_top
     ·
      refine Submodule.smul_induction_on hy ?_ ?_
      ·
       intro a ha z _
       have : r•(a•z)=a•(r*z):=by
        simp only [smul_eq_mul,Algebra.smul_def];ring
       rw [this];exact Submodule.smul_mem_smul ha Submodule.mem_top
      ·
       intro u v hu hv;rw [smul_add];exact Submodule.add_mem _ hu hv
    exact hle hm
   exact q22 h0
  have q38:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=B) (M:=M)
   (maximalIdeal B) (maximalIdeal.isMaximal B).ne_top
  rw [q38] at q7;have hbM:algebraMap B M b=0:=q7;let K:=FractionRing B;have q27:Injective (algebraMap B K):=IsFractionRing.injective B K
  have hKA₁_nt:Nontrivial (K ⊗[B] A₁):=by
   let e1:K ⊗[B] A₁ ≃ₗ[K] K ⊗[B₁] (R⧸P):=TensorProduct.AlgebraTensorModule.cancelBaseChange B₁ B K K (R⧸P)
   refine e1.toEquiv.nontrivial_congr.mpr ?_
   exact tensor_ne_zero_injective hf₁_inj (q27.comp hj₁_inj)
  have hKA₂_nt:Nontrivial (K ⊗[B] A₂):=by
   let e2:K ⊗[B] A₂ ≃ₗ[K] K ⊗[B₂] (R⧸Q):=TensorProduct.AlgebraTensorModule.cancelBaseChange B₂ B K K (R⧸Q)
   refine e2.toEquiv.nontrivial_congr.mpr ?_
   exact tensor_ne_zero_injective hf₂_inj (q27.comp hj₂_inj)
  have q26:Nontrivial (K ⊗[B] M):=by
   let eM:K ⊗[B] M ≃ₗ[K] (K ⊗[B] A₁) ⊗[K] (K ⊗[B] A₂):=TensorProduct.AlgebraTensorModule.distribBaseChange B K A₁ A₂
   exact eM.toEquiv.nontrivial_congr.mpr
    (tensor_ne_zero_field K (K ⊗[B] A₁) (K ⊗[B] A₂))
  by_contra hb0
  have q23:algebraMap B K b≠0:=fun h=>hb0 (q27 (by simpa using h))
  have h10:(1:K ⊗[B] M)=0:=by
   have q43:(algebraMap B K b)•(1:K ⊗[B] M)=0:=by
    change (algebraMap B K b)•((1:K) ⊗ₜ[B] (1:M))=0;rw [smul_tmul',smul_eq_mul,mul_one]
    have hbK:algebraMap B K b=b•(1:K):=by rw [Algebra.smul_def,mul_one]
    have hbM':b•(1:M)=0:=by rw [Algebra.smul_def,mul_one,hbM]
    rw [hbK,smul_tmul,hbM',tmul_zero]
   have q36:=congrArg (fun x=>(algebraMap B K b)⁻¹ • x) q43
   simp only [smul_smul,smul_zero,inv_mul_cancel₀ q23,one_smul] at q36;exact q36
  have : Subsingleton (K ⊗[B] M):=subsingleton_of_zero_eq_one h10.symm;exact not_subsingleton (K ⊗[B] M) this
 have : Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A;have q15:ringKrullDim A=ringKrullDim B:=dim_integral_injective hβ_inj;rw [q15,iter_regular_dim B₂ r',iter_regular_dim Λ s']
lemma iter_ext {C R:Type u} [CommRing C] [IsLocalRing C]
  [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] :
  ∀ {n : ℕ} (g₁ g₂ : IterPS C n →+* R),(∀ c:C,g₁ (iterC C n c)=g₂ (iterC C n c))→(∀ i:Fin n,g₁ (iterX C i)=g₂ (iterX C i))→(∀ i:Fin n,g₁ (iterX C i)∈maximalIdeal R) → g₁ = g₂ := by
 intro n g₁ g₂ hC hvar hmem;ext x
 refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (g₁ x - g₂ x) fun t => ?_)
 rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero];let mk:R →+* R⧸maximalIdeal R ^ t:=Ideal.Quotient.mk _
 have heq:mk.comp g₁ = mk.comp g₂ := by
  refine iter_ext_nil (mk.comp g₁) (mk.comp g₂)
   (fun c=>by simp [hC c])
   (fun i=>by simp [hvar i])
   (fun i=>⟨t,?_⟩)
  rw [RingHom.comp_apply,← map_pow,Ideal.Quotient.eq_zero_iff_mem];exact Ideal.pow_mem_pow (hmem i) t
 exact RingHom.congr_fun heq x
lemma ps_shift (D:Type u) [CommRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D] (c:D) (hc:c∈maximalIdeal D) :
  ∃ e:PowerSeries D ≃+* PowerSeries D,(∀ d:D,e (PowerSeries.C d)=PowerSeries.C d)∧e PowerSeries.X=PowerSeries.X+PowerSeries.C c∧(∀ d:D,e.symm (PowerSeries.C d)=PowerSeries.C d)∧e.symm PowerSeries.X=PowerSeries.X - PowerSeries.C c:=by
 have q0:∀ d∈maximalIdeal D,(PowerSeries.C d:PowerSeries D)∈maximalIdeal (PowerSeries D):=by
  intro d hd;rw [mem_ps_max,PowerSeries.constantCoeff_C];exact hd
 have hXc:(PowerSeries.X:PowerSeries D)+PowerSeries.C c∈maximalIdeal (PowerSeries D):=(maximalIdeal (PowerSeries D)).add_mem ps_X_mem_max (q0 c hc);have q1:(PowerSeries.X:PowerSeries D) - PowerSeries.C c∈maximalIdeal (PowerSeries D):=(maximalIdeal (PowerSeries D)).sub_mem ps_X_mem_max (q0 c hc);have : IsAdicComplete (maximalIdeal (PowerSeries D)) (PowerSeries D):=ps_complete
 obtain ⟨φ,hφ_C,hφ_X,_⟩:=ps_eval PowerSeries.C q0 hXc;obtain ⟨ψ,hψ_C,hψ_X,_⟩:=ps_eval PowerSeries.C q0 q1
 have hψφ : ψ.comp φ = RingHom.id (PowerSeries D):=by
  refine iter_ext (C:=D) (n:=1) (ψ.comp φ) (RingHom.id _)
   (fun d=>by
    change ψ (φ (PowerSeries.C d))=PowerSeries.C d
    rw [hφ_C,hψ_C])
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change ψ (φ PowerSeries.X)=PowerSeries.X;rw [hφ_X,map_add,hψ_X,hψ_C]
    ring)
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change ψ (φ PowerSeries.X)∈maximalIdeal (PowerSeries D);rw [hφ_X,map_add,hψ_X,hψ_C]
    have : PowerSeries.X - PowerSeries.C c+PowerSeries.C c=(PowerSeries.X:PowerSeries D):=by
     ring
    rw [this]
    exact ps_X_mem_max)
 have hφψ : φ.comp ψ = RingHom.id (PowerSeries D):=by
  refine iter_ext (C:=D) (n:=1) (φ.comp ψ) (RingHom.id _)
   (fun d=>by
    change φ (ψ (PowerSeries.C d))=PowerSeries.C d
    rw [hψ_C,hφ_C])
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change φ (ψ PowerSeries.X)=PowerSeries.X;rw [hψ_X,map_sub,hφ_X,hφ_C]
    ring)
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change φ (ψ PowerSeries.X)∈maximalIdeal (PowerSeries D);rw [hψ_X,map_sub,hφ_X,hφ_C]
    have : PowerSeries.X+PowerSeries.C c - PowerSeries.C c=(PowerSeries.X:PowerSeries D):=by
     ring
    rw [this]
    exact ps_X_mem_max)
 let e:PowerSeries D ≃+* PowerSeries D :=
  {
   toFun := φ
   invFun := ψ
   left_inv:=RingHom.congr_fun hψφ
   right_inv:=RingHom.congr_fun hφψ
   map_mul' := φ.map_mul
   map_add' := φ.map_add }
 exact ⟨e,hφ_C,hφ_X,hψ_C,hψ_X⟩
lemma iter_shift (D:Type u) [CommRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D] :
  ∀ (n : ℕ) (cs:Fin n→D),(∀ i,cs i∈maximalIdeal D) →
   ∃ e:IterPS D n ≃+* IterPS D n,(∀ d:D,e (iterC D n d)=iterC D n d)∧(∀ i:Fin n,e (iterX D i)=iterX D i+iterC D n (cs i))∧(∀ d:D,e.symm (iterC D n d)=iterC D n d)∧(∀ i:Fin n,e.symm (iterX D i)=iterX D i - iterC D n (cs i)):=by
 intro n
 induction n with
 | zero =>
  intro cs _
  exact ⟨RingEquiv.refl D,fun _=>rfl,fun i=>Fin.elim0 i,fun _=>rfl,fun i=>Fin.elim0 i⟩
 | succ n ih =>
  intro cs hcs
  obtain ⟨e0,he0_C,he0_var,he0_symm_C,he0_symm_var⟩:=ih (fun j=>cs j.castSucc) (fun j=>hcs j.castSucc)
  let q2:PowerSeries (IterPS D n) ≃+* PowerSeries (IterPS D n) :=
   {
    toFun:=PowerSeries.map e0.toRingHom
    invFun:=PowerSeries.map e0.symm.toRingHom
    left_inv:=fun f=>by ext k;simp [PowerSeries.coeff_map]
    right_inv:=fun f=>by ext k;simp [PowerSeries.coeff_map]
    map_mul':=(PowerSeries.map e0.toRingHom).map_mul
    map_add':=(PowerSeries.map e0.toRingHom).map_add }
  have q1:∀ f,q2 f=PowerSeries.map e0.toRingHom f:=fun _=>rfl
  have q0:∀ f,q2.symm f=PowerSeries.map e0.symm.toRingHom f:=fun _=>rfl
  obtain ⟨eShift,heS_C,heS_X,heS_symm_C,heS_symm_X⟩ :=
   ps_shift (IterPS D n) (iterC D n (cs (Fin.last n)))
    (iterC_mem_max n (hcs (Fin.last n)))
  let e:IterPS D (n+1) ≃+* IterPS D (n+1):=q2.trans eShift
  refine ⟨e,?_,?_,?_,?_⟩
  ·
   intro d;simp only [e,iterC,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_C];change eShift (PowerSeries.C (e0 (iterC D n d)))=PowerSeries.C (iterC D n d);rw [he0_C,heS_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   · simp only [e,iterX,iterC,Fin.lastCases_last,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_X,heS_X]
   ·
    intro j;simp only [e,iterX,iterC,Fin.lastCases_castSucc,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_C];change eShift (PowerSeries.C (e0 (iterX D j)))=PowerSeries.C (iterX D j)+PowerSeries.C (iterC D n (cs j.castSucc));rw [he0_var,heS_C,map_add]
  ·
   intro d;simp only [e,iterC,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_C,q0,PowerSeries.map_C];change PowerSeries.C (e0.symm (iterC D n d))=PowerSeries.C (iterC D n d);rw [he0_symm_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [e,iterX,iterC,Fin.lastCases_last,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_X,map_sub,q0,PowerSeries.map_X,PowerSeries.map_C];change PowerSeries.X - PowerSeries.C (e0.symm (iterC D n (cs (Fin.last n))))=PowerSeries.X - PowerSeries.C (iterC D n (cs (Fin.last n)));rw [he0_symm_C]
   ·
    intro j;simp only [e,iterX,iterC,Fin.lastCases_castSucc,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_C,q0,PowerSeries.map_C];change PowerSeries.C (e0.symm (iterX D j))=PowerSeries.C (iterX D j) - PowerSeries.C (iterC D n (cs j.castSucc));rw [he0_symm_var,map_sub]
noncomputable def iterConst (D:Type u) [CommRing D] :
  ∀ n : ℕ,IterPS D n →+* D
 | 0=>RingHom.id D
 | n+1=>(iterConst D n).comp PowerSeries.constantCoeff
lemma iterConst_C (D:Type u) [CommRing D] :
  ∀ (n : ℕ) (d:D),iterConst D n (iterC D n d)=d
 | 0,_=>rfl
 | n+1,d=>by
  change iterConst D n (PowerSeries.constantCoeff (PowerSeries.C (iterC D n d)))=d;rw [PowerSeries.constantCoeff_C,iterConst_C D n d]
lemma iterConst_X (D:Type u) [CommRing D] :
  ∀ {n : ℕ} (i:Fin n),iterConst D n (iterX D i)=0
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  · simp only [iterConst,iterX,Fin.lastCases_last,RingHom.comp_apply,PowerSeries.constantCoeff_X,map_zero]
  ·
   intro j;simp only [iterConst,iterX,Fin.lastCases_castSucc,RingHom.comp_apply,PowerSeries.constantCoeff_C,iterConst_X D j]
lemma ker_iterConst (D:Type u) [CommRing D] :
  ∀ n : ℕ,RingHom.ker (iterConst D n)=span (Set.range (iterX D (n:=n)))
 | 0=>by
  ext x;simp [iterConst,RingHom.mem_ker,Set.range_eq_empty]
 | n+1=>by
  refine le_antisymm ?_ ?_
  ·
   intro f hf;rw [RingHom.mem_ker] at hf;have hf0:PowerSeries.constantCoeff f∈RingHom.ker (iterConst D n):=hf;rw [ker_iterConst D n] at hf0
   have q0:PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span (Set.range (iterX D (n:=n+1))):=by
    have h1:=mem_map_of_mem PowerSeries.C hf0
    have hle:(span (Set.range (iterX D (n:=n)))).map PowerSeries.C ≤ span (Set.range (iterX D (n:=n+1))):=by
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [iterX]⟩
    exact hle h1
   have q2:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span {(PowerSeries.X:PowerSeries (IterPS D n))}:=by
    have h1:=mem_span_X_pow 1
     (f - PowerSeries.C (PowerSeries.constantCoeff f)) (fun i hi=>by
      have hi0:i=0:=by omega
      subst hi0;simp)
    simpa using h1
   have q1:span {(PowerSeries.X:PowerSeries (IterPS D n))} ≤ span (Set.range (iterX D (n:=n+1))):=(span_singleton_le_iff_mem _).mpr (subset_span ⟨Fin.last n,by simp [iterX]⟩);have q3:=Ideal.add_mem _ q0 (q1 q2);simpa using q3
  ·
   rw [span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe,RingHom.mem_ker];exact iterConst_X D i
lemma dim_diagonal_quot {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) :
  let R:=IterPS Λ n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC Λ n) n;let i₂ : R →+* T:=iterC R n
  let Δ : Ideal T:=span (Set.range (fun k:Fin n=>iterX R k - i₂ (iterX Λ k)))
  ∃ μ : T →+* R,μ.comp i₁ = RingHom.id R ∧ μ.comp i₂ = RingHom.id R∧Surjective μ ∧ RingHom.ker μ = Δ := by
 intro R T i₁ i₂ Δ
 obtain ⟨eShift,heS_C,heS_var,heS_symm_C,heS_symm_var⟩:=iter_shift R n (iterX Λ) (fun k=>iterX_mem_max k)
 let μ : T →+* R:=(iterConst R n).comp eShift.toRingHom
 have hμ_i₂ : μ.comp i₂ = RingHom.id R:=by
  ext r;simp only [μ,i₂,RingHom.comp_apply,RingHom.id_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_C,iterConst_C]
 have hμ_var:∀ k:Fin n,μ (iterX R k)=iterX Λ k:=fun k=>by
  simp only [μ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_var,map_add,iterConst_X,iterConst_C,zero_add]
 have hμ_i₁ : μ.comp i₁ = RingHom.id R:=by
  refine iter_ext (C := Λ) (R:=R) (μ.comp i₁) (RingHom.id R) ?_ ?_ ?_
  ·
   intro c;rw [RingHom.comp_apply,RingHom.id_apply,iterMap_C (iterC Λ n) n c];exact RingHom.congr_fun hμ_i₂ (iterC Λ n c)
  ·
   intro k;rw [RingHom.comp_apply,RingHom.id_apply,iterMap_X (iterC Λ n) k];exact hμ_var k
  ·
   intro k;rw [RingHom.comp_apply,iterMap_X (iterC Λ n) k,hμ_var k];exact iterX_mem_max k
 have hμ_surj:Surjective μ := fun r=>⟨i₂ r,RingHom.congr_fun hμ_i₂ r⟩
 have hμ_ker:RingHom.ker μ = Δ := by
  refine le_antisymm ?_ ?_
  ·
   intro t ht;rw [RingHom.mem_ker] at ht;have h1:eShift t∈RingHom.ker (iterConst R n):=ht;rw [ker_iterConst R n] at h1
   have h2:eShift.symm (eShift t) ∈
     (span (Set.range (iterX R (n:=n)))).map eShift.symm.toRingHom :=
    mem_map_of_mem eShift.symm.toRingHom h1
   rw [eShift.symm_apply_apply,map_span] at h2
   refine (span_le.mpr ?_) h2
   rintro _ ⟨_,⟨k,rfl⟩,rfl⟩;simp only [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_symm_var];exact subset_span ⟨k,rfl⟩
  ·
   rw [span_le];rintro _ ⟨k,rfl⟩;rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,hμ_var k];have h2 : μ (i₂ (iterX Λ k))=iterX Λ k:=RingHom.congr_fun hμ_i₂ (iterX Λ k);rw [h2,sub_self]
 exact ⟨μ,hμ_i₁,hμ_i₂,hμ_surj,hμ_ker⟩
lemma dim_completed_tensor_upper {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ]
    (n : ℕ) (P Q:Ideal (IterPS Λ n)) [P.IsPrime] [Q.IsPrime]
    (hPQ:(P⊔Q).radical=maximalIdeal (IterPS Λ n)) :
    let R:=IterPS Λ n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC Λ n) n;let i₂ : R →+* T:=iterC R n
    ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) ≤ (n:WithBot ℕ∞):=by
  intro R T i₁ i₂;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂
  have q3:I ≤ maximalIdeal T:=by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro x hx
      exact iterMap_mem_max (fun c hc=>iterC_mem_max n hc) n
        (le_maximalIdeal ‹P.IsPrime›.ne_top hx)
    · rw [map_le_iff_le_comap]
      intro x hx;exact iterC_mem_max n (le_maximalIdeal ‹Q.IsPrime›.ne_top hx)
  have q2:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q3;let A:=T⧸I;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q2;have : IsLocalRing A:=local_quot I;obtain ⟨μ,hμ_i₁,hμ_i₂,hμ_surj,hμ_ker⟩:=dim_diagonal_quot (Λ := Λ) n
  let Δ : Ideal T:=span (Set.range (fun k:Fin n=>iterX R k - i₂ (iterX Λ k)))
  let g:T →+* R⧸(P⊔Q):=(Ideal.Quotient.mk (P⊔Q)).comp μ;have q9:Surjective g:=Ideal.Quotient.mk_surjective.comp hμ_surj
  have q14:RingHom.ker g=I ⊔ Δ := by
    refine le_antisymm ?_ ?_
    · intro t ht
      rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem] at ht;obtain ⟨p,hp,q,hq,hpq⟩:=Submodule.mem_sup.mp ht
      have q19:t - (i₁ p+i₂ q)∈RingHom.ker μ := by
        rw [RingHom.mem_ker,map_sub,map_add];have hp' : μ (i₁ p)=p:=RingHom.congr_fun hμ_i₁ p;have hq' : μ (i₂ q)=q:=RingHom.congr_fun hμ_i₂ q;rw [hp',hq',hpq,sub_self]
      rw [hμ_ker] at q19
      have q12:i₁ p+i₂ q∈I :=
        Ideal.add_mem _ (mem_sup_left (mem_map_of_mem i₁ hp))
          (mem_sup_right (mem_map_of_mem i₂ hq))
      have q22:=Ideal.add_mem _ (mem_sup_left q12) (mem_sup_right q19);simpa using q22
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [map_le_iff_le_comap]
        intro p hp;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply];have hp' : μ (i₁ p)=p:=RingHom.congr_fun hμ_i₁ p;rw [hp',Ideal.Quotient.eq_zero_iff_mem];exact mem_sup_left hp
      · rw [map_le_iff_le_comap]
        intro q hq;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply];have hq' : μ (i₂ q)=q:=RingHom.congr_fun hμ_i₂ q;rw [hq',Ideal.Quotient.eq_zero_iff_mem];exact mem_sup_right hq
      · have hΔ_eq : Δ = RingHom.ker μ := hμ_ker.symm
        rw [hΔ_eq];intro t ht;rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
  classical
  let S:Finset A:=Finset.univ.image (fun k:Fin n =>
    Ideal.Quotient.mk I (iterX R k - i₂ (iterX Λ k)))
  have q13:(S:Set A)⊆Ring.jacobson A:=by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal];intro a ha;rw [Finset.mem_coe,Finset.mem_image] at ha;obtain ⟨k,_,rfl⟩:=ha;have q0:(maximalIdeal A).comap (Ideal.Quotient.mk I)=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);rw [SetLike.mem_coe,← mem_comap,q0]
    exact (maximalIdeal T).sub_mem (iterX_mem_max k)
      (iterC_mem_max n (iterX_mem_max k))
  have q10:span (S:Set A) = Δ.map (Ideal.Quotient.mk I):=by
    rw [map_span];congr 1;ext a;simp [S]
  have q20:S.card ≤ n:=by
    calc S.card ≤ (Finset.univ:Finset (Fin n)).card:=Finset.card_image_le
      _=n:=Fintype.card_fin n
  have q1:(A⧸span (S:Set A)) ≃+* (R⧸(P⊔Q)):=by
    have q15:∀ a∈I,g a=0:=fun a ha =>
      RingHom.mem_ker.mp ((q14▸le_sup_left:I ≤ RingHom.ker g) ha)
    let gA:A →+* R⧸(P⊔Q):=Ideal.Quotient.lift I g q15
    have q6:Surjective gA:=fun y=>by
      obtain ⟨t,rfl⟩:=q9 y;exact ⟨Ideal.Quotient.mk I t,rfl⟩
    have q8:RingHom.ker gA=span (S:Set A):=by
      rw [q10];ext a;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;rw [RingHom.mem_ker];dsimp only [gA];rw [Ideal.Quotient.lift_mk,← RingHom.mem_ker,q14,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective];constructor
      · intro ht
        obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp ht
        refine ⟨v,hv,?_⟩
        symm
        rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
        have : t - v=u:=by rw [← huv];ring
        rw [this];exact hu
      · rintro ⟨v,hv,hvt⟩
        have q21:t - v∈I:=by
          rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hvt,sub_self]
        have q22:=Ideal.add_mem _ (mem_sup_left q21) (mem_sup_right hv);simpa using q22
    exact (Ideal.quotEquivOfEq q8.symm).trans (RingHom.quotientKerEquivOfSurjective q6)
  have q7:ringKrullDim (R⧸(P⊔Q))=0:=by
    have q11:P⊔Q ≠ ⊤ := by
      intro q23
      have h1:(P⊔Q).radical = ⊤ := by rw [q23,Ideal.radical_top]
      rw [hPQ] at h1;exact (maximalIdeal.isMaximal R).ne_top h1
    have : Nontrivial (R⧸(P⊔Q)):=Ideal.Quotient.nontrivial_iff.mpr q11
    have q24:ringKrullDim (R⧸(P⊔Q)) ≤ 0:=by
      rw [ringKrullDim_quotient,Order.krullDim]
      refine iSup_le fun c => ?_
      by_cases hlen:c.length=0
      · simp [hlen]
      · exfalso
        have q17:(c 0).1.asIdeal < (c ⟨1,by omega⟩).1.asIdeal:=c.strictMono (by simp [Fin.lt_def]);have q4:(c 0).1.asIdeal ≤ maximalIdeal R:=le_maximalIdeal (c 0).1.isPrime.ne_top
        have q5:maximalIdeal R ≤ (c 0).1.asIdeal:=by
          rw [← hPQ,← (c 0).1.isPrime.radical];exact Ideal.radical_mono (c 0).2
        have q18:(c 0).1.asIdeal=maximalIdeal R:=le_antisymm q4 q5;have q16:(c ⟨1,by omega⟩).1.asIdeal ≤ maximalIdeal R:=le_maximalIdeal (c ⟨1,by omega⟩).1.isPrime.ne_top;rw [q18] at q17;exact not_lt_of_ge q16 q17
    exact le_antisymm q24 (ringKrullDim_nonneg_of_nontrivial (R:=R⧸(P⊔Q)))
  have hle:=ringKrullDim_le_ringKrullDim_quotient_add_card S q13;rw [ringKrullDim_eq_of_ringEquiv q1,q7,zero_add] at hle;exact hle.trans (Nat.cast_le.mpr q20)
lemma dim_field_tensor {k:Type u} [Field k] (n : ℕ)
  (P Q:Ideal (IterPS k n)) [P.IsPrime] [Q.IsPrime]
  (hPQ:(P⊔Q).radical=maximalIdeal (IterPS k n)) :
  let R:=IterPS k n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC k n) n;let i₂ : R →+* T:=iterC R n
  ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤ ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) ∧
  ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤ ringKrullDim R:=by
 intro R T i₁ i₂;have : IsLocalRing (R⧸P):=local_quot P;have : IsLocalRing (R⧸Q):=local_quot Q
 obtain ⟨r,hr⟩ :=
  ringKrullDim_quotient_eq_natCast
   P ‹P.IsPrime›.ne_top
 obtain ⟨s,hs⟩ :=
  ringKrullDim_quotient_eq_natCast
   Q ‹Q.IsPrime›.ne_top
 obtain ⟨u',hu'_mem,hu'_rad⟩:=exists_parameters r (R⧸P) hr;obtain ⟨v',hv'_mem,hv'_rad⟩:=exists_parameters s (R⧸Q) hs
 let u:Fin r→R:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose
 have q18:∀ i,Ideal.Quotient.mk P (u i)=u' i:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose_spec
 let v:Fin s→R:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose
 have q17:∀ j,Ideal.Quotient.mk Q (v j)=v' j:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose_spec
 have q0:(maximalIdeal (R⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);have q1:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
 have q13:∀ i,u i∈maximalIdeal R:=fun i=>by
  rw [← q0,mem_comap,q18 i];exact hu'_mem i
 have q8:∀ j,v j∈maximalIdeal R:=fun j=>by
  rw [← q1,mem_comap,q17 j];exact hv'_mem j
 have q2:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R) (w':Fin m→R⧸J)
   (_:IsLocalRing (R⧸J)),
   (∀ i,Ideal.Quotient.mk J (w i)=w' i) →
   (∀ i,w i∈maximalIdeal R) →
   (span (Set.range w')).radical=maximalIdeal (R⧸J) →
   ((maximalIdeal k).map (iterC k n)⊔span (Set.range w)⊔J).radical=maximalIdeal R:=by
  intro J _ m w w' _ hw_eq hw_mem hw'_rad;have q15:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal R).isPrime.radical]
   refine Ideal.radical_mono (sup_le (sup_le ?_ ?_) (le_maximalIdeal ‹J.IsPrime›.ne_top))
   · rw [map_le_iff_le_comap];intro c hc;exact iterC_mem_max n hc
   · rw [span_le];rintro _ ⟨i,rfl⟩;exact hw_mem i
  ·
   intro x hx
   have hx':Ideal.Quotient.mk J x∈(span (Set.range w')).radical:=by
    rw [hw'_rad,← mem_comap,q15];exact hx
   obtain ⟨t,ht⟩:=hx';rw [← map_pow] at ht
   have q23:span (Set.range w')=(span (Set.range w)).map (Ideal.Quotient.mk J):=by
    rw [map_span];congr 1;ext y;simp [hw_eq]
   rw [q23,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ht;obtain ⟨y,hy_span,hy_eq⟩:=ht
   have q20:x ^ t - y∈J:=by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy_eq,sub_self]
   refine ⟨t,?_⟩
   have q21:y+(x ^ t - y)∈(maximalIdeal k).map (iterC k n)⊔span (Set.range w)⊔J :=
    Ideal.add_mem _ (mem_sup_left (mem_sup_right hy_span))
     (mem_sup_right q20)
   simpa using q21
 have q9:=q2 u u' inferInstance q18 q13 hu'_rad;have q11:=q2 v v' inferInstance q17 q8 hv'_rad
 have q4:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R)
   (_:IsLocalRing (R⧸J)),
   ringKrullDim (R⧸J)=(m:WithBot ℕ∞) →
   ((maximalIdeal k).map (iterC k n)⊔span (Set.range w)⊔J).radical=maximalIdeal R →
   ∀ f:IterPS k m →+* R⧸J,(∀ c,f (iterC k m c)=Ideal.Quotient.mk J (iterC k n c))→(∀ i,f (iterX k i)=Ideal.Quotient.mk J (w i))→Injective f:=by
  intro J _ m w _ hdimJ hw_rad f hfC hfvar;have q15:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have q14:∀ x∈maximalIdeal (IterPS k m),f x∈maximalIdeal (R⧸J):=by
   intro x hx;have q6:(maximalIdeal (R⧸J)).comap f ≠ ⊤ := (Ideal.comap_isPrime f (maximalIdeal (R⧸J))).ne_top;have hle:(maximalIdeal (R⧸J)).comap f ≤ maximalIdeal (IterPS k m):=le_maximalIdeal q6;rw [iter_maximalIdeal m] at hx
   have q16:(maximalIdeal k).map (iterC k m)⊔span (Set.range (iterX k (n:=m))) ≤ (maximalIdeal (R⧸J)).comap f:=by
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,hfC,← mem_comap,q15];exact iterC_mem_max n hc
    ·
     rw [span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe,mem_comap,hfvar]
     have hwi:w i∈maximalIdeal R:=by
      rw [← hw_rad];exact Ideal.le_radical (mem_sup_left (mem_sup_right (subset_span ⟨i,rfl⟩)))
     rw [← mem_comap,q15];exact hwi
   exact q16 hx
  have q12:Surjective ((residue (R⧸J)).comp f):=by
   intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=iter_residue_surj n (residue R x)
   refine ⟨iterC k m c,?_⟩
   rw [RingHom.comp_apply,hfC]
   symm
   rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← map_sub,← mem_comap,q15,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (iterC k n)) c=0;rw [hc,sub_self]
  have q10:((maximalIdeal (IterPS k m)).map f).radical=maximalIdeal (R⧸J):=by
   refine le_antisymm ?_ ?_
   ·
    rw [← (maximalIdeal.isMaximal (R⧸J)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr q14)
   ·
    intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q15▸hx;rw [← hw_rad] at hy;obtain ⟨t,ht⟩:=hy
    refine ⟨t,?_⟩
    rw [← map_pow]
    have hle:((maximalIdeal k).map (iterC k n)⊔span (Set.range w)⊔J).map
      (Ideal.Quotient.mk J) ≤ (maximalIdeal (IterPS k m)).map f:=by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,← hfC c];exact mem_map_of_mem f (iterC_mem_max m hc)
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;rw [← hfvar i];exact mem_map_of_mem f (iterX_mem_max i)
     ·
      rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr ha];exact Ideal.zero_mem _
    exact hle (mem_map_of_mem (Ideal.Quotient.mk J) ht)
  let _:Algebra (IterPS k m) (R⧸J):=f.toAlgebra;have : Module.Finite (IterPS k m) (R⧸J):=finite_of_primary q14 q12 q10;rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker_ne
  have q5:RingHom.ker f ≠ ⊤ := by
   intro q22;have h1:(1:IterPS k m)∈RingHom.ker f:=q22▸Submodule.mem_top;rw [RingHom.mem_ker,map_one] at h1;exact one_ne_zero h1
  let q24:(IterPS k m⧸RingHom.ker f) →+* R⧸J:=Ideal.Quotient.lift (RingHom.ker f) f (fun _ h=>h)
  have q3:Injective q24:=RingHom.kerLift_injective f;let _:Algebra (IterPS k m⧸RingHom.ker f) (R⧸J):=q24.toAlgebra
  have : Module.Finite (IterPS k m⧸RingHom.ker f) (R⧸J):=by
   obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=IterPS k m) (M:=R⧸J)
   refine ⟨⟨S,eq_top_iff.mpr fun x _ => ?_⟩⟩
   have hx:x∈Submodule.span (IterPS k m) (S:Set (R⧸J)):=hS▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hx ⊢;obtain ⟨c,hc,rfl⟩:=hx
   refine ⟨fun s=>Ideal.Quotient.mk (RingHom.ker f) (c s),fun s hs => ?_,?_⟩
   · exact hc (fun h0=>hs (by simp [h0]))
   ·
    refine Finset.sum_congr rfl fun s _ => ?_
    rfl
  have : Algebra.IsIntegral (IterPS k m⧸RingHom.ker f) (R⧸J):=Algebra.IsIntegral.of_finite _ _;have q7:=dim_integral_injective q3;have hlt:=dim_drop_quot hker_ne q5;rw [← q7,hdimJ,iter_regular_dim k m,ringKrullDim_eq_zero_of_field k,zero_add] at hlt;exact lt_irrefl _ hlt
 have hge:=dim_completed_tensor_lower (Λ := k) n P Q r s u q13 v q8 q9 q11
  (q4 u inferInstance hr q9) (q4 v inferInstance hs q11)
 have hle:=dim_completed_tensor_upper (Λ := k) n P Q hPQ;rw [ringKrullDim_eq_zero_of_field k,zero_add] at hge
 have hge':ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤
   ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
  rw [hr,hs,add_comm];exact hge
 have q19:ringKrullDim R=(n:WithBot ℕ∞):=by
  rw [iter_regular_dim k n,ringKrullDim_eq_zero_of_field k,zero_add]
 exact ⟨hge',hge'.trans (hle.trans_eq q19.symm)⟩
lemma dim_dvr_tensor {V:Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] (p:V) (hp:maximalIdeal V=span {p})
  (n : ℕ) (P Q:Ideal (IterPS V n)) [P.IsPrime] [Q.IsPrime]
  (hPQ:(P⊔Q).radical=maximalIdeal (IterPS V n)) :
  let R:=IterPS V n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC V n) n;let i₂ : R →+* T:=iterC R n
  ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤ ringKrullDim R ∧
  (ringKrullDim (R⧸P)+ringKrullDim (R⧸Q)=ringKrullDim R→(iterC V n p∉P∨iterC V n p∉Q) ∧
   ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂))=(n:WithBot ℕ∞)):=by
 intro R T i₁ i₂;have : IsLocalRing (R⧸P):=local_quot P;have : IsLocalRing (R⧸Q):=local_quot Q;have q51:ringKrullDim V=1:=IsDiscreteValuationRing.ringKrullDim_eq_one V
 have q52:ringKrullDim R=(n+1 : ℕ):=by
  rw [iter_regular_dim V n,q51,add_comm];push_cast;rfl
 let k:=V⧸maximalIdeal V
 letI : Field k:=Ideal.Quotient.field (maximalIdeal V)
 let qR:R →+* IterPS k n:=iterMap (Ideal.Quotient.mk (maximalIdeal V)) n;have q9:Surjective qR:=iterMap_surj Ideal.Quotient.mk_surjective n
 have q20:RingHom.ker qR=span {iterC V n p}:=by
  rw [iter_ker_quot,hp,map_span,Set.image_singleton]
 have q48:=dim_completed_tensor_upper (Λ := V) n P Q hPQ
 have q2:∀ (P' Q':Ideal R) [P'.IsPrime] [Q'.IsPrime],iterC V n p∈P'→iterC V n p∈Q'→(P'⊔Q').radical=maximalIdeal R →
   ringKrullDim (R⧸P')+ringKrullDim (R⧸Q') ≤
    ringKrullDim (T⧸(P'.map i₁ ⊔ Q'.map i₂)) ∧
   ringKrullDim (R⧸P')+ringKrullDim (R⧸Q') ≤ (n:WithBot ℕ∞):=by
  intro P' Q' _ _ hpP' hpQ' hP'Q'
  have hkerP':RingHom.ker qR ≤ P':=by
   rw [q20,span_singleton_le_iff_mem];exact hpP'
  have hkerQ':RingHom.ker qR ≤ Q':=by
   rw [q20,span_singleton_le_iff_mem];exact hpQ'
  let Pbar:Ideal (IterPS k n):=P'.map qR;let Qbar:Ideal (IterPS k n):=Q'.map qR;have : Pbar.IsPrime:=Ideal.map_isPrime_of_surjective q9 hkerP';have : Qbar.IsPrime:=Ideal.map_isPrime_of_surjective q9 hkerQ'
  have q11:(Pbar⊔Qbar).radical=maximalIdeal (IterPS k n):=by
   refine le_antisymm ?_ ?_
   ·
    rw [← (maximalIdeal.isMaximal (IterPS k n)).isPrime.radical]
    exact Ideal.radical_mono (sup_le (le_maximalIdeal ‹Pbar.IsPrime›.ne_top)
     (le_maximalIdeal ‹Qbar.IsPrime›.ne_top))
   ·
    intro y hy;obtain ⟨x,rfl⟩:=q9 y;have q3:(maximalIdeal (IterPS k n)).comap qR=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective qR q9);have hx:x∈maximalIdeal R:=q3▸hy;rw [← hP'Q'] at hx;obtain ⟨m,hm⟩:=hx
    refine ⟨m,?_⟩
    rw [← map_pow,← Ideal.map_sup];exact mem_map_of_mem qR hm
  have hdimP':ringKrullDim (IterPS k n⧸Pbar)=ringKrullDim (R⧸P'):=by
   let g:R →+* IterPS k n⧸Pbar:=(Ideal.Quotient.mk Pbar).comp qR;have q22:Surjective g:=Ideal.Quotient.mk_surjective.comp q9
   have q41:RingHom.ker g=P':=by
    ext x;rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,mem_map_iff_of_surjective qR q9];constructor
    ·
     rintro ⟨y,hy,hyx⟩
     have q54:x - y∈RingHom.ker qR:=by rw [RingHom.mem_ker,map_sub,hyx,sub_self]
     have:=Ideal.add_mem _ hy (hkerP' q54);simpa using this
    · intro hx;exact ⟨x,hx,rfl⟩
   exact (ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq q41.symm).trans (RingHom.quotientKerEquivOfSurjective q22))).symm
  have hdimQ':ringKrullDim (IterPS k n⧸Qbar)=ringKrullDim (R⧸Q'):=by
   let g:R →+* IterPS k n⧸Qbar:=(Ideal.Quotient.mk Qbar).comp qR;have q22:Surjective g:=Ideal.Quotient.mk_surjective.comp q9
   have q41:RingHom.ker g=Q':=by
    ext x;rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,mem_map_iff_of_surjective qR q9];constructor
    ·
     rintro ⟨y,hy,hyx⟩
     have q54:x - y∈RingHom.ker qR:=by rw [RingHom.mem_ker,map_sub,hyx,sub_self]
     have:=Ideal.add_mem _ hy (hkerQ' q54);simpa using this
    · intro hx;exact ⟨x,hx,rfl⟩
   exact (ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq q41.symm).trans (RingHom.quotientKerEquivOfSurjective q22))).symm
  have hf:=dim_field_tensor n Pbar Qbar q11;dsimp only at hf;rw [hdimP',hdimQ',iter_regular_dim k n,ringKrullDim_eq_zero_of_field k,zero_add] at hf;let Tbar:=IterPS (IterPS k n) n;let qT:T →+* Tbar:=iterMap qR n;have q16:Surjective qT:=iterMap_surj q9 n;let Ibar:Ideal Tbar:=Pbar.map (iterMap (iterC k n) n)⊔Qbar.map (iterC (IterPS k n) n);let fT:T →+* Tbar⧸Ibar:=(Ideal.Quotient.mk Ibar).comp qT
  have q13:Surjective fT:=Ideal.Quotient.mk_surjective.comp q16
  have q18:P'.map i₁ ⊔ Q'.map i₂ ≤ RingHom.ker fT:=by
   refine sup_le ?_ ?_
   ·
    rw [map_le_iff_le_comap];intro x hx;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    have q53:qT (i₁ x)=iterMap (iterC k n) n (qR x):=by
     have heq:qT.comp i₁ = (iterMap (iterC k n) n).comp qR:=by
      have : ∀ m : ℕ,(iterMap qR m).comp (iterMap (iterC V n) m)=(iterMap (iterC k n) m).comp (iterMap (Ideal.Quotient.mk (maximalIdeal V)) m):=by
       intro m
       induction m with
       | zero =>
        ext c;change qR (iterC V n c)=iterC k n (Ideal.Quotient.mk (maximalIdeal V) c);exact iterMap_C (Ideal.Quotient.mk (maximalIdeal V)) n c
       | succ m ihm =>
        ext F j;simp only [RingHom.comp_apply,iterMap,PowerSeries.coeff_map];exact RingHom.congr_fun ihm (PowerSeries.coeff j F)
      exact this n
     exact RingHom.congr_fun heq x
    rw [q53];exact mem_sup_left (mem_map_of_mem _ (mem_map_of_mem qR hx))
   ·
    rw [map_le_iff_le_comap];intro x hx;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem];have q53:qT (i₂ x)=iterC (IterPS k n) n (qR x):=iterMap_C qR n x;rw [q53];exact mem_sup_right (mem_map_of_mem _ (mem_map_of_mem qR hx))
  let q44:(T⧸(P'.map i₁ ⊔ Q'.map i₂)) →+* (Tbar⧸Ibar):=Ideal.Quotient.lift (P'.map i₁ ⊔ Q'.map i₂) fT q18
  have q0:Surjective q44:=fun y=>by
   obtain ⟨t,rfl⟩:=q13 y;exact ⟨Ideal.Quotient.mk _ t,rfl⟩
  have q6:=ringKrullDim_le_of_surjective q44 q0;exact ⟨hf.1.trans q6,hf.2⟩
 have q4:∀ (J:Ideal R) [J.IsPrime],iterC V n p∉J →
   ringKrullDim (R⧸(J⊔span {iterC V n p}))+1=ringKrullDim (R⧸J):=by
  intro J _ hpJ;have : IsLocalRing (R⧸J):=local_quot J;let q56:R⧸J:=Ideal.Quotient.mk J (iterC V n p)
  have q15:q56≠0:=fun h=>hpJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have q8:q56∈nonZeroDivisors (R⧸J):=mem_nonZeroDivisors_of_ne_zero q15
  have q5:q56∈maximalIdeal (R⧸J):=by
   have q43:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);rw [← mem_comap,q43];exact iterC_mem_max n (hp▸subset_span rfl)
  have h1:=ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
   q8 q5
  have q14:((R⧸J)⧸span {q56}) ≃+* (R⧸(J⊔span {iterC V n p})):=by
   let g:R →+* (R⧸J)⧸span {q56}:=(Ideal.Quotient.mk (span {q56})).comp (Ideal.Quotient.mk J);have q22:Surjective g:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
   have q41:RingHom.ker g=J⊔span {iterC V n p}:=by
    ext x;rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,mem_span_singleton];constructor
    ·
     rintro ⟨q,hq⟩;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective q
     have q54:x - iterC V n p*r∈J:=by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul];exact sub_eq_zero.mpr hq
     have q55:(x - iterC V n p*r)+iterC V n p*r∈J⊔span {iterC V n p} :=
      Ideal.add_mem _ (mem_sup_left q54)
       (mem_sup_right (mem_span_singleton.mpr ⟨r,rfl⟩))
     simpa using q55
    ·
     intro hx;obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx;obtain ⟨r,rfl⟩:=mem_span_singleton.mp hb
     refine ⟨Ideal.Quotient.mk J r,?_⟩
     rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,map_mul]
   exact ((Ideal.quotEquivOfEq q41.symm).trans
    (RingHom.quotientKerEquivOfSurjective q22)).symm
  rw [ringKrullDim_eq_of_ringEquiv q14] at h1;exact h1
 by_cases hpP:iterC V n p∈P
 ·
  by_cases hpQ:iterC V n p∈Q
  ·
   have hB1:=(q2 P Q hpP hpQ hPQ).2
   refine ⟨hB1.trans ?_,fun heq => ?_⟩
   ·
    rw [q52];exact_mod_cast Nat.le_succ n
   ·
    rw [heq,q52] at hB1
    have : n+1 ≤ n:=by exact_mod_cast hB1
    omega
  ·
   have q42:Q⊔span {iterC V n p} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le
     (le_maximalIdeal ‹Q.IsPrime›.ne_top)
     ((span_singleton_le_iff_mem _).mpr (iterC_mem_max n (hp▸subset_span rfl))))
   obtain ⟨Q',hQ'_prime,hQ'_ge,hQ'_dim⟩ :=
    exists_prime_ge_with_ringKrullDim_eq
     (Q⊔span {iterC V n p}) q42
   have : Q'.IsPrime:=hQ'_prime;have hpQ':iterC V n p∈Q':=hQ'_ge (mem_sup_right (subset_span rfl));have hQQ':Q ≤ Q':=le_sup_left.trans hQ'_ge
   have q10:(P⊔Q').radical=maximalIdeal R:=by
    refine le_antisymm ?_ ?_
    ·
     rw [← (maximalIdeal.isMaximal R).isPrime.radical]
     exact Ideal.radical_mono (sup_le (le_maximalIdeal ‹P.IsPrime›.ne_top)
      (le_maximalIdeal hQ'_prime.ne_top))
    ·
     rw [← hPQ];exact Ideal.radical_mono (sup_le_sup le_rfl hQQ')
   have q60:=q2 P Q' hpP hpQ' q10
   have q27:ringKrullDim (T⧸(P.map i₁ ⊔ Q'.map i₂)) ≤
     ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
     (sup_le_sup le_rfl (Ideal.map_mono hQQ')))
   have q19:ringKrullDim (R⧸Q')+1=ringKrullDim (R⧸Q):=by
    rw [hQ'_dim];exact q4 Q hpQ
   obtain ⟨r,hr⟩ :=
    ringKrullDim_quotient_eq_natCast
     P ‹P.IsPrime›.ne_top
   obtain ⟨s',hs'⟩ :=
    ringKrullDim_quotient_eq_natCast
     Q' hQ'_prime.ne_top
   have hs:ringKrullDim (R⧸Q)=((s'+1 : ℕ) : WithBot ℕ∞):=by
    rw [← q19,hs'];push_cast;rfl
   have q24:r+s' ≤ n:=by
    have:=q60.2;rw [hr,hs'] at this;exact_mod_cast this
   refine ⟨?_,fun heq=>⟨Or.inr hpQ,?_⟩⟩
   ·
    rw [hr,hs,q52];exact_mod_cast (show r+(s'+1) ≤ n+1 by omega)
   ·
    rw [hr,hs,q52] at heq
    have q26:r+(s'+1)=n+1:=by exact_mod_cast heq
    have q50:(n:WithBot ℕ∞) ≤ ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
     have h1:=q60.1.trans q27;rw [hr,hs'] at h1
     have q21:((n : ℕ) : WithBot ℕ∞)=(r:WithBot ℕ∞)+(s':WithBot ℕ∞):=by
      have : n=r+s':=by omega
      rw [this];push_cast;rfl
     exact q21.le.trans h1
    exact le_antisymm q48 q50
 ·
  by_cases hpQ:iterC V n p∈Q
  ·
   have q37:P⊔span {iterC V n p} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le
     (le_maximalIdeal ‹P.IsPrime›.ne_top)
     ((span_singleton_le_iff_mem _).mpr (iterC_mem_max n (hp▸subset_span rfl))))
   obtain ⟨P',hP'_prime,hP'_ge,hP'_dim⟩ :=
    exists_prime_ge_with_ringKrullDim_eq
     (P⊔span {iterC V n p}) q37
   have : P'.IsPrime:=hP'_prime;have hpP':iterC V n p∈P':=hP'_ge (mem_sup_right (subset_span rfl));have hPP':P ≤ P':=le_sup_left.trans hP'_ge
   have q12:(P'⊔Q).radical=maximalIdeal R:=by
    refine le_antisymm ?_ ?_
    ·
     rw [← (maximalIdeal.isMaximal R).isPrime.radical]
     exact Ideal.radical_mono (sup_le (le_maximalIdeal hP'_prime.ne_top)
      (le_maximalIdeal ‹Q.IsPrime›.ne_top))
    ·
     rw [← hPQ];exact Ideal.radical_mono (sup_le_sup hPP' le_rfl)
   have q60:=q2 P' Q hpP' hpQ q12
   have q27:ringKrullDim (T⧸(P'.map i₁ ⊔ Q.map i₂)) ≤
     ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
     (sup_le_sup (Ideal.map_mono hPP') le_rfl))
   have q25:ringKrullDim (R⧸P')+1=ringKrullDim (R⧸P):=by
    rw [hP'_dim];exact q4 P hpP
   obtain ⟨r',hr'⟩ :=
    ringKrullDim_quotient_eq_natCast
     P' hP'_prime.ne_top
   obtain ⟨s,hs⟩ :=
    ringKrullDim_quotient_eq_natCast
     Q ‹Q.IsPrime›.ne_top
   have hr:ringKrullDim (R⧸P)=((r'+1 : ℕ) : WithBot ℕ∞):=by
    rw [← q25,hr'];push_cast;rfl
   have q24:r'+s ≤ n:=by
    have:=q60.2;rw [hr',hs] at this;exact_mod_cast this
   refine ⟨?_,fun heq=>⟨Or.inl hpP,?_⟩⟩
   ·
    rw [hr,hs,q52];exact_mod_cast (show (r'+1)+s ≤ n+1 by omega)
   ·
    rw [hr,hs,q52] at heq
    have q26:(r'+1)+s=n+1:=by exact_mod_cast heq
    have q50:(n:WithBot ℕ∞) ≤ ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
     have h1:=q60.1.trans q27;rw [hr',hs] at h1
     have q21:((n : ℕ) : WithBot ℕ∞)=(r':WithBot ℕ∞)+(s:WithBot ℕ∞):=by
      have : n=r'+s:=by omega
      rw [this];push_cast;rfl
     exact q21.le.trans h1
    exact le_antisymm q48 q50
  ·
   have q37:P⊔span {iterC V n p} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le
     (le_maximalIdeal ‹P.IsPrime›.ne_top)
     ((span_singleton_le_iff_mem _).mpr (iterC_mem_max n (hp▸subset_span rfl))))
   have q42:Q⊔span {iterC V n p} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le
     (le_maximalIdeal ‹Q.IsPrime›.ne_top)
     ((span_singleton_le_iff_mem _).mpr (iterC_mem_max n (hp▸subset_span rfl))))
   obtain ⟨r',hr'⟩ :=
    ringKrullDim_quotient_eq_natCast
     (P⊔span {iterC V n p}) q37
   obtain ⟨s',hs'⟩ :=
    ringKrullDim_quotient_eq_natCast
     (Q⊔span {iterC V n p}) q42
   have hr:ringKrullDim (R⧸P)=((r'+1 : ℕ) : WithBot ℕ∞):=by
    rw [← q4 P hpP,hr'];push_cast;rfl
   have hs:ringKrullDim (R⧸Q)=((s'+1 : ℕ) : WithBot ℕ∞):=by
    rw [← q4 Q hpQ,hs'];push_cast;rfl
   have : Nontrivial (R⧸(P⊔span {iterC V n p})):=Ideal.Quotient.nontrivial_iff.mpr q37;have : Nontrivial (R⧸(Q⊔span {iterC V n p})):=Ideal.Quotient.nontrivial_iff.mpr q42;have : IsLocalRing (R⧸(P⊔span {iterC V n p})):=local_quot _;have : IsLocalRing (R⧸(Q⊔span {iterC V n p})):=local_quot _;obtain ⟨u',hu'_mem,hu'_rad⟩:=exists_parameters r' (R⧸(P⊔span {iterC V n p})) hr'
   obtain ⟨v',hv'_mem,hv'_rad⟩:=exists_parameters s' (R⧸(Q⊔span {iterC V n p})) hs'
   let u:Fin r'→R:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose
   have q49:∀ i,Ideal.Quotient.mk (P⊔span {iterC V n p}) (u i)=u' i:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose_spec
   let v:Fin s'→R:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose
   have q46:∀ j,Ideal.Quotient.mk (Q⊔span {iterC V n p}) (v j)=v' j:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose_spec
   have q40:(maximalIdeal (R⧸(P⊔span {iterC V n p}))).comap
     (Ideal.Quotient.mk _)=maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
   have q31:(maximalIdeal (R⧸(Q⊔span {iterC V n p}))).comap
     (Ideal.Quotient.mk _)=maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
   have q36:∀ i,u i∈maximalIdeal R:=fun i=>by
    rw [← q40,mem_comap,q49 i];exact hu'_mem i
   have q29:∀ j,v j∈maximalIdeal R:=fun j=>by
    rw [← q31,mem_comap,q46 j];exact hv'_mem j
   have q1:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R)
     (w':Fin m→R⧸(J⊔span {iterC V n p}))
     (_:IsLocalRing (R⧸(J⊔span {iterC V n p}))),
     (∀ i,Ideal.Quotient.mk (J⊔span {iterC V n p}) (w i)=w' i) →
     (∀ i,w i∈maximalIdeal R) →
     (span (Set.range w')).radical=maximalIdeal (R⧸(J⊔span {iterC V n p})) →
     ((maximalIdeal V).map (iterC V n)⊔span (Set.range w)⊔J).radical=maximalIdeal R:=by
    intro J _ m w w' _ hw_eq hw_mem hw'_rad
    have q30:(maximalIdeal (R⧸(J⊔span {iterC V n p}))).comap
      (Ideal.Quotient.mk _)=maximalIdeal R :=
     eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    refine le_antisymm ?_ ?_
    ·
     rw [← (maximalIdeal.isMaximal R).isPrime.radical]
     refine Ideal.radical_mono (sup_le (sup_le ?_ ?_) (le_maximalIdeal ‹J.IsPrime›.ne_top))
     · rw [map_le_iff_le_comap];intro c hc;exact iterC_mem_max n hc
     · rw [span_le];rintro _ ⟨i,rfl⟩;exact hw_mem i
    ·
     intro x hx
     have hx':Ideal.Quotient.mk (J⊔span {iterC V n p}) x ∈
       (span (Set.range w')).radical:=by
      rw [hw'_rad,← mem_comap,q30];exact hx
     obtain ⟨t,ht⟩:=hx';rw [← map_pow] at ht
     have q57:span (Set.range w')=(span (Set.range w)).map (Ideal.Quotient.mk (J⊔span {iterC V n p})):=by
      rw [map_span];congr 1;ext y;simp [hw_eq]
     rw [q57,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ht;obtain ⟨y,hy_span,hy_eq⟩:=ht
     have q54:x ^ t - y∈J⊔span {iterC V n p}:=by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy_eq,sub_self]
     obtain ⟨a,haJ,b,hbp,hab⟩:=Submodule.mem_sup.mp q54
     have hbp':b∈(maximalIdeal V).map (iterC V n):=by
      rw [hp,map_span,Set.image_singleton];exact hbp
     refine ⟨t,?_⟩
     have q55:=Ideal.add_mem _ (mem_sup_left (mem_sup_right hy_span))
      (Ideal.add_mem _ (mem_sup_right haJ) (mem_sup_left (mem_sup_left hbp')))
     have heq:y+(a+b)=x ^ t:=by rw [hab];ring
     rwa [heq] at q55
   have q32:=q1 u u' inferInstance q49 q36 hu'_rad;have q34:=q1 v v' inferInstance q46 q29 hv'_rad
   have q28:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R)
     (_:IsLocalRing (R⧸J)),
     ringKrullDim (R⧸J)=((m+1 : ℕ) : WithBot ℕ∞) →
     ((maximalIdeal V).map (iterC V n)⊔span (Set.range w)⊔J).radical=maximalIdeal R →
     ∀ f:IterPS V m →+* R⧸J,(∀ c,f (iterC V m c)=Ideal.Quotient.mk J (iterC V n c))→(∀ i,f (iterX V i)=Ideal.Quotient.mk J (w i))→Injective f:=by
    intro J _ m w _ hdimJ hw_rad f hfC hfvar;have q43:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have q38:∀ x∈maximalIdeal (IterPS V m),f x∈maximalIdeal (R⧸J):=by
     intro x hx;rw [iter_maximalIdeal m] at hx
     have q45:(maximalIdeal V).map (iterC V m)⊔span (Set.range (iterX V (n:=m))) ≤ (maximalIdeal (R⧸J)).comap f:=by
      refine sup_le ?_ ?_
      ·
       rw [map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,hfC,← mem_comap,q43];exact iterC_mem_max n hc
      ·
       rw [span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe,mem_comap,hfvar]
       have hwi:w i∈maximalIdeal R:=by
        rw [← hw_rad];exact Ideal.le_radical (mem_sup_left (mem_sup_right (subset_span ⟨i,rfl⟩)))
       rw [← mem_comap,q43];exact hwi
     exact q45 hx
    have q35:Surjective ((residue (R⧸J)).comp f):=by
     intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=iter_residue_surj n (residue R x)
     refine ⟨iterC V m c,?_⟩
     rw [RingHom.comp_apply,hfC]
     symm
     rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← map_sub,← mem_comap,q43,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (iterC V n)) c=0;rw [hc,sub_self]
    have q33:((maximalIdeal (IterPS V m)).map f).radical=maximalIdeal (R⧸J):=by
     refine le_antisymm ?_ ?_
     ·
      rw [← (maximalIdeal.isMaximal (R⧸J)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr q38)
     ·
      intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q43▸hx;rw [← hw_rad] at hy;obtain ⟨t,ht⟩:=hy
      refine ⟨t,?_⟩
      rw [← map_pow]
      have hle:((maximalIdeal V).map (iterC V n)⊔span (Set.range w)⊔J).map
        (Ideal.Quotient.mk J) ≤ (maximalIdeal (IterPS V m)).map f:=by
       rw [Ideal.map_sup,Ideal.map_sup]
       refine sup_le (sup_le ?_ ?_) ?_
       ·
        rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,← hfC c];exact mem_map_of_mem f (iterC_mem_max m hc)
       ·
        rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;rw [← hfvar i];exact mem_map_of_mem f (iterX_mem_max i)
       ·
        rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr ha];exact Ideal.zero_mem _
      exact hle (mem_map_of_mem (Ideal.Quotient.mk J) ht)
    let _:Algebra (IterPS V m) (R⧸J):=f.toAlgebra;have : Module.Finite (IterPS V m) (R⧸J):=finite_of_primary q38 q35 q33;rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker_ne
    have q17:RingHom.ker f ≠ ⊤ := by
     intro q58;have h1:(1:IterPS V m)∈RingHom.ker f:=q58▸Submodule.mem_top;rw [RingHom.mem_ker,map_one] at h1;exact one_ne_zero h1
    let q59:(IterPS V m⧸RingHom.ker f) →+* R⧸J:=Ideal.Quotient.lift (RingHom.ker f) f (fun _ h=>h)
    have q7:Injective q59:=RingHom.kerLift_injective f;let _:Algebra (IterPS V m⧸RingHom.ker f) (R⧸J):=q59.toAlgebra
    have : Module.Finite (IterPS V m⧸RingHom.ker f) (R⧸J):=by
     obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=IterPS V m) (M:=R⧸J)
     refine ⟨⟨S,eq_top_iff.mpr fun x _ => ?_⟩⟩
     have hx:x∈Submodule.span (IterPS V m) (S:Set (R⧸J)):=hS▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hx ⊢;obtain ⟨c,hc,rfl⟩:=hx
     refine ⟨fun s=>Ideal.Quotient.mk (RingHom.ker f) (c s),fun s hs => ?_,?_⟩
     · exact hc (fun h0=>hs (by simp [h0]))
     ·
      refine Finset.sum_congr rfl fun s _ => ?_
      rfl
    have : Algebra.IsIntegral (IterPS V m⧸RingHom.ker f) (R⧸J):=Algebra.IsIntegral.of_finite _ _;have q23:=dim_integral_injective q7;have hlt:=dim_drop_quot hker_ne q17;rw [← q23,hdimJ,iter_regular_dim V m,q51] at hlt
    have q47:((m+1 : ℕ) : WithBot ℕ∞)=1+(m:WithBot ℕ∞):=by
     push_cast;rw [add_comm]
    rw [q47] at hlt;exact lt_irrefl _ hlt
   have hge:=dim_completed_tensor_lower (Λ := V) n P Q r' s' u q36 v q29 q32 q34
    (q28 u inferInstance hr q32) (q28 v inferInstance hs q34)
   rw [q51] at hge;have q39:(1:WithBot ℕ∞)+(s':WithBot ℕ∞)+(r':WithBot ℕ∞) ≤ (n:WithBot ℕ∞):=hge.trans q48
   have hnat:1+s'+r' ≤ n:=by exact_mod_cast q39
   refine ⟨?_,fun heq=>⟨Or.inl hpP,?_⟩⟩
   ·
    rw [hr,hs,q52];exact_mod_cast (show (r'+1)+(s'+1) ≤ n+1 by omega)
   ·
    rw [hr,hs,q52] at heq
    have q26:(r'+1)+(s'+1)=n+1:=by exact_mod_cast heq
    have q50:(n:WithBot ℕ∞) ≤ ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
     have q21:((n : ℕ) : WithBot ℕ∞)=(1:WithBot ℕ∞)+(s':WithBot ℕ∞)+(r':WithBot ℕ∞):=by
      have : n=1+s'+r':=by omega
      rw [this];push_cast;rfl
     exact q21.le.trans hge
    exact le_antisymm q48 q50
end DimensionInequality

end Serre
end

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H4.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre

section TorAndFlatness
lemma torMap_smul {R:Type u} [CommRing R]
  (M N:Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (b:R) (i : ℕ) (x:torMod R M N i) :
  torMap M (b•LinearMap.id (R:=R) (M:=N)) i x=b•x:=by
 let PN:=projectiveResolution (ModuleCat.of R N);let F:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M);let e:torMod R M N i ≅ ((F.mapHomologicalComplex _).obj PN.complex).homology i:=PN.isoLeftDerivedObj F i;let q4:ModuleCat.of R N ⟶ ModuleCat.of R N:=ModuleCat.ofHom (b•LinearMap.id)
 let q2:PN.complex ⟶ PN.complex :=
  {
   f:=fun k=>ModuleCat.ofHom (b•LinearMap.id)
   comm':=fun k l _=>by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro y
    exact map_smul (PN.complex.d k l).hom b y }
 have q5:(q2.f 0 ≫ PN.π.f 0)=(PN.π.f 0 ≫ q4):=by
  apply ModuleCat.hom_ext;apply LinearMap.ext;intro y;exact map_smul (PN.π.f 0).hom b y
 have q6:=CategoryTheory.ProjectiveResolution.isoLeftDerivedObj_hom_naturality q4 PN PN q2 q5 F i
 have q1:((F.mapHomologicalComplex _).map q2) =
   {
    f:=fun k=>ModuleCat.ofHom (b•LinearMap.id)
    comm':=fun k l _=>by
     apply ModuleCat.hom_ext;apply LinearMap.ext;intro t
     exact map_smul (((F.mapHomologicalComplex _).obj PN.complex).d k l).hom b t }:=by
  apply HomologicalComplex.hom_ext;intro k;apply ModuleCat.hom_ext;apply TensorProduct.ext';intro m p;change m ⊗ₜ[R] (b•p)=b•(m ⊗ₜ[R] p);rw [TensorProduct.tmul_smul]
 have q0:∀ y:((F.mapHomologicalComplex _).obj PN.complex).homology i,(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom y=b•y:=by
  intro y;let K:=(F.mapHomologicalComplex _).obj PN.complex;have q3:Surjective (K.homologyπ i):=(ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance;obtain ⟨c,rfl⟩:=q3 y
  have h1:(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom
    ((K.homologyπ i).hom c) =
    (K.homologyπ i).hom ((HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map q2) i).hom c) :=
   congrArg (fun φ : K.cycles i ⟶ K.homology i => φ.hom c)
    (HomologicalComplex.homologyπ_naturality ((F.mapHomologicalComplex _).map q2) i)
  rw [h1,← map_smul];congr 1;apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  have h2:(K.iCycles i).hom
    ((HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map q2) i).hom c) =
    (((F.mapHomologicalComplex _).map q2).f i).hom ((K.iCycles i).hom c) :=
   congrArg (fun φ : K.cycles i ⟶ K.X i => φ.hom c)
    (HomologicalComplex.cyclesMap_i ((F.mapHomologicalComplex _).map q2) i)
  rw [h2,map_smul,q1];rfl
 apply e.toLinearEquiv.injective
 have h1:e.hom.hom (torMap M (b•LinearMap.id) i x)=(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom (e.hom.hom x) :=
  congrArg (fun φ : torMod R M N i ⟶ _ => φ.hom x) q6
 change e.hom.hom (torMap M (b•LinearMap.id) i x)=e.hom.hom (b•x);rw [h1,q0,map_smul]
set_option maxHeartbeats 800000 in
lemma flat_of_regular_reduction {R₁ S₁ : Type u} [CommRing R₁] [IsNoetherianRing R₁]
  [CommRing S₁] [IsLocalRing S₁] [IsNoetherianRing S₁] [Algebra R₁ S₁]
  (x:R₁) (q24:algebraMap R₁ S₁ x∈maximalIdeal S₁)
  (q37:IsSMulRegular R₁ x) (q36:IsSMulRegular S₁ (algebraMap R₁ S₁ x))
  (q4 :
   let R₀ := R₁ ⧸ span {x};let S₀ := S₁ ⧸ span {algebraMap R₁ S₁ x}
   let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {x})
    ((Ideal.Quotient.mk (span {algebraMap R₁ S₁ x})).comp (algebraMap R₁ S₁))
    (fun a ha=>by
     obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
     exact Ideal.mul_mem_right _ _ (subset_span rfl))
   letI : Algebra R₀ S₀ := f₀.toAlgebra
   Module.Flat R₀ S₀) :
  Module.Flat R₁ S₁ := by
 let R₀ := R₁ ⧸ span {x};let S₀ := S₁ ⧸ span {algebraMap R₁ S₁ x}
 let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {x})
  ((Ideal.Quotient.mk (span {algebraMap R₁ S₁ x})).comp (algebraMap R₁ S₁))
  (fun a ha=>by
   obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
   exact Ideal.mul_mem_right _ _ (subset_span rfl))
 let : Algebra R₀ S₀ := f₀.toAlgebra;have : Module.Flat R₀ S₀ := q4
 have q10:Subsingleton (torMod R₁ S₁ R₀ 1):=by
  let q25:R₁ →ₗ[R₁] R₁ := x•LinearMap.id;have q5:Injective q25:=q37;have q11:Surjective (span {x}).mkQ:=Submodule.mkQ_surjective _
  have q34:LinearMap.range q25=LinearMap.ker (span {x}).mkQ:=by
   rw [Submodule.ker_mkQ];ext r;simp only [LinearMap.mem_range,q25,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,mem_span_singleton,dvd_def]
   exact ⟨fun ⟨a,ha⟩=>⟨a,ha.symm⟩,fun ⟨a,ha⟩=>⟨a,ha.symm⟩⟩
  obtain ⟨δ,h1,_,h3⟩:=horseshoe_tor_les S₁ q25 (span {x}).mkQ q5 q11 q34;have : Subsingleton (torMod R₁ S₁ R₁ 1):=tor_succ_subsingleton_of_projective S₁ R₁ 0
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hδ0 : δ 0 z=0:=by
   apply (torZeroEquiv R₁ S₁ R₁).injective;rw [map_zero];apply (TensorProduct.rid R₁ S₁).injective;rw [map_zero];apply q36;dsimp only;rw [smul_eq_mul,smul_eq_mul,mul_zero];have q30:torMap S₁ q25 0 (δ 0 z)=0:=(h1 0 (δ 0 z)).mpr ⟨z,rfl⟩;have h2:=congrArg (TensorProduct.rid R₁ S₁ ∘ torZeroEquiv R₁ S₁ R₁) q30;simp only [Function.comp_apply,map_zero,torZeroEquiv_naturality] at h2
   have h3':∀ t:S₁ ⊗[R₁] R₁,
     TensorProduct.rid R₁ S₁ (LinearMap.lTensor S₁ q25 t)=algebraMap R₁ S₁ x*TensorProduct.rid R₁ S₁ t:=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul s r =>
     rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,TensorProduct.rid_tmul];change (x*r)•s=algebraMap R₁ S₁ x*(r•s);rw [Algebra.smul_def,Algebra.smul_def,map_mul];ring
    | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂,mul_add]
   rw [← h3'];exact h2
  obtain ⟨w,hw⟩:=(h3 0 z).mp hδ0;rw [← hw,Subsingleton.elim w 0,map_zero]
 have q2:∀ m : ℕ,Subsingleton (torMod R₁ S₁ (Fin m→R₀) 1):=by
  intro m
  induction m with
  | zero =>
   have : Module.Projective R₁ (Fin 0→R₀) :=
    Module.Projective.of_split (0:(Fin 0→R₀) →ₗ[R₁] (Fin 0→R₁)) 0
     (by ext f i;exact Fin.elim0 i)
   exact tor_succ_subsingleton_of_projective S₁ (Fin 0→R₀) 0
  | succ m ih =>
   let i0:R₀ →ₗ[R₁] (Fin (m+1)→R₀) :=
    {
     toFun:=fun a=>Fin.cons a 0
     map_add':=fun a b=>by ext i;refine Fin.cases rfl (fun _=>by simp) i
     map_smul':=fun r a=>by ext i;refine Fin.cases rfl (fun _=>by simp) i }
   let p0:(Fin (m+1)→R₀) →ₗ[R₁] (Fin m→R₀) :=
    {
     toFun:=fun f j=>f j.succ
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
   have hi0:Injective i0:=fun a b h=>congrFun h 0
   have hp0:Surjective p0:=fun f=>⟨Fin.cons 0 f,by ext j;rfl⟩
   have q34:LinearMap.range i0=LinearMap.ker p0:=by
    ext f;simp only [LinearMap.mem_range,LinearMap.mem_ker,i0,p0,LinearMap.coe_mk,AddHom.coe_mk];constructor
    · rintro ⟨a,rfl⟩;ext j;rfl
    ·
     intro hf;refine ⟨f 0,?_⟩;ext i
     refine Fin.cases rfl (fun j => ?_) i
     exact (congrFun hf j).symm
   obtain ⟨_,_,h2,_⟩:=horseshoe_tor_les S₁ i0 p0 hi0 hp0 q34
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   have hpz:torMap S₁ p0 1 z=0:=Subsingleton.elim _ 0;obtain ⟨w,rfl⟩:=(h2 1 z).mp hpz;rw [Subsingleton.elim w 0,map_zero]
 have q3:∀ (M:Type u) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],(∀ m:M,x•m=0)→Subsingleton (torMod R₁ S₁ M 1):=by
  intro M _ _ _ hMx
  let : Module R₀ M :=
   {
    smul:=fun r m=>Quotient.liftOn' r (fun a=>a•m) (fun a b hab=>by
     have q33:b - a∈span {x}:=by
      simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
     obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
     have hba:b=a+x*c:=by rw [← hc];ring
     rw [hba,add_smul,mul_comm,mul_smul,hMx,smul_zero,add_zero])
    one_smul:=fun m=>one_smul R₁ m
    mul_smul:=fun r s m=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b m
    smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
    smul_add:=fun r m₁ m₂=>Quotient.inductionOn' r fun a=>smul_add a m₁ m₂, add_smul:=fun r s m=>Quotient.inductionOn₂' r s fun a b=>add_smul a b m
    zero_smul:=fun m=>zero_smul R₁ m }
  have : IsScalarTower R₁ R₀ M:=⟨fun a r m=>Quotient.inductionOn' r fun b=>mul_smul a b m⟩
  obtain ⟨T,hT⟩:=Module.Finite.fg_top (R:=R₁) (M:=M);let m:=T.card;let eT:Fin m ≃ T:=(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let pM:(Fin m→R₀) →ₗ[R₀] M :=
   {
    toFun:=fun g => ∑ i:Fin m,g i•(eT i:M)
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun r g=>by simp [Finset.smul_sum,mul_smul] }
  have q13:Surjective pM:=fun y=>by
   have hy:y∈Submodule.span R₁ (T:Set M):=hT▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hy;obtain ⟨c,_,rfl⟩:=hy
   refine ⟨fun i=>Ideal.Quotient.mk (span {x}) (c (eT i).1),?_⟩
   change ∑ i:Fin m,c (eT i).1•(eT i:M) = ∑ t∈T,c t•t
   rw [← Finset.sum_coe_sort T (fun t=>c t•t)]
   exact Fintype.sum_equiv eT _ _ fun _=>rfl
  let K:=LinearMap.ker pM;let iK:K →ₗ[R₀] (Fin m→R₀):=K.subtype;have q18:Injective iK:=Subtype.val_injective;let iK₁ : K →ₗ[R₁] (Fin m→R₀):=iK.restrictScalars R₁;let pM₁ : (Fin m→R₀) →ₗ[R₁] M:=pM.restrictScalars R₁
  have q34:LinearMap.range iK₁ = LinearMap.ker pM₁ := by
   ext g
   exact ⟨fun ⟨⟨y,hy⟩,h⟩=>h▸hy,fun hg=>⟨⟨g,hg⟩,rfl⟩⟩
  obtain ⟨δ,h1,_,h3⟩:=horseshoe_tor_les S₁ iK₁ pM₁ q18 q13 q34;have : Subsingleton (torMod R₁ S₁ (Fin m→R₀) 1):=q2 m
  have q1:Injective (LinearMap.lTensor S₁ iK₁):=by
   have q8:∀ (N:Type u) [AddCommGroup N] [Module R₁ N] [Module R₀ N] [IsScalarTower R₁ R₀ N],
     ∃ e:(S₁ ⊗[R₁] N) ≃ₗ[R₁] (S₀ ⊗[R₀] N),∀ (s:S₁) (n:N),e (s ⊗ₜ[R₁] n)=Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n:=by
    intro N _ _ _ _
    let fwd:(S₁ ⊗[R₁] N) →ₗ[R₁] (S₀ ⊗[R₀] N) :=
     TensorProduct.lift
      {
       toFun:=fun s =>
        {
         toFun:=fun n=>Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n
         map_add':=fun n₁ n₂=>tmul_add _ _ _
         map_smul':=fun r n=>by
          change Ideal.Quotient.mk _ s ⊗ₜ[R₀] (r•n)=r•(Ideal.Quotient.mk _ s ⊗ₜ[R₀] n);rw [← algebraMap_smul R₀ r n,TensorProduct.tmul_smul];have hL:(algebraMap R₁ R₀ r)•(Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n)=((algebraMap R₁ R₀ r)•Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s) ⊗ₜ[R₀] n:=(smul_tmul' _ _ _).symm
          have hR:r•(Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n)=(r•Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s) ⊗ₜ[R₀] n:=(smul_tmul' _ _ _).symm;rw [hL,hR];congr 1;rw [Algebra.smul_def,Algebra.smul_def]
          rfl }
       map_add':=fun s₁ s₂=>by ext n;simp [add_tmul]
       map_smul':=fun r s=>by
        ext n;let mkS:S₁ →+* S₀ := Ideal.Quotient.mk (span {algebraMap R₁ S₁ x});change mkS (r•s) ⊗ₜ[R₀] n=r•(mkS s ⊗ₜ[R₀] n)
        have h1:mkS (r•s)=r•mkS s:=by
         rw [Algebra.smul_def,map_mul,Algebra.smul_def];rfl
        rw [h1,smul_tmul'] }
    have hxt:∀ t':S₁ ⊗[R₁] N,x•t'=0:=fun t'=>by
     induction t' using TensorProduct.induction_on with
     | zero=>simp
     | tmul s n =>
      rw [← TensorProduct.tmul_smul,← algebraMap_smul R₀ x n];have hx0:algebraMap R₁ R₀ x=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl);rw [hx0,zero_smul,tmul_zero]
     | add t₁ t₂ ih₁ ih₂=>rw [smul_add,ih₁,ih₂,add_zero]
    let : Module R₀ (S₁ ⊗[R₁] N) :=
     {
      smul:=fun r t=>Quotient.liftOn' r (fun a=>a•t) (fun a b hab=>by
       have q33:b - a∈span {x}:=by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
       obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
       have hba:b=a+x*c:=by rw [← hc];ring
       rw [hba,add_smul,mul_comm,mul_smul,hxt,smul_zero,add_zero])
      one_smul:=fun t=>one_smul R₁ t
      mul_smul:=fun r s t=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b t
      smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
      smul_add:=fun r t₁ t₂=>Quotient.inductionOn' r fun a=>smul_add a t₁ t₂, add_smul:=fun r s t=>Quotient.inductionOn₂' r s fun a b=>add_smul a b t
      zero_smul:=fun t=>zero_smul R₁ t }
    have : IsScalarTower R₁ R₀ (S₁ ⊗[R₁] N):=⟨fun a r t=>Quotient.inductionOn' r fun b=>mul_smul a b t⟩
    let q31:S₁ →ₗ[R₁] (N →ₗ[R₀] (S₁ ⊗[R₁] N)) :=
     {
      toFun:=fun s =>
       {
        toFun:=fun n=>s ⊗ₜ[R₁] n
        map_add':=fun n₁ n₂=>tmul_add s n₁ n₂
        map_smul':=fun r n=>Quotient.inductionOn' r fun a=>by
         change s ⊗ₜ[R₁] (algebraMap R₁ R₀ a•n)=a•(s ⊗ₜ[R₁] n)
         rw [algebraMap_smul,TensorProduct.tmul_smul] }
      map_add':=fun s₁ s₂=>by ext n;exact add_tmul s₁ s₂ n
      map_smul':=fun a s=>by
       ext n;change (a•s) ⊗ₜ[R₁] n=a•(s ⊗ₜ[R₁] n)
       rw [smul_tmul'] }
    let q20:S₀ →ₗ[R₀] (N →ₗ[R₀] (S₁ ⊗[R₁] N)) :=
     {
      toFun:=fun s0=>Quotient.liftOn' s0 (fun s=>q31 s) (fun s₁ s₂ hs=>by
       have q33:s₂ - s₁ ∈ span {algebraMap R₁ S₁ x}:=by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hs
       obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
       have hs2:s₂ = s₁ + algebraMap R₁ S₁ x*c:=by rw [← hc];ring
       ext n;change s₁ ⊗ₜ[R₁] n=s₂ ⊗ₜ[R₁] n;rw [hs2,add_tmul,← Algebra.smul_def,smul_tmul,← algebraMap_smul R₀ x n];have hx0:algebraMap R₁ R₀ x=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
       rw [hx0,zero_smul,tmul_zero,add_zero])
      map_add':=fun s₁ s₂=>Quotient.inductionOn₂' s₁ s₂ fun a b=>by
       ext n;exact add_tmul a b n
      map_smul':=fun r s0=>Quotient.inductionOn₂' r s0 fun a s=>by
       ext n;change (algebraMap R₁ S₁ a*s) ⊗ₜ[R₁] n=a•(s ⊗ₜ[R₁] n)
       rw [← Algebra.smul_def,smul_tmul'] }
    let bwd:(S₀ ⊗[R₀] N) →ₗ[R₀] (S₁ ⊗[R₁] N):=TensorProduct.lift q20
    let bwd₁ : (S₀ ⊗[R₀] N) →ₗ[R₁] (S₁ ⊗[R₁] N) :=
     {
      toFun:=bwd
      map_add':=bwd.map_add
      map_smul':=fun a t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp
       | tmul s0 n =>
        refine Quotient.inductionOn' s0 fun s => ?_
        change bwd ((Ideal.Quotient.mk _ (a•s)) ⊗ₜ[R₀] n)=a•(s ⊗ₜ[R₁] n);exact smul_tmul' a s n
       | add t₁ t₂ ih₁ ih₂=>simp [map_add,smul_add,ih₁,ih₂] }
    refine ⟨LinearEquiv.ofLinearMap fwd bwd₁ ?_ ?_,fun s n=>rfl⟩
    ·
     ext t
     induction t using TensorProduct.induction_on with
     | zero=>simp
     | tmul s0 n=>refine Quotient.inductionOn' s0 fun s=>rfl
     | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
    ·
     apply TensorProduct.ext';intro s n;rfl
   obtain ⟨eK,heK⟩:=q8 K;obtain ⟨eF,heF⟩:=q8 (Fin m→R₀)
   have q32:∀ t:S₁ ⊗[R₁] K,eF (LinearMap.lTensor S₁ iK₁ t)=LinearMap.lTensor S₀ iK (eK t):=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul s k=>simp [heK,heF,iK₁]
    | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
   intro t₁ t₂ ht;apply eK.injective;apply Module.Flat.lTensor_preserves_injective_linearMap iK q18;rw [← q32,← q32,ht]
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hδ0 : δ 0 z=0:=by
   apply (torZeroEquiv R₁ S₁ K).injective;rw [map_zero];apply q1;rw [map_zero,← torZeroEquiv_naturality];have q30:torMap S₁ iK₁ 0 (δ 0 z)=0:=(h1 0 (δ 0 z)).mpr ⟨z,rfl⟩;rw [q30,map_zero]
  obtain ⟨w,hw⟩:=(h3 0 z).mp hδ0;rw [← hw,Subsingleton.elim w 0,map_zero]
 have q0:∀ (k : ℕ) (M:Type u) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],(∀ m:M,(x ^ k)•m=0)→Subsingleton (torMod R₁ S₁ M 1):=by
  intro k
  induction k with
  | zero =>
   intro M _ _ _ hM0
   have : Subsingleton M:=subsingleton_iff_forall_eq 0 |>.mpr fun m=>by
    simpa using hM0 m
   have : Module.Projective R₁ M:=Module.Projective.of_split (0:M →ₗ[R₁] (Fin 0→R₁)) 0 (by ext m;exact Subsingleton.elim _ _);exact tor_succ_subsingleton_of_projective S₁ M 0
  | succ k ih =>
   intro M _ _ _ hMk;let N:Submodule R₁ M:=LinearMap.range (x•LinearMap.id (R:=R₁) (M:=M));have : Module.Finite R₁ N:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
   have hNk:∀ y:N,(x ^ k)•y=0:=fun ⟨y,hy⟩=>by
    apply Subtype.ext;obtain ⟨m,rfl⟩:=hy;change (x ^ k)•(x•m)=0;rw [← mul_smul,← pow_succ];exact hMk m
   have hQx:∀ q:M⧸N,x•q=0:=fun q=>by
    obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective N q
    change Submodule.Quotient.mk (p:=N) (x•m)=0
    rw [Submodule.Quotient.mk_eq_zero];exact ⟨m,rfl⟩
   have : Subsingleton (torMod R₁ S₁ N 1):=ih N hNk;have : Subsingleton (torMod R₁ S₁ (M⧸N) 1):=q3 (M⧸N) hQx
   obtain ⟨_,_,h2,_⟩:=horseshoe_tor_les S₁ N.subtype N.mkQ
    Subtype.val_injective (Submodule.mkQ_surjective N)
    (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   obtain ⟨w,rfl⟩:=(h2 1 z).mp (Subsingleton.elim _ 0);rw [Subsingleton.elim w 0,map_zero]
 have q12:∀ (M:Type u) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],Subsingleton (torMod R₁ S₁ M 1):=by
  intro M _ _ _
  let M0:Submodule R₁ M :=
   {
    carrier:={ m:M | ∃ k : ℕ,(x ^ k)•m=0 }, add_mem':=fun {a b} ⟨ka,hka⟩ ⟨kb,hkb⟩=>⟨ka+kb,by
     rw [smul_add,pow_add,mul_smul,mul_smul,hkb,smul_zero,add_zero,smul_comm,hka,smul_zero]⟩
    zero_mem':=⟨0,by simp⟩
    smul_mem':=fun r {a} ⟨k,hk⟩=>⟨k,by rw [smul_comm,hk,smul_zero]⟩ }
  have : Module.Finite R₁ M0:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M0);obtain ⟨U,hU⟩:=Module.Finite.fg_top (R:=R₁) (M:=M0)
  let Nmax : ℕ := U.sup fun u=>u.2.choose
  have q9:∀ u:M0,(x ^ Nmax)•u=0:=fun u=>by
   have hu:u∈Submodule.span R₁ (U:Set M0):=hU▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hu;obtain ⟨c,_,rfl⟩:=hu;rw [Finset.smul_sum]
   refine Finset.sum_eq_zero fun v hv => ?_
   rw [smul_comm]
   have hle:v.2.choose ≤ Nmax:=Finset.le_sup (f:=fun w:M0=>w.2.choose) hv
   have h0:(x ^ Nmax)•v=0:=by
    apply Subtype.ext;change (x ^ Nmax)•(v:M)=0;rw [← Nat.sub_add_cancel hle,pow_add,mul_smul,v.2.choose_spec,smul_zero]
   rw [h0,smul_zero]
  have : Subsingleton (torMod R₁ S₁ M0 1):=q0 Nmax M0 q9;let Mbar:=M⧸M0
  have q15:Injective (x•LinearMap.id (R:=R₁) (M:=Mbar)):=by
   rw [injective_iff_map_eq_zero];intro q hq;obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective M0 q
   change Submodule.Quotient.mk (p:=M0) (x•m)=0 at hq
   rw [Submodule.Quotient.mk_eq_zero] at hq;obtain ⟨k,hk⟩:=hq;rw [Submodule.Quotient.mk_eq_zero]
   refine ⟨k+1,?_⟩
   rw [pow_succ,mul_smul];exact hk
  have q6:Subsingleton (torMod R₁ S₁ Mbar 1):=by
   let q29:Submodule R₁ Mbar:=LinearMap.range (x•LinearMap.id (R:=R₁) (M:=Mbar));let Qbar:=Mbar⧸q29
   have q16:∀ q:Qbar,x•q=0:=fun q=>by
    obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective q29 q
    change Submodule.Quotient.mk (p:=q29) (x•m)=0
    rw [Submodule.Quotient.mk_eq_zero];exact ⟨m,rfl⟩
   have : Subsingleton (torMod R₁ S₁ Qbar 1):=q3 Qbar q16;have q21:LinearMap.range (x•LinearMap.id (R:=R₁) (M:=Mbar))=LinearMap.ker q29.mkQ:=(Submodule.ker_mkQ q29).symm
   obtain ⟨_,_,h2_x,_⟩:=horseshoe_tor_les S₁ (x•LinearMap.id (R:=R₁) (M:=Mbar))
    q29.mkQ q15 (Submodule.mkQ_surjective q29) q21
   have q17:Surjective (fun z:torMod R₁ S₁ Mbar 1=>x•z):=fun z=>by
    obtain ⟨w,hw⟩:=(h2_x 1 z).mp (Subsingleton.elim _ 0);exact ⟨w,(torMap_smul S₁ Mbar x 1 w).symm.trans hw⟩
   obtain ⟨Tm,hTm⟩:=Module.Finite.fg_top (R:=R₁) (M:=Mbar);let r:=Tm.card;let eTm:Fin r ≃ Tm:=(Fintype.equivFinOfCardEq (Fintype.card_coe Tm)).symm
   let pF:(Fin r→R₁) →ₗ[R₁] Mbar :=
    {
     toFun:=fun g => ∑ i:Fin r,g i•(eTm i:Mbar)
     map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
     map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
   have q7:Surjective pF:=fun y=>by
    have hy:y∈Submodule.span R₁ (Tm:Set Mbar):=hTm▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hy;obtain ⟨c,_,rfl⟩:=hy
    refine ⟨fun i=>c (eTm i).1,?_⟩
    change ∑ i:Fin r,c (eTm i).1•(eTm i:Mbar) = ∑ t∈Tm,c t•t
    rw [← Finset.sum_coe_sort Tm (fun t=>c t•t)]
    exact Fintype.sum_equiv eTm _ _ fun _=>rfl
   let L:=LinearMap.ker pF;have : Module.Finite R₁ L:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
   obtain ⟨δF,hF1,_,hF3⟩:=horseshoe_tor_les S₁ L.subtype pF
    Subtype.val_injective q7 (Submodule.range_subtype L)
   have : Subsingleton (torMod R₁ S₁ (Fin r→R₁) 1):=tor_succ_subsingleton_of_projective S₁ (Fin r→R₁) 0
   have hδF_inj:Injective (δF 0):=by
    rw [injective_iff_map_eq_zero];intro z hz;obtain ⟨w,rfl⟩:=(hF3 0 z).mp hz;rw [Subsingleton.elim w 0,map_zero]
   let q26:(S₁ ⊗[R₁] L) →ₗ[S₁] (S₁ ⊗[R₁] (Fin r→R₁)):=LinearMap.baseChange S₁ L.subtype;let K':Submodule S₁ (S₁ ⊗[R₁] L):=LinearMap.ker q26;have : Module.Finite S₁ (S₁ ⊗[R₁] L):=inferInstance;have q22:K'.FG:=IsNoetherian.noetherian K'
   have q23:K' ≤ maximalIdeal S₁ • K':=by
    intro t ht
    have q28:torMap S₁ L.subtype 0 ((torZeroEquiv R₁ S₁ L).symm t)=0:=by
     apply (torZeroEquiv R₁ S₁ (Fin r→R₁)).injective;rw [torZeroEquiv_naturality,LinearEquiv.apply_symm_apply,map_zero];exact ht
    obtain ⟨z,hz⟩:=(hF1 0 _).mp q28;obtain ⟨z',hz'⟩:=q17 z;dsimp only at hz';let t':S₁ ⊗[R₁] L:=torZeroEquiv R₁ S₁ L (δF 0 z')
    have q14:t'∈K':=by
     change LinearMap.lTensor S₁ L.subtype (torZeroEquiv R₁ S₁ L (δF 0 z'))=0;rw [← torZeroEquiv_naturality];have : torMap S₁ L.subtype 0 (δF 0 z')=0:=(hF1 0 (δF 0 z')).mpr ⟨z',rfl⟩;rw [this,map_zero]
    have q27:t=(algebraMap R₁ S₁ x)•t':=by
     rw [algebraMap_smul];change t=x•torZeroEquiv R₁ S₁ L (δF 0 z');rw [← map_smul,← map_smul,hz',hz,LinearEquiv.apply_symm_apply]
    rw [q27];exact Submodule.smul_mem_smul q24 q14
   have q19:K' = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I:=maximalIdeal S₁) (N:=K') q22 q23
     (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   apply hδF_inj;rw [map_zero];apply (torZeroEquiv R₁ S₁ L).injective;rw [map_zero]
   have q35:torZeroEquiv R₁ S₁ L (δF 0 z)∈K':=by
    change LinearMap.lTensor S₁ L.subtype (torZeroEquiv R₁ S₁ L (δF 0 z))=0;rw [← torZeroEquiv_naturality];have : torMap S₁ L.subtype 0 (δF 0 z)=0:=(hF1 0 (δF 0 z)).mpr ⟨z,rfl⟩;rw [this,map_zero]
   rw [q19] at q35;exact q35
  obtain ⟨_,_,h2_M,_⟩:=horseshoe_tor_les S₁ M0.subtype M0.mkQ
   Subtype.val_injective (Submodule.mkQ_surjective M0)
   (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  obtain ⟨w,rfl⟩:=(h2_M 1 z).mp (Subsingleton.elim _ 0);rw [Subsingleton.elim w 0,map_zero]
 rw [Module.Flat.iff_lTensor_injective'];intro I;have : Subsingleton (torMod R₁ S₁ (R₁ ⧸ I) 1):=q12 (R₁ ⧸ I)
 obtain ⟨δ,h1,_,_⟩:=horseshoe_tor_les S₁ I.subtype I.mkQ
  Subtype.val_injective (Submodule.mkQ_surjective I)
  (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
 rw [injective_iff_map_eq_zero];intro t ht
 have h0:torMap S₁ I.subtype 0 ((torZeroEquiv R₁ S₁ I).symm t)=0:=by
  apply (torZeroEquiv R₁ S₁ R₁).injective;rw [torZeroEquiv_naturality,LinearEquiv.apply_symm_apply,map_zero];exact ht
 obtain ⟨w,hw⟩:=(h1 0 _).mp h0;rw [Subsingleton.elim w 0,map_zero] at hw;exact (torZeroEquiv R₁ S₁ I).symm.injective (hw.symm.trans (map_zero _).symm)
lemma flat_congr {R₀ S₀ A B:Type u} [CommRing R₀] [CommRing S₀]
  [CommRing A] [CommRing B] [Algebra R₀ S₀] [Algebra A B] [Module.Flat A B]
  (eA:R₀ ≃+* A) (eB:S₀ ≃+* B)
  (q1:∀ r:R₀,eB (algebraMap R₀ S₀ r)=algebraMap A B (eA r)) :
  Module.Flat R₀ S₀ := by
 rw [Module.Flat.iff_lTensor_injective'];intro I;let IA:Ideal A:=I.map eA.toRingHom;have q0:Injective (LinearMap.lTensor B IA.subtype):=Module.Flat.lTensor_preserves_injective_linearMap IA.subtype Subtype.val_injective;let : Module R₀ IA:=Module.compHom IA eA.toRingHom;let : Module R₀ (B ⊗[A] IA):=Module.compHom (B ⊗[A] IA) eA.toRingHom
 let : Module A (S₀ ⊗[R₀] I):=Module.compHom (S₀ ⊗[R₀] I) eA.symm.toRingHom;let : Module R₀ (B ⊗[A] A):=Module.compHom (B ⊗[A] A) eA.toRingHom
 let eI:I ≃ₗ[R₀] IA :=
  {
   toFun:=fun x=>⟨eA x.1,mem_map_of_mem eA.toRingHom x.2⟩
   invFun:=fun y=>⟨eA.symm y.1,by
    obtain ⟨a,ha,hay⟩:=(mem_map_iff_of_surjective eA.toRingHom eA.surjective).mp y.2;have : eA.symm y.1=a:=eA.injective (by simpa using hay.symm)
    exact this▸ha⟩
   map_add':=fun _ _=>Subtype.ext (map_add eA _ _)
   map_smul':=fun r x=>Subtype.ext (map_mul eA r x.1)
   left_inv:=fun _=>Subtype.ext (eA.symm_apply_apply _)
   right_inv:=fun _=>Subtype.ext (eA.apply_symm_apply _) }
 let Φ₁ : (S₀ ⊗[R₀] I) →ₗ[R₀] (B ⊗[A] IA) :=
  TensorProduct.lift
   {
    toFun:=fun s0 =>
     {
      toFun:=fun x=>eB s0 ⊗ₜ[A] eI x
      map_add':=fun x₁ x₂=>by rw [map_add,tmul_add]
      map_smul':=fun r0 x=>by
       rw [RingHom.id_apply,map_smul eI]
       exact TensorProduct.tmul_smul (eA r0) (eB s0) (eI x) }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro x;exact (congrArg (· ⊗ₜ[A] eI x) (map_add eB s₁ s₂)).trans (add_tmul _ _ _)
    map_smul':=fun r0 s0=>by
     apply LinearMap.ext;intro x;change eB (r0•s0) ⊗ₜ[A] eI x=eA r0•(eB s0 ⊗ₜ[A] eI x);rw [Algebra.smul_def,map_mul,q1,← Algebra.smul_def]
     exact smul_tmul' (eA r0) (eB s0) (eI x) }
 let Ψ₁ : (B ⊗[A] IA) →ₗ[A] (S₀ ⊗[R₀] I) :=
  TensorProduct.lift
   {
    toFun:=fun b =>
     {
      toFun:=fun y=>eB.symm b ⊗ₜ[R₀] eI.symm y
      map_add':=fun y₁ y₂=>by rw [map_add,tmul_add]
      map_smul':=fun a y=>by
       have hsm:eI.symm (a•y)=eA.symm a•eI.symm y:=by
        apply Subtype.ext;exact map_mul eA.symm a y.1
       change eB.symm b ⊗ₜ[R₀] eI.symm (a•y)=eA.symm a•(eB.symm b ⊗ₜ[R₀] eI.symm y);rw [hsm]
       exact TensorProduct.tmul_smul (eA.symm a) (eB.symm b) (eI.symm y) }
    map_add':=fun b₁ b₂=>by
     apply LinearMap.ext;intro y;exact (congrArg (· ⊗ₜ[R₀] eI.symm y) (map_add eB.symm b₁ b₂)).trans (add_tmul _ _ _)
    map_smul':=fun a b=>by
     apply LinearMap.ext;intro y;change eB.symm (a•b) ⊗ₜ[R₀] eI.symm y=eA.symm a•(eB.symm b ⊗ₜ[R₀] eI.symm y)
     have hfa:eB.symm (algebraMap A B a)=algebraMap R₀ S₀ (eA.symm a):=by
      apply eB.injective;rw [eB.apply_symm_apply,q1,eA.apply_symm_apply]
     rw [Algebra.smul_def,map_mul,hfa,← Algebra.smul_def]
     exact smul_tmul' (eA.symm a) (eB.symm b) (eI.symm y) }
 have hΨΦ : ∀ t:S₀ ⊗[R₀] I,Ψ₁ (Φ₁ t)=t:=fun t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul s0 x =>
   change eB.symm (eB s0) ⊗ₜ[R₀] eI.symm (eI x)=s0 ⊗ₜ[R₀] x;rw [eB.symm_apply_apply,eI.symm_apply_apply]
  | add t₁ t₂ ih₁ ih₂=>rw [map_add,map_add,ih₁,ih₂]
 let Φ₂ : (S₀ ⊗[R₀] R₀) →ₗ[R₀] (B ⊗[A] A) :=
  TensorProduct.lift
   {
    toFun:=fun s0 =>
     {
      toFun:=fun r0=>eB s0 ⊗ₜ[A] eA r0
      map_add':=fun x₁ x₂=>by rw [map_add,tmul_add]
      map_smul':=fun r x=>by
       change eB s0 ⊗ₜ[A] eA (r*x)=eA r•(eB s0 ⊗ₜ[A] eA x);rw [map_mul,← smul_eq_mul]
       exact TensorProduct.tmul_smul (eA r) (eB s0) (eA x) }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro x;exact (congrArg (· ⊗ₜ[A] eA x) (map_add eB s₁ s₂)).trans (add_tmul _ _ _)
    map_smul':=fun r s0=>by
     apply LinearMap.ext;intro x;change eB (r•s0) ⊗ₜ[A] eA x=eA r•(eB s0 ⊗ₜ[A] eA x);rw [Algebra.smul_def,map_mul,q1,← Algebra.smul_def]
     exact smul_tmul' (eA r) (eB s0) (eA x) }
 have hsq:∀ t:S₀ ⊗[R₀] I,Φ₂ (LinearMap.lTensor S₀ I.subtype t)=LinearMap.lTensor B IA.subtype (Φ₁ t):=fun t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul s0 x=>rfl
  | add t₁ t₂ ih₁ ih₂=>rw [map_add,map_add,map_add,map_add,ih₁,ih₂]
 intro t₁ t₂ ht
 have h1:LinearMap.lTensor B IA.subtype (Φ₁ t₁)=LinearMap.lTensor B IA.subtype (Φ₁ t₂):=by
  rw [← hsq,← hsq,ht]
 have h2 : Φ₁ t₁ = Φ₁ t₂ := q0 h1;rw [← hΨΦ t₁,← hΨΦ t₂,h2]
private lemma flat_of_injective_dvr {V D:Type u} [CommRing V] [IsDomain V]
  [IsDiscreteValuationRing V] [CommRing D] [IsDomain D] [Algebra V D]
  (q0:Injective (algebraMap V D)) : Module.Flat V D:=by
 rw [IsDedekindDomain.flat_iff_torsion_eq_bot,← Submodule.isTorsionFree_iff_torsion_eq_bot]
 exact Module.IsTorsionFree.of_smul_eq_zero fun {v d} hvd=>by
  rw [Algebra.smul_def,mul_eq_zero] at hvd
  exact hvd.imp (fun hv=>q0 (hv.trans (map_zero _).symm)) id
lemma flat_ps {A B:Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
  (f:A →+* B) (q4:∀ a∈maximalIdeal A,f a∈maximalIdeal B)
  (q5:letI : Algebra A B:=f.toAlgebra;Module.Flat A B) :
  letI : Algebra (PowerSeries A) (PowerSeries B):=(PowerSeries.map f).toAlgebra
  Module.Flat (PowerSeries A) (PowerSeries B):=by
 let : Algebra A B:=f.toAlgebra;let : Algebra (PowerSeries A) (PowerSeries B):=(PowerSeries.map f).toAlgebra;have : Module.Flat A B:=q5
 have q3:algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X ∈
   maximalIdeal (PowerSeries B):=by
  change PowerSeries.map f PowerSeries.X∈maximalIdeal (PowerSeries B);rw [PowerSeries.map_X];exact ps_X_mem_max
 have q1:∀ (C:Type u) [CommRing C],IsSMulRegular (PowerSeries C) (PowerSeries.X:PowerSeries C):=by
  intro C _ a b hab;ext k;have hk:=congrArg (PowerSeries.coeff (k+1)) hab;simpa [smul_eq_mul,PowerSeries.coeff_succ_X_mul] using hk
 have q7:IsSMulRegular (PowerSeries B) (algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X):=by
  change IsSMulRegular (PowerSeries B) (PowerSeries.map f PowerSeries.X);rw [PowerSeries.map_X];exact q1 B
 refine flat_of_regular_reduction PowerSeries.X q3 (q1 A) q7 ?_
 have q0:∀ (C:Type u) [CommRing C],RingHom.ker (PowerSeries.constantCoeff (R:=C))=span {(PowerSeries.X:PowerSeries C)}:=by
  intro C _
  refine le_antisymm ?_ ?_
  ·
   intro F hF;rw [RingHom.mem_ker] at hF
   have h1:=mem_span_X_pow 1 F (fun i hi=>by
    have hi0:i=0:=by omega
    subst hi0;simpa using hF)
   simpa using h1
  · rw [span_singleton_le_iff_mem,RingHom.mem_ker,PowerSeries.constantCoeff_X]
 let eA:(PowerSeries A⧸span {(PowerSeries.X:PowerSeries A)}) ≃+* A :=
  (Ideal.quotEquivOfEq (q0 A).symm).trans
   (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
 have q2:span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X} = span {(PowerSeries.X:PowerSeries B)}:=by
  change span {PowerSeries.map f PowerSeries.X} = _;rw [PowerSeries.map_X]
 let eB:(PowerSeries B⧸span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X}) ≃+* B :=
  (Ideal.quotEquivOfEq q2).trans
   ((Ideal.quotEquivOfEq (q0 B).symm).trans
    (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj))
 let R₀ := PowerSeries A⧸span {(PowerSeries.X:PowerSeries A)};let S₀ := PowerSeries B⧸span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X}
 let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {PowerSeries.X})
  ((Ideal.Quotient.mk _).comp (algebraMap (PowerSeries A) (PowerSeries B)))
  (fun a ha=>by
   obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
   exact Ideal.mul_mem_right _ _ (subset_span rfl))
 let : Algebra R₀ S₀ := f₀.toAlgebra
 have q6:∀ r0:R₀,eB (algebraMap R₀ S₀ r0)=algebraMap A B (eA r0):=fun r0=>by
  obtain ⟨F,rfl⟩:=Ideal.Quotient.mk_surjective r0;change PowerSeries.constantCoeff (PowerSeries.map f F)=f (PowerSeries.constantCoeff F);rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
 exact flat_congr eA eB q6
lemma flat_iter_dvr {V D:Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
  (f:V →+* D) (p:V) (hp:maximalIdeal V=span {p})
  (q0:f p∈maximalIdeal D) (q1:f p≠0) :
  ∀ n : ℕ,
   letI : Algebra (IterPS V n) (IterPS D n):=(iterMap f n).toAlgebra
   Module.Flat (IterPS V n) (IterPS D n):=by
 have q2:∀ v∈maximalIdeal V,f v∈maximalIdeal D:=fun v hv=>by
  rw [hp,mem_span_singleton] at hv;obtain ⟨a,rfl⟩:=hv;rw [map_mul];exact (maximalIdeal D).mul_mem_right _ q0
 have q3:Injective f:=by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  obtain ⟨v,hv_ker,hv_ne⟩ : ∃ v∈RingHom.ker f,v≠0:=by
   by_contra h;push Not at h
   exact hker (le_antisymm (fun x hx=>h x hx) bot_le)
  obtain ⟨k,u,hv_eq⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv_ne
   ((IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr hp)
  rw [hv_eq,RingHom.mem_ker,map_mul,map_pow] at hv_ker
  have q4:f u≠0:=fun h0=>by
   have h1:f (u*u⁻¹)=0:=by rw [map_mul,h0,zero_mul]
   rw [Units.mul_inv,map_one] at h1;exact one_ne_zero h1
  exact (mul_ne_zero q4 (pow_ne_zero k q1)) hv_ker
 intro n
 induction n with
 | zero =>
  dsimp only [IterPS,iterMap];let : Algebra V D:=f.toAlgebra;exact flat_of_injective_dvr q3
 | succ n ih =>
  exact flat_ps (iterMap f n) (fun a ha=>iterMap_mem_max q2 n ha) ih
end TorAndFlatness

end Serre
end

end SerrePositiveModulesAux
