import Conjectures.MathEncyclopedia.SerrePositiveModules.Resolutions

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

lemma exists_ltSeries_of_krullDim_eq_natCast {α : Type*} [Preorder α] {n : ℕ}
    (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ c : LTSeries α, c.length = n := by
  have hne : Nonempty α := by
    rw [← Order.krullDim_ne_bot_iff, h]
    exact WithBot.coe_ne_bot
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact ⟨RelSeries.singleton _ a, rfl⟩
  | succ k =>
    by_contra hno
    push Not at hno
    have hle : Order.krullDim α ≤ (k : WithBot ℕ∞) := by
      rw [Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun c => ?_
      have hc_le : (c.length : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries α => (s.length : ℕ∞)) c)
      have hc_nat : c.length ≤ k + 1 := by exact_mod_cast hc_le
      have hc_lt : c.length < k + 1 := lt_of_le_of_ne hc_nat (hno c)
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hc_lt)
    rw [h] at hle
    have : k + 1 ≤ k := by exact_mod_cast hle
    omega
lemma ringKrullDim_quotient_eq_natCast {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ n : ℕ, ringKrullDim (R ⧸ I) = (n : WithBot ℕ∞) := by
  have hle : ringKrullDim (R ⧸ I) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_quotient_le I).trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hne_bot : ringKrullDim (R ⧸ I) ≠ ⊥ := by
    intro hbot
    have hnn := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I)
    rw [hbot] at hnn
    exact absurd hnn (by decide)
  cases h : ringKrullDim (R ⧸ I) with
  | bot => exact absurd h hne_bot
  | coe e =>
    cases e with
    | top =>
      rw [h] at hle
      have htop : (⊤ : ℕ∞) ≤ ((maximalIdeal R).spanFinrank : ℕ∞) := WithBot.coe_le_coe.mp hle
      exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    | coe n =>
      exact ⟨n, rfl⟩
lemma exists_prime_ge_with_ringKrullDim_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ (P : Ideal R) (_ : P.IsPrime), I ≤ P ∧ ringKrullDim (R ⧸ P) = ringKrullDim (R ⧸ I) := by
  obtain ⟨n, hn⟩ := ringKrullDim_quotient_eq_natCast I hI
  have hkd : Order.krullDim (PrimeSpectrum.zeroLocus (I : Set R)) = (n : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient, hn]
  obtain ⟨c, hc⟩ := exists_ltSeries_of_krullDim_eq_natCast hkd
  let P : Ideal R := c.head.1.asIdeal
  have hIP : I ≤ P := fun x hx => c.head.2 hx
  refine ⟨P, c.head.1.isPrime, hIP, le_antisymm ?_ ?_⟩
  · exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIP)
  · rw [hn, ringKrullDim_quotient, Order.krullDim]
    let c' : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)) :=
      { length := c.length
        toFun := fun i => ⟨(c i).1, by
          simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
          exact c.monotone (Fin.zero_le i)⟩
        step := fun i => c.step i }
    have hge : (c'.length : WithBot ℕ∞) ≤
        ⨆ s : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)), (s.length : WithBot ℕ∞) :=
      le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)) =>
        (s.length : WithBot ℕ∞)) c'
    simpa [c', hc] using hge
section BasicIterPowerSeries
abbrev IterPS (C:Type u) : ℕ → Type u
 | 0=>C
 | n+1=>PowerSeries (IterPS C n)
noncomputable instance instCommRingIterPowerSeries (C:Type u) [CommRing C] :
  ∀ n : ℕ,CommRing (IterPS C n)
 | 0=>inferInstanceAs (CommRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n
  inferInstanceAs (CommRing (PowerSeries (IterPS C n)))
noncomputable instance instIsLocalRingIterPowerSeries (C:Type u) [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,IsLocalRing (IterPS C n)
 | 0=>inferInstanceAs (IsLocalRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsLocalRingIterPowerSeries C n
  inferInstanceAs (IsLocalRing (PowerSeries (IterPS C n)))
instance instIsNoetherianRingIterPowerSeries (C:Type u) [CommRing C] [IsNoetherianRing C] :
  ∀ n : ℕ,IsNoetherianRing (IterPS C n)
 | 0=>inferInstanceAs (IsNoetherianRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsNoetherianRingIterPowerSeries C n
  inferInstanceAs (IsNoetherianRing (PowerSeries (IterPS C n)))
instance instIsDomainIterPowerSeries (C:Type u) [CommRing C] [IsDomain C] :
  ∀ n : ℕ,IsDomain (IterPS C n)
 | 0=>inferInstanceAs (IsDomain C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsDomainIterPowerSeries C n
  inferInstanceAs (IsDomain (PowerSeries (IterPS C n)))
lemma mem_ps_max {A:Type*} [CommRing A] [IsLocalRing A]
  (f:PowerSeries A) :
  f∈maximalIdeal (PowerSeries A)↔PowerSeries.constantCoeff f∈maximalIdeal A:=by
 simp only [mem_maximalIdeal,mem_nonunits_iff,PowerSeries.isUnit_iff_constantCoeff]
lemma ps_X_mem_max {A:Type*} [CommRing A] [IsLocalRing A] :
  (PowerSeries.X:PowerSeries A)∈maximalIdeal (PowerSeries A):=by
 rw [mem_ps_max,PowerSeries.constantCoeff_X];exact (maximalIdeal A).zero_mem
lemma ps_map_max_const {A:Type*} [CommRing A] [IsLocalRing A] :
  (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff=maximalIdeal A:=by
 refine le_antisymm ?_ ?_
 ·
  rw [map_le_iff_le_comap];intro f hf;exact (mem_ps_max f).mp hf
 ·
  intro a ha
  have hCa:PowerSeries.C a∈maximalIdeal (PowerSeries A):=by
   rw [mem_ps_max,PowerSeries.constantCoeff_C];exact ha
  have:=mem_map_of_mem PowerSeries.constantCoeff hCa;simpa using this
lemma mem_span_X_pow {A:Type*} [CommRing A] :
  ∀ (k : ℕ) (f:PowerSeries A),(∀ i < k,PowerSeries.coeff i f=0)→f∈span {(PowerSeries.X:PowerSeries A) ^ k}:=by
 intro k
 induction k with
 | zero =>
  intro f _;simp
 | succ k ih =>
  intro f hf
  have hf0:PowerSeries.constantCoeff f=0:=by
   have:=hf 0 (Nat.succ_pos k);simpa using this
  let g:PowerSeries A:=PowerSeries.mk fun i=>PowerSeries.coeff (i+1) f
  have hfg:f=PowerSeries.X*g:=by
   ext i
   cases i with
   | zero=>simpa using hf0
   | succ i =>
    rw [PowerSeries.coeff_succ_X_mul];simp [g]
  have hg:∀ i < k,PowerSeries.coeff i g=0:=fun i hi=>by
   simp only [g,PowerSeries.coeff_mk];exact hf (i+1) (Nat.succ_lt_succ hi)
  obtain ⟨q,hq⟩:=mem_span_singleton.mp (ih g hg);rw [mem_span_singleton]
  refine ⟨q,?_⟩
  rw [hfg,hq,pow_succ'];ring
lemma pow_mono {A:Type*} [CommRing A] {I J:Ideal A} (h:I ≤ J) (k : ℕ) :
  I ^ k ≤ J ^ k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h
lemma ps_mem_max_pow {A:Type*} [CommRing A] [IsLocalRing A] :
  ∀ (k : ℕ) (f:PowerSeries A),
   f∈maximalIdeal (PowerSeries A) ^ k↔∀ i < k,PowerSeries.coeff i f∈maximalIdeal A ^ (k - i):=by
 intro k
 induction k with
 | zero =>
  intro f;simp
 | succ k ih =>
  intro f;constructor
  ·
   intro hf;rw [pow_succ] at hf
   refine Submodule.mul_induction_on hf ?_ ?_
   ·
    intro a ha b hb i hi;rw [PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2:p.2=0
    ·
     have hp1:p.1=i:=by omega
     rw [hp1,hp2]
     have hb0:PowerSeries.coeff 0 b∈maximalIdeal A:=by
      have:=(mem_ps_max b).mp hb;simpa using this
     by_cases hik:i < k
     ·
      have ha1:PowerSeries.coeff i a∈maximalIdeal A ^ (k - i):=(ih a).mp ha i hik;have q12:=mul_mem_mul ha1 hb0
      have q11:k+1 - i=(k - i)+1:=by omega
      rw [q11,pow_succ];exact q12
     ·
      have q7:i=k:=by omega
      rw [q7]
      have q11:k+1 - k=1:=by omega
      rw [q11,pow_one];exact (maximalIdeal A).mul_mem_left _ hb0
    ·
     have q5:p.1 < k:=by omega
     have ha1:PowerSeries.coeff p.1 a∈maximalIdeal A ^ (k - p.1):=(ih a).mp ha p.1 q5
     have hle:k+1 - i ≤ k - p.1:=by omega
     exact (maximalIdeal A ^ (k+1 - i)).mul_mem_right _ (pow_le_pow_right hle ha1)
   ·
    intro a b ha hb i hi;rw [map_add];exact Ideal.add_mem _ (ha i hi) (hb i hi)
  ·
   intro hf;let q10:PowerSeries A := ∑ i∈Finset.range (k+1),PowerSeries.C (PowerSeries.coeff i f)*PowerSeries.X ^ i
   have q0:q10∈maximalIdeal (PowerSeries A) ^ (k+1):=by
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi;have hci:PowerSeries.coeff i f∈maximalIdeal A ^ (k+1 - i):=hf i hi
    have q4:PowerSeries.C (PowerSeries.coeff i f) ∈
      maximalIdeal (PowerSeries A) ^ (k+1 - i):=by
     have hle:(maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A):=by
      rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,mem_ps_max,PowerSeries.constantCoeff_C];exact ha
     have q3:((maximalIdeal A).map PowerSeries.C) ^ (k+1 - i) ≤ maximalIdeal (PowerSeries A) ^ (k+1 - i):=pow_mono hle _;rw [← Ideal.map_pow] at q3;exact q3 (mem_map_of_mem PowerSeries.C hci)
    have q6:(PowerSeries.X:PowerSeries A) ^ i∈maximalIdeal (PowerSeries A) ^ i:=Ideal.pow_mem_pow ps_X_mem_max i;have q12:=mul_mem_mul q4 q6;rw [← pow_add,Nat.sub_add_cancel (by omega)] at q12;exact q12
   have q1:∀ i < k+1,PowerSeries.coeff i (f - q10)=0:=fun i hi=>by
    rw [map_sub,map_sum]
    have q13 : ∑ j∈Finset.range (k+1),PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f)*PowerSeries.X ^ j)=PowerSeries.coeff i f:=by
     rw [Finset.sum_eq_single i]
     · rw [PowerSeries.coeff_C_mul_X_pow,if_pos rfl]
     ·
      intro j _ hji;rw [PowerSeries.coeff_C_mul_X_pow,if_neg (Ne.symm hji)]
     ·
      intro hni;exact absurd (Finset.mem_range.mpr hi) hni
    rw [q13,sub_self]
   have q2:f - q10∈maximalIdeal (PowerSeries A) ^ (k+1):=by
    have q8:=mem_span_X_pow (k+1) (f - q10) q1
    have hle:span {(PowerSeries.X:PowerSeries A) ^ (k+1)} ≤ maximalIdeal (PowerSeries A) ^ (k+1):=by
     rw [span_singleton_le_iff_mem];exact Ideal.pow_mem_pow ps_X_mem_max (k+1)
    exact hle q8
   have q9:f=q10+(f - q10):=by ring
   rw [q9];exact Ideal.add_mem _ q0 q2
lemma ps_complete {A:Type*} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] :
  IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A):=by
 refine { haus' := ?_,prec' := ?_ }
 ·
  intro f hf;ext i
  refine IsHausdorff.haus' (I:=maximalIdeal A) (M:=A) (PowerSeries.coeff i f) fun r => ?_
  rw [SModEq.zero,smul_eq_mul,mul_top];have hfi:=hf (i+r+1);rw [SModEq.zero,smul_eq_mul,mul_top] at hfi;have q4:=(ps_mem_max_pow (i+r+1) f).mp hfi i (by omega)
  have hle:r ≤ i+r+1 - i:=by omega
  exact pow_le_pow_right hle q4
 ·
  intro seq hseq
  have q0:∀ (i : ℕ) {a b : ℕ},a ≤ b →
    PowerSeries.coeff i (seq (a+i+1)) ≡ PowerSeries.coeff i (seq (b+i+1))
     [SMOD (maximalIdeal A ^ a•(⊤ : Submodule A A))]:=by
   intro i a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top,← map_sub];have h1:=hseq (show a+i+1 ≤ b+i+1 by omega);rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h1;have h2:=(ps_mem_max_pow (a+i+1) _).mp h1 i (by omega)
   have hle:a ≤ a+i+1 - i:=by omega
   exact pow_le_pow_right hle h2
  let q2 : ℕ → A:=fun i =>
   (IsPrecomplete.prec' (I:=maximalIdeal A) (M:=A)
    (fun a=>PowerSeries.coeff i (seq (a+i+1))) (q0 i)).choose
  have q1:∀ i a,PowerSeries.coeff i (seq (a+i+1)) - q2 i∈maximalIdeal A ^ a:=fun i a=>by
   have h:=(IsPrecomplete.prec' (I:=maximalIdeal A) (M:=A)
    (fun a=>PowerSeries.coeff i (seq (a+i+1))) (q0 i)).choose_spec a
   rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h;exact h
  let L:PowerSeries A:=PowerSeries.mk q2
  refine ⟨L,fun k => ?_⟩
  rw [SModEq.sub_mem,smul_eq_mul,mul_top,ps_mem_max_pow];intro i hi;rw [map_sub]
  have h1:PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k+i+1)) ∈
    maximalIdeal A ^ (k - i):=by
   rw [← map_sub];have hk:=hseq (show k ≤ k+i+1 by omega);rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hk;exact (ps_mem_max_pow k _).mp hk i hi
  have h2:PowerSeries.coeff i (seq (k+i+1)) - PowerSeries.coeff i L ∈
    maximalIdeal A ^ (k - i):=by
   simp only [L,PowerSeries.coeff_mk];exact pow_le_pow_right (Nat.sub_le k i) (q1 i k)
  have q3:PowerSeries.coeff i (seq k) - PowerSeries.coeff i L=(PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k+i+1)))+(PowerSeries.coeff i (seq (k+i+1)) - PowerSeries.coeff i L):=by ring
  rw [q3];exact Ideal.add_mem _ h1 h2
lemma ps_regular_dim {A:Type*} [CommRing A] [IsRegularLocalRing A] :
  IsRegularLocalRing (PowerSeries A) ∧
   ringKrullDim (PowerSeries A)=ringKrullDim A+1:=by
 have q5:ringKrullDim A=((maximalIdeal A).spanFinrank:WithBot ℕ∞):=((isRegularLocalRing_iff A).mp ‹IsRegularLocalRing A›).symm
 have q1:(maximalIdeal (PowerSeries A)).spanFinrank ≤ (maximalIdeal A).spanFinrank+1:=by
  have h1:=PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
   (I:=maximalIdeal (PowerSeries A)) ps_X_mem_max
  rwa [ps_map_max_const] at h1
 have q4:((maximalIdeal A).spanFinrank+1 : ℕ) ≤ ringKrullDim (PowerSeries A):=by
  have h1:=ringKrullDim_succ_le_ringKrullDim_powerseries (R:=A);rw [q5] at h1;simpa [Nat.cast_add,Nat.cast_one] using h1
 have q0:((maximalIdeal (PowerSeries A)).spanFinrank:WithBot ℕ∞) ≤
   ringKrullDim (PowerSeries A) :=
  (Nat.cast_le.mpr q1).trans q4
 have q6:IsRegularLocalRing (PowerSeries A):=IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ q0
 refine ⟨q6,?_⟩
 have q2:ringKrullDim (PowerSeries A) ≤ ((maximalIdeal A).spanFinrank+1 : ℕ):=(ringKrullDim_le_spanFinrank_maximalIdeal (PowerSeries A)).trans (Nat.cast_le.mpr q1);have q3:ringKrullDim (PowerSeries A)=((maximalIdeal A).spanFinrank+1 : ℕ):=le_antisymm q2 q4;rw [q3,q5];push_cast;rfl
instance instIsAdicCompleteIterPowerSeries (C:Type u) [CommRing C] [IsLocalRing C]
  [IsAdicComplete (maximalIdeal C) C] :
  ∀ n : ℕ,IsAdicComplete (maximalIdeal (IterPS C n)) (IterPS C n)
 | 0=>inferInstanceAs (IsAdicComplete (maximalIdeal C) C)
 | n+1 =>
  let _:=instIsAdicCompleteIterPowerSeries C n
  ps_complete
instance instIsRegularLocalRingIterPowerSeries (C:Type u) [CommRing C] [IsRegularLocalRing C] :
  ∀ n : ℕ,IsRegularLocalRing (IterPS C n)
 | 0=>inferInstanceAs (IsRegularLocalRing C)
 | n+1 =>
  let _:=instIsRegularLocalRingIterPowerSeries C n
  (ps_regular_dim (A:=IterPS C n)).1
lemma iter_regular_dim (C:Type u) [CommRing C] [IsRegularLocalRing C] :
  ∀ n : ℕ,ringKrullDim (IterPS C n)=ringKrullDim C+(n:WithBot ℕ∞)
 | 0=>by
  change ringKrullDim C=ringKrullDim C+(0:WithBot ℕ∞);simp
 | n+1=>by
  have h1:=(ps_regular_dim (A:=IterPS C n)).2;have h2:=iter_regular_dim C n;change ringKrullDim (PowerSeries (IterPS C n))=_;rw [h1,h2];push_cast;rw [add_assoc]
lemma ps_eval {A R:Type*} [CommRing A] [IsLocalRing A]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (f:A →+* R) (q9:∀ a∈maximalIdeal A,f a∈maximalIdeal R)
  {x:R} (hx:x∈maximalIdeal R) :
  ∃ f':PowerSeries A →+* R,(∀ a:A,f' (PowerSeries.C a)=f a)∧f' PowerSeries.X=x∧(∀ u∈maximalIdeal (PowerSeries A),f' u∈maximalIdeal R):=by
 let mk:(n : ℕ)→R →+* R⧸maximalIdeal R ^ n:=fun n=>Ideal.Quotient.mk _
 let q12:(n : ℕ)→PowerSeries A→R⧸maximalIdeal R ^ n:=fun n F =>
  ∑ i∈Finset.range n,mk n (f (PowerSeries.coeff i F)*x ^ i)
 have hxn:∀ n i,n ≤ i→mk n (x ^ i)=0:=fun n i hni=>by
  rw [Ideal.Quotient.eq_zero_iff_mem];exact pow_le_pow_right hni (Ideal.pow_mem_pow hx i)
 let g:(n : ℕ)→PowerSeries A →+* R⧸maximalIdeal R ^ n:=fun n =>
  {
   toFun:=q12 n
   map_zero':=by simp [q12]
   map_add':=fun F G=>by
    simp only [q12,map_add,add_mul,Finset.sum_add_distrib]
   map_one':=by
    cases n with
    | zero =>
     have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
      rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
     exact Subsingleton.elim _ _
    | succ n =>
     dsimp only [q12];rw [Finset.sum_eq_single 0]
     · simp
     ·
      intro i _ hi0;simp [PowerSeries.coeff_one,hi0]
     ·
      intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
   map_mul':=fun F G=>by
    dsimp only [q12]
    have q15 : ∑ i∈Finset.range n,mk n (f (PowerSeries.coeff i (F*G))*x ^ i) =
      ∑ i∈Finset.range n,∑ p∈Finset.HasAntidiagonal.antidiagonal i,mk n (f (PowerSeries.coeff p.1 F)*x ^ p.1)*mk n (f (PowerSeries.coeff p.2 G)*x ^ p.2):=by
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul,map_sum]
     refine Finset.sum_congr rfl fun p hp => ?_
     rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp;rw [← map_mul,← hp,pow_add];congr 1;rw [map_mul];ring
    rw [q15,Finset.sum_mul];simp_rw [Finset.mul_sum]
    have q6 : ∑ a∈Finset.range n,∑ b∈Finset.range n,mk n (f (PowerSeries.coeff a F)*x ^ a)*mk n (f (PowerSeries.coeff b G)*x ^ b) =
      ∑ p∈(Finset.range n ×ˢ Finset.range n).filter (fun p=>p.1+p.2 < n),mk n (f (PowerSeries.coeff p.1 F)*x ^ p.1)*mk n (f (PowerSeries.coeff p.2 G)*x ^ p.2):=by
     rw [← Finset.sum_product']
     symm
     refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
     have hge:n ≤ p.1+p.2:=by
      by_contra hlt
      push Not at hlt
      exact hpnot (Finset.mem_filter.mpr ⟨hp,hlt⟩)
     rw [← map_mul]
     have q5:(f (PowerSeries.coeff p.1 F)*x ^ p.1)*(f (PowerSeries.coeff p.2 G)*x ^ p.2)=(f (PowerSeries.coeff p.1 F)*f (PowerSeries.coeff p.2 G))*x ^ (p.1+p.2):=by
      rw [pow_add];ring
     rw [q5,map_mul,hxn n (p.1+p.2) hge,mul_zero]
    rw [q6];rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _=>q.2) ?_ ?_ ?_ ?_
    ·
     intro q hq;rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal] at hq;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range];exact ⟨⟨by omega,by omega⟩,by omega⟩
    ·
     intro q1 hq1 q2 hq2 heq;rw [Finset.mem_sigma,Finset.HasAntidiagonal.mem_antidiagonal] at hq1 hq2
     refine Sigma.ext ?_ (heq_of_eq heq)
     rw [← hq1.2,← hq2.2,heq]
    ·
     intro p hp;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hp
     refine ⟨⟨p.1+p.2,p⟩,?_,rfl⟩
     rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal];exact ⟨hp.2,rfl⟩
    · intro _ _;rfl }
 have q0:∀ n F,Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (g (n+1) F)=g n F:=by
  intro n F;change Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (q12 (n+1) F)=q12 n F;dsimp only [q12];rw [Finset.sum_range_succ,map_add,map_sum]
  have q11:Ideal.Quotient.factor (pow_le_pow_right n.le_succ)
    (mk (n+1) (f (PowerSeries.coeff n F)*x ^ n))=0:=by
   change mk n (f (PowerSeries.coeff n F)*x ^ n)=0;rw [map_mul,hxn n n le_rfl,mul_zero]
  rw [q11,add_zero];rfl
 let q8:PowerSeries A → ℕ → R:=fun F n =>
  ∑ i∈Finset.range n,f (PowerSeries.coeff i F)*x ^ i
 have q4:∀ F n,mk n (q8 F n)=g n F:=fun F n=>by
  simp [q8,g,q12,mk]
 have q7:∀ F {a b : ℕ},a ≤ b→q8 F a ≡ q8 F b [SMOD (maximalIdeal R ^ a•(⊤ : Submodule R R))]:=by
  intro F a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero];change mk a (q8 F a)=mk a (q8 F b);rw [q4 F a]
  have q14:∀ {u v : ℕ} (huv:u ≤ v),Ideal.Quotient.factor (pow_le_pow_right huv) (g v F)=g u F:=by
   intro u v huv
   induction v,huv using Nat.le_induction with
   | base=>simp
   | succ v huv ih =>
    rw [← Ideal.Quotient.factor_comp_apply (pow_le_pow_right v.le_succ)
     (pow_le_pow_right huv),q0,ih]
  rw [← q14 hab,← q4 F b];rfl
 let toF:PowerSeries A→R:=fun F =>
  (IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q8 F) (q7 F)).choose
 have q3:∀ F n,mk n (toF F)=g n F:=fun F n=>by
  have hL:=(IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q8 F) (q7 F)).choose_spec n;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hL;have q13:mk n (q8 F n - toF F)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hL;rw [map_sub,sub_eq_zero,q4 F n] at q13;exact q13.symm
 let f':PowerSeries A →+* R :=
  {
   toFun:=toF
   map_one':=by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 1 - 1) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF 1) - mk n 1=0;rw [q3,map_one,map_one,sub_self]
   map_zero':=by
    refine IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 0) fun n => ?_
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem];change mk n (toF 0)=0;rw [q3,map_zero]
   map_add':=fun F G=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R)
     (toF (F+G) - (toF F+toF G)) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_add];change mk n (toF (F+G)) - (mk n (toF F)+mk n (toF G))=0;rw [q3,q3,q3,map_add,sub_self]
   map_mul':=fun F G=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R)
     (toF (F*G) - toF F*toF G) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul];change mk n (toF (F*G)) - mk n (toF F)*mk n (toF G)=0
    rw [q3,q3,q3,map_mul,sub_self] }
 refine ⟨f',?_,?_,?_⟩
 ·
  intro a
  refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (f' (PowerSeries.C a) - f a) fun n => ?_)
  rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF (PowerSeries.C a)) - mk n (f a)=0;rw [q3]
  cases n with
  | zero =>
   have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
    rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
   exact Subsingleton.elim _ _
  | succ n =>
   change q12 (n+1) (PowerSeries.C a) - mk (n+1) (f a)=0;dsimp only [q12];rw [Finset.sum_eq_single 0]
   · simp
   ·
    intro i _ hi0;simp [PowerSeries.coeff_C,hi0]
   ·
    intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
 ·
  refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (f' PowerSeries.X - x) fun n => ?_)
  rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF PowerSeries.X) - mk n x=0;rw [q3]
  cases n with
  | zero =>
   have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
    rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
   exact Subsingleton.elim _ _
  | succ n =>
   cases n with
   | zero =>
    change q12 1 PowerSeries.X - mk 1 x=0
    have hmx:mk 1 x=0:=by
     rw [Ideal.Quotient.eq_zero_iff_mem,pow_one];exact hx
    simp [q12,hmx]
   | succ n =>
    change q12 (n+2) PowerSeries.X - mk (n+2) x=0;dsimp only [q12];rw [Finset.sum_eq_single 1]
    · simp
    ·
     intro i _ hi1;simp [PowerSeries.coeff_X,hi1]
    ·
     intro h1;exact absurd (Finset.mem_range.mpr (by omega)) h1
 ·
  intro u hu;have q10:mk 1 (toF u)=g 1 u:=q3 u 1
  have hg1:g 1 u=0:=by
   change q12 1 u=0;simp only [q12,Finset.sum_range_one,pow_zero,mul_one,PowerSeries.coeff_zero_eq_constantCoeff];rw [Ideal.Quotient.eq_zero_iff_mem,pow_one];exact q9 _ ((mem_ps_max u).mp hu)
  have h0:mk 1 (f' u)=0:=q10.trans hg1;rw [Ideal.Quotient.eq_zero_iff_mem,pow_one] at h0;exact h0
noncomputable def iterC (C:Type u) [CommRing C] :
  ∀ n : ℕ,C →+* IterPS C n
 | 0=>RingHom.id C
 | n+1=>(PowerSeries.C (R:=IterPS C n)).comp (iterC C n)
noncomputable def iterX (C:Type u) [CommRing C] :
  ∀ {n : ℕ},Fin n→IterPS C n
 | 0,i=>Fin.elim0 i
 | n+1,i =>
  Fin.lastCases (PowerSeries.X:PowerSeries (IterPS C n))
   (fun j=>PowerSeries.C (iterX C j)) i
noncomputable def iterMap {C D:Type u} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ n : ℕ,IterPS C n →+* IterPS D n
 | 0=>f
 | n+1=>PowerSeries.map (iterMap f n)
lemma iterC_injective (C:Type u) [CommRing C] :
  ∀ n : ℕ,Injective (iterC C n)
 | 0=>Function.injective_id
 | n+1=>(PowerSeries.C_injective (R:=IterPS C n)).comp (iterC_injective C n)
lemma iterC_mem_max {C:Type u} [CommRing C] [IsLocalRing C] :
  ∀ (n : ℕ) {c:C},c∈maximalIdeal C→iterC C n c∈maximalIdeal (IterPS C n)
 | 0,_,hc=>hc
 | n+1,_,hc=>by
  change PowerSeries.C (iterC C n _)∈maximalIdeal (PowerSeries (IterPS C n));rw [mem_ps_max,PowerSeries.constantCoeff_C];exact iterC_mem_max n hc
lemma iterX_mem_max {C:Type u} [CommRing C] [IsLocalRing C] :
  ∀ {n : ℕ} (i:Fin n),iterX C i∈maximalIdeal (IterPS C n)
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  ·
   simp only [iterX,Fin.lastCases_last];exact ps_X_mem_max
  ·
   intro j;simp only [iterX,Fin.lastCases_castSucc];rw [mem_ps_max,PowerSeries.constantCoeff_C];exact iterX_mem_max j
lemma iterMap_C {C D:Type u} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ (n : ℕ) (c:C),iterMap f n (iterC C n c)=iterC D n (f c)
 | 0,_=>rfl
 | n+1,c=>by
  change PowerSeries.map (iterMap f n) (PowerSeries.C (iterC C n c))=PowerSeries.C (iterC D n (f c));rw [PowerSeries.map_C,iterMap_C f n c]
lemma iterMap_X {C D:Type u} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ {n : ℕ} (i:Fin n),iterMap f n (iterX C i)=iterX D i
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  ·
   simp only [iterX,Fin.lastCases_last,iterMap];exact PowerSeries.map_X (iterMap f n)
  ·
   intro j;simp only [iterX,Fin.lastCases_castSucc,iterMap];rw [PowerSeries.map_C,iterMap_X f j]
lemma iterMap_inj {C D:Type u} [CommRing C] [CommRing D] {f:C →+* D}
  (hf:Injective f) :
  ∀ n : ℕ,Injective (iterMap f n)
 | 0=>hf
 | n+1=>by
  intro a b hab;ext k;have hk:=congrArg (PowerSeries.coeff k) hab;change iterMap f n (PowerSeries.coeff k a)=iterMap f n (PowerSeries.coeff k b) at hk;exact iterMap_inj hf n hk
lemma iterMap_surj {C D:Type u} [CommRing C] [CommRing D] {f:C →+* D}
  (hf:Surjective f) :
  ∀ n : ℕ,Surjective (iterMap f n)
 | 0=>hf
 | n+1=>by
  intro b;have ih:=iterMap_surj hf n
  refine ⟨PowerSeries.mk fun k=>(ih (PowerSeries.coeff k b)).choose,?_⟩
  ext k;simp only [iterMap,PowerSeries.coeff_map,PowerSeries.coeff_mk];exact (ih (PowerSeries.coeff k b)).choose_spec
lemma iterMap_mem_max {C D:Type u} [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
  {f:C →+* D} (hf:∀ c∈maximalIdeal C,f c∈maximalIdeal D) :
  ∀ (n : ℕ) {x:IterPS C n},x∈maximalIdeal (IterPS C n)→iterMap f n x∈maximalIdeal (IterPS D n)
 | 0,_,hx=>hf _ hx
 | n+1,x,hx=>by
  change PowerSeries.map (iterMap f n) x∈maximalIdeal (PowerSeries (IterPS D n));rw [mem_ps_max];have hx0:PowerSeries.constantCoeff x∈maximalIdeal (IterPS C n):=(mem_ps_max x).mp hx
  have q0:PowerSeries.constantCoeff (PowerSeries.map (iterMap f n) x)=iterMap f n (PowerSeries.constantCoeff x):=by
   rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
  rw [q0];exact iterMap_mem_max hf n hx0
lemma iter_eval {C R:Type u} [CommRing C] [IsLocalRing C]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (phi:C →+* R) (q0:∀ c∈maximalIdeal C,phi c∈maximalIdeal R) :
  ∀ (n : ℕ) (xs:Fin n→R),(∀ i,xs i∈maximalIdeal R) →
   ∃ f:IterPS C n →+* R,(∀ c:C,f (iterC C n c)=phi c)∧(∀ i:Fin n,f (iterX C i)=xs i)∧(∀ u∈maximalIdeal (IterPS C n),f u∈maximalIdeal R):=by
 intro n
 induction n with
 | zero =>
  intro xs _
  exact ⟨phi,fun _=>rfl,fun i=>Fin.elim0 i,q0⟩
 | succ n ih =>
  intro xs hxs
  obtain ⟨f0,hf0_C,hf0_var,hf0_loc⟩:=ih (fun j:Fin n=>xs j.castSucc) (fun j=>hxs j.castSucc)
  obtain ⟨f1,hf1_C,hf1_X,hf1_loc⟩:=ps_eval f0 hf0_loc (hxs (Fin.last n))
  refine ⟨f1,?_,?_,hf1_loc⟩
  ·
   intro c;change f1 (PowerSeries.C (iterC C n c))=phi c;rw [hf1_C,hf0_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [iterX,Fin.lastCases_last];exact hf1_X
   ·
    intro j;simp only [iterX,Fin.lastCases_castSucc];rw [hf1_C,hf0_var]
lemma ps_ker_quot {S:Type*} [CommRing S] [IsNoetherianRing S] (I:Ideal S) :
  RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I))=I.map (PowerSeries.C (R:=S)):=by
 refine le_antisymm ?_ ?_
 ·
  intro f hf;rw [RingHom.mem_ker] at hf
  have q0:∀ k : ℕ,PowerSeries.coeff k f∈I:=fun k=>by
   have hk:=congrArg (PowerSeries.coeff k) hf;rw [PowerSeries.coeff_map,map_zero,Ideal.Quotient.eq_zero_iff_mem] at hk;exact hk
  obtain ⟨T,hT⟩:=IsNoetherian.noetherian I
  have q2:∀ k : ℕ,∃ c:T→S,∑ t:T,c t*(t:S)=PowerSeries.coeff k f:=fun k=>by
   have h1:PowerSeries.coeff k f∈Submodule.span S (T:Set S):=hT▸q0 k;rw [Submodule.mem_span_finset] at h1;obtain ⟨g,_,hg⟩:=h1
   refine ⟨fun t=>g t.1,?_⟩
   simpa [smul_eq_mul] using (Finset.sum_coe_sort T (fun x=>g x*x)).trans hg
  let ps:T→PowerSeries S:=fun t=>PowerSeries.mk fun k=>(q2 k).choose t
  have q1:f = ∑ t:T,ps t*PowerSeries.C (t:S):=by
   ext k;rw [map_sum]
   have q3 : ∑ t:T,PowerSeries.coeff k (ps t*PowerSeries.C (t:S)) = ∑ t:T,(q2 k).choose t*(t:S):=by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PowerSeries.coeff_mul_C];simp [ps]
   rw [q3,(q2 k).choose_spec]
  rw [q1]
  refine Ideal.sum_mem _ fun t _ => ?_
  refine Ideal.mul_mem_left _ _ ?_
  exact mem_map_of_mem PowerSeries.C (hT▸subset_span t.2)
 ·
  rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,RingHom.mem_ker,PowerSeries.map_C];have ha0:Ideal.Quotient.mk I a=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ha;rw [ha0,map_zero]
lemma iter_ker_quot {S:Type u} [CommRing S] [IsNoetherianRing S] (I:Ideal S) :
  ∀ n : ℕ,RingHom.ker (iterMap (Ideal.Quotient.mk I) n)=I.map (iterC S n)
 | 0=>by
  change RingHom.ker (Ideal.Quotient.mk I)=I.map (RingHom.id S);rw [mk_ker,Ideal.map_id]
 | n+1=>by
  let _:=instIsNoetherianRingIterPowerSeries S n;let g:=iterMap (Ideal.Quotient.mk I) n;have q0:Surjective g:=iterMap_surj Ideal.Quotient.mk_surjective n;have q3:RingHom.ker g=I.map (iterC S n):=iter_ker_quot I n;let J:Ideal (IterPS S n):=I.map (iterC S n);let eQ:(IterPS S n⧸J) ≃+* IterPS (S⧸I) n:=(Ideal.quotEquivOfEq q3.symm).trans (RingHom.quotientKerEquivOfSurjective q0)
  have q4:g=eQ.toRingHom.comp (Ideal.Quotient.mk J):=by
   ext x;rfl
  change RingHom.ker (PowerSeries.map g)=I.map ((PowerSeries.C).comp (iterC S n));rw [← Ideal.map_map,q4]
  have q1:PowerSeries.map (eQ.toRingHom.comp (Ideal.Quotient.mk J))=(PowerSeries.map eQ.toRingHom).comp (PowerSeries.map (Ideal.Quotient.mk J)):=by
   ext f k;simp [PowerSeries.coeff_map]
  rw [q1];ext f;rw [RingHom.mem_ker,RingHom.comp_apply]
  have q2:Injective (PowerSeries.map eQ.toRingHom):=by
   intro a b hab;ext k;have hk:=congrArg (PowerSeries.coeff k) hab;rw [PowerSeries.coeff_map,PowerSeries.coeff_map] at hk;exact eQ.injective hk
  rw [map_eq_zero_iff _ q2,← RingHom.mem_ker,ps_ker_quot J]
noncomputable def iterQuotEquiv {S:Type u} [CommRing S] [IsNoetherianRing S] (I:Ideal S) (n : ℕ) :
  (IterPS S n⧸I.map (iterC S n)) ≃+* IterPS (S⧸I) n :=
 (Ideal.quotEquivOfEq (iter_ker_quot I n).symm).trans
  (RingHom.quotientKerEquivOfSurjective (iterMap_surj Ideal.Quotient.mk_surjective n))
noncomputable def nilEval {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) :
  PowerSeries A →+* B where
 toFun F := ∑ i∈Finset.range k,f (PowerSeries.coeff i F)*c ^ i
 map_zero':=by simp
 map_add' F G:=by simp [map_add,add_mul,Finset.sum_add_distrib]
 map_one':=by
  cases k with
  | zero =>
   rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
  | succ k =>
   rw [Finset.sum_eq_single 0]
   · simp
   · intro i _ hi0;simp [PowerSeries.coeff_one,hi0]
   · intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
 map_mul' F G:=by
  have hcn:∀ m,k ≤ m→c ^ m=0:=fun m hm=>by
   rw [← Nat.add_sub_of_le hm,pow_add,hc,zero_mul]
  have q4 : ∑ i∈Finset.range k,f (PowerSeries.coeff i (F*G))*c ^ i =
    ∑ i∈Finset.range k,∑ p∈Finset.HasAntidiagonal.antidiagonal i,(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2):=by
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun p hp => ?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp;rw [← hp,pow_add,map_mul];ring
  rw [q4,Finset.sum_mul];simp_rw [Finset.mul_sum]
  have q0 : ∑ a∈Finset.range k,∑ b∈Finset.range k,(f (PowerSeries.coeff a F)*c ^ a)*(f (PowerSeries.coeff b G)*c ^ b) =
    ∑ p∈(Finset.range k ×ˢ Finset.range k).filter (fun p=>p.1+p.2 < k),(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2):=by
   rw [← Finset.sum_product']
   symm
   refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
   have hge:k ≤ p.1+p.2:=by
    by_contra hlt;push Not at hlt
    exact hpnot (Finset.mem_filter.mpr ⟨hp,hlt⟩)
   have q3:(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2)=(f (PowerSeries.coeff p.1 F)*f (PowerSeries.coeff p.2 G))*c ^ (p.1+p.2):=by
    rw [pow_add];ring
   rw [q3,hcn _ hge,mul_zero]
  rw [q0,Finset.sum_sigma']
  refine Finset.sum_bij (fun q _=>q.2) ?_ ?_ ?_ ?_
  ·
   intro q hq;rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal] at hq;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range];exact ⟨⟨by omega,by omega⟩,by omega⟩
  ·
   intro q1 hq1 q2 hq2 heq;rw [Finset.mem_sigma,Finset.HasAntidiagonal.mem_antidiagonal] at hq1 hq2
   refine Sigma.ext ?_ (heq_of_eq heq)
   rw [← hq1.2,← hq2.2,heq]
  ·
   intro p hp;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hp
   refine ⟨⟨p.1+p.2,p⟩,?_,rfl⟩
   rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal];exact ⟨hp.2,rfl⟩
  · intro _ _;rfl
lemma nilEval_C {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) (a:A) :
  nilEval f c k hc (PowerSeries.C a)=f a:=by
 cases k with
 | zero =>
  rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
 | succ k =>
  change ∑ i∈Finset.range (k+1),f (PowerSeries.coeff i (PowerSeries.C a))*c ^ i=f a;rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0;simp [PowerSeries.coeff_C,hi0]
  · intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
lemma nilEval_X {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) :
  nilEval f c k hc PowerSeries.X=c:=by
 cases k with
 | zero =>
  rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
 | succ k =>
  cases k with
  | zero =>
   rw [pow_one] at hc;change ∑ i∈Finset.range 1,f (PowerSeries.coeff i PowerSeries.X)*c ^ i=c;simp [hc]
  | succ k =>
   change ∑ i∈Finset.range (k+2),f (PowerSeries.coeff i PowerSeries.X)*c ^ i=c;rw [Finset.sum_eq_single 1]
   · simp
   · intro i _ hi1;simp [PowerSeries.coeff_X,hi1]
   · intro h1;exact absurd (Finset.mem_range.mpr (by omega)) h1
lemma ps_ext_nil {A B:Type*} [CommRing A] [CommRing B]
    (g₁ g₂ : PowerSeries A →+* B)
    (hC:∀ a:A,g₁ (PowerSeries.C a)=g₂ (PowerSeries.C a))
    (hX:g₁ PowerSeries.X=g₂ PowerSeries.X)
    {k : ℕ} (q1:g₁ PowerSeries.X ^ k=0) :
    g₁ = g₂ := by
  ext F;let q2:PowerSeries A := ∑ i∈Finset.range k,PowerSeries.C (PowerSeries.coeff i F)*PowerSeries.X ^ i
  have q0:∀ i < k,PowerSeries.coeff i (F - q2)=0:=fun i hi=>by
    rw [map_sub,map_sum]
    have q3 : ∑ j∈Finset.range k,PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j F)*PowerSeries.X ^ j)=PowerSeries.coeff i F:=by
      rw [Finset.sum_eq_single i]
      · rw [PowerSeries.coeff_C_mul_X_pow,if_pos rfl]
      · intro j _ hji;rw [PowerSeries.coeff_C_mul_X_pow,if_neg (Ne.symm hji)]
      · intro hni;exact absurd (Finset.mem_range.mpr hi) hni
    rw [q3,sub_self]
  obtain ⟨q,hq⟩:=mem_span_singleton.mp
    (mem_span_X_pow k (F - q2) q0)
  have hF:F=q2+PowerSeries.X ^ k*q:=by
    calc F=q2+(F - q2):=by ring
      _=q2+PowerSeries.X ^ k*q:=by rw [hq]
  rw [hF,map_add,map_add,map_mul,map_mul,map_pow,map_pow,q1,← hX,q1,zero_mul,zero_mul,add_zero,add_zero];simp only [q2,map_sum,map_mul,map_pow,hC,hX]
lemma iter_ext_nil {C B:Type u} [CommRing C] [CommRing B] :
  ∀ {n : ℕ} (g₁ g₂ : IterPS C n →+* B),(∀ c:C,g₁ (iterC C n c)=g₂ (iterC C n c))→(∀ i:Fin n,g₁ (iterX C i)=g₂ (iterX C i))→(∀ i:Fin n,∃ k : ℕ,g₁ (iterX C i) ^ k=0) → g₁ = g₂
 | 0,g₁,g₂,hC,_,_=>RingHom.ext hC
 | n+1,g₁,g₂,hC,hvar,hnilp=>by
  let g₁':IterPS C n →+* B:=g₁.comp PowerSeries.C;let g₂':IterPS C n →+* B:=g₂.comp PowerSeries.C
  have q2:g₁'=g₂':=iter_ext_nil g₁' g₂'
   (fun c=>hC c)
   (fun j=>by simpa [g₁',g₂',iterX] using hvar j.castSucc)
   (fun j=>by simpa [g₁',iterX] using hnilp j.castSucc)
  obtain ⟨k,hk⟩:=hnilp (Fin.last n)
  have q1:g₁ (PowerSeries.X:PowerSeries (IterPS C n))=g₂ (PowerSeries.X:PowerSeries (IterPS C n)):=by
   simpa [iterX] using hvar (Fin.last n)
  have q0:g₁ (PowerSeries.X:PowerSeries (IterPS C n)) ^ k=0:=by
   simpa [iterX] using hk
  exact ps_ext_nil g₁ g₂ (fun a=>RingHom.congr_fun q2 a) q1 q0
lemma iter_eval_nil {C B:Type u} [CommRing C] [CommRing B]
  (f:C →+* B) :
  ∀ (n : ℕ) (cs:Fin n→B),(∀ i,∃ k : ℕ,cs i ^ k=0) →
   ∃ g:IterPS C n →+* B,(∀ c:C,g (iterC C n c)=f c)∧(∀ i:Fin n,g (iterX C i)=cs i):=by
 intro n
 induction n with
 | zero =>
  intro cs _
  exact ⟨f,fun _=>rfl,fun i=>Fin.elim0 i⟩
 | succ n ih =>
  intro cs hcs
  obtain ⟨g0,hg0_C,hg0_var⟩:=ih (fun j=>cs j.castSucc) (fun j=>hcs j.castSucc)
  obtain ⟨k,hk⟩:=hcs (Fin.last n)
  refine ⟨nilEval g0 (cs (Fin.last n)) k hk,?_,?_⟩
  ·
   intro c;change nilEval g0 (cs (Fin.last n)) k hk (PowerSeries.C (iterC C n c))=f c;rw [nilEval_C,hg0_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [iterX,Fin.lastCases_last];exact nilEval_X g0 (cs (Fin.last n)) k hk
   ·
    intro j;simp only [iterX,Fin.lastCases_castSucc];rw [nilEval_C,hg0_var]
lemma iter_maximalIdeal {C:Type u} [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,maximalIdeal (IterPS C n)=(maximalIdeal C).map (iterC C n)⊔span (Set.range (iterX C (n:=n)))
 | 0=>by
  change maximalIdeal C=(maximalIdeal C).map (RingHom.id C)⊔span (Set.range _);rw [Ideal.map_id,Set.range_eq_empty,Ideal.span_empty,sup_bot_eq]
 | n+1=>by
  refine le_antisymm ?_ ?_
  ·
   intro f hf;have hf0:PowerSeries.constantCoeff f∈maximalIdeal (IterPS C n):=(mem_ps_max f).mp hf
   have q1:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span {(PowerSeries.X:PowerSeries (IterPS C n))}:=by
    have h1:=mem_span_X_pow 1
     (f - PowerSeries.C (PowerSeries.constantCoeff f)) (fun i hi=>by
      have hi0:i=0:=by omega
      subst hi0
      simp)
    simpa using h1
   have q2:PowerSeries.C (PowerSeries.constantCoeff f) ∈
     (maximalIdeal C).map (iterC C (n+1))⊔span (Set.range (iterX C (n:=n+1))):=by
    rw [iter_maximalIdeal n] at hf0
    have q3:PowerSeries.C (PowerSeries.constantCoeff f) ∈
      ((maximalIdeal C).map (iterC C n)⊔span (Set.range (iterX C (n:=n)))).map PowerSeries.C :=
     mem_map_of_mem PowerSeries.C hf0
    rw [Ideal.map_sup,Ideal.map_map] at q3
    have q6:(maximalIdeal C).map (PowerSeries.C.comp (iterC C n))⊔(span (Set.range (iterX C (n:=n)))).map PowerSeries.C ≤ (maximalIdeal C).map (iterC C (n+1))⊔span (Set.range (iterX C (n:=n+1))):=by
     refine sup_le_sup le_rfl ?_
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [iterX]⟩
    exact q6 q3
   have q4:(PowerSeries.X:PowerSeries (IterPS C n)) ∈
     (maximalIdeal C).map (iterC C (n+1))⊔span (Set.range (iterX C (n:=n+1))) :=
    mem_sup_right (subset_span ⟨Fin.last n,by simp [iterX]⟩)
   have q0:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     (maximalIdeal C).map (iterC C (n+1))⊔span (Set.range (iterX C (n:=n+1))) :=
    (span_singleton_le_iff_mem _).mpr q4 q1
   have q5:=Ideal.add_mem _ q2 q0;simpa using q5
  ·
   refine sup_le ?_ ?_
   ·
    rw [map_le_iff_le_comap];intro c hc;exact iterC_mem_max (n+1) hc
   ·
    rw [span_le];rintro _ ⟨i,rfl⟩;exact iterX_mem_max i
lemma iter_residue_surj {C:Type u} [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,Surjective ((residue (IterPS C n)).comp (iterC C n))
 | 0=>residue_surjective
 | n+1=>by
  intro y;obtain ⟨f,rfl⟩:=residue_surjective y
  have q2:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
    maximalIdeal (PowerSeries (IterPS C n)):=by
   rw [mem_ps_max,map_sub,PowerSeries.constantCoeff_C,sub_self];exact (maximalIdeal _).zero_mem
  obtain ⟨c,hc⟩:=iter_residue_surj n (residue _ (PowerSeries.constantCoeff f))
  have q0:PowerSeries.constantCoeff f - iterC C n c∈maximalIdeal (IterPS C n):=by
   rw [← residue_eq_zero_iff,map_sub]
   change residue _ (PowerSeries.constantCoeff f) -
    ((residue _).comp (iterC C n)) c=0
   rw [hc,sub_self]
  refine ⟨c,?_⟩
  change residue _ (PowerSeries.C (iterC C n c))=residue _ f
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  have q1:f - PowerSeries.C (iterC C n c)=(f - PowerSeries.C (PowerSeries.constantCoeff f))+PowerSeries.C (PowerSeries.constantCoeff f - iterC C n c):=by
   rw [map_sub];ring
  rw [q1]
  refine (maximalIdeal _).add_mem q2 ?_
  rw [mem_ps_max,PowerSeries.constantCoeff_C];exact q0
end BasicIterPowerSeries
section DimensionInequality
lemma local_quot {S:Type*} [CommRing S] [IsLocalRing S]
  (I:Ideal S) [Nontrivial (S⧸I)] : IsLocalRing (S⧸I) :=
 IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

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

section KoszulComplex
open CategoryTheory
lemma homology_zero_equiv {R:Type u} [CommRing R]
  (K:ChainComplex (ModuleCat.{u} R) ℕ) :
  Nonempty (K.homology 0 ≃ₗ[R] (K.X 0⧸LinearMap.range (K.d 1 0).hom)):=by
 have hg0:(K.sc' 1 0 0).g=0:=K.shape 0 0 (by simp);have _:IsIso (K.sc' 1 0 0).homologyι := ShortComplex.isIso_homologyι (K.sc' 1 0 0) hg0;let e1:K.homology 0 ≅ (K.sc' 1 0 0).homology:=K.homologyIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero;let e2:(K.sc' 1 0 0).homology ≅ (K.sc' 1 0 0).opcycles:=asIso (K.sc' 1 0 0).homologyι
 let e3:(K.sc' 1 0 0).opcycles ≅ ModuleCat.of R (K.X 0⧸LinearMap.range (K.d 1 0).hom):=(K.sc' 1 0 0).moduleCatOpcyclesIso;exact ⟨(e1 ≪≫ e2 ≪≫ e3).toLinearEquiv⟩
lemma homology_succ_equiv {R:Type u} [CommRing R]
  (K:ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
  Nonempty (K.homology (k+1) ≃ₗ[R]
   (LinearMap.ker (K.d (k+1) k).hom ⧸
    (LinearMap.range (K.d (k+2) (k+1)).hom).comap
     (LinearMap.ker (K.d (k+1) k).hom).subtype)):=by
 let eH:K.homology (k+1) ≅ (K.sc' (k+2) (k+1) k).moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' (k+2) (k+1) k (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k) ≪≫
   (K.sc' (k+2) (k+1) k).moduleCatHomologyIso
 have q0:(LinearMap.range (K.d (k+2) (k+1)).hom).comap
   (LinearMap.ker (K.d (k+1) k).hom).subtype =
   LinearMap.range (K.sc' (k+2) (k+1) k).moduleCatToCycles:=by
  ext ⟨y,hy⟩;constructor
  ·
   rintro ⟨a,ha⟩;exact ⟨a,Subtype.ext ha⟩
  ·
   rintro ⟨a,ha⟩;exact ⟨a,congrArg Subtype.val ha⟩
 exact ⟨eH.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ q0.symm)⟩
abbrev KObj (R M:Type u) : List R → ℕ → Type u
 | [],0=>M
 | [],_+1=>PUnit
 | _ :: zs,0=>KObj R M zs 0
 | _ :: zs,i+1=>KObj R M zs (i+1)×KObj R M zs i
instance instAddCommGroupKoszulObj (R M:Type u) [AddCommGroup M] :
  ∀ (zs:List R) (k : ℕ),AddCommGroup (KObj R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>instAddCommGroupKoszulObj R M zs 0
 | _ :: zs,i+1 =>
  letI:=instAddCommGroupKoszulObj R M zs (i+1)
  letI:=instAddCommGroupKoszulObj R M zs i
  inferInstance
instance instModuleKoszulObj (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),Module R (KObj R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>instModuleKoszulObj R M zs 0
 | _ :: zs,i+1 =>
  letI:=instModuleKoszulObj R M zs (i+1)
  letI:=instModuleKoszulObj R M zs i
  inferInstance
def kZeroEquiv (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R),KObj R M zs 0 ≃ₗ[R] M
 | []=>LinearEquiv.refl R M
 | _ :: zs=>kZeroEquiv R M zs
def kD (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),KObj R M zs (k+1) →ₗ[R] KObj R M zs k
 | [],_=>0
 | z :: zs,0 =>
  {
   toFun:=fun p=>kD R M zs 0 p.1+z•p.2
   map_add':=fun p q=>by
    change kD R M zs 0 (p.1+q.1)+z•(p.2+q.2)=(kD R M zs 0 p.1+z•p.2)+(kD R M zs 0 q.1+z•q.2);rw [map_add,smul_add];abel
   map_smul':=fun r p=>by
    change kD R M zs 0 (r•p.1)+z•(r•p.2)=r•(kD R M zs 0 p.1+z•p.2)
    rw [map_smul,smul_add,smul_comm] }
 | z :: zs,i+1 =>
  {
   toFun:=fun p=>(kD R M zs (i+1) p.1+z•p.2,-(kD R M zs i p.2))
   map_add':=fun p q=>by
    apply Prod.ext
    ·
     change kD R M zs (i+1) (p.1+q.1)+z•(p.2+q.2)=(kD R M zs (i+1) p.1+z•p.2)+(kD R M zs (i+1) q.1+z•q.2);rw [map_add,smul_add];abel
    ·
     change -(kD R M zs i (p.2+q.2)) = -(kD R M zs i p.2) + -(kD R M zs i q.2);rw [map_add,neg_add]
   map_smul':=fun r p=>by
    apply Prod.ext
    ·
     change kD R M zs (i+1) (r•p.1)+z•(r•p.2)=r•(kD R M zs (i+1) p.1+z•p.2);rw [map_smul,smul_add,smul_comm]
    ·
     change -(kD R M zs i (r•p.2))=r • -(kD R M zs i p.2)
     rw [map_smul,smul_neg] }
lemma kD_sq {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (x:KObj R M zs (k+2)),kD R M zs k (kD R M zs (k+1) x)=0
 | [],_,_=>rfl
 | z :: zs,0,(a,b)=>by
  change kD R M zs 0 (kD R M zs 1 a+z•b)+z•(-(kD R M zs 0 b))=0;rw [map_add,map_smul,kD_sq zs 0 a,zero_add,smul_neg,add_neg_cancel]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change kD R M zs (i+1) (kD R M zs (i+2) a+z•b)+z•(-(kD R M zs (i+1) b))=0;rw [map_add,map_smul,kD_sq zs (i+1) a,zero_add,smul_neg,add_neg_cancel]
  ·
   change -(kD R M zs i (-(kD R M zs (i+1) b)))=0;rw [map_neg,kD_sq zs i b,neg_zero,neg_zero]
def kMap {R M N:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f:M →ₗ[R] N) :
  ∀ (zs:List R) (k : ℕ),KObj R M zs k →ₗ[R] KObj R N zs k
 | [],0=>f
 | [],_+1=>0
 | _ :: zs,0=>kMap f zs 0
 | _ :: zs,i+1=>LinearMap.prodMap (kMap f zs (i+1)) (kMap f zs i)
lemma kMap_d {R M N:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f:M →ₗ[R] N) :
  ∀ (zs:List R) (k : ℕ) (x:KObj R M zs (k+1)),kMap f zs k (kD R M zs k x)=kD R N zs k (kMap f zs (k+1) x)
 | [],_,_=>by simp [kD,kMap]
 | z :: zs,0,(a,b)=>by
  change kMap f zs 0 (kD R M zs 0 a+z•b)=kD R N zs 0 (kMap f zs 1 a)+z•kMap f zs 0 b;rw [map_add,map_smul,kMap_d f zs 0 a]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change kMap f zs (i+1) (kD R M zs (i+1) a+z•b)=kD R N zs (i+1) (kMap f zs (i+2) a)+z•kMap f zs (i+1) b;rw [map_add,map_smul,kMap_d f zs (i+1) a]
  ·
   change kMap f zs i (-(kD R M zs i b)) = -(kD R N zs i (kMap f zs (i+1) b));rw [map_neg,kMap_d f zs i b]
lemma kMap_injective {R M N:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f:M →ₗ[R] N} (hf:Injective f) :
  ∀ (zs:List R) (k : ℕ),Injective (kMap f zs k)
 | [],0=>hf
 | [],_+1=>fun _ _ _=>rfl
 | _ :: zs,0=>kMap_injective hf zs 0
 | _ :: zs,i+1=>Prod.map_injective.mpr
   ⟨kMap_injective hf zs (i+1),kMap_injective hf zs i⟩
lemma kMap_surjective {R M N:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f:M →ₗ[R] N} (hf:Surjective f) :
  ∀ (zs:List R) (k : ℕ),Surjective (kMap f zs k)
 | [],0=>hf
 | [],_+1=>fun _=>⟨PUnit.unit,rfl⟩
 | _ :: zs,0=>kMap_surjective hf zs 0
 | _ :: zs,i+1=>Prod.map_surjective.mpr
   ⟨kMap_surjective hf zs (i+1),kMap_surjective hf zs i⟩
lemma kMap_exact {R A B C:Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {i:A →ₗ[R] B} {p:B →ₗ[R] C} (hip:LinearMap.range i=LinearMap.ker p) :
  ∀ (zs:List R) (k : ℕ),LinearMap.range (kMap i zs k)=LinearMap.ker (kMap p zs k)
 | [],0=>hip
 | [],_+1=>by ext ⟨⟩;simp [kMap]
 | _ :: zs,0=>kMap_exact hip zs 0
 | _ :: zs,k+1=>by
  have h1:=kMap_exact hip zs (k+1);have h2:=kMap_exact hip zs k;ext ⟨b₁,b₂⟩;simp only [LinearMap.mem_range,LinearMap.mem_ker,kMap,LinearMap.prodMap_apply,Prod.mk.injEq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero];constructor
  ·
   rintro ⟨⟨a₁,a₂⟩,ha₁,ha₂⟩;exact ⟨LinearMap.mem_ker.mp (h1▸⟨a₁,ha₁⟩),LinearMap.mem_ker.mp (h2▸⟨a₂,ha₂⟩)⟩
  ·
   rintro ⟨hb₁,hb₂⟩;obtain ⟨a₁,ha₁⟩:=(LinearMap.mem_range.mp (h1.symm▸LinearMap.mem_ker.mpr hb₁));obtain ⟨a₂,ha₂⟩:=(LinearMap.mem_range.mp (h2.symm▸LinearMap.mem_ker.mpr hb₂));exact ⟨(a₁,a₂),ha₁,ha₂⟩
lemma kObj_zero {R M:Type u} :
  ∀ (zs:List R) (k : ℕ),zs.length < k→Subsingleton (KObj R M zs k)
 | [],0,h=>by omega
 | [],_+1,_=>inferInstance
 | _ :: zs,0,h=>by omega
 | _ :: zs,i+1,h=>by
  simp only [List.length_cons] at h;have : Subsingleton (KObj R M zs (i+1)):=kObj_zero zs (i+1) (by omega);have : Subsingleton (KObj R M zs i):=kObj_zero zs i (by omega);exact inferInstance
lemma kObj_finite {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] :
  ∀ (zs:List R) (k : ℕ),Module.Finite R (KObj R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>kObj_finite zs 0
 | _ :: zs,i+1=>by
  have : Module.Finite R (KObj R M zs (i+1)):=kObj_finite zs (i+1);have : Module.Finite R (KObj R M zs i):=kObj_finite zs i;exact inferInstance
lemma kObj_projective {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Projective R M] :
  ∀ (zs:List R) (k : ℕ),Module.Projective R (KObj R M zs k)
 | [],0=>inferInstance
 | [],_+1 =>
  Module.Projective.of_split (0:PUnit.{u+1} →ₗ[R] (Fin 0→R)) 0 (by ext ⟨⟩)
 | _ :: zs,0=>kObj_projective zs 0
 | _ :: zs,i+1=>by
  have : Module.Projective R (KObj R M zs (i+1)):=kObj_projective zs (i+1);have : Module.Projective R (KObj R M zs i):=kObj_projective zs i;exact inferInstance
lemma kObj_regular {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {z:R} (hz:IsSMulRegular M z) :
  ∀ (zs:List R) (k : ℕ),IsSMulRegular (KObj R M zs k) z
 | [],0=>hz
 | [],_+1=>fun _ _ _=>rfl
 | _ :: zs,0=>kObj_regular hz zs 0
 | _ :: zs,i+1=>fun ⟨a₁,b₁⟩ ⟨a₂,b₂⟩ h=>Prod.ext
   (kObj_regular hz zs (i+1) (congrArg Prod.fst h))
   (kObj_regular hz zs i (congrArg Prod.snd h))
lemma kObj_smul_zero {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {a:R} (ha:∀ m:M,a•m=0) :
  ∀ (zs:List R) (k : ℕ) (x:KObj R M zs k),a•x=0
 | [],0,m=>ha m
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>kObj_smul_zero ha zs 0 x
 | _ :: zs,i+1,(x,y)=>Prod.ext
   (kObj_smul_zero ha zs (i+1) x)
   (kObj_smul_zero ha zs i y)
abbrev KH (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) : ℕ → Type u
 | 0=>KObj R M zs 0⧸LinearMap.range (kD R M zs 0)
 | i+1 =>
  LinearMap.ker (kD R M zs i) ⧸
   (LinearMap.range (kD R M zs (i+1))).comap (LinearMap.ker (kD R M zs i)).subtype
instance instAddCommGroupKoszulH (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ∀ k : ℕ,AddCommGroup (KH R M zs k)
 | 0=>inferInstance
 | _+1=>inferInstance
instance instModuleKoszulH (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ∀ k : ℕ,Module R (KH R M zs k)
 | 0=>inferInstance
 | _+1=>inferInstance
lemma kh_zero {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) (h:zs.length < k) :
  Subsingleton (KH R M zs k):=by
 cases k with
 | zero=>omega
 | succ i =>
  have : Subsingleton (KObj R M zs (i+1)):=kObj_zero zs (i+1) h;have : Subsingleton (LinearMap.ker (kD R M zs i)):=inferInstance;exact inferInstance
lemma kh_finite {R M:Type u} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] (zs:List R) (k : ℕ) :
  Module.Finite R (KH R M zs k):=by
 cases k with
 | zero =>
  have : Module.Finite R (KObj R M zs 0):=kObj_finite zs 0;exact inferInstance
 | succ i =>
  have : Module.Finite R (KObj R M zs (i+1)):=kObj_finite zs (i+1);have : Module.Finite R (LinearMap.ker (kD R M zs i)):=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _);exact inferInstance
def kComplex (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) :
  ChainComplex (ModuleCat.{u} R) ℕ :=
 ChainComplex.of
  (fun k=>ModuleCat.of R (KObj R M zs k))
  (fun k=>ModuleCat.ofHom (kD R M zs k))
  (fun k=>by
   apply ModuleCat.hom_ext;apply LinearMap.ext;intro x
   exact kD_sq zs k x)
lemma kComplex_d {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) :
  ((kComplex R M zs).d (k+1) k).hom=kD R M zs k:=by
 simp [kComplex];rfl
lemma kh_equiv {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) :
  Nonempty ((kComplex R M zs).homology k ≃ₗ[R] KH R M zs k):=by
 cases k with
 | zero =>
  obtain ⟨e⟩:=homology_zero_equiv (kComplex R M zs)
  have hr:LinearMap.range ((kComplex R M zs).d 1 0).hom=LinearMap.range (kD R M zs 0):=by
   rw [kComplex_d];rfl
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ hr)⟩
 | succ i =>
  obtain ⟨e⟩:=homology_succ_equiv (kComplex R M zs) i;have hd0:=kComplex_d (R:=R) (M:=M) zs i;have hd1:=kComplex_d (R:=R) (M:=M) zs (i+1)
  have q1:LinearMap.ker ((kComplex R M zs).d (i+1) i).hom=LinearMap.ker (kD R M zs i):=by rw [hd0];rfl
  let q0:LinearMap.ker ((kComplex R M zs).d (i+1) i).hom ≃ₗ[R]
    LinearMap.ker (kD R M zs i):=LinearEquiv.ofEq _ _ q1
  have q2:Submodule.map q0.toLinearMap
    ((LinearMap.range ((kComplex R M zs).d (i+2) (i+1)).hom).comap
     (LinearMap.ker ((kComplex R M zs).d (i+1) i).hom).subtype) =
    (LinearMap.range (kD R M zs (i+1))).comap (LinearMap.ker (kD R M zs i)).subtype:=by
   ext ⟨y,hy⟩;simp only [Submodule.mem_map,Submodule.mem_comap,Submodule.coe_subtype,hd1]
   exact ⟨fun ⟨⟨x,hx⟩,hmem,hxy⟩=>by
     have hxy':x=y:=congrArg Subtype.val hxy
     exact hxy'▸hmem,
    fun hmem=>⟨⟨y,q1.symm▸hy⟩,hmem,rfl⟩⟩
  exact ⟨e.trans (Submodule.Quotient.equiv _ _ q0 q2)⟩
lemma kD_range {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R),
   Submodule.map (kZeroEquiv R M zs).toLinearMap
    (LinearMap.range (kD R M zs 0)) =
   ofList zs•(⊤ : Submodule R M)
 | []=>by
  rw [Ideal.ofList_nil,Submodule.bot_smul];ext m;simp [kD,kZeroEquiv]
 | z :: zs=>by
  have ih:=kD_range (M:=M) zs;rw [Ideal.ofList_cons,Submodule.sup_smul]
  have q0:span {z}•(⊤ : Submodule R M)=LinearMap.range (z•LinearMap.id (R:=R) (M:=M)):=by
   refine le_antisymm ?_ ?_
   ·
    rw [Submodule.smul_le];intro r hr m _;obtain ⟨a,rfl⟩:=mem_span_singleton.mp hr;exact ⟨a•m,by change z•(a•m)=(z*a)•m;rw [mul_smul]⟩
   ·
    rintro _ ⟨m,rfl⟩;exact Submodule.smul_mem_smul (subset_span rfl) Submodule.mem_top
  rw [q0,← ih];ext m;constructor
  ·
   rintro ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩;rw [Submodule.mem_sup]
   refine ⟨z•(kZeroEquiv R M zs b),⟨kZeroEquiv R M zs b,rfl⟩,kZeroEquiv R M zs (kD R M zs 0 a),⟨kD R M zs 0 a,⟨a,rfl⟩,rfl⟩,?_⟩
   change z•kZeroEquiv R M zs b+kZeroEquiv R M zs (kD R M zs 0 a)=kZeroEquiv R M zs (kD R M zs 0 a+z•b);rw [map_add,map_smul,add_comm]
  ·
   intro hm;rw [Submodule.mem_sup] at hm;obtain ⟨_,⟨m₁,rfl⟩,_,⟨_,⟨a,rfl⟩,rfl⟩,rfl⟩:=hm
   refine ⟨kD R M (z :: zs) 0 (a,(kZeroEquiv R M zs).symm m₁),⟨_,rfl⟩,?_⟩
   change kZeroEquiv R M zs (kD R M zs 0 a+z•(kZeroEquiv R M zs).symm m₁)=z•m₁ + kZeroEquiv R M zs (kD R M zs 0 a);rw [map_add,map_smul,LinearEquiv.apply_symm_apply,add_comm]
lemma kh_zero_equiv {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) :
  Nonempty (KH R M zs 0 ≃ₗ[R] (M⧸(ofList zs•(⊤ : Submodule R M)))) :=
 ⟨Submodule.Quotient.equiv (LinearMap.range (kD R M zs 0))
  (ofList zs•(⊤ : Submodule R M)) (kZeroEquiv R M zs) (kD_range zs)⟩
lemma kh_smul_zero {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) {a:R} (ha:∀ m:M,a•m=0) (x:KH R M zs k) :
  a•x=0:=by
 cases k with
 | zero =>
  obtain ⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ x;change Submodule.Quotient.mk (a•u)=0;rw [kObj_smul_zero ha zs 0 u,Submodule.Quotient.mk_zero]
 | succ i =>
  obtain ⟨⟨u,hu⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;have hau:a•u∈LinearMap.ker (kD R M zs i):=LinearMap.mem_ker.mpr (by rw [map_smul,LinearMap.mem_ker.mp hu,smul_zero]);change Submodule.Quotient.mk (⟨a•u,hau⟩ : LinearMap.ker (kD R M zs i))=0;have h0:(⟨a•u,hau⟩ : LinearMap.ker (kD R M zs i))=0:=Subtype.ext (kObj_smul_zero ha zs (i+1) u)
  rw [h0,Submodule.Quotient.mk_zero]
private noncomputable def kHomotopy {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R),w∈zs→∀ k : ℕ,KObj R M zs k →ₗ[R] KObj R M zs (k+1)
 | [],_,hw,_=>absurd hw (List.not_mem_nil)
 | z :: zs,w,hw,k =>
  letI:=Classical.dec (w=z)
  if h:w=z then
   match k with
   | 0=>{ toFun:=fun a=>(0,a),map_add':=fun _ _=>by simp,map_smul':=fun _ _=>by simp }
   | _+1=>{ toFun:=fun p=>(0,p.1),map_add':=fun _ _=>by simp,map_smul':=fun _ _=>by simp }
  else
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   match k with
   | 0 =>
    {
     toFun:=fun a=>(kHomotopy (M:=M) zs w hw' 0 a,0)
     map_add':=fun _ _=>by simp [map_add]
     map_smul':=fun _ _=>by simp [map_smul] }
   | i+1 =>
    {
     toFun:=fun p=>(kHomotopy (M:=M) zs w hw' (i+1) p.1,-(kHomotopy (M:=M) zs w hw' i p.2))
     map_add':=fun _ _=>by simp [map_add];abel
     map_smul':=fun _ _=>by simp [map_smul,smul_neg] }
private lemma kHomotopy_zero {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R) (hw:w∈zs) (x:KObj R M zs 0),kD R M zs 0 (kHomotopy (M:=M) zs w hw 0 x)=w•x
 | [],_,hw,_=>absurd hw List.not_mem_nil
 | z :: zs,w,hw,x=>by
  unfold kHomotopy
  split_ifs with h
  ·
   subst h;change kD R M zs 0 0+w•x=w•x;rw [map_zero,zero_add]
  ·
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   change kD R M zs 0 (kHomotopy (M:=M) zs w hw' 0 x)+z•(0:KObj R M zs 0)=w•x
   rw [smul_zero,add_zero];exact kHomotopy_zero zs w hw' x
private lemma kHomotopy_succ {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R) (hw:w∈zs) (i : ℕ) (x:KObj R M zs (i+1)),
   kD R M zs (i+1) (kHomotopy (M:=M) zs w hw (i+1) x)+kHomotopy (M:=M) zs w hw i (kD R M zs i x)=w•x
 | [],_,hw,_,_=>absurd hw List.not_mem_nil
 | z :: zs,w,hw,i,(a,b)=>by
  unfold kHomotopy
  split_ifs with h
  ·
   subst h
   cases i with
   | zero =>
    apply Prod.ext
    ·
     change (kD R M zs 1 0+w•a)+0=w•a;rw [map_zero,zero_add,add_zero]
    ·
     change (-(kD R M zs 0 a))+(kD R M zs 0 a+w•b)=w•b;abel
   | succ j =>
    apply Prod.ext
    ·
     change (kD R M zs (j+2) 0+w•a)+0=w•a;rw [map_zero,zero_add,add_zero]
    ·
     change (-(kD R M zs (j+1) a))+(kD R M zs (j+1) a+w•b)=w•b;abel
  ·
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   cases i with
   | zero =>
    apply Prod.ext
    ·
     change (kD R M zs 1 (kHomotopy (M:=M) zs w hw' 1 a)+z•(-(kHomotopy (M:=M) zs w hw' 0 b)))+kHomotopy (M:=M) zs w hw' 0 (kD R M zs 0 a+z•b)=w•a
     rw [map_add,map_smul,smul_neg];have h1:=kHomotopy_succ zs w hw' 0 a;rw [← h1];abel
    ·
     change (-(kD R M zs 0 (-(kHomotopy (M:=M) zs w hw' 0 b))))+0=w•b
     rw [map_neg,neg_neg,add_zero];exact kHomotopy_zero zs w hw' b
   | succ j =>
    apply Prod.ext
    ·
     change (kD R M zs (j+2) (kHomotopy (M:=M) zs w hw' (j+2) a)+z•(-(kHomotopy (M:=M) zs w hw' (j+1) b)))+kHomotopy (M:=M) zs w hw' (j+1) (kD R M zs (j+1) a+z•b)=w•a
     rw [map_add,map_smul,smul_neg];have h1:=kHomotopy_succ zs w hw' (j+1) a;rw [← h1];abel
    ·
     change (-(kD R M zs (j+1) (-(kHomotopy (M:=M) zs w hw' (j+1) b))))+(-(kHomotopy (M:=M) zs w hw' j (-(kD R M zs j b))))=w•b
     rw [map_neg,neg_neg,map_neg,neg_neg];exact kHomotopy_succ zs w hw' j b
lemma kh_smul_mem {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) {w:R} (hw:w∈zs) (x:KH R M zs k) :
  w•x=0:=by
 cases k with
 | zero =>
  obtain ⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ x;change Submodule.Quotient.mk (w•u)=0;rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨kHomotopy (M:=M) zs w hw 0 u,kHomotopy_zero zs w hw u⟩
 | succ i =>
  obtain ⟨⟨u,hu⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;have hwu:w•u∈LinearMap.ker (kD R M zs i):=LinearMap.mem_ker.mpr (by rw [map_smul,LinearMap.mem_ker.mp hu,smul_zero]);change Submodule.Quotient.mk (⟨w•u,hwu⟩ : LinearMap.ker (kD R M zs i))=0;rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype]
  refine ⟨kHomotopy (M:=M) zs w hw (i+1) u,?_⟩
  have h1:=kHomotopy_succ zs w hw i u;rw [LinearMap.mem_ker.mp hu,map_zero,add_zero] at h1;exact h1
lemma kh_cons_kill_zero {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:∀ m:M,z•m=0) :
  Nonempty (KH R M (z :: zs) 0 ≃ₗ[R] KH R M zs 0):=by
 have q0:LinearMap.range (kD R M (z :: zs) 0)=LinearMap.range (kD R M zs 0):=by
  ext x;constructor
  ·
   rintro ⟨⟨a,b⟩,rfl⟩
   refine ⟨a,?_⟩
   change kD R M zs 0 a=kD R M zs 0 a+z•b;rw [kObj_smul_zero hz zs 0 b,add_zero]
  ·
   rintro ⟨a,rfl⟩
   refine ⟨(a,0),?_⟩
   change kD R M zs 0 a+z•0=kD R M zs 0 a;rw [smul_zero,add_zero]
 exact ⟨Submodule.quotEquivOfEq _ _ q0⟩
lemma kh_cons_kill_succ {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:∀ m:M,z•m=0) (i : ℕ) :
  Nonempty (KH R M (z :: zs) (i+1) ≃ₗ[R] (KH R M zs (i+1)×KH R M zs i)):=by
 have hd:∀ (k : ℕ) (a:KObj R M zs (k+2)) (b:KObj R M zs (k+1)),kD R M (z :: zs) (k+1) (a,b)=(kD R M zs (k+1) a,-(kD R M zs k b)):=by
  intro k a b;apply Prod.ext
  ·
   change kD R M zs (k+1) a+z•b=kD R M zs (k+1) a;rw [kObj_smul_zero hz zs (k+1) b,add_zero]
  · rfl
 cases i with
 | zero =>
  have q0:∀ p:KObj R M zs 1×KObj R M zs 0,p∈LinearMap.ker (kD R M (z :: zs) 0)↔p.1∈LinearMap.ker (kD R M zs 0):=by
   intro ⟨a,b⟩;simp only [LinearMap.mem_ker];change kD R M zs 0 a+z•b=0↔kD R M zs 0 a=0;rw [kObj_smul_zero hz zs 0 b,add_zero]
  let Φ : LinearMap.ker (kD R M (z :: zs) 0) →ₗ[R]
    (KH R M zs 1×KH R M zs 0) :=
   {
    toFun:=fun p =>
     (Submodule.Quotient.mk ⟨p.1.1,(q0 p.1).mp p.2⟩,Submodule.Quotient.mk p.1.2)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hΦ_surj:Surjective Φ := by
   rintro ⟨x,y⟩;obtain ⟨⟨a,ha⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ y;exact ⟨⟨(a,b),(q0 (a,b)).mpr ha⟩,rfl⟩
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (kD R M (z :: zs) 1)).comap
     (LinearMap.ker (kD R M (z :: zs) 0)).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker];change (Submodule.Quotient.mk _,Submodule.Quotient.mk _)=0↔_;rw [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero];simp only [Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨(u,-v),?_⟩
    rw [hd 0 u (-v),map_neg,neg_neg,hu,hv]
   ·
    rintro ⟨⟨u,v⟩,huv⟩;rw [hd 0 u v,Prod.mk.injEq] at huv;exact ⟨⟨u,huv.1⟩,⟨-v,by rw [map_neg,huv.2]⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
 | succ j =>
  have q0:∀ p:KObj R M zs (j+2)×KObj R M zs (j+1),
    p∈LinearMap.ker (kD R M (z :: zs) (j+1))↔p.1∈LinearMap.ker (kD R M zs (j+1))∧p.2∈LinearMap.ker (kD R M zs j):=by
   intro ⟨a,b⟩;simp only [LinearMap.mem_ker,hd j a b,Prod.mk_eq_zero,neg_eq_zero]
  let Φ : LinearMap.ker (kD R M (z :: zs) (j+1)) →ₗ[R]
    (KH R M zs (j+2)×KH R M zs (j+1)) :=
   {
    toFun:=fun p =>
     (Submodule.Quotient.mk ⟨p.1.1,((q0 p.1).mp p.2).1⟩,Submodule.Quotient.mk ⟨p.1.2,((q0 p.1).mp p.2).2⟩)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hΦ_surj:Surjective Φ := by
   rintro ⟨x,y⟩;obtain ⟨⟨a,ha⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨⟨b,hb⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ y;exact ⟨⟨(a,b),(q0 (a,b)).mpr ⟨ha,hb⟩⟩,rfl⟩
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (kD R M (z :: zs) (j+2))).comap
     (LinearMap.ker (kD R M (z :: zs) (j+1))).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker];change (Submodule.Quotient.mk _,Submodule.Quotient.mk _)=0↔_;rw [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero];simp only [Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨(u,-v),?_⟩
    rw [hd (j+1) u (-v),map_neg,neg_neg,hu,hv]
   ·
    rintro ⟨⟨u,v⟩,huv⟩;rw [hd (j+1) u v,Prod.mk.injEq] at huv;exact ⟨⟨u,huv.1⟩,⟨-v,by rw [map_neg,huv.2]⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
lemma kh_cons_regular {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:IsSMulRegular M z) (k : ℕ) :
  Nonempty (KH R M (z :: zs) k ≃ₗ[R]
   KH R (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs k):=by
 let zM:Submodule R M:=LinearMap.range (z•LinearMap.id (R:=R) (M:=M));let Mbar:=M⧸zM;let π : M →ₗ[R] Mbar:=zM.mkQ;have hπ_surj:Surjective π := Submodule.mkQ_surjective zM
 have hπ_ker:∀ (k' : ℕ) (x:KObj R M zs k'),kMap π zs k' x=0↔∃ y:KObj R M zs k',z•y=x:=by
  intro k' x
  have h1:=kMap_exact (R:=R) (i:=z•LinearMap.id (R:=R) (M:=M)) (p := π)
   (Submodule.ker_mkQ zM).symm zs k'
  have h2:kMap (z•LinearMap.id (R:=R) (M:=M)) zs k'=z•LinearMap.id:=by
   clear x h1
   induction zs generalizing k' with
   | nil =>
    cases k' with
    | zero=>rfl
    | succ _=>ext ⟨⟩
   | cons w ws ih =>
    cases k' with
    | zero=>exact ih 0
    | succ j =>
     apply LinearMap.ext;rintro ⟨a,b⟩
     exact Prod.ext (congrFun (congrArg DFunLike.coe (ih (j+1))) a)
      (congrFun (congrArg DFunLike.coe (ih j)) b)
  rw [← LinearMap.mem_ker,← h1,h2];simp [LinearMap.mem_range]
 cases k with
 | zero =>
  let Φ : KObj R M zs 0 →ₗ[R] KH R Mbar zs 0:=(LinearMap.range (kD R Mbar zs 0)).mkQ.comp (kMap π zs 0);have hΦ_surj:Surjective Φ := (Submodule.mkQ_surjective _).comp (kMap_surjective hπ_surj zs 0)
  have hΦ_ker:LinearMap.ker Φ = LinearMap.range (kD R M (z :: zs) 0):=by
   ext a;simp only [LinearMap.mem_ker,Φ,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range];constructor
   ·
    rintro ⟨ubar,hubar⟩;obtain ⟨u,rfl⟩:=kMap_surjective hπ_surj zs 1 ubar;rw [← kMap_d π zs 0 u,← sub_eq_zero,← map_sub] at hubar;obtain ⟨b,hb⟩:=(hπ_ker 0 (a - kD R M zs 0 u)).mp (by rw [← neg_eq_zero,← map_neg,neg_sub];exact hubar)
    refine ⟨(u,b),?_⟩
    change kD R M zs 0 u+z•b=a;rw [hb];abel
   ·
    rintro ⟨⟨u,b⟩,rfl⟩
    refine ⟨kMap π zs 1 u,?_⟩
    change kD R Mbar zs 0 (kMap π zs 1 u)=kMap π zs 0 (kD R M zs 0 u+z•b);rw [map_add,kMap_d π zs 0 u];have hzb:kMap π zs 0 (z•b)=0:=(hπ_ker 0 (z•b)).mpr ⟨b,rfl⟩;rw [hzb,add_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
 | succ i =>
  have q0:∀ p:LinearMap.ker (kD R M (z :: zs) i),kMap π zs (i+1) p.1.1∈LinearMap.ker (kD R Mbar zs i):=by
   intro ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker,← kMap_d π zs i a]
   have h1:kD R M zs i a+z•b=0:=by
    cases i with
    | zero=>exact LinearMap.mem_ker.mp hab
    | succ j=>exact congrArg Prod.fst (LinearMap.mem_ker.mp hab)
   have ha:kD R M zs i a = -(z•b):=eq_neg_of_add_eq_zero_left h1;rw [ha,map_neg,neg_eq_zero];exact (hπ_ker i (z•b)).mpr ⟨b,rfl⟩
  let Φ : LinearMap.ker (kD R M (z :: zs) i) →ₗ[R] KH R Mbar zs (i+1) :=
   {
    toFun:=fun p=>Submodule.Quotient.mk ⟨kMap π zs (i+1) p.1.1,q0 p⟩
    map_add':=fun _ _=>by simp [map_add];rfl
    map_smul':=fun _ _=>by simp [map_smul];rfl }
  have hΦ_surj:Surjective Φ := by
   intro x;obtain ⟨⟨abar,habar⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨a,ha⟩:=kMap_surjective hπ_surj zs (i+1) abar
   have q4:kMap π zs i (kD R M zs i a)=0:=by
    rw [kMap_d π zs i a,ha];exact LinearMap.mem_ker.mp habar
   obtain ⟨b',hb'⟩:=(hπ_ker i (kD R M zs i a)).mp q4
   have hab:(a,-b')∈LinearMap.ker (kD R M (z :: zs) i):=by
    rw [LinearMap.mem_ker]
    cases i with
    | zero =>
     change kD R M zs 0 a+z•(-b')=0;rw [smul_neg,hb',add_neg_cancel]
    | succ j =>
     apply Prod.ext
     ·
      change kD R M zs (j+1) a+z•(-b')=0;rw [smul_neg,hb',add_neg_cancel]
     ·
      change -(kD R M zs j (-b'))=0;rw [map_neg,neg_neg];apply kObj_regular hz zs j;dsimp only;rw [smul_zero,← map_smul,hb',kD_sq zs j a]
   refine ⟨⟨(a,-b'),hab⟩,?_⟩
   change Submodule.Quotient.mk (⟨kMap π zs (i+1) a,q0 ⟨(a,-b'),hab⟩⟩ : LinearMap.ker (kD R Mbar zs i))=Submodule.Quotient.mk (⟨abar,habar⟩ : LinearMap.ker (kD R Mbar zs i));congr 1;exact Subtype.ext ha
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (kD R M (z :: zs) (i+1))).comap
     (LinearMap.ker (kD R M (z :: zs) i)).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;simp only [LinearMap.mem_ker,Φ,LinearMap.coe_mk,AddHom.coe_mk,Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨ubar,hubar⟩;obtain ⟨u,rfl⟩:=kMap_surjective hπ_surj zs (i+2) ubar;rw [← kMap_d π zs (i+1) u] at hubar
    have q3:kMap π zs (i+1) (a - kD R M zs (i+1) u)=0:=by
     rw [map_sub,hubar,sub_self]
    obtain ⟨v,hv⟩:=(hπ_ker (i+1) (a - kD R M zs (i+1) u)).mp q3
    have q1:a=kD R M zs (i+1) u+z•v:=by rw [hv];abel
    have h1:kD R M zs i a+z•b=0:=by
     cases i with
     | zero=>exact LinearMap.mem_ker.mp hab
     | succ j=>exact congrArg Prod.fst (LinearMap.mem_ker.mp hab)
    have q2 : -(kD R M zs i v)=b:=by
     apply kObj_regular hz zs i;dsimp only;rw [smul_neg,← map_smul]
     have h2:kD R M zs i a=kD R M zs i (z•v):=by
      rw [q1,map_add,kD_sq zs i u,zero_add]
     rw [← h2];exact (eq_neg_of_add_eq_zero_right h1).symm
    refine ⟨(u,v),?_⟩
    apply Prod.ext
    · exact q1.symm
    · exact q2
   ·
    rintro ⟨⟨u,v⟩,huv⟩;have h1:kD R M zs (i+1) u+z•v=a:=congrArg Prod.fst huv
    refine ⟨kMap π zs (i+2) u,?_⟩
    rw [← kMap_d π zs (i+1) u,← h1,map_add];have hzv:kMap π zs (i+1) (z•v)=0:=(hπ_ker (i+1) (z•v)).mpr ⟨v,rfl⟩;rw [hzv,add_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
def KRegular {R:Type u} [CommRing R] :
  (M:Type u) → [AddCommGroup M] → [Module R M]→List R→Prop
 | _,_,_,[]=>True
 | M,_,_,z :: zs =>
  IsSMulRegular M z∧KRegular (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs
lemma kh_zero_regular {R:Type u} [CommRing R] :
  ∀ (zs:List R) (M:Type u) [AddCommGroup M] [Module R M],KRegular M zs→∀ i : ℕ,Subsingleton (KH R M zs (i+1))
 | [],M,_,_,_,i=>kh_zero [] (i+1) (by simp)
 | z :: zs,M,_,_,⟨hz,hrest⟩,i=>by
  obtain ⟨e⟩:=kh_cons_regular z zs hz (i+1);have : Subsingleton (KH R (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs (i+1)):=kh_zero_regular zs _ hrest i;exact e.toEquiv.subsingleton
private def kTensorEquiv {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),(M ⊗[R] KObj R R zs k) ≃ₗ[R] KObj R M zs k
 | [],0=>TensorProduct.rid R M
 | [],_+1 =>
  {
   toFun:=fun _=>PUnit.unit
   invFun:=fun _=>0
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>rfl
    | tmul m u =>
     have : u=0:=Subsingleton.elim u 0;rw [this,tmul_zero]
    | add t₁ t₂ ih₁ ih₂=>rw [← ih₁,← ih₂,add_zero]
   right_inv:=fun _=>rfl }
 | _ :: zs,0=>kTensorEquiv zs 0
 | _ :: zs,i+1 =>
  (TensorProduct.prodRight R R M (KObj R R zs (i+1)) (KObj R R zs i)).trans
   (LinearEquiv.prodCongr (kTensorEquiv zs (i+1)) (kTensorEquiv zs i))
private lemma kTensorEquiv_d {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (t:M ⊗[R] KObj R R zs (k+1)),
   kTensorEquiv (M:=M) zs k (LinearMap.lTensor M (kD R R zs k) t)=kD R M zs k (kTensorEquiv (M:=M) zs (k+1) t)
 | [],0,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp [kD]
  | tmul m u=>simp [kD,kTensorEquiv]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
 | [],_+1,_=>rfl
 | z :: zs,0,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul m p =>
   rcases p with ⟨a,b⟩
   have ih0:=kTensorEquiv_d (M:=M) zs 0 (m ⊗ₜ[R] a);simp only [LinearMap.lTensor_tmul] at ih0 ⊢
   change kTensorEquiv (M:=M) zs 0 (m ⊗ₜ[R] (kD R R zs 0 a+z•b)) =
    kD R M zs 0 (kTensorEquiv (M:=M) zs 1 (m ⊗ₜ[R] a))+z•kTensorEquiv (M:=M) zs 0 (m ⊗ₜ[R] b)
   rw [tmul_add,map_add,TensorProduct.tmul_smul,map_smul,ih0]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
 | z :: zs,i+1,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul m p =>
   rcases p with ⟨a,b⟩
   have ih1:=kTensorEquiv_d (M:=M) zs (i+1) (m ⊗ₜ[R] a);have ih2:=kTensorEquiv_d (M:=M) zs i (m ⊗ₜ[R] b);simp only [LinearMap.lTensor_tmul] at ih1 ih2 ⊢;apply Prod.ext
   ·
    change kTensorEquiv (M:=M) zs (i+1) (m ⊗ₜ[R] (kD R R zs (i+1) a+z•b)) =
     kD R M zs (i+1) (kTensorEquiv (M:=M) zs (i+2) (m ⊗ₜ[R] a))+z•kTensorEquiv (M:=M) zs (i+1) (m ⊗ₜ[R] b)
    rw [tmul_add,map_add,TensorProduct.tmul_smul,map_smul,ih1]
   ·
    change kTensorEquiv (M:=M) zs i (m ⊗ₜ[R] (-(kD R R zs i b))) = -(kD R M zs i (kTensorEquiv (M:=M) zs (i+1) (m ⊗ₜ[R] b)))
    rw [tmul_neg,map_neg,ih2]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
lemma tor_koszul {R:Type u} [CommRing R]
  (zs:List R) (q3:KRegular R zs)
  (M:Type u) [AddCommGroup M] [Module R M] (i : ℕ) :
  Nonempty (torMod R M (R⧸ofList zs) i ≃ₗ[R] KH R M zs i):=by
 let KR:=kComplex R R zs;let ε : KObj R R zs 0 →ₗ[R] (R⧸ofList zs):=(ofList zs).mkQ.comp (kZeroEquiv R R zs).toLinearMap;have hε_surj:Surjective ε := (Submodule.mkQ_surjective _).comp (kZeroEquiv R R zs).surjective
 have hε_ker:LinearMap.range (kD R R zs 0)=LinearMap.ker ε := by
  have hr:=kD_range (R:=R) (M:=R) zs;rw [smul_eq_mul,mul_top] at hr;ext x;rw [LinearMap.mem_ker];change x∈(kD R R zs 0).range↔Submodule.Quotient.mk (kZeroEquiv R R zs x)=0;rw [Submodule.Quotient.mk_eq_zero,← hr,Submodule.mem_map]
  exact ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨y,hy,hyx⟩=>((kZeroEquiv R R zs).injective hyx)▸hy⟩
 have q1:∀ k : ℕ,Module.Projective R (KR.X k):=fun k=>kObj_projective zs k
 have hε_comp:∀ x:KR.X 1,ε ((KR.d 1 0).hom x)=0:=fun x=>by
  let x':KObj R R zs 1:=x;change ε (kD R R zs 0 x')=0;rw [← LinearMap.mem_ker,← hε_ker];exact ⟨x',rfl⟩
 have hε_exact:∀ x:KR.X 0,ε x=0→∃ y:KR.X 1,(KR.d 1 0).hom y=x:=fun x hx=>by
  let x':KObj R R zs 0:=x;have hx' : ε x'=0:=hx;obtain ⟨y,hy⟩:=LinearMap.mem_range.mp (hε_ker.symm▸LinearMap.mem_ker.mpr hx');exact ⟨y,by rw [kComplex_d];exact hy⟩
 have q0:∀ n : ℕ,∀ x:KR.X (n+1),(KR.d (n+1) n).hom x=0→∃ y:KR.X (n+2),(KR.d (n+2) (n+1)).hom y=x:=fun n x hx=>by
  let x':KObj R R zs (n+1):=x
  have hx':kD R R zs n x'=0:=by rw [← kComplex_d];exact hx
  have hsub:Subsingleton (KH R R zs (n+1)):=kh_zero_regular zs R q3 n;have hq0:(Submodule.Quotient.mk ⟨x',LinearMap.mem_ker.mpr hx'⟩ : KH R R zs (n+1))=0:=Subsingleton.elim _ 0;rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range] at hq0;obtain ⟨y,hy⟩:=hq0;exact ⟨y,by rw [kComplex_d];exact hy⟩
 let P:ProjectiveResolution (ModuleCat.of R (R⧸ofList zs)):=projectiveResolutionOfExact (R⧸ofList zs) KR q1 ε hε_surj hε_comp hε_exact q0;let F:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M);let e1:torMod R M (R⧸ofList zs) i ≅ ((F.mapHomologicalComplex _).obj P.complex).homology i:=P.isoLeftDerivedObj F i;have hPK:P.complex=KR:=rfl
 let q2:(F.mapHomologicalComplex _).obj KR ≅ kComplex R M zs :=
  HomologicalComplex.Hom.isoOfComponents
   (fun k=>(kTensorEquiv (R:=R) (M:=M) zs k).toModuleIso)
   (fun k l hkl=>by
    have hk:k=l+1:=by
     change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro t
    change ((kComplex R M zs).d (l+1) l).hom (kTensorEquiv (M:=M) zs (l+1) t)=kTensorEquiv (M:=M) zs l (LinearMap.lTensor M ((KR.d (l+1) l).hom) t)
    rw [kComplex_d,kComplex_d]
    exact (kTensorEquiv_d (M:=M) zs l t).symm)
 let e2:((F.mapHomologicalComplex _).obj P.complex).homology i ≅ (kComplex R M zs).homology i:=(HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i).mapIso q2;obtain ⟨e3⟩:=kh_equiv (R:=R) (M:=M) zs i;exact ⟨(e1 ≪≫ e2).toLinearEquiv.trans e3⟩
noncomputable def koszulEuler (R M:Type u) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ℤ :=
 ∑ i∈Finset.range (zs.length+1),(-1 : ℤ) ^ i*(Module.length R (KH R M zs i)).toNat
lemma kh_les {R A B C:Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p) (zs:List R) :
  ∃ (f:∀ n,KH R A zs n →ₗ[R] KH R B zs n)
   (g:∀ n,KH R B zs n →ₗ[R] KH R C zs n)
   (δ : ∀ n,KH R C zs (n+1) →ₗ[R] KH R A zs n),
   (∀ n,Function.Exact (δ n) (f n)) ∧
   (∀ n,Function.Exact (f n) (g n)) ∧
   (∀ n,Function.Exact (g (n+1)) (δ n)) ∧
   Surjective (g 0):=by
 let KA:=kComplex R A zs;let KB:=kComplex R B zs;let KC:=kComplex R C zs
 let fi:KA ⟶ KB :=
  {
   f:=fun n=>ModuleCat.ofHom (kMap i zs n)
   comm':=fun k l hkl=>by
    have hk:k=l+1:=by change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((KB.d (l+1) l).hom) (kMap i zs (l+1) x)=kMap i zs l (((KA.d (l+1) l).hom) x);rw [kComplex_d,kComplex_d]
    exact (kMap_d i zs l x).symm }
 let fp:KB ⟶ KC :=
  {
   f:=fun n=>ModuleCat.ofHom (kMap p zs n)
   comm':=fun k l hkl=>by
    have hk:k=l+1:=by change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((KC.d (l+1) l).hom) (kMap p zs (l+1) x)=kMap p zs l (((KB.d (l+1) l).hom) x);rw [kComplex_d,kComplex_d]
    exact (kMap_d p zs l x).symm }
 have q4:CategoryTheory.CategoryStruct.comp fi fp=0:=by
  apply HomologicalComplex.hom_ext;intro n;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change kMap p zs n (kMap i zs n x)=0;rw [← LinearMap.mem_ker,← kMap_exact hip zs n];exact ⟨x,rfl⟩
 let S:ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ):=ShortComplex.mk fi fp q4
 have hS:S.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n
  have q3:Mono (S.map (HomologicalComplex.eval _ _ n)).f:=by
   rw [ModuleCat.mono_iff_injective];exact kMap_injective hi zs n
  have q7:Epi (S.map (HomologicalComplex.eval _ _ n)).g:=by
   rw [ModuleCat.epi_iff_surjective];exact kMap_surjective hp zs n
  have hex:(S.map (HomologicalComplex.eval _ _ n)).Exact:=by
   rw [CategoryTheory.ShortComplex.moduleCat_exact_iff];intro x hx;let x':KObj R B zs n:=x;have hx':kMap p zs n x'=0:=hx;obtain ⟨a,ha⟩:=LinearMap.mem_range.mp ((kMap_exact hip zs n).symm▸LinearMap.mem_ker.mpr hx');exact ⟨a,ha⟩
  exact { exact:=hex,mono_f:=q3,epi_g:=q7 }
 let eA (n : ℕ) : KA.homology n ≃ₗ[R] KH R A zs n:=(kh_equiv (R:=R) (M:=A) zs n).some;let eB (n : ℕ) : KB.homology n ≃ₗ[R] KH R B zs n:=(kh_equiv (R:=R) (M:=B) zs n).some;let eC (n : ℕ) : KC.homology n ≃ₗ[R] KH R C zs n:=(kh_equiv (R:=R) (M:=C) zs n).some
 let f (n : ℕ) : KH R A zs n →ₗ[R] KH R B zs n:=(eB n).toLinearMap.comp ((HomologicalComplex.homologyMap S.f n).hom.comp (eA n).symm.toLinearMap);let g (n : ℕ) : KH R B zs n →ₗ[R] KH R C zs n:=(eC n).toLinearMap.comp ((HomologicalComplex.homologyMap S.g n).hom.comp (eB n).symm.toLinearMap)
 let δ (n : ℕ) : KH R C zs (n+1) →ₗ[R] KH R A zs n:=(eA n).toLinearMap.comp ((hS.δ (n+1) n rfl).hom.comp (eC (n+1)).symm.toLinearMap)
 refine ⟨f,g,δ,?_,?_,?_,?_⟩
 ·
  intro n x;have hex:=(CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₁ (n+1) n rfl);constructor
  ·
   intro hx;have hx':(HomologicalComplex.homologyMap S.f n).hom ((eA n).symm x)=0:=(eB n).injective (by simpa [f] using hx);obtain ⟨y,hy⟩:=hex ((eA n).symm x) hx';exact ⟨eC (n+1) y,by simp [δ,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₃.homology (n+1) ⟶ S.X₂.homology n =>
    φ.hom ((eC (n+1)).symm z)) (hS.δ_comp (n+1) n rfl)
   simp only [f,δ,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (HomologicalComplex.homologyMap S.f n).hom ((hS.δ (n+1) n rfl).hom ((eC (n+1)).symm z))=0
    from q6,map_zero]
 ·
  intro n x;have hex:=(CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₂ n);constructor
  ·
   intro hx;have hx':(HomologicalComplex.homologyMap S.g n).hom ((eB n).symm x)=0:=(eC n).injective (by simpa [g] using hx);obtain ⟨y,hy⟩:=hex ((eB n).symm x) hx';exact ⟨eA n y,by simp [f,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have h0:CategoryTheory.CategoryStruct.comp (HomologicalComplex.homologyMap S.f n)
     (HomologicalComplex.homologyMap S.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero]
   have q6:=congrArg (fun φ : S.X₁.homology n ⟶ S.X₃.homology n =>
    φ.hom ((eA n).symm z)) h0
   simp only [g,f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (HomologicalComplex.homologyMap S.g n).hom
     ((HomologicalComplex.homologyMap S.f n).hom ((eA n).symm z))=0 from q6,map_zero]
 ·
  intro n x;have hex:=(CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₃ (n+1) n rfl);constructor
  ·
   intro hx;have hx':(hS.δ (n+1) n rfl).hom ((eC (n+1)).symm x)=0:=(eA n).injective (by simpa [δ] using hx);obtain ⟨y,hy⟩:=hex ((eC (n+1)).symm x) hx';exact ⟨eB (n+1) y,by simp [g,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₂.homology (n+1) ⟶ S.X₁.homology n =>
    φ.hom ((eB (n+1)).symm z)) (hS.comp_δ (n+1) n rfl)
   simp only [δ,g,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (hS.δ (n+1) n rfl).hom
     ((HomologicalComplex.homologyMap S.g (n+1)).hom ((eB (n+1)).symm z))=0 from q6,map_zero]
 ·
  intro c
  have q0:Epi (S.g.f 0):=by
   rw [ModuleCat.epi_iff_surjective];exact kMap_surjective hp zs 0
  have q1:Epi (HomologicalComplex.opcyclesMap S.g 0):=epi_of_epi_fac (HomologicalComplex.p_opcyclesMap S.g 0)
  have q2:CategoryTheory.CategoryStruct.comp (HomologicalComplex.homologyMap S.g 0)
    (ChainComplex.isoHomologyι₀ KC).hom =
    CategoryTheory.CategoryStruct.comp (ChainComplex.isoHomologyι₀ KB).hom
     (HomologicalComplex.opcyclesMap S.g 0) :=
   HomologicalComplex.homologyι_naturality S.g 0
  have q5:Epi (HomologicalComplex.homologyMap S.g 0):=by
   have h1:=congrArg (fun φ=>CategoryTheory.CategoryStruct.comp φ (ChainComplex.isoHomologyι₀ KC).inv) q2
   simp only [CategoryTheory.Category.assoc,Iso.hom_inv_id,Category.comp_id] at h1;rw [h1];exact epi_comp _ _
  obtain ⟨b,hb⟩:=(ModuleCat.epi_iff_surjective _).mp q5 ((eC 0).symm c);exact ⟨eB 0 b,by simp [g,hb]⟩
private lemma length_nat_kernel_range {R M N:Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f:M →ₗ[R] N) (hM:IsFiniteLength R M) :
  (Module.length R M).toNat=(Module.length R (LinearMap.ker f)).toNat+(Module.length R (LinearMap.range f)).toNat:=by
 have h1:Module.length R M=Module.length R (LinearMap.ker f)+Module.length R (LinearMap.range f):=by
  have hq:=Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
   Subtype.val_injective (Submodule.mkQ_surjective _)
   (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ,Submodule.range_subtype]))
  rw [hq,(f.quotKerEquivRange).length_eq]
 have q2:Module.length R M ≠ ⊤ := Module.length_ne_top_iff.mpr hM;have q1:Module.length R (LinearMap.ker f) ≠ ⊤ := ne_top_of_le_ne_top q2 (Module.length_le_of_injective (LinearMap.ker f).subtype Subtype.val_injective);have q0:Module.length R (LinearMap.range f) ≠ ⊤ := ne_top_of_le_ne_top q2 (Module.length_le_of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f))
 rw [h1,ENat.toNat_add q1 q0]
lemma koszul_additive {R A B C:Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p) (zs:List R)
  (hA:∀ k,IsFiniteLength R (KH R A zs k))
  (hB:∀ k,IsFiniteLength R (KH R B zs k))
  (hC:∀ k,IsFiniteLength R (KH R C zs k)) :
  koszulEuler R B zs=koszulEuler R A zs+koszulEuler R C zs:=by
 obtain ⟨f,g,δ,h1,h2,h3,hg0⟩:=kh_les i p hi hp hip zs;let r (n : ℕ) : ℤ := (Module.length R (LinearMap.range (δ n))).toNat
 have q4:((Module.length R (KH R B zs 0)).toNat : ℤ) -
   ((Module.length R (KH R A zs 0)).toNat : ℤ) -
   ((Module.length R (KH R C zs 0)).toNat : ℤ) = - r 0:=by
  have hA0:=length_nat_kernel_range (f 0) (hA 0);have hB0:=length_nat_kernel_range (g 0) (hB 0);have hkA:LinearMap.ker (f 0)=LinearMap.range (δ 0):=LinearMap.exact_iff.mp (h1 0);have hkB:LinearMap.ker (g 0)=LinearMap.range (f 0):=LinearMap.exact_iff.mp (h2 0);have hrC:LinearMap.range (g 0) = ⊤ := LinearMap.range_eq_top.mpr hg0;rw [hkA] at hA0;rw [hkB,hrC,Module.length_top] at hB0;dsimp only [r];omega
 have q3:∀ n : ℕ,
   ((Module.length R (KH R B zs (n+1))).toNat : ℤ) -
    ((Module.length R (KH R A zs (n+1))).toNat : ℤ) -
    ((Module.length R (KH R C zs (n+1))).toNat : ℤ) =
   - r (n+1) - r n:=by
  intro n;have hAn:=length_nat_kernel_range (f (n+1)) (hA (n+1));have hBn:=length_nat_kernel_range (g (n+1)) (hB (n+1));have hCn:=length_nat_kernel_range (δ n) (hC (n+1));have hkA:LinearMap.ker (f (n+1))=LinearMap.range (δ (n+1)):=LinearMap.exact_iff.mp (h1 (n+1));have hkB:LinearMap.ker (g (n+1))=LinearMap.range (f (n+1)):=LinearMap.exact_iff.mp (h2 (n+1))
  have hkC:LinearMap.ker (δ n)=LinearMap.range (g (n+1)):=LinearMap.exact_iff.mp (h3 n);rw [hkA] at hAn;rw [hkB] at hBn;rw [hkC] at hCn;dsimp only [r];omega
 have q2:∀ m : ℕ,
   ∑ k∈Finset.range (m+1),
    (-1 : ℤ) ^ k *
     (((Module.length R (KH R B zs k)).toNat : ℤ) -
      ((Module.length R (KH R A zs k)).toNat : ℤ) -
      ((Module.length R (KH R C zs k)).toNat : ℤ)) =
   (-1 : ℤ) ^ (m+1)*r m:=by
  intro m
  induction m with
  | zero =>
   rw [Finset.sum_range_one,pow_zero,one_mul,pow_one,q4];ring
  | succ m ih =>
   rw [Finset.sum_range_succ,ih,q3 m];ring
 have q0:r zs.length=0:=by
  have : Subsingleton (KH R C zs (zs.length+1)):=kh_zero zs (zs.length+1) (Nat.lt_succ_self _)
  have : Subsingleton (LinearMap.range (δ zs.length)) :=
   subsingleton_iff_forall_eq 0 |>.mpr fun z=>by
    rcases z with ⟨y,⟨x,rfl⟩⟩
    apply Subtype.ext;change δ zs.length x=0;rw [Subsingleton.elim x 0,map_zero]
  dsimp only [r];rw [Module.length_eq_zero];rfl
 have q5:=q2 zs.length;rw [q0,mul_zero] at q5;unfold koszulEuler
 have q1 :
   ∑ k∈Finset.range (zs.length+1),
    (-1 : ℤ) ^ k *
     (((Module.length R (KH R B zs k)).toNat : ℤ) -
      ((Module.length R (KH R A zs k)).toNat : ℤ) -
      ((Module.length R (KH R C zs k)).toNat : ℤ)) =
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (KH R B zs k)).toNat) -
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (KH R A zs k)).toNat) -
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (KH R C zs k)).toNat):=by
  simp only [mul_sub,Finset.sum_sub_distrib]
 linarith
end KoszulComplex
section KoszulPositivity
open IsLocalRing
lemma finiteLength_of_ann_radical {A M:Type u} [CommRing A]
  [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
  (h:(annihilator A M).radical=maximalIdeal A∨Subsingleton M) :
  IsFiniteLength A M:=by
 rcases h with hrad | q4
 ·
  have hfg:(maximalIdeal A).FG:=IsNoetherian.noetherian (maximalIdeal A)
  have q5:∃ k : ℕ,maximalIdeal A ^ k ≤ annihilator A M:=by
   have hle:maximalIdeal A ≤ (annihilator A M).radical:=hrad.symm.le;exact Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
  obtain ⟨k,hk⟩:=q5
  suffices ∀ (k : ℕ) (N:Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],maximalIdeal A ^ k ≤ annihilator A N→IsFiniteLength A N from
   this k M hk
  intro k
  induction k with
  | zero =>
   intro N _ _ _ hN;have h1:(1:A)∈annihilator A N:=hN (by simp)
   have : Subsingleton N:=subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
    have:=Module.mem_annihilator.mp h1 x;simpa using this
   rw [← Module.length_ne_top_iff,Module.length_eq_zero];exact ENat.zero_ne_top
  | succ k ih =>
   intro N _ _ _ hN;let J:Submodule A N:=maximalIdeal A•(⊤ : Submodule A N);have : Module.Finite A J:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
   have q1:IsFiniteLength A J:=ih J (fun a ha=>by
    rw [Module.mem_annihilator];intro ⟨y,hy⟩;apply Subtype.ext;change a•y=0
    refine Submodule.smul_induction_on hy ?_ ?_
    ·
     intro r hr z _;rw [smul_smul]
     have q6:a*r∈maximalIdeal A ^ (k+1):=by
      rw [pow_succ];exact mul_mem_mul ha hr
     exact Module.mem_annihilator.mp (hN q6) z
    ·
     intro u v hu hv
     rw [smul_add,hu,hv,add_zero])
   let kA:=A⧸maximalIdeal A
   letI : Field kA:=Ideal.Quotient.field (maximalIdeal A)
   have q0:∀ a∈maximalIdeal A,∀ q:N⧸J,a•q=0:=fun a ha q=>by
    obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective J q
    change Submodule.Quotient.mk (p:=J) (a•x)=0
    rw [Submodule.Quotient.mk_eq_zero];exact Submodule.smul_mem_smul ha Submodule.mem_top
   letI : Module kA (N⧸J) :=
    {
     smul:=fun r q=>Quotient.liftOn' r (fun a=>a•q) (fun a b hab=>by
      have q4:b - a∈maximalIdeal A:=by
       simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
      have hba:b=a+(b - a):=by ring
      rw [hba,add_smul,q0 _ q4 q,add_zero])
     one_smul:=fun q=>one_smul A q
     mul_smul:=fun r s q=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b q
     smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
     smul_add:=fun r q₁ q₂=>Quotient.inductionOn' r fun a=>smul_add a q₁ q₂, add_smul:=fun r s q=>Quotient.inductionOn₂' r s fun a b=>add_smul a b q
     zero_smul:=fun q=>zero_smul A q }
   haveI : IsScalarTower A kA (N⧸J):=⟨fun a r q=>Quotient.inductionOn' r fun b=>mul_smul a b q⟩
   have : Module.Finite kA (N⧸J):=Module.Finite.of_restrictScalars_finite A kA (N⧸J);have q2:Module.length A (N⧸J)=Module.length kA (N⧸J):=Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
   have q3:IsFiniteLength A (N⧸J):=by
    rw [← Module.length_ne_top_iff,q2,Module.length_eq_finrank];exact ENat.coe_ne_top _
   rw [← Module.length_ne_top_iff]
   rw [Module.length_eq_add_of_exact J.subtype J.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective J) (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ,Submodule.range_subtype]))]
   exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr q1,Module.length_ne_top_iff.mpr q3⟩
 ·
  rw [← Module.length_ne_top_iff,Module.length_eq_zero];exact ENat.zero_ne_top
lemma induction_prime_support {A M:Type u} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]
  (Pred:∀ (N:Type u) [AddCommGroup N] [Module A N],Prop)
  (q8:∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂],(N₁ ≃ₗ[A] N₂)→Pred N₁ → Pred N₂)
  (q11:∀ (N:Type u) [AddCommGroup N] [Module A N],Subsingleton N→Pred N)
  (q7:∀ (P:Ideal A),P.IsPrime→annihilator A M ≤ P→Pred (A⧸P))
  (q12:∀ (N₁ N₂ N₃ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
   [AddCommGroup N₃] [Module A N₃] (i:N₁ →ₗ[A] N₂) (p:N₂ →ₗ[A] N₃),
   Injective i→Surjective p→LinearMap.range i=LinearMap.ker p →
   Module.Finite A N₁ → Module.Finite A N₂ → Module.Finite A N₃ →
   annihilator A M ≤ annihilator A N₁ →
   annihilator A M ≤ annihilator A N₂ →
   annihilator A M ≤ annihilator A N₃ →
   Pred N₁ → Pred N₃ → Pred N₂) :
  Pred M:=by
 let S:Set (Submodule A M):={ N:Submodule A M | Pred N };have q14:(⊥ : Submodule A M)∈S:=q11 (⊥ : Submodule A M) inferInstance;obtain ⟨N₀,hN₀_mem,hN₀_max⟩:=set_has_maximal_iff_noetherian.mpr (inferInstance:IsNoetherian A M) S ⟨⊥,q14⟩
 by_cases htop:N₀ = ⊤
 ·
  subst htop;exact q8 (⊤ : Submodule A M) M Submodule.topEquiv hN₀_mem
 ·
  have hnt:∃ x:M⧸N₀,x≠0:=by
   by_contra h;push Not at h
   apply htop;rw [eq_top_iff];intro m _;exact (Submodule.Quotient.mk_eq_zero N₀).mp (h (Submodule.Quotient.mk m))
  let elAnn (x:M⧸N₀) : Ideal A :=
   {
    carrier:={ a:A | a•x=0 }, add_mem':=fun {a b} ha hb=>by simp only [Set.mem_setOf_eq] at ha hb ⊢;rw [add_smul,ha,hb,add_zero]
    zero_mem':=by simp
    smul_mem':=fun r {a} ha=>by simp only [Set.mem_setOf_eq] at ha ⊢;rw [smul_eq_mul,mul_smul,ha,smul_zero] }
  let T:Set (Ideal A):={ I:Ideal A | ∃ x:M⧸N₀,x≠0∧I=elAnn x };obtain ⟨x_init,hx_init⟩:=hnt
  obtain ⟨P,⟨x₀,hx₀_ne,rfl⟩,hP_max⟩ :=
   set_has_maximal_iff_noetherian.mpr (inferInstance:IsNoetherian A A) T
    ⟨elAnn x_init,x_init,hx_init,rfl⟩
  have q1:(elAnn x₀).IsPrime:=by
   refine ⟨?_,?_⟩
   ·
    intro h1;have q13:(1:A)∈elAnn x₀ := h1.symm▸Submodule.mem_top;exact hx₀_ne (by simpa [elAnn] using q13)
   ·
    intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha,hb⟩
    have hbx:b•x₀ ≠ 0:=hb
    have hle:elAnn x₀ ≤ elAnn (b•x₀):=fun r hr=>by
     change r•(b•x₀)=0;rw [smul_comm,hr,smul_zero]
    have heq:elAnn x₀ = elAnn (b•x₀):=eq_of_le_of_not_lt hle (hP_max (elAnn (b•x₀)) ⟨b•x₀,hbx,rfl⟩)
    have q5:a∈elAnn (b•x₀):=by
     change a•(b•x₀)=0;rw [← mul_smul];exact hab
    exact ha (heq▸q5)
  have q2:annihilator A M ≤ elAnn x₀ := fun a ha=>by
   obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective N₀ x₀
   change Submodule.Quotient.mk (p:=N₀) (a•m)=0
   rw [Module.mem_annihilator.mp ha m,Submodule.Quotient.mk_zero]
  have q3:Pred (A⧸elAnn x₀):=q7 (elAnn x₀) q1 q2;obtain ⟨m₀,hm₀⟩:=Submodule.Quotient.mk_surjective N₀ x₀;let N₁ : Submodule A M:=N₀ ⊔ Submodule.span A {m₀}
  have hN₀_lt:N₀ < N₁ := by
   refine lt_of_le_of_ne le_sup_left fun heq=>hx₀_ne ?_
   rw [← hm₀,Submodule.Quotient.mk_eq_zero,heq];exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  let q10:N₀ →ₗ[A] N₁ := Submodule.inclusion le_sup_left;let K:Submodule A N₁ := N₀.comap N₁.subtype
  let ψ : A →ₗ[A] (N₁ ⧸ K) :=
   {
    toFun:=fun a=>Submodule.Quotient.mk
     ⟨a•m₀,Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl))⟩
    map_add':=fun a b=>by
     change Submodule.Quotient.mk _=Submodule.Quotient.mk _+Submodule.Quotient.mk _;rw [← Submodule.Quotient.mk_add];congr 1;apply Subtype.ext;exact add_smul a b m₀
    map_smul':=fun r a=>by
     change Submodule.Quotient.mk _=r•Submodule.Quotient.mk _;rw [← Submodule.Quotient.mk_smul]
     congr 1;apply Subtype.ext;exact mul_smul r a m₀ }
  have hψ_surj:Surjective ψ := fun q=>by
   obtain ⟨⟨y,hy⟩,rfl⟩:=Submodule.Quotient.mk_surjective K q;rw [Submodule.mem_sup] at hy;obtain ⟨n,hn,z,hz,rfl⟩:=hy;rw [Submodule.mem_span_singleton] at hz;obtain ⟨a,rfl⟩:=hz
   refine ⟨a,?_⟩
   change Submodule.Quotient.mk (p:=K) ⟨a•m₀,_⟩=Submodule.Quotient.mk (p:=K) ⟨n+a•m₀,_⟩
   rw [Submodule.Quotient.eq];change a•m₀ - (n+a•m₀)∈N₀
   have : a•m₀ - (n+a•m₀) = -n:=by abel
   rw [this];exact N₀.neg_mem hn
  have hψ_ker:LinearMap.ker ψ = elAnn x₀ := by
   ext a;simp only [LinearMap.mem_ker,ψ,LinearMap.coe_mk,AddHom.coe_mk,Submodule.Quotient.mk_eq_zero,K,Submodule.mem_comap,Submodule.coe_subtype];change a•m₀ ∈ N₀ ↔ a•x₀ = 0;rw [← hm₀]
   change a•m₀ ∈ N₀ ↔ Submodule.Quotient.mk (p:=N₀) (a•m₀)=0
   rw [Submodule.Quotient.mk_eq_zero]
  let eQ:(A⧸elAnn x₀) ≃ₗ[A] (N₁ ⧸ K):=(Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective hψ_surj);have q4:Pred (N₁ ⧸ K):=q8 (A⧸elAnn x₀) (N₁ ⧸ K) eQ q3;have : Module.Finite A N₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N₀);have : Module.Finite A N₁ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N₁)
  have : Module.Finite A (N₁ ⧸ K):=inferInstance
  have hAnn_N₀ : annihilator A M ≤ annihilator A N₀ := fun a ha =>
   Module.mem_annihilator.mpr fun ⟨y,_⟩=>Subtype.ext (Module.mem_annihilator.mp ha y)
  have hAnn_N₁ : annihilator A M ≤ annihilator A N₁ := fun a ha =>
   Module.mem_annihilator.mpr fun ⟨y,_⟩=>Subtype.ext (Module.mem_annihilator.mp ha y)
  have q9:annihilator A M ≤ annihilator A (N₁ ⧸ K):=fun a ha =>
   Module.mem_annihilator.mpr fun q=>by
    obtain ⟨⟨y,hy⟩,rfl⟩:=Submodule.Quotient.mk_surjective K q;have h0:(⟨a•y,N₁.smul_mem a hy⟩ : N₁)=0:=Subtype.ext (Module.mem_annihilator.mp ha y)
    change Submodule.Quotient.mk (p:=K) (⟨a•y,N₁.smul_mem a hy⟩ : N₁)=0
    rw [h0,Submodule.Quotient.mk_zero]
  have q0:Injective q10:=Submodule.inclusion_injective le_sup_left
  have q6:LinearMap.range q10=LinearMap.ker K.mkQ:=by
   rw [Submodule.ker_mkQ];ext ⟨y,hy⟩
   exact ⟨fun ⟨⟨z,hz⟩,h⟩=>by
     have hzy:z=y:=congrArg (fun u:N₁=>(u:M)) h
     exact hzy▸hz,
    fun h=>⟨⟨y,h⟩,rfl⟩⟩
  have hPred_N₁ : Pred N₁ :=
   q12 N₀ N₁ (N₁ ⧸ K) q10 K.mkQ q0 (Submodule.mkQ_surjective K) q6
    inferInstance inferInstance inferInstance hAnn_N₀ hAnn_N₁ q9 hN₀_mem q4
  exact absurd hN₀_lt (hN₀_max N₁ hPred_N₁)
private lemma kMap_comp {R M₁ M₂ M₃ : Type u} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  (f:M₁ →ₗ[R] M₂) (g:M₂ →ₗ[R] M₃) :
  ∀ (zs:List R) (k : ℕ) (x:KObj R M₁ zs k),kMap g zs k (kMap f zs k x)=kMap (g.comp f) zs k x
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>kMap_comp f g zs 0 x
 | _ :: zs,i+1,(a,b)=>Prod.ext (kMap_comp f g zs (i+1) a) (kMap_comp f g zs i b)
private lemma kMap_id {R M:Type u} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (x:KObj R M zs k),kMap (LinearMap.id:M →ₗ[R] M) zs k x=x
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>kMap_id zs 0 x
 | _ :: zs,i+1,(a,b)=>Prod.ext (kMap_id zs (i+1) a) (kMap_id zs i b)
lemma koszul_sign {A:Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
  ∀ (zs:List A),(∀ z∈zs,z∈maximalIdeal A) →
  ∀ (M:Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],((annihilator A M⊔ofList zs).radical=maximalIdeal A∨Subsingleton M)→(∀ k,IsFiniteLength A (KH A M zs k))∧(supportDim A M < (zs.length:WithBot ℕ∞)→koszulEuler A M zs=0)∧(supportDim A M=(zs.length:WithBot ℕ∞)→0 < koszulEuler A M zs):=by
 intro zs hzs
 induction zs with
 | nil =>
  intro M _ _ _ hM
  have q59:∀ k,IsFiniteLength A (KH A M [] k):=fun k=>by
   have : Module.Finite A (KH A M [] k):=kh_finite [] k
   refine finiteLength_of_ann_radical ?_
   rcases hM with hrad | hsub
   ·
    simp only [Ideal.ofList_nil,sup_bot_eq] at hrad
    by_cases hnt:Subsingleton (KH A M [] k)
    · exact Or.inr hnt
    ·
     left
     refine le_antisymm ?_ ?_
     ·
      rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
      have hne:annihilator A (KH A M [] k) ≠ ⊤ := fun h1=>hnt <|
       subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) x
      exact le_maximalIdeal hne
     ·
      rw [← hrad]
      exact Ideal.radical_mono fun a ha =>
       Module.mem_annihilator.mpr (kh_smul_zero [] k (Module.mem_annihilator.mp ha))
   ·
    right
    cases k with
    | zero=>exact inferInstance
    | succ i=>exact kh_zero [] (i+1) (by simp)
  refine ⟨q59,?_,?_⟩
  ·
   intro hlt
   have q58:supportDim A M = ⊥ := by
    cases hd:supportDim A M with
    | bot=>rfl
    | coe d =>
     rw [hd] at hlt;simp only [List.length_nil,Nat.cast_zero] at hlt;exact absurd hlt (not_lt.mpr (WithBot.coe_le_coe.mpr (OrderBot.bot_le d)))
   have : Subsingleton M:=(Module.supportDim_eq_bot_iff_subsingleton A M).mp q58;have : Subsingleton (KH A M [] 0):=inferInstance;unfold koszulEuler;simp [Module.length_eq_zero]
  ·
   intro heq;have hnt:Nontrivial M:=(Module.supportDim_ne_bot_iff_nontrivial A M).mp (by rw [heq];simp);obtain ⟨e0⟩:=kh_zero_equiv (R:=A) (M:=M) []
   have q6:ofList ([] : List A)•(⊤ : Submodule A M) = ⊥ := by simp
   let eM:KH A M [] 0 ≃ₗ[A] M:=e0.trans ((Submodule.quotEquivOfEq _ _ q6).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
   have q17:0 < Module.length A (KH A M [] 0):=by
    rw [eM.length_eq];exact Module.length_pos
   have q0:Module.length A (KH A M [] 0) ≠ ⊤ := Module.length_ne_top_iff.mpr (q59 0)
   have q5:0 < (Module.length A (KH A M [] 0)).toNat:=by
    cases hL:Module.length A (KH A M [] 0) with
    | top=>exact absurd hL q0
    | coe n =>
     rw [hL] at q17;simpa using q17
   unfold koszulEuler;simp only [List.length_nil,zero_add,Finset.sum_range_one,pow_zero,one_mul];exact Int.natCast_pos.mpr q5
 | cons z zs ih =>
  have q34:z∈maximalIdeal A:=hzs z List.mem_cons_self
  have hzs':∀ w∈zs,w∈maximalIdeal A:=fun w hw=>hzs w (List.mem_cons_of_mem z hw)
  intro M _ _ _ hM
  have q24:∀ (N:Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],annihilator A M ≤ annihilator A N→∀ k,IsFiniteLength A (KH A N (z :: zs) k):=fun N _ _ _ hAnn k=>by
   have : Module.Finite A (KH A N (z :: zs) k):=kh_finite (z :: zs) k
   refine finiteLength_of_ann_radical ?_
   by_cases hsub:Subsingleton (KH A N (z :: zs) k)
   · exact Or.inr hsub
   ·
    rcases hM with hrad | hMsub
    ·
     left
     refine le_antisymm ?_ ?_
     ·
      rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
      have hne:annihilator A (KH A N (z :: zs) k) ≠ ⊤ := fun h1=>hsub <|
       subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) x
      exact le_maximalIdeal hne
     ·
      rw [← hrad]
      refine Ideal.radical_mono (sup_le ?_ ?_)
      ·
       intro a ha
       exact Module.mem_annihilator.mpr
        (kh_smul_zero (z :: zs) k (Module.mem_annihilator.mp (hAnn ha)))
      ·
       rw [ofList,span_le];intro w hw;exact Module.mem_annihilator.mpr (kh_smul_mem (z :: zs) k hw)
    ·
     right
     have h1:(1:A)∈annihilator A M:=Module.mem_annihilator.mpr fun m=>Subsingleton.elim _ _
     have : Subsingleton N:=subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
      simpa using Module.mem_annihilator.mp (hAnn h1) x
     have h0:∀ x:KH A N (z :: zs) k,(1:A)•x=0:=kh_smul_zero (z :: zs) k fun n=>Subsingleton.elim _ _
     exact subsingleton_iff_forall_eq 0 |>.mpr fun x=>by simpa using h0 x
  let Pred (N:Type u) [AddCommGroup N] [Module A N] : Prop:=(supportDim A N < ((z :: zs).length:WithBot ℕ∞)→koszulEuler A N (z :: zs)=0)∧(supportDim A N=((z :: zs).length:WithBot ℕ∞)→0 < koszulEuler A N (z :: zs))
  have q46:Pred M:=by
   refine induction_prime_support (A:=A) (M:=M) Pred ?_ ?_ ?_ ?_
   ·
    intro N₁ N₂ _ _ _ _ e ⟨h1,h2⟩;have q50:supportDim A N₁ = supportDim A N₂ := Module.supportDim_eq_of_equiv e
    have q54:koszulEuler A N₁ (z :: zs)=koszulEuler A N₂ (z :: zs):=by
     unfold koszulEuler
     refine Finset.sum_congr rfl fun k _ => ?_
     congr 2
     let q52:kComplex A N₁ (z :: zs) ≅ kComplex A N₂ (z :: zs) :=
      HomologicalComplex.Hom.isoOfComponents
       (fun j =>
        {
         hom:=ModuleCat.ofHom (kMap e.toLinearMap (z :: zs) j)
         inv:=ModuleCat.ofHom (kMap e.symm.toLinearMap (z :: zs) j)
         hom_inv_id:=by
          apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;let x':KObj A N₁ (z :: zs) j:=x;change kMap e.symm.toLinearMap (z :: zs) j (kMap e.toLinearMap (z :: zs) j x')=x';rw [kMap_comp,LinearEquiv.symm_comp,kMap_id]
         inv_hom_id:=by
          apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;let x':KObj A N₂ (z :: zs) j:=x;change kMap e.toLinearMap (z :: zs) j (kMap e.symm.toLinearMap (z :: zs) j x')=x'
          rw [kMap_comp,LinearEquiv.comp_symm,kMap_id] })
       (fun j l hjl=>by
        have hj:j=l+1:=by change l+1=j at hjl;exact hjl.symm
        subst hj;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((kComplex A N₂ (z :: zs)).d (l+1) l).hom (kMap e.toLinearMap (z :: zs) (l+1) x)=kMap e.toLinearMap (z :: zs) l (((kComplex A N₁ (z :: zs)).d (l+1) l).hom x);rw [kComplex_d,kComplex_d]
        exact (kMap_d e.toLinearMap (z :: zs) l x).symm)
     obtain ⟨eH1⟩:=kh_equiv (R:=A) (M:=N₁) (z :: zs) k;obtain ⟨eH2⟩:=kh_equiv (R:=A) (M:=N₂) (z :: zs) k
     let eH:=eH1.symm.trans (((HomologicalComplex.homologyFunctor (ModuleCat.{u} A)
      (ComplexShape.down ℕ) k).mapIso q52).toLinearEquiv.trans eH2)
     exact congrArg ENat.toNat eH.length_eq
    exact ⟨fun hlt=>q54▸h1 (q50▸hlt),fun heq=>q54▸h2 (q50▸heq)⟩
   ·
    intro N _ _ hsub
    have q45:koszulEuler A N (z :: zs)=0:=by
     unfold koszulEuler
     refine Finset.sum_eq_zero fun k _ => ?_
     have : Subsingleton (KH A N (z :: zs) k) :=
      subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
       have:=kh_smul_zero (z :: zs) k (a:=(1:A)) (fun n=>Subsingleton.elim _ _) x
       simpa using this
     simp [Module.length_eq_zero]
    exact ⟨fun _=>q45,fun heq=>by
     rw [Module.supportDim_eq_bot_of_subsingleton] at heq
     exact absurd heq WithBot.bot_ne_coe⟩
   ·
    intro P hP hAnnP
    have q38:(P⊔ofList (z :: zs)).radical=maximalIdeal A:=by
     rcases hM with hrad | hMsub
     ·
      refine le_antisymm ?_ ?_
      ·
       rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
       refine sup_le (le_maximalIdeal hP.ne_top) ?_
       rw [ofList,span_le]
       exact fun w hw=>hzs w hw
      ·
       rw [← hrad];exact Ideal.radical_mono (sup_le_sup_right hAnnP _)
     ·
      exfalso
      have h1:(1:A)∈annihilator A M:=Module.mem_annihilator.mpr fun m=>Subsingleton.elim _ _
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (hAnnP h1) isUnit_one)
    have q16:supportDim A (A⧸P)=ringKrullDim (A⧸P):=Module.supportDim_quotient_eq_ringKrullDim P
    by_cases hzP:z∈P
    ·
     have q31:∀ x:A⧸P,z•x=0:=fun x=>by
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x;change Ideal.Quotient.mk P (z*a)=0;rw [Ideal.Quotient.eq_zero_iff_mem];exact P.mul_mem_right a hzP
     have hradP':(P⊔ofList zs).radical=maximalIdeal A:=by
      have q57:P⊔ofList (z :: zs)=P⊔ofList zs:=by
       rw [Ideal.ofList_cons,← sup_assoc,sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hzP))]
      rwa [← q57]
     have q23:∀ k,IsFiniteLength A (KH A (A⧸P) zs k):=(ih hzs' (A⧸P) (Or.inl (by rwa [Ideal.annihilator_quotient]))).1
     have q43:koszulEuler A (A⧸P) (z :: zs)=0:=by
      unfold koszulEuler;simp only [List.length_cons];rw [Finset.sum_range_succ'];obtain ⟨e0⟩:=kh_cons_kill_zero (R:=A) (M:=A⧸P) z zs q31
      have q42:∀ i : ℕ,
        (Module.length A (KH A (A⧸P) (z :: zs) (i+1))).toNat =
         (Module.length A (KH A (A⧸P) zs (i+1))).toNat+(Module.length A (KH A (A⧸P) zs i)).toNat:=fun i=>by
       obtain ⟨ei⟩:=kh_cons_kill_succ (R:=A) (M:=A⧸P) z zs q31 i
       rw [ei.length_eq,Module.length_prod,
        ENat.toNat_add (Module.length_ne_top_iff.mpr (q23 (i+1)))
         (Module.length_ne_top_iff.mpr (q23 i))]
      have q2:∀ m : ℕ,
        (∑ i∈Finset.range (m+1),
         (-1 : ℤ) ^ (i+1) *
          (((Module.length A (KH A (A⧸P) zs (i+1))).toNat : ℤ)+((Module.length A (KH A (A⧸P) zs i)).toNat : ℤ))) +
         (-1 : ℤ) ^ 0*((Module.length A (KH A (A⧸P) zs 0)).toNat : ℤ) =
        (-1 : ℤ) ^ (m+1)*((Module.length A (KH A (A⧸P) zs (m+1))).toNat : ℤ):=by
       intro m
       induction m with
       | zero=>simp
       | succ m ihm =>
        rw [Finset.sum_range_succ];push_cast at ihm ⊢;ring_nf at ihm ⊢
        linarith
      have q47:(Module.length A (KH A (A⧸P) (z :: zs) 0)).toNat=(Module.length A (KH A (A⧸P) zs 0)).toNat:=by rw [e0.length_eq]
      have q30 : ∑ i∈Finset.range (zs.length+1),(-1 : ℤ) ^ (i+1)*(Module.length A (KH A (A⧸P) (z :: zs) (i+1))).toNat =
        ∑ i∈Finset.range (zs.length+1),
         (-1 : ℤ) ^ (i+1) *
          (((Module.length A (KH A (A⧸P) zs (i+1))).toNat : ℤ)+((Module.length A (KH A (A⧸P) zs i)).toNat : ℤ)):=by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [q42 i,Nat.cast_add]
      rw [q30,q47,q2 zs.length];have : Subsingleton (KH A (A⧸P) zs (zs.length+1)):=kh_zero zs (zs.length+1) (Nat.lt_succ_self _);rw [Module.length_eq_zero];simp
     have q20:ringKrullDim (A⧸P) ≤ (zs.length:WithBot ℕ∞):=by
      classical
      let : IsLocalRing (A⧸P):=local_quot P;let s:Finset (A⧸P):=(zs.map (Ideal.Quotient.mk P)).toFinset;have q22:s.card ≤ zs.length:=(List.toFinset_card_le _).trans (by rw [List.length_map]);let J:Ideal (A⧸P):=span (s:Set (A⧸P))
      have q39:J=(ofList zs).map (Ideal.Quotient.mk P):=by
       change span (s:Set (A⧸P))=_;rw [ofList,map_span];congr 1;ext y;change y∈(s:Set (A⧸P))↔_;rw [Finset.mem_coe,List.mem_toFinset,List.mem_map,Set.mem_image];rfl
      have q35:(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal A:=by
       have : (maximalIdeal (A⧸P)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)).IsMaximal:=comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective;exact eq_maximalIdeal ‹_›
      have q32:J.radical=maximalIdeal (A⧸P):=by
       rw [q39];ext x;obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x;change (Ideal.Quotient.mk P a∈((ofList zs).map (Ideal.Quotient.mk P)).radical)↔a∈(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P);rw [q35,← hradP'];constructor
       ·
        rintro ⟨k,hk⟩;rw [← map_pow,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨b,hb,hab⟩:=hk;have q48:a ^ k - b∈P:=Ideal.Quotient.eq.mp hab.symm
        refine ⟨k,?_⟩
        have : a ^ k=(a ^ k - b)+b:=by ring
        rw [this];exact Ideal.add_mem _ (mem_sup_left q48) (mem_sup_right hb)
       ·
        rintro ⟨k,hk⟩;rw [Submodule.mem_sup] at hk;obtain ⟨p,hp,q,hq,ha⟩:=hk
        refine ⟨k,?_⟩
        rw [← map_pow,← ha,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hp,zero_add];exact mem_map_of_mem _ hq
      have q9:J ≠ ⊤ := fun h=>(maximalIdeal.isMaximal (A⧸P)).ne_top
       (by rw [← q32,h,Ideal.radical_top])
      have q41:ringKrullDim ((A⧸P)⧸J)=0:=by
       have : Nontrivial ((A⧸P)⧸J):=Ideal.Quotient.nontrivial_iff.mpr q9;let : IsLocalRing ((A⧸P)⧸J):=local_quot J
       refine le_antisymm ?_ (ringKrullDim_nonneg_of_nontrivial)
       have q33:∀ (q:Ideal ((A⧸P)⧸J)),q.IsPrime→q=maximalIdeal ((A⧸P)⧸J):=fun q hq=>by
        have hle:J ≤ q.comap (Ideal.Quotient.mk J):=by
         intro x hx;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx];exact q.zero_mem
        have q21:maximalIdeal (A⧸P) ≤ q.comap (Ideal.Quotient.mk J):=by
         rw [← q32];exact (Ideal.IsPrime.radical_le_iff (Ideal.comap_isPrime _ q)).mpr hle
        have q4:q.comap (Ideal.Quotient.mk J)=maximalIdeal (A⧸P):=le_antisymm (le_maximalIdeal (Ideal.comap_isPrime _ q).ne_top) q21;have q44:=Ideal.Quotient.mk_surjective (I:=J)
        have q3:(maximalIdeal ((A⧸P)⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal (A⧸P):=by
         have : (maximalIdeal ((A⧸P)⧸J)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal ((A⧸P)⧸J)).comap (Ideal.Quotient.mk J)).IsMaximal:=comap_isMaximal_of_surjective _ q44;exact eq_maximalIdeal ‹_›
        exact Ideal.comap_injective_of_surjective _ q44 (q4.trans q3.symm)
       rw [ringKrullDim,Order.krullDim_eq_iSup_length];simp only [WithBot.coe_iSup (OrderTop.bddAbove _),iSup_le_iff];intro c
       have q53:c.length=0:=by
        by_contra hne
        have hlt:c ⟨0,by omega⟩ < c ⟨1,by omega⟩:=c.strictMono (Fin.mk_lt_mk.mpr (by omega));have h0:=q33 (c ⟨0,by omega⟩).asIdeal (c ⟨0,by omega⟩).isPrime;have h1:=q33 (c ⟨1,by omega⟩).asIdeal (c ⟨1,by omega⟩).isPrime;exact hlt.ne (PrimeSpectrum.ext (h0.trans h1.symm))
       simp [q53]
      have hkr:=ringKrullDim_le_ringKrullDim_quotient_add_card (R:=A⧸P) s
       (fun y hy=>by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal];simp only [s,Finset.mem_coe,List.mem_toFinset,List.mem_map] at hy;obtain ⟨w,hw,rfl⟩:=hy;change w∈(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P);rw [q35]
        exact hzs' w hw)
      rw [q41,zero_add] at hkr;exact hkr.trans (WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr q22))
     refine ⟨fun _=>q43,fun heq => ?_⟩
     exfalso;rw [q16] at heq
     have hlt:ringKrullDim (A⧸P) < ((z :: zs).length:WithBot ℕ∞):=by
      refine lt_of_le_of_lt q20 ?_
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one];exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
     exact hlt.ne heq
    ·
     have q28:IsSMulRegular (A⧸P) z:=fun a b hab=>by
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective b;change Ideal.Quotient.mk P (z*x)=Ideal.Quotient.mk P (z*y) at hab;rw [Ideal.Quotient.eq] at hab ⊢
      have q61:z*(x - y)∈P:=by simpa [mul_sub] using hab
      exact (hP.mem_or_mem q61).resolve_left hzP
     let zAP:Submodule A (A⧸P):=LinearMap.range (z•LinearMap.id (R:=A) (M:=A⧸P));let Qz:=(A⧸P)⧸zAP;let q56:A →ₗ[A] Qz:=zAP.mkQ.comp P.mkQ;have q1:Surjective q56:=(Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
     have q7:LinearMap.ker q56=P⊔span {z}:=by
      ext a;rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p:=zAP) (Ideal.Quotient.mk P a)=0↔a∈P⊔span {z}
      rw [Submodule.Quotient.mk_eq_zero];constructor
      ·
       rintro ⟨q,hq⟩;obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective q;have hq':Ideal.Quotient.mk P (z*b)=Ideal.Quotient.mk P a:=hq;have q48:a - z*b∈P:=Ideal.Quotient.eq.mp hq'.symm
       have : a=(a - z*b)+z*b:=by ring
       rw [this]
       exact Ideal.add_mem _ (mem_sup_left q48)
        (mem_sup_right (Ideal.mul_mem_right b _ (subset_span rfl)))
      ·
       intro ha;rw [Submodule.mem_sup] at ha;obtain ⟨p,hp,r,hr,rfl⟩:=ha;obtain ⟨b,rfl⟩:=mem_span_singleton.mp hr
       refine ⟨Ideal.Quotient.mk P b,?_⟩
       change Ideal.Quotient.mk P (z*b)=Ideal.Quotient.mk P (p+z*b);rw [Ideal.Quotient.eq]
       have : z*b - (p+z*b) = -p:=by ring
       rw [this];exact P.neg_mem hp
     let eQz:(A⧸(P⊔span {z})) ≃ₗ[A] Qz:=(Submodule.quotEquivOfEq _ _ q7.symm).trans (q56.quotKerEquivOfSurjective q1)
     have q36:(annihilator A Qz⊔ofList zs).radical=maximalIdeal A:=by
      have q27:annihilator A Qz=P⊔span {z}:=by
       rw [← Ideal.annihilator_quotient (I:=P⊔span {z})]
       ext a;simp only [Module.mem_annihilator]
       exact ⟨fun h x=>eQz.injective (by rw [map_smul,map_zero];exact h (eQz x)),
        fun h y=>by
         have:=h (eQz.symm y);rw [← map_smul,map_eq_zero_iff eQz.symm eQz.symm.injective] at this
         exact this⟩
      rw [q27,sup_assoc,← Ideal.ofList_cons];exact q38
     have q18:koszulEuler A (A⧸P) (z :: zs)=koszulEuler A Qz zs:=by
      unfold koszulEuler;simp only [List.length_cons];rw [Finset.sum_range_succ]
      have q55:(Module.length A (KH A (A⧸P) (z :: zs) (zs.length+1))).toNat=0:=by
       obtain ⟨e⟩:=kh_cons_regular z zs q28 (zs.length+1);have : Subsingleton (KH A Qz zs (zs.length+1)):=kh_zero zs (zs.length+1) (Nat.lt_succ_self _);rw [e.length_eq,Module.length_eq_zero];rfl
      rw [q55,Nat.cast_zero,mul_zero,add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨ek⟩:=kh_cons_regular z zs q28 k;rw [ek.length_eq]
     have q25:supportDim A Qz+1=supportDim A (A⧸P):=by
      rw [← Module.supportDim_eq_of_equiv eQz,Module.supportDim_quotient_eq_ringKrullDim,q16];let : IsLocalRing (A⧸P):=local_quot P;have q10:IsSMulRegular (A⧸P) (Ideal.Quotient.mk P z):=q28
      have q11:Ideal.Quotient.mk P z∈maximalIdeal (A⧸P):=by
       have q35:(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal A:=by
        have : (maximalIdeal (A⧸P)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)).IsMaximal:=comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective;exact eq_maximalIdeal ‹_›
       rw [← mem_comap,q35];exact q34
      have q14:ringKrullDim ((A⧸P)⧸span {Ideal.Quotient.mk P z})+1 =
        ringKrullDim (A⧸P) :=
       ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim q10 q11
      let mkD:A →+* ((A⧸P)⧸span {Ideal.Quotient.mk P z}):=(Ideal.Quotient.mk _).comp (Ideal.Quotient.mk P);have q8:Surjective mkD:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      have q12:RingHom.ker mkD=P⊔span {z}:=by
       ext a;simp only [mkD,RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,mem_span_singleton];constructor
       ·
        rintro ⟨q,hq⟩;obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective q;have q48:a - z*b∈P:=Ideal.Quotient.eq.mp hq
        have : a=(a - z*b)+z*b:=by ring
        rw [this]
        exact Ideal.add_mem _ (mem_sup_left q48)
         (mem_sup_right (Ideal.mul_mem_right b _ (subset_span rfl)))
       ·
        intro ha;rw [Submodule.mem_sup] at ha;obtain ⟨p,hp,r,hr,rfl⟩:=ha;obtain ⟨b,rfl⟩:=mem_span_singleton.mp hr
        refine ⟨Ideal.Quotient.mk P b,?_⟩
        change Ideal.Quotient.mk P (p+z*b)=Ideal.Quotient.mk P (z*b);rw [Ideal.Quotient.eq]
        have : p+z*b - z*b=p:=by ring
        rw [this];exact hp
      let q37:(A⧸(P⊔span {z})) ≃+* ((A⧸P)⧸span {Ideal.Quotient.mk P z}):=(Ideal.quotEquivOfEq q12.symm).trans (RingHom.quotientKerEquivOfSurjective q8);rw [RingEquiv.ringKrullDim q37,q14]
     obtain ⟨_,ih_lt,ih_eq⟩:=ih hzs' Qz (Or.inl q36);dsimp only [Pred];rw [q18]
     refine ⟨fun hlt=>ih_lt ?_,fun heq=>ih_eq ?_⟩
     ·
      rw [← q25,List.length_cons,Nat.cast_add,Nat.cast_one] at hlt
      cases hd:supportDim A Qz with
      | bot=>simp
      | coe d =>
       rw [hd] at hlt
       cases d with
       | top =>
        exfalso
        have q55:(↑(⊤ : ℕ∞) : WithBot ℕ∞)+1=(⊤ : WithBot ℕ∞):=by
         change (↑((⊤ : ℕ∞)+1) : WithBot ℕ∞)=↑(⊤ : ℕ∞);simp
        rw [q55] at hlt;exact not_lt.mpr le_top hlt
       | coe m =>
        have hm:(↑(m : ℕ∞) : WithBot ℕ∞)+1=((m+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        rw [hm,hz] at hlt
        have hlt':m+1 < zs.length+1:=by exact_mod_cast hlt
        have hlt'':m < zs.length:=by omega
        exact_mod_cast hlt''
     ·
      rw [← q25,List.length_cons,Nat.cast_add,Nat.cast_one] at heq
      cases hd:supportDim A Qz with
      | bot =>
       exfalso
       have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
       rw [hd,WithBot.bot_add,hz] at heq;exact WithBot.bot_ne_coe heq
      | coe d =>
       rw [hd] at heq
       cases d with
       | top =>
        exfalso
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have q55:(↑(⊤ : ℕ∞) : WithBot ℕ∞)+1=(↑(⊤ : ℕ∞) : WithBot ℕ∞):=by
         change (↑((⊤ : ℕ∞)+1) : WithBot ℕ∞)=↑(⊤ : ℕ∞);simp
        rw [q55,hz] at heq;exact ENat.natCast_ne_top _ (WithBot.coe_inj.mp heq).symm
       | coe m =>
        have hm:(↑(m : ℕ∞) : WithBot ℕ∞)+1=((m+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        rw [hm,hz] at heq
        have heq':m+1=zs.length+1:=by exact_mod_cast heq
        have heq'':m=zs.length:=by omega
        exact_mod_cast heq''
   ·
    intro N₁ N₂ N₃ _ _ _ _ _ _ fi fp hfi hfp hker _ _ _ hAnn1 hAnn2 hAnn3 ⟨h1_lt,h1_eq⟩ ⟨h3_lt,h3_eq⟩;have q54:koszulEuler A N₂ (z :: zs)=koszulEuler A N₁ (z :: zs)+koszulEuler A N₃ (z :: zs):=koszul_additive fi fp hfi hfp hker (z :: zs) (q24 N₁ hAnn1) (q24 N₂ hAnn2) (q24 N₃ hAnn3);have q40:supportDim A N₁ ≤ supportDim A N₂ := Module.supportDim_le_of_injective fi hfi
    have q49:supportDim A N₃ ≤ supportDim A N₂ := Module.supportDim_le_of_surjective fp hfp
    have q13:supportDim A N₂ ≤ max (supportDim A N₁) (supportDim A N₃):=by
     by_cases hsub2:Subsingleton N₂
     · rw [Module.supportDim_eq_bot_of_subsingleton];exact bot_le
     ·
      have hnt2:Nontrivial N₂ := not_subsingleton_iff_nontrivial.mp hsub2
      have q15:annihilator A N₂ ≠ ⊤ := fun h1=>hsub2 <|
       subsingleton_iff_forall_eq 0 |>.mpr fun y=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) y
      haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₂ : Set A)) :=
       ⟨⟨⟨maximalIdeal A,(maximalIdeal.isMaximal A).isPrime⟩,by
        rw [PrimeSpectrum.mem_zeroLocus]
        exact le_maximalIdeal q15⟩⟩
      have q26:annihilator A N₁ * annihilator A N₃ ≤ annihilator A N₂ := by
       rw [Ideal.mul_le];intro a ha b hb;rw [Module.mem_annihilator];intro y
       have hpy:fp (b•y)=0:=by
        rw [map_smul];exact Module.mem_annihilator.mp hb (fp y)
       obtain ⟨x,hx⟩:=LinearMap.mem_range.mp (hker.symm▸LinearMap.mem_ker.mpr hpy);rw [mul_smul,← hx,← map_smul,Module.mem_annihilator.mp ha x,map_zero]
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,Module.supportDim_eq_ringKrullDim_quotient_annihilator,Module.supportDim_eq_ringKrullDim_quotient_annihilator,
       ringKrullDim_quotient,ringKrullDim_quotient,ringKrullDim_quotient]
      rw [Order.krullDim_eq_iSup_length];simp only [WithBot.coe_iSup (OrderTop.bddAbove _),iSup_le_iff];intro c
      have q29:annihilator A N₂ ≤ (c 0).1.asIdeal:=by
       have:=(c 0).2;rwa [PrimeSpectrum.mem_zeroLocus] at this
      have hor:annihilator A N₁ ≤ (c 0).1.asIdeal∨annihilator A N₃ ≤ (c 0).1.asIdeal:=(c 0).1.isPrime.mul_le.mp (q26.trans q29)
      rcases hor with h1 | h3
      ·
       refine le_trans ?_ (le_max_left _ _)
       let c1:LTSeries (PrimeSpectrum.zeroLocus (annihilator A N₁ : Set A)) :=
        {
         length:=c.length
         toFun:=fun j=>⟨(c j).1,by
          rw [PrimeSpectrum.mem_zeroLocus]
          exact h1.trans (c.monotone (Fin.zero_le j))⟩
         step:=fun j=>c.step j }
       haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₁ : Set A)):=⟨c1 0⟩
       rw [Order.krullDim_eq_iSup_length]
       exact WithBot.coe_le_coe.mpr (le_iSup (fun s:LTSeries _=>(s.length : ℕ∞)) c1)
      ·
       refine le_trans ?_ (le_max_right _ _)
       let c3:LTSeries (PrimeSpectrum.zeroLocus (annihilator A N₃ : Set A)) :=
        {
         length:=c.length
         toFun:=fun j=>⟨(c j).1,by
          rw [PrimeSpectrum.mem_zeroLocus]
          exact h3.trans (c.monotone (Fin.zero_le j))⟩
         step:=fun j=>c.step j }
       haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₃ : Set A)):=⟨c3 0⟩
       rw [Order.krullDim_eq_iSup_length]
       exact WithBot.coe_le_coe.mpr (le_iSup (fun s:LTSeries _=>(s.length : ℕ∞)) c3)
    refine ⟨fun hlt => ?_,fun heq => ?_⟩
    · rw [q54,h1_lt (lt_of_le_of_lt q40 hlt),h3_lt (lt_of_le_of_lt q49 hlt),add_zero]
    ·
     rw [q54];have q60:supportDim A N₁ ≤ ((z :: zs).length:WithBot ℕ∞):=heq▸q40;have q51:supportDim A N₃ ≤ ((z :: zs).length:WithBot ℕ∞):=heq▸q49
     rcases q60.eq_or_lt with h1e | h1l
     ·
      rcases q51.eq_or_lt with h3e | h3l
      · linarith [h1_eq h1e,h3_eq h3e]
      · rw [h3_lt h3l,add_zero];exact h1_eq h1e
     ·
      rcases q51.eq_or_lt with h3e | h3l
      · rw [h1_lt h1l,zero_add];exact h3_eq h3e
      ·
       exfalso;have q19:max (supportDim A N₁) (supportDim A N₃) < ((z :: zs).length:WithBot ℕ∞):=max_lt h1l h3l;exact (lt_of_le_of_lt q13 q19).ne heq
  exact ⟨q24 M le_rfl,q46.1,q46.2⟩
end KoszulPositivity

end Serre
end

end SerrePositiveModulesAux
