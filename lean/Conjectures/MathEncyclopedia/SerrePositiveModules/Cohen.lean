import Conjectures.MathEncyclopedia.SerrePositiveModules.Dimension

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H3.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre

section PBasis
variable (k:Type u) [Field k] (p : ℕ) [hp:Fact p.Prime] [CharP k p]
def PExponents (s:Set k) (n : ℕ) : Type u :=
 { e:s →₀ ℕ // ∀ b:s,e b < p ^ n }
def pMonomial {s:Set k} {n : ℕ} (e:PExponents k p s n) : k:=e.1.prod (fun b m=>(b:k) ^ m)
def PIndependent (s:Set k) : Prop :=
 ∀ f:PExponents k p s 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=0→f=0
lemma exists_pBasis :
    ∃ B:Set k,PIndependent k p B ∧
      ∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x:=by
  classical
  have q40:∃ B:Set k,Maximal (PIndependent k p) B:=by
    refine zorn_subset { s:Set k | PIndependent k p s } fun c hc hchain => ?_
    refine ⟨⋃₀ c,?_,fun s hs=>Set.subset_sUnion_of_mem hs⟩
    intro f hf
    rcases Set.eq_empty_or_nonempty c with rfl | ⟨s0,hs0⟩
    · ext e
      have he0:e.1=0:=by
        ext u;exact False.elim (by simpa using u.2)
      have q43:∀ e':PExponents k p (⋃₀ (∅ : Set (Set k))) 1,e'=e:=fun e'=>by
        apply Subtype.ext;ext u;exact False.elim (by simpa using u.2)
      have q58:f.sum (fun e' c=>c ^ p*pMonomial k p e')=f e ^ p:=by
        by_cases hfe:f e=0
        · have hf0:f=0:=by
            ext e';rw [q43 e',hfe];rfl
          simp [hf0,hp.out.ne_zero]
        · have q50:f.support = {e}:=by
            ext e';simp [q43 e',hfe]
          rw [Finsupp.sum,q50,Finset.sum_singleton]
          have hmv:pMonomial k p e=1:=by
            simp [pMonomial,he0]
          rw [hmv,mul_one]
      rw [q58] at hf;exact eq_zero_of_pow_eq_zero hf
    · let U:Finset (↥(⋃₀ c)):=f.support.biUnion fun e=>e.1.support
      have hU':∃ s∈c,∀ u∈U,(u:k)∈s:=by
        refine Finset.induction_on U ⟨s0,hs0,by simp⟩ ?_
        intro u U' _ ⟨s1,hs1,hU1⟩;obtain ⟨s2,hs2,hus2⟩:=Set.mem_sUnion.mp u.2
        rcases hchain.total hs1 hs2 with h12 | h21
        · refine ⟨s2,hs2,fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hus2
          · exact h12 (hU1 v hv')
        · refine ⟨s1,hs1,fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact h21 hus2
          · exact hU1 v hv'
      obtain ⟨s,hsc,hsU⟩:=hU'
      let emb:PExponents k p s 1→PExponents k p (⋃₀ c) 1:=fun e =>
        ⟨e.1.mapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc)),fun u=>by
          by_cases hu:∃ v:s,(v:k)=(u:k)
          · obtain ⟨v,hv⟩:=hu
            have q47:u=Set.inclusion (Set.subset_sUnion_of_mem hsc) v:=Subtype.ext hv.symm;rw [q47,Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective _)];exact e.2 v
          · have q45:(e.1.mapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc))) u=0:=by
              rw [Finsupp.mapDomain_of_notMem_range];rintro ⟨v,hv⟩;exact hu ⟨v,congrArg Subtype.val hv⟩
            rw [q45]
            exact pow_pos hp.out.pos 1⟩
      have q10:Injective emb:=by
        intro e1 e2 heq;apply Subtype.ext;have q56:=congrArg Subtype.val heq;exact Finsupp.mapDomain_injective (Set.inclusion_injective _) q56
      have q14:∀ e:PExponents k p s 1,pMonomial k p (emb e)=pMonomial k p e:=fun e=>by
        simp only [pMonomial,emb];rw [Finsupp.prod_mapDomain_index_inj (Set.inclusion_injective _)]
      have q11:∀ e∈f.support,∃ e':PExponents k p s 1,emb e'=e:=by
        intro e he
        let e':s →₀ ℕ := e.1.comapDomain (Set.inclusion (Set.subset_sUnion_of_mem hsc))
          (Set.inclusion_injective _).injOn
        have q27:∀ v:s,e' v < p ^ 1:=fun v=>by
          simp only [e',Finsupp.comapDomain_apply];exact e.2 _
        refine ⟨⟨e',q27⟩,?_⟩
        apply Subtype.ext;ext u
        by_cases hu:u∈e.1.support
        · have hus:(u:k)∈s:=hsU u (Finset.mem_biUnion.mpr ⟨e,he,hu⟩)
          have q47:u=Set.inclusion (Set.subset_sUnion_of_mem hsc) ⟨u.1,hus⟩:=rfl
          conv_lhs=>rw [q47]
          rw [Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective _)];simp [e']
        · have hu0:e.1 u=0:=Finsupp.notMem_support_iff.mp hu
          rw [hu0]
          by_cases hus:(u:k)∈s
          · have q47:u=Set.inclusion (Set.subset_sUnion_of_mem hsc) ⟨u.1,hus⟩:=rfl
            conv_lhs=>rw [q47]
            rw [Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective _)];simp [e',hu0]
          · rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨v,hv⟩;exact hus (congrArg Subtype.val hv▸v.2)
      let g:PExponents k p s 1 →₀ k:=f.comapDomain emb q10.injOn
      have q36:g.sum (fun e c=>c ^ p*pMonomial k p e)=f.sum (fun e c=>c ^ p*pMonomial k p e):=by
        rw [Finsupp.sum,Finsupp.sum]
        refine Finset.sum_bij (fun e _=>emb e) ?_ ?_ ?_ ?_
        · intro e he
          rw [Finsupp.mem_support_iff] at he ⊢;simpa [g] using he
        · intro e1 _ e2 _ h
          exact q10 h
        · intro e he
          obtain ⟨e',rfl⟩:=q11 e he
          refine ⟨e',?_,rfl⟩
          rw [Finsupp.mem_support_iff] at he ⊢;simpa [g] using he
        · intro e _
          simp [g,q14]
      have hg0:g=0:=hc hsc g (q36.trans hf);ext e
      by_cases he:e∈f.support
      · obtain ⟨e',rfl⟩:=q11 e he
        have : g e'=0:=by simp [hg0]
        simpa [g] using this
      · exact Finsupp.notMem_support_iff.mp he
  obtain ⟨B,hBmax⟩:=q40;have q24:PIndependent k p B:=hBmax.prop
  let Lset:Set k:={ x:k | ∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x }
  have q22:(0:k)∈Lset:=⟨0,by simp⟩
  have q28:(1:k)∈Lset:=by
    let e0:PExponents k p B 1:=⟨0,fun _=>pow_pos hp.out.pos 1⟩
    refine ⟨Finsupp.single e0 1,?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])];simp [e0,pMonomial]
  have q31:∀ x y,x∈Lset→y∈Lset→x+y∈Lset:=by
    rintro x y ⟨fx,rfl⟩ ⟨fy,rfl⟩
    refine ⟨fx+fy,?_⟩
    rw [Finsupp.sum_add_index']
    · intro e;simp [zero_pow hp.out.ne_zero]
    · intro e a b
      rw [add_pow_char a b,add_mul]
  have q26:∀ x,x∈Lset → -x∈Lset:=by
    rintro x ⟨fx,rfl⟩
    refine ⟨-fx,?_⟩
    have q58:(-fx).sum (fun e c=>c ^ p*pMonomial k p e)+fx.sum (fun e c=>c ^ p*pMonomial k p e)=0:=by
      rw [← Finsupp.sum_add_index']
      · simp
      · intro e;simp [zero_pow hp.out.ne_zero]
      · intro e a b;rw [add_pow_char a b,add_mul]
    exact eq_neg_of_add_eq_zero_left q58
  have q1:∀ (c1 c2:k) (e1 e2:PExponents k p B 1),(c1 ^ p*pMonomial k p e1)*(c2 ^ p*pMonomial k p e2)∈Lset:=by
    intro c1 c2 e1 e2;let e:B →₀ ℕ := e1.1+e2.1;let q:B →₀ ℕ := e.mapRange (· / p) (Nat.zero_div p);let r:B →₀ ℕ := e.mapRange (· % p) (Nat.zero_mod p)
    have q49:∀ b:B,r b < p ^ 1:=fun b=>by
      simp only [r,Finsupp.mapRange_apply,pow_one];exact Nat.mod_lt _ hp.out.pos
    have q41:e=p•q+r:=by
      ext b;simp only [q,r,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];exact (Nat.div_add_mod (e b) p).symm
    let rM:PExponents k p B 1:=⟨r,q49⟩
    let q52:k:=q.prod (fun b m=>(b:k) ^ m)
    have q12:pMonomial k p e1*pMonomial k p e2=q52 ^ p*pMonomial k p rM:=by
      have h1:pMonomial k p e1*pMonomial k p e2=e.prod (fun b m=>(b:k) ^ m):=by
        simp only [pMonomial,e]
        rw [Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)]
      rw [h1,q41,Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)]
      congr 1;simp only [q52,Finsupp.prod]
      have q50:(p•q).support=q.support:=by
        ext b;simp [hp.out.ne_zero]
      rw [q50,← Finset.prod_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Finsupp.smul_apply,smul_eq_mul];rw [mul_comm,pow_mul]
    refine ⟨Finsupp.single rM (c1*c2*q52),?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
    calc (c1*c2*q52) ^ p*pMonomial k p rM
        = c1 ^ p*c2 ^ p*(q52 ^ p*pMonomial k p rM):=by ring
      _=c1 ^ p*c2 ^ p*(pMonomial k p e1*pMonomial k p e2):=by rw [q12]
      _=(c1 ^ p*pMonomial k p e1)*(c2 ^ p*pMonomial k p e2):=by ring
  have q15:∀ {ι : Type u} (s:Finset ι) (g : ι → k),(∀ i∈s,g i∈Lset) → ∑ i∈s,g i∈Lset:=by
    intro ι s g
    refine Finset.induction_on s (fun _=>q22) ?_
    intro a s' ha ih hg;rw [Finset.sum_insert ha]
    exact q31 _ _ (hg a (Finset.mem_insert_self a s'))
      (ih fun i hi=>hg i (Finset.mem_insert_of_mem hi))
  have q35:∀ x y,x∈Lset→y∈Lset→x*y∈Lset:=by
    rintro x y ⟨fx,rfl⟩ ⟨fy,rfl⟩;rw [Finsupp.sum,Finsupp.sum,Finset.sum_mul]
    refine q15 fx.support _ fun e1 _ => ?_
    rw [Finset.mul_sum]
    exact q15 fy.support _ fun e2 _=>q1 _ _ e1 e2
  have q7:∀ (c:k) {x:k},x∈Lset→c ^ p*x∈Lset:=by
    rintro c x ⟨fx,rfl⟩
    refine ⟨c•fx,?_⟩
    rw [Finsupp.sum,Finsupp.sum,Finset.mul_sum]
    by_cases hc:c=0
    · simp [hc,zero_pow hp.out.ne_zero]
    · have q50:(c•fx).support=fx.support:=by
        ext e;simp [hc]
      rw [q50]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [mul_pow,mul_assoc]
  have q25:∀ {x:k},x∈Lset→∀ m : ℕ,x ^ m∈Lset:=by
    intro x hx m
    induction m with
    | zero=>simpa using q28
    | succ m ih=>rw [pow_succ];exact q35 _ _ ih hx
  have q38:∀ x,x∈Lset→x⁻¹ ∈ Lset:=by
    intro x hx
    by_cases hx0:x=0
    · simp [hx0,q22]
    · have heq:(x⁻¹) ^ p*x ^ (p - 1)=x⁻¹ := by
        have hp1:1 ≤ p:=hp.out.one_le
        calc (x⁻¹) ^ p*x ^ (p - 1)
            = x⁻¹ * (x⁻¹) ^ (p - 1)*x ^ (p - 1):=by
              rw [← pow_succ',Nat.sub_add_cancel hp1]
          _=x⁻¹ * ((x⁻¹ * x) ^ (p - 1)):=by rw [mul_assoc,← mul_pow]
          _=x⁻¹ := by rw [inv_mul_cancel₀ hx0,one_pow,mul_one]
      rw [← heq];exact q7 x⁻¹ (q25 hx (p - 1))
  let L:Subfield k :=
    { carrier:=Lset
      zero_mem':=q22
      one_mem':=q28, add_mem':=fun hx hy=>q31 _ _ hx hy
      neg_mem':=fun hx=>q26 _ hx
      mul_mem':=fun hx hy=>q35 _ _ hx hy
      inv_mem':=fun {_} hx=>q38 _ hx }
  refine ⟨B,q24,fun a => ?_⟩
  by_contra ha_not
  have q17:a∉L:=ha_not
  have q20:a∉B:=by
    intro haB;apply q17
    let e:PExponents k p B 1:=⟨Finsupp.single ⟨a,haB⟩ 1,fun b=>by
      by_cases h:b=⟨a,haB⟩
      · subst h;simp [hp.out.one_lt]
      · simp [Finsupp.single_eq_of_ne h,hp.out.pos]⟩
    refine ⟨Finsupp.single e 1,?_⟩
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])];simp [e,pMonomial,Finsupp.prod_single_index]
  have q8:a ^ p∈L:=by
    show a ^ p∈Lset
    have : a ^ p*(1:k)∈Lset:=q7 a q28;simpa using this
  have q34:∀ g:Fin p→L,(∑ i:Fin p,(g i:k)*a ^ (i : ℕ))=0→∀ i,g i=0:=by
    intro g hg
    by_contra hne
    push Not at hne
    let P:Polynomial L := ∑ i:Fin p,Polynomial.C (g i)*Polynomial.X ^ (i : ℕ)
    have q13:∀ i:Fin p,P.coeff (i : ℕ)=g i:=fun i=>by
      simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow];rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have : (i : ℕ)≠(j : ℕ):=fun h=>hji (Fin.ext h.symm)
        simp [this]
      · intro hi;exact absurd (Finset.mem_univ i) hi
    have q42:P≠0:=by
      obtain ⟨i,hi⟩:=hne;intro h0;have:=q13 i;rw [h0,Polynomial.coeff_zero] at this;exact hi this.symm
    have q32:P.natDegree < p:=by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun i:Fin p=>(Polynomial.C (g i)*Polynomial.X ^ (i : ℕ)).natDegree) < p
      rw [Finset.sup_lt_iff hp.out.pos];intro i _;exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.2
    have q18:Polynomial.aeval a P=0:=by
      simp only [P,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X];exact hg
    have q29:IsIntegral L a:=by
      refine ⟨Polynomial.X ^ p - Polynomial.C ⟨a ^ p,q8⟩,?_,?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
      · rw [Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C]
        exact sub_self (a ^ p)
    let μ : Polynomial L:=minpoly L a;have hμ_monic : μ.Monic:=minpoly.monic q29;have hμ_dvd_P : μ ∣ P:=minpoly.dvd L a q18;have hμ_deg_lt : μ.natDegree < p:=lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hμ_dvd_P q42) q32
    have hμ_dvd_Xp : μ ∣ Polynomial.X ^ p - Polynomial.C ⟨a ^ p,q8⟩ :=
      minpoly.dvd L a (by
        rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
        exact sub_self (a ^ p))
    have hμ_map_dvd : μ.map (algebraMap L k)∣(Polynomial.X - Polynomial.C a) ^ p:=by
      have h1:=Polynomial.map_dvd (algebraMap L k) hμ_dvd_Xp
      have h2:(Polynomial.X ^ p - Polynomial.C ⟨a ^ p,q8⟩ : Polynomial L).map
          (algebraMap L k)=(Polynomial.X - Polynomial.C a) ^ p:=by
        rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C];change Polynomial.X ^ p - Polynomial.C (a ^ p)=(Polynomial.X - Polynomial.C a) ^ p;rw [sub_pow_char,map_pow]
      exact h2▸h1
    have hμ_deg_pos:0 < μ.natDegree:=minpoly.natDegree_pos q29;have q0:Prime (Polynomial.X - Polynomial.C a:Polynomial k):=(Polynomial.irreducible_X_sub_C a).prime;obtain ⟨m,hm_le,hassoc⟩:=(dvd_prime_pow q0 p).mp hμ_map_dvd;have hμ_map_monic:(μ.map (algebraMap L k)).Monic:=hμ_monic.map _
    have q6:((Polynomial.X - Polynomial.C a:Polynomial k) ^ m).Monic:=(Polynomial.monic_X_sub_C a).pow m;have hμ_map_eq : μ.map (algebraMap L k)=(Polynomial.X - Polynomial.C a) ^ m:=Polynomial.eq_of_monic_of_associated hμ_map_monic q6 hassoc
    have q39:m = μ.natDegree:=by
      have q60:=congrArg Polynomial.natDegree hμ_map_eq;rw [hμ_monic.natDegree_map,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at q60;exact q60.symm
    have q30:0 < m:=q39▸hμ_deg_pos;have hm_lt:m < p:=q39▸hμ_deg_lt
    have q37:((Polynomial.X - Polynomial.C a:Polynomial k) ^ m).coeff (m - 1) = -(m:k)*a:=by
      rw [sub_eq_add_neg,add_pow,Polynomial.finsetSum_coeff];rw [Finset.sum_eq_single (m - 1)]
      · have h1:m - (m - 1)=1:=by omega
        rw [h1,pow_one,← Polynomial.C_neg,Polynomial.coeff_mul_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow_self]
        have q23:m.choose (m - 1)=m:=by
          rw [← Nat.choose_symm (by omega),h1,Nat.choose_one_right]
        rw [q23];ring
      · intro j hj hne_j
        rw [Finset.mem_range] at hj;rw [← Polynomial.C_neg,← map_pow,Polynomial.coeff_mul_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,if_neg (Ne.symm hne_j)];simp
      · intro q54
        exact absurd (Finset.mem_range.mpr (by omega)) q54
    have q16:(μ.coeff (m - 1) : k) = -(m:k)*a:=by
      rw [← q37,← hμ_map_eq,Polynomial.coeff_map];rfl
    have q33:(m:k)≠0:=by
      intro h0;have q55:p∣m:=(CharP.cast_eq_zero_iff k p m).mp h0;have hle:p ≤ m:=Nat.le_of_dvd q30 q55;omega
    have q44:a = -((m:k)⁻¹ * (μ.coeff (m - 1) : k)):=by
      rw [q16]
      field_simp [q33]
    have haL:a∈L:=by
      rw [q44];exact L.neg_mem (L.mul_mem (L.inv_mem (natCast_mem L m)) (μ.coeff (m - 1)).2)
    exact q17 haL
  have q59:PIndependent k p (insert a B):=by
    intro f hf;let q57 : ↥(insert a B):=⟨a,Set.mem_insert a B⟩
    let q46:PExponents k p (insert a B) 1→Fin p×PExponents k p B 1:=fun e =>
      (⟨e.1 q57,by simpa using e.2 q57⟩,
       ⟨e.1.comapDomain (Set.inclusion (Set.subset_insert a B)) (Set.inclusion_injective _).injOn,
        fun b=>by
          simp only [Finsupp.comapDomain_apply]
          exact e.2 _⟩)
    have q5:Injective q46:=by
      intro e1 e2 h
      have h1:e1.1 q57=e2.1 q57:=congrArg (fun x=>x.1.1) h
      have h2:∀ b:B,e1.1 ⟨b.1,Set.mem_insert_of_mem a b.2⟩=e2.1 ⟨b.1,Set.mem_insert_of_mem a b.2⟩:=fun b=>by
        have:=congrArg (fun x=>x.2.1 b) h
        simpa [q46] using this
      apply Subtype.ext;ext u
      rcases Set.mem_insert_iff.mp u.2 with hu | hu
      · have : u=q57:=Subtype.ext hu
        rw [this,h1]
      · exact h2 ⟨u.1,hu⟩
    have q3:∀ e:PExponents k p (insert a B) 1,pMonomial k p e=pMonomial k p (q46 e).2*a ^ ((q46 e).1 : ℕ):=fun e=>by
      simp only [pMonomial,q46]
      have q50:(e.1.comapDomain (Set.inclusion (Set.subset_insert a B))
          (Set.inclusion_injective _).injOn).prod (fun b m=>(b:k) ^ m)*a ^ e.1 q57 =
          e.1.prod (fun u m=>(u:k) ^ m):=by
        rw [Finsupp.prod,Finsupp.prod]
        by_cases ha0:e.1 q57=0
        · rw [ha0,pow_zero,mul_one]
          refine Finset.prod_bij (fun b _=>Set.inclusion (Set.subset_insert a B) b) ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finsupp.mem_support_iff] at hb ⊢;simpa using hb
          · intro b1 _ b2 _ h
            exact Set.inclusion_injective _ h
          · intro u hu
            have hne:u≠q57:=fun h=>by
              rw [Finsupp.mem_support_iff,h] at hu;exact hu ha0
            have huB:u.1∈B:=(Set.mem_insert_iff.mp u.2).resolve_left fun h=>hne (Subtype.ext h)
            refine ⟨⟨u.1,huB⟩,?_,rfl⟩
            rw [Finsupp.mem_support_iff] at hu ⊢;simpa using hu
          · intro b _;rfl
        · have q53:q57∈e.1.support:=Finsupp.mem_support_iff.mpr ha0
          rw [← Finset.prod_erase_mul e.1.support _ q53];congr 1
          refine Finset.prod_bij (fun b _=>Set.inclusion (Set.subset_insert a B) b) ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finset.mem_erase,Finsupp.mem_support_iff]
            refine ⟨fun h=>q20 (by
              have hv:b.1=a:=congrArg Subtype.val h
              exact hv▸b.2),?_⟩
            rw [Finsupp.mem_support_iff] at hb;simpa using hb
          · intro b1 _ b2 _ h
            exact Set.inclusion_injective _ h
          · intro u hu
            rw [Finset.mem_erase,Finsupp.mem_support_iff] at hu
            have huB:u.1∈B:=(Set.mem_insert_iff.mp u.2).resolve_left fun h=>hu.1 (Subtype.ext h)
            refine ⟨⟨u.1,huB⟩,?_,rfl⟩
            rw [Finsupp.mem_support_iff];simpa using hu.2
          · intro b _;rfl
      exact q50.symm
    let q48:Fin p→PExponents k p B 1 →₀ k:=fun i =>
      f.sum fun e c=>if (q46 e).1=i then Finsupp.single (q46 e).2 c else 0
    have q4:∀ i:Fin p,(q48 i).sum (fun e' c=>c ^ p*pMonomial k p e')=f.sum (fun e c=>if (q46 e).1=i then c ^ p*pMonomial k p (q46 e).2 else 0):=by
      intro i;dsimp only [q48];rw [Finsupp.sum_sum_index]
      · refine Finsupp.sum_congr fun e _ => ?_
        split_ifs
        · rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
        · simp
      · intro e';simp [zero_pow hp.out.ne_zero]
      · intro e' c1 c2;rw [add_pow_char c1 c2,add_mul]
    have q19 : ∑ i:Fin p,((q48 i).sum (fun e' c=>c ^ p*pMonomial k p e'))*a ^ (i : ℕ)=f.sum (fun e c=>c ^ p*pMonomial k p e):=by
      simp_rw [q4,Finsupp.sum,Finset.sum_mul];rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (q46 e).1]
      · simp [q3 e,mul_assoc]
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hi;exact absurd (Finset.mem_univ _) hi
    let gL:Fin p→L:=fun i=>⟨(q48 i).sum (fun e' c=>c ^ p*pMonomial k p e'),⟨q48 i,rfl⟩⟩
    have q21 : ∑ i:Fin p,(gL i:k)*a ^ (i : ℕ)=0:=q19.trans hf;have q9:∀ i:Fin p,gL i=0:=q34 gL q21
    have q2:∀ i:Fin p,q48 i=0:=fun i =>
      q24 (q48 i) (congrArg Subtype.val (q9 i))
    ext e
    have hfe:q48 (q46 e).1 (q46 e).2=f e:=by
      dsimp only [q48];rw [Finsupp.sum_apply,Finsupp.sum]
      by_cases q53:e∈f.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne
          split_ifs with h1
          · rw [Finsupp.single_apply,if_neg]
            intro h2;exact hne (q5 (Prod.ext h1 h2))
          · rfl
        · intro h;exact absurd q53 h
      · have hf0:f e=0:=Finsupp.notMem_support_iff.mp q53
        rw [hf0]
        refine Finset.sum_eq_zero fun e' he' => ?_
        have hne:e'≠e:=fun h=>q53 (h▸he')
        split_ifs with h1
        · rw [Finsupp.single_apply,if_neg]
          intro h2;exact hne (q5 (Prod.ext h1 h2))
        · rfl
    rw [← hfe,q2];rfl
  have q51:insert a B⊆B:=hBmax.le_of_ge q59 (Set.subset_insert a B);exact q20 (q51 (Set.mem_insert a B))
lemma pBasis_higher {B:Set k} (q5:PIndependent k p B)
    (q8:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x) :
    ∀ n : ℕ,
      (∀ f:PExponents k p B n →₀ k,f.sum (fun e c=>c ^ (p ^ n)*pMonomial k p e)=0→f=0) ∧
      (∀ x:k,∃ f:PExponents k p B n →₀ k,f.sum (fun e c=>c ^ (p ^ n)*pMonomial k p e)=x):=by
  classical
  intro n
  induction n with
  | zero =>
    constructor
    · intro f hf
      ext e
      have he0:e.1=0:=by
        ext b;have:=e.2 b;simp at this;exact this
      have q13:∀ e':PExponents k p B 0,e'=e:=fun e'=>by
        apply Subtype.ext;ext b;have h1:=e'.2 b;have h2:=e.2 b;simp at h1 h2;omega
      have q14:f.sum (fun e' c=>c ^ (p ^ 0)*pMonomial k p e')=f e:=by
        by_cases hfe:f e=0
        · have hf0:f=0:=by ext e';rw [q13 e',hfe];rfl
          simp [hf0]
        · have q12:f.support = {e}:=by ext e';simp [q13 e',hfe]
          rw [Finsupp.sum,q12,Finset.sum_singleton];simp [pMonomial,he0]
      exact q14.symm.trans hf
    · intro x
      let e0:PExponents k p B 0:=⟨0,fun _=>by simp⟩
      refine ⟨Finsupp.single e0 x,?_⟩
      rw [Finsupp.sum_single_index (by simp)];simp [e0,pMonomial]
  | succ n ih =>
    let q7:PExponents k p B (n+1)→PExponents k p B 1×PExponents k p B n:=fun e =>
      (⟨e.1.mapRange (· % p) (Nat.zero_mod p),fun b=>by
          simp only [Finsupp.mapRange_apply,pow_one]
          exact Nat.mod_lt _ hp.out.pos⟩,
       ⟨e.1.mapRange (· / p) (Nat.zero_div p),fun b=>by
          simp only [Finsupp.mapRange_apply]
          exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using e.2 b)⟩)
    let q6:PExponents k p B 1×PExponents k p B n→PExponents k p B (n+1):=fun ⟨r,q⟩ =>
      ⟨r.1+p•q.1,fun b=>by
        simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
        have hr:r.1 b < p:=by simpa using r.2 b
        have hq:q.1 b < p ^ n:=q.2 b
        calc r.1 b+p*q.1 b
            < p+p*q.1 b:=Nat.add_lt_add_right hr _
          _=p*(q.1 b+1):=by ring
          _ ≤ p*p ^ n:=Nat.mul_le_mul_left p hq
          _=p ^ (n+1):=(pow_succ' p n).symm⟩
    have hlr:∀ e,q6 (q7 e)=e:=fun e=>by
      apply Subtype.ext;ext b;simp only [q7,q6,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];rw [add_comm];exact Nat.div_add_mod (e.1 b) p
    have q0:∀ r q,pMonomial k p (q6 (r,q))=pMonomial k p r*(pMonomial k p q) ^ p:=fun r q=>by
      simp only [pMonomial,q6]
      rw [Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)]
      congr 1;simp only [Finsupp.prod]
      have q12:(p•q.1).support=q.1.support:=by
        ext b;simp [hp.out.ne_zero]
      rw [q12,← Finset.prod_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Finsupp.smul_apply,smul_eq_mul];rw [mul_comm,pow_mul]
    constructor
    · intro f hf
      let q9:PExponents k p B 1→PExponents k p B n →₀ k:=fun r =>
        f.sum fun e c=>if (q7 e).1=r then Finsupp.single (q7 e).2 c else 0
      let q11:PExponents k p B 1 →₀ k:=f.sum fun e c=>Finsupp.single (q7 e).1 (c ^ (p ^ n)*pMonomial k p (q7 e).2)
      have q2:∀ r:PExponents k p B 1,q11 r=(q9 r).sum (fun q c=>c ^ (p ^ n)*pMonomial k p q):=fun r=>by
        dsimp only [q11,q9];rw [Finsupp.sum_apply,Finsupp.sum_sum_index]
        · refine Finsupp.sum_congr fun e _ => ?_
          split_ifs with h
          · subst h
            rw [Finsupp.single_eq_same,Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero n hp.out.ne_zero)])]
          · rw [Finsupp.single_eq_of_ne (Ne.symm h),Finsupp.sum_zero_index]
        · intro q;simp [zero_pow (pow_ne_zero n hp.out.ne_zero)]
        · intro q c1 c2;rw [add_pow_char_pow c1 c2,add_mul]
      have q1:q11.sum (fun r c=>c ^ p*pMonomial k p r)=f.sum (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e):=by
        dsimp only [q11];rw [Finsupp.sum_sum_index]
        · refine Finsupp.sum_congr fun e _ => ?_
          rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
          have hmv:pMonomial k p e=pMonomial k p (q7 e).1*(pMonomial k p (q7 e).2) ^ p:=by
            conv_lhs=>rw [← hlr e]
            exact q0 _ _
          rw [hmv,mul_pow,← pow_mul,← pow_succ];ring
        · intro r;simp [zero_pow hp.out.ne_zero]
        · intro r c1 c2;rw [add_pow_char c1 c2,add_mul]
      have q3:q11=0:=q5 q11 (q1.trans hf)
      have q4:∀ r,q9 r=0:=fun r=>by
        refine ih.1 (q9 r) ?_
        rw [← q2 r,q3];rfl
      ext e
      have hfe:q9 (q7 e).1 (q7 e).2=f e:=by
        dsimp only [q9];rw [Finsupp.sum_apply,Finsupp.sum]
        by_cases hmem:e∈f.support
        · rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ hne
            split_ifs with h1
            · rw [Finsupp.single_apply,if_neg]
              intro h2;exact hne (by rw [← hlr e',← hlr e,Prod.ext h1 h2])
            · rfl
          · intro h;exact absurd hmem h
        · have hf0:f e=0:=Finsupp.notMem_support_iff.mp hmem
          rw [hf0]
          refine Finset.sum_eq_zero fun e' he' => ?_
          have hne:e'≠e:=fun h=>hmem (h▸he')
          split_ifs with h1
          · rw [Finsupp.single_apply,if_neg]
            intro h2;exact hne (by rw [← hlr e',← hlr e,Prod.ext h1 h2])
          · rfl
      rw [← hfe,q4];rfl
    · intro x
      obtain ⟨g,hg⟩:=q8 x
      let h:PExponents k p B 1→PExponents k p B n →₀ k:=fun r=>(ih.2 (g r)).choose
      have hh:∀ r,(h r).sum (fun q c=>c ^ (p ^ n)*pMonomial k p q)=g r:=fun r=>(ih.2 (g r)).choose_spec
      let f:PExponents k p B (n+1) →₀ k:=g.sum fun r _=>(h r).sum fun q c=>Finsupp.single (q6 (r,q)) c
      refine ⟨f,?_⟩
      dsimp only [f];rw [Finsupp.sum_sum_index]
      · have q10:∀ r∈g.support,
            ((h r).sum fun q c=>Finsupp.single (q6 (r,q)) c).sum
              (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e) =
            (g r) ^ p*pMonomial k p r:=fun r _=>by
          rw [Finsupp.sum_sum_index]
          · calc (h r).sum (fun q c =>
                  (Finsupp.single (q6 (r,q)) c).sum
                    (fun e c'=>c' ^ (p ^ (n+1))*pMonomial k p e))
                = (h r).sum (fun q c =>
                    (c ^ (p ^ n)*pMonomial k p q) ^ p*pMonomial k p r):=by
                  refine Finsupp.sum_congr fun q _ => ?_
                  rw [Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero (n+1) hp.out.ne_zero)])];rw [q0 r q,mul_pow,← pow_mul,← pow_succ];ring
              _=((h r).sum (fun q c=>c ^ (p ^ n)*pMonomial k p q)) ^ p*pMonomial k p r:=by
                  rw [Finsupp.sum,Finsupp.sum,← Finset.sum_mul];congr 1;exact (map_sum (frobenius k p) _ _).symm
              _=(g r) ^ p*pMonomial k p r:=by rw [hh r]
          · intro e;simp [zero_pow (pow_ne_zero (n+1) hp.out.ne_zero)]
          · intro e c1 c2;rw [add_pow_char_pow c1 c2,add_mul]
        rw [Finsupp.sum,Finset.sum_congr rfl q10];exact hg
      · intro e;simp [zero_pow (pow_ne_zero (n+1) hp.out.ne_zero)]
      · intro e c1 c2;rw [add_pow_char_pow c1 c2,add_mul]
end PBasis
section CohenRingConstruction
variable (k:Type u) [Field k] (p : ℕ) [hp:Fact p.Prime] [CharP k p]
variable (B:Set k)
abbrev Kperf:Type u:=PerfectClosure k p
abbrev KWitt:Type u:=WittVector p (Kperf k p)
def toPerf:k →+* Kperf k p:=PerfectClosure.of k p
lemma toPerf_inj:Injective (toPerf k p):=RingHom.injective (toPerf k p)
noncomputable def wittFrob : ℕ → KWitt k p →+* KWitt k p
 | 0=>RingHom.id _
 | n+1=>WittVector.frobenius.comp (wittFrob n)
lemma wittFrob_coeff (n : ℕ) (w:KWitt k p) (i : ℕ) :
  (wittFrob k p n w).coeff i=(w.coeff i) ^ (p ^ n):=by
 induction n with
 | zero=>simp [wittFrob]
 | succ n ih =>
  simp only [wittFrob,RingHom.comp_apply,WittVector.coeff_frobenius_charP,ih,← pow_mul,← pow_succ]
noncomputable def wittInto (n : ℕ) : WittVector p k →+* KWitt k p:=(wittFrob k p n).comp (WittVector.map (toPerf k p))
lemma wittInto_coeff (n : ℕ) (z:WittVector p k) (i : ℕ) :
  (wittInto k p n z).coeff i=toPerf k p ((z.coeff i) ^ (p ^ n)):=by
 simp only [wittInto,RingHom.comp_apply,wittFrob_coeff,WittVector.map_coeff,map_pow]
lemma wittInto_const (n : ℕ) (z:WittVector p k) :
  wittInto k p (n+1) z=wittInto k p n (WittVector.frobenius z):=by
 ext i;rw [wittInto_coeff,wittInto_coeff,WittVector.coeff_frobenius_charP,← pow_mul,← pow_succ']
lemma wittInto_image (n : ℕ) (z:WittVector p k) :
    wittInto k p (n+1) (WittVector.verschiebung z)=(p:KWitt k p)*wittInto k p n z:=by
  have h1:WittVector.frobenius (WittVector.map (toPerf k p) (WittVector.verschiebung z))=(p:KWitt k p)*WittVector.map (toPerf k p) z:=by
    rw [WittVector.map_verschiebung,WittVector.frobenius_verschiebung,mul_comm]
  have q0:∀ m (w:KWitt k p),wittFrob k p (m+1) w=wittFrob k p m (WittVector.frobenius w):=by
    intro m
    induction m with
    | zero=>intro w;rfl
    | succ m ih =>
      intro w;change WittVector.frobenius (wittFrob k p (m+1) w)=WittVector.frobenius (wittFrob k p m (WittVector.frobenius w));rw [ih w]
  calc wittInto k p (n+1) (WittVector.verschiebung z)
      = wittFrob k p n (WittVector.frobenius (WittVector.map (toPerf k p) (WittVector.verschiebung z))):=q0 n _
    _=wittFrob k p n ((p:KWitt k p)*WittVector.map (toPerf k p) z):=by rw [h1]
    _=(p:KWitt k p)*wittInto k p n z:=by
        rw [map_mul,map_natCast];rfl
noncomputable def bLift (b:B) : KWitt k p:=WittVector.teichmuller p (toPerf k p b.1)
noncomputable def bMonomial (e:B →₀ ℕ) : KWitt k p:=e.prod (fun b m=>bLift k p B b ^ m)
lemma bMonomial_zero:bMonomial k p B 0=1:=by
 simp [bMonomial]
lemma bMonomial_add (e1 e2:B →₀ ℕ) :
  bMonomial k p B (e1+e2)=bMonomial k p B e1*bMonomial k p B e2:=by
 simp only [bMonomial]
 exact Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)
lemma bMonomial_const (e:B →₀ ℕ) :
  (bMonomial k p B e).coeff 0=toPerf k p (e.prod (fun b m=>(b:k) ^ m)):=by
 change WittVector.constantCoeff (bMonomial k p B e)=_;simp only [bMonomial,Finsupp.prod,map_prod,map_pow]
 refine Finset.prod_congr rfl fun b _ => ?_
 rfl
lemma bMonomial_extract (n : ℕ) (q:B →₀ ℕ) :
  bMonomial k p B ((p ^ n)•q)=wittInto k p n (q.prod (fun b m=>WittVector.teichmuller p (b:k) ^ m)):=by
 classical
 have h1:bMonomial k p B ((p ^ n)•q)=(bMonomial k p B q) ^ (p ^ n):=by
  simp only [bMonomial,Finsupp.prod]
  have q1:((p ^ n)•q).support=q.support:=by
   ext b;simp only [Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul,ne_eq,mul_eq_zero,pow_ne_zero n hp.out.ne_zero,false_or]
  rw [q1,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Finsupp.smul_apply,smul_eq_mul];rw [mul_comm,pow_mul]
 rw [h1]
 have q0:∀ a:k,wittInto k p n (WittVector.teichmuller p a)=WittVector.teichmuller p (toPerf k p a) ^ (p ^ n):=fun a=>by
  ext i;rw [wittInto_coeff,← map_pow (WittVector.teichmuller p)]
  cases i with
  | zero =>
   rw [WittVector.teichmuller_coeff_zero,WittVector.teichmuller_coeff_zero,map_pow]
  | succ i =>
   rw [WittVector.teichmuller_coeff_pos p a (i+1) (Nat.succ_pos i),zero_pow (pow_ne_zero n hp.out.ne_zero),map_zero,WittVector.teichmuller_coeff_pos p _ (i+1) (Nat.succ_pos i)]
 simp only [bMonomial,Finsupp.prod,map_prod,map_pow,← Finset.prod_pow]
 refine Finset.prod_congr rfl fun b _ => ?_
 rw [q0 b.1,← pow_mul,mul_comm,pow_mul];rfl
noncomputable def cohenStage (n : ℕ) : Subring (KWitt k p):=Subring.closure (Set.range (bLift k p B) ∪ Set.range (wittInto k p n))
lemma cohenStage_anti:Antitone (cohenStage k p B):=by
 refine antitone_nat_of_succ_le fun n => ?_
 rw [cohenStage,Subring.closure_le];rintro x (⟨b,rfl⟩ | ⟨z,rfl⟩)
 · exact Subring.subset_closure (Or.inl ⟨b,rfl⟩)
 ·
  rw [wittInto_const];exact Subring.subset_closure (Or.inr ⟨WittVector.frobenius z,rfl⟩)
lemma mem_cohenStage (n : ℕ) (x:KWitt k p) :
    x∈cohenStage k p B n ↔
      ∃ f:PExponents k p B n →₀ WittVector p k,x=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1):=by
  classical
  constructor
  · intro hx
    let T:Subring (KWitt k p) :=
      { carrier:={ y | ∃ f:PExponents k p B n →₀ WittVector p k,y=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1) }
        zero_mem':=⟨0,by simp⟩
        one_mem':=by
          let e0:PExponents k p B n:=⟨0,fun _=>pow_pos hp.out.pos n⟩
          refine ⟨Finsupp.single e0 1,?_⟩
          rw [Finsupp.sum_single_index (by simp)];simp [e0,bMonomial_zero], add_mem':=by
          rintro _ _ ⟨f1,rfl⟩ ⟨f2,rfl⟩
          refine ⟨f1+f2,?_⟩
          rw [Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
        neg_mem':=by
          rintro _ ⟨f,rfl⟩
          refine ⟨-f,?_⟩
          have q5:(-f).sum (fun e z=>wittInto k p n z*bMonomial k p B e.1)+f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1)=0:=by
            rw [← Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
            simp
          exact eq_neg_of_add_eq_zero_left q5 |>.symm
        mul_mem':=by
          have q2:∀ (z1 z2:WittVector p k) (e1 e2:PExponents k p B n),
              ∃ f:PExponents k p B n →₀ WittVector p k,(wittInto k p n z1*bMonomial k p B e1.1)*(wittInto k p n z2*bMonomial k p B e2.1)=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1):=by
            intro z1 z2 e1 e2;let e:B →₀ ℕ := e1.1+e2.1;let q:B →₀ ℕ := e.mapRange (· / p ^ n) (Nat.zero_div _);let r:B →₀ ℕ := e.mapRange (· % p ^ n) (Nat.zero_mod _)
            have q3:∀ b:B,r b < p ^ n:=fun b=>by
              simp only [r,Finsupp.mapRange_apply];exact Nat.mod_lt _ (pow_pos hp.out.pos n)
            have q4:e1.1+e2.1=(p ^ n)•q+r:=by
              ext b;simp only [e,q,r,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];exact (Nat.div_add_mod (e1.1 b+e2.1 b) (p ^ n)).symm
            let rM:PExponents k p B n:=⟨r,q3⟩
            let qW:WittVector p k:=q.prod (fun b m=>WittVector.teichmuller p (b:k) ^ m)
            refine ⟨Finsupp.single rM (z1*z2*qW),?_⟩
            rw [Finsupp.sum_single_index (by simp)]
            have ht:bMonomial k p B e1.1*bMonomial k p B e2.1=wittInto k p n qW*bMonomial k p B r:=by
              rw [← bMonomial_add,q4,bMonomial_add,bMonomial_extract]
            calc (wittInto k p n z1*bMonomial k p B e1.1)*(wittInto k p n z2*bMonomial k p B e2.1)
                = wittInto k p n z1*wittInto k p n z2*(bMonomial k p B e1.1*bMonomial k p B e2.1):=by ring
              _=wittInto k p n z1*wittInto k p n z2*(wittInto k p n qW*bMonomial k p B r):=by rw [ht]
              _=wittInto k p n (z1*z2*qW)*bMonomial k p B rM.1:=by
                  simp only [map_mul,rM];ring
          have q1:∀ {y1 y2:KWitt k p},(∃ f:PExponents k p B n →₀ WittVector p k,y1=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1))→(∃ f:PExponents k p B n →₀ WittVector p k,y2=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1))→∃ f:PExponents k p B n →₀ WittVector p k,y1+y2=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1):=by
            rintro _ _ ⟨f1,rfl⟩ ⟨f2,rfl⟩
            exact ⟨f1+f2,(Finsupp.sum_add_index' (fun _=>by simp)
              (fun _ _ _=>by rw [map_add,add_mul])).symm⟩
          have q0:∀ {ι : Type u} (s:Finset ι) (g : ι → KWitt k p),
              (∀ i∈s,∃ f:PExponents k p B n →₀ WittVector p k,g i=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1)) →
              ∃ f:PExponents k p B n →₀ WittVector p k,∑ i∈s,g i=f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1):=by
            intro ι s g
            refine Finset.induction_on s (fun _=>⟨0,by simp⟩) ?_
            intro a s' ha ih hg;rw [Finset.sum_insert ha]
            exact q1 (hg a (Finset.mem_insert_self a s'))
              (ih fun i hi=>hg i (Finset.mem_insert_of_mem hi))
          rintro _ _ ⟨f1,rfl⟩ ⟨f2,rfl⟩;rw [Finsupp.sum,Finsupp.sum,Finset.sum_mul]
          refine q0 f1.support _ fun e1 _ => ?_
          rw [Finset.mul_sum]
          exact q0 f2.support _ fun e2 _=>q2 _ _ e1 e2 }
    have hle:cohenStage k p B n ≤ T:=by
      rw [cohenStage,Subring.closure_le];rintro y (⟨b,rfl⟩ | ⟨z,rfl⟩)
      · cases n with
        | zero =>
          let e0:PExponents k p B 0:=⟨0,fun _=>by simp⟩
          refine ⟨Finsupp.single e0 (WittVector.teichmuller p b.1),?_⟩
          rw [Finsupp.sum_single_index (by simp),bMonomial_zero,mul_one];simp [wittInto,wittFrob,bLift]
        | succ m =>
          let eb:PExponents k p B (m+1):=⟨Finsupp.single b 1,fun b'=>by
            by_cases h:b'=b
            · subst h
              rw [Finsupp.single_eq_same];exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
            · rw [Finsupp.single_eq_of_ne h]
              exact pow_pos hp.out.pos _⟩
          refine ⟨Finsupp.single eb 1,?_⟩
          rw [Finsupp.sum_single_index (by simp),map_one,one_mul];simp [eb,bMonomial,Finsupp.prod_single_index]
      · let e0:PExponents k p B n:=⟨0,fun _=>pow_pos hp.out.pos n⟩
        refine ⟨Finsupp.single e0 z,?_⟩
        rw [Finsupp.sum_single_index (by simp),bMonomial_zero,mul_one]
    exact hle hx
  · rintro ⟨f,rfl⟩
    rw [Finsupp.sum]
    refine Subring.sum_mem _ fun e _=>Subring.mul_mem _ ?_ ?_
    · exact Subring.subset_closure (Or.inr ⟨f e,rfl⟩)
    · simp only [bMonomial,Finsupp.prod]
      exact (cohenStage k p B n).prod_mem fun b _=>(cohenStage k p B n).pow_mem
        (Subring.subset_closure (Or.inl ⟨b,rfl⟩)) _
lemma cohenStage_div_p (q3:PIndependent k p B)
  (q5:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  (n : ℕ) {x:KWitt k p} (hx:x∈cohenStage k p B (n+1))
  (hxp:x∈span {(p:KWitt k p)}) :
  ∃ y∈cohenStage k p B n,x=(p:KWitt k p)*y:=by
 classical
 obtain ⟨f,rfl⟩:=(mem_cohenStage k p B (n+1) x).mp hx
 have hx0:(f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1)).coeff 0=0:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp hxp
 let f0:PExponents k p B (n+1) →₀ k:=f.mapRange (fun z=>z.coeff 0) (WittVector.zero_coeff p k 0)
 have q2:f0.sum (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e)=0:=by
  apply toPerf_inj k p;rw [map_zero,← hx0]
  change toPerf k p (f0.sum (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e))=WittVector.constantCoeff (f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1))
  rw [Finsupp.sum_mapRange_index (fun _=>by simp [zero_pow (pow_ne_zero (n+1) hp.out.ne_zero)])]
  rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul,map_mul];congr 1
  · exact (wittInto_coeff k p (n+1) (f e) 0).symm
  · exact (bMonomial_const k p B e.1).symm
 have q0:f0=0:=(pBasis_higher k p q3 q5 (n+1)).1 f0 q2
 have q1:∀ e:PExponents k p B (n+1),(f e).coeff 0=0:=fun e=>by
  have:=congrArg (fun g:PExponents k p B (n+1) →₀ k=>g e) q0
  simpa [f0] using this
 have q4:∀ e:PExponents k p B (n+1),f e=WittVector.verschiebung ((f e).shift 1):=fun e=>by
  have h1:=WittVector.eq_iterate_verschiebung (x:=f e) (n:=1) (fun i hi=>by
   have : i=0:=by omega
   subst this
   exact q1 e)
  simpa using h1
 let y:KWitt k p:=f.sum (fun e z=>wittInto k p n (z.shift 1)*bMonomial k p B e.1)
 have q6:y∈cohenStage k p B n:=by
  dsimp only [y];rw [Finsupp.sum]
  refine Subring.sum_mem _ fun e _=>Subring.mul_mem _ ?_ ?_
  · exact Subring.subset_closure (Or.inr ⟨(f e).shift 1,rfl⟩)
  ·
   simp only [bMonomial,Finsupp.prod]
   exact (cohenStage k p B n).prod_mem fun b _=>(cohenStage k p B n).pow_mem
    (Subring.subset_closure (Or.inl ⟨b,rfl⟩)) _
 refine ⟨y,q6,?_⟩
 dsimp only [y];rw [Finsupp.sum,Finsupp.sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e _ => ?_
 conv_lhs=>rw [q4 e,wittInto_image]
 ring
lemma cohenStage_const (n : ℕ) {x:KWitt k p} (hx:x∈cohenStage k p B n) :
  ∃ a:k,x.coeff 0=toPerf k p a:=by
 obtain ⟨f,rfl⟩:=(mem_cohenStage k p B n x).mp hx
 refine ⟨f.sum (fun e z=>(z.coeff 0) ^ (p ^ n)*pMonomial k p e),?_⟩
 change WittVector.constantCoeff (f.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1))=_
 rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun e _ => ?_
 rw [map_mul,map_mul];congr 1
 · exact wittInto_coeff k p n (f e) 0
 · exact bMonomial_const k p B e.1
lemma cohenStage_const_surj (q0:PIndependent k p B)
  (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  (n : ℕ) (a:k) :
  ∃ x∈cohenStage k p B n,x.coeff 0=toPerf k p a:=by
 classical
 obtain ⟨f,hf⟩:=(pBasis_higher k p q0 q1 n).2 a
 let fW:PExponents k p B n →₀ WittVector p k:=f.mapRange (fun c=>WittVector.teichmuller p c) (WittVector.teichmuller_zero p)
 let x:KWitt k p:=fW.sum (fun e z=>wittInto k p n z*bMonomial k p B e.1)
 refine ⟨x,(mem_cohenStage k p B n x).mpr ⟨fW,rfl⟩,?_⟩
 change WittVector.constantCoeff x=toPerf k p a;rw [← hf];dsimp only [x,fW]
 rw [Finsupp.sum_mapRange_index (fun _=>by simp)]
 rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun e _ => ?_
 rw [map_mul,map_mul];congr 1
 · exact wittInto_coeff k p n (WittVector.teichmuller p (f e)) 0
 · exact bMonomial_const k p B e.1
lemma cohenStage_approx (q1:PIndependent k p B)
  (q2:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x) :
  ∀ n m : ℕ,1 ≤ n→n ≤ m→∀ x∈cohenStage k p B n,∃ y∈cohenStage k p B m,x - y∈span {(p:KWitt k p) ^ n}:=by
 intro n
 induction n with
 | zero=>intro m h0;omega
 | succ n ih =>
  intro m _ hnm x hx
  cases n with
  | zero =>
   obtain ⟨a,ha⟩:=cohenStage_const k p B 1 hx;obtain ⟨y,hy,hy0⟩:=cohenStage_const_surj k p B q1 q2 m a
   refine ⟨y,hy,?_⟩
   rw [pow_one,WittVector.mem_span_p_iff_coeff_zero_eq_zero];rw [← WittVector.constantCoeff_apply,map_sub];change x.coeff 0 - y.coeff 0=0;rw [ha,hy0,sub_self]
  | succ n' =>
   obtain ⟨a,ha⟩:=cohenStage_const k p B (n'+2) hx;obtain ⟨y0,hy0_mem,hy0_coeff⟩:=cohenStage_const_surj k p B q1 q2 m a;have q3:y0∈cohenStage k p B (n'+2):=cohenStage_anti k p B hnm hy0_mem
   have q0:x - y0∈span {(p:KWitt k p)}:=by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero,← WittVector.constantCoeff_apply,map_sub];change x.coeff 0 - y0.coeff 0=0;rw [ha,hy0_coeff,sub_self]
   obtain ⟨u,hu_mem,hxu⟩:=cohenStage_div_p k p B q1 q2 (n'+1)
    ((cohenStage k p B (n'+2)).sub_mem hx q3) q0
   obtain ⟨v,hv_mem,huv⟩:=ih m (Nat.succ_le_succ (Nat.zero_le _)) (by omega) u hu_mem
   refine ⟨y0+(p:KWitt k p)*v,(cohenStage k p B m).add_mem hy0_mem
    ((cohenStage k p B m).mul_mem (natCast_mem _ p) hv_mem),?_⟩
   obtain ⟨w,hw⟩:=mem_span_singleton.mp huv;rw [mem_span_singleton]
   refine ⟨w,?_⟩
   have h1:x - (y0+(p:KWitt k p)*v)=(p:KWitt k p)*(u - v):=by
    linear_combination hxu
   rw [h1,hw];ring
noncomputable def cohenTrunc (n : ℕ) : Subring (KWitt k p) := {
 carrier:={ x:KWitt k p | ∃ s∈cohenStage k p B n,x - s∈span {(p:KWitt k p) ^ n} }
 zero_mem':=⟨0,(cohenStage k p B n).zero_mem,by simp⟩
 one_mem':=⟨1,(cohenStage k p B n).one_mem,by simp⟩, add_mem':=by
  rintro x y ⟨sx,hsx,hx⟩ ⟨sy,hsy,hy⟩
  refine ⟨sx+sy,(cohenStage k p B n).add_mem hsx hsy,?_⟩
  have : x+y - (sx+sy)=(x - sx)+(y - sy):=by ring
  rw [this];exact Ideal.add_mem _ hx hy
 neg_mem':=by
  rintro x ⟨sx,hsx,hx⟩
  refine ⟨-sx,(cohenStage k p B n).neg_mem hsx,?_⟩
  have : -x - -sx = -(x - sx):=by ring
  rw [this];exact Submodule.neg_mem _ hx
 mul_mem':=by
  rintro x y ⟨sx,hsx,hx⟩ ⟨sy,hsy,hy⟩
  refine ⟨sx*sy,(cohenStage k p B n).mul_mem hsx hsy,?_⟩
  have : x*y - sx*sy=(x - sx)*y+sx*(y - sy):=by ring
  rw [this];exact Ideal.add_mem _ (Ideal.mul_mem_right y _ hx) (Ideal.mul_mem_left _ sx hy)
}
lemma cohenTrunc_anti:Antitone (cohenTrunc k p B):=by
 refine antitone_nat_of_succ_le fun n x ⟨s,hs,hxs⟩ => ?_
 refine ⟨s,cohenStage_anti k p B (Nat.le_succ n) hs,?_⟩
 have hle:span {(p:KWitt k p) ^ (n+1)} ≤ span {(p:KWitt k p) ^ n}:=by
  rw [Ideal.span_singleton_le_span_singleton];exact pow_dvd_pow _ (Nat.le_succ n)
 exact hle hxs
noncomputable def cohenSubring:Subring (KWitt k p) := ⨅ n : ℕ,cohenTrunc k p B (n+1)
abbrev Cohen:Type u:=cohenSubring k p B
lemma coeff_cohen (x:KWitt k p) :
  x∈cohenSubring k p B↔∀ n : ℕ,1 ≤ n→x∈cohenTrunc k p B n:=by
 simp only [cohenSubring,Subring.mem_iInf];constructor
 ·
  intro h n hn;obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hn;exact h m
 ·
  intro h n;exact h (n+1) (Nat.succ_le_succ (Nat.zero_le n))
lemma cohen_lift (q4:PIndependent k p B)
  (q7:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  (n : ℕ) (hn:1 ≤ n) {s:KWitt k p} (hs:s∈cohenStage k p B n) :
  ∃ c:Cohen k p B,(c:KWitt k p) - s∈span {(p:KWitt k p) ^ n}:=by
 classical
 have q8:∀ k0 : ℕ,∀ x∈cohenStage k p B (n+k0),∃ y∈cohenStage k p B (n+k0+1),x - y∈span {(p:KWitt k p) ^ (n+k0)} :=
  fun k0 x hx=>cohenStage_approx k p B q4 q7 (n+k0) (n+k0+1)
   (by omega) (Nat.le_succ _) x hx
 let seq:(j : ℕ)→{ x:KWitt k p // x∈cohenStage k p B (n+j) } :=
  Nat.rec ⟨s,hs⟩ fun j prev =>
   ⟨(q8 j prev.1 prev.2).choose,(q8 j prev.1 prev.2).choose_spec.1⟩
 have q0:∀ j : ℕ,(seq j).1 - (seq (j+1)).1∈span {(p:KWitt k p) ^ (n+j)}:=fun j=>(q8 j (seq j).1 (seq j).2).choose_spec.2
 have q1:∀ {i j : ℕ},i ≤ j→(seq i).1 - (seq j).1∈span {(p:KWitt k p) ^ (n+i)}:=by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base=>simp
  | succ j hij ih =>
   have h1:(seq i).1 - (seq (j+1)).1=((seq i).1 - (seq j).1)+((seq j).1 - (seq (j+1)).1):=by
    ring
   rw [h1]
   refine Ideal.add_mem _ ih ?_
   have hle:span {(p:KWitt k p) ^ (n+j)} ≤ span {(p:KWitt k p) ^ (n+i)}:=by
    rw [Ideal.span_singleton_le_span_singleton];exact pow_dvd_pow _ (Nat.add_le_add_left hij n)
   exact hle (q0 j)
 let q5 : ℕ → KWitt k p:=fun m=>(seq m).1
 have q2:∀ {a b : ℕ},a ≤ b→q5 a ≡ q5 b [SMOD (span {(p:KWitt k p)} ^ a•(⊤ : Submodule (KWitt k p) (KWitt k p)))]:=by
  intro a b hab;rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top]
  have hle:span {(p:KWitt k p) ^ (n+a)} ≤ span {(p:KWitt k p) ^ a}:=by
   rw [Ideal.span_singleton_le_span_singleton];exact pow_dvd_pow _ (Nat.le_add_left a n)
  exact hle (q1 hab)
 obtain ⟨L,hL⟩:=IsPrecomplete.prec' (I:=span {(p:KWitt k p)}) (M:=KWitt k p) q5 q2
 have q3:∀ j : ℕ,L - (seq j).1∈span {(p:KWitt k p) ^ (n+j)}:=by
  intro j;have h1:=hL (n+j);rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top] at h1
  have h1':L - (seq (n+j)).1∈span {(p:KWitt k p) ^ (n+j)}:=by
   simpa [q5,neg_sub] using Submodule.neg_mem _ h1
  have h2:(seq (n+j)).1 - (seq j).1∈span {(p:KWitt k p) ^ (n+j)}:=by
   have q9:=Submodule.neg_mem _ (q1 (Nat.le_add_left j n));simpa [neg_sub] using q9
  have h3:L - (seq j).1=(L - (seq (n+j)).1)+((seq (n+j)).1 - (seq j).1):=by ring
  rw [h3];exact Ideal.add_mem _ h1' h2
 have q6:L∈cohenSubring k p B:=by
  rw [coeff_cohen];intro m hm
  by_cases hmn:m ≤ n
  ·
   refine cohenTrunc_anti k p B hmn ⟨s,hs,?_⟩
   simpa [seq] using q3 0
  ·
   obtain ⟨j,rfl⟩ : ∃ j,m=n+j:=⟨m - n,by omega⟩;exact ⟨(seq j).1,(seq j).2,q3 j⟩
 refine ⟨⟨L,q6⟩,?_⟩
 simpa [seq] using q3 0
lemma cohen_p (q0:PIndependent k p B)
    (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
    (c:Cohen k p B) (hcp:(c:KWitt k p)∈span {(p:KWitt k p)}) :
    ∃ c':Cohen k p B,c=(p:Cohen k p B)*c':=by
  obtain ⟨y,hy⟩:=mem_span_singleton.mp hcp
  have q3:y∈cohenSubring k p B:=by
    rw [coeff_cohen];intro n hn;have q2:(c:KWitt k p)∈cohenTrunc k p B (n+1):=(coeff_cohen k p B _).mp c.2 (n+1) (by omega);obtain ⟨s,hs,hcs⟩:=q2;obtain ⟨w,hw⟩:=mem_span_singleton.mp hcs
    have hsp:s∈span {(p:KWitt k p)}:=by
      rw [mem_span_singleton]
      refine ⟨y - (p:KWitt k p) ^ n*w,?_⟩
      calc s=(c:KWitt k p) - ((c:KWitt k p) - s):=by ring
        _=(p:KWitt k p)*y - (p:KWitt k p) ^ (n+1)*w:=by rw [hw,hy]
        _=(p:KWitt k p)*(y - (p:KWitt k p) ^ n*w):=by rw [pow_succ'];ring
    obtain ⟨t,ht,hst⟩:=cohenStage_div_p k p B q0 q1 n hs hsp
    refine ⟨t,ht,?_⟩
    rw [mem_span_singleton]
    refine ⟨w,?_⟩
    have q5:(p:KWitt k p)*(y - t)=(p:KWitt k p)*((p:KWitt k p) ^ n*w):=by
      calc (p:KWitt k p)*(y - t)
          = (c:KWitt k p) - s:=by rw [hy,hst];ring
        _=(p:KWitt k p) ^ (n+1)*w:=hw
        _=(p:KWitt k p)*((p:KWitt k p) ^ n*w):=by rw [pow_succ'];ring
    have q4:(y - t - (p:KWitt k p) ^ n*w)*(p:KWitt k p)=0:=by
      linear_combination q5
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ q4)
  refine ⟨⟨y,q3⟩,Subtype.ext ?_⟩
  simpa using hy
lemma cohen_unit (q0:PIndependent k p B)
  (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  (n : ℕ) (c:Cohen k p B) :
  (c:KWitt k p)∈span {(p:KWitt k p) ^ n}↔c∈span {(p:Cohen k p B) ^ n}:=by
 induction n generalizing c with
 | zero=>simp
 | succ n ih =>
  constructor
  ·
   intro hc
   have hcp:(c:KWitt k p)∈span {(p:KWitt k p)}:=by
    have hle:span {(p:KWitt k p) ^ (n+1)} ≤ span {(p:KWitt k p)}:=by
     rw [Ideal.span_singleton_le_span_singleton];exact dvd_pow_self _ (Nat.succ_ne_zero n)
    exact hle hc
   obtain ⟨c',rfl⟩:=cohen_p k p B q0 q1 c hcp
   have hc':(c':KWitt k p)∈span {(p:KWitt k p) ^ n}:=by
    obtain ⟨w,hw⟩:=mem_span_singleton.mp hc;rw [mem_span_singleton]
    refine ⟨w,?_⟩
    have q2:((c':KWitt k p) - (p:KWitt k p) ^ n*w)*(p:KWitt k p)=0:=by
     have : (p:KWitt k p)*(c':KWitt k p)=(p:KWitt k p) ^ (n+1)*w:=by
      simpa using hw
     rw [pow_succ'] at this
     linear_combination this
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ q2)
   obtain ⟨d,hd⟩:=mem_span_singleton.mp ((ih c').mp hc');rw [mem_span_singleton]
   refine ⟨d,?_⟩
   rw [hd,pow_succ'];ring
  ·
   intro hc;obtain ⟨d,hd⟩:=mem_span_singleton.mp hc;rw [mem_span_singleton];exact ⟨(d:KWitt k p),by simpa using congrArg Subtype.val hd⟩
lemma cohen_dvr (q6:PIndependent k p B)
    (q8:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
    (c:Cohen k p B) (hc:(c:KWitt k p).coeff 0≠0) : IsUnit c:=by
  have huW:IsUnit (c:KWitt k p):=WittVector.isUnit_of_coeff_zero_ne_zero _ hc;let uW:(KWitt k p)ˣ := huW.unit;let q12:KWitt k p:=(uW⁻¹ : (KWitt k p)ˣ);have q2:q12*(c:KWitt k p)=1:=uW.inv_mul;have q1:(c:KWitt k p)*q12=1:=uW.mul_inv
  have q4:q12∈cohenSubring k p B:=by
    rw [coeff_cohen];intro n hn;have hc1:(c:KWitt k p)∈cohenTrunc k p B 1:=(coeff_cohen k p B _).mp c.2 1 le_rfl;obtain ⟨s1,hs1,hcs1⟩:=hc1;obtain ⟨a0,ha0⟩:=cohenStage_const k p B 1 hs1
    have q15:(c:KWitt k p).coeff 0=toPerf k p a0:=by
      have h0:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hcs1);rw [← WittVector.constantCoeff_apply,map_sub,sub_eq_zero] at h0;exact h0.trans ha0
    have q7:a0≠0:=fun h0=>hc (by rw [q15,h0,map_zero])
    obtain ⟨b0,hb0_mem,hb0_coeff⟩:=cohenStage_const_surj k p B q6 q8 n a0⁻¹
    have q10:1 - (c:KWitt k p)*b0∈span {(p:KWitt k p)}:=by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero,← WittVector.constantCoeff_apply,
        map_sub,map_one,map_mul]
      change 1 - (c:KWitt k p).coeff 0*b0.coeff 0=0;rw [q15,hb0_coeff,← map_mul,mul_inv_cancel₀ q7,map_one,sub_self]
    let d:KWitt k p:=1 - (c:KWitt k p)*b0
    have q9:d∈cohenTrunc k p B n :=
      (cohenTrunc k p B n).sub_mem (cohenTrunc k p B n).one_mem
        ((cohenTrunc k p B n).mul_mem ((coeff_cohen k p B _).mp c.2 n hn) ⟨b0,hb0_mem,by simp⟩)
    let q3:KWitt k p:=b0 * ∑ i∈Finset.range n,d ^ i
    have q0:q3∈cohenTrunc k p B n :=
      (cohenTrunc k p B n).mul_mem ⟨b0,hb0_mem,by simp⟩
        ((cohenTrunc k p B n).sum_mem fun i _=>(cohenTrunc k p B n).pow_mem q9 i)
    have q5:(c:KWitt k p)*q3=1 - d ^ n:=by
      have q11:(1 - d) * ∑ i∈Finset.range n,d ^ i=1 - d ^ n:=by
        have:=geom_sum_mul d n
        linear_combination -this
      have h1d:(c:KWitt k p)*b0=1 - d:=by dsimp only [d];ring
      calc (c:KWitt k p)*q3
          = ((c:KWitt k p)*b0) * ∑ i∈Finset.range n,d ^ i:=by dsimp only [q3];ring
        _=(1 - d) * ∑ i∈Finset.range n,d ^ i:=by rw [h1d]
        _=1 - d ^ n:=q11
    have hdn:d ^ n∈span {(p:KWitt k p) ^ n}:=by
      rw [← span_singleton_pow];exact Ideal.pow_mem_pow q10 n
    have q14:q12 - q3∈span {(p:KWitt k p) ^ n}:=by
      have q13:q12 - q3=q12*d ^ n:=by
        calc q12 - q3
            = q12 - q12*((c:KWitt k p)*q3):=by
              rw [← mul_assoc,q2,one_mul]
          _=q12*(1 - (c:KWitt k p)*q3):=by ring
          _=q12*d ^ n:=by rw [q5];ring
      rw [q13];exact Ideal.mul_mem_left _ _ hdn
    obtain ⟨s,hs,hinv_s⟩:=q0
    refine ⟨s,hs,?_⟩
    have : q12 - s=(q12 - q3)+(q3 - s):=by ring
    rw [this];exact Ideal.add_mem _ q14 hinv_s
  refine ⟨⟨c,⟨q12,q4⟩,?_,?_⟩,rfl⟩
  · exact Subtype.ext q1
  · exact Subtype.ext q2
lemma cohen_max (q3:PIndependent k p B)
  (q6:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x) :
  IsDiscreteValuationRing (Cohen k p B):=by
 have q0 : ¬ IsUnit (p:Cohen k p B):=by
  intro hu
  have huW:IsUnit (p:KWitt k p):=by
   have:=hu.map (cohenSubring k p B).subtype;simpa using this
  exact (WittVector.irreducible p (k:=Kperf k p)).not_isUnit huW
 have q1:Irreducible (p:Cohen k p B):=by
  refine ⟨q0,fun a b hab => ?_⟩
  have q8:(p:KWitt k p)=(a:KWitt k p)*(b:KWitt k p):=by
   simpa using congrArg Subtype.val hab
  rcases (WittVector.irreducible p (k:=Kperf k p)).isUnit_or_isUnit q8 with ha | hb
  ·
   left
   have ha0:(a:KWitt k p).coeff 0≠0:=by
    intro h0;have q7:(a:KWitt k p)∈span {(p:KWitt k p)}:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0;obtain ⟨w,hw⟩:=mem_span_singleton.mp q7
    exact (WittVector.irreducible p (k:=Kperf k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw▸ha))
   exact cohen_dvr k p B q3 q6 a ha0
  ·
   right
   have hb0:(b:KWitt k p).coeff 0≠0:=by
    intro h0;have q7:(b:KWitt k p)∈span {(p:KWitt k p)}:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0;obtain ⟨w,hw⟩:=mem_span_singleton.mp q7
    exact (WittVector.irreducible p (k:=Kperf k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw▸hb))
   exact cohen_dvr k p B q3 q6 b hb0
 refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p,q1,fun {x} hx => ?_⟩
 have hxW:(x:KWitt k p)≠0:=fun h0=>hx (Subtype.ext h0)
 obtain ⟨m,uW,hxu⟩:=WittVector.exists_eq_pow_p_mul' (x:KWitt k p) hxW
 have q4:x∈span {(p:Cohen k p B) ^ m}:=by
  rw [← cohen_unit k p B q3 q6 m x,mem_span_singleton];exact ⟨(uW:KWitt k p),hxu⟩
 obtain ⟨u,hu⟩:=mem_span_singleton.mp q4
 have q5:(u:KWitt k p)=(uW:KWitt k p):=by
  have q9:(p:KWitt k p) ^ m*(u:KWitt k p)=(p:KWitt k p) ^ m*(uW:KWitt k p):=by
   have:=congrArg Subtype.val hu;simpa [hxu] using this.symm
  exact mul_left_cancel₀ (pow_ne_zero m (WittVector.p_ne_zero p (Kperf k p))) q9
 have hu0:(u:KWitt k p).coeff 0≠0:=by
  rw [q5];intro h0;have q7:(uW:KWitt k p)∈span {(p:KWitt k p)}:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr h0;obtain ⟨w,hw⟩:=mem_span_singleton.mp q7
  exact (WittVector.irreducible p (k:=Kperf k p)).not_isUnit (isUnit_of_mul_isUnit_left (hw▸uW.isUnit))
 have q2:IsUnit u:=cohen_dvr k p B q3 q6 u hu0
 refine ⟨m,q2.unit,?_⟩
 rw [q2.unit_spec];exact hu.symm
lemma cohen_complete (q0:PIndependent k p B)
  (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  [IsDiscreteValuationRing (Cohen k p B)] :
  maximalIdeal (Cohen k p B)=span {(p:Cohen k p B)}:=by
 refine le_antisymm ?_ ?_
 ·
  intro c hc
  have hc0:(c:KWitt k p).coeff 0=0:=by
   by_contra hne
   exact hc (cohen_dvr k p B q0 q1 c hne)
  have hcp:(c:KWitt k p)∈span {(p:KWitt k p)}:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hc0;obtain ⟨c',rfl⟩:=cohen_p k p B q0 q1 c hcp;exact mem_span_singleton.mpr ⟨c',rfl⟩
 ·
  rw [span_singleton_le_iff_mem];intro hu
  exact (WittVector.irreducible p (k:=Kperf k p)).not_isUnit
   (by simpa using hu.map (cohenSubring k p B).subtype)
lemma cohen_const_exists (q0:PIndependent k p B)
  (q2:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  [IsDiscreteValuationRing (Cohen k p B)] :
  IsAdicComplete (maximalIdeal (Cohen k p B)) (Cohen k p B):=by
 rw [cohen_complete k p B q0 q2]
 refine { haus' := ?_,prec' := ?_ }
 ·
  intro c hc;apply Subtype.ext
  refine IsHausdorff.haus' (I:=span {(p:KWitt k p)}) (M:=KWitt k p) (c:KWitt k p) fun n => ?_
  have hcn:=hc n;rw [SModEq.zero,span_singleton_pow,smul_eq_mul,mul_top] at hcn ⊢;exact (cohen_unit k p B q0 q2 n c).mpr hcn
 ·
  intro f hf
  have hfW:∀ {m n : ℕ},m ≤ n →
    (f m:KWitt k p) ≡ (f n:KWitt k p)
     [SMOD (span {(p:KWitt k p)} ^ m•(⊤ : Submodule (KWitt k p) (KWitt k p)))]:=by
   intro m n hmn;have h:=hf hmn;rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top] at h ⊢;exact (cohen_unit k p B q0 q2 m (f m - f n)).mpr h
  obtain ⟨L,hL⟩:=IsPrecomplete.prec' (I:=span {(p:KWitt k p)}) (M:=KWitt k p)
   (fun m=>(f m:KWitt k p)) hfW
  have q1:L∈cohenSubring k p B:=by
   rw [coeff_cohen];intro n hn;have hLn:=hL n;rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top] at hLn
   have hLn':L - (f n:KWitt k p)∈span {(p:KWitt k p) ^ n}:=by
    simpa [neg_sub] using Submodule.neg_mem _ hLn
   obtain ⟨s,hs,hfs⟩:=(coeff_cohen k p B _).mp (f n).2 n hn
   refine ⟨s,hs,?_⟩
   have : L - s=(L - (f n:KWitt k p))+((f n:KWitt k p) - s):=by ring
   rw [this];exact Ideal.add_mem _ hLn' hfs
  refine ⟨⟨L,q1⟩,fun n => ?_⟩
  rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top];rw [← cohen_unit k p B q0 q2 n];have hLn:=hL n;rw [SModEq.sub_mem,span_singleton_pow,smul_eq_mul,mul_top] at hLn;simpa using hLn
lemma cohenResidue (c:Cohen k p B) :
  ∃ a:k,(c:KWitt k p).coeff 0=toPerf k p a:=by
 obtain ⟨s,hs,hcs⟩:=(coeff_cohen k p B _).mp c.2 1 le_rfl;obtain ⟨a,ha⟩:=cohenStage_const k p B 1 hs
 refine ⟨a,?_⟩
 have q0:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hcs);rw [← WittVector.constantCoeff_apply,map_sub,sub_eq_zero] at q0;simp only [WittVector.constantCoeff_apply] at q0;exact q0.trans ha
noncomputable def cohenResidue_apply:Cohen k p B →+* k :=
 {
  toFun:=fun c=>(cohenResidue k p B c).choose
  map_one':=by
   apply toPerf_inj k p;rw [← (cohenResidue k p B 1).choose_spec,map_one]
   exact WittVector.one_coeff_zero (p:=p) (R:=Kperf k p)
  map_mul':=fun x y=>by
   apply toPerf_inj k p;rw [map_mul,← (cohenResidue k p B _).choose_spec,← (cohenResidue k p B x).choose_spec,← (cohenResidue k p B y).choose_spec];exact WittVector.mul_coeff_zero _ _
  map_zero':=by
   apply toPerf_inj k p;rw [← (cohenResidue k p B 0).choose_spec,map_zero];exact WittVector.zero_coeff p (Kperf k p) 0
  map_add':=fun x y=>by
   apply toPerf_inj k p;rw [map_add,← (cohenResidue k p B _).choose_spec,← (cohenResidue k p B x).choose_spec,← (cohenResidue k p B y).choose_spec]
   exact WittVector.add_coeff_zero _ _ }
lemma cohenResidue_onto (c:Cohen k p B) :
  toPerf k p (cohenResidue_apply k p B c)=(c:KWitt k p).coeff 0 :=
 (cohenResidue k p B c).choose_spec.symm
lemma cohenResidue_ker (q0:PIndependent k p B)
  (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x) :
  Surjective (cohenResidue_apply k p B):=by
 intro a;obtain ⟨s,hs,hs0⟩:=cohenStage_const_surj k p B q0 q1 1 a;obtain ⟨c,hc⟩:=cohen_lift k p B q0 q1 1 le_rfl hs
 refine ⟨c,toPerf_inj k p ?_⟩
 rw [cohenResidue_onto,← hs0];have q2:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hc);rw [← WittVector.constantCoeff_apply,map_sub,sub_eq_zero] at q2;exact q2
lemma congr_map_sum (q0:PIndependent k p B)
  (q1:∀ x:k,∃ f:PExponents k p B 1 →₀ k,f.sum (fun e c=>c ^ p*pMonomial k p e)=x)
  [IsDiscreteValuationRing (Cohen k p B)] :
  RingHom.ker (cohenResidue_apply k p B)=maximalIdeal (Cohen k p B):=by
 rw [cohen_complete k p B q0 q1];ext c;rw [RingHom.mem_ker,← (toPerf_inj k p).eq_iff,map_zero,cohenResidue_onto,← WittVector.mem_span_p_iff_coeff_zero_eq_zero];simpa using cohen_unit k p B q0 q1 1 c
end CohenRingConstruction

end Serre
end

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H3.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre

section CohenRingMap
variable (R:Type u) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [hp:Fact p.Prime] [CharP (ResidueField R) p]
lemma witt_lift_aux {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B)
  (w:WittVector p A) (n : ℕ) :
  f (WittVector.ghostComponent n w)=WittVector.ghostComponent n (WittVector.map f w):=by
 rw [WittVector.ghostComponent_apply,WittVector.ghostComponent_apply,aeval_wittPolynomial,aeval_wittPolynomial,map_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_mul,map_pow,map_pow,map_natCast,WittVector.map_coeff]
omit [IsLocalRing R] [CharP (ResidueField R) p] in
lemma residueLift {I:Ideal R} (hpI:(p:R)∈I) :
    ∀ (j : ℕ) {x y:R},x - y∈I→x ^ (p ^ j) - y ^ (p ^ j)∈I ^ (j+1):=by
  intro j
  induction j with
  | zero =>
    intro x y hxy;simpa using hxy
  | succ j ih =>
    intro x y hxy;let u:R:=x ^ (p ^ j);let v:R:=y ^ (p ^ j);have hδ : u - v∈I ^ (j+1):=ih hxy;let δ : R:=u - v
    have hu:u=v + δ := by dsimp only [δ];ring
    have q6:x ^ (p ^ (j+1)) - y ^ (p ^ (j+1))=(v + δ) ^ p - v ^ p:=by
      rw [pow_succ,pow_mul,pow_mul];change u ^ p - v ^ p=(v + δ) ^ p - v ^ p;rw [hu]
    rw [q6,add_pow,Finset.sum_range_succ]
    have q1:v ^ p * δ ^ (p - p)*(p.choose p:R)=v ^ p:=by simp
    rw [q1,add_sub_cancel_right]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0:i=0
    · subst hi0
      simp only [pow_zero,one_mul,tsub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one];have q2 : δ ^ p∈(I ^ (j+1)) ^ p:=Ideal.pow_mem_pow hδ p;rw [← pow_mul] at q2
      have hge:j+2 ≤ (j+1)*p:=by
        have hp2:2 ≤ p:=hp.out.two_le
        calc j+2 ≤ (j+1)*2:=by omega
          _ ≤ (j+1)*p:=Nat.mul_le_mul_left (j+1) hp2
      exact pow_le_pow_right hge q2
    · have q4:p∣p.choose i:=hp.out.dvd_choose_self hi0 hi
      obtain ⟨c,hc⟩:=q4
      have q0:(p.choose i:R)∈I:=by
        rw [hc,Nat.cast_mul];exact I.mul_mem_right (c:R) hpI
      have hδ_pow : δ ^ (p - i)∈I ^ (j+1):=by
        have q3:1 ≤ p - i:=by omega
        obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' q3
        have hm1 : δ ^ (p - i) = δ ^ m * δ := by rw [hm,pow_succ]
        rw [hm1];exact (I ^ (j+1)).mul_mem_left (δ ^ m) hδ
      have q5:(p.choose i:R) * δ ^ (p - i)∈I ^ (j+2):=by
        have : I ^ (j+2)=I*I ^ (j+1):=by rw [pow_succ']
        rw [this];exact mul_mem_mul q0 hδ_pow
      have heq:v ^ i * δ ^ (p - i)*(p.choose i:R)=v ^ i*((p.choose i:R) * δ ^ (p - i)):=by ring
      rw [heq];exact (I ^ (j+2)).mul_mem_left (v ^ i) q5
noncomputable def residueLift_spec:ResidueField R→R:=fun a=>(residue_surjective a).choose
lemma mod_power_residue (a:ResidueField R) : residue R (residueLift_spec R a)=a:=(residue_surjective a).choose_spec
noncomputable def mod_power_residue_apply (n : ℕ) (hn:1 ≤ n) :
  R⧸maximalIdeal R ^ n →+* ResidueField R :=
 Ideal.Quotient.lift (maximalIdeal R ^ n) (residue R) fun r hr=>by
  rw [residue_eq_zero_iff];exact pow_le_self (by omega) hr
lemma witt_eval_lift (n : ℕ) (hn:1 ≤ n) (r:R) :
  mod_power_residue_apply R n hn (Ideal.Quotient.mk (maximalIdeal R ^ n) r)=residue R r :=
 rfl
omit [CharP (ResidueField R) p] in
lemma witt_eval_apply (q0:(p:R)∈maximalIdeal R)
  (n : ℕ) (hn:1 ≤ n) (w1 w2:WittVector p (R⧸maximalIdeal R ^ n))
  (h:∀ i ≤ n,mod_power_residue_apply R n hn (w1.coeff i)=mod_power_residue_apply R n hn (w2.coeff i)) :
  WittVector.ghostComponent n w1=WittVector.ghostComponent n w2:=by
 rw [WittVector.ghostComponent_apply,WittVector.ghostComponent_apply,aeval_wittPolynomial,aeval_wittPolynomial]
 refine Finset.sum_congr rfl fun i hi => ?_
 rw [Finset.mem_range] at hi
 by_cases hin:i=n
 ·
  rw [hin]
  have hp0:((p:R⧸maximalIdeal R ^ n) ^ n)=0:=by
   have : (p:R⧸maximalIdeal R ^ n) ^ n=Ideal.Quotient.mk (maximalIdeal R ^ n) ((p:R) ^ n):=by simp
   rw [this,Ideal.Quotient.eq_zero_iff_mem];exact Ideal.pow_mem_pow q0 n
  simp [hp0]
 ·
  have hilt:i < n:=by omega
  obtain ⟨a1,ha1⟩:=Ideal.Quotient.mk_surjective (w1.coeff i);obtain ⟨a2,ha2⟩:=Ideal.Quotient.mk_surjective (w2.coeff i)
  have q3:residue R a1=residue R a2:=by
   have h1:=h i (by omega);rw [← ha1,← ha2,witt_eval_lift,witt_eval_lift] at h1;exact h1
  have q2:a1 - a2∈maximalIdeal R:=by
   rw [← residue_eq_zero_iff,map_sub,q3,sub_self]
  have q6:=residueLift R p q0 (n - i) q2
  have q1:(p:R) ^ i*(a1 ^ (p ^ (n - i)) - a2 ^ (p ^ (n - i)))∈maximalIdeal R ^ n:=by
   have hpi:(p:R) ^ i∈maximalIdeal R ^ i:=Ideal.pow_mem_pow q0 i;have q5:=mul_mem_mul hpi q6;rw [← pow_add] at q5
   have hge:n ≤ i+(n - i+1):=by omega
   exact pow_le_pow_right hge q5
  rw [← ha1,← ha2,← sub_eq_zero]
  have q4:(p:R⧸maximalIdeal R ^ n) ^ i*(Ideal.Quotient.mk (maximalIdeal R ^ n) a1) ^ (p ^ (n - i)) -
    (p:R⧸maximalIdeal R ^ n) ^ i *
    (Ideal.Quotient.mk (maximalIdeal R ^ n) a2) ^ (p ^ (n - i)) =
    Ideal.Quotient.mk (maximalIdeal R ^ n)
     ((p:R) ^ i*(a1 ^ (p ^ (n - i)) - a2 ^ (p ^ (n - i)))):=by
   simp [map_mul,map_sub,map_pow,mul_sub]
  rw [q4,Ideal.Quotient.eq_zero_iff_mem];exact q1
noncomputable def witt_eval (n : ℕ) (z:WittVector p (ResidueField R)) :
  WittVector p (R⧸maximalIdeal R ^ n) :=
 WittVector.mk p fun i=>Ideal.Quotient.mk (maximalIdeal R ^ n) (residueLift_spec R (z.coeff i))
omit [CharP (ResidueField R) p] in
lemma witt_eval_spec (n : ℕ) (hn:1 ≤ n) (z:WittVector p (ResidueField R)) :
  WittVector.map (mod_power_residue_apply R n hn) (witt_eval R p n z)=z:=by
 ext i;simp [witt_eval,witt_eval_lift,mod_power_residue]
noncomputable def witt_eval_compat (q0:(p:R)∈maximalIdeal R) (n : ℕ) :
  WittVector p (ResidueField R) →+* R⧸maximalIdeal R ^ n :=
 if hn:1 ≤ n then
  {
   toFun:=fun z=>WittVector.ghostComponent n (witt_eval R p n z)
   map_one':=by
    have h1:WittVector.ghostComponent n (witt_eval R p n 1)=WittVector.ghostComponent n (1:WittVector p (R⧸maximalIdeal R ^ n)):=by
     refine witt_eval_apply R p q0 n hn _ _ fun i _ => ?_
     rw [← WittVector.map_coeff,← WittVector.map_coeff,witt_eval_spec,map_one]
    rw [h1,map_one]
   map_mul':=fun z1 z2=>by
    have q1:WittVector.ghostComponent n (witt_eval R p n (z1*z2))=WittVector.ghostComponent n (witt_eval R p n z1*witt_eval R p n z2):=by
     refine witt_eval_apply R p q0 n hn _ _ fun i _ => ?_
     rw [← WittVector.map_coeff,← WittVector.map_coeff,witt_eval_spec,
      map_mul,witt_eval_spec,witt_eval_spec]
    rw [q1,map_mul]
   map_zero':=by
    have h0:WittVector.ghostComponent n (witt_eval R p n 0)=WittVector.ghostComponent n (0:WittVector p (R⧸maximalIdeal R ^ n)):=by
     refine witt_eval_apply R p q0 n hn _ _ fun i _ => ?_
     rw [← WittVector.map_coeff,← WittVector.map_coeff,witt_eval_spec,map_zero]
    rw [h0,map_zero]
   map_add':=fun z1 z2=>by
    have q2:WittVector.ghostComponent n (witt_eval R p n (z1+z2))=WittVector.ghostComponent n (witt_eval R p n z1+witt_eval R p n z2):=by
     refine witt_eval_apply R p q0 n hn _ _ fun i _ => ?_
     rw [← WittVector.map_coeff,← WittVector.map_coeff,witt_eval_spec,
      map_add,witt_eval_spec,witt_eval_spec]
    rw [q2,map_add] }
 else
  have hn0:n=0:=by omega
  have : Subsingleton (R⧸maximalIdeal R ^ n):=by
   rw [hn0,pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  {
   toFun:=fun _=>0
   map_one':=Subsingleton.elim _ _
   map_mul':=fun _ _=>Subsingleton.elim _ _
   map_zero':=rfl
   map_add':=fun _ _=>Subsingleton.elim _ _ }
omit [CharP (ResidueField R) p] in
lemma witt_eval_pow (q0:(p:R)∈maximalIdeal R)
  (n : ℕ) (hn:1 ≤ n) (z:WittVector p (ResidueField R))
  (w:WittVector p (R⧸maximalIdeal R ^ n))
  (hw:WittVector.map (mod_power_residue_apply R n hn) w=z) :
  witt_eval_compat R p q0 n z=WittVector.ghostComponent n w:=by
 simp only [witt_eval_compat,dif_pos hn,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
 refine witt_eval_apply R p q0 n hn _ _ fun i _ => ?_
 rw [← WittVector.map_coeff,← WittVector.map_coeff,witt_eval_spec,hw]
omit [CharP (ResidueField R) p] in
lemma witt_eval_zero (q0:(p:R)∈maximalIdeal R) (n : ℕ)
  (a:ResidueField R) :
  witt_eval_compat R p q0 n (WittVector.teichmuller p a)=(Ideal.Quotient.mk (maximalIdeal R ^ n) (residueLift_spec R a)) ^ (p ^ n):=by
 by_cases hn:1 ≤ n
 ·
  rw [witt_eval_pow R p q0 n hn _
   (WittVector.teichmuller p (Ideal.Quotient.mk (maximalIdeal R ^ n) (residueLift_spec R a)))]
  · exact WittVector.ghostComponent_teichmuller p _ n
  · rw [WittVector.map_teichmuller,witt_eval_lift,mod_power_residue]
 ·
  have hn0:n=0:=by omega
  have : Subsingleton (R⧸maximalIdeal R ^ n):=by
   rw [hn0,pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  exact Subsingleton.elim _ _
omit [CharP (ResidueField R) p] in
lemma bImage (q2:(p:R)∈maximalIdeal R) (n : ℕ)
  (z:WittVector p (ResidueField R)) :
  Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (witt_eval_compat R p q2 (n+1) z)=witt_eval_compat R p q2 n (WittVector.frobenius z):=by
 by_cases hn:1 ≤ n
 ·
  let fac:R⧸maximalIdeal R ^ (n+1) →+* R⧸maximalIdeal R ^ n:=Ideal.Quotient.factor (pow_le_pow_right n.le_succ)
  have h1:witt_eval_compat R p q2 (n+1) z=WittVector.ghostComponent (n+1) (witt_eval R p (n+1) z):=by
   simp [witt_eval_compat]
  rw [h1,witt_lift_aux,← WittVector.ghostComponent_frobenius]
  symm
  refine witt_eval_pow R p q2 n hn _ _ ?_
  have q4:(mod_power_residue_apply R n hn).comp fac=mod_power_residue_apply R (n+1) (Nat.succ_le_succ (Nat.zero_le n)):=by
   ext r;rfl
  have q0:WittVector.map (mod_power_residue_apply R n hn)
    (WittVector.frobenius (WittVector.map fac (witt_eval R p (n+1) z))) =
    WittVector.frobenius (WittVector.map (mod_power_residue_apply R n hn) (WittVector.map fac (witt_eval R p (n+1) z))):=by
   ext i;simp only [WittVector.map_coeff,WittVector.coeff_frobenius];let u:=WittVector.map fac (witt_eval R p (n+1) z)
   have q3:∀ P:MvPolynomial ℕ ℤ,mod_power_residue_apply R n hn (MvPolynomial.aeval u.coeff P)=MvPolynomial.aeval (fun j=>mod_power_residue_apply R n hn (u.coeff j)) P:=by
    intro P
    refine MvPolynomial.induction_on (motive:=fun P =>
     mod_power_residue_apply R n hn (MvPolynomial.aeval u.coeff P) =
     MvPolynomial.aeval (fun j=>mod_power_residue_apply R n hn (u.coeff j)) P) P ?_ ?_ ?_
    · intro c;simp
    · intro P1 P2 h1 h2;simp [h1,h2]
    · intro P1 m ih;simp [ih]
   exact q3 (WittVector.frobeniusPoly p i)
  have q1:WittVector.map (mod_power_residue_apply R n hn) (WittVector.map fac (witt_eval R p (n+1) z))=WittVector.map (mod_power_residue_apply R (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (witt_eval R p (n+1) z):=by
   ext i;simp only [WittVector.map_coeff];simpa only [RingHom.comp_apply] using RingHom.congr_fun q4 ((witt_eval R p (n+1) z).coeff i)
  change WittVector.map (mod_power_residue_apply R n hn)
    (WittVector.frobenius (WittVector.map fac (witt_eval R p (n+1) z)))=WittVector.frobenius z
  rw [q0,q1,witt_eval_spec]
 ·
  have hn0:n=0:=by omega
  have : Subsingleton (R⧸maximalIdeal R ^ n):=by
   rw [hn0,pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  exact Subsingleton.elim _ _
omit [CharP (ResidueField R) p] in
lemma bImage_zero (q4:(p:R)∈maximalIdeal R) (n : ℕ)
  (z:WittVector p (ResidueField R)) (y:R)
  (hy:Ideal.Quotient.mk (maximalIdeal R ^ n) y=witt_eval_compat R p q4 n z) :
  Ideal.Quotient.mk (maximalIdeal R ^ (n+1)) ((p:R)*y)=witt_eval_compat R p q4 (n+1) (WittVector.verschiebung z):=by
 by_cases hn:1 ≤ n
 ·
  let w:WittVector p (R⧸maximalIdeal R ^ (n+1)):=witt_eval R p (n+1) z
  have hV:witt_eval_compat R p q4 (n+1) (WittVector.verschiebung z)=WittVector.ghostComponent (n+1) (WittVector.verschiebung w):=by
   refine witt_eval_pow R p q4 (n+1) (Nat.succ_le_succ (Nat.zero_le n)) _ _ ?_
   rw [WittVector.map_verschiebung,witt_eval_spec]
  rw [hV,WittVector.ghostComponent_verschiebung];obtain ⟨y0,hy0⟩:=Ideal.Quotient.mk_surjective (WittVector.ghostComponent n w)
  have q2:Ideal.Quotient.mk (maximalIdeal R ^ n) y0=witt_eval_compat R p q4 n z:=by
   let fac:R⧸maximalIdeal R ^ (n+1) →+* R⧸maximalIdeal R ^ n:=Ideal.Quotient.factor (pow_le_pow_right n.le_succ);have q6:fac (Ideal.Quotient.mk (maximalIdeal R ^ (n+1)) y0)=Ideal.Quotient.mk (maximalIdeal R ^ n) y0:=rfl;rw [← q6,hy0,witt_lift_aux]
   symm
   refine witt_eval_pow R p q4 n hn z (WittVector.map fac w) ?_
   have q5:(mod_power_residue_apply R n hn).comp fac=mod_power_residue_apply R (n+1) (Nat.succ_le_succ (Nat.zero_le n)):=by
    ext r;rfl
   have q0:WittVector.map (mod_power_residue_apply R n hn) (WittVector.map fac w)=WittVector.map (mod_power_residue_apply R (n+1) (Nat.succ_le_succ (Nat.zero_le n))) w:=by
    ext i;simp only [WittVector.map_coeff];simpa only [RingHom.comp_apply] using RingHom.congr_fun q5 (w.coeff i)
   rw [q0,witt_eval_spec]
  have q1:y - y0∈maximalIdeal R ^ n:=by
   rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy,q2,sub_self]
  have q3:(p:R)*(y - y0)∈maximalIdeal R ^ (n+1):=by
   rw [pow_succ'];exact mul_mem_mul q4 q1
  rw [← hy0,← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ (n+1))) p,← map_mul,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem];simpa [mul_sub] using q3
 ·
  have hn0:n=0:=by omega
  subst hn0
  have h1:Ideal.Quotient.mk (maximalIdeal R ^ 1) ((p:R)*y)=0:=by
   rw [pow_one,Ideal.Quotient.eq_zero_iff_mem];exact (maximalIdeal R).mul_mem_right y q4
  have h2:witt_eval_compat R p q4 1 (WittVector.verschiebung z)=0:=by
   have hV:witt_eval_compat R p q4 1 (WittVector.verschiebung z)=WittVector.ghostComponent 1 (WittVector.verschiebung (witt_eval R p 1 z)):=by
    refine witt_eval_pow R p q4 1 le_rfl _ _ ?_
    rw [WittVector.map_verschiebung,witt_eval_spec]
   rw [hV,WittVector.ghostComponent_verschiebung]
   have hp0:(p:R⧸maximalIdeal R ^ 1)=0:=by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ 1)) p,Ideal.Quotient.eq_zero_iff_mem,pow_one];exact q4
   rw [hp0,zero_mul]
  rw [h1,h2]
noncomputable def bImage_add (B:Set (ResidueField R)) (n : ℕ) (e:B →₀ ℕ) :
  R⧸maximalIdeal R ^ n :=
 e.prod fun b m=>(Ideal.Quotient.mk (maximalIdeal R ^ n) (residueLift_spec R b.1)) ^ m
lemma bImage_pow (B:Set (ResidueField R)) (n : ℕ) : bImage_add R B n 0=1:=by
 simp [bImage_add]
lemma cohen_eval_aux (B:Set (ResidueField R)) (n : ℕ) (e1 e2:B →₀ ℕ) :
  bImage_add R B n (e1+e2)=bImage_add R B n e1*bImage_add R B n e2:=by
 simp only [bImage_add]
 exact Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)
omit [CharP (ResidueField R) p] in
lemma cohen_eval_independent (q0:(p:R)∈maximalIdeal R) (B:Set (ResidueField R))
  (n : ℕ) (q:B →₀ ℕ) :
  bImage_add R B n ((p ^ n)•q)=witt_eval_compat R p q0 n (q.prod fun b m=>WittVector.teichmuller p (b:ResidueField R) ^ m):=by
 classical
 have h1:bImage_add R B n ((p ^ n)•q)=(bImage_add R B n q) ^ (p ^ n):=by
  simp only [bImage_add,Finsupp.prod]
  have q1:((p ^ n)•q).support=q.support:=by
   ext b;simp only [Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul,ne_eq,mul_eq_zero,pow_ne_zero n hp.out.ne_zero,false_or]
  rw [q1,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Finsupp.smul_apply,smul_eq_mul];rw [mul_comm,pow_mul]
 rw [h1];simp only [bImage_add,Finsupp.prod,map_prod,map_pow,← Finset.prod_pow]
 refine Finset.prod_congr rfl fun b _ => ?_
 rw [witt_eval_zero,← pow_mul,mul_comm,pow_mul]
lemma cohen_expansion (q11:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q8:PIndependent (ResidueField R) p B)
  (q10:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x) :
  ∀ (n : ℕ) (f:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R)),
   f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) ∈
    span {(p:KWitt (ResidueField R) p) ^ n} →
   f.sum (fun e z=>witt_eval_compat R p q11 n z*bImage_add R B n e.1)=0:=by
 classical
 intro n
 induction n with
 | zero =>
  intro f _
  have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
   rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  exact Subsingleton.elim _ _
 | succ n ih =>
  intro f hf;let k:=ResidueField R
  have hfp:f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1) ∈
    span {(p:KWitt k p)}:=by
   have hle:span {(p:KWitt k p) ^ (n+1)} ≤ span {(p:KWitt k p)}:=by
    rw [Ideal.span_singleton_le_span_singleton];exact dvd_pow_self _ (Nat.succ_ne_zero n)
   exact hle hf
  have hx0:(f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1)).coeff 0=0:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp hfp
  let f0:PExponents k p B (n+1) →₀ k:=f.mapRange (fun z=>z.coeff 0) (WittVector.zero_coeff p k 0)
  have q6:f0.sum (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e)=0:=by
   apply toPerf_inj k p;rw [map_zero,← hx0]
   change toPerf k p (f0.sum (fun e c=>c ^ (p ^ (n+1))*pMonomial k p e))=WittVector.constantCoeff (f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1))
   rw [Finsupp.sum_mapRange_index (fun _=>by simp [zero_pow (pow_ne_zero (n+1) hp.out.ne_zero)])]
   rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun e _ => ?_
   rw [map_mul,map_mul];congr 1
   · exact (wittInto_coeff k p (n+1) (f e) 0).symm
   · exact (bMonomial_const k p B e.1).symm
  have q2:f0=0:=(pBasis_higher k p q8 q10 (n+1)).1 f0 q6
  have q5:∀ e:PExponents k p B (n+1),(f e).coeff 0=0:=fun e=>by
   have:=congrArg (fun g:PExponents k p B (n+1) →₀ k=>g e) q2
   simpa [f0] using this
  have q9:∀ e:PExponents k p B (n+1),f e=WittVector.verschiebung ((f e).shift 1):=fun e=>by
   have h1:=WittVector.eq_iterate_verschiebung (x:=f e) (n:=1) (fun i hi=>by
    have : i=0:=by omega
    subst this
    exact q5 e)
   simpa using h1
  let x':KWitt k p:=f.sum (fun e z=>wittInto k p n (z.shift 1)*bMonomial k p B e.1)
  have q15:f.sum (fun e z=>wittInto k p (n+1) z*bMonomial k p B e.1)=(p:KWitt k p)*x':=by
   dsimp only [x'];rw [Finsupp.sum,Finsupp.sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun e _ => ?_
   conv_lhs=>rw [q9 e,wittInto_image]
   ring
  have q7:x'∈span {(p:KWitt k p) ^ n}:=by
   rw [q15] at hf;obtain ⟨w,hw⟩:=mem_span_singleton.mp hf;rw [mem_span_singleton]
   refine ⟨w,?_⟩
   have q13:(x' - (p:KWitt k p) ^ n*w)*(p:KWitt k p)=0:=by
    rw [pow_succ'] at hw
    linear_combination hw
   exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ q13)
  let qOf:PExponents k p B (n+1)→(B →₀ ℕ):=fun e=>e.1.mapRange (· / p ^ n) (Nat.zero_div _)
  let rOf:PExponents k p B (n+1)→PExponents k p B n:=fun e =>
   ⟨e.1.mapRange (· % p ^ n) (Nat.zero_mod _),fun b=>by
    simp only [Finsupp.mapRange_apply]
    exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
  have q1:∀ e:PExponents k p B (n+1),e.1=(p ^ n)•qOf e+(rOf e).1:=fun e=>by
   ext b;simp only [qOf,rOf,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];exact (Nat.div_add_mod (e.1 b) (p ^ n)).symm
  let qW:PExponents k p B (n+1)→WittVector p k:=fun e =>
   (qOf e).prod fun b m=>WittVector.teichmuller p (b:k) ^ m
  let g:PExponents k p B n →₀ WittVector p k:=f.sum fun e z=>Finsupp.single (rOf e) (z.shift 1*qW e)
  have q18:g.sum (fun r z=>wittInto k p n z*bMonomial k p B r.1)=x':=by
   dsimp only [g,x']
   rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
   refine Finsupp.sum_congr fun e _ => ?_
   rw [Finsupp.sum_single_index (by simp),map_mul,mul_assoc];congr 1;rw [q1 e,bMonomial_add,bMonomial_extract]
  have q17:g.sum (fun r z=>witt_eval_compat R p q11 n z*bImage_add R B n r.1)=f.sum (fun e z=>witt_eval_compat R p q11 n (z.shift 1)*bImage_add R B n e.1):=by
   dsimp only [g]
   rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
   refine Finsupp.sum_congr fun e _ => ?_
   rw [Finsupp.sum_single_index (by simp),map_mul,mul_assoc];congr 1;rw [q1 e,cohen_eval_aux,cohen_eval_independent]
  have hIH:f.sum (fun e z=>witt_eval_compat R p q11 n (z.shift 1)*bImage_add R B n e.1)=0:=by
   rw [← q17];exact ih g (q18.symm▸q7)
  have q14:∀ e:PExponents k p B (n+1),∃ y:R,Ideal.Quotient.mk (maximalIdeal R ^ n) y=witt_eval_compat R p q11 n ((f e).shift 1):=fun e=>Ideal.Quotient.mk_surjective _
  let y:PExponents k p B (n+1)→R:=fun e=>(q14 e).choose
  have hy:∀ e,Ideal.Quotient.mk (maximalIdeal R ^ n) (y e)=witt_eval_compat R p q11 n ((f e).shift 1):=fun e=>(q14 e).choose_spec
  let q16:(B →₀ ℕ)→R:=fun e=>e.prod fun b m=>residueLift_spec R b.1 ^ m
  have q4:∀ m (e:B →₀ ℕ),Ideal.Quotient.mk (maximalIdeal R ^ m) (q16 e)=bImage_add R B m e:=fun m e=>by
   simp only [q16,bImage_add,Finsupp.prod,map_prod,map_pow]
  have q3 : ∑ e∈f.support,y e*q16 e.1∈maximalIdeal R ^ n:=by
   rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
   have heq : ∑ e∈f.support,Ideal.Quotient.mk (maximalIdeal R ^ n) (y e*q16 e.1)=f.sum (fun e z=>witt_eval_compat R p q11 n (z.shift 1)*bImage_add R B n e.1):=by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul,hy e,q4]
   rw [heq,hIH]
  have q0:(p:R) * ∑ e∈f.support,y e*q16 e.1∈maximalIdeal R ^ (n+1):=by
   rw [pow_succ'];exact mul_mem_mul q11 q3
  have q12:Ideal.Quotient.mk (maximalIdeal R ^ (n+1)) ((p:R) * ∑ e∈f.support,y e*q16 e.1)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr q0;rw [Finset.mul_sum,map_sum] at q12;rw [← q12,Finsupp.sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc,map_mul,q4,q9 e,bImage_zero R p q11 n ((f e).shift 1) (y e) (hy e)]
lemma cohenMapMod (q2:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q0:PIndependent (ResidueField R) p B)
  (q1:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x)
  (n : ℕ) (f1 f2:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R))
  (q6:f1.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) -
   f2.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) ∈
   span {(p:KWitt (ResidueField R) p) ^ n}) :
  f1.sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1)=f2.sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1):=by
 classical
 have q4:(f1 - f2).sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)=f1.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) -
   f2.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1):=by
  rw [sub_eq_add_neg,Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
  have q7:(-f2).sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)+f2.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)=0:=by
   rw [← Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
   simp
  rw [eq_neg_of_add_eq_zero_left q7,sub_eq_add_neg]
 have q5:(f1 - f2).sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1)=f1.sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1) -
   f2.sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1):=by
  rw [sub_eq_add_neg,Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
  have q7:(-f2).sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1)+f2.sum (fun e z=>witt_eval_compat R p q2 n z*bImage_add R B n e.1)=0:=by
   rw [← Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
   simp
  rw [eq_neg_of_add_eq_zero_left q7,sub_eq_add_neg]
 have q3:=cohen_expansion R p q2 B q0 q1 n (f1 - f2) (q4.symm▸q6);rw [q5,sub_eq_zero] at q3;exact q3
lemma cohenMapMod_apply (B:Set (ResidueField R)) (n : ℕ) (hn:1 ≤ n)
  (c:Cohen (ResidueField R) p B) :
  ∃ f:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R),
   (c:KWitt (ResidueField R) p) -
    f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) ∈
    span {(p:KWitt (ResidueField R) p) ^ n}:=by
 obtain ⟨s,hs,hcs⟩:=(coeff_cohen (ResidueField R) p B _).mp c.2 n hn;obtain ⟨f,rfl⟩:=(mem_cohenStage (ResidueField R) p B n s).mp hs;exact ⟨f,hcs⟩
noncomputable def cohenMapMod_compat (q6:(p:R)∈maximalIdeal R)
    (B:Set (ResidueField R)) (q2:PIndependent (ResidueField R) p B)
    (q5:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x)
    (n : ℕ) : Cohen (ResidueField R) p B →+* R⧸maximalIdeal R ^ n :=
  if hn:1 ≤ n then
    let q0:(PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R))→R⧸maximalIdeal R ^ n:=fun f=>f.sum (fun e z=>witt_eval_compat R p q6 n z*bImage_add R B n e.1)
    let q7:(PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R))→KWitt (ResidueField R) p:=fun f=>f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)
    let toF:Cohen (ResidueField R) p B→R⧸maximalIdeal R ^ n:=fun c=>q0 (cohenMapMod_apply R p B n hn c).choose
    have q9:∀ (c:Cohen (ResidueField R) p B)
        (f:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R)),
        (c:KWitt (ResidueField R) p) - q7 f∈span {(p:KWitt (ResidueField R) p) ^ n} →
        toF c=q0 f:=fun c f hf=>by
      refine cohenMapMod R p q6 B q2 q5 n _ f ?_
      have hch:=(cohenMapMod_apply R p B n hn c).choose_spec
      have : q7 (cohenMapMod_apply R p B n hn c).choose - q7 f=((c:KWitt (ResidueField R) p) - q7 f) -
          ((c:KWitt (ResidueField R) p) - q7 (cohenMapMod_apply R p B n hn c).choose):=by ring
      rw [this];exact Ideal.sub_mem _ hf hch
    { toFun:=toF
      map_one':=by
        let e0:PExponents (ResidueField R) p B n:=⟨0,fun _=>pow_pos hp.out.pos n⟩
        have h1:toF 1=q0 (Finsupp.single e0 1):=by
          refine q9 1 (Finsupp.single e0 1) ?_
          dsimp only [q7];rw [Finsupp.sum_single_index (by simp),map_one,one_mul,bMonomial_zero];simp
        rw [h1];dsimp only [q0];rw [Finsupp.sum_single_index (by simp),map_one,one_mul,bImage_pow]
      map_zero':=by
        have h0:toF 0=q0 0:=by
          refine q9 0 0 ?_
          simp [q7]
        rw [h0];simp [q0]
      map_add':=fun c1 c2=>by
        classical
        let f1:=(cohenMapMod_apply R p B n hn c1).choose;let f2:=(cohenMapMod_apply R p B n hn c2).choose;have hf1:=(cohenMapMod_apply R p B n hn c1).choose_spec;have hf2:=(cohenMapMod_apply R p B n hn c2).choose_spec
        have q11:toF (c1+c2)=q0 (f1+f2):=by
          refine q9 (c1+c2) (f1+f2) ?_
          have hW:q7 (f1+f2)=q7 f1+q7 f2:=Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])
          rw [hW]
          have : ((c1+c2:Cohen (ResidueField R) p B) : KWitt (ResidueField R) p) -
              (q7 f1+q7 f2)=((c1:KWitt (ResidueField R) p) - q7 f1) +
              ((c2:KWitt (ResidueField R) p) - q7 f2):=by
            push_cast;ring
          rw [this];exact Ideal.add_mem _ hf1 hf2
        rw [q11]
        exact Finsupp.sum_add_index' (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])
      map_mul':=fun c1 c2=>by
        classical
        let f1:=(cohenMapMod_apply R p B n hn c1).choose;let f2:=(cohenMapMod_apply R p B n hn c2).choose;have hf1:=(cohenMapMod_apply R p B n hn c1).choose_spec;have hf2:=(cohenMapMod_apply R p B n hn c2).choose_spec
        let qOf:PExponents (ResidueField R) p B n→PExponents (ResidueField R) p B n→(B →₀ ℕ):=fun e1 e2=>(e1.1+e2.1).mapRange (· / p ^ n) (Nat.zero_div _)
        let rOf:PExponents (ResidueField R) p B n→PExponents (ResidueField R) p B n→PExponents (ResidueField R) p B n :=
          fun e1 e2=>⟨(e1.1+e2.1).mapRange (· % p ^ n) (Nat.zero_mod _),fun b=>by
            simp only [Finsupp.mapRange_apply]
            exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
        have q4:∀ e1 e2,e1.1+e2.1=(p ^ n)•qOf e1 e2+(rOf e1 e2).1:=fun e1 e2=>by
          ext b;simp only [qOf,rOf,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];exact (Nat.div_add_mod (e1.1 b+e2.1 b) (p ^ n)).symm
        let qW:PExponents (ResidueField R) p B n→PExponents (ResidueField R) p B n→WittVector p (ResidueField R):=fun e1 e2=>(qOf e1 e2).prod fun b m=>WittVector.teichmuller p (b:ResidueField R) ^ m
        let q8:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R):=f1.sum fun e1 z1=>f2.sum fun e2 z2=>Finsupp.single (rOf e1 e2) (z1*z2*qW e1 e2)
        have q3:q7 q8=q7 f1*q7 f2:=by
          dsimp only [q7,q8]
          rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
          rw [Finsupp.sum,Finsupp.sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
          rw [Finsupp.sum]
          conv_rhs=>rw [Finsupp.sum,Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          have ht:bMonomial (ResidueField R) p B e1.1*bMonomial (ResidueField R) p B e2.1=wittInto (ResidueField R) p n (qW e1 e2)*bMonomial (ResidueField R) p B (rOf e1 e2).1:=by
            rw [← bMonomial_add,q4 e1 e2,bMonomial_add,bMonomial_extract]
          calc wittInto (ResidueField R) p n (f1 e1*f2 e2*qW e1 e2)*bMonomial (ResidueField R) p B (rOf e1 e2).1
              = wittInto (ResidueField R) p n (f1 e1)*wittInto (ResidueField R) p n (f2 e2) *
                (wittInto (ResidueField R) p n (qW e1 e2)*bMonomial (ResidueField R) p B (rOf e1 e2).1):=by
                  simp only [map_mul];ring
            _=wittInto (ResidueField R) p n (f1 e1)*wittInto (ResidueField R) p n (f2 e2)*(bMonomial (ResidueField R) p B e1.1*bMonomial (ResidueField R) p B e2.1):=by rw [ht]
            _=(wittInto (ResidueField R) p n (f1 e1)*bMonomial (ResidueField R) p B e1.1)*(wittInto (ResidueField R) p n (f2 e2)*bMonomial (ResidueField R) p B e2.1):=by ring
        have q1:q0 q8=q0 f1*q0 f2:=by
          dsimp only [q0,q8]
          rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
          rw [Finsupp.sum,Finsupp.sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
          rw [Finsupp.sum]
          conv_rhs=>rw [Finsupp.sum,Finset.mul_sum]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          have hr:bImage_add R B n e1.1*bImage_add R B n e2.1=witt_eval_compat R p q6 n (qW e1 e2)*bImage_add R B n (rOf e1 e2).1:=by
            rw [← cohen_eval_aux,q4 e1 e2,cohen_eval_aux,cohen_eval_independent]
          calc witt_eval_compat R p q6 n (f1 e1*f2 e2*qW e1 e2)*bImage_add R B n (rOf e1 e2).1
              = witt_eval_compat R p q6 n (f1 e1)*witt_eval_compat R p q6 n (f2 e2) *
                (witt_eval_compat R p q6 n (qW e1 e2)*bImage_add R B n (rOf e1 e2).1):=by
                  simp only [map_mul];ring
            _=witt_eval_compat R p q6 n (f1 e1)*witt_eval_compat R p q6 n (f2 e2)*(bImage_add R B n e1.1*bImage_add R B n e2.1):=by rw [hr]
            _=(witt_eval_compat R p q6 n (f1 e1)*bImage_add R B n e1.1)*(witt_eval_compat R p q6 n (f2 e2)*bImage_add R B n e2.1):=by ring
        have q10:toF (c1*c2)=q0 q8:=by
          refine q9 (c1*c2) q8 ?_
          rw [q3]
          have : ((c1*c2:Cohen (ResidueField R) p B) : KWitt (ResidueField R) p) -
              q7 f1*q7 f2 =
              ((c1:KWitt (ResidueField R) p) - q7 f1)*(c2:KWitt (ResidueField R) p) +
              q7 f1*((c2:KWitt (ResidueField R) p) - q7 f2):=by
            push_cast;ring
          rw [this];exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf1) (Ideal.mul_mem_left _ _ hf2)
        rw [q10,q1] }
  else
    have hn0:n=0:=by omega
    have : Subsingleton (R⧸maximalIdeal R ^ n):=by
      rw [hn0,pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    { toFun:=fun _=>0
      map_one':=Subsingleton.elim _ _
      map_mul':=fun _ _=>Subsingleton.elim _ _
      map_zero':=rfl
      map_add':=fun _ _=>Subsingleton.elim _ _ }
lemma cohenMapMod_residue (q1:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q0:PIndependent (ResidueField R) p B)
  (q2:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x)
  (n : ℕ) (hn:1 ≤ n) (c:Cohen (ResidueField R) p B)
  (f:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R))
  (hf:(c:KWitt (ResidueField R) p) -
   f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) ∈
   span {(p:KWitt (ResidueField R) p) ^ n}) :
  cohenMapMod_compat R p q1 B q0 q2 n c=f.sum (fun e z=>witt_eval_compat R p q1 n z*bImage_add R B n e.1):=by
 simp only [cohenMapMod_compat,dif_pos hn,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
 refine cohenMapMod R p q1 B q0 q2 n _ f ?_
 have hch:=(cohenMapMod_apply R p B n hn c).choose_spec
 have q3:(cohenMapMod_apply R p B n hn c).choose.sum
    (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) -
   f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1) =
   ((c:KWitt (ResidueField R) p) -
    f.sum (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)) -
   ((c:KWitt (ResidueField R) p) -
    (cohenMapMod_apply R p B n hn c).choose.sum
     (fun e z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B e.1)):=by ring
 rw [q3];exact Ideal.sub_mem _ hf hch
lemma exists_cohen_map (q3:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q0:PIndependent (ResidueField R) p B)
  (q1:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x)
  (n : ℕ) (c:Cohen (ResidueField R) p B) :
  Ideal.Quotient.factor (pow_le_pow_right n.le_succ)
    (cohenMapMod_compat R p q3 B q0 q1 (n+1) c) =
   cohenMapMod_compat R p q3 B q0 q1 n c:=by
 classical
 by_cases hn:1 ≤ n
 ·
  obtain ⟨f,hf⟩:=cohenMapMod_apply R p B (n+1) (by omega) c;have h1:=cohenMapMod_residue R p q3 B q0 q1 (n+1) (by omega) c f hf
  let qOf:PExponents (ResidueField R) p B (n+1)→(B →₀ ℕ):=fun e=>e.1.mapRange (· / p ^ n) (Nat.zero_div _)
  let rOf:PExponents (ResidueField R) p B (n+1)→PExponents (ResidueField R) p B n:=fun e =>
   ⟨e.1.mapRange (· % p ^ n) (Nat.zero_mod _),fun b=>by
    simp only [Finsupp.mapRange_apply]
    exact Nat.mod_lt _ (pow_pos hp.out.pos n)⟩
  have q2:∀ e:PExponents (ResidueField R) p B (n+1),e.1=(p ^ n)•qOf e+(rOf e).1:=fun e=>by
   ext b;simp only [qOf,rOf,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul];exact (Nat.div_add_mod (e.1 b) (p ^ n)).symm
  let qW:PExponents (ResidueField R) p B (n+1)→WittVector p (ResidueField R):=fun e =>
   (qOf e).prod fun b m=>WittVector.teichmuller p (b:ResidueField R) ^ m
  let g:PExponents (ResidueField R) p B n →₀ WittVector p (ResidueField R):=f.sum fun e z=>Finsupp.single (rOf e) (WittVector.frobenius z*qW e)
  have q5:g.sum (fun r z=>wittInto (ResidueField R) p n z*bMonomial (ResidueField R) p B r.1)=f.sum (fun e z=>wittInto (ResidueField R) p (n+1) z*bMonomial (ResidueField R) p B e.1):=by
   dsimp only [g]
   rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
   refine Finsupp.sum_congr fun e _ => ?_
   rw [Finsupp.sum_single_index (by simp),map_mul,mul_assoc,← wittInto_const];congr 1;rw [q2 e,bMonomial_add,bMonomial_extract]
  have hle:span {(p:KWitt (ResidueField R) p) ^ (n+1)} ≤ span {(p:KWitt (ResidueField R) p) ^ n}:=by
   rw [Ideal.span_singleton_le_span_singleton];exact pow_dvd_pow _ n.le_succ
  have h2:=cohenMapMod_residue R p q3 B q0 q1 n hn c g (q5.symm▸hle hf);rw [h1,h2];dsimp only [g]
  rw [Finsupp.sum_sum_index (fun _=>by simp) (fun _ _ _=>by rw [map_add,add_mul])]
  rw [Finsupp.sum,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.sum_single_index (by simp),map_mul,bImage,map_mul,mul_assoc];congr 1
  have q4:Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (bImage_add R B (n+1) e.1)=bImage_add R B n e.1:=by
   simp only [bImage_add,Finsupp.prod,map_prod,map_pow];rfl
  rw [q4,q2 e,cohen_eval_aux,cohen_eval_independent]
 ·
  have hn0:n=0:=by omega
  have : Subsingleton (R⧸maximalIdeal R ^ n):=by
   rw [hn0,pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  exact Subsingleton.elim _ _
lemma onto_of_residue_and_generators (q2:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q0:PIndependent (ResidueField R) p B)
  (q1:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x)
  (c:Cohen (ResidueField R) p B) :
  mod_power_residue_apply R 1 le_rfl (cohenMapMod_compat R p q2 B q0 q1 1 c)=cohenResidue_apply (ResidueField R) p B c:=by
 obtain ⟨f,hf⟩:=cohenMapMod_apply R p B 1 le_rfl c;rw [cohenMapMod_residue R p q2 B q0 q1 1 le_rfl c f hf];apply toPerf_inj (ResidueField R) p;rw [cohenResidue_onto];have q3:=(WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (by simpa using hf);rw [← WittVector.constantCoeff_apply,map_sub,sub_eq_zero] at q3;simp only [WittVector.constantCoeff_apply] at q3;rw [q3]
 change toPerf (ResidueField R) p (mod_power_residue_apply R 1 le_rfl _)=WittVector.constantCoeff (f.sum (fun e z=>wittInto (ResidueField R) p 1 z*bMonomial (ResidueField R) p B e.1))
 rw [Finsupp.sum,Finsupp.sum,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun e _ => ?_
 rw [map_mul,map_mul,map_mul];congr 1
 ·
  have q4:mod_power_residue_apply R 1 le_rfl (witt_eval_compat R p q2 1 (f e))=((f e).coeff 0) ^ p:=by
   have h1:witt_eval_compat R p q2 1 (f e)=WittVector.ghostComponent 1 (witt_eval R p 1 (f e)):=by
    simp [witt_eval_compat]
   rw [h1,WittVector.ghostComponent_apply,aeval_wittPolynomial];simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,tsub_zero,pow_one,tsub_self];rw [map_add,map_mul,map_pow,map_natCast];have hp0:(p:ResidueField R)=0:=CharP.cast_eq_zero (ResidueField R) p;rw [hp0,zero_mul,add_zero];simp [witt_eval,witt_eval_lift,mod_power_residue]
  rw [q4,WittVector.constantCoeff_apply,wittInto_coeff,pow_one]
 ·
  have hr1:mod_power_residue_apply R 1 le_rfl (bImage_add R B 1 e.1)=pMonomial (ResidueField R) p e:=by
   simp only [bImage_add,pMonomial,Finsupp.prod,map_prod,map_pow]
   refine Finset.prod_congr rfl fun b _ => ?_
   rw [witt_eval_lift,mod_power_residue]
  rw [hr1,WittVector.constantCoeff_apply,bMonomial_const];rfl
lemma z220 [IsAdicComplete (maximalIdeal R) R]
  (q6:(p:R)∈maximalIdeal R)
  (B:Set (ResidueField R)) (q4:PIndependent (ResidueField R) p B)
  (q5:∀ x:ResidueField R,∃ f:PExponents (ResidueField R) p B 1 →₀ ResidueField R,f.sum (fun e c=>c ^ p*pMonomial (ResidueField R) p e)=x) :
  ∃ phi:Cohen (ResidueField R) p B →+* R,∀ c,residue R (phi c)=cohenResidue_apply (ResidueField R) p B c:=by
 let q3:Cohen (ResidueField R) p B → ℕ → R:=fun c n=>(Ideal.Quotient.mk_surjective (cohenMapMod_compat R p q6 B q4 q5 n c)).choose
 have q1:∀ c n,Ideal.Quotient.mk (maximalIdeal R ^ n) (q3 c n)=cohenMapMod_compat R p q6 B q4 q5 n c:=fun c n=>(Ideal.Quotient.mk_surjective (cohenMapMod_compat R p q6 B q4 q5 n c)).choose_spec
 have q2:∀ c {m n : ℕ},m ≤ n→q3 c m ≡ q3 c n [SMOD (maximalIdeal R ^ m•(⊤ : Submodule R R))]:=by
  intro c m n hmn;rw [SModEq.sub_mem,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,q1 c m]
  have q8:∀ {a b : ℕ} (hab:a ≤ b),
    Ideal.Quotient.factor (pow_le_pow_right hab)
     (cohenMapMod_compat R p q6 B q4 q5 b c) =
    cohenMapMod_compat R p q6 B q4 q5 a c:=by
   intro a b hab
   induction b,hab using Nat.le_induction with
   | base=>simp
   | succ b hab ih =>
    rw [← Ideal.Quotient.factor_comp_apply (pow_le_pow_right b.le_succ)
     (pow_le_pow_right hab),exists_cohen_map,ih]
  rw [← q8 hmn,← q1 c n];rfl
 let toF:Cohen (ResidueField R) p B→R:=fun c=>(IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q3 c) (q2 c)).choose
 have q0:∀ c n,Ideal.Quotient.mk (maximalIdeal R ^ n) (toF c)=cohenMapMod_compat R p q6 B q4 q5 n c:=by
  intro c n;have hL:=(IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q3 c) (q2 c)).choose_spec n;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hL;have q7:Ideal.Quotient.mk (maximalIdeal R ^ n) (q3 c n - toF c)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hL;rw [map_sub,sub_eq_zero,q1 c n] at q7;exact q7.symm
 let phi:Cohen (ResidueField R) p B →+* R :=
  {
   toFun:=toF
   map_one':=by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 1 - 1) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,q0,map_one,map_one,sub_self]
   map_zero':=by
    refine IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 0) fun n => ?_
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,q0,map_zero]
   map_add':=fun x y=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF (x+y) - (toF x+toF y)) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_add,q0,q0,q0,map_add,sub_self]
   map_mul':=fun x y=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF (x*y) - toF x*toF y) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,q0,q0,q0,map_mul,sub_self] }
 refine ⟨phi,fun c => ?_⟩
 rw [← witt_eval_lift R 1 le_rfl];change mod_power_residue_apply R 1 le_rfl (Ideal.Quotient.mk (maximalIdeal R ^ 1) (toF c))=_;rw [q0 c 1];exact onto_of_residue_and_generators R p q6 B q4 q5 c
end CohenRingMap
lemma z221 {S R:Type*} [CommRing S] [IsLocalRing S]
  [IsAdicComplete (maximalIdeal S) S]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (f:S →+* R) (q11:∀ u∈maximalIdeal S,f u∈maximalIdeal R)
  (q10:Surjective ((residue R).comp f))
  {d : ℕ} (xs:Fin d→R) (q1:maximalIdeal R=span (Set.range xs))
  (q7:∀ i:Fin d,∃ s∈maximalIdeal S,f s=xs i) :
  Surjective f:=by
 have q6:∀ k (u:S),u∈maximalIdeal S ^ k→f u∈maximalIdeal R ^ k:=by
  intro k u hu
  have hle:(maximalIdeal S).map f ≤ maximalIdeal R:=by
   rw [map_le_iff_le_comap];exact q11
  have q15:=pow_mono hle k;rw [← Ideal.map_pow] at q15;exact q15 (mem_map_of_mem f hu)
 have q5:∀ k : ℕ,∀ y∈maximalIdeal R ^ k,∃ s∈maximalIdeal S ^ k,y - f s∈maximalIdeal R ^ (k+1):=by
  intro k
  induction k with
  | zero =>
   intro y _;obtain ⟨s,hs⟩:=q10 (residue R y)
   refine ⟨s,by simp,?_⟩
   rw [pow_one,← residue_eq_zero_iff,map_sub];change residue R y - ((residue R).comp f) s=0;rw [hs,sub_self]
  | succ k ih =>
   intro y hy;rw [pow_succ] at hy
   refine Submodule.mul_induction_on hy ?_ ?_
   ·
    intro a ha b hb;rw [q1,Submodule.mem_span_range_iff_exists_fun] at hb;obtain ⟨r,hr⟩:=hb
    have q13:∀ i:Fin d,∃ s∈maximalIdeal S ^ k,a*r i - f s∈maximalIdeal R ^ (k+1):=fun i =>
     ih (a*r i) ((maximalIdeal R ^ k).mul_mem_right (r i) ha)
    let s:Fin d→S:=fun i=>(q13 i).choose
    have q8:∀ i,s i∈maximalIdeal S ^ k:=fun i=>(q13 i).choose_spec.1
    have q2:∀ i,a*r i - f (s i)∈maximalIdeal R ^ (k+1):=fun i=>(q13 i).choose_spec.2
    let t:Fin d→S:=fun i=>(q7 i).choose
    have q9:∀ i,t i∈maximalIdeal S:=fun i=>(q7 i).choose_spec.1
    have q12:∀ i,f (t i)=xs i:=fun i=>(q7 i).choose_spec.2
    refine ⟨∑ i:Fin d,s i*t i,?_,?_⟩
    ·
     refine Ideal.sum_mem _ fun i _ => ?_
     rw [pow_succ];exact mul_mem_mul (q8 i) (q9 i)
    ·
     have hab:a*b = ∑ i:Fin d,(a*r i)*xs i:=by
      rw [← hr,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_eq_mul,mul_assoc]
     rw [hab,map_sum,← Finset.sum_sub_distrib]
     refine Ideal.sum_mem _ fun i _ => ?_
     rw [map_mul,q12 i,← sub_mul,pow_succ];have q4:xs i∈maximalIdeal R:=q1▸subset_span ⟨i,rfl⟩;exact mul_mem_mul (q2 i) q4
   ·
    intro a b ⟨sa,hsa_mem,hsa_diff⟩ ⟨sb,hsb_mem,hsb_diff⟩
    refine ⟨sa+sb,Ideal.add_mem _ hsa_mem hsb_mem,?_⟩
    rw [map_add]
    have : a+b - (f sa+f sb)=(a - f sa)+(b - f sb):=by ring
    rw [this];exact Ideal.add_mem _ hsa_diff hsb_diff
 intro y
 let step:(k : ℕ)→{ p:S // y - f p∈maximalIdeal R ^ k } →
   { p:S // y - f p∈maximalIdeal R ^ (k+1) }:=fun k prev =>
  let s:=(q5 k (y - f prev.1) prev.2).choose
  ⟨prev.1+s,by
   have q14:=(q5 k (y - f prev.1) prev.2).choose_spec.2;rw [map_add]
   have : y - (f prev.1+f s)=(y - f prev.1) - f s:=by ring
   rw [this]
   exact q14⟩
 let seq:(k : ℕ)→{ p:S // y - f p∈maximalIdeal R ^ k }:=Nat.rec ⟨0,by simp⟩ step
 have q0:∀ k : ℕ,(seq (k+1)).1 - (seq k).1∈maximalIdeal S ^ k:=fun k=>by
  change ((seq k).1+(q5 k (y - f (seq k).1) (seq k).2).choose) - (seq k).1∈maximalIdeal S ^ k;rw [add_sub_cancel_left];exact (q5 k (y - f (seq k).1) (seq k).2).choose_spec.1
 have q3:∀ {a b : ℕ},a ≤ b→(seq a).1 ≡ (seq b).1 [SMOD (maximalIdeal S ^ a•(⊤ : Submodule S S))]:=by
  intro a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top]
  induction b,hab using Nat.le_induction with
  | base=>simp
  | succ b hab ih =>
   have h1:(seq a).1 - (seq (b+1)).1=((seq a).1 - (seq b).1) - ((seq (b+1)).1 - (seq b).1):=by
    ring
   rw [h1];exact Ideal.sub_mem _ ih (pow_le_pow_right hab (q0 b))
 obtain ⟨T,hT⟩:=IsPrecomplete.prec' (I:=maximalIdeal S) (M:=S) (fun k=>(seq k).1) q3
 refine ⟨T,?_⟩
 refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (f T - y) fun k => ?_)
 rw [SModEq.zero,smul_eq_mul,mul_top];have hTk:=hT k;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hTk;have h1:f ((seq k).1 - T)∈maximalIdeal R ^ k:=q6 k _ hTk;have h2:y - f (seq k).1∈maximalIdeal R ^ k:=(seq k).2
 have h3:f T - y = -(f ((seq k).1 - T)+(y - f (seq k).1)):=by
  rw [map_sub];ring
 rw [h3];exact Submodule.neg_mem _ (Ideal.add_mem _ h1 h2)

lemma unramified_presentation (R:Type u) [CommRing R] [IsRegularLocalRing R]
  [IsAdicComplete (maximalIdeal R) R]
  (q23:(ringChar (ResidueField R) : R)≠0)
  (q3:(ringChar (ResidueField R) : R)∉maximalIdeal R ^ 2) :
  ∃ (V:Type u) (_:CommRing V) (_:IsDomain V) (_:IsDiscreteValuationRing V)
   (_:IsAdicComplete (maximalIdeal V) V) (n : ℕ),
   maximalIdeal V=span {(ringChar (ResidueField R) : V)}∧Nonempty (IterPS V n ≃+* R):=by
 classical
 let k:=ResidueField R;let p : ℕ := ringChar k
 have q1:p≠0:=fun h0=>q23 (by change (p:R)=0;rw [h0,Nat.cast_zero])
 have q7:p.Prime:=(CharP.char_is_prime_or_zero k p).resolve_right q1;have : Fact p.Prime:=⟨q7⟩;have : CharP k p:=ringChar.charP k
 have q12:(p:R)∈maximalIdeal R:=by
  rw [← residue_eq_zero_iff,map_natCast];exact CharP.cast_eq_zero k p
 obtain ⟨B,hBindep,hBspan⟩:=exists_pBasis k p;let C:Type u:=Cohen k p B;have : IsDiscreteValuationRing C:=cohen_max k p B hBindep hBspan;have : IsAdicComplete (maximalIdeal C) C:=cohen_const_exists k p B hBindep hBspan;have q17:maximalIdeal C=span {(p:C)}:=cohen_complete k p B hBindep hBspan;obtain ⟨phi,hphi_res_eq⟩:=z220 R p q12 B hBindep hBspan
 have q4:∀ c∈maximalIdeal C,phi c∈maximalIdeal R:=by
  intro c hc;rw [← residue_eq_zero_iff,hphi_res_eq c,← RingHom.mem_ker,congr_map_sum k p B hBindep hBspan];exact hc
 let m:=maximalIdeal R;let V:=CotangentSpace R;let v:V:=m.toCotangent ⟨(p:R),q12⟩
 have q28:v≠0:=fun h=>q3 ((m.toCotangent_eq_zero ⟨(p:R),q12⟩).mp h)
 let W:Submodule k V:=Submodule.span k {v}
 have hfinV:Module.Finite k V:=by
  have : Module.Finite R V:=Module.Finite.of_surjective m.toCotangent m.toCotangent_surjective;exact Module.Finite.of_restrictScalars_finite R k V
 have q16:Module.finrank k W=1:=finrank_span_singleton q28
 have hrank:Module.finrank k (V⧸W)+1=Module.finrank k V:=by
  rw [← q16];exact Submodule.finrank_quotient_add_finrank W
 have q9:Module.finrank k V=m.spanFinrank:=(spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R).symm;let n : ℕ := Module.finrank k (V⧸W);let b:=Module.finBasis k (V⧸W)
 have q24:∀ i:Fin n,∃ y:m,W.mkQ (m.toCotangent y)=b i:=fun i=>by
  obtain ⟨u,hu⟩:=Submodule.mkQ_surjective W (b i);obtain ⟨y,hy⟩:=m.toCotangent_surjective u;exact ⟨y,by rw [hy,hu]⟩
 let y:Fin n→m:=fun i=>(q24 i).choose
 have q8:∀ i:Fin n,W.mkQ (m.toCotangent (y i))=b i:=fun i=>(q24 i).choose_spec
 let ys:Fin n→R:=fun i=>(y i:R)
 let J:Ideal R:=span (insert (p:R) (Set.range ys))
 have hJm:J ≤ m:=by
  rw [span_le];rintro z (rfl | ⟨i,rfl⟩)
  · exact q12
  · exact (y i).2
 have q18:m ≤ J⊔m ^ 2:=by
  intro a ha;let u:V:=m.toCotangent ⟨a,ha⟩;have q11:W.mkQ u = ∑ i:Fin n,b.repr (W.mkQ u) i•b i:=(b.sum_repr (W.mkQ u)).symm
  let r:Fin n→R:=fun i=>(residue_surjective (b.repr (W.mkQ u) i)).choose
  have hr:∀ i:Fin n,residue R (r i)=b.repr (W.mkQ u) i:=fun i=>(residue_surjective (b.repr (W.mkQ u) i)).choose_spec
  have q27:u - ∑ i:Fin n,r i•m.toCotangent (y i)∈W:=by
   rw [← Submodule.ker_mkQ W,LinearMap.mem_ker,map_sub,map_sum,sub_eq_zero,q11]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [← q8 i,← hr i];have q30:(residue R (r i))•m.toCotangent (y i)=r i•m.toCotangent (y i):=algebraMap_smul k (r i) (m.toCotangent (y i));rw [← q30,LinearMap.map_smul]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp q27;obtain ⟨r0,hr0⟩:=residue_surjective c
  have q29:m.toCotangent (⟨a,ha⟩ - (r0•⟨(p:R),q12⟩ + ∑ i:Fin n,r i•y i))=0:=by
   rw [map_sub,map_add,map_sum,map_smul]
   have q13:c•v=r0•v:=by rw [← hr0];exact algebraMap_smul k r0 v
   have q32 : ∑ i:Fin n,m.toCotangent (r i•y i) = ∑ i:Fin n,r i•m.toCotangent (y i):=Finset.sum_congr rfl fun i _=>map_smul _ _ _
   rw [q32,← q13,hc];abel
  have q21:a - (r0*(p:R) + ∑ i:Fin n,r i*ys i)∈m ^ 2:=by
   have:=(m.toCotangent_eq_zero _).mp q29;simpa [ys,Submodule.coe_sum,smul_eq_mul] using this
  have q19:r0*(p:R) + ∑ i:Fin n,r i*ys i∈J:=by
   refine J.add_mem (J.mul_mem_left r0 (subset_span (Set.mem_insert _ _))) ?_
   exact J.sum_mem fun i _=>J.mul_mem_left (r i)
    (subset_span (Set.mem_insert_of_mem (p:R) ⟨i,rfl⟩))
  have q20:a=(r0*(p:R) + ∑ i:Fin n,r i*ys i)+(a - (r0*(p:R) + ∑ i:Fin n,r i*ys i)):=by ring
  rw [q20];exact Submodule.add_mem_sup q19 q21
 have q15:m=J:=by
  have q2:m ≤ J⊔m•m:=by simpa [pow_two,smul_eq_mul] using q18
  exact le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot m.fg_of_isNoetherianRing
   (maximalIdeal_le_jacobson ⊥) q2) hJm
 let xs:Fin (n+1)→R:=Fin.cons (p:R) ys
 have q6:maximalIdeal R=span (Set.range xs):=by
  change m=_;rw [q15];dsimp only [J];congr 1;ext z;constructor
  ·
   rintro (rfl | ⟨i,rfl⟩)
   · exact ⟨0,rfl⟩
   · exact ⟨i.succ,rfl⟩
  ·
   rintro ⟨i,rfl⟩
   refine Fin.cases ?_ ?_ i
   · exact Set.mem_insert _ _
   · intro j;exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
 obtain ⟨f,hf_C,hf_var,hf_loc⟩:=iter_eval phi q4 n ys (fun i=>(y i).2)
 have q14:Surjective ((residue R).comp f):=fun a=>by
  obtain ⟨c,hc⟩:=cohenResidue_ker k p B hBindep hBspan a
  refine ⟨iterC C n c,?_⟩
  dsimp only [RingHom.comp_apply];rw [hf_C c,hphi_res_eq c,hc]
 have q26:∀ i:Fin (n+1),∃ s∈maximalIdeal (IterPS C n),f s=xs i:=by
  intro i
  refine Fin.cases ?_ ?_ i
  ·
   refine ⟨iterC C n (p:C),?_,?_⟩
   ·
    rw [iter_maximalIdeal n]
    refine mem_sup_left (mem_map_of_mem _ ?_)
    rw [q17];exact subset_span rfl
   ·
    rw [hf_C,map_natCast];rfl
  ·
   intro j
   refine ⟨iterX C j,?_,hf_var j⟩
   rw [iter_maximalIdeal n];exact mem_sup_right (subset_span ⟨j,rfl⟩)
 have q10:Surjective f:=z221 f hf_loc q14 xs q6 q26;have q25:ringKrullDim C=1:=IsDiscreteValuationRing.ringKrullDim_eq_one C
 have q22:ringKrullDim (IterPS C n)=((n+1 : ℕ) : WithBot ℕ∞):=by
  rw [iter_regular_dim C n,q25];push_cast;rw [add_comm]
 have q31:ringKrullDim R=((n+1 : ℕ) : WithBot ℕ∞):=by
  rw [((isRegularLocalRing_iff R).mp ‹IsRegularLocalRing R›).symm]
  have hd:m.spanFinrank=n+1:=by omega
  rw [show (maximalIdeal R).spanFinrank=n+1 from hd]
 have q5:RingHom.ker f = ⊥ := by
  by_contra hne
  have q0:RingHom.ker f ≠ ⊤ := fun htop =>
   one_ne_zero (by
    have h1:(1:_)∈RingHom.ker f:=htop.symm▸Submodule.mem_top
    rwa [RingHom.mem_ker,map_one] at h1)
  have hlt:=dim_drop_quot (I:=RingHom.ker f) hne q0;have heq:=ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective q10);rw [heq,q31,q22] at hlt;exact lt_irrefl _ hlt
 exact ⟨C,inferInstance,inferInstance,‹IsDiscreteValuationRing C›,‹IsAdicComplete (maximalIdeal C) C›,n,q17,⟨RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot f).mpr q5,q10⟩⟩⟩

end Serre
end

end SerrePositiveModulesAux
