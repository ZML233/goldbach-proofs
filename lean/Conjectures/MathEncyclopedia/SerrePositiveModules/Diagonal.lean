import Conjectures.MathEncyclopedia.SerrePositiveModules.Additivity
import Conjectures.MathEncyclopedia.SerrePositiveModules.Dimension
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

section DiagonalTorAndPositivity
noncomputable def iterVars (D:Type u) [CommRing D] : (n : ℕ)→List (IterPS D n)
 | 0=>[]
 | n+1=>PowerSeries.X :: (iterVars D n).map PowerSeries.C
lemma iterVars_length (D:Type u) [CommRing D] :
  ∀ n : ℕ,(iterVars D n).length=n
 | 0=>rfl
 | n+1=>by simp [iterVars,iterVars_length D n]
lemma iterVars_ideal (D:Type u) [CommRing D] :
  ∀ n : ℕ,ofList (iterVars D n)=span (Set.range (iterX D (n:=n)))
 | 0=>by
  simp [iterVars,ofList,Set.range_eq_empty]
 | n+1=>by
  rw [iterVars,Ideal.ofList_cons]
  have q0:ofList ((iterVars D n).map PowerSeries.C)=(ofList (iterVars D n)).map PowerSeries.C:=by
   rw [ofList,ofList,map_span];congr 1;ext y;simp
  rw [q0,iterVars_ideal D n,map_span]
  refine le_antisymm (sup_le ?_ ?_) ?_
  ·
   rw [span_singleton_le_iff_mem];exact subset_span ⟨Fin.last n,by simp [iterX]⟩
  ·
   rw [span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [iterX]⟩
  ·
   rw [span_le];rintro _ ⟨i,rfl⟩
   refine Fin.lastCases ?_ ?_ i
   · exact mem_sup_left (by simp [iterX])
   ·
    intro j;exact mem_sup_right (subset_span ⟨iterX D j,⟨j,rfl⟩,by simp [iterX]⟩)
lemma iterVars_mem_max (D:Type u) [CommRing D] [IsLocalRing D] :
  ∀ (n : ℕ) (z:IterPS D n),z∈iterVars D n→z∈maximalIdeal (IterPS D n)
 | 0,_,hz=>absurd hz List.not_mem_nil
 | n+1,z,hz=>by
  rw [iterVars,List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact ps_X_mem_max
  ·
   rw [List.mem_map] at hz';obtain ⟨w,hw,rfl⟩:=hz';rw [mem_ps_max,PowerSeries.constantCoeff_C];exact iterVars_mem_max D n w hw
lemma KRegular_equiv {R S:Type u} [CommRing R] [CommRing S] (eR:R ≃+* S) :
  ∀ (zs:List R) {M' N':Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
   (eM:M' ≃+ N'),(∀ (r:R) (x:M'),eM (r•x)=eR r•eM x) →
   KRegular M' zs→KRegular N' (zs.map eR)
 | [],_,_,_,_,_,_,_,_,_=>trivial
 | z :: zs,M',N',_,_,_,_,eM,hsmul,⟨hz,hrest⟩=>by
  have q0:∀ (s:S) (y:N'),eM.symm (s•y)=eR.symm s•eM.symm y:=fun s y=>by
   apply eM.injective;rw [eM.apply_symm_apply,hsmul,eR.apply_symm_apply,eM.apply_symm_apply]
  have hzN:IsSMulRegular N' (eR z):=fun y₁ y₂ hy=>by
   apply eM.symm.injective;apply hz;have h1:eM.symm (eR z•y₁)=eM.symm (eR z•y₂):=congrArg eM.symm hy;rw [q0,q0,eR.symm_apply_apply] at h1;exact h1
  refine ⟨hzN,?_⟩
  let zM:Submodule R M':=LinearMap.range (z•LinearMap.id (R:=R) (M:=M'));let zN:Submodule S N':=LinearMap.range (eR z•LinearMap.id (R:=S) (M:=N'))
  have q2:∀ x:M',x∈zM↔eM x∈zN:=fun x=>by
   simp only [zM,zN,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply];constructor
   ·
    rintro ⟨a,rfl⟩;exact ⟨eM a,(hsmul z a).symm⟩
   ·
    rintro ⟨b,hb⟩
    refine ⟨eM.symm b,eM.injective ?_⟩
    rw [hsmul z (eM.symm b),eM.apply_symm_apply,hb]
  let eQ:(M'⧸zM) ≃+ (N'⧸zN) :=
   {
    toFun:=QuotientAddGroup.lift zM.toAddSubgroup
     ((QuotientAddGroup.mk' zN.toAddSubgroup).comp eM.toAddMonoidHom) (fun x hx=>by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
      exact (q2 x).mp hx)
    invFun:=QuotientAddGroup.lift zN.toAddSubgroup
     ((QuotientAddGroup.mk' zM.toAddSubgroup).comp eM.symm.toAddMonoidHom) (fun y hy=>by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change eM.symm y∈zM;rw [q2,eM.apply_symm_apply]
      exact hy)
    map_add':=fun a b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zM b;change Submodule.Quotient.mk (eM (x+y))=Submodule.Quotient.mk (eM x)+Submodule.Quotient.mk (eM y);rw [map_add,Submodule.Quotient.mk_add]
    left_inv:=fun a=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;change Submodule.Quotient.mk (eM.symm (eM x))=Submodule.Quotient.mk x;rw [eM.symm_apply_apply]
    right_inv:=fun b=>by
     obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zN b;change Submodule.Quotient.mk (eM (eM.symm y))=Submodule.Quotient.mk y
     rw [eM.apply_symm_apply] }
  have q1:∀ (r:R) (a:M'⧸zM),eQ (r•a)=eR r•eQ a:=fun r a=>by
   obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;change Submodule.Quotient.mk (eM (r•x))=eR r•Submodule.Quotient.mk (eM x);rw [hsmul,Submodule.Quotient.mk_smul]
  exact KRegular_equiv eR zs eQ q1 hrest
lemma KRegular_map_equiv {A B:Type u} [CommRing A] [CommRing B]
  (e:A ≃+* B) (zs:List A) (h:KRegular A zs) :
  KRegular B (zs.map e) :=
 KRegular_equiv e zs e.toAddEquiv (fun r x=>e.map_mul r x) h
lemma KRegular_map {T S:Type u} [CommRing T] [CommRing S] [Algebra T S] :
  ∀ (zs:List T) (M:Type u) [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M],KRegular (R:=S) M (zs.map (algebraMap T S))→KRegular (R:=T) M zs
 | [],_,_,_,_,_,_=>trivial
 | z :: zs,M,_,_,_,_,⟨hz,hrest⟩=>by
  have hzT:IsSMulRegular M z:=fun x y hxy =>
   hz (by simpa [algebraMap_smul] using hxy)
  refine ⟨hzT,?_⟩
  let zMT:Submodule T M:=LinearMap.range (z•LinearMap.id (R:=T) (M:=M));let zMS:Submodule S M:=LinearMap.range ((algebraMap T S z)•LinearMap.id (R:=S) (M:=M))
  have q0:(zMT:Set M)=(zMS:Set M):=by
   ext m;simp only [SetLike.mem_coe,zMT,zMS,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply,algebraMap_smul]
  let eQ:(M⧸zMS) ≃+ (M⧸zMT) :=
   {
    toFun:=QuotientAddGroup.lift zMS.toAddSubgroup (QuotientAddGroup.mk' zMT.toAddSubgroup) (fun x hx=>by
     rw [AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
     change x∈(zMT:Set M);rw [q0];exact hx)
    invFun:=QuotientAddGroup.lift zMT.toAddSubgroup (QuotientAddGroup.mk' zMS.toAddSubgroup) (fun x hx=>by
     rw [AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
     change x∈(zMS:Set M);rw [← q0];exact hx)
    map_add':=fun a b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a;obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zMS b;rfl
    left_inv:=fun a=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a;rfl
    right_inv:=fun b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMT b;rfl }
  have q1:∀ (t:T) (a:M⧸zMS),eQ (t•a)=t•eQ a:=fun t a=>by
   obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a
   change Submodule.Quotient.mk (p:=zMT) (t•x)=t•Submodule.Quotient.mk (p:=zMT) x
   rfl
  have q2:KRegular (R:=T) (M⧸zMS) zs:=KRegular_map zs (M⧸zMS) hrest;simpa [List.map_id] using KRegular_equiv (RingEquiv.refl T) zs eQ q1 q2
lemma iterVars_regular (D:Type u) [CommRing D] :
  ∀ n : ℕ,KRegular (IterPS D n) (iterVars D n)
 | 0=>trivial
 | n+1=>by
  let S:=IterPS D n;let PS:=PowerSeries S
  have q3:IsSMulRegular PS (PowerSeries.X:PS):=fun a b hab=>by
   ext k;have hk:=congrArg (PowerSeries.coeff (k+1)) hab;simpa [smul_eq_mul,PowerSeries.coeff_succ_X_mul] using hk
  refine ⟨q3,?_⟩
  let : Algebra PS S:=PowerSeries.constantCoeff.toAlgebra
  let cc:PS →ₗ[PS] S :=
   {
    toFun:=PowerSeries.constantCoeff
    map_add':=map_add _
    map_smul':=fun f g=>map_mul PowerSeries.constantCoeff f g }
  have q0:Surjective cc:=PowerSeries.constantCoeff_surj
  have q1:LinearMap.ker cc=LinearMap.range ((PowerSeries.X:PS)•LinearMap.id):=by
   ext f;simp only [LinearMap.mem_ker,cc,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul];constructor
   ·
    intro hf
    have h1:=mem_span_X_pow 1 f fun i hi=>by
     have hi0:i=0:=by omega
     subst hi0;simpa using hf
    obtain ⟨q,hq⟩:=mem_span_singleton.mp (by simpa using h1);exact ⟨q,hq.symm⟩
   ·
    rintro ⟨q,rfl⟩;rw [map_mul,PowerSeries.constantCoeff_X,zero_mul]
  let eQ:(PS⧸LinearMap.range ((PowerSeries.X:PS)•LinearMap.id)) ≃ₗ[PS] S:=(Submodule.quotEquivOfEq _ _ q1.symm).trans (cc.quotKerEquivOfSurjective q0)
  have q2:((iterVars D n).map PowerSeries.C).map (algebraMap PS S)=iterVars D n:=by
   rw [List.map_map]
   have q5:(algebraMap PS S)∘PowerSeries.C=id:=by
    ext a;exact PowerSeries.constantCoeff_C a
   rw [q5,List.map_id]
  have : IsScalarTower PS S S:=IsScalarTower.right
  have q4:KRegular (R:=PS) S ((iterVars D n).map PowerSeries.C) :=
   KRegular_map ((iterVars D n).map PowerSeries.C) S
    (q2.symm▸iterVars_regular D n)
  simpa [List.map_id] using KRegular_equiv (RingEquiv.refl PS)
   ((iterVars D n).map PowerSeries.C) eQ.symm.toAddEquiv (fun r x=>eQ.symm.map_smul r x) q4
private def kChange {T S M:Type u} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ),KObj T M zs k ≃+ KObj S M (zs.map (algebraMap T S)) k
 | [],0=>AddEquiv.refl M
 | [],_+1=>AddEquiv.refl PUnit
 | _ :: zs,0=>kChange (T:=T) (S:=S) (M:=M) zs 0
 | _ :: zs,i+1 =>
  AddEquiv.prodCongr
   (kChange (T:=T) (S:=S) (M:=M) zs (i+1))
   (kChange (T:=T) (S:=S) (M:=M) zs i)
private lemma kChange_smul {T S M:Type u} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ) (t:T) (x:KObj T M zs k),
   kChange (T:=T) (S:=S) (M:=M) zs k (t•x)=algebraMap T S t•kChange (T:=T) (S:=S) (M:=M) zs k x
 | [],0,t,m=>(algebraMap_smul S t m).symm
 | [],_+1,_,_=>rfl
 | _ :: zs,0,t,x=>kChange_smul (T:=T) (S:=S) (M:=M) zs 0 t x
 | _ :: zs,i+1,t,(a,b) =>
  Prod.ext (kChange_smul (T:=T) (S:=S) (M:=M) zs (i+1) t a)
   (kChange_smul (T:=T) (S:=S) (M:=M) zs i t b)
private lemma kChange_d {T S M:Type u} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ) (x:KObj T M zs (k+1)),
   kChange (T:=T) (S:=S) (M:=M) zs k (kD T M zs k x) =
    kD S M (zs.map (algebraMap T S)) k
     (kChange (T:=T) (S:=S) (M:=M) zs (k+1) x)
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | z :: zs,0,(a,b)=>by
  change kChange (T:=T) (S:=S) (M:=M) zs 0 (kD T M zs 0 a+z•b) =
   kD S M (zs.map (algebraMap T S)) 0 (kChange (T:=T) (S:=S) (M:=M) zs 1 a)+algebraMap T S z•kChange (T:=T) (S:=S) (M:=M) zs 0 b
  rw [map_add,kChange_smul,kChange_d (T:=T) (S:=S) (M:=M) zs 0 a]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change kChange (T:=T) (S:=S) (M:=M) zs (i+1) (kD T M zs (i+1) a+z•b) =
    kD S M (zs.map (algebraMap T S)) (i+1)
     (kChange (T:=T) (S:=S) (M:=M) zs (i+2) a) +
     algebraMap T S z•kChange (T:=T) (S:=S) (M:=M) zs (i+1) b
   rw [map_add,kChange_smul,kChange_d (T:=T) (S:=S) (M:=M) zs (i+1) a]
  ·
   change kChange (T:=T) (S:=S) (M:=M) zs i (-(kD T M zs i b)) =
    -(kD S M (zs.map (algebraMap T S)) i
     (kChange (T:=T) (S:=S) (M:=M) zs (i+1) b))
   rw [map_neg,kChange_d (T:=T) (S:=S) (M:=M) zs i b]
lemma kh_base_change {T S M:Type u} [CommRing T] [CommRing S] [Algebra T S]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M]
    (zs:List T) (k : ℕ) :
    Nonempty (KH T M zs k ≃ₗ[T] RestrictScalars T S (KH S M (zs.map (algebraMap T S)) k)):=by
  let zS:=zs.map (algebraMap T S)
  cases k with
  | zero =>
    let e0:=kChange (T:=T) (S:=S) (M:=M) zs 0;let e1:=kChange (T:=T) (S:=S) (M:=M) zs 1
    have q0:∀ x:KObj T M zs 0,x∈LinearMap.range (kD T M zs 0)↔e0 x∈LinearMap.range (kD S M zS 0):=fun x=>by
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e1 a,(kChange_d (T:=T) (S:=S) (M:=M) zs 0 a).symm⟩
      · rintro ⟨b,hb⟩
        refine ⟨e1.symm b,e0.injective ?_⟩
        rw [kChange_d (T:=T) (S:=S) (M:=M) zs 0 (e1.symm b)]
        change kD S M zS 0 (e1 (e1.symm b))=e0 x;rw [e1.apply_symm_apply,hb]
    let dT:=LinearMap.range (kD T M zs 0);let dS:=LinearMap.range (kD S M zS 0)
    let f0 :=
      QuotientAddGroup.lift dT.toAddSubgroup
        ((QuotientAddGroup.mk' dS.toAddSubgroup).comp e0.toAddMonoidHom)
        (fun x hx=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
          exact (q0 x).mp hx)
    let g0 :=
      QuotientAddGroup.lift dS.toAddSubgroup
        ((QuotientAddGroup.mk' dT.toAddSubgroup).comp e0.symm.toAddMonoidHom)
        (fun y hy=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change e0.symm y∈LinearMap.range (kD T M zs 0);rw [q0,e0.apply_symm_apply]
          exact hy)
    exact ⟨{
      toFun:=fun a=>(RestrictScalars.addEquiv T S _).symm (f0 a)
      invFun:=fun b=>g0 (RestrictScalars.addEquiv T S _ b)
      map_add':=fun a b=>f0.map_add a b
      map_smul':=fun t a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective dT a;apply (RestrictScalars.addEquiv T S _).injective
        change Submodule.Quotient.mk (p:=dS) (e0 (t•x))=Submodule.Quotient.mk (p:=dS) (algebraMap T S t•e0 x)
        rw [kChange_smul]
      left_inv:=fun a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective dT a
        change Submodule.Quotient.mk (p:=dT) (e0.symm (e0 x))=Submodule.Quotient.mk (p:=dT) x
        rw [e0.symm_apply_apply]
      right_inv:=fun b=>by
        apply (RestrictScalars.addEquiv T S _).injective;let b':KH S M zS 0:=RestrictScalars.addEquiv T S _ b;obtain ⟨y,hy⟩:=Submodule.Quotient.mk_surjective dS b';change f0 (g0 b')=b';rw [← hy]
        change Submodule.Quotient.mk (p:=dS) (e0 (e0.symm y))=Submodule.Quotient.mk (p:=dS) y
        rw [e0.apply_symm_apply] }⟩
  | succ i =>
    let e0:=kChange (T:=T) (S:=S) (M:=M) zs i;let e1:=kChange (T:=T) (S:=S) (M:=M) zs (i+1);let e2:=kChange (T:=T) (S:=S) (M:=M) zs (i+2)
    have q4:∀ x:KObj T M zs (i+1),x∈LinearMap.ker (kD T M zs i)↔e1 x∈LinearMap.ker (kD S M zS i):=fun x=>by
      simp only [LinearMap.mem_ker];have hc:=kChange_d (T:=T) (S:=S) (M:=M) zs i x;change e0 (kD T M zs i x)=kD S M zS i (e1 x) at hc;rw [← hc];exact (e0.map_eq_zero_iff).symm
    have q0:∀ x:KObj T M zs (i+1),
        x∈LinearMap.range (kD T M zs (i+1))↔e1 x∈LinearMap.range (kD S M zS (i+1)):=fun x=>by
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e2 a,(kChange_d (T:=T) (S:=S) (M:=M) zs (i+1) a).symm⟩
      · rintro ⟨b,hb⟩
        refine ⟨e2.symm b,e1.injective ?_⟩
        rw [kChange_d (T:=T) (S:=S) (M:=M) zs (i+1) (e2.symm b)]
        change kD S M zS (i+1) (e2 (e2.symm b))=e1 x;rw [e2.apply_symm_apply,hb]
    let q3:LinearMap.ker (kD T M zs i) ≃+ LinearMap.ker (kD S M zS i) :=
      { toFun:=fun p=>⟨e1 p.1,(q4 p.1).mp p.2⟩
        invFun:=fun q=>⟨e1.symm q.1,(q4 (e1.symm q.1)).mpr (by rw [e1.apply_symm_apply];exact q.2)⟩
        map_add':=fun p₁ p₂=>Subtype.ext (e1.map_add p₁.1 p₂.1)
        left_inv:=fun p=>Subtype.ext (e1.symm_apply_apply p.1)
        right_inv:=fun q=>Subtype.ext (e1.apply_symm_apply q.1) }
    let q2:=(LinearMap.range (kD T M zs (i+1))).comap (LinearMap.ker (kD T M zs i)).subtype;let q1:=(LinearMap.range (kD S M zS (i+1))).comap (LinearMap.ker (kD S M zS i)).subtype
    let fS0 :=
      QuotientAddGroup.lift q2.toAddSubgroup
        ((QuotientAddGroup.mk' q1.toAddSubgroup).comp q3.toAddMonoidHom)
        (fun p hp=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
          exact (q0 p.1).mp hp)
    let gS0 :=
      QuotientAddGroup.lift q1.toAddSubgroup
        ((QuotientAddGroup.mk' q2.toAddSubgroup).comp q3.symm.toAddMonoidHom)
        (fun q hq=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change e1.symm q.1∈LinearMap.range (kD T M zs (i+1))
          rw [q0,e1.apply_symm_apply];exact hq)
    let fS:KH T M zs (i+1)→KH S M zS (i+1):=fun a=>fS0 a
    let gS:KH S M zS (i+1)→KH T M zs (i+1):=fun b=>gS0 b
    exact ⟨{
      toFun:=fun a=>(RestrictScalars.addEquiv T S _).symm (fS a)
      invFun:=fun b=>gS (RestrictScalars.addEquiv T S _ b)
      map_add':=fun a b=>fS0.map_add a b
      map_smul':=fun t a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective q2 a;apply (RestrictScalars.addEquiv T S _).injective
        change Submodule.Quotient.mk (p:=q1) (q3 (t•x))=Submodule.Quotient.mk (p:=q1) (algebraMap T S t•q3 x)
        have hsm:q3 (t•x)=algebraMap T S t•q3 x:=Subtype.ext (kChange_smul (T:=T) (S:=S) (M:=M) zs (i+1) t x.1);rw [hsm]
      left_inv:=fun a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective q2 a
        change Submodule.Quotient.mk (p:=q2) (q3.symm (q3 x))=Submodule.Quotient.mk (p:=q2) x
        rw [q3.symm_apply_apply]
      right_inv:=fun b=>by
        apply (RestrictScalars.addEquiv T S _).injective;let b':KH S M zS (i+1):=RestrictScalars.addEquiv T S _ b;obtain ⟨y,hy⟩:=Submodule.Quotient.mk_surjective q1 b';change fS (gS b')=b';rw [← hy]
        change Submodule.Quotient.mk (p:=q1) (q3 (q3.symm y))=Submodule.Quotient.mk (p:=q1) y
        rw [q3.apply_symm_apply] }⟩
private def resEquiv (R T:Type u) [CommRing R] [CommRing T] [Algebra R T]
  {X Y:Type u} [AddCommMonoid X] [Module T X] [AddCommMonoid Y] [Module T Y]
  (e:X ≃ₗ[T] Y) : RestrictScalars R T X ≃ₗ[R] RestrictScalars R T Y :=
 { e.toAddEquiv with map_smul':=fun r x=>e.map_smul (algebraMap R T r) x }
private lemma tor_vanish_finProduct {T S N:Type u} [CommRing T] [AddCommGroup S] [Module T S]
  [AddCommGroup N] [Module T N]
  (hS:∀ q : ℕ,Subsingleton (torMod T S N (q+1))) :
  ∀ (r q : ℕ),Subsingleton (torMod T (Fin r→S) N (q+1))
 | 0,q=>by
  have : Module.Projective T (Fin 0→S) :=
   Module.Projective.of_split (0:(Fin 0→S) →ₗ[T] (Fin 0→T)) 0
    (LinearMap.ext fun _=>funext fun i=>Fin.elim0 i)
  exact tor_succ_subsingleton_of_flat (Fin 0→S) N q
 | r+1,q=>by
  let i0:S →ₗ[T] (Fin (r+1)→S) :=
   {
    toFun:=fun a=>Fin.cons a 0
    map_add':=fun a b=>by ext i;refine Fin.cases rfl (fun _=>by simp) i
    map_smul':=fun t a=>by ext i;refine Fin.cases rfl (fun _=>by simp) i }
  let p0:(Fin (r+1)→S) →ₗ[T] (Fin r→S) :=
   {
    toFun:=fun f j=>f j.succ
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hi0:Injective i0:=fun a b h=>congrFun h 0
  have hp0:Surjective p0:=fun f=>⟨Fin.cons 0 f,by ext j;rfl⟩
  have q0:LinearMap.range i0=LinearMap.ker p0:=by
   ext f;simp only [LinearMap.mem_range,LinearMap.mem_ker,i0,p0,LinearMap.coe_mk,AddHom.coe_mk];constructor
   · rintro ⟨a,rfl⟩;ext j;rfl
   ·
    intro hf;refine ⟨f 0,?_⟩;ext i
    refine Fin.cases rfl (fun j=>(congrFun hf j).symm) i
  obtain ⟨_,_,h2,_⟩:=tor_les_left i0 p0 hi0 hp0 q0 N;have : Subsingleton (torMod T S N (q+1)):=hS q;have : Subsingleton (torMod T (Fin r→S) N (q+1)):=tor_vanish_finProduct hS r q
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hpz:torMapLeft p0 N (q+1) z=0:=Subsingleton.elim _ 0;obtain ⟨w,rfl⟩:=(h2 (q+1) z).mp hpz;rw [Subsingleton.elim w 0,map_zero]
private noncomputable def extMap {R T S M₁ M₂ : Type u} [CommRing R] [CommRing T] [CommRing S]
  [Algebra R S] [Algebra T S] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (f:M₁ →ₗ[R] M₂) : (S ⊗[R] M₁) →ₗ[T] (S ⊗[R] M₂) :=
 {
  toFun:=LinearMap.lTensor S f
  map_add':=map_add _
  map_smul':=fun t x=>by
   induction x using TensorProduct.induction_on with
   | zero=>simp
   | tmul s m =>
    change LinearMap.lTensor S f ((t•s) ⊗ₜ[R] m)=t•(LinearMap.lTensor S f (s ⊗ₜ[R] m));simp [LinearMap.lTensor_tmul,smul_tmul']
   | add x₁ x₂ ih₁ ih₂=>simp [map_add,smul_add,ih₁,ih₂] }
private noncomputable def extTensorEquiv {R T S N B:Type u}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B)
  (M:Type u) [AddCommGroup M] [Module R M] :
  (M ⊗[R] B) ≃ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N):=by
 let toF0 (m:M) : (S ⊗[T] N) →ₗ[T] ((S ⊗[R] M) ⊗[T] N) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun n=>(s ⊗ₜ[R] m) ⊗ₜ[T] n
      map_add':=fun n₁ n₂=>tmul_add _ _ _
      map_smul':=fun t n=>by
       change (s ⊗ₜ[R] m) ⊗ₜ[T] (t•n)=t•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
       rw [TensorProduct.tmul_smul] }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro n;simp [add_tmul]
    map_smul':=fun t s=>by
     apply LinearMap.ext;intro n;change ((t•s) ⊗ₜ[R] m) ⊗ₜ[T] n=t•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
     rw [smul_tmul',smul_tmul'] }
 let q3:M →ₗ[R] (RestrictScalars R T (S ⊗[T] N)) →ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) :=
  {
   toFun:=fun m =>
    {
     toFun:=fun u=>toF0 m u
     map_add':=fun u₁ u₂=>(toF0 m).map_add u₁ u₂
     map_smul':=fun r u=>(toF0 m).map_smul (algebraMap R T r) u }
   map_add':=fun m₁ m₂=>by
    apply LinearMap.ext;intro u;change toF0 (m₁ + m₂) u=toF0 m₁ u+toF0 m₂ u
    induction u using TensorProduct.induction_on with
    | zero=>simp
    | tmul s n =>
     change (s ⊗ₜ[R] (m₁ + m₂)) ⊗ₜ[T] n=(s ⊗ₜ[R] m₁) ⊗ₜ[T] n+(s ⊗ₜ[R] m₂) ⊗ₜ[T] n;rw [tmul_add,add_tmul]
    | add u₁ u₂ ih₁ ih₂=>simp only [map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂];abel
   map_smul':=fun r m=>by
    apply LinearMap.ext;intro u;change toF0 (r•m) u=algebraMap R T r•toF0 m u
    induction u using TensorProduct.induction_on with
    | zero=>simp
    | tmul s n =>
     change (s ⊗ₜ[R] (r•m)) ⊗ₜ[T] n=algebraMap R T r•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
     have q1:r•s=algebraMap R T r•s:=by
      rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R T S]
     have h1:s ⊗ₜ[R] (r•m)=algebraMap R T r•(s ⊗ₜ[R] m):=by
      rw [← smul_tmul,q1];rfl
     rw [h1];exact smul_tmul' (algebraMap R T r) (s ⊗ₜ[R] m) n
    | add u₁ u₂ ih₁ ih₂ =>
     simp only [map_add,smul_add] at ih₁ ih₂ ⊢
     rw [ih₁,ih₂] }
 let fwd:(M ⊗[R] B) →ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) :=
  TensorProduct.lift
   {
    toFun:=fun m=>(q3 m).comp e₀.symm.toLinearMap
    map_add':=fun m₁ m₂=>by
     apply LinearMap.ext;intro b;change q3 (m₁ + m₂) (e₀.symm b)=q3 m₁ (e₀.symm b)+q3 m₂ (e₀.symm b);rw [map_add];rfl
    map_smul':=fun r m=>by
     apply LinearMap.ext;intro b;change q3 (r•m) (e₀.symm b)=r•q3 m (e₀.symm b)
     rw [map_smul];rfl }
 letI : SMulCommClass R T (S ⊗[T] N) :=
  ⟨fun r t u=>by
   induction u using TensorProduct.induction_on with
   | zero=>simp
   | tmul s n =>
    change (r•(t•s)) ⊗ₜ[T] n=(t•(r•s)) ⊗ₜ[T] n;rw [smul_comm]
   | add u₁ u₂ ih₁ ih₂=>simp [smul_add,ih₁,ih₂]⟩
 let bwd_atom (n:N) : (S ⊗[R] M) →ₗ[R] ((S ⊗[T] N) ⊗[R] M) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun m=>(s ⊗ₜ[T] n) ⊗ₜ[R] m
      map_add':=fun m₁ m₂=>tmul_add _ _ _
      map_smul':=fun r m=>by
       change (s ⊗ₜ[T] n) ⊗ₜ[R] (r•m)=r•((s ⊗ₜ[T] n) ⊗ₜ[R] m)
       rw [TensorProduct.tmul_smul] }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro m;simp [add_tmul]
    map_smul':=fun r s=>by
     apply LinearMap.ext;intro m;change ((r•s) ⊗ₜ[T] n) ⊗ₜ[R] m=r•((s ⊗ₜ[T] n) ⊗ₜ[R] m);have h1:(r•s) ⊗ₜ[T] n=r•(s ⊗ₜ[T] n):=rfl;rw [h1]
     exact smul_tmul' r (s ⊗ₜ[T] n) m }
 let q0:((S ⊗[R] M) ⊗[T] N) →ₗ[T] ((S ⊗[T] N) ⊗[R] M) :=
  TensorProduct.lift
   {
    toFun:=fun sm =>
     {
      toFun:=fun n=>bwd_atom n sm
      map_add':=fun n₁ n₂=>by
       induction sm using TensorProduct.induction_on with
       | zero=>simp
       | tmul s m =>
        change (s ⊗ₜ[T] (n₁ + n₂)) ⊗ₜ[R] m=(s ⊗ₜ[T] n₁) ⊗ₜ[R] m+(s ⊗ₜ[T] n₂) ⊗ₜ[R] m;rw [tmul_add,add_tmul]
       | add u₁ u₂ ih₁ ih₂=>simp only [map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂];abel
      map_smul':=fun t n=>by
       induction sm using TensorProduct.induction_on with
       | zero=>simp
       | tmul s m =>
        change (s ⊗ₜ[T] (t•n)) ⊗ₜ[R] m=(t•(s ⊗ₜ[T] n)) ⊗ₜ[R] m;rw [TensorProduct.tmul_smul]
       | add u₁ u₂ ih₁ ih₂=>simp only [map_add,smul_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
    map_add':=fun sm₁ sm₂=>by
     apply LinearMap.ext;intro n;change bwd_atom n (sm₁ + sm₂)=bwd_atom n sm₁ + bwd_atom n sm₂;rw [map_add]
    map_smul':=fun t sm=>by
     apply LinearMap.ext;intro n;change bwd_atom n (t•sm)=t•bwd_atom n sm
     induction sm using TensorProduct.induction_on with
     | zero=>simp
     | tmul s m =>
      change ((t•s) ⊗ₜ[T] n) ⊗ₜ[R] m=(t•(s ⊗ₜ[T] n)) ⊗ₜ[R] m;rw [smul_tmul']
     | add u₁ u₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let e₀':(S ⊗[T] N) →ₗ[R] B :=
  {
   toFun:=fun u=>e₀ ((RestrictScalars.addEquiv R T _).symm u)
   map_add':=fun u₁ u₂=>e₀.map_add _ _
   map_smul':=fun r u=>by
    have hsm:r•u=algebraMap R T r•u:=by
     induction u using TensorProduct.induction_on with
     | zero=>simp
     | tmul s n =>
      change (r•s) ⊗ₜ[T] n=(algebraMap R T r•s) ⊗ₜ[T] n;congr 1;rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R T S]
     | add u₁ u₂ ih₁ ih₂=>rw [smul_add,smul_add,ih₁,ih₂]
    change e₀ ((RestrictScalars.addEquiv R T _).symm (r•u))=r•e₀ ((RestrictScalars.addEquiv R T _).symm u);rw [hsm]
    exact e₀.map_smul r ((RestrictScalars.addEquiv R T _).symm u) }
 let q2:((S ⊗[T] N) ⊗[R] M) →ₗ[R] (M ⊗[R] B):=(LinearMap.lTensor M e₀').comp (TensorProduct.comm R (S ⊗[T] N) M).toLinearMap
 let bwd:RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) →ₗ[R] (M ⊗[R] B) :=
  {
   toFun:=fun x=>q2 (q0 (RestrictScalars.addEquiv R T _ x))
   map_add':=fun x₁ x₂=>by rw [map_add,map_add,map_add]
   map_smul':=fun r x=>by
    change q2 (q0 (algebraMap R T r•RestrictScalars.addEquiv R T _ x))=r•q2 (q0 (RestrictScalars.addEquiv R T _ x));rw [map_smul]
    have h:∀ y:(S ⊗[T] N) ⊗[R] M,q2 (algebraMap R T r•y)=r•q2 y:=fun y=>by
     induction y using TensorProduct.induction_on with
     | zero=>simp
     | tmul u m =>
      change m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (algebraMap R T r•u))=r•(m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u));rw [← TensorProduct.tmul_smul];congr 1;exact e₀.map_smul r ((RestrictScalars.addEquiv R T _).symm u)
     | add y₁ y₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂]
    exact h (q0 (RestrictScalars.addEquiv R T _ x)) }
 refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
 ·
  apply LinearMap.ext;intro x;apply (RestrictScalars.addEquiv R T _).injective;let x':(S ⊗[R] M) ⊗[T] N:=RestrictScalars.addEquiv R T _ x;change (RestrictScalars.addEquiv R T _) (fwd (q2 (q0 x')))=x'
  induction x' using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero,map_zero,map_zero]
  | tmul sm n =>
   induction sm using TensorProduct.induction_on with
   | zero=>rw [zero_tmul,map_zero,map_zero,map_zero,map_zero]
   | tmul s m =>
    change (RestrictScalars.addEquiv R T _) (fwd (m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] m) ⊗ₜ[T] n;change toF0 m (RestrictScalars.addEquiv R T _ (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n)))))=(s ⊗ₜ[R] m) ⊗ₜ[T] n;rw [e₀.symm_apply_apply];rfl
   | add u₁ u₂ ih₁ ih₂ =>
    rw [add_tmul,map_add,map_add,map_add,map_add,ih₁,ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
   rw [map_add,map_add,map_add,map_add,ih₁,ih₂]
 ·
  apply LinearMap.ext;intro y;change bwd (fwd y)=y
  induction y using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero]
  | tmul m b =>
   obtain ⟨u,rfl⟩:=e₀.surjective b;let u':S ⊗[T] N:=RestrictScalars.addEquiv R T _ u;change bwd (fwd (m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u')))=m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u')
   induction u' using TensorProduct.induction_on with
   | zero =>
    have h0:e₀ ((RestrictScalars.addEquiv R T _).symm 0)=0:=by rw [map_zero,map_zero]
    rw [h0,tmul_zero,map_zero,map_zero]
   | tmul s n =>
    change q2 (q0 (toF0 m (RestrictScalars.addEquiv R T _
     (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))))) =
     m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))
    rw [e₀.symm_apply_apply];rfl
   | add u₁ u₂ ih₁ ih₂ =>
    have he:e₀ ((RestrictScalars.addEquiv R T _).symm (u₁ + u₂))=e₀ ((RestrictScalars.addEquiv R T _).symm u₁)+e₀ ((RestrictScalars.addEquiv R T _).symm u₂):=by
     rw [map_add,map_add]
    rw [he,tmul_add,map_add,map_add,ih₁,ih₂]
  | add y₁ y₂ ih₁ ih₂ =>
   rw [map_add,map_add,ih₁,ih₂]
private lemma extTensorEquiv_natural {R T S N B M₁ M₂ : Type u}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B) (f:M₁ →ₗ[R] M₂) (t:M₁ ⊗[R] B) :
  (RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₂ (LinearMap.rTensor B f t))=LinearMap.rTensor N (extMap f) ((RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₁ t)):=by
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul m b =>
  obtain ⟨u,rfl⟩:=e₀.surjective b
  induction u using TensorProduct.induction_on with
  | zero =>
   have h0:e₀ 0=0:=map_zero e₀;change (RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₂ (LinearMap.rTensor B f (m ⊗ₜ[R] e₀ 0)))=LinearMap.rTensor N (extMap f) ((RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₁ (m ⊗ₜ[R] e₀ 0)));rw [h0,tmul_zero,map_zero,map_zero,map_zero,map_zero,map_zero,map_zero]
  | tmul s n =>
   simp only [LinearMap.rTensor_tmul]
   have h1:∀ {X:Type u} [AddCommGroup X] [Module R X] (x:X),
     (RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ X (x ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] x) ⊗ₜ[T] n:=fun {X} _ _ x=>by
    unfold extTensorEquiv;rw [LinearEquiv.coe_ofLinearMap]
    change (TensorProduct.lift _:S ⊗[T] N →ₗ[T] (S ⊗[R] X) ⊗[T] N)
     (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] x) ⊗ₜ[T] n
    rw [e₀.symm_apply_apply];rfl
   have hfm:=h1 (f m);have hm:=h1 m;exact (hfm.trans (by rw [LinearMap.rTensor_tmul];rfl)).trans (congrArg (LinearMap.rTensor N (extMap f)) hm.symm)
  | add u₁ u₂ ih₁ ih₂ =>
   have he:e₀ (u₁ + u₂)=e₀ u₁ + e₀ u₂ := e₀.map_add u₁ u₂;change (RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₂ (LinearMap.rTensor B f (m ⊗ₜ[R] e₀ (u₁ + u₂))))=LinearMap.rTensor N (extMap f) ((RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ M₁ (m ⊗ₜ[R] e₀ (u₁ + u₂))));rw [he,tmul_add,map_add,map_add,map_add,map_add,map_add,map_add,ih₁,ih₂]
 | add t₁ t₂ ih₁ ih₂ =>
  rw [map_add,map_add,map_add,map_add,map_add,map_add,ih₁,ih₂]
private lemma tor_change_one {R T S N B K F M:Type u}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  [AddCommGroup M] [Module R M]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B)
  (i:K →ₗ[R] F) (p:F →ₗ[R] M)
  (hi:Injective i) (hp:Surjective p)
  (q2:LinearMap.range i=LinearMap.ker p)
  (hSF:Subsingleton (torMod T (S ⊗[R] F) N 1)) :
  Nonempty (torMod R M B 1 ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] M) N 1)):=by
 have : Subsingleton (torMod R F B 1):=tor_succ_subsingleton_of_flat F B 0;obtain ⟨δR,hR1,_,hR3⟩:=tor_les_left i p hi hp q2 B
 have hδR_inj:Injective (δR 0) :=
  (injective_iff_map_eq_zero _).mpr fun x hx=>by
   obtain ⟨y,rfl⟩:=(hR3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
 have hδR_rng:LinearMap.range (δR 0)=LinearMap.ker (torMapLeft i B 0):=LinearMap.exact_iff.mp (hR1 0) |>.symm;let e1R:torMod R M B 1 ≃ₗ[R] LinearMap.ker (torMapLeft i B 0):=(LinearEquiv.ofInjective (δR 0) hδR_inj).trans (LinearEquiv.ofEq _ _ hδR_rng);have hiS:Injective (extMap (T:=T) (S:=S) i):=Module.Flat.lTensor_preserves_injective_linearMap i hi
 have hpS:Surjective (extMap (T:=T) (S:=S) p):=LinearMap.lTensor_surjective S hp
 have q0:LinearMap.range (extMap (T:=T) (S:=S) i)=LinearMap.ker (extMap (T:=T) (S:=S) p):=by
  ext x;exact (lTensor_exact S (LinearMap.exact_iff.mpr q2.symm) hp x).symm
 obtain ⟨δT,hT1,_,hT3⟩:=tor_les_left (extMap (T:=T) (S:=S) i) (extMap (T:=T) (S:=S) p)
  hiS hpS q0 N
 have hδT_inj:Injective (δT 0) :=
  (injective_iff_map_eq_zero _).mpr fun x hx=>by
   obtain ⟨y,rfl⟩:=(hT3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
 have hδT_rng:LinearMap.range (δT 0)=LinearMap.ker (torMapLeft (extMap (T:=T) (S:=S) i) N 0):=LinearMap.exact_iff.mp (hT1 0) |>.symm
 let e1T:torMod T (S ⊗[R] M) N 1 ≃ₗ[T]
   LinearMap.ker (torMapLeft (extMap (T:=T) (S:=S) i) N 0) :=
  (LinearEquiv.ofInjective (δT 0) hδT_inj).trans (LinearEquiv.ofEq _ _ hδT_rng)
 let eK:torMod R K B 0 ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] K) N 0) :=
  ((torZeroEquiv R K B).trans (extTensorEquiv e₀ K)).trans
   (resEquiv R T (torZeroEquiv T (S ⊗[R] K) N).symm)
 let eF:torMod R F B 0 ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] F) N 0) :=
  ((torZeroEquiv R F B).trans (extTensorEquiv e₀ F)).trans
   (resEquiv R T (torZeroEquiv T (S ⊗[R] F) N).symm)
 have hsq:∀ x:torMod R K B 0,
   (RestrictScalars.addEquiv R T _) (eF (torMapLeft i B 0 x))=torMapLeft (extMap (T:=T) (S:=S) i) N 0 ((RestrictScalars.addEquiv R T _) (eK x)):=fun x=>by
  apply (torZeroEquiv T (S ⊗[R] F) N).injective;rw [torZeroEquiv_naturality_left]
  change (torZeroEquiv T (S ⊗[R] F) N) ((torZeroEquiv T (S ⊗[R] F) N).symm
   ((RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ F (torZeroEquiv R F B (torMapLeft i B 0 x))))) =
   LinearMap.rTensor N (extMap (T:=T) (S:=S) i)
    ((torZeroEquiv T (S ⊗[R] K) N) ((torZeroEquiv T (S ⊗[R] K) N).symm
     ((RestrictScalars.addEquiv R T _) (extTensorEquiv e₀ K (torZeroEquiv R K B x)))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,torZeroEquiv_naturality_left];exact extTensorEquiv_natural e₀ i (torZeroEquiv R K B x)
 let q1:LinearMap.ker (torMapLeft i B 0) ≃ₗ[R]
   RestrictScalars R T (LinearMap.ker (torMapLeft (extMap (T:=T) (S:=S) i) N 0)) :=
  {
   toFun:=fun p=>⟨(RestrictScalars.addEquiv R T _) (eK p.1),by
    rw [LinearMap.mem_ker,← hsq p.1,LinearMap.mem_ker.mp p.2,map_zero,map_zero]⟩
   invFun:=fun q=>⟨eK.symm ((RestrictScalars.addEquiv R T _).symm q.1),by
    rw [LinearMap.mem_ker];apply eF.injective;apply (RestrictScalars.addEquiv R T _).injective;rw [map_zero,map_zero,hsq]
    have hq':(RestrictScalars.addEquiv R T _) (eK (eK.symm ((RestrictScalars.addEquiv R T _).symm q.1)))=q.1:=by
     rw [eK.apply_symm_apply];rfl
    rw [hq']
    exact LinearMap.mem_ker.mp q.2⟩
   map_add':=fun p₁ p₂=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (p₁.1+p₂.1))=(RestrictScalars.addEquiv R T _) (eK p₁.1)+(RestrictScalars.addEquiv R T _) (eK p₂.1)
    rw [map_add,map_add])
   map_smul':=fun r p=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (r•p.1))=algebraMap R T r•(RestrictScalars.addEquiv R T _) (eK p.1)
    rw [eK.map_smul];rfl)
   left_inv:=fun p=>Subtype.ext (eK.symm_apply_apply p.1)
   right_inv:=fun q=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (eK.symm ((RestrictScalars.addEquiv R T _).symm q.1)))=q.1
    rw [eK.apply_symm_apply];rfl) }
 exact ⟨(e1R.trans q1).trans (resEquiv R T e1T.symm)⟩
private lemma tor_change_succ {R T S N B K F M:Type u}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  [AddCommGroup M] [Module R M]
  (i:K →ₗ[R] F) (p:F →ₗ[R] M)
  (hi:Injective i) (hp:Surjective p)
  (q1:LinearMap.range i=LinearMap.ker p) (j : ℕ)
  (hSF1:Subsingleton (torMod T (S ⊗[R] F) N (j+1)))
  (hSF2:Subsingleton (torMod T (S ⊗[R] F) N (j+2)))
  (eIH:torMod R K B (j+1) ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] K) N (j+1))) :
  Nonempty (torMod R M B (j+2) ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] M) N (j+2))):=by
 have : Subsingleton (torMod R F B (j+1)):=tor_succ_subsingleton_of_flat F B j;have : Subsingleton (torMod R F B (j+2)):=tor_succ_subsingleton_of_flat F B (j+1);obtain ⟨δR,hR1,_,hR3⟩:=tor_les_left i p hi hp q1 B
 have hδR_bij:Bijective (δR (j+1)):=by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,fun y => ?_⟩
  ·
   obtain ⟨z,rfl⟩:=(hR3 (j+1) x).mp hx;rw [Subsingleton.elim z 0,map_zero]
  · exact (hR1 (j+1) y).mp (Subsingleton.elim _ 0)
 have hiS:Injective (extMap (T:=T) (S:=S) i):=Module.Flat.lTensor_preserves_injective_linearMap i hi;have hpS:Surjective (extMap (T:=T) (S:=S) p):=LinearMap.lTensor_surjective S hp
 have q0:LinearMap.range (extMap (T:=T) (S:=S) i)=LinearMap.ker (extMap (T:=T) (S:=S) p):=by
  ext x;exact (lTensor_exact S (LinearMap.exact_iff.mpr q1.symm) hp x).symm
 obtain ⟨δT,hT1,_,hT3⟩:=tor_les_left (extMap (T:=T) (S:=S) i) (extMap (T:=T) (S:=S) p)
  hiS hpS q0 N
 have hδT_bij:Bijective (δT (j+1)):=by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,fun y => ?_⟩
  ·
   obtain ⟨z,rfl⟩:=(hT3 (j+1) x).mp hx;rw [Subsingleton.elim z 0,map_zero]
  · exact (hT1 (j+1) y).mp (Subsingleton.elim _ 0)
 let eR:torMod R M B (j+2) ≃ₗ[R] torMod R K B (j+1):=LinearEquiv.ofBijective (δR (j+1)) hδR_bij;let eT:torMod T (S ⊗[R] M) N (j+2) ≃ₗ[T] torMod T (S ⊗[R] K) N (j+1):=LinearEquiv.ofBijective (δT (j+1)) hδT_bij;exact ⟨(eR.trans eIH).trans (resEquiv R T eT.symm)⟩
private noncomputable def baseChangeFree {R T S:Type u} [CommRing R] [CommRing T] [CommRing S]
  [Algebra R S] [Algebra T S] (r : ℕ) :
  (S ⊗[R] (Fin r→R)) ≃ₗ[T] (Fin r→S):=by
 let q0:(S ⊗[R] (Fin r→R)) →ₗ[R] (Fin r→S) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun g i=>g i•s
      map_add':=fun g₁ g₂=>by ext i;simp [add_smul]
      map_smul':=fun a g=>by ext i;simp [mul_smul] }
    map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro g;ext i;simp [smul_add]
    map_smul':=fun a s=>by apply LinearMap.ext;intro g;ext i;exact (smul_comm a (g i) s).symm }
 let fwd:(S ⊗[R] (Fin r→R)) →ₗ[T] (Fin r→S) :=
  {
   toFun:=q0
   map_add':=q0.map_add
   map_smul':=fun t x=>by
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s g =>
     ext i;change g i•(t•s)=t•(g i•s);rw [smul_comm]
    | add x₁ x₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let bwd:(Fin r→S) →ₗ[T] (S ⊗[R] (Fin r→R)) :=
  {
   toFun:=fun f => ∑ i:Fin r,f i ⊗ₜ[R] Pi.single i (1:R)
   map_add':=fun f₁ f₂=>by simp [add_tmul,Finset.sum_add_distrib]
   map_smul':=fun t f=>by simp [smul_tmul',Finset.smul_sum] }
 refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
 ·
  apply LinearMap.ext;intro f;ext j
  simp only [LinearMap.comp_apply,LinearMap.id_apply,bwd,fwd,q0,LinearMap.coe_mk,AddHom.coe_mk,
   map_sum,TensorProduct.lift.tmul,Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij;simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj;exact absurd (Finset.mem_univ j) hj
 ·
  apply LinearMap.ext;intro x
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul s g =>
   simp only [LinearMap.comp_apply,LinearMap.id_apply,bwd,fwd,q0,LinearMap.coe_mk,AddHom.coe_mk,TensorProduct.lift.tmul]
   have hg:g = ∑ i:Fin r,g i•Pi.single i (1:R):=by
    ext j;rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hij;simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj;exact absurd (Finset.mem_univ j) hj
   conv_rhs=>rw [hg]
   rw [TensorProduct.tmul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [smul_tmul]
  | add x₁ x₂ ih₁ ih₂ =>
   simp only [LinearMap.comp_apply,LinearMap.id_apply,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂]
private lemma tor_equiv_left {T A B N:Type u} [CommRing T]
  [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] [AddCommGroup N] [Module T N]
  (e:A ≃ₗ[T] B) (k : ℕ) :
  Nonempty (torMod T A N k ≃ₗ[T] torMod T B N k):=by
 let iso:ModuleCat.of T A ≅ ModuleCat.of T B:=e.toModuleIso;exact ⟨(((Tor (ModuleCat.{u} T) k).mapIso iso).app (ModuleCat.of T N)).toLinearEquiv⟩
lemma tor_change {R T S N B:Type u}
  [CommRing R] [IsNoetherianRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  (q0:∀ q : ℕ,Subsingleton (torMod T S N (q+1)))
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B) :
  ∀ (i : ℕ) (M:Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],Nonempty (torMod R M B i ≃ₗ[R] RestrictScalars R T (torMod T (S ⊗[R] M) N i))
 | 0,M,_,_,_ =>
  ⟨((torZeroEquiv R M B).trans (extTensorEquiv e₀ M)).trans
   (resEquiv R T (torZeroEquiv T (S ⊗[R] M) N).symm)⟩
 | 1,M,_,_,_=>by
  obtain ⟨r,f,hf⟩:=Module.Finite.exists_fin (R:=R) (M:=M)
  let p:(Fin r→R) →ₗ[R] M :=
   {
    toFun:=fun g => ∑ i:Fin r,g i•f i
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
  have hp:Surjective p:=fun m=>by
   have hm:m∈Submodule.span R (Set.range f):=hf▸Submodule.mem_top;rw [Submodule.mem_span_range_iff_exists_fun] at hm;obtain ⟨c,rfl⟩:=hm;exact ⟨c,rfl⟩
  let K:=LinearMap.ker p;have : Module.Finite R K:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K);have q1:LinearMap.range K.subtype=LinearMap.ker p:=Submodule.range_subtype K;obtain ⟨eT⟩:=tor_equiv_left (T:=T) (N:=N) (baseChangeFree (R:=R) (T:=T) (S:=S) r) 1
  have q3:Subsingleton (torMod T (S ⊗[R] (Fin r→R)) N 1):=by
   have : Subsingleton (torMod T (Fin r→S) N 1):=tor_vanish_finProduct q0 r 0;exact eT.toEquiv.subsingleton
  exact tor_change_one e₀ K.subtype p Subtype.val_injective hp q1 q3
 | j+2,M,_,_,_=>by
  obtain ⟨r,f,hf⟩:=Module.Finite.exists_fin (R:=R) (M:=M)
  let p:(Fin r→R) →ₗ[R] M :=
   {
    toFun:=fun g => ∑ i:Fin r,g i•f i
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
  have hp:Surjective p:=fun m=>by
   have hm:m∈Submodule.span R (Set.range f):=hf▸Submodule.mem_top;rw [Submodule.mem_span_range_iff_exists_fun] at hm;obtain ⟨c,rfl⟩:=hm;exact ⟨c,rfl⟩
  let K:=LinearMap.ker p;have : Module.Finite R K:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K);have q1:LinearMap.range K.subtype=LinearMap.ker p:=Submodule.range_subtype K;obtain ⟨eT1⟩:=tor_equiv_left (T:=T) (N:=N) (baseChangeFree (R:=R) (T:=T) (S:=S) r) (j+1);obtain ⟨eT2⟩:=tor_equiv_left (T:=T) (N:=N) (baseChangeFree (R:=R) (T:=T) (S:=S) r) (j+2)
  have q3:Subsingleton (torMod T (S ⊗[R] (Fin r→R)) N (j+1)):=by
   have : Subsingleton (torMod T (Fin r→S) N (j+1)):=tor_vanish_finProduct q0 r j;exact eT1.toEquiv.subsingleton
  have q2:Subsingleton (torMod T (S ⊗[R] (Fin r→R)) N (j+2)):=by
   have : Subsingleton (torMod T (Fin r→S) N (j+2)):=tor_vanish_finProduct q0 r (j+1);exact eT2.toEquiv.subsingleton
  obtain ⟨eIH⟩:=tor_change q0 e₀ (j+1) K;exact tor_change_succ K.subtype p Subtype.val_injective hp q1 j q3 q2 eIH
private lemma length_comparison {R A E M:Type u}
  [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
  [Algebra R A] [IsLocalHom (algebraMap R A)]
  [AddCommGroup E] [Module A E] [AddCommGroup M] [Module R M]
  (e:M ≃+ E) (q1:∀ (r:R) (x:M),e (r•x)=algebraMap R A r•e x)
  (q0:Module.length (ResidueField R) (ResidueField A)=1) :
  Module.length R M=Module.length A E:=by
 letI : Module R E:=Module.restrictScalars R A E
 haveI : IsScalarTower R A E:=IsScalarTower.restrictScalars R A E
 let q2:M ≃ₗ[R] E:={ e with map_smul':=q1 };rw [q2.length_eq];have h1:=IsLocalRing.length_restrictScalars R A E;rw [q0,mul_one] at h1;exact h1
private lemma diagonal_length {R T:Type u}
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
  [Algebra R T]
  (P Q:Ideal R) (Q₂ I:Ideal T) (hI:I=P.map (algebraMap R T)⊔Q₂)
  [IsLocalRing (T⧸I)]
  (Δ_list:List T)
  (π : T →+* R) (hπ_alg:∀ r:R,π (algebraMap R T r)=r)
  (hker_π : RingHom.ker π = ofList Δ_list)
  (hQ₂_le:Q₂ ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp π))
  (q6:∀ q∈Q,∃ d∈ofList Δ_list,Ideal.Quotient.mk Q₂ (algebraMap R T q)=Ideal.Quotient.mk Q₂ d)
  (hΔ_reg:KRegular T Δ_list)
  (q7:Module.Flat R (T⧸Q₂))
  (q8:∀ q : ℕ,Subsingleton (torMod T (T⧸Q₂) (T⧸ofList Δ_list) (q+1)))
  (q3:∀ r∈maximalIdeal R,algebraMap R T r∈maximalIdeal T)
  (q2:Surjective
   ((residue (T⧸I)).comp ((Ideal.Quotient.mk I).comp (algebraMap R T)))) :
  ∀ i : ℕ,Module.length R (torMod R (R⧸P) (R⧸Q) i)=Module.length (T⧸I) (KH (T⧸I) (T⧸I) (Δ_list.map (Ideal.Quotient.mk I)) i):=by
 intro i;let A:=T⧸I;let Δ : Ideal T:=ofList Δ_list;let S:=T⧸Q₂;let qS:T →+* S:=Ideal.Quotient.mk Q₂;let qA:T →+* A:=Ideal.Quotient.mk I;let fRS:R →+* S:=algebraMap R S
 let ψ : S →+* R⧸Q:=Ideal.Quotient.lift Q₂ ((Ideal.Quotient.mk Q).comp π) (fun t ht=>hQ₂_le ht)
 let πQ:(T ⧸ Δ) →+* R⧸Q:=Ideal.Quotient.lift Δ ((Ideal.Quotient.mk Q).comp π) (fun t ht=>by
  have ht0 : π t=0:=RingHom.mem_ker.mp (hker_π.symm▸ht)
  rw [RingHom.comp_apply,ht0,map_zero])
 have hψ_fRS:∀ r:R,ψ (fRS r)=Ideal.Quotient.mk Q r:=fun r=>by
  change Ideal.Quotient.mk Q (π (algebraMap R T r))=Ideal.Quotient.mk Q r;rw [hπ_alg]
 have hψ_qS:∀ t:T,ψ (qS t)=Ideal.Quotient.mk Q (π t):=fun _=>rfl
 let e₀ : RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) ≃ₗ[R] (R⧸Q):=by
  letI : Algebra T (R⧸Q):=((Ideal.Quotient.mk Q).comp π).toAlgebra
  let e₀_fwdT:(S ⊗[T] (T ⧸ Δ)) →ₗ[T] (R⧸Q) :=
   TensorProduct.lift
    {
     toFun:=fun s =>
      {
       toFun:=fun u => ψ s * πQ u
       map_add':=fun u₁ u₂=>by rw [map_add,mul_add]
       map_smul':=fun t u=>by
        change ψ s * πQ (Ideal.Quotient.mk Δ t*u)=Ideal.Quotient.mk Q (π t)*(ψ s * πQ u);rw [map_mul];change ψ s*(Ideal.Quotient.mk Q (π t) * πQ u)=_
        ring }
     map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro u;simp [map_add,add_mul]
     map_smul':=fun t s=>by
      apply LinearMap.ext;intro u;change ψ (qS t*s) * πQ u=Ideal.Quotient.mk Q (π t)*(ψ s * πQ u)
      rw [map_mul,hψ_qS];ring }
  let e₀_fwd:RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) →ₗ[R] (R⧸Q) :=
   {
    toFun:=fun x=>e₀_fwdT (RestrictScalars.addEquiv R T _ x)
    map_add':=fun x₁ x₂=>e₀_fwdT.map_add _ _
    map_smul':=fun r x=>by
     change e₀_fwdT (algebraMap R T r•RestrictScalars.addEquiv R T _ x)=r•e₀_fwdT (RestrictScalars.addEquiv R T _ x);rw [e₀_fwdT.map_smul];change Ideal.Quotient.mk Q (π (algebraMap R T r))*e₀_fwdT _=Ideal.Quotient.mk Q r*e₀_fwdT _
     rw [hπ_alg] }
  let e₀_bwd0:(R⧸Q) →+ (S ⊗[T] (T ⧸ Δ)) :=
   QuotientAddGroup.lift Q.toAddSubgroup
    {
     toFun:=fun r=>fRS r ⊗ₜ[T] (1:T ⧸ Δ)
     map_zero':=by rw [map_zero,zero_tmul]
     map_add':=fun r₁ r₂=>by rw [map_add,add_tmul] }
    (fun q hq=>by
     rw [AddMonoidHom.mem_ker];change qS (algebraMap R T q) ⊗ₜ[T] (1:T ⧸ Δ)=0;obtain ⟨d,hd,hqd⟩:=q6 q hq;rw [hqd]
     have h2:qS d ⊗ₜ[T] (1:T ⧸ Δ)=(1:S) ⊗ₜ[T] (d•(1:T ⧸ Δ)):=by
      have : qS d=d•(1:S):=by change qS d=qS d*1;rw [mul_one]
      rw [this,smul_tmul]
     rw [h2]
     have h3:d•(1:T ⧸ Δ)=0:=by
      change Ideal.Quotient.mk Δ d*1=0;rw [mul_one,Ideal.Quotient.eq_zero_iff_mem];exact hd
     rw [h3,tmul_zero])
  let e₀_bwd:(R⧸Q) →ₗ[R] RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) :=
   {
    toFun:=fun y=>(RestrictScalars.addEquiv R T _).symm (e₀_bwd0 y)
    map_add':=fun y₁ y₂=>e₀_bwd0.map_add y₁ y₂
    map_smul':=fun a y=>by
     obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y;apply (RestrictScalars.addEquiv R T _).injective;change fRS (a*r) ⊗ₜ[T] (1:T ⧸ Δ)=algebraMap R T a•(fRS r ⊗ₜ[T] (1:T ⧸ Δ))
     rw [smul_tmul',map_mul];rfl }
  refine LinearEquiv.ofLinearMap e₀_fwd e₀_bwd ?_ ?_
  ·
   apply LinearMap.ext;intro y;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y;change ψ (fRS r) * πQ 1=Ideal.Quotient.mk Q r;rw [hψ_fRS,map_one,mul_one]
  ·
   apply LinearMap.ext;intro x;apply (RestrictScalars.addEquiv R T _).injective;let x':S ⊗[T] (T ⧸ Δ):=RestrictScalars.addEquiv R T _ x;change e₀_bwd0 (e₀_fwdT x')=x'
   induction x' using TensorProduct.induction_on with
   | zero=>rw [map_zero,map_zero]
   | tmul s u =>
    obtain ⟨t₁,rfl⟩:=Ideal.Quotient.mk_surjective s;obtain ⟨t₂,rfl⟩:=Ideal.Quotient.mk_surjective u;change e₀_bwd0 (Ideal.Quotient.mk Q (π t₁)*Ideal.Quotient.mk Q (π t₂))=qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂;rw [← map_mul (Ideal.Quotient.mk Q)];change fRS (π t₁ * π t₂) ⊗ₜ[T] (1:T ⧸ Δ)=qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂
    have q15:algebraMap R T (π (t₁ * t₂)) - t₁ * t₂ ∈ Δ := by
     change _∈ofList Δ_list;rw [← hker_π,RingHom.mem_ker,map_sub,hπ_alg,sub_self]
    have q11:Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂)))=Ideal.Quotient.mk Δ (t₁ * t₂):=Ideal.Quotient.eq.mpr q15
    have hL:fRS (π t₁ * π t₂) ⊗ₜ[T] (1:T ⧸ Δ)=(1:S) ⊗ₜ[T] Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂))):=by
     rw [← map_mul π]
     have : fRS (π (t₁ * t₂))=algebraMap R T (π (t₁ * t₂))•(1:S):=by
      change qS (algebraMap R T (π (t₁ * t₂)))=qS (algebraMap R T (π (t₁ * t₂)))*1;rw [mul_one]
     rw [this,smul_tmul];congr 1;change Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂)))*1=_;rw [mul_one]
    have hR:qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂ = (1:S) ⊗ₜ[T] Ideal.Quotient.mk Δ (t₁ * t₂):=by
     have : qS t₁ = t₁ • (1:S):=by change qS t₁ = qS t₁ * 1;rw [mul_one]
     rw [this,smul_tmul];congr 1
    rw [hL,hR,q11]
   | add x₁ x₂ ih₁ ih₂=>rw [map_add,map_add,ih₁,ih₂]
 let qSA:S →+* A:=Ideal.Quotient.lift Q₂ qA (fun t ht =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm▸mem_sup_right ht))
 let qPA:(R⧸P) →+* A:=Ideal.Quotient.lift P (algebraMap R A) (fun r hr =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm▸mem_sup_left (mem_map_of_mem (algebraMap R T) hr)))
 let q5:(S ⊗[R] (R⧸P)) →ₗ[R] A :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun u=>qSA s*qPA u
      map_add':=fun u₁ u₂=>by rw [map_add,mul_add]
      map_smul':=fun r u=>by
       rw [Algebra.smul_def,RingHom.id_apply,Algebra.smul_def,map_mul];change qSA s*(algebraMap R A r*qPA u)=algebraMap R A r*(qSA s*qPA u)
       ring }
    map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro u;simp [map_add,add_mul]
    map_smul':=fun r s=>by
     apply LinearMap.ext;intro u;simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,Algebra.smul_def,map_mul];change (algebraMap R A r*qSA s)*qPA u=algebraMap R A r*(qSA s*qPA u)
     ring }
 let q12:(S ⊗[R] (R⧸P)) →ₗ[T] A :=
  {
   toFun:=q5
   map_add':=q5.map_add
   map_smul':=fun t x=>by
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s u =>
     change qSA (qS t*s)*qPA u=qA t*(qSA s*qPA u);rw [map_mul];change (qA t*qSA s)*qPA u=_;ring
    | add x₁ x₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let q10:A →ₗ[T] (S ⊗[R] (R⧸P)) :=
  Submodule.liftQ I
   {
    toFun:=fun t=>qS t ⊗ₜ[R] (1:R⧸P)
    map_add':=fun t₁ t₂=>by rw [map_add,add_tmul]
    map_smul':=fun t₁ t₂=>by
     change (t₁ • qS t₂) ⊗ₜ[R] (1:R⧸P)=t₁ • (qS t₂ ⊗ₜ[R] (1:R⧸P))
     rw [smul_tmul'] }
   (by
    rw [hI]
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro r hr;rw [mem_comap,LinearMap.mem_ker];change qS (algebraMap R T r) ⊗ₜ[R] (1:R⧸P)=0
     have : qS (algebraMap R T r)=r•(1:S):=by rw [Algebra.smul_def,mul_one];rfl
     rw [this,smul_tmul]
     have h0:r•(1:R⧸P)=0:=by
      rw [Algebra.smul_def,mul_one];exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
     rw [h0,tmul_zero]
    ·
     intro x hx;rw [LinearMap.mem_ker];change qS x ⊗ₜ[R] (1:R⧸P)=0
     rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_tmul])
 let eA:(S ⊗[R] (R⧸P)) ≃ₗ[T] A :=
  LinearEquiv.ofLinearMap q12 q10
   (by
    apply LinearMap.ext;intro a;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;change qSA (qS t)*qPA 1=qA t
    rw [map_one,mul_one];rfl)
   (by
    apply LinearMap.ext;intro x
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s u =>
     obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective s;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective u;change q10 (qA t*qA (algebraMap R T r))=qS t ⊗ₜ[R] Ideal.Quotient.mk P r;rw [← map_mul];change qS (t*algebraMap R T r) ⊗ₜ[R] (1:R⧸P)=qS t ⊗ₜ[R] Ideal.Quotient.mk P r;rw [map_mul]
     have : qS t*qS (algebraMap R T r)=r•qS t:=by rw [Algebra.smul_def,mul_comm];rfl
     rw [this,smul_tmul];congr 1;rw [Algebra.smul_def,mul_one];rfl
    | add x₁ x₂ ih₁ ih₂ =>
     simp only [LinearMap.comp_apply,LinearMap.id_apply,map_add] at ih₁ ih₂ ⊢
     rw [ih₁,ih₂])
 have q1:(maximalIdeal A).comap qA=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
 haveI : IsLocalHom (algebraMap R A):=by
  refine ⟨fun r hr => ?_⟩
  by_contra hnu
  have hrm:r∈maximalIdeal R:=(mem_maximalIdeal r).mpr hnu
  have ham:algebraMap R A r∈maximalIdeal A:=by
   change algebraMap R T r∈(maximalIdeal A).comap qA;rw [q1];exact q3 r hrm
  exact (mem_maximalIdeal (algebraMap R A r)).mp ham hr
 have hres_surj':Surjective (algebraMap (ResidueField R) (ResidueField A)):=fun y=>by
  obtain ⟨r,hr⟩:=q2 y;exact ⟨residue R r,hr⟩
 have q4:Module.length (ResidueField R) (ResidueField A)=1:=by
  let q14:ResidueField R ≃ₗ[ResidueField R] ResidueField A :=
   LinearEquiv.ofBijective (Algebra.linearMap (ResidueField R) (ResidueField A))
    ⟨(algebraMap (ResidueField R) (ResidueField A)).injective,hres_surj'⟩
  rw [← q14.length_eq,Module.length_eq_one]
 obtain ⟨e1⟩:=tor_change (R:=R) (T:=T) (S:=S) (N:=T ⧸ Δ) (B:=R⧸Q)
  q8 e₀ i (R⧸P)
 obtain ⟨e2⟩:=tor_equiv_left (T:=T) (N:=T ⧸ Δ) eA i;obtain ⟨e3⟩:=tor_koszul Δ_list hΔ_reg A i;obtain ⟨e4⟩:=kh_base_change (T:=T) (S:=A) (M:=A) Δ_list i
 let q13:torMod T (S ⊗[R] (R⧸P)) (T ⧸ Δ) i ≃ₗ[T]
   RestrictScalars T A (KH A A (Δ_list.map qA) i) :=
  (e2.trans e3).trans e4
 let q9:torMod R (R⧸P) (R⧸Q) i ≃+ KH A A (Δ_list.map qA) i :=
  (e1.toAddEquiv.trans (RestrictScalars.addEquiv R T _)).trans
   (q13.toAddEquiv.trans (RestrictScalars.addEquiv T A _))
 have q0:∀ (r:R) (x:torMod R (R⧸P) (R⧸Q) i),q9 (r•x)=algebraMap R A r•q9 x:=fun r x=>by
  change (RestrictScalars.addEquiv T A _) (q13 ((RestrictScalars.addEquiv R T _) (e1 (r•x))))=algebraMap R A r•(RestrictScalars.addEquiv T A _) (q13 ((RestrictScalars.addEquiv R T _) (e1 x)));rw [e1.map_smul];change (RestrictScalars.addEquiv T A _) (q13 (algebraMap R T r•(RestrictScalars.addEquiv R T _) (e1 x)))=_;rw [q13.map_smul];rfl
 exact length_comparison q9 q0 q4
private lemma dvr_diagonal
    {V:Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] (p:V) (hp:maximalIdeal V=span {p})
    (n : ℕ) (P Q:Ideal (IterPS V n)) [P.IsPrime] [Q.IsPrime]
    (hPQ:(P⊔Q).radical=maximalIdeal (IterPS V n))
    (hpQ:iterC V n p∉Q) :
    0 ≤ intersectionMultiplicity (IterPS V n) (IterPS V n⧸P) (IterPS V n⧸Q) ∧
    (ringKrullDim (IterPS (IterPS V n) n ⧸
      (P.map (iterMap (iterC V n) n)⊔Q.map (iterC (IterPS V n) n))) =
      (n:WithBot ℕ∞) →
      0 < intersectionMultiplicity (IterPS V n) (IterPS V n⧸P) (IterPS V n⧸Q)):=by
  let R:=IterPS V n;let T:=IterPS R n;let i₁ : R →+* T:=iterMap (iterC V n) n;let i₂ : R →+* T:=iterC R n;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂;let A:=T⧸I;let qA:T →+* A:=Ideal.Quotient.mk I;let S:=T⧸Q.map i₂;let qS:T →+* S:=Ideal.Quotient.mk (Q.map i₂);have : IsLocalRing (R⧸Q):=local_quot Q;have : IsAdicComplete (maximalIdeal (R⧸Q)) (R⧸Q):=complete_quotient Q
  obtain ⟨eT,heT_C,heT_var,heT_symm_C,heT_symm_var⟩:=iter_shift R n (fun j=>iterX V j) (fun j=>iterX_mem_max j)
  let Δ_list:List T:=(iterVars R n).map eT.symm;let Δ : Ideal T:=ofList Δ_list
  have hΔ_reg:KRegular T Δ_list:=KRegular_map_equiv eT.symm (iterVars R n)
    (iterVars_regular R n)
  let π : T →+* R:=(iterConst R n).comp eT.toRingHom
  have hπ_i₂ : ∀ r:R,π (i₂ r)=r:=fun r=>by
    change iterConst R n (eT (iterC R n r))=r;rw [heT_C,iterConst_C]
  have hπ_var:∀ j:Fin n,π (iterX R j)=iterX V j:=fun j=>by
    change iterConst R n (eT (iterX R j))=iterX V j;rw [heT_var,map_add,iterConst_X,zero_add,iterConst_C]
  have hπ_i₁ : ∀ r:R,π (i₁ r)=r:=by
    have q29 : π.comp i₁ = RingHom.id R:=by
      refine iter_ext (C:=V) (n:=n) (π.comp i₁) (RingHom.id R)
        (fun c=>by
          change π (iterMap (iterC V n) n (iterC V n c))=iterC V n c
          rw [iterMap_C];exact hπ_i₂ (iterC V n c))
        (fun j=>by
          change π (iterMap (iterC V n) n (iterX V j))=iterX V j
          rw [iterMap_X];exact hπ_var j)
        (fun j=>by
          change π (iterMap (iterC V n) n (iterX V j))∈maximalIdeal R
          rw [iterMap_X,hπ_var j];exact iterX_mem_max j)
    exact fun r=>RingHom.congr_fun q29 r
  have hker_π : RingHom.ker π = Δ := by
    ext t;rw [RingHom.mem_ker];change eT t∈RingHom.ker (iterConst R n)↔t∈ofList ((iterVars R n).map eT.symm);rw [ker_iterConst R n,← iterVars_ideal R n]
    have q32:ofList ((iterVars R n).map eT.symm)=(ofList (iterVars R n)).map eT.symm.toRingHom:=by
      rw [ofList,ofList,map_span];congr 1;ext y;simp
    rw [q32,mem_map_iff_of_surjective eT.symm.toRingHom eT.symm.surjective]
    exact ⟨fun ht=>⟨eT t,ht,eT.symm_apply_apply t⟩,fun ⟨u,hu,hut⟩=>by
      have hu':eT.symm u=t:=hut
      rw [← hu',eT.apply_symm_apply];exact hu⟩
  let eS:S ≃+* IterPS (R⧸Q) n:=iterQuotEquiv Q n;let fRS:R →+* S:=qS.comp i₁
  have q5:letI : Algebra R S:=fRS.toAlgebra;Module.Flat R S:=by
    letI : Algebra R S:=fRS.toAlgebra
    let gV:V →+* R⧸Q:=(Ideal.Quotient.mk Q).comp (iterC V n)
    have q8:gV p∈maximalIdeal (R⧸Q):=by
      have q25:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);change iterC V n p∈(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q);rw [q25];exact iterC_mem_max n (hp▸subset_span rfl)
    have q12:gV p≠0:=fun h0=>hpQ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    letI : Algebra R (IterPS (R⧸Q) n):=(iterMap gV n).toAlgebra
    have : Module.Flat R (IterPS (R⧸Q) n):=flat_iter_dvr gV p hp q8 q12 n
    have q30:∀ r:R,eS (algebraMap R S r)=algebraMap R (IterPS (R⧸Q) n) r:=by
      have heq:(eS.toRingHom.comp fRS)=iterMap gV n:=by
        refine iter_ext (C:=V) (n:=n) (eS.toRingHom.comp fRS) (iterMap gV n)
          (fun c=>by
            change eS (qS (i₁ (iterC V n c)))=iterMap gV n (iterC V n c);rw [iterMap_C,iterMap_C];change iterMap (Ideal.Quotient.mk Q) n (iterC R n (iterC V n c))=_
            rw [iterMap_C];rfl)
          (fun j=>by
            change eS (qS (i₁ (iterX V j)))=iterMap gV n (iterX V j);rw [iterMap_X,iterMap_X];change iterMap (Ideal.Quotient.mk Q) n (iterX R j)=_
            rw [iterMap_X])
          (fun j=>by
            change eS (qS (i₁ (iterX V j)))∈maximalIdeal (IterPS (R⧸Q) n)
            rw [show eS (qS (i₁ (iterX V j)))=iterX (R⧸Q) j from by
              change iterMap (Ideal.Quotient.mk Q) n (i₁ (iterX V j))=_
              rw [iterMap_X,iterMap_X]]
            exact iterX_mem_max j)
      exact fun r=>RingHom.congr_fun heq r
    exact flat_congr (RingEquiv.refl R) eS q30
  have q23:∀ q : ℕ,Subsingleton (torMod T S (T ⧸ Δ) (q+1)):=by
    have q27:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have q7:∀ j:Fin n,Ideal.Quotient.mk Q (iterX V j)∈maximalIdeal (R⧸Q):=fun j=>by
      change iterX V j∈(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q);rw [q27];exact iterX_mem_max j
    obtain ⟨eS_shift,heSs_C,_,heSs_symm_C,heSs_symm_var⟩:=iter_shift (R⧸Q) n (fun j=>Ideal.Quotient.mk Q (iterX V j)) q7
    have q6:∀ t:T,eS (qS (eT.symm t))=eS_shift.symm (eS (qS t)):=by
      have heq:(eS.toRingHom.comp qS).comp eT.symm.toRingHom=eS_shift.symm.toRingHom.comp (eS.toRingHom.comp qS):=by
        refine iter_ext (C:=R) (n:=n) _ _
          (fun r=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_C];change iterMap (Ideal.Quotient.mk Q) n (iterC R n r)=eS_shift.symm (iterMap (Ideal.Quotient.mk Q) n (iterC R n r))
            rw [iterMap_C,heSs_symm_C])
          (fun j=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_var,
              map_sub]
            change iterMap (Ideal.Quotient.mk Q) n (iterX R j) -
                iterMap (Ideal.Quotient.mk Q) n (iterC R n (iterX V j)) =
              eS_shift.symm (iterMap (Ideal.Quotient.mk Q) n (iterX R j))
            rw [iterMap_X,iterMap_C,heSs_symm_var])
          (fun j=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_var,
              map_sub]
            change iterMap (Ideal.Quotient.mk Q) n (iterX R j) -
                iterMap (Ideal.Quotient.mk Q) n (iterC R n (iterX V j)) ∈
              maximalIdeal (IterPS (R⧸Q) n)
            rw [iterMap_X,iterMap_C]
            exact (maximalIdeal (IterPS (R⧸Q) n)).sub_mem (iterX_mem_max j)
              (iterC_mem_max n (q7 j)))
      exact fun t=>RingHom.congr_fun heq t
    have q0:∀ m : ℕ,(iterVars R m).map (iterMap (Ideal.Quotient.mk Q) m)=iterVars (R⧸Q) m:=by
      intro m
      induction m with
      | zero=>rfl
      | succ m ihm =>
        simp only [iterVars,List.map_cons,List.map_map];congr 1
        · exact PowerSeries.map_X _
        · rw [← ihm,List.map_map]
          congr 1;funext x;change PowerSeries.map (iterMap (Ideal.Quotient.mk Q) m) (PowerSeries.C x)=PowerSeries.C (iterMap (Ideal.Quotient.mk Q) m x);exact PowerSeries.map_C (iterMap (Ideal.Quotient.mk Q) m) x
    have hΔS_eq : Δ_list.map qS=(iterVars (R⧸Q) n).map (eS_shift.symm.trans eS.symm):=by
      have h1:(iterVars R n).map (fun t=>eS (qS (eT.symm t)))=(iterVars (R⧸Q) n).map eS_shift.symm:=by
        rw [← q0 n,List.map_map]
        refine List.map_congr_left fun t _ => ?_
        exact q6 t
      calc Δ_list.map qS=(iterVars R n).map (fun t=>eS.symm (eS (qS (eT.symm t)))):=by
            simp only [Δ_list,List.map_map];refine List.map_congr_left fun t _ => ?_;simp
        _=((iterVars R n).map (fun t=>eS (qS (eT.symm t)))).map eS.symm:=by rw [List.map_map];rfl
        _=((iterVars (R⧸Q) n).map eS_shift.symm).map eS.symm:=by rw [h1]
        _=(iterVars (R⧸Q) n).map (eS_shift.symm.trans eS.symm):=by rw [List.map_map];rfl
    have q14:KRegular S (Δ_list.map qS):=by
      rw [hΔS_eq]
      exact KRegular_map_equiv (eS_shift.symm.trans eS.symm) (iterVars (R⧸Q) n)
        (iterVars_regular (R⧸Q) n)
    have q13:KRegular (R:=T) S Δ_list:=KRegular_map Δ_list S q14;intro q;obtain ⟨e⟩:=tor_koszul Δ_list hΔ_reg S (q+1);have : Subsingleton (KH T S Δ_list (q+1)):=kh_zero_regular Δ_list S q13 q;exact e.toEquiv.subsingleton
  have hi₁_loc:∀ r∈maximalIdeal R,i₁ r∈maximalIdeal T:=fun r hr =>
    iterMap_mem_max (fun c hc=>iterC_mem_max n hc) n hr
  have q3:I ≤ maximalIdeal T:=by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro r hr;exact hi₁_loc r (le_maximalIdeal ‹P.IsPrime›.ne_top hr)
    · rw [map_le_iff_le_comap]
      intro r hr;exact iterC_mem_max n (le_maximalIdeal ‹Q.IsPrime›.ne_top hr)
  have q2:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q3;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q2;have : IsLocalRing A:=local_quot I;have q1:(maximalIdeal A).comap qA=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
  have q4:Surjective ((residue A).comp (qA.comp i₁)):=by
    intro y;obtain ⟨a,rfl⟩:=residue_surjective y;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨r,hr⟩:=iter_residue_surj (C:=R) n (residue T t)
    refine ⟨r,?_⟩
    change residue A (qA (i₁ r))=residue A (qA t);rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← map_sub,← mem_comap,q1]
    have q18:i₁ r - i₂ r∈maximalIdeal T:=by
      have hΔ_le : Δ ≤ maximalIdeal T:=by
        change ofList Δ_list ≤ maximalIdeal T;rw [ofList,span_le];intro w hw;rw [Set.mem_setOf_eq,List.mem_map] at hw;obtain ⟨v,hv,rfl⟩:=hw;have q22:v∈maximalIdeal T:=iterVars_mem_max R n v hv
        by_contra hnu
        have hu:IsUnit (eT.symm v):=by
          by_contra h;exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
        have q33:IsUnit v:=by
          have:=hu.map eT.toRingHom;simpa using this
        exact (mem_maximalIdeal v).mp q22 q33
      exact hΔ_le (by rw [← hker_π,RingHom.mem_ker,map_sub,hπ_i₁,hπ_i₂,sub_self])
    have q24:i₂ r - t∈maximalIdeal T:=by
      rw [← residue_eq_zero_iff,map_sub];change ((residue T).comp (iterC R n)) r - residue T t=0;rw [hr,sub_self]
    have : i₁ r - t=(i₁ r - i₂ r)+(i₂ r - t):=by ring
    rw [this];exact (maximalIdeal T).add_mem q18 q24
  let Δ_A:List A := Δ_list.map qA
  have hΔ_A_len : Δ_A.length=n:=by simp [Δ_A,Δ_list,iterVars_length]
  have hΔ_A_max:∀ z ∈ Δ_A,z∈maximalIdeal A:=fun z hz=>by
    rw [List.mem_map] at hz;obtain ⟨w,hw,rfl⟩:=hz;rw [List.mem_map] at hw;obtain ⟨v,hv,rfl⟩:=hw;have q22:v∈maximalIdeal T:=iterVars_mem_max R n v hv
    have q21:eT.symm v∈maximalIdeal T:=by
      by_contra hnu
      have hu:IsUnit (eT.symm v):=by
        by_contra h;exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
      have q33:IsUnit v:=by
        have:=hu.map eT.toRingHom;simpa using this
      exact (mem_maximalIdeal v).mp q22 q33
    change eT.symm v∈(maximalIdeal A).comap qA;rw [q1];exact q21
  have hΔ_A_rad:(annihilator A A⊔ofList Δ_A).radical=maximalIdeal A:=by
    have q26:annihilator A A = ⊥ := by
      ext a;simp only [Module.mem_annihilator,Ideal.mem_bot]
      exact ⟨fun h=>by simpa using h 1,fun h x=>by rw [h,zero_smul]⟩
    rw [q26,bot_sup_eq]
    refine le_antisymm ?_ ?_
    · rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff,ofList,span_le]
      exact fun z hz=>hΔ_A_max z hz
    · intro a ha
      obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;have q20:t∈maximalIdeal T:=q1▸ha
      have hπt_max : π t∈maximalIdeal R:=by
        have q17:eT t∈maximalIdeal T:=by
          by_contra hnu
          have hu:IsUnit (eT t):=by
            by_contra h;exact hnu ((mem_maximalIdeal (eT t)).mpr h)
          have q31:IsUnit t:=by
            have:=hu.map eT.symm.toRingHom;simpa using this
          exact (mem_maximalIdeal t).mp q20 q31
        have q15:∀ m : ℕ,∀ f∈maximalIdeal (IterPS R m),iterConst R m f∈maximalIdeal R:=by
          intro m
          induction m with
          | zero=>exact fun f hf=>hf
          | succ m ihm =>
            intro f hf;exact ihm (PowerSeries.constantCoeff f) ((mem_ps_max f).mp hf)
        exact q15 n (eT t) q17
      rw [← hPQ] at hπt_max;obtain ⟨k,hk⟩:=hπt_max;rw [Submodule.mem_sup] at hk;obtain ⟨p',hp',q',hq',hpq⟩:=hk;let d:T:=t ^ k - (i₁ p'+i₂ q')
      have q19:d ∈ Δ := by
        rw [← hker_π,RingHom.mem_ker];dsimp only [d];rw [map_sub,map_add,map_pow,hπ_i₁,hπ_i₂,← hpq,sub_self]
      have hmap_Δ : ofList Δ_A = Δ.map qA:=by
        change ofList Δ_A=(ofList Δ_list).map qA;rw [ofList,ofList,map_span];congr 1;ext y;simp [Δ_A]
      refine ⟨k,?_⟩
      rw [hmap_Δ,← map_pow]
      have q35:qA (t ^ k)=qA d:=by
        dsimp only [d];rw [map_sub,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ hp')),Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq')),add_zero,sub_zero]
      rw [q35];exact mem_map_of_mem qA q19
  have hQ₂_le:Q.map i₂ ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp π):=by
    rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply,hπ_i₂];exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have q11:∀ q∈Q,∃ d∈ofList Δ_list,qS (i₁ q)=qS d:=fun q hq =>
    ⟨i₁ q - i₂ q,by change i₁ q - i₂ q ∈ Δ;rw [← hker_π,RingHom.mem_ker,map_sub,hπ_i₁,hπ_i₂,sub_self],by
      rw [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr (mem_map_of_mem i₂ hq),sub_zero]⟩
  have q16:∀ i : ℕ,Module.length R (torMod R (R⧸P) (R⧸Q) i)=Module.length A (KH A A Δ_A i) :=
    @diagonal_length R T _ _ _ _ _ _ i₁.toAlgebra P Q (Q.map i₂) I rfl ‹IsLocalRing A›
      Δ_list π hπ_i₁ hker_π hQ₂_le q11 hΔ_reg q5 q23 hi₁_loc q4
  obtain ⟨_,hchi_zero,hchi_pos⟩:=koszul_sign Δ_A hΔ_A_max A (Or.inl hΔ_A_rad)
  have q10:intersectionMultiplicity R (R⧸P) (R⧸Q)=koszulEuler A A Δ_A:=by
    unfold intersectionMultiplicity koszulEuler;rw [hΔ_A_len]
    rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (n+1))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [q16 i]
    · intro i hi
      simp only [Function.mem_support,ne_eq] at hi;rw [Finset.coe_range,Set.mem_Iio]
      by_contra hge
      push Not at hge
      have hgt : Δ_A.length < i:=by omega
      have : Subsingleton (KH A A Δ_A i):=kh_zero Δ_A i hgt
      have h0:Module.length R (torMod R (R⧸P) (R⧸Q) i)=0:=by
        rw [q16 i,Module.length_eq_zero]
      exact hi (by rw [h0];simp)
  rw [q10]
  refine ⟨?_, fun q28 => hchi_pos (by rw [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim, q28])⟩
  have hleA : supportDim A A ≤ (Δ_A.length : WithBot ℕ∞) := by
    rw [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim]
    exact dim_completed_tensor_upper (Λ := V) n P Q hPQ
  rcases hleA.lt_or_eq with hlt | heq
  · rw [hchi_zero hlt]
  · exact (hchi_pos heq).le
lemma dvr_positivity {V:Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] (p:V) (hp:maximalIdeal V=span {p})
  (n : ℕ) (P Q:Ideal (IterPS V n)) [P.IsPrime] [Q.IsPrime]
  (hPQ:(P⊔Q).radical=maximalIdeal (IterPS V n)) :
  ringKrullDim (IterPS V n⧸P)+ringKrullDim (IterPS V n⧸Q) ≤
   ringKrullDim (IterPS V n) ∧
  (ringKrullDim (IterPS V n⧸P)+ringKrullDim (IterPS V n⧸Q) =
   ringKrullDim (IterPS V n) →
   0 < intersectionMultiplicity (IterPS V n)
    (IterPS V n⧸P) (IterPS V n⧸Q)):=by
 have h1:=dim_dvr_tensor p hp n P Q hPQ
 refine ⟨h1.1,fun heq => ?_⟩
 obtain ⟨hor,hdimA⟩:=h1.2 heq
 rcases hor with hpP | hpQ
 ·
  have hQP:(Q⊔P).radical=maximalIdeal (IterPS V n):=by rwa [sup_comm]
  have heq':ringKrullDim (IterPS V n⧸Q)+ringKrullDim (IterPS V n⧸P) =
    ringKrullDim (IterPS V n):=by rw [add_comm];exact heq
  have hdimA':=((dim_dvr_tensor p hp n Q P hQP).2 heq').2;rw [interMult_comm];exact (dvr_diagonal p hp n Q P hQP hpP).2 hdimA'
 · exact (dvr_diagonal p hp n P Q hPQ hpQ).2 hdimA
end DiagonalTorAndPositivity
private lemma length_transport {R' R M' M:Type u}
  [CommRing R'] [CommRing R] [AddCommGroup M'] [Module R' M'] [AddCommGroup M] [Module R M]
  (e:R' ≃+* R) (f:M' ≃+ M) (q0:∀ (r:R') (x:M'),f (r•x)=e r•f x) :
  Module.length R' M'=Module.length R M:=by
 letI : Algebra R' R:=e.toRingHom.toAlgebra
 letI : Module R' M:=Module.restrictScalars R' R M
 haveI : IsScalarTower R' R M:=IsScalarTower.restrictScalars R' R M
 let fL:M' ≃ₗ[R'] M :=
  {
   toFun:=f
   invFun:=f.symm
   left_inv:=f.left_inv
   right_inv:=f.right_inv
   map_add':=f.map_add
   map_smul':=fun r x=>q0 r x }
 rw [fL.length_eq]
 exact Module.length_eq_of_surjective (S:=R') (R:=R) (M:=M) e.surjective
private lemma interMult_quot_transport {R' R:Type u}
  [CommRing R'] [IsNoetherianRing R'] [CommRing R]
  (e:R' ≃+* R) (P Q:Ideal R) :
  intersectionMultiplicity R' (R'⧸P.comap e.toRingHom) (R'⧸Q.comap e.toRingHom) =
  intersectionMultiplicity R (R⧸P) (R⧸Q):=by
 let P':Ideal R':=P.comap e.toRingHom;let Q':Ideal R':=Q.comap e.toRingHom
 letI : Algebra R' R:=e.toRingHom.toAlgebra
 let q6:R' ≃ₗ[R'] R :=
  {
   toFun:=e
   invFun:=e.symm
   left_inv:=e.left_inv
   right_inv:=e.right_inv
   map_add':=e.map_add
   map_smul':=fun r x=>by
    change e (r*x)=e r*e x
    rw [map_mul] }
 haveI : Module.Flat R' R:=Module.Flat.of_linearEquiv q6.symm
 have q2:∀ q : ℕ,Subsingleton (torMod R R (R⧸Q) (q+1)):=fun q=>tor_succ_subsingleton_of_flat (R:=R) (M:=R) (N:=R⧸Q) q
 have hQ_eq:Q'=Q.comap e.toRingHom:=rfl;let q1:(R'⧸Q') ≃+* (R⧸Q):=Ideal.quotientEquiv Q' Q e (Ideal.map_comap_of_surjective e.toRingHom e.surjective Q).symm
 let e₀_aux:RestrictScalars R' R (R⧸Q) ≃ₗ[R'] (R'⧸Q') :=
  {
   toFun:=fun x=>q1.symm (RestrictScalars.addEquiv R' R (R⧸Q) x)
   invFun:=fun y=>(RestrictScalars.addEquiv R' R (R⧸Q)).symm (q1 y)
   left_inv:=fun x=>by
    apply (RestrictScalars.addEquiv R' R (R⧸Q)).injective;simp
   right_inv:=fun y=>by simp
   map_add':=fun x₁ x₂=>by simp
   map_smul':=fun r x=>by
    have h1:∀ y:R⧸Q,q1.symm (e r•y)=r•q1.symm y:=fun y=>by
     obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective y;apply q1.injective;rw [q1.apply_symm_apply];change Ideal.Quotient.mk Q (e r)*Ideal.Quotient.mk Q a=q1 (Ideal.Quotient.mk Q' r*q1.symm (Ideal.Quotient.mk Q a));rw [map_mul,q1.apply_symm_apply];rfl
    exact h1 (RestrictScalars.addEquiv R' R (R⧸Q) x) }
 let e₀ : RestrictScalars R' R (R ⊗[R] (R⧸Q)) ≃ₗ[R'] (R'⧸Q'):=(resEquiv R' R (TensorProduct.lid R (R⧸Q))).trans e₀_aux
 haveI : Module.Finite R' (R'⧸P'):=Module.Finite.of_surjective (Ideal.Quotient.mkₐ R' P').toLinearMap Ideal.Quotient.mk_surjective
 let q0:(R'⧸P') ≃+* (R⧸P):=Ideal.quotientEquiv P' P e (Ideal.map_comap_of_surjective e.toRingHom e.surjective P).symm
 let eP_fwdR':(R ⊗[R'] (R'⧸P')) →ₗ[R'] (R⧸P) :=
  TensorProduct.lift
   {
    toFun:=fun r =>
     {
      toFun:=fun u=>Ideal.Quotient.mk P r*q0 u
      map_add':=fun u₁ u₂=>by rw [map_add,mul_add]
      map_smul':=fun a u=>by
       change Ideal.Quotient.mk P r*q0 (Ideal.Quotient.mk P' a*u)=Ideal.Quotient.mk P (e a)*(Ideal.Quotient.mk P r*q0 u);rw [map_mul];change Ideal.Quotient.mk P r*(Ideal.Quotient.mk P (e a)*q0 u)=_
       ring }
    map_add':=fun r₁ r₂=>by apply LinearMap.ext;intro u;simp [map_add,add_mul]
    map_smul':=fun a r=>by
     apply LinearMap.ext;intro u;change Ideal.Quotient.mk P (e a*r)*q0 u=Ideal.Quotient.mk P (e a)*(Ideal.Quotient.mk P r*q0 u)
     rw [map_mul,mul_assoc] }
 let q3:(R ⊗[R'] (R'⧸P')) →ₗ[R] (R⧸P) :=
  {
   toFun:=eP_fwdR'
   map_add':=eP_fwdR'.map_add
   map_smul':=fun r x=>by
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s u =>
     change Ideal.Quotient.mk P (r*s)*q0 u=Ideal.Quotient.mk P r*(Ideal.Quotient.mk P s*q0 u);rw [map_mul,mul_assoc]
    | add x₁ x₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let q4:(R⧸P) →ₗ[R] (R ⊗[R'] (R'⧸P')) :=
  Submodule.liftQ P
   {
    toFun:=fun r=>r ⊗ₜ[R'] (1:R'⧸P')
    map_add':=fun r₁ r₂=>add_tmul r₁ r₂ 1
    map_smul':=fun r₁ r₂=>by
     change (r₁ * r₂) ⊗ₜ[R'] (1:R'⧸P')=r₁ • (r₂ ⊗ₜ[R'] (1:R'⧸P'))
     rw [smul_tmul'];rfl }
   (fun r hr=>by
    rw [LinearMap.mem_ker];change r ⊗ₜ[R'] (1:R'⧸P')=0
    have hr':e.symm r∈P':=by
     change e (e.symm r)∈P;rwa [e.apply_symm_apply]
    have h1:r=e.symm r•(1:R):=by
     change r=e (e.symm r)*1;rw [mul_one,e.apply_symm_apply]
    rw [h1,smul_tmul]
    have h2:e.symm r•(1:R'⧸P')=0:=by
     change Ideal.Quotient.mk P' (e.symm r)*1=0;rw [mul_one,Ideal.Quotient.eq_zero_iff_mem];exact hr'
    rw [h2,tmul_zero])
 let eP:(R ⊗[R'] (R'⧸P')) ≃ₗ[R] (R⧸P) :=
  LinearEquiv.ofLinearMap q3 q4
   (by
    apply LinearMap.ext;intro y;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y;change Ideal.Quotient.mk P r*q0 1=Ideal.Quotient.mk P r
    rw [map_one,mul_one])
   (by
    apply LinearMap.ext;intro x
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul r u =>
     obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective u;change (r*e a) ⊗ₜ[R'] (1:R'⧸P')=r ⊗ₜ[R'] Ideal.Quotient.mk P' a
     have h1:r*e a=a•r:=by change r*e a=e a*r;ring
     rw [h1,smul_tmul];congr 1;change Ideal.Quotient.mk P' a*1=Ideal.Quotient.mk P' a;rw [mul_one]
    | add x₁ x₂ ih₁ ih₂=>simp only [map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂])
 have q7:∀ i : ℕ,Module.length R' (torMod R' (R'⧸P') (R'⧸Q') i)=Module.length R (torMod R (R⧸P) (R⧸Q) i):=fun i=>by
  obtain ⟨e1⟩:=tor_change (R:=R') (T:=R) (S:=R) (N:=R⧸Q) (B:=R'⧸Q')
   q2 e₀ i (R'⧸P')
  obtain ⟨e2⟩:=tor_equiv_left (T:=R) (N:=R⧸Q) eP i;let q5:torMod R' (R'⧸P') (R'⧸Q') i ≃+ torMod R (R⧸P) (R⧸Q) i:=(e1.toAddEquiv.trans (RestrictScalars.addEquiv R' R _)).trans e2.toAddEquiv
  refine length_transport e q5 fun r x => ?_
  change e2 (RestrictScalars.addEquiv R' R _ (e1 (r•x)))=e r•e2 (RestrictScalars.addEquiv R' R _ (e1 x));rw [e1.map_smul];change e2 (e r•RestrictScalars.addEquiv R' R _ (e1 x))=_;exact e2.map_smul (e r) _
 unfold intersectionMultiplicity
 refine finsum_congr fun i => ?_
 rw [q7 i]
noncomputable def powerSeriesMapEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    PowerSeries A ≃+* PowerSeries B where
  toFun := PowerSeries.map e.toRingHom
  invFun := PowerSeries.map e.symm.toRingHom
  left_inv f := by ext k; simp
  right_inv g := by ext k; simp
  map_mul' := map_mul _
  map_add' := map_add _
noncomputable def mvPowerSeriesIterEquiv (V : Type u) [CommRing V] :
    ∀ n : ℕ, MvPowerSeries (Fin n) V ≃+* IterPS V n
  | 0 => (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
  | n + 1 =>
    (MvPowerSeries.finSuccEquiv V n).toRingEquiv.trans
      (powerSeriesMapEquiv (mvPowerSeriesIterEquiv V n))
theorem powerSeries_primeSign
    (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] (n : ℕ)
    [IsRegularLocalRing (MvPowerSeries (Fin n) V)] :
    PrimeSign (MvPowerSeries (Fin n) V) := by
  intro P Q _ _ hfin
  let T := MvPowerSeries (Fin n) V
  obtain ⟨p, hp_irr⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hp : maximalIdeal V = Ideal.span {p} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp_irr
  have hPQ : (P ⊔ Q).radical = maximalIdeal T := by
    refine le_antisymm ?_ ?_
    · rw [← Ideal.IsPrime.radical (IsLocalRing.maximalIdeal.isMaximal T).isPrime]
      exact Ideal.radical_mono (sup_le (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top)
        (IsLocalRing.le_maximalIdeal ‹Q.IsPrime›.ne_top))
    · rw [Ideal.radical_eq_sInf, le_sInf_iff]
      intro r ⟨hPQr, hrPrime⟩
      let rp : PrimeSpectrum T := ⟨r, hrPrime⟩
      have _ : Module.Finite T (T ⧸ P) :=
        Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
      have _ : Module.Finite T (T ⧸ Q) :=
        Module.Finite.of_surjective (Submodule.mkQ Q) (Submodule.mkQ_surjective Q)
      have hrP : rp ∈ Module.support T (T ⧸ P) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_left.trans hPQr
      have hrQ : rp ∈ Module.support T (T ⧸ Q) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_right.trans hPQr
      have hrPQ : rp ∈ Module.support T ((T ⧸ P) ⊗[T] (T ⧸ Q)) :=
        mem_support_tensorProduct_of_mem hrP hrQ
      have hr_eq : rp = IsLocalRing.closedPoint T :=
        support_subset_closedPoint_of_isFiniteLength hfin hrPQ
      exact (congrArg PrimeSpectrum.asIdeal hr_eq).ge
  let R := IterPS V n
  let e : R ≃+* T := (mvPowerSeriesIterEquiv V n).symm
  have _ : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e.symm
  let P' : Ideal R := P.comap e.toRingHom
  let Q' : Ideal R := Q.comap e.toRingHom
  have _ : P'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have _ : Q'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hmax_comap : (maximalIdeal T).comap e.toRingHom = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective)
  have hPQ' : (P' ⊔ Q').radical = maximalIdeal R := by
    have hsup : P' ⊔ Q' = (P ⊔ Q).comap e.toRingHom := by
      ext x
      simp only [Ideal.mem_comap, Submodule.mem_sup, P', Q']
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨e a, ha, e b, hb, (map_add e a b).symm⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨e.symm a, by simpa using ha, e.symm b, by simpa using hb, ?_⟩
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hab]; rfl
    rw [hsup, ← Ideal.comap_radical, hPQ, hmax_comap]
  have hmapP : P'.map e.toRingHom = P :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective P
  have hmapQ : Q'.map e.toRingHom = Q :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective Q
  have hdP : ringKrullDim (R ⧸ P') = ringKrullDim (T ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv P' P e hmapP.symm)
  have hdQ : ringKrullDim (R ⧸ Q') = ringKrullDim (T ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Q' Q e hmapQ.symm)
  have hdR : ringKrullDim R = ringKrullDim T :=
    ringKrullDim_eq_of_ringEquiv e
  have hchi_eq :
      intersectionMultiplicity R (R ⧸ P') (R ⧸ Q') =
        intersectionMultiplicity T (T ⧸ P) (T ⧸ Q) :=
    interMult_quot_transport e P Q
  rw [← hchi_eq, ← hdP, ← hdQ, ← hdR]
  refine ⟨?_, (dvr_positivity p hp n P' Q' hPQ').2⟩
  by_cases hgQ : iterC V n p ∈ Q'
  · by_cases hgP : iterC V n p ∈ P'
    · let g : R := iterC V n p
      have hg_mem : g ∈ maximalIdeal R := iterC_mem_max n (hp ▸ subset_span rfl)
      have hg_ne : g ≠ 0 := fun h0 =>
        hp_irr.ne_zero (iterC_injective V n (h0.trans (map_zero _).symm))
      have hspan_eq : Ideal.span {g} = (maximalIdeal V).map (iterC V n) := by
        rw [hp, Ideal.map_span, Set.image_singleton]
      let k := V ⧸ maximalIdeal V
      let _ : Field k := Ideal.Quotient.field (maximalIdeal V)
      let eBar : (R ⧸ Ideal.span {g}) ≃+* IterPS k n :=
        (Ideal.quotEquivOfEq hspan_eq).trans (iterQuotEquiv (maximalIdeal V) n)
      have hRbar_reg : IsRegularLocalRing (R ⧸ Ideal.span {g}) :=
        IsRegularLocalRing.of_ringEquiv eBar.symm
      have hzero := vanish_common_parameter R g hg_mem hg_ne hRbar_reg
        P' Q' hgP hgQ hPQ'
      rw [hzero]
    · have hQP' : (Q' ⊔ P').radical = maximalIdeal R := by rwa [sup_comm]
      rw [interMult_comm (R ⧸ P') (R ⧸ Q')]
      exact (dvr_diagonal p hp n Q' P' hQP' hgP).1

  · exact (dvr_diagonal p hp n P' Q' hPQ' hgQ).1
end Serre
end

section
/-
Tor comparison for a surjective change of rings with Tor-independent right argument.
The proof uses the tensor and resolution machinery of the unramified case.
-/

open IsLocalRing Ideal TensorProduct CategoryTheory Limits MonoidalCategory Function

universe u

namespace Serre

private lemma exact_augmentation {S : Type u} [CommRing S]
    {N : ModuleCat.{u} S} (P : ProjectiveResolution N) :
    Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom := by
  rw [← ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero)]
  exact ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork

private noncomputable def extendComplex (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] :
    ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (R ⊗[S] X)
  map f := ModuleCat.ofHom (LinearMap.baseChange R f.hom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

private instance (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] :
    (extendComplex S R).Additive where
  map_add := fun {X Y g h} => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g.hom h.hom) x

private noncomputable def resolutionOver {S R N : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup N] [Module S N] (P : ProjectiveResolution (ModuleCat.of S N))
    (h : ∀ i, Subsingleton (torMod S R N (i+1))) :
    ProjectiveResolution (ModuleCat.of R (R ⊗[S] N)) := by
  let C := ((extendComplex S R).mapHomologicalComplex _).obj P.complex
  have hp (n : ℕ) : Module.Projective R (C.X n) := by
    have : Module.Projective S (P.complex.X n) :=
      ModuleCat.projective_of_module_projective (P := P.complex.X n)
    exact projective_baseChange
  let ε : C.X 0 →ₗ[R] (R ⊗[S] N) := LinearMap.baseChange R (P.π.f 0).hom
  have hs := (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
  have hex : Function.Exact (C.d 1 0).hom ε :=
    lTensor_exact R (exact_augmentation P) hs
  refine projectiveResolutionOfExact _ C hp ε (LinearMap.lTensor_surjective R hs)
    (fun x => (hex _).mpr ⟨x,rfl⟩) (fun x hx => (hex x).mp hx) ?_
  let F := (tensoringLeft (ModuleCat.{u} S)).obj (ModuleCat.of S R)
  let K := (F.mapHomologicalComplex _).obj P.complex
  intro i
  have he : K.ExactAt (i+1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (ModuleCat.isZero_iff_subsingleton.mpr (h i)).of_iso (P.isoLeftDerivedObj F (i+1)).symm
  rw [HomologicalComplex.exactAt_iff' K (i+2) (i+1) i (by simp) (by simp)] at he
  exact (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp he

private lemma restrict_length {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    (hs : Surjective (algebraMap S R)) (X : ModuleCat.{u} R) :
    Module.length S ((ModuleCat.restrictScalars (algebraMap S R)).obj X) = Module.length R X := by
  letI : Module S X := Module.restrictScalars S R X
  letI : IsScalarTower S R X := IsScalarTower.restrictScalars S R X
  have he : Module.length S X = Module.length R X := Module.length_eq_of_surjective hs
  exact he

set_option maxHeartbeats 800000 in
lemma tor_length_surjection {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N]
    (hs : Surjective (algebraMap S R)) (h : ∀ i, Subsingleton (torMod S R N (i+1))) (i : ℕ) :
    Module.length S (torMod S M N i) = Module.length R (torMod R M (R ⊗[S] N) i) := by
  let P := projectiveResolution (ModuleCat.of S N)
  let Q := resolutionOver P h
  let L := (tensoringLeft (ModuleCat.{u} S)).obj (ModuleCat.of S M)
  let L' := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)
  let U := ModuleCat.restrictScalars.{u} (algebraMap S R)
  let K := (L.mapHomologicalComplex _).obj P.complex
  let K' := (L'.mapHomologicalComplex _).obj Q.complex
  let e (n : ℕ) : U.obj (K'.X n) ≃ₗ[S] K.X n := by
    let φ := baseChangeTensorEquiv (M := M) (X := P.complex.X n) hs
    exact { φ.toAddEquiv with
      map_smul' := fun s t => by
        let v : M ⊗[R] (R ⊗[S] P.complex.X n) := t
        change φ ((algebraMap S R s) • v) = s • φ v
        rw [algebraMap_smul, map_smul] }
  let eK : (U.mapHomologicalComplex _).obj K' ≅ K :=
    HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) (fun j k _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      exact (baseChangeTensorEquiv_comm (M := M) hs (P.complex.d j k).hom t).symm)
  have hU : U.PreservesHomology := by
    have : PreservesFiniteLimits U := by unfold U; infer_instance
    have : PreservesFiniteColimits U := by unfold U; infer_instance
    infer_instance
  let f : U.obj (torMod R M (R ⊗[S] N) i) ≅ torMod S M N i :=
    U.mapIso (Q.isoLeftDerivedObj L' i) ≪≫ ((K'.sc i).mapHomologyIso U).symm ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) _ i).mapIso eK ≪≫
      (P.isoLeftDerivedObj L i).symm
  exact f.toLinearEquiv.symm.length_eq.trans (restrict_length hs _)

lemma interMult_surjection {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N]
    (hs : Surjective (algebraMap S R)) (h : ∀ i, Subsingleton (torMod S R N (i+1))) :
    intersectionMultiplicity S M N = intersectionMultiplicity R M (R ⊗[S] N) := by
  unfold intersectionMultiplicity
  congr 1
  ext i
  exact congrArg (fun a : ℕ∞ => (-1 : ℤ)^i * a.toNat) (tor_length_surjection (M := M) hs h i)

end Serre
end

end SerrePositiveModulesAux
