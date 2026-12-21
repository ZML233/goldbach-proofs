import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.BoundedJensenProgram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteFold
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer

/-! # 有界构造程序的序数编号 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_seq_label_d / ra_seq_label_m (E θ X J e ω n s z) in M using k.1 :=
  ⟪n ∈ ω ∧ ∃ l ∈ ω, ∃ H ∈ E, ∃ c ∈ θ, ∃ a ∈ X, Ra_ff_d(θ,X,J,e,n,l,s,H,c) ∧
    kpair0_sat_l(a,n,c) ∧ rd_entry0_sat_l(a,z,J)⟫

theoremₛ ra_seq_label_delta_l {d} (E θ X J e ω n s z : Term d) :
    (ra_seq_label_m E θ X J e ω n s z).IsDelta0 := by
  apply Formula.IsDelta0.conj (.mem ..)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_ff_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

theoremₛ Ra_seq_label_d.unique_l (Z : M.Models ZF) {E E' θ X J e ω n n' s s' z}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ)
    (a : Ra_seq_label_d E θ X J e ω n s z)
    (b : Ra_seq_label_d E' θ X J e ω n' s' z) : n = n' ∧ s = s' := by
  obtain_dep ⟨nw,l,_,H,_,c,_,p,_,fold,tag,pz⟩ := a
  obtain_dep ⟨_,l',_,H',_,c',_,q,_,fold',tag',qz⟩ := b
  have eq := inj.2 p q z pz qz
  subst q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  have eq := fold.1.eq Z.1 fold'.1
  subst l'
  exact ⟨rfl,fold.injective_l Z hw nw inj fold'⟩

theoremₛ ja_seq_label_l (Z : M.Models ZF) {ω A α C θ X J e n s}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (θC : M.mem θ C) (lim : M.IsLimitOrdinal θ) (zero : Num_d 0 e)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X θ θ)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ)
    (nw : M.mem n ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n θ) :
    ∃ z H, M.mem z θ ∧ M.mem H C ∧ ∀ E, M.mem H E →
      Ra_seq_label_d E θ X J e ω n s z := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have ωθ := ra_limit_omega_l Z hw lim
  obtain_dep ⟨l,H,c,fold⟩ := ra_ff_exists_l Z hw zero (ωθ e (num_mem_l Z.1 hw zero)) prod inj.1 nw
    (fn0_of_function_l k fn)
  obtain_dep ⟨l',nl,lw⟩ := hw.1.2 n nw
  have fl := fn0_function_l k fold.2.2.1
  have hC' := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 θC
    (Structure.SuccessorOf.eq Z.1 nl fold.1 ▸ lw) (fl.mono_target_l I (tr θ θC))
  have cθ := fl.output_mem_of_pairMember fold.2.2.2.2.1
  obtain_dep ⟨a,tag⟩ := I.total n c
  have aX := (prod a).mpr ⟨n,ωθ n nw,c,cθ,tag⟩
  obtain_dep ⟨z,zθ,az⟩ := inj.1.2.2 a aX
  exact ⟨z,H,zθ,hC',fun E hE => ⟨nw,l,Structure.SuccessorOf.eq Z.1 nl fold.1 ▸ lw,H,hE,c,cθ,a,aX,
    fold,tag,az⟩⟩

variable (k : M.Models KP) in
set_predicate Ra_bp_label_d / ra_bp_label_m (D E θ τ X J G e ω z x) in M using k,k.1 :=
  ⟪∃ n ∈ ω, ∃ m ∈ ω, ∃ i ∈ n, ∃ S ∈ E, ∃ L ∈ E, ∃ K ∈ E, ∃ a ∈ θ, ∃ b ∈ θ, ∃ c ∈ θ, ∃ p ∈ X, ∃ q ∈ X,
    Fn0_d(m,τ,L) ∧
    (∀ j ∈ m, ∃ u ∈ τ, ∃ v ∈ θ, rd_entry0_sat_l(j,u,L) ∧ rd_entry0_sat_l(u,v,G) ∧ rd_entry0_sat_l(j,v,K)) ∧
    Ra_seq_label_d(E,θ,X,J,e,ω,n,S,a) ∧ Ra_seq_label_d(E,θ,X,J,e,ω,m,K,b) ∧
    kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(p,c,J) ∧ kpair0_sat_l(q,i,c) ∧ rd_entry0_sat_l(q,z,J) ∧
    Ra_bp_row_d(D,E,n,m,S,L,i,x)⟫

theoremₛ ra_bp_label_delta_l {d} (D E θ τ X J G e ω z x : Term d) :
    (ra_bp_label_m D E θ τ X J G e ω z x).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (fn0_delta_l ..) <| .conj
    (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))) <|
    .conj (ra_seq_label_delta_l ..) <| .conj (ra_seq_label_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (ra_bp_row_delta_l ..)

theoremₛ Ra_bp_label_d.unique_l (Z : M.Models ZF) {D E E' θ τ X J G e ω z x y}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ)
    (trans : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G τ θ)
    (a : Ra_bp_label_d D E θ τ X J G e ω z x)
    (b : Ra_bp_label_d D E' θ τ X J G e ω z y) : x = y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨n,_,m,_,i,_,S,_,L,_,K,_,v,_,w,_,c,_,p,_,q,_,fn,comp,vs,wl,tag,pc,code,qz,row⟩ := a
  obtain_dep ⟨n',_,m',_,i',_,S',_,L',_,K',_,v',_,w',_,c',_,p',_,q',_,fn',comp',vs',wl',tag',pc',code',q'z,row'⟩ := b
  have eq := inj.2 q q' z qz q'z
  subst q'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
  have eq := inj.2 p p' _ pc pc'
  subst p'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  obtain ⟨rfl,rfl⟩ := vs.unique_l Z hw inj vs'
  obtain ⟨rfl,rfl⟩ := wl.unique_l Z hw inj wl'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,fold,_,_⟩ := wl
  have equiv j u : Rd_entry_d j u L ↔ Rd_entry_d j u L' := by
    have compare {P Q : M.Domain} (f : Fn0_d m τ P)
        (p : ∀ j, M.mem j m → ∃ a, M.mem a τ ∧ ∃ b, M.mem b θ ∧
          Rd_entry_d j a P ∧ Rd_entry_d a b G ∧ Rd_entry_d j b K)
        (q : ∀ j, M.mem j m → ∃ a, M.mem a τ ∧ ∃ b, M.mem b θ ∧
          Rd_entry_d j a Q ∧ Rd_entry_d a b G ∧ Rd_entry_d j b K)
        (ju : Rd_entry_d j u P) : Rd_entry_d j u Q := by
      have jm := (f.bound_l ju).1
      obtain_dep ⟨a,_,v,_,ja,av,jv⟩ := p j jm
      obtain_dep ⟨b,_,w,_,jb,bw,jw⟩ := q j jm
      have eq := (fn0_function_l k fold.2.1).1.2 j v w jv jw
      subst w
      have e := trans.2 a b v av bw
      have e' := (fn0_function_l k f).1.2 j a u ja ju
      exact (e.symm.trans e') ▸ jb
    exact ⟨compare fn comp comp',compare fn' comp' comp⟩
  have eq : L = L' := Z.1.eq_of_same_members L L' fun p => by
    constructor
    · intro hp
      obtain_dep ⟨x,y,tag⟩ := (fn0_function_l k fn).1.1 p hp
      obtain_dep ⟨q,key,hq⟩ := (equiv x y).mp ⟨p,tag,hp⟩
      exact (kpair_unique_l M Z.1 key tag) ▸ hq
    · intro hp
      obtain_dep ⟨x,y,tag⟩ := (fn0_function_l k fn').1.1 p hp
      obtain_dep ⟨q,key,hq⟩ := (equiv x y).mpr ⟨p,tag,hp⟩
      exact (kpair_unique_l M Z.1 key tag) ▸ hq
  subst L'
  exact row.unique_l Z row'

theoremₛ Ra_bp_label_d.congr_l (Z : M.Models ZF) {A D E θ τ X J G e ω z x}
    (h : Ra_bp_label_d A E θ τ X J G e ω z x) (tr : M.TransitiveSet E)
    (same : ∀ v, M.mem v E → (M.mem v A ↔ M.mem v D)) :
    Ra_bp_label_d D E θ τ X J G e ω z x := by
  obtain_dep ⟨n,nw,m,mw,i,in',S,sE,L,lE,K,kE,a,aθ,b,bθ,c,cθ,p,pX,q,qX,fn,comp,labelS,labelL,tag,pc,tag',qz,row⟩ := h
  exact ⟨n,nw,m,mw,i,in',S,sE,L,lE,K,kE,a,aθ,b,bθ,c,cθ,p,pX,q,qX,fn,comp,labelS,labelL,tag,pc,tag',qz,
    row.congr_l Z tr same⟩

/-- 对较低层的任意对象，构造在较高层内可核验的序数程序编号。 -/
theoremₛ ja_bounded_program_label_l (Z : M.Models ZF) {ω A α C β B θ τ X J G e x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (ob : M.IsOrdinal β) (hB : Ja_value_d A β B) (sub : M.MemberSubset B C)
    (βτ : M.MemberSubset β τ) (lim : M.IsLimitOrdinal θ) (θC : M.mem θ C)
    (zero : Num_d 0 e) (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X θ θ)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ)
    (leaf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G τ θ) (xB : M.mem x B) :
    ∃ z E, M.mem z θ ∧ M.mem E C ∧ M.TransitiveSet E ∧
      Ra_bp_label_d A E θ τ X J G e ω z x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  have natθ := ra_limit_omega_l Z hw lim
  obtain_dep ⟨n,m,S,L,i,E₀,nw,mw,in',sB,lB,fs,fl,eB,trE₀,row⟩ := ja_bounded_program_l Z hw ob hB xB
  have fL := fl.mono_target_l I βτ
  obtain_dep ⟨T,ft,composed⟩ := ZF.exists_compositionFunction Z I fL leaf.1
  have tC := rd_finite_seq_mem_l Z hw cl θC mw (ft.mono_target_l I (tr θ θC))
  have sθ := fs.mono_target_l I natθ
  obtain_dep ⟨a,H,aθ,hC',readS⟩ := ja_seq_label_l Z hw oa hC θC lim zero prod inj nw sθ
  obtain_dep ⟨b,V,bθ,vC,readT⟩ := ja_seq_label_l Z hw oa hC θC lim zero prod inj mw ft
  let Ls : List {u // M.mem u C} := [⟨S,sub S sB⟩,⟨L,sub L lB⟩,⟨T,tC⟩,⟨H,hC'⟩,⟨V,vC⟩]
  obtain_dep ⟨E,eC,trE,ext,inside⟩ := rd_finite_enclosed_l k cl (sub E₀ eB) trE₀ (Ls.map Subtype.val) (by
    intro u hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact ja_transitive_enclosure_l Z hC v.property)
  obtain_dep ⟨p,tag⟩ := I.total a b
  have pX := (prod p).mpr ⟨a,aθ,b,bθ,tag⟩
  obtain_dep ⟨c,cθ,pc⟩ := inj.1.2.2 p pX
  obtain_dep ⟨q,tag'⟩ := I.total i c
  have iθ := natθ i ((hw.isOrdinal k).transitive n nw i in')
  have qX := (prod q).mpr ⟨i,iθ,c,cθ,tag'⟩
  obtain_dep ⟨z,zθ,qz⟩ := inj.1.2.2 q qX
  have comp j (jm : M.mem j m) :
      ∃ u, M.mem u τ ∧ ∃ v, M.mem v θ ∧ Rd_entry_d j u L ∧ Rd_entry_d u v G ∧ Rd_entry_d j v T := by
    obtain_dep ⟨u,uτ,ju⟩ := fL.2.2 j jm
    obtain_dep ⟨v,vθ,uv⟩ := leaf.1.2.2 u uτ
    exact ⟨u,uτ,v,vθ,ju,uv,(composed j v).mpr ⟨jm,u,ju,uv⟩⟩
  exact ⟨z,E,zθ,eC,trE,n,nw,m,mw,i,in',S,inside S (by simp [Ls]),L,inside L (by simp [Ls]),
    T,inside T (by simp [Ls]),a,aθ,b,bθ,c,cθ,p,pX,q,qX,fn0_of_function_l k fL,comp,
    readS E (inside H (by simp [Ls])),readT E (inside V (by simp [Ls])),tag,pc,tag',qz,row.mono_l ext⟩

end YesMetaZFC.SetTheory.InnerModel
