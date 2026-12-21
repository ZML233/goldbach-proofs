import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild

/-! # 相对 Jensen 层中的有界构造程序

把局部构造证明写成实际有限的规则列和叶标签列。叶标签一定严格小于
所在宏层的索引，因为标签所指的 Jensen 初段本身是这一层的成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_bp_row_d / ra_bp_row_m (A E n m S L i x) in M using k,k.1 :=
  ⟪i ∈ n ∧ ∃ T ∈ E, ∃ F ∈ T, ∃ R ∈ E, ∃ t ∈ E, ∃ X ∈ E, ∃ η ∈ E, ∃ Q ∈ E, ∃ h ∈ T, ∃ c ∈ T,
    Ra_si_trace_d(A,n,m,S,L,T,F,R,t,X,η,Q) ∧ Ra_si_row_d(F,R,i,h,c,x)⟫

theoremₛ ra_bp_row_delta_l {d} (A E n m S L i x : Term d) :
    (ra_bp_row_m A E n m S L i x).IsDelta0 := by
  apply Formula.IsDelta0.conj (.mem ..)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_si_trace_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_triple0_delta_l ..)))

/-- 编号与叶表固定时，结果不依赖推导和核验集合的选择。 -/
theoremₛ Ra_bp_row_d.unique_l (Z : M.Models ZF) {A E E' n m S L i x y : M.Domain}
    (h : Ra_bp_row_d A E n m S L i x)
    (h' : Ra_bp_row_d A E' n m S L i y) : x = y := by
  obtain_dep ⟨hi,T,_,F,_,R,_,t,_,X,_,η,_,Q,_,h,_,c,_,trace,row⟩ := h
  obtain_dep ⟨_,T',_,F',_,R',_,t',_,X',_,η',_,Q',_,h',_,c',_,trace',row'⟩ := h'
  exact ra_si_value_unique_l Z trace trace' hi row row'

/-- 有界证书只读取核验集合内的谓词。 -/
theoremₛ Ra_bp_row_d.congr_l (Z : M.Models ZF) {A D E n m S L i x}
    (h : Ra_bp_row_d A E n m S L i x) (tr : M.TransitiveSet E)
    (same : ∀ v, M.mem v E → (M.mem v A ↔ M.mem v D)) :
    Ra_bp_row_d D E n m S L i x := by
  obtain_dep ⟨hi,T,tE,F,fT,R,rE,t,ht,X,xE,η,eE,Q,qE,h,hT,c,cT,trace,row⟩ := h
  exact ⟨hi,T,tE,F,fT,R,rE,t,ht,X,xE,η,eE,Q,qE,h,hT,c,cT,
    ⟨ra_pc_congr_l Z trace.1 (fun v vT => same v (tr T tE v vT)),trace.2⟩,row⟩

theoremₛ Ra_bp_row_d.mono_l {A E U n m S L i x}
    (h : Ra_bp_row_d A E n m S L i x) (sub : M.MemberSubset E U) :
    Ra_bp_row_d A U n m S L i x := by
  obtain_dep ⟨hi,T,tE,F,fT,R,rE,t,ht,X,xE,η,eE,Q,qE,h,hT,c,cT,trace,row⟩ := h
  exact ⟨hi,T,sub T tE,F,fT,R,sub R rE,t,sub t ht,X,sub X xE,η,sub η eE,Q,sub Q qE,h,hT,c,cT,trace,row⟩

/-- 每个宏层元素都有一份只含低于宏索引的序数叶的内部程序。 -/
theoremₛ ja_bounded_program_l (Z : M.Models ZF) {ω A α C x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (xC : M.mem x C) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ n m S L i E, M.mem n ω ∧ M.mem m ω ∧ M.mem i n ∧ M.mem S C ∧ M.mem L C ∧
      M.IsSetFunctionFromTo I S n ω ∧ M.IsSetFunctionFromTo I L m α ∧
      M.mem E C ∧ M.TransitiveSet E ∧ Ra_bp_row_d A E n m S L i x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  have nt b (bw : M.mem b ω) := ja_natural_mem_l Z hC xC ((nat b).mp ((hw'.eq_l Z.1 hw).symm ▸ bw))
  obtain_dep ⟨B,m,L,par,mw,lC,ls,_,_⟩ := ra_pc_param_decreasing_l Z hw oa hC xC
  obtain_dep ⟨_,c,T,tC,F,fT,h,hT,cert,finF,root,leaves⟩ := par
  have below : M.MemberSubset B α := by
    intro b bB
    obtain_dep ⟨_,r,rF,leaf⟩ := (leaves b).mp bB
    obtain_dep ⟨U,uT,ob,hU⟩ := leaf.value_l Z cert rF
    have uC := tr T tC U uT
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
    · have same := ja_value_unique_l K (eq ▸ hU) hC
      exact (KP.mem_irrefl_d k C (same ▸ uC)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k U (ja_value_mono_l K (ob.transitive α lt) hC hU U uC)).elim
  obtain ⟨_,cT,_,_,_⟩ := cert.at_l root
  obtain_dep ⟨b,bw,small⟩ := finF
  obtain_dep ⟨n,R,nw,_,enumerates⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) bw small
  have rC := rd_finite_seq_mem_l Z hw cl xC nw
    (enumerates.1.1.mono_target_l I (fun p hp => tr T tC p (cert.trans F fT p hp)))
  obtain_dep ⟨p,pF,tag⟩ := root
  obtain_dep ⟨i,in',ip⟩ := enumerates.2 p pF
  have row : Ra_si_row_d F R i h c x := ⟨p,pF,ip,tag⟩
  obtain_dep ⟨S,t,X,η,Q,tw,fn,trace⟩ := ra_si_trace_exists_l Z hw nw mw cert enumerates ls leaves
  have sC := rd_finite_seq_mem_l Z hw cl xC nw (fn.mono_target_l I nt)
  obtain ⟨x'C,ηC,qC⟩ := rd_nat_square_mem_l Z hw tr cl nt tw trace.2.1
  let Ls : List {u // M.mem u C} := [⟨T,tC⟩,⟨R,rC⟩,⟨t,nt t tw⟩,⟨X,x'C⟩,⟨η,ηC⟩,⟨Q,qC⟩]
  obtain_dep ⟨E,eC,trE,_,inside⟩ := rd_finite_enclosed_l k cl tC cert.trans (Ls.map Subtype.val) (by
    intro u hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact ja_transitive_enclosure_l Z hC v.property)
  exact ⟨n,m,S,L,i,E,nw,mw,in',sC,lC,fn,ls.1.1.mono_target_l I below,eC,trE,
    in',T,inside T (by simp [Ls]),F,fT,R,inside R (by simp [Ls]),t,inside t (by simp [Ls]),
    X,inside X (by simp [Ls]),η,inside η (by simp [Ls]),Q,inside Q (by simp [Ls]),h,hT,c,cT,trace,row⟩

end YesMetaZFC.SetTheory.InnerModel
