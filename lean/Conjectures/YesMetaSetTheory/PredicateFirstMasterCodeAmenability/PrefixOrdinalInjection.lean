import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteFold
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # 相对 Jensen 真初段的层内序数编号

一个名字的有限序数支撑可以在其所在初段中列举。上一层把列的长度和折叠
末值压成一个序数，再用有界选择为每个初段元素选取一个名字编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ra_prefix_range_d / ra_prefix_range_m (p n s) in M :=
  ⟪(∀ x ∈ p, ∃ i ∈ n, rd_entry0_sat_l(i,x,s)) ∧
    (∀ i ∈ n, ∃ x ∈ p, rd_entry0_sat_l(i,x,s))⟫

private theoremₛ ra_prefix_range_delta_l {d} (p n s : Term d) :
    (ra_prefix_range_m p n s).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))

private theoremₛ Ra_prefix_range_d.read_l (k : M.Models KP) {p n θ s}
    (h : Ra_prefix_range_d p n s) (f : M.IsSetFunctionFromTo (kp_pair_l k) s n θ) (x : M.Domain) :
    M.mem x p ↔ ∃ i, Rd_entry_d i x s := by
  constructor
  · intro xp
    exact (h.1 x xp).imp fun i hi => hi.2
  · rintro ⟨i,ix⟩
    obtain_dep ⟨y,yp,iy⟩ := h.2 i (f.input_mem_of_pairMember ix)
    exact (f.1.2 i y x iy ix) ▸ yp

variable (k : M.Models KP) in
private set_predicate Ra_prefix_label_d / ra_prefix_label_m (U P θ X J e ω z x) in M using k,k.1 :=
  ⟪∃ p ∈ U, ∃ T ∈ U, ∃ W ∈ U, ∃ n ∈ ω, ∃ l ∈ ω, ∃ s ∈ U, ∃ H ∈ U, ∃ c ∈ θ, ∃ q ∈ X,
    Ra_si_name_d(P,T,W,p,x) ∧ Ra_prefix_range_d(p,n,s) ∧ Ra_ff_d(θ,X,J,e,n,l,s,H,c) ∧
    kpair0_sat_l(q,n,c) ∧ rd_entry0_sat_l(q,z,J)⟫

private theoremₛ ra_prefix_label_delta_l {d} (U P θ X J e ω z x : Term d) :
    (ra_prefix_label_m U P θ X J e ω z x).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_si_name_delta_l ..) <| .conj (ra_prefix_range_delta_l ..) <|
    .conj (ra_ff_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private theoremₛ Ra_prefix_label_d.injective_l (Z : M.Models ZF) {ω U P θ X J e z x y}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ)
    (a : Ra_prefix_label_d U P θ X J e ω z x)
    (b : Ra_prefix_label_d U P θ X J e ω z y) : x = y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨p,_,T,_,W,_,n,nw,l,_,s,_,H,_,c,_,q,_,name,range,fold,tag,qz⟩ := a
  obtain_dep ⟨p',_,T',_,W',_,n',_,l',_,s',_,H',_,c',_,q',_,name',range',fold',tag',q'z⟩ := b
  have eq := inj.2 q q' z qz q'z
  subst q'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  have eq := fold.1.eq Z.1 fold'.1
  subst l'
  have eq := fold.injective_l Z hw nw inj fold'
  subst s'
  have fs := fn0_function_l k fold.2.1
  have eq := Z.1.eq_of_same_members p p' (fun v => (range.read_l k fs v).trans (range'.read_l k fs v).symm)
  subst p'
  exact ra_si_name_unique_l Z hw name name'

/-- 非零宏初段到自身序数高度的单射图属于包含该初段与其高度的相对层。 -/
theoremₛ ja_prefix_ordinal_injection_l (Z : M.Models ZF) {ω A α C β U θ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (ob : M.IsOrdinal β) (hU : Ja_value_d A β U) (uC : M.mem U C) (θC : M.mem θ C)
    (lim : M.IsLimitOrdinal θ) (height : Ra_height_d θ U) :
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U θ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have trC := ja_value_trans_l K hC
  have trU := ja_value_trans_l K hU
  have clU := (ja_value_closed_l K ob hU).1
  have θU x (hx : M.mem x θ) := ((height x).mp hx).1
  have natθ := ra_limit_omega_l Z hw lim
  have ωC : M.mem ω C := by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with eq | lt | lt
    · exact eq.symm ▸ θC
    · exact trC θ θC ω lt
    · exact (KP.mem_irrefl_d k θ (natθ θ lt)).elim
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  have eC := trC ω ωC e ew
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A U
  have pC := (ja_value_closed_l K oa hC).2 U uC P cut
  obtain_dep ⟨X,J,xC,jC,prod,inj⟩ := ja_square_into_l Z hw oa hC lim θC
  have total x (xu : M.mem x U) : ∃ z, M.mem z θ ∧ Ra_prefix_label_d U P θ X J e ω z x := by
    obtain_dep ⟨p,pu,⟨m,mw,small⟩,ord,T,tU,W,wU,name⟩ := ra_si_name_cover_l Z hw ob hU xu
    have name' := name.congr_l Z (fun v hv =>
      (((ra_cut_iff_l.mp cut) v).trans (and_iff_right (trU T tU v hv))).symm)
    obtain_dep ⟨n,s,nw,_,bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw small
    have f := bij.1.1
    have range : Ra_prefix_range_d p n s :=
      ⟨bij.2,fun i hi => (f.2.2 i hi).imp fun v hv => hv⟩
    have fθ := f.mono_target_l I fun v vp => (height v).mpr ⟨trU p pu v vp,ord v vp⟩
    have su := rd_finite_seq_mem_l Z hw clU xu nw (fθ.mono_target_l I θU)
    obtain_dep ⟨l,H,c,fold⟩ := ra_ff_exists_l Z hw zero (natθ e ew) prod inj.1 nw (fn0_of_function_l k fθ)
    obtain_dep ⟨l',nl,lw⟩ := hw.1.2 n nw
    have lw' := Structure.SuccessorOf.eq Z.1 nl fold.1 ▸ lw
    have fH := fn0_function_l k fold.2.2.1
    have hU' := rd_finite_seq_mem_l Z hw clU xu lw' (fH.mono_target_l I θU)
    have cr := fH.output_mem_of_pairMember fold.2.2.2.2.1
    obtain_dep ⟨q,tag⟩ := I.total n c
    have qX := (prod q).mpr ⟨n,natθ n nw,c,cr,tag⟩
    obtain_dep ⟨z,zθ,qz⟩ := inj.1.2.2 q qX
    exact ⟨z,zθ,p,pu,T,tU,W,wU,n,nw,l,lw',s,su,H,hU',c,cr,q,qX,name',range,fold,tag,qz⟩
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ra_prefix_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ra_prefix_label_delta_l .. }
  let η : Env M 7 := ⟨fun j => [U,P,θ,X,J,e,ω].get j,fun _ => e⟩
  have read z x : φ.toBinarySchema.denote η z x ↔ Ra_prefix_label_d U P θ X J e ω z x := by
    simp only [φ,schema_eval,ra_prefix_label_sat_l k]
    rfl
  obtain_dep ⟨f,fC,fn,hf⟩ := ja_uniform_l Z oa hC uC θC φ η
    (Fin.cases uC (Fin.cases pC (Fin.cases θC (Fin.cases xC (Fin.cases jC (Fin.cases eC
      (Fin.cases ωC (fun j => j.elim0))))))))
    (fun x xu => (total x xu).imp fun z hz => ⟨hz.1,(read z x).mpr hz.2⟩)
  exact ⟨f,fC,fn0_function_l k fn,fun x y z xz yz =>
    ((read z x).mp (hf x z xz)).injective_l Z hw inj ((read z y).mp (hf y z yz))⟩

/-- 任意真初段中的集合在上一层中单射进严格低于上一层高度的序数。 -/
theoremₛ ja_prefix_set_small_l (Z : M.Models ZF) {ω A α B ρ β U W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hB : Ja_value_d A α B) (height : Ra_height_d ρ B)
    (ob : M.IsOrdinal β) (hU : Ja_value_d A β U) (uB : M.mem U B) (wU : M.mem W U) :
    ∃ ξ f, M.mem ξ ρ ∧ M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W ξ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have trU := ja_value_trans_l K hU
  have clU := (ja_value_closed_l K ob hU).1
  obtain_dep ⟨ξ,ξB,hξ⟩ := ja_ordinal_part_l Z oa hB uB
  obtain_dep ⟨θ,oθ,hθ⟩ := KP.ordinal_part_l k trU
  have eq := Z.1.eq_of_same_members ξ θ fun x => (hξ x).trans (hθ x).symm
  have oξ : M.IsOrdinal ξ := eq.symm ▸ oθ
  have lim : M.IsLimitOrdinal ξ := by
    refine ⟨oξ,?_,?_⟩
    · obtain_dep ⟨E,eU,empty⟩ := clU.exists_l k .diff wU wU wU
      exact ⟨E,(hξ E).mpr ⟨eU,Structure.IsOrdinal.of_no_members
        (fun x xe => ((empty x).mp xe).2 ((empty x).mp xe).1)⟩⟩
    · intro x xx
      obtain_dep ⟨y,oy,s⟩ := KP.ordinal_successor_l k (oξ.mem xx)
      exact ⟨y,(hξ y).mpr ⟨rd_succ_closed_l k clU ((hξ x).mp xx).1 s,oy⟩,s.predecessor_mem⟩
  obtain_dep ⟨G,gB,inj⟩ := ja_prefix_ordinal_injection_l Z hw oa hB ob hU uB ξB lim hξ
  have wB := (ja_value_trans_l K hB) U uB W wU
  obtain_dep ⟨f,fB,fn⟩ := ja_restrict_injection_l Z oa hB gB wB ξB inj (trU W wU)
  exact ⟨ξ,f,(height ξ).mpr ⟨ξB,oξ⟩,fB,fn⟩

/-- 极限宏层中的每个集合都有量值严格低于该层序数高度的层内单射。 -/
theoremₛ ja_limit_set_small_l (Z : M.Models ZF) {ω A α B ρ W}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (hB : Ja_value_d A α B)
    (height : Ra_height_d ρ B) (wB : M.mem W B) :
    ∃ ξ f, M.mem ξ ρ ∧ M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W ξ := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨β,ba,U,hU,wU⟩ := (ja_limit_l K lim hB W).mp wB
  exact ja_prefix_set_small_l Z hw lim.1 hB height (lim.1.mem ba) hU (ja_value_mem_l K ba hU hB) wU

end YesMetaZFC.SetTheory.InnerModel
