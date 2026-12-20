import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumHereditaryOmega
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd

/-! # 极限 Jensen 层中的实际传递闭包

较早的宏层包含以其中元素为取值的所有内部有限函数图。在包含该层的宏层中，
有界分离取出从给定集合经成员链可达的元素。链的长度由背景模型解释。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Ra_tc_chain_d / ra_tc_chain_m (W x n F) in M using e :=
  ⟪KP.n0_sat_l(n) ∧ Fn0_d(n,W,F) ∧
    (∃ o ∈ n, (∀ t ∈ o, ⊥) ∧ rd_entry0_sat_l(o,x,F)) ∧
    ∀ i ∈ n, ∀ j ∈ n, KP.succ0_sat_l(j,i) → ∀ u ∈ W, ∀ v ∈ W,
      rd_entry0_sat_l(i,u,F) → rd_entry0_sat_l(j,v,F) → v ∈ u⟫

private theoremₛ ra_tc_chain_delta_l {n} (W x l F : Term n) :
    (ra_tc_chain_m W x l F).IsDelta0 := by
  refine .conj (KP.n0_delta_l _) (.conj (fn0_delta_l ..)
    (.conj (.existsMem _ (.conj (.forallMem _ .falsum) (rd_entry0_delta_l ..))) ?_))
  exact .forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))

variable (e : Extensional M) in
private set_predicate Ra_tc_reach_d / ra_tc_reach_m (W x y) in M using e :=
  ⟪∃ n ∈ W, ∃ F ∈ W, Ra_tc_chain_d(W,x,n,F) ∧
    ∃ i ∈ n, KP.succ0_sat_l(n,i) ∧ rd_entry0_sat_l(i,y,F)⟫

private theoremₛ ra_tc_reach_delta_l {n} (W x y : Term n) :
    (ra_tc_reach_m W x y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ra_tc_chain_delta_l ..)
    (.existsMem _ (.conj (KP.succ0_delta_l ..) (rd_entry0_delta_l ..)))))

private theoremₛ ra_tc_append_l (Z : M.Models ZF) {ω W n F y}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (fn : Fn0_d n W F) (yW : M.mem y W) :
    ∃ m G, M.mem m ω ∧ M.SuccessorOf m n ∧ Fn0_d m W G ∧
      ∀ i v, Rd_entry_d i v G ↔ Rd_entry_d i v F ∨ (i = n ∧ v = y) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have f := fn0_function_l k fn
  obtain_dep ⟨m,G,mw,g,last⟩ := ZF.fseq_end_exists_l I Z hw nw f yW
  have rows := last.entries_l I Z.1 f.2.1
  obtain_dep ⟨a,b,cert⟩ := last
  have ea := cert.source.2.2.2.eq Z.1 g.2.1
  have eb := cert.prefix_sequence.2.2.2.eq Z.1 f.2.1
  subst a b
  exact ⟨m,G,mw,cert.length_successor,fn0_of_function_l k g,rows⟩

private theoremₛ ra_tc_reach_self_l (Z : M.Models ZF) {ω W x}
    (hw : M.IsOmega ω) (cl : Rd_closed_d W) (xW : M.mem x W) : Ra_tc_reach_d W x x := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨o,zero,ow⟩ := hw.1.1
  obtain_dep ⟨E,eW,empty⟩ := cl.exists_l k .diff xW xW xW
  have eo := Z.1.eq_of_empty_l (fun t ht => ((empty t).mp ht).2 ((empty t).mp ht).1) zero
  have oW : M.mem o W := eo ▸ eW
  have fn : Fn0_d o W o :=
    ⟨fun p hp => (zero p hp).elim,fun i hi => (zero i hi).elim,fun i hi => (zero i hi).elim⟩
  obtain_dep ⟨n,F,nw,sn,f,rows⟩ := ra_tc_append_l Z hw ow fn xW
  have first := (rows o x).mpr (.inr ⟨rfl,rfl⟩)
  have chain : Ra_tc_chain_d W x n F := by
    refine ⟨KP.n0_succ_l Z.1 (KP.n0_empty_l zero) sn,f,⟨o,sn.predecessor_mem,zero,first⟩,?_⟩
    intro i hin j hjn hij
    have eqi : i = o := ((sn i).mp hin).elim (fun h => (zero i h).elim) (Z.1.eq_of_same_members i o)
    have eqj : j = o := ((sn j).mp hjn).elim (fun h => (zero j h).elim) (Z.1.eq_of_same_members j o)
    subst i j
    exact (zero o hij.predecessor_mem).elim
  exact ⟨n,rd_succ_closed_l k cl oW sn,F,rd_finite_seq_mem_l Z hw cl xW nw (fn0_function_l k f),
    chain,o,sn.predecessor_mem,sn,first⟩

private theoremₛ ra_tc_reach_step_l (Z : M.Models ZF) {ω W x y z}
    (hw : M.IsOmega ω) (cl : Rd_closed_d W) (tr : M.TransitiveSet W)
    (reach : Ra_tc_reach_d W x y) (zy : M.mem z y) : Ra_tc_reach_d W x z := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨n,nW,F,_,chain,l,ln,sn,ly⟩ := reach
  have nw := KPi.n0_in_inductive_l K hw.1 chain.1
  have zW := tr y (chain.2.1.bound_l ly).2 z zy
  obtain_dep ⟨m,G,mw,sm,g,rows⟩ := ra_tc_append_l Z hw nw chain.2.1 zW
  have old {i v} (hin : M.mem i n) (iv : Rd_entry_d i v G) : Rd_entry_d i v F :=
    ((rows i v).mp iv).resolve_right (fun h => KP.mem_irrefl_d k n (h.1 ▸ hin))
  have next : Ra_tc_chain_d W x m G := by
    obtain_dep ⟨o,on,zero,ox⟩ := chain.2.2.1
    refine ⟨KP.n0_succ_l Z.1 chain.1 sm,g,
      ⟨o,(sm o).mpr (.inl on),zero,(rows o x).mpr (.inl ox)⟩,?_⟩
    intro i _ j jm ij u uW v vW iu jv
    rcases (sm j).mp jm with jn | eq
    · have hin := ((hw.isOrdinal k).mem nw).transitive j jn i ij.predecessor_mem
      exact chain.2.2.2 i hin j jn ij u uW v vW (old hin iu) (old jn jv)
    · have jn := Z.1.eq_of_same_members j n eq
      subst j
      have eqi := Structure.SuccessorOf.predecessor_eq Z.1
        (((hw.isOrdinal k).mem nw).mem ln) sn ij
      subst i
      have eqv := ((rows n v).mp jv).elim
        (fun h => (KP.mem_irrefl_d k n (chain.2.1.bound_l h).1).elim) And.right
      have equ := (fn0_function_l k chain.2.1).1.2 l u y (old ln iu) ly
      exact equ.symm ▸ eqv.symm ▸ zy
  exact ⟨m,rd_succ_closed_l k cl nW sm,G,rd_finite_seq_mem_l Z hw cl zW mw (fn0_function_l k g),
    next,n,sm.predecessor_mem,sm,(rows n z).mpr (.inr ⟨rfl,rfl⟩)⟩

private theoremₛ ra_tc_reach_min_l (Z : M.Models ZF) {W x y T}
    (reach : Ra_tc_reach_d W x y) (tr : M.TransitiveSet T) (xT : M.mem x T) : M.mem y T := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨n,_,F,_,chain,i,_,_,iy⟩ := reach
  have fn := fn0_function_l k chain.2.1
  let η : Env M 2 := ⟨Fin.cases F (fun _ => T), fun _ => x⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 3))) }
  have sat j : φ.denote η j ↔ ∀ v, Rd_entry_d j v F → M.mem v T := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l k.1,Formula.satisfies_mem_iff]
    rfl
  apply (sat i).mp ((KPi.models_iff_l.mp K).2 φ η ?_ i) y iy
  intro j ih
  apply (sat j).mpr
  intro v jv
  have jn := fn.input_mem_of_pairMember jv
  rcases (chain.1.mem_l jn).2.1 with empty | ⟨l,lj,succ⟩
  · obtain_dep ⟨o,_,zero,ox⟩ := chain.2.2.1
    have eq := Z.1.eq_of_empty_l zero empty
    exact fn.1.2 j x v (eq ▸ ox) jv ▸ xT
  · have ln := chain.1.1 j jn l lj
    obtain_dep ⟨u,uW,lu⟩ := fn.2.2 l ln
    exact tr u ((sat l).mp (ih l lj) u lu) v
      (chain.2.2.2 l ln j jn succ u uW v (fn.output_mem_of_pairMember jv) lu jv)

/-- 只要包含一个容纳 x 的较早 Jensen 宏层，实际传递闭包便可在原层内分离。 -/
private theoremₛ ja_tc_from_lower_l (Z : M.Models ZF) {ω A b B W x}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lev : Ja_value_d A b B)
    (wB : M.mem W B) (wTr : M.TransitiveSet W) (wCl : Rd_closed_d W) (xW : M.mem x W) :
    ∃ T, M.mem T B ∧ Tc_d x T := by
  let K := ZF.models_kpi_l Z
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_tc_reach_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ ra_tc_reach_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases W (fun _ => x), fun _ => x⟩
  have sat y : φ.toUnarySchema.denote η y ↔ Ra_tc_reach_d W x y := by
    simp only [φ,schema_read,ra_tc_reach_sat_l Z.1]
    rfl
  obtain_dep ⟨T,tB,cut⟩ := ja_separation_l Z ob lev wB φ η
    (Fin.cases wB (fun _ => ja_value_trans_l K lev W wB x xW))
  have read y := (cut y).trans (and_congr_right fun _ => sat y)
  refine ⟨T,tB,?_,(read x).mpr ⟨xW,ra_tc_reach_self_l Z hw wCl xW⟩,?_⟩
  · intro y yT z zy
    obtain ⟨yW,reach⟩ := (read y).mp yT
    exact (read z).mpr ⟨wTr y yW z zy,ra_tc_reach_step_l Z hw wCl wTr reach zy⟩
  · intro U uTr xU y yT
    exact ra_tc_reach_min_l Z ((read y).mp yT).2 uTr xU

theoremₛ ja_limit_tc_mem_l (Z : M.Models ZF) {ω A b B x}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal b) (lev : Ja_value_d A b B) (xB : M.mem x B) :
    ∃ T, M.mem T B ∧ Tc_d x T := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,ab,W,lower,xW⟩ := (ja_limit_l K lim lev x).mp xB
  exact ja_tc_from_lower_l Z hw lim.1 lev (ja_value_mem_l K ab lower lev)
    (ja_value_trans_l K lower) (ja_value_closed_l K (lim.1.mem ab) lower).1 xW

/-- 第一投影初段中的点，其实际传递闭包在原层内有投影以下的编号。 -/
theoremₛ Ra_r1_d.hereditary_mem_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (xB : M.mem x B) :
    ∃ T ξ f, M.mem T C ∧ Tc_d x T ∧ M.mem ξ ρ ∧ M.mem f C ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T ξ := by
  rcases h.index_cases_l Z hw oa hC hs hρ acc pC with eq | lim
  · subst ρ
    exact (h.hereditary_omega_iff_l Z hw oa hC hs hρ acc pC).mp xB
  · obtain_dep ⟨T,tB,tc⟩ := ja_limit_tc_mem_l Z hw lim h.level xB
    obtain_dep ⟨ξ,f,ξρ,fB,inj⟩ := h.set_small_l Z hw oa hC hs hρ acc pC tB
    exact ⟨T,ξ,f,h.initial T tB,tc,ξρ,h.initial f fB,inj⟩

end YesMetaZFC.SetTheory.InnerModel
