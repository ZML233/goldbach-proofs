import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSuccessorAmenability

/-! # 第一投影以下的原层基数截点

固定较小的无限界，取第一个无法在原层中单射到它的宏层高度。正前驱的
宏后继高度可在原层吸收新添的 ω 尾，因此所取的宏层为极限层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在原层 C 中，μ 是第一个无法单射进去 θ 的序数。 -/
structure Ra_cardinal_cut_d (k : M.Models KP) (C θ μ : M.Domain) : Prop where
  baseLimit : M.IsLimitOrdinal θ
  limit : M.IsLimitOrdinal μ
  baseMem : M.mem θ μ
  inside : M.mem μ C
  large : ∀ f, M.mem f C → ¬ M.IsSetInjectionFromTo (kp_pair_l k) f μ θ
  small : ∀ η, M.mem η μ →
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l k) f η θ

variable (k : M.Models KP) in
private set_predicate Ra_large_height_d / ra_large_height_m (ω C θ b) in M using k.1,(kp_pair_l k) :=
  ⟪∃ μ, Formula.satisfies_isOrdinalMultiplication_iff(μ,ω,b) ∧
    ¬ (∃ f ∈ C, Formula.satisfies_isInjectionFromTo_iff(f,μ,θ))⟫

private theoremₛ ja_cut_inclusion_l (Z : M.Models ZF) {A α C D E}
    (oa : M.IsOrdinal α) (lev : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C)
    (sub : M.MemberSubset D E) :
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D E := by
  let k := ZF.modelsKP Z
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq .newest (.bound 1)
    delta0 := deltaₛ .atom .. }
  let env : Env M 0 := ⟨Fin.elim0,fun _ => D⟩
  have sat y x : φ.toBinarySchema.denote env y x ↔ x = y := by
    simp only [φ,schema_read,Formula.satisfies_extensionalEq_iff_eq Z.1] <;> rfl
  obtain_dep ⟨f,fC,fn,read⟩ := ja_uniform_l Z oa lev dC eC φ env (fun i => i.elim0)
    (fun x xd => ⟨x,sub x xd,(sat x x).mpr rfl⟩)
  exact ⟨f,fC,fn0_function_l k fn,fun a b y ay by' =>
    ((sat y a).mp (read a y ay)).trans ((sat y b).mp (read b y by')).symm⟩

private theoremₛ ja_least_large_height_l (Z : M.Models ZF) {ω A α C β ρ θ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (ba : M.mem β α) (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) ρ ω β)
    (limθ : M.IsLimitOrdinal θ) (θC : M.mem θ C)
    (noρ : ∀ f, M.mem f C → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ) :
    ∃ b L μ, M.IsLimitOrdinal b ∧ M.MemberSubset b β ∧ Ja_value_d A b L ∧
      Ra_height_d μ L ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ := by
  classical
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have ob := oa.mem ba
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨σ,_,succ⟩ := KP.ordinal_successor_l k ob
  obtainₛ D, read := ⟪i ∈ σ | Ra_large_height_d(ω,C,θ,i)⟫
  obtain_dep ⟨b,bD,least⟩ := KP.mem_minimal_exists_d k
    ⟨β,(read β).mpr ⟨succ.predecessor_mem,ρ,mul,fun ⟨f,fc,hf⟩ => noρ f fc hf⟩⟩
  obtain_dep ⟨bs,μ,hμ,noμ⟩ := (read b).mp bD
  have bBound : b = β ∨ M.mem b β := ((succ b).mp bs).elim Or.inr
    (fun eq => Or.inl (Z.1.eq_of_same_members b β eq))
  have bβ : M.MemberSubset b β := bBound.elim (fun eq x hx => eq ▸ hx) (ob.transitive b)
  have ba' : M.mem b α := bBound.elim (fun eq => eq.symm ▸ ba) (oa.transitive β ba b)
  have ob' := oa.mem ba'
  have oμ := ZF.ordinalMultiplication_isOrdinal Z I ow ob' hμ
  obtain_dep ⟨L,lev⟩ := ja_value_exists_l K A b
  have lC := ja_value_mem_l K ba' lev hC
  have ht := ja_height_l Z hw ob' hμ lev
  obtain_dep ⟨V,vC,cut⟩ := ja_ordinal_part_l Z oa hC lC
  have μC : M.mem μ C := (Z.1.eq_of_same_members V μ fun x => (cut x).trans (ht x).symm) ▸ vC
  have earlier {a η} (ab : M.mem a b) (mη : M.IsOrdinalMultiplication I η ω a) :
      ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo I f η θ := by
    exact Classical.byContradiction fun absent =>
      least a ((read a).mpr ⟨(succ a).mpr (.inl (bβ a ab)),η,mη,absent⟩) ab
  have reject (sub : M.MemberSubset μ θ) : False :=
    (ja_cut_inclusion_l Z oa hC μC θC sub).elim fun f hf => noμ ⟨f,hf.1,hf.2⟩
  have θμ : M.mem θ μ := by
    rcases KP.ordinal_trichotomy_l k limθ.1 oμ with eq | lt | lt
    · exact (reject (fun x hx => eq.symm ▸ hx)).elim
    · exact lt
    · exact (reject (limθ.1.transitive μ lt)).elim
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  have lim : M.IsLimitOrdinal b := by
    rcases ob'.classify k.1 with empty | ⟨a,oa',s⟩ | lim
    · exact (((ZF.ordinalMultiplication_zero_iff Z I ow empty).mp hμ) θ θμ).elim
    · obtain_dep ⟨η,mη,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow oa' s).mp hμ
      have finish (lη : M.IsLimitOrdinal η) : False := by
        have ημ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
          (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I zero).mpr rfl⟩)
        obtain_dep ⟨f,fC,hf⟩ := ja_tail_into_l Z hw oa hC lη μC add
        obtain_dep ⟨g,gC,hg⟩ := earlier s.predecessor_mem mη
        obtain_dep ⟨j,jC,hj⟩ := ja_comp_inj_l Z oa hC μC (tr μ μC η ημ) θC fC gC hf hg
        exact noμ ⟨j,jC,hj⟩
      rcases oa'.classify k.1 with empty | ⟨c,oc,t⟩ | la
      · have η0 := (ZF.ordinalMultiplication_zero_iff Z I ow empty).mp mη
        have eq := ZF.ordinalAddition_empty_left Z I η0 ω ow μ add
        exact (reject (fun x hx => ra_limit_omega_l Z hw limθ x (eq ▸ hx))).elim
      · obtain_dep ⟨u,mu,sum⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow oc t).mp mη
        have ou := ZF.ordinalMultiplication_isOrdinal Z I ow oc mu
        exact (finish ((ZF.ordinalAddition_isNormalOrdinalFunction Z I ou).limit_value
          (hw.isLimitOrdinal k) sum)).elim
      · exact (finish ((ZF.ordinalMultiplication_isNormalOrdinalFunction Z I ow ⟨e,ew⟩).limit_value
          la mη)).elim
    · exact lim
  have limμ := (ZF.ordinalMultiplication_isNormalOrdinalFunction Z I ow ⟨e,ew⟩).limit_value lim hμ
  refine ⟨b,L,μ,lim,bβ,lev,ht,⟨limθ,limμ,θμ,μC,fun f fc hf => noμ ⟨f,fc,hf⟩,?_⟩⟩
  intro ξ ξμ
  have ξL := ((ht ξ).mp ξμ).1
  obtain_dep ⟨a,ab,W,lower,ξW⟩ := (ja_limit_l K lim lev ξ).mp ξL
  have oa' := lim.1.mem ab
  obtain_dep ⟨η,mη,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa'
  have oe := ZF.ordinalMultiplication_isOrdinal Z I ow oa' mη
  have ξη := (ja_height_l Z hw oa' mη lower ξ).mpr ⟨ξW,oμ.mem ξμ⟩
  obtain_dep ⟨f,fC,hf⟩ := earlier ab mη
  exact ja_restrict_injection_l Z oa hC fC (tr μ μC ξ ξμ) θC hf (oe.transitive ξ ξη)

/-- 投影真初段为极限宏层时，每个小编号界都在原层的某个后继基数截点以下。 -/
theoremₛ Ra_r1_d.hereditary_cardinal_cut_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S ξ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (lim : M.IsLimitOrdinal β) (ba : M.mem β α) (ξρ : M.mem ξ ρ) :
    ∃ b L μ θ, M.IsLimitOrdinal b ∧ M.MemberSubset b β ∧ Ja_value_d A b L ∧
      Ra_height_d μ L ∧ M.mem ξ θ ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have ξB := ((h.height ξ).mp ξρ).1
  obtain_dep ⟨a,ab,W,lower,ξW⟩ := (ja_limit_l K lim h.level ξ).mp ξB
  have oa' := lim.1.mem ab
  obtain_dep ⟨θ,mθ,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa'
  have ot := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) oa' mθ
  have ht := ja_height_l Z hw oa' mθ lower
  have ξθ := (ht ξ).mpr ⟨ξW,hρ.1.mem ξρ⟩
  obtain_dep ⟨V,vB,cut⟩ := ja_ordinal_part_l Z lim.1 h.level (ja_value_mem_l K ab lower h.level)
  have θB : M.mem θ B := (Z.1.eq_of_same_members V θ fun x => (cut x).trans (ht x).symm) ▸ vB
  have θρ := (h.height θ).mpr ⟨θB,ot⟩
  have cl := (ja_value_closed_l K oa' lower).1
  have lt : M.IsLimitOrdinal θ := by
    refine ⟨ot,⟨ξ,ξθ⟩,?_⟩
    intro x xθ
    obtain_dep ⟨y,oy,s⟩ := KP.ordinal_successor_l k (ot.mem xθ)
    exact ⟨y,(ht y).mpr ⟨rd_succ_closed_l k cl ((ht x).mp xθ).1 s,oy⟩,s.predecessor_mem⟩
  obtain_dep ⟨b,L,μ,lb,sub,lev,hL,card⟩ := ja_least_large_height_l Z hw oa hC ba h.index.2.2
    lt (h.initial θ θB) (fun f fc => hρ.no_small_injection_l Z hw oa hC hs
      (fun _ _ => Iff.rfl) θρ fc)
  exact ⟨b,L,μ,θ,lb,sub,lev,hL,ξθ,card⟩

end YesMetaZFC.SetTheory.InnerModel
