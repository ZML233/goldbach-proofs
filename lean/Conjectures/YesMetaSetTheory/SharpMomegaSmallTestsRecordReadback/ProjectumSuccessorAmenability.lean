import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.BoundedProgramLabels
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.OrdinalSuccessorLabels
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSigmaDiagonal
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.MasterCodeProperAmenability

/-! # 第一投影排除正前驱的后继宏层

上一层的序数高度可为构造程序编号。原层通过有界核验统一求值，
其单值性与覆盖性同第一投影的对角分离冲突。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def pr_bp_eval_body_m : Formula 1 11 :=
  .conj (Formula.isTransitive (.bound 1))
    (ra_bp_label_m .newest (.bound 1) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2))

private theoremₛ pr_bp_eval_body_delta_l : pr_bp_eval_body_m.IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (ra_bp_label_delta_l ..)

private noncomputable def pr_bp_eval_m : Formula 1 9 :=
  .existsE (.existsE (.conj (pr_cut_m (.bound 1) .newest) (pr_base_m pr_bp_eval_body_m)))

private theoremₛ pr_bp_eval_closed_l : pr_bp_eval_m.FreeClosed :=
  ⟨pr_cut_closed_l _ _ rfl rfl,pr_base_closed_l _ ⟨Formula.isTransitive_freeClosed _ rfl,
    by balance [ra_bp_label_m_freeClosed, Eq.refl]⟩⟩

private theoremₛ pr_bp_eval_sigma1_l : Pr_sigma1_d pr_bp_eval_m :=
  .existsE (.existsE (.bounded (.conj (.cut ..) (.pure pr_bp_eval_body_delta_l))))

private theoremₛ pr_bp_eval_read_l (Z : M.Models ZF) {A α c C R}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 9) :
    Formula.satisfies η pr_bp_eval_m ↔ ∃ E, M.mem E C ∧ M.TransitiveSet E ∧
      Ra_bp_label_d A E (η.bound 2).val (η.bound 3).val (η.bound 4).val (η.bound 5).val
        (η.bound 6).val (η.bound 7).val (η.bound 8).val (η.bound 1).val (η.bound 0).val := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have tr := ja_value_trans_l K hC
  have row (E D : N.Domain) : Formula.satisfies ((η.push E).push D)
      (.conj (pr_cut_m (.bound 1) .newest) (pr_base_m pr_bp_eval_body_m)) ↔
      Ra_cut_d A E.val D.val ∧ M.TransitiveSet E.val ∧
        Ra_bp_label_d D.val E.val (η.bound 2).val (η.bound 3).val (η.bound 4).val (η.bound 5).val
          (η.bound 6).val (η.bound 7).val (η.bound 8).val (η.bound 1).val (η.bound 0).val := by
    rw [Formula.satisfies_conj_iff,pr_cut_term_sat_l I k hs tr,
      pr_base_sat_l I k hs tr _ _ pr_bp_eval_body_delta_l]
    simp only [pr_bp_eval_body_m,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
      ra_bp_label_sat_l k,pr_eval_l] <;> rfl
  simp only [pr_bp_eval_m,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨E,D,ok⟩
    obtain ⟨cut,trE,label⟩ := (row E D).mp ok
    exact ⟨E.val,E.property,trE,label.congr_l Z trE
      (fun v hv => ((ra_cut_iff_l.mp cut) v).trans (and_iff_right hv))⟩
  · rintro ⟨E,eC,trE,label⟩
    obtain_dep ⟨D,cut⟩ := ra_cut_exists_l k A E
    have dC := (ja_value_closed_l K oa hC).2 E eC D cut
    exact ⟨⟨E,eC⟩,⟨D,dC⟩,(row _ _).mpr ⟨cut,trE,label.congr_l Z trE
      (fun v hv => (((ra_cut_iff_l.mp cut) v).trans (and_iff_right hv)).symm)⟩⟩

/-- 具有正前驱的后继宏索引不可能是第一投影初段的宏索引。 -/
theoremₛ Ra_r1_d.no_positive_successor_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S γ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (og : M.IsOrdinal γ) (successor : M.SuccessorOf β γ)
    (γne : ∃ x, M.mem x γ) : False := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  obtain_dep ⟨θ,mul,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow og successor).mp h.index.2.2
  have lim : M.IsLimitOrdinal θ := by
    rcases og.classify k.1 with empty | ⟨δ,od,t⟩ | lg
    · obtain ⟨x,hx⟩ := γne
      exact (empty x hx).elim
    · obtain_dep ⟨η,prod,sum⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow od t).mp mul
      have oη := ZF.ordinalMultiplication_isOrdinal Z I ow od prod
      exact (ZF.ordinalAddition_isNormalOrdinalFunction Z I oη).limit_value (hw.isLimitOrdinal k) sum
    · exact (ZF.ordinalMultiplication_isNormalOrdinalFunction Z I ow ⟨e,ew⟩).limit_value lg mul
  have θρ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
    (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I zero).mpr rfl⟩)
  have θC := h.initial θ ((h.height θ).mp θρ).1
  obtain_dep ⟨τ,_,sτ⟩ := KP.ordinal_successor_l k lim.1
  have τC := rd_succ_closed_l k (ja_value_closed_l K oa hC).1 θC sτ
  have dominates := ZF.ordinalMultiplication_right_eq_or_mem Z I ow ⟨e,ew⟩ og mul
  have βτ : M.MemberSubset β τ := by
    intro x xβ
    rcases (successor x).mp xβ with xγ | same
    · exact (sτ x).mpr (.inl (dominates.elim (fun eq => eq ▸ xγ)
        (fun gθ => lim.1.transitive γ gθ x xγ)))
    · have γτ := dominates.elim (fun eq => eq.symm ▸ sτ.predecessor_mem)
        (fun gθ => (sτ γ).mpr (.inl gθ))
      exact (Z.1.eq_of_same_members x γ same).symm ▸ γτ
  have natθ := ra_limit_omega_l Z hw lim
  have ωC : M.mem ω C := by
    rcases KP.ordinal_trichotomy_l k ow lim.1 with eq | lt | lt
    · exact eq.symm ▸ θC
    · exact tr θ θC ω lt
    · exact (KP.mem_irrefl_d k θ (natθ θ lt)).elim
  obtain_dep ⟨X,J,xC,jC,prod,inj⟩ := ja_square_into_l Z hw oa hC lim θC
  obtain_dep ⟨G,gC,leaf⟩ := ja_ordinal_successor_injection_l Z hw oa hC lim sτ θC τC xC jC prod inj
  let η : Env N 7 := ⟨fun j => [⟨θ,θC⟩,⟨τ,τC⟩,⟨X,xC⟩,⟨J,jC⟩,⟨G,gC⟩,⟨e,tr ω ωC e ew⟩,⟨ω,ωC⟩].get j,
    fun _ => ⟨p,pC⟩⟩
  have read (z x : N.Domain) : Formula.satisfies ((η.push z).push x) pr_bp_eval_m ↔
      ∃ E, M.mem E C ∧ M.TransitiveSet E ∧ Ra_bp_label_d A E θ τ X J G e ω z.val x.val :=
    pr_bp_eval_read_l Z oa hC hs ((η.push z).push x)
  apply h.no_small_sigma1_surjection_l Z hw oa hC hs hρ acc pC θρ pr_bp_eval_sigma1_l pr_bp_eval_closed_l η
  · intro z x y _ zx zy
    obtain_dep ⟨E,_,_,left⟩ := (read z x).mp zx
    obtain_dep ⟨F,_,_,right⟩ := (read z y).mp zy
    exact Subtype.ext (left.unique_l Z hw inj leaf right)
  · intro x xB
    obtain_dep ⟨z,E,zθ,eC,trE,label⟩ :=
      ja_bounded_program_label_l Z hw oa hC h.index.1 h.level h.initial βτ lim θC zero prod inj leaf xB
    let t : N.Domain := ⟨z,tr θ θC z zθ⟩
    exact ⟨t,zθ,(read t x).mpr ⟨E,eC,trE,label⟩⟩

/-- 第一投影初段或者具有高度 ω，或者是一个极限宏层。 -/
theoremₛ Ra_r1_d.index_cases_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) : ρ = ω ∨ M.IsLimitOrdinal β := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  rcases h.index.1.classify k.1 with empty | ⟨γ,og,t⟩ | lim
  · obtain_dep ⟨e,_,ew⟩ := hw.1.1
    exact (((ZF.ordinalMultiplication_zero_iff Z I ow empty).mp h.index.2.2) e
      (ja_pr1_omega_l Z hw oa hC hρ e ew)).elim
  · by_cases ne : ∃ x, M.mem x γ
    · exact (h.no_positive_successor_l Z hw oa hC hs hρ acc pC og t ne).elim
    · obtain_dep ⟨θ,mul,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow og t).mp h.index.2.2
      have empty := (ZF.ordinalMultiplication_zero_iff Z I ow (fun x xγ => ne ⟨x,xγ⟩)).mp mul
      exact .inl (ZF.ordinalAddition_empty_left Z I empty ω ow ρ add)
  · exact .inr lim

/-- Zeman 1.2.3(a)。原层中定义的 Σ₁ 谓词在可接受结构的第一投影初段上可顺从。 -/
theoremₛ Ra_r1_d.sigma1_amenable_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C)
    {n} {φ : Formula 1 (n + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n)
    (test : ∀ q : {z // M.mem z C}, M.mem q.val B →
      (Formula.satisfies (η.push q) φ ↔ M.mem q.val D)) :
    Ra_closed_d D B := by
  rcases h.index_cases_l Z hw oa hC hs hρ acc pC with eq | lim
  · exact ja_omega_predicate_amenable_l Z hw h.index.1 h.level (eq ▸ h.index.2.2)
  · exact h.sigma1_amenable_at_limit_l Z hw oa hC hs hρ acc pC lim hφ cφ η test

/-- 第一主码在整个第一归约载体上可顺从。 -/
theoremₛ Ra_r1_d.master_amenable_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) :
    Ra_closed_d Q B := by
  rcases h.index_cases_l Z hw oa hC hs hρ acc pC with eq | lim
  · exact ja_omega_predicate_amenable_l Z hw h.index.1 h.level (eq ▸ h.index.2.2)
  · exact h.master_amenable_at_limit_l Z hw oa hC hs hρ acc pC lim

end YesMetaZFC.SetTheory.InnerModel
