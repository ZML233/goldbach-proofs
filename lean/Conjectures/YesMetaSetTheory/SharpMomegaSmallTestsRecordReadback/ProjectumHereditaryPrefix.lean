import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSuccessorAmenability

/-! # 第一投影初段中的小传递容器和原层子集

高度 ω 时，用内部有限集合得到层内编号图。极限宏层中的编号来自更早的
Jensen 层。把原层子集编码为较小序数的子集，可以在初段内解码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 高度为 ω 时，任一层内集合都有同层的有限编号图。 -/
private theoremₛ ja_omega_set_small_l (Z : M.Models ZF) {ω A β B W}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (level : Ja_value_d A β B)
    (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) ω ω β)
    (height : Ra_height_d ω B) (wB : M.mem W B) :
    ∃ ξ f, M.mem ξ ω ∧ M.mem f B ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W ξ := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain ⟨V, rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have wV : M.mem W V := (ja_rank_bound_l Z hw ob mul level rank).1 W wB
  have finiteW := ZF.v_omega_member_finite_l Z hw rank wV
  have numbering := finiteW
  obtain_dep ⟨ξ, ξω, f, inj⟩ := numbering
  have ξB := ((height ξ).mp ξω).1
  have finiteξ : Finite_d I ω ξ :=
    ⟨ξ, ξω, ZF.exists_inclusionInjection Z I (fun _ hx => hx)⟩
  obtainₛ P, prod := ⟪W × ξ⟫ using I
  have finiteP := ZF.finite_product_l I Z hw finiteW finiteξ prod
  have components (p : M.Domain) (pf : M.mem p f) :
      ∃ x y, M.mem x W ∧ M.mem y ξ ∧ KPair_d M p x y := by
    obtain_dep ⟨x, y, tag⟩ := inj.1.1.1 p pf
    have row : M.PairMember I x y f := ⟨p, tag, pf⟩
    exact ⟨x, y, inj.1.input_mem_of_pairMember row, inj.1.output_mem_of_pairMember row, tag⟩
  have graphInProduct : M.MemberSubset f P := by
    intro p pf
    obtain_dep ⟨x, y, xW, yξ, tag⟩ := components p pf
    exact (prod p).mpr ⟨x, xW, y, yξ, tag⟩
  have finiteF := ZF.finite_subset_l I Z finiteP graphInProduct
  have trans := ja_value_trans_l K level
  have closed := (ja_value_closed_l K ob level).1
  have inside : M.MemberSubset f B := by
    intro p pf
    obtain_dep ⟨x, y, xW, yξ, tag⟩ := components p pf
    have xB := trans W wB x xW
    have yB := trans ξ ξB y yξ
    exact closed .opair x y x xB yB xB p (rd_opair_value_l Z.1 tag)
  exact ⟨ξ, f, ξω, rd_finite_mem_l Z hw closed wB finiteF inside, inj⟩

/-- 第一投影初段中的集合都有初段内的单射，值域在投影以下。 -/
theoremₛ Ra_r1_d.set_small_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (wB : M.mem W B) :
    ∃ ξ f, M.mem ξ ρ ∧ M.mem f B ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W ξ := by
  rcases h.index_cases_l Z hw oa hC hs hρ acc pC with eq | lim
  · subst ρ
    exact ja_omega_set_small_l Z hw h.index.1 h.level h.index.2.2 h.height wB
  · exact ja_limit_set_small_l Z hw lim h.level h.height wB

/-- 第一投影初段中的点属于一个层内传递集，其小编号图也在同一初段。 -/
theoremₛ Ra_r1_d.hereditary_enclosure_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (xB : M.mem x B) :
    ∃ T ξ f, M.mem T B ∧ M.TransitiveSet T ∧ M.mem x T ∧ M.mem ξ ρ ∧ M.mem f B ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T ξ := by
  obtain_dep ⟨T, tB, trans, xT⟩ := ja_transitive_enclosure_l Z h.level xB
  obtain_dep ⟨ξ, f, ξρ, fB, inj⟩ := h.set_small_l Z hw oa hC hs hρ acc pC tB
  exact ⟨T, ξ, f, tB, trans, xT, ξρ, fB, inj⟩

/-- 用小编号把原层子集化为序数子集。编号和解码都在相应层内执行。 -/
theoremₛ ja_bounded_subset_of_ordinal_descent_l (Z : M.Models ZF) {A α C b B ξ W D f}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal b) (hB : Ja_value_d A b B)
    (bC : M.MemberSubset B C) (ξB : M.mem ξ B) (wB : M.mem W B) (fB : M.mem f B)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W ξ)
    (dC : M.mem D C) (sub : M.MemberSubset D W)
    (descend : ∀ U, M.mem U C → M.MemberSubset U ξ → M.mem U B) :
    M.mem D B := by
  have ξC := bC ξ ξB
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let env : Env M 2 := ⟨Fin.cases D (fun _ => f), fun _ => f⟩
  have image z : φ.toUnarySchema.denote env z ↔
      ∃ y, M.mem y D ∧ Rd_entry_d y z f := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨U, uC, cut⟩ := ja_separation_l Z oa hC ξC φ env
    (Fin.cases dC (fun _ => bC f fB))
  have membership z : M.mem z U ↔
      M.mem z ξ ∧ ∃ y, M.mem y D ∧ Rd_entry_d y z f :=
    (cut z).trans (and_congr_right fun _ => image z)
  have uB := descend U uC (fun z hz => ((membership z).mp hz).1)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let env' : Env M 2 := ⟨Fin.cases U (fun _ => f), fun _ => f⟩
  have preimage y : ψ.toUnarySchema.denote env' y ↔
      ∃ z, M.mem z U ∧ Rd_entry_d y z f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨E, eB, read⟩ := ja_separation_l Z ob hB wB ψ env'
    (Fin.cases uB (fun _ => fB))
  have eq : E = D := by
    apply Z.1.eq_of_same_members
    intro y
    refine ((read y).trans (and_congr_right fun _ => preimage y)).trans ⟨?_, ?_⟩
    · rintro ⟨_, z, zU, yz⟩
      obtain_dep ⟨_, x, xD, xz⟩ := (membership z).mp zU
      exact inj.2 x y z xz yz ▸ xD
    · intro yD
      have yW := sub y yD
      obtain_dep ⟨z, zξ, yz⟩ := inj.1.2.2 y yW
      exact ⟨yW, z, (membership z).mpr ⟨zξ, y, yD, yz⟩, yz⟩
  exact eq ▸ eB

/-- 原层中的集合若是第一投影初段内某集合的子集，则它也属于该初段。 -/
theoremₛ Ra_r1_d.bounded_subset_mem_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S W D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (wB : M.mem W B) (dC : M.mem D C) (sub : M.MemberSubset D W) :
    M.mem D B := by
  obtain_dep ⟨ξ, f, ξρ, fB, inj⟩ := h.set_small_l Z hw oa hC hs hρ acc pC wB
  exact ja_bounded_subset_of_ordinal_descent_l Z oa hC h.index.1 h.level h.initial
    ((h.height ξ).mp ξρ).1 wB fB inj dC sub
    (fun _ uC sub => h.small_subset_mem_l Z hw oa hC hs hρ acc ξρ uC sub)

end YesMetaZFC.SetTheory.InnerModel
