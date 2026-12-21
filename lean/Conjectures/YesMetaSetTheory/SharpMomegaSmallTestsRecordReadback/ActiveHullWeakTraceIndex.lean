import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.TopExtender
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumHereditaryPrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 原移位在临界点长测试列上的层内判定表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Momega_indexed_test_d / momega_indexed_test_m (S κ C g p) in M using ext :=
  ⟪∃ a ∈ S, ∃ i ∈ κ, ∃ T ∈ C,
    kpair0_sat_l(p, a, i) ∧ rd_entry0_sat_l(i, T, g) ∧ a ∈ T⟫

/-- 在同一 Jensen 序列的较高层对原测试列的像做有界分离，再把判定表降回原层。
表记录任意原测试边的像在同一支撑处的成员关系。 -/
theoremₛ momega_weak_trace_index_l
    {ω E P B α β μ X Y j κ k S g C : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (sX : M.mem S X) (gX : M.mem g X) (cX : M.mem C X)
    (gfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C) :
    ∃ Q, M.mem Q X ∧ ∀ a i T, M.mem a S → M.mem i κ → Rd_entry_d i T g →
      (Rd_entry_d a i Q ↔ ∃ T', M.PairMember (kp_pair_l (ZF.modelsKP Z)) T T' j ∧ M.mem a T') := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K source
  have ty := ja_value_trans_l K target
  have xy := ja_value_mono_l K (ob.transitive α ab) source target
  have jfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1.1
  obtain_dep ⟨g', gY, jg⟩ := jfn.2.2 g gX
  obtain_dep ⟨C', cY, jc⟩ := jfn.2.2 C cX
  have imageFn := fn0_function_l (ZF.modelsKP Z)
    ((spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit.image jc jg).mp (fn0_of_function_l (ZF.modelsKP Z) gfn))
  have cl := (ja_value_closed_l K lim.1 source).1
  obtain_dep ⟨W, wX, prod⟩ := ja_prod_l (ZF.modelsKP Z) cl sX crit.source
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ momega_indexed_test_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))) }
  let ρ : Env M 4 := ⟨Fin.cases S (Fin.cases κ (Fin.cases C' (fun _ => g'))), fun _ => g'⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Momega_indexed_test_d S κ C' g' p := by
    simp only [φ, ρ, schema_read, momega_indexed_test_sat_l Z.1] <;> rfl
  obtain_dep ⟨Q, qY, read⟩ :=
    ja_separation_l Z ob target (xy W wX) φ ρ
      (Fin.cases (xy S sX) (Fin.cases (xy κ crit.source) (Fin.cases cY (fun _ => gY))))
  obtain_dep ⟨θ, f, θμ, fX, inj⟩ := ja_limit_set_small_l Z hw lim source height wX
  have θX := ((height θ).mp θμ).1
  have μX : M.MemberSubset μ X := fun t ht => ((height t).mp ht).1
  have qX := ja_bounded_subset_of_ordinal_descent_l Z ob target lim.1 source xy θX wX fX inj
    qY (fun p hp => ((read p).mp hp).1) (fun U uY sub =>
      ra_acceptable_initial_subset_l Z ob target acceptable ab source ((height θ).mp θμ).2 θX
        μY μX (large θ θμ) uY sub)
  refine ⟨Q, qX, ?_⟩
  intro a i T ha hi gi
  constructor
  · rintro ⟨p, tag, pq⟩
    obtain_dep ⟨T', _, edge⟩ := jfn.2.2 T (tx C cX T (gfn.output_mem_of_pairMember gi))
    have gi' := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty (crit.fixed i hi) edge jg).mp gi
    obtain_dep ⟨b, _, l, _, U, _, tag', row', hb⟩ := (sat p).mp ((read p).mp pq).2
    have coordinates := kpair_injective_l M tag' tag
    have rowAtIndex : Rd_entry_d i U g' := coordinates.2 ▸ row'
    have supportMem : M.mem a U := coordinates.1 ▸ hb
    exact ⟨T', edge, imageFn.1.2 i U T' rowAtIndex gi' ▸ supportMem⟩
  · rintro ⟨T', edge, yes⟩
    have gi' := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty (crit.fixed i hi) edge jg).mp gi
    obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
    have pW := (prod p).mpr ⟨a, ha, i, hi, tag⟩
    have tC := imageFn.output_mem_of_pairMember gi'
    exact ⟨p, tag, (read p).mpr ⟨pW, (sat p).mpr ⟨a, ha, i, hi, T', tC, tag, gi', yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
