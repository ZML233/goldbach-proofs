import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordSelection

/-! # 原记录操作图的一行在原主动层内的读法 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def momega_record_head_body_m : Formula 1 7 :=
  Formula.existsMem .newest (Formula.existsMem .newest
    (.conj (rp_proj_m true (.bound 2) .newest) (rp_proj_m false .newest (.bound 3))))

private theorem momega_record_head_body_delta_l : momega_record_head_body_m.IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rp_proj_delta_l ..) (rp_proj_delta_l ..)))

private theorem momega_record_head_body_closed_l : momega_record_head_body_m.FreeClosed :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    rp_proj_m_freeClosed _ _ _ rfl rfl, rp_proj_m_freeClosed _ _ _ rfl rfl⟩

private theoremₛ pr_momega_record_head_sat_l (k : M.Models KP) {X A c R u a i s}
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X)
    (σ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 7) {v : Fin 5 → M.Domain}
    (record : Momega_witness_record_d k A u a i s (σ.bound 0).val v) :
    Formula.satisfies σ (pr_base_m momega_record_head_body_m) ↔ v 0 = (σ.bound 1).val := by
  let J := kp_pair_l k
  let w := (σ.bound 0).val
  let x := (σ.bound 1).val
  obtain_dep ⟨T, q, tag, _, tuple, _, _⟩ := record
  obtain_dep ⟨tail, head, _⟩ := tuple
  have raw : Formula.satisfies (pr_env_l J (hs := hs) σ) momega_record_head_body_m ↔
      ∃ B, M.mem B w ∧ ∃ Q, M.mem Q B ∧ Rp_proj_d true w Q ∧ Rp_proj_d false Q x := by
    simp only [momega_record_head_body_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rp_proj_sat_l k.1]
    rfl
  refine (pr_base_sat_l J k hs tr σ _ momega_record_head_body_delta_l).trans (raw.trans ⟨?_, ?_⟩)
  · rintro ⟨B, _, Q, _, qw, xQ⟩
    have same : Q = q := (rp_proj_pair_l k.1 tag true).mp qw
    subst Q
    exact ((rp_proj_pair_l k.1 head false).mp xQ).symm
  · intro same
    obtain_dep ⟨B, Bw, qB⟩ := (kpair_union_l M tag q).mpr (.inr rfl)
    exact ⟨B, Bw, q, qB, (rp_proj_pair_l k.1 tag true).mpr rfl,
      (rp_proj_pair_l k.1 head false).mpr same.symm⟩

private def momega_record_row_args_l : Fin 6 → Term 7 :=
  Fin.cases .newest (fun j => .bound j.succ.succ)

variable (Z : M.Models ZF)

/-- 公式的六槽从新到旧为首值、主动标签、默认值、原公式码、返回槽、实参列。
它先核验原始最小记录码，再读取该记录的首字段。 -/
theoremₛ pr_momega_record_operation_l
    {ω E α β X F zero one A c R W C T S G Gr : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (recordTable : ∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4)
    (zeroX : M.mem zero X) (default : (ρ.bound 0).val = zero) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ p t, M.mem t T → M.mem (ρ.bound 3).val S → KPair_d M p t (ρ.bound 3).val →
        KPair_d M t (ρ.bound 1).val (ρ.bound 2).val → ∀ x : {y // M.mem y X},
          Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push x) φ ↔ Rd_entry_d p x.val Gr := by
  let row := pr_momega_bounded_row_m pr_momega_witness_record_m
  let args := momega_record_row_args_l
  have rowSigma : Pr_sigma1_d row := pr_momega_bounded_row_sigma1_l pr_momega_witness_record_delta_l
  have rowClosed : row.FreeClosed := pr_momega_bounded_row_closed_l pr_momega_witness_record_closed_l
  have argsClosed : ∀ j, (args j).freeSupport = [] := by
    intro j
    exact Fin.cases rfl (fun _ => rfl) j
  obtain ⟨q, hq, cq, read⟩ := pr_s1_guard_l (.pure momega_record_head_body_delta_l)
    (pr_base_closed_l _ momega_record_head_body_closed_l) (rowSigma.bind_l args)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed args argsClosed row).mpr rowClosed)
  refine ⟨.existsE q, .existsE hq, cq, ?_⟩
  intro p t tT sS tag label x
  let z : {y // M.mem y X} := ⟨zero, zeroX⟩
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  let σ (w : {y // M.mem y X}) := ((ρ.push z).push x).push w
  have rowRead (w : {y // M.mem y X}) : Formula.satisfies (σ w) (row.bind args) ↔
      Formula.satisfies ((ρ.push z).push w) row := by
    refine (Formula.satisfies_bind (σ w) args row).trans (Formula.closed_env_l row rowClosed ?_)
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have checked (w : {y // M.mem y X}) :
      Formula.satisfies (σ w) q ↔
        Momega_record_value_d (ZF.modelsKP Z) A (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val w.val x.val ∧
        ∀ y, M.mem y X → Rd_entry_d y w.val W →
          ¬ ∃ v, M.mem v X ∧
            Momega_record_value_d (ZF.modelsKP Z) A (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val y v := by
    have least := (rowRead w).trans
      (pr_momega_least_record_read_l Z hw oa source ob whole active ne hs codes labels params table ρ zeroX w)
    refine ((read (σ w)).trans (and_congr Iff.rfl least)).trans ⟨?_, ?_⟩
    · rintro ⟨head, ⟨v, record⟩, minimal⟩
      refine ⟨momega_record_value_iff_l.mpr ⟨v, record,
        (pr_momega_record_head_sat_l (ZF.modelsKP Z) hs tr (σ w) record).mp head⟩, ?_⟩
      rintro y yX yw ⟨v, _, value⟩
      obtain ⟨fields, record', _⟩ := momega_record_value_iff_l.mp value
      exact minimal ⟨y, yX⟩ yw ⟨fields, record'⟩
    · rintro ⟨value, minimal⟩
      obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
      refine ⟨(pr_momega_record_head_sat_l (ZF.modelsKP Z) hs tr (σ w) record).mpr head, ⟨v, record⟩, ?_⟩
      rintro y yw ⟨fields, record'⟩
      have data := record'
      obtain_dep ⟨T, _, pair, members, _, _, _⟩ := data
      have yT := (pair.mem_l M tr y.property).1
      have headX := tr T yT (fields 0) (members 0)
      exact minimal y.val y.property yw ⟨fields 0, headX, momega_record_value_iff_l.mpr ⟨fields, record', rfl⟩⟩
  rw [Formula.satisfies_exists_iff]
  have entry : Rd_entry_d p x.val Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A (ρ.bound 0).val W T S p x.val := by
    rw [default]
    exact recordTable p x.val
  refine ((exists_congr checked).trans ?_).trans entry.symm
  refine ⟨?_, ?_⟩
  · rintro ⟨w, value, least⟩
    exact (momega_record_select_at_key_l Z tT sS tag label).mpr ⟨x.property, w.val, w.property, value, least⟩
  · intro selected
    obtain_dep ⟨_, w, wX, value, least⟩ := (momega_record_select_at_key_l Z tT sS tag label).mp selected
    exact ⟨⟨w, wX⟩, value, least⟩

end YesMetaZFC.SetTheory.InnerModel
