import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullWitnessRecord
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullRead
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 原主动壳中的有界见证记录

在同一张主动选择图里，固定有界查询选择携带局部真值证书的记录。
记录的五个字段都沿原逆坍塌图回到原壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_tuple_fields_in_hull_l {H q : M.Domain} {n : Nat}
    {v : Fin (n + 1) → M.Domain}
    (unpair : ∀ {p x y}, M.mem p H → KPair_d M p x y → M.mem x H ∧ M.mem y H)
    (qH : M.mem q H) (tuple : Rt_tuple_d v q) : ∀ i, M.mem (v i) H := by
  induction n generalizing q with
  | zero => exact Fin.cases (tuple ▸ qH) (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain_dep ⟨tail, pair, rest⟩ := tuple
    have fields := unpair qH pair
    exact Fin.cases fields.1 (ih fields.2 rest)

/-- 记录的整个五元组在实际逆坍塌图的值域内。 -/
theoremₛ momega_witness_record_fields_in_hull_l {B D X A j H u a i s w : M.Domain}
    {v : Fin 5 → M.Domain} (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (wH : M.mem w H) (record : Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v) :
    ∀ l, M.mem (v l) H := by
  obtain_dep ⟨_, _, _, _, sx, sy, f⟩ := emb
  have unpair {p x y} (h : M.mem p H) (pair : KPair_d M p x y) :
      M.mem x H ∧ M.mem y H := by
    obtain_dep ⟨_, _, edge⟩ := bij.2 p h
    obtain_dep ⟨_, _, ex, ey, _⟩ := (f.s0_l (kp_pair_l (ZF.modelsKP Z))).kpair_preimage_l (ZF.modelsKP Z) sx sy tb tx edge pair
    exact ⟨bij.1.1.output_mem_of_pairMember ex, bij.1.1.output_mem_of_pairMember ey⟩
  obtain_dep ⟨_, _, tag, _, tuple, _, _⟩ := record
  exact momega_tuple_fields_in_hull_l unpair (unpair wH tag).2 tuple

/-- 固定记录查询用原选择图上的一行返回带证书的见证。该行有准确的层内
Σ₁ 读法，且它返回的记录各字段能由原逆坍塌图在壳中读取。 -/
theoremₛ momega_hull_select_witness_record_l
    {ω α β X E F zero one A c R W C T S dom G H B D j a i s b n P r x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (zeroH : M.mem zero H) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (iw : M.mem i ω)
    (bw : M.mem b ω) (fs₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H) (xX : M.mem x X)
    (yes : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x) :
    let aH := rd_sformula_mem_l Z hw rud hull.1 ha.1
    let sH := rd_finite_seq_mem_l Z hw rud zeroH bw fs₀
    let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4 :=
      ⟨fun l => [⟨zero, hull.2.1 zero zeroH⟩, ⟨a, hull.2.1 a aH⟩,
        ⟨i, hull.2.1 i (hull.1 i iw)⟩, ⟨s, hull.2.1 s sH⟩].get l,
        fun _ => ⟨zero, hull.2.1 zero zeroH⟩⟩
    ∃ (p : M.Domain) (w : {y // M.mem y X}) (v : Fin 5 → M.Domain),
      M.mem w.val H ∧ Rd_entry_d p w.val G ∧ Momega_witness_record_d (ZF.modelsKP Z) A zero a i s w.val v ∧
      (∀ l, M.mem (v l) H) ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s (v 0) ∧
      (∀ y : {z // M.mem z X},
        Formula.satisfies ((ρ.push ⟨zero, hull.2.1 zero zeroH⟩).push y)
          (pr_momega_bounded_row_m pr_momega_witness_record_m) ↔ Rd_entry_d p y.val G) ∧
      ∀ (y : {z // M.mem z X}) (v' : Fin 5 → M.Domain), Rd_entry_d p y.val G →
        Momega_witness_record_d (ZF.modelsKP Z) A zero a i s y.val v' → v' = v := by
  intro aH sH ρ
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K source
  have zeroX := hull.2.1 zero zeroH
  have inside : ∀ l, M.mem (ρ.bound l).val H :=
    Fin.cases zeroH (Fin.cases aH (Fin.cases (hull.1 i iw) (Fin.cases sH (fun l => Fin.elim0 l))))
  have recordRead (w : {y // M.mem y X}) :
      Formula.satisfies (ρ.push w) pr_momega_witness_record_m ↔
        ∃ v, Momega_witness_record_d (ZF.modelsKP Z) A zero a i s w.val v :=
    pr_momega_witness_record_sat_l (ZF.modelsKP Z) hs tr ρ w
  obtain_dep ⟨w₀, v₀, w₀X, _, record₀⟩ :=
    momega_witness_record_exists_l Z hw oa source hs amen ha (hull.2.1 _ aH) zeroX iw xX yes
  obtain_dep ⟨a₁, n₁, P₁, r₁, i₁, b₁, s₁, ha₁, iw₁, bw₁, fs, query⟩ :=
    pr_s1_query_l Z hw hs tr hull.2.1 zeroH (.bounded pr_momega_witness_record_delta_l)
      pr_momega_witness_record_closed_l ρ inside
  obtain_dep ⟨t, label⟩ := (kp_pair_l (ZF.modelsKP Z)).total a₁ i₁
  obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s₁
  have tT := (labels t).mpr ⟨a₁, (codes a₁).mpr ⟨n₁, P₁, r₁, ha₁⟩, i₁, iw₁, label⟩
  have sS := (params s₁).mpr ⟨b₁, bw₁, fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1⟩
  obtainₛ Y, marks := ⟪y ∈ X | Ssk_wit_d(ω, c, X, zero, a₁, i₁, s₁, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have hit₀ : M.mem w₀ Y :=
    (marks w₀).mpr ⟨w₀X, (query ⟨w₀, w₀X⟩).mpr ((recordRead ⟨w₀, w₀X⟩).mpr ⟨v₀, record₀⟩)⟩
  have order := (ra_order_coherence_l K ob whole).2.1
  obtain_dep ⟨w, wY, least⟩ := order.least Y (fun y hy => ((marks y).mp hy).1) ⟨w₀, hit₀⟩
  obtain ⟨wX, valid⟩ := (marks w).mp wY
  have minimal y (yX : M.mem y X) (yw : Rd_entry_d y w W)
      (hy : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a₁ i₁ s₁ y) : False := by
    rcases (least y ((marks y).mpr ⟨yX, hy⟩)).imp_left (Z.1.eq_of_same_members w y) with eq | wy
    · exact order.linear.2.1.1 y yX (eq ▸ yw)
    · exact order.linear.2.1.1 y yX (order.linear.2.1.2 y yX w wX y yX yw wy)
  have row := (momega_active_row_iff_l Z table wX tT sS tag label).mpr ⟨valid, minimal⟩
  have wH := hull.2.2.1 w ⟨b₁, s₁, t, p, bw₁, fs, tT, tag, row⟩
  let w' : {y // M.mem y X} := ⟨w, wX⟩
  obtain ⟨v, record⟩ := (recordRead w').mp ((query w').mp valid)
  have fields := momega_witness_record_fields_in_hull_l Z tb tr emb bij wH record
  have native := momega_witness_record_value_l Z hw source hs ha iw wX record
  have read := pr_momega_bounded_row_of_table_l Z oa source ob whole active ne hs table tT sS tag label
    pr_momega_witness_record_delta_l pr_momega_witness_record_closed_l ρ zeroX query
  refine ⟨p, w', v, wH, row, record, fields, native.2, read.2.2, ?_⟩
  intro y v' hit other
  have same : y.val = w := graph.1.2 p y.val w hit row
  have other' : Momega_witness_record_d (ZF.modelsKP Z) A zero a i s w v' := by
    rw [← same]
    exact other
  exact Momega_witness_record_d.fields_unique_l other' record

end YesMetaZFC.SetTheory.InnerModel
