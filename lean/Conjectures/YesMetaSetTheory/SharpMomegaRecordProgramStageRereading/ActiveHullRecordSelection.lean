import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable

/-! # 真记录操作图的定义域与主动壳

真记录的首字段给出原查询的真见证。把真记录公式作为另一原生查询，
原主动选择图在该键上返回规范最小的真记录。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_record_label_l {ω C T t a i : M.Domain}
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (tT : M.mem t T)
    (label : KPair_d M t a i) :
    M.mem i ω ∧ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r := by
  obtain_dep ⟨a', aC, i', iw, label'⟩ := (labels t).mp tT
  obtain ⟨eqa, eqi⟩ := kpair_injective_l M label' label
  subst a' i'
  exact ⟨iw, (codes a).mp aC⟩

private theoremₛ momega_record_range_l {ω E α X A c R u a i s n P r x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (uX : M.mem u X) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (iw : M.mem i ω)
    (xX : M.mem x X) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x ↔
      ∃ w, M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x := by
  constructor
  · intro yes
    obtain_dep ⟨w, v, wX, head, record⟩ := momega_witness_record_exists_l Z hw oa source hs amen
      ha (ja_sformula_mem_l Z hw oa source uX ha.1) uX iw xX yes
    exact ⟨w, wX, momega_record_value_iff_l.mpr ⟨v, record, head⟩⟩
  · rintro ⟨w, wX, value⟩
    obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
    exact head ▸ (momega_witness_record_value_l Z hw source hs ha iw wX record).2

theoremₛ momega_record_select_at_key_l {X A u W T S p x t s a i : M.Domain}
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i) :
    Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x ↔
      M.mem x X ∧ ∃ w, M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x ∧
        ∀ v, M.mem v X → Rd_entry_d v w W →
          ¬ ∃ y, M.mem y X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s v y := by
  constructor
  · rintro ⟨xX, t', _, s', _, a', i', tag', label', w, wX, value, least⟩
    obtain ⟨eqt, eqs⟩ := kpair_injective_l M tag' tag
    subst t' s'
    obtain ⟨eqa, eqi⟩ := kpair_injective_l M label' label
    subst a' i'
    exact ⟨xX, w, wX, value, least⟩
  · rintro ⟨xX, w, wX, value, least⟩
    exact ⟨xX, t, tT, s, sS, a, i, tag, label, w, wX, value, least⟩

/-- 原记录码优先的操作图在真实键上的定义域由原查询的可满足性确定。 -/
theoremₛ momega_record_table_on_stage_l {ω E α X A c R u W C T S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (uX : M.mem u X) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) :
    ∃ dom G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X ∧
      (∀ p x, Rd_entry_d p x G ↔ Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x) ∧
      ∀ p, M.mem p dom ↔ ∃ t, M.mem t T ∧ ∃ s, M.mem s S ∧ ∃ a i,
        KPair_d M p t s ∧ KPair_d M t a i ∧ ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
  obtain_dep ⟨dom, G, graph, read, domain⟩ := momega_record_table_l Z (A := A) (u := u) (T := T) (S := S) order
  refine ⟨dom, G, graph, read, fun p => (domain p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, tT, s, sS, a, i, tag, label, w, wX, v, record, _⟩
    obtain_dep ⟨iw, n, P, r, ha⟩ := momega_record_label_l Z codes labels tT label
    exact ⟨t, tT, s, sS, a, i, tag, label, v 0, momega_witness_record_value_l Z hw source hs ha iw wX record⟩
  · rintro ⟨t, tT, s, sS, a, i, tag, label, x, xX, yes⟩
    obtain_dep ⟨iw, n, P, r, ha⟩ := momega_record_label_l Z codes labels tT label
    obtain_dep ⟨w, wX, value⟩ := (momega_record_range_l Z hw oa source hs amen uX ha iw xX).mp yes
    obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
    exact ⟨t, tT, s, sS, a, i, tag, label, w, wX, v, record, head.symm ▸ xX⟩

/-- 固定真记录矩阵的最小返回式，读出被动良序中的真正最小记录码。 -/
theoremₛ pr_momega_least_record_read_l
    {ω E α β X F zero one A c R W C T S G : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4)
    (zeroX : M.mem zero X) (w : {y // M.mem y X}) :
    Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push w)
        (pr_momega_bounded_row_m pr_momega_witness_record_m) ↔
      (∃ v, Momega_witness_record_d (ZF.modelsKP Z) A (ρ.bound 0).val (ρ.bound 1).val
        (ρ.bound 2).val (ρ.bound 3).val w.val v) ∧
      ∀ y : {z // M.mem z X}, Rd_entry_d y.val w.val W →
        ¬ ∃ v, Momega_witness_record_d (ZF.modelsKP Z) A (ρ.bound 0).val (ρ.bound 1).val
          (ρ.bound 2).val (ρ.bound 3).val y.val v := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  obtain_dep ⟨a, n, P, r, i, b, s, ha, iw, bw, fs, query⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) zeroX (.bounded pr_momega_witness_record_delta_l)
      pr_momega_witness_record_closed_l ρ (fun l => (ρ.bound l).property)
  obtain_dep ⟨t, label⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
  obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
  have tT := (labels t).mpr ⟨a, (codes a).mpr ⟨n, P, r, ha⟩, i, iw, label⟩
  have sS := (params s).mpr ⟨b, bw, fs⟩
  have row := (pr_momega_bounded_row_of_table_l Z oa source ob whole active ne hs table tT sS tag label
    pr_momega_witness_record_delta_l pr_momega_witness_record_closed_l ρ zeroX query).2.2 w
  have test y := (query y).trans (pr_momega_witness_record_sat_l (ZF.modelsKP Z) hs tr ρ y)
  refine row.trans ((momega_active_row_iff_l Z table w.property tT sS tag label).trans ?_)
  refine and_congr (test w) ⟨?_, ?_⟩
  · exact fun least y yw yes => least y.val y.property yw ((test y).mpr yes)
  · exact fun least y yX yw yes => least ⟨y, yX⟩ yw ((test ⟨y, yX⟩).mp yes)

include Z in
private theoremₛ momega_record_closed_on_hull_l
    {ω E α X A c R zero W C T S G H B D j Gr : M.Domain}
    (hw : M.IsOmega ω) (source : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (zeroH : M.mem zero H)
    (read : ∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x) :
    Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T Gr H := by
  rintro x ⟨b, s, t, p, bw, fs, tT, tag, row⟩
  obtain_dep ⟨_, t', _, s', _, a, i, tag', label, w, wX, value, least⟩ := (read p x).mp row
  obtain ⟨eqt, eqs⟩ := kpair_injective_l M tag' tag
  subst t' s'
  obtain_dep ⟨iw, n, P, r, ha⟩ := momega_record_label_l Z codes labels tT label
  obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  have aH := rd_sformula_mem_l Z hw rud hull.1 ha.1
  have sH := rd_finite_seq_mem_l Z hw rud zeroH bw fs
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
  let ρ : Env N 4 :=
    ⟨fun l => [⟨zero, hull.2.1 zero zeroH⟩, ⟨a, hull.2.1 a aH⟩,
      ⟨i, hull.2.1 i (hull.1 i iw)⟩, ⟨s, hull.2.1 s sH⟩].get l,
      fun _ => ⟨zero, hull.2.1 zero zeroH⟩⟩
  have inside : ∀ l, M.mem (ρ.bound l).val H :=
    Fin.cases zeroH (Fin.cases aH (Fin.cases (hull.1 i iw) (Fin.cases sH (fun l => l.elim0))))
  have recordRead (y : {z // M.mem z X}) :
      Formula.satisfies (ρ.push y) pr_momega_witness_record_m ↔
        ∃ v, Momega_witness_record_d (ZF.modelsKP Z) A zero a i s y.val v :=
    pr_momega_witness_record_sat_l (ZF.modelsKP Z) hs tr ρ y
  obtain_dep ⟨a₀, n₀, P₀, r₀, i₀, b₀, s₀, ha₀, iw₀, bw₀, fs₀, query⟩ :=
    pr_s1_query_l Z hw hs tr hull.2.1 zeroH (.bounded pr_momega_witness_record_delta_l)
      pr_momega_witness_record_closed_l ρ inside
  obtain_dep ⟨t₀, label₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total a₀ i₀
  obtain_dep ⟨p₀, tag₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total t₀ s₀
  have t₀T := (labels t₀).mpr ⟨a₀, (codes a₀).mpr ⟨n₀, P₀, r₀, ha₀⟩, i₀, iw₀, label₀⟩
  have s₀S := (params s₀).mpr ⟨b₀, bw₀, fs₀.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1⟩
  have yes := (query ⟨w, wX⟩).mpr ((recordRead ⟨w, wX⟩).mpr ⟨v, record⟩)
  have first (y : M.Domain) (yX : M.mem y X) (yw : Rd_entry_d y w W)
      (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a₀ i₀ s₀ y) : False := by
    obtain ⟨q, trueRecord⟩ := (recordRead ⟨y, yX⟩).mp ((query ⟨y, yX⟩).mp witness)
    have headX := (momega_witness_record_value_l Z hw source hs ha iw yX trueRecord).1
    exact least y yX yw ⟨q 0, headX, momega_record_value_iff_l.mpr ⟨q, trueRecord, rfl⟩⟩
  have edge := (momega_active_row_iff_l Z table wX t₀T s₀S tag₀ label₀).mpr ⟨yes, first⟩
  have wH := hull.2.2.1 w ⟨b₀, s₀, t₀, p₀, bw₀, fs₀, t₀T, tag₀, edge⟩
  exact head ▸ momega_witness_record_fields_in_hull_l Z tb tr emb bij wH record 0

/-- 从内部自然数和实际最小真记录的首值生成的壳等于原主动 Σ₁ 壳。 -/
theoremₛ momega_record_hull_l
    {ω E α β X F zero one A c R W C T S G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (zeroω : M.mem zero ω) :
    ∃ dom Gr, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Gr dom X ∧
      (∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T Gr ω H := by
  let K := ZF.models_kpi_l Z
  have order := (ra_order_coherence_l K ob whole).2.1
  have zeroH := hull.1 zero zeroω
  have zeroX := hull.2.1 zero zeroH
  obtain_dep ⟨dom, Gr, graph, read, domain⟩ :=
    momega_record_table_on_stage_l Z (S := S) hw oa source hs amen zeroX order codes labels
  have natX : M.MemberSubset ω X := fun n nw => hull.2.1 n (hull.1 n nw)
  obtain_dep ⟨_, _, Hr, _, _, _, _, _, recordHull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hw (T := T) graph natX
  have closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero C Hr := by
    intro a i b s aC iw bw fs hit
    obtain_dep ⟨t, label⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
    obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
    have tT := (labels t).mpr ⟨a, aC, i, iw, label⟩
    have sS := (params s).mpr ⟨b, bw, fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) recordHull.2.1⟩
    have pdom := (domain p).mpr ⟨t, tT, s, sS, a, i, tag, label, hit⟩
    obtain_dep ⟨x, _, entry⟩ := graph.2.2 p pdom
    obtain_dep ⟨_, w, wX, value, _⟩ :=
      (momega_record_select_at_key_l Z tT sS tag label).mp ((read p x).mp entry)
    obtain ⟨v, record, head⟩ := momega_record_value_iff_l.mp value
    obtain_dep ⟨n, P, r, ha⟩ := (codes a).mp aC
    exact ⟨x, recordHull.2.2.1 x ⟨b, s, t, p, bw, fs, tT, tag, entry⟩,
      head ▸ (momega_witness_record_value_l Z hw source hs ha iw wX record).2⟩
  have zeroHr := recordHull.1 zero zeroω
  obtain_dep ⟨_, _, _, _, rudHr, _, _, _, _, _, _⟩ := spred_s1_witness_collapse_l Z hw
    (ja_value_trans_l K source) hs (ja_value_closed_l K oa source).1 recordHull.2.1 zeroHr codes closed
  have Hsub := momega_hull_subset_of_witness_closed_l Z hw oa source ob whole active ne hs amen codes labels table hull
    recordHull.2.1 recordHull.1 zeroHr rudHr closed
  have Hsup := recordHull.2.2.2 H hull.1
    (momega_record_closed_on_hull_l Z hw source hs codes labels params table hull rud tb emb bij zeroH read)
  have eq : Hr = H := Z.1.eq_of_same_members Hr H fun x => ⟨Hsup x, Hsub x⟩
  exact ⟨dom, Gr, graph, read, eq ▸ recordHull⟩

variable (k : M.Models KP) in
set_predicate Momega_record_select_by_value_d / momega_record_select_by_value_m (X A u W T S p x w) in M
    using k, k.1 :=
  ⟪x ∈ X ∧ w ∈ X ∧ ∃ t ∈ T, ∃ s ∈ S, ∃ a i,
    kpair_sat_l(p, t, s) ∧ kpair_sat_l(t, a, i) ∧ Momega_record_value_d(A, u, a, i, s, w, x) ∧
    (∀ y ∈ X, rd_entry0_sat_l(y, x, W) → ¬ ∃ v ∈ X, Momega_record_value_d(A, u, a, i, s, v, y)) ∧
    ∀ v ∈ X, rd_entry0_sat_l(v, w, W) → ¬ Momega_record_value_d(A, u, a, i, s, v, x)⟫

private theoremₛ momega_record_select_by_value_at_key_l {X A u W T S p x w t s a i : M.Domain}
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i) :
    Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w ↔
      M.mem x X ∧ M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x ∧
        (∀ y, M.mem y X → Rd_entry_d y x W →
          ¬ ∃ v, M.mem v X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s v y) ∧
        ∀ v, M.mem v X → Rd_entry_d v w W → ¬ Momega_record_value_d (ZF.modelsKP Z) A u a i s v x := by
  constructor
  · rintro ⟨xX, wX, t', _, s', _, a', i', tag', label', value, first, least⟩
    obtain ⟨eqt, eqs⟩ := kpair_injective_l M tag' tag
    subst t' s'
    obtain ⟨eqa, eqi⟩ := kpair_injective_l M label' label
    subst a' i'
    exact ⟨xX, wX, value, first, least⟩
  · rintro ⟨xX, wX, value, first, least⟩
    exact ⟨xX, wX, t, tT, s, sS, a, i, tag, label, value, first, least⟩

private theoremₛ momega_first_record_with_value_l {X A u W a i s x : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (hit : ∃ w, M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x) :
    ∃ w, M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x ∧
      ∀ v, M.mem v X → Rd_entry_d v w W → ¬ Momega_record_value_d (ZF.modelsKP Z) A u a i s v x := by
  obtainₛ E, marks := ⟪w ∈ X | momega_record_value_sat_l(A, u, a, i, s, w, x)⟫
  obtain_dep ⟨w, wE, least⟩ := order.least E (fun v hv => ((marks v).mp hv).1)
    (hit.imp fun v hv => (marks v).mpr hv)
  obtain ⟨wX, value⟩ := (marks w).mp wE
  refine ⟨w, wX, value, fun v vX vw test => ?_⟩
  rcases (least v ((marks v).mpr ⟨vX, test⟩)).imp_left (Z.1.eq_of_same_members w v) with eq | wv
  · exact order.linear.2.1.1 v vX (eq ▸ vw)
  · exact order.linear.2.1.1 v vX (order.linear.2.1.2 v vX w wX v vX vw wv)

private theoremₛ momega_first_record_with_value_unique_l {X A u W a i s x w v : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X) (wX : M.mem w X) (vX : M.mem v X)
    (hw : Momega_record_value_d (ZF.modelsKP Z) A u a i s w x) (hv : Momega_record_value_d (ZF.modelsKP Z) A u a i s v x)
    (firstW : ∀ z, M.mem z X → Rd_entry_d z w W → ¬ Momega_record_value_d (ZF.modelsKP Z) A u a i s z x)
    (firstV : ∀ z, M.mem z X → Rd_entry_d z v W → ¬ Momega_record_value_d (ZF.modelsKP Z) A u a i s z x) : w = v := by
  rcases (order.linear.2.2 w wX v vX).imp_left (Z.1.eq_of_same_members w v) with eq | wv | vw
  · exact eq
  · exact (firstV w wX wv hw).elim
  · exact (firstW v vX vw hv).elim

private theoremₛ momega_record_select_by_value_iff_l {ω E α X A c R u W C T S p x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (uX : M.mem u X) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) :
    Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x ↔ ∃ w, Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w := by
  constructor
  · rintro ⟨xX, t, tT, s, sS, a, i, tag, label, yes, least⟩
    obtain_dep ⟨iw, n, P, r, ha⟩ := momega_record_label_l Z codes labels tT label
    have range y (yX : M.mem y X) := momega_record_range_l Z (s := s) hw oa source hs amen uX ha iw yX
    obtain_dep ⟨w, wX, value, first⟩ := momega_first_record_with_value_l Z order ((range x xX).mp yes)
    exact ⟨w, xX, wX, t, tT, s, sS, a, i, tag, label, value,
      fun y yX yx hit => least y yX yx ((range y yX).mpr hit), first⟩
  · rintro ⟨w, xX, wX, t, tT, s, sS, a, i, tag, label, value, least, _⟩
    obtain_dep ⟨iw, n, P, r, ha⟩ := momega_record_label_l Z codes labels tT label
    have range y (yX : M.mem y X) := momega_record_range_l Z (s := s) hw oa source hs amen uX ha iw yX
    exact ⟨xX, t, tT, s, sS, a, i, tag, label, (range x xX).mpr ⟨w, wX, value⟩,
      fun y yX yx yes => least y yX yx ((range y yX).mp yes)⟩

private theoremₛ momega_record_select_agrees_l {X A u W T S p x w t s a i : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    (chosen : Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w) :
    Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x ↔
      ∀ v, M.mem v X → Rd_entry_d v w W → ∀ y, M.mem y X → Momega_record_value_d (ZF.modelsKP Z) A u a i s v y → y = x := by
  have choose := momega_record_select_by_value_at_key_l Z (X := X) (A := A) (u := u) (W := W)
    (x := x) (w := w) tT sS tag label
  have raw := momega_record_select_at_key_l Z (X := X) (A := A) (u := u) (W := W) (x := x) tT sS tag label
  obtain_dep ⟨xX, wX, value, _, first⟩ := choose.mp chosen
  constructor
  · intro hit
    obtain_dep ⟨_, q, qX, value', least⟩ := raw.mp hit
    have same := momega_first_record_with_value_unique_l Z order qX wX value' value
      (fun v vX vq test => least v vX vq ⟨x, xX, test⟩) first
    subst q
    exact fun v vX vw y yX test => (least v vX vw ⟨y, yX, test⟩).elim
  · intro compat
    refine raw.mpr ⟨xX, w, wX, value, fun v vX vw => ?_⟩
    rintro ⟨y, yX, test⟩
    exact first v vX vw (compat v vX vw y yX test ▸ test)

/-- 先按实际首值取最小，再在该首值的真记录中按原良序取最小记录码。
在同一实际键上，原返回图逐边读成这张记录码图及其首字段。 -/
theoremₛ momega_record_table_by_value_l {ω E α X A c R u W C T S dom G : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (uX : M.mem u X) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x) :
    ∃ Gr, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Gr dom X ∧
      (∀ p w, Rd_entry_d p w Gr ↔ ∃ x, Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w) ∧
      (∀ p x, Rd_entry_d p x G ↔
        ∃ w, Rd_entry_d p w Gr ∧ Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w) ∧
      ∀ p x w t s a i, M.mem t T → M.mem s S → KPair_d M p t s → KPair_d M t a i →
        Rd_entry_d p x G → Rd_entry_d p w Gr →
        (Momega_record_select_d (ZF.modelsKP Z) X A u W T S p x ↔
          ∀ v, M.mem v X → Rd_entry_d v w W → ∀ y, M.mem y X →
            Momega_record_value_d (ZF.modelsKP Z) A u a i s v y → y = x) := by
  have chosen (p x : M.Domain) := (table p x).trans
    (momega_record_select_by_value_iff_l Z hw oa source hs amen uX order codes labels)
  obtainₛ Gr, recordGraph, lookup := ⟪p ∈ dom ↦ w ∈ X |
    ∃ x, rd_entry0_sat_l(p, x, G) ∧ momega_record_select_by_value_sat_l(X, A, u, W, T, S, p, x, w)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound => exact fun _ _ _ ⟨_, _, yes⟩ => yes.2.1
  case total =>
    intro p pdom
    obtain_dep ⟨x, _, entry⟩ := graph.2.2 p pdom
    obtain ⟨w, yes⟩ := (chosen p x).mp entry
    exact ⟨w, x, entry, yes⟩
  case unique =>
    rintro p _ w v ⟨x, entry, yes⟩ ⟨y, entry', yes'⟩
    have same := graph.1.2 p x y entry entry'
    subst y
    obtain_dep ⟨_, wX, t, tT, s, sS, a, i, tag, label, value, _, least⟩ := yes
    obtain_dep ⟨_, vX, value', _, least'⟩ :=
      (momega_record_select_by_value_at_key_l Z tT sS tag label).mp yes'
    exact momega_first_record_with_value_unique_l Z order wX vX value value' least least'
  refine ⟨Gr, recordGraph, fun p w => ⟨?_, ?_⟩, fun p x => ⟨?_, ?_⟩, ?_⟩
  · intro row
    obtain_dep ⟨_, x, _, yes⟩ := (lookup p w).mp row
    exact ⟨x, yes⟩
  · rintro ⟨x, yes⟩
    have entry := (chosen p x).mpr ⟨w, yes⟩
    exact (lookup p w).mpr ⟨graph.input_mem_of_pairMember entry, x, entry, yes⟩
  · intro entry
    obtain ⟨w, yes⟩ := (chosen p x).mp entry
    exact ⟨w, (lookup p w).mpr ⟨graph.input_mem_of_pairMember entry, x, entry, yes⟩, yes⟩
  · rintro ⟨w, _, yes⟩
    exact (chosen p x).mpr ⟨w, yes⟩
  · intro p x w t s a i tT sS tag label entry row
    obtain_dep ⟨_, y, entry', yes⟩ := (lookup p w).mp row
    have same := graph.1.2 p y x entry' entry
    exact momega_record_select_agrees_l Z order tT sS tag label (same ▸ yes)

end YesMetaZFC.SetTheory.InnerModel
