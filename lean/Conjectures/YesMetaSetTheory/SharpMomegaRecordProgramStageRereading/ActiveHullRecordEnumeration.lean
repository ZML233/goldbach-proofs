import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullEnumeration
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordRead

/-! # 从实际真记录操作表枚举原主动壳 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 逐行读取原来的最小记录码，得到其首值。由这张原表计算的成功代码恰好枚举
原最小返回图生成的主动壳。全域枚举保留这些成功行，其他代码返回零。 -/
theoremₛ sharp4MOmega_record_hull_enumeration_l
    {ω E α β X F zero one A c R W C T S G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ L, Ra_cut_d A U L → M.mem L X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (zeroω : M.mem zero ω) :
    ∃ dom Gr N f g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Gr dom X ∧
      (∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T Gr ω H ∧
      M.MemberSubset N ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f N H ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f N H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H f ∧
      (∀ z, M.mem z N ↔ ∃ x, Momega_hull_code_d (ZF.modelsKP Z) ω X Gr z x) ∧
      (∀ z x, Rd_entry_d z x f ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X Gr z x) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω H ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) g ω H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H g ∧
      (∀ z x, Rd_entry_d z x g ↔ M.mem z ω ∧ (Rd_entry_d z x f ∨ (¬ M.mem z N ∧ x = zero))) ∧
      ∀ (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4) (zeroX : M.mem zero X),
        (ρ.bound 0).val = zero → ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
          ∀ p t, M.mem t T → M.mem (ρ.bound 3).val S → KPair_d M p t (ρ.bound 3).val →
            KPair_d M t (ρ.bound 1).val (ρ.bound 2).val → ∀ x : {y // M.mem y X},
              Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push x) φ ↔ Rd_entry_d p x.val Gr := by
  obtain_dep ⟨dom, Gr, graph, read, recordHull⟩ :=
    momega_record_hull_l Z hw oa source ob whole active ne hs amen codes labels params table hull rud tb emb bij zeroω
  have keys p x (row : Rd_entry_d p x Gr) : ∃ t, M.mem t T ∧ ∃ s a i, KPair_d M p t s ∧ KPair_d M t a i := by
    obtain_dep ⟨_, t, tT, s, _, a, i, tag, label, _, _, _, _⟩ := (read p x).mp row
    exact ⟨t, tT, s, a, i, tag, label⟩
  obtain_dep ⟨N, f, sub, fn, onto, range, domain, lookup⟩ :=
    momega_hull_enumeration_l Z hw codes labels graph keys recordHull
  obtain_dep ⟨g, total, surj, totalRange, entries⟩ := momega_hull_enumeration_total_l Z sub fn onto (recordHull.1 zero zeroω)
  refine ⟨dom, Gr, N, f, g, graph, read, recordHull, sub, fn, onto, range, domain, lookup, total, surj, totalRange, entries, ?_⟩
  intro ρ zeroX default
  exact pr_momega_record_operation_l Z hw oa source ob whole active ne hs codes labels params table read ρ zeroX default

/-- 在原最小返回图上求值时，每次调用沿逐边等价读取首值优先的真记录。
同一内部程序的根值枚举原壳。 -/
theoremₛ sharp4MOmega_record_by_value_hull_enumeration_l
    {ω E α X A c R u W C T S dom G H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (uX : M.mem u X) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) :
    ∃ Gr N f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Gr dom X ∧
      (∀ p w, Rd_entry_d p w Gr ↔ ∃ x, Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p x w) ∧
      M.MemberSubset N ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f N H ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f N H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H f ∧
      (∀ z, M.mem z N ↔ ∃ x, Momega_hull_code_d (ZF.modelsKP Z) ω X G z x) ∧
      (∀ z x, Rd_entry_d z x f ↔ Momega_hull_code_d (ZF.modelsKP Z) ω X G z x) ∧
      ∀ n V R l y q, Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R l y q →
        (∃ tag, Num_d 0 tag ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) tag y q ∧ M.mem y ω) ∨
        ∃ tag d p w, Num_d 1 tag ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) tag d q ∧
          Rd_entry_d p w Gr ∧ Momega_record_select_by_value_d (ZF.modelsKP Z) X A u W T S p y w ∧
          ∀ t s a i, M.mem t T → M.mem s S → KPair_d M p t s → KPair_d M t a i →
            (Momega_record_select_d (ZF.modelsKP Z) X A u W T S p y ↔
              ∀ v, M.mem v X → Rd_entry_d v w W → ∀ x, M.mem x X →
                Momega_record_value_d (ZF.modelsKP Z) A u a i s v x → x = y) := by
  obtain_dep ⟨Gr, record, read, edges, agrees⟩ :=
    momega_record_table_by_value_l Z hw oa source hs amen uX order codes labels graph table
  have keys p x (row : Rd_entry_d p x G) : ∃ t, M.mem t T ∧ ∃ s a i, KPair_d M p t s ∧ KPair_d M t a i := by
    obtain_dep ⟨_, t, tT, s, _, a, i, tag, label, _, _⟩ := (table p x).mp row
    exact ⟨t, tT, s, a, i, tag, label⟩
  obtain_dep ⟨N, f, sub, fn, onto, range, domain, lookup⟩ :=
    momega_hull_enumeration_l Z hw codes labels graph keys hull
  refine ⟨Gr, N, f, record, read, sub, fn, onto, range, domain, lookup, ?_⟩
  intro n V R l y q row
  rcases row.seed_or_call_l with seed | ⟨tag, d, p, ht, hq, py⟩
  · exact .inl seed
  · obtain_dep ⟨w, pw, cert⟩ := (edges p y).mp py
    exact .inr ⟨tag, d, p, w, ht, hq, pw, cert,
      fun t s a i tT sS key label => agrees p y w t s a i tT sS key label py pw⟩

end YesMetaZFC.SetTheory.InnerModel
