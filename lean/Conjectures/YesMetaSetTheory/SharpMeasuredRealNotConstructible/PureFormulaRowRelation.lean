import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaRowQuery

/-! # 原项载体上的实际成对程序查询关系 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
set_predicate Sharp_row_eq_query_d / sharp_row_eq_query_m (ω α B o p G t u) in M using J, ext :=
  ⟪∃ l w k v d h a n, KPair_d(t, l, w) ∧ KPair_d(u, k, v) ∧ d ∈ ω ∧
    Bl_query_support_d(α, p, w, v, d, h) ∧
    Bl_query_eq_program_d(ω, B, o, p, l, w, k, v, d, h, a, n) ∧ Rd_entry_d(a, n, G)⟫

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
set_predicate Sharp_row_mem_query_d / sharp_row_mem_query_m (ω α B o p G t u) in M using J, ext :=
  ⟪∃ l w k v d h a n, KPair_d(t, l, w) ∧ KPair_d(u, k, v) ∧ d ∈ ω ∧
    Bl_query_support_d(α, p, w, v, d, h) ∧
    Bl_query_mem_program_d(ω, B, o, p, l, w, k, v, d, h, a, n) ∧ Rd_entry_d(a, n, G)⟫

structure Sharp_row_relations_d (I : kpair_convention_l.Interpretation M)
    (ω α B o p G F EqRows MemRows : M.Domain) : Prop where
  eq_relation : M.IsSetRelationOn I EqRows F
  mem_relation : M.IsSetRelationOn I MemRows F
  eq_rows : ∀ t u, Rd_entry_d t u EqRows ↔
    M.mem t F ∧ M.mem u F ∧ Sharp_row_eq_query_d I ω α B o p G t u
  mem_rows : ∀ t u, Rd_entry_d t u MemRows ↔
    M.mem t F ∧ M.mem u F ∧ Sharp_row_mem_query_d I ω α B o p G t u

variable (Z : M.Models ZF)

/-- 在同一个实际项集的平方上分离两种查询，保留完整程序证书。 -/
theoremₛ sharp_row_relations_exists_l (ω α B o p G F : M.Domain) :
    ∃ EqRows MemRows, Sharp_row_relations_d (kp_pair_l (ZF.modelsKP Z)) ω α B o p G F EqRows MemRows := by
  obtainₛ EqRows, eqRelation, eqRead :=
    ⟪t, u ∈ F | Sharp_row_eq_query_d(ω, α, B, o, p, G, t, u)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ MemRows, memRelation, memRead :=
    ⟪t, u ∈ F | Sharp_row_mem_query_d(ω, α, B, o, p, G, t, u)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨EqRows, MemRows, eqRelation, memRelation, eqRead, memRead⟩

/-- 固定原项的标签与词以后，关系行给出同一行对的实际程序见证。 -/
theoremₛ Sharp_row_relations_d.eq_read_l
    {ω α B o p G F EqRows MemRows t u l w k v : M.Domain}
    (rows : Sharp_row_relations_d (kp_pair_l (ZF.modelsKP Z)) ω α B o p G F EqRows MemRows)
    (ht : M.mem t F) (hu : M.mem u F)
    (left : KPair_d M t l w) (right : KPair_d M u k v) :
    Rd_entry_d t u EqRows ↔ ∃ d h a n, M.mem d ω ∧
      Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h ∧
      Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n ∧ Rd_entry_d a n G := by
  refine (rows.eq_rows t u).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, l', w', k', v', d, h, a, n, left', right', dw, support, program, edge⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left' left
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M right' right
    exact ⟨d, h, a, n, dw, support, program, edge⟩
  · rintro ⟨d, h, a, n, dw, support, program, edge⟩
    exact ⟨ht, hu, l, w, k, v, d, h, a, n, left, right, dw, support, program, edge⟩

theoremₛ Sharp_row_relations_d.mem_read_l
    {ω α B o p G F EqRows MemRows t u l w k v : M.Domain}
    (rows : Sharp_row_relations_d (kp_pair_l (ZF.modelsKP Z)) ω α B o p G F EqRows MemRows)
    (ht : M.mem t F) (hu : M.mem u F)
    (left : KPair_d M t l w) (right : KPair_d M u k v) :
    Rd_entry_d t u MemRows ↔ ∃ d h a n, M.mem d ω ∧
      Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h ∧
      Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n ∧ Rd_entry_d a n G := by
  refine (rows.mem_rows t u).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, l', w', k', v', d, h, a, n, left', right', dw, support, program, edge⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left' left
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M right' right
    exact ⟨d, h, a, n, dw, support, program, edge⟩
  · rintro ⟨d, h, a, n, dw, support, program, edge⟩
    exact ⟨ht, hu, l, w, k, v, d, h, a, n, left, right, dw, support, program, edge⟩

/-- 实际项关系读回原两行的值。支撑及其在原枚举中的放置显式保留。 -/
theoremₛ sharp_row_relations_source_l
    {ω α B B₀ A o p G F t u l w k v a i m len Nodes r
      a' i' m' len' Nodes' r' c X R H D θ E : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (ht : M.mem t F) (hu : M.mem u F)
    (left : KPair_d M t l w) (right : KPair_d M u k v)
    (label : KPair_d M l a i) (iω : M.mem i ω)
    (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len Nodes r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' Nodes' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A) :
    ∃ EqRows MemRows, Sharp_row_relations_d (kp_pair_l (ZF.modelsKP Z)) ω α B o p G F EqRows MemRows ∧
      (Rd_entry_d t u EqRows ↔ ∃ d h f, M.mem d ω ∧
        Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h ∧ Bl_query_place_d h E f ∧
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ x = y) ∧
      (Rd_entry_d t u MemRows ↔ ∃ d h f, M.mem d ω ∧
        Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h ∧ Bl_query_place_d h E f ∧
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ M.mem x y) := by
  obtain_dep ⟨EqRows, MemRows, rows⟩ := sharp_row_relations_exists_l Z ω α B o p G F
  refine ⟨EqRows, MemRows, rows, ?_, ?_⟩
  · refine (rows.eq_read_l Z ht hu left right).trans ⟨?_, ?_⟩
    · rintro ⟨d, h, program, n, dw, support, certificate, edge⟩
      obtain_dep ⟨f, place, _⟩ := bl_query_place_prefixes_l Z hw
        (fn0_function_l (ZF.modelsKP Z) support.1) support.2.1 cover en inc
      exact ⟨d, h, f, dw, support, place,
        (table.row_eq_on_enumeration_l Z code hw source tr sub hB empty ind
          (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc certificate place).mp edge⟩
    · rintro ⟨d, h, f, dw, support, place, atom⟩
      obtain_dep ⟨dNat, nd⟩ := standard d dw
      obtain_dep ⟨eqPrograms, _⟩ :=
        bl_query_programs_exists_l Z hw standard abc base label iω form mω word
          label' iω' form' mω' word' nd support
      obtain_dep ⟨program, n, certificate⟩ := eqPrograms
      exact ⟨d, h, program, n, dw, support, certificate,
        (table.row_eq_on_enumeration_l Z code hw source tr sub hB empty ind
          (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc certificate place).mpr atom⟩
  · refine (rows.mem_read_l Z ht hu left right).trans ⟨?_, ?_⟩
    · rintro ⟨d, h, program, n, dw, support, certificate, edge⟩
      obtain_dep ⟨f, place, _⟩ := bl_query_place_prefixes_l Z hw
        (fn0_function_l (ZF.modelsKP Z) support.1) support.2.1 cover en inc
      exact ⟨d, h, f, dw, support, place,
        (table.row_mem_on_enumeration_l Z code hw source tr sub hB empty ind
          (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc certificate place).mp edge⟩
    · rintro ⟨d, h, f, dw, support, place, atom⟩
      obtain_dep ⟨dNat, nd⟩ := standard d dw
      obtain_dep ⟨_, memPrograms⟩ :=
        bl_query_programs_exists_l Z hw standard abc base label iω form mω word
          label' iω' form' mω' word' nd support
      obtain_dep ⟨program, n, certificate⟩ := memPrograms
      exact ⟨d, h, program, n, dw, support, certificate,
        (table.row_mem_on_enumeration_l Z code hw source tr sub hB empty ind
          (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc certificate place).mpr atom⟩

end YesMetaZFC.SetTheory.InnerModel
