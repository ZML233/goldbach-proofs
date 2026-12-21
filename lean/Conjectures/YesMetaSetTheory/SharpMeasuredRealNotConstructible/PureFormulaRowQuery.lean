import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryGraph
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryPlace
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaQuery
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal

/-! # 原两行查询程序在纯实数关系中的读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一赋值同时读取原两行。程序证书与纯实数关系使用同一个公式码和长度。 -/
theoremₛ Sharp_query_table_d.row_eq_on_tuple_l
    {ω c X R B o p l w k v d h a n H D G q bit s f : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (program : Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit)
    (tuple : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (place : Bl_query_place_d h s f) :
    Rd_entry_d a n G ↔
      ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ x = y := by
  obtain_dep ⟨nw, _, len, F, r, form, bound, read⟩ := program
  refine (table.read_l Z form nw bound num pair).trans
    ((code.read_tuple_l Z hw source.1 sub hB ind form nw bound num pair tuple inc).trans
      ((read c X R source tr hB empty s f (tuple.mono_target_l sub) place).trans ⟨?_, ?_⟩))
  · rintro ⟨x, y, left, right, same⟩
    exact ⟨x, y, left, right, Z.1.eq_of_same_members x y same⟩
  · rintro ⟨x, y, left, right, rfl⟩
    exact ⟨x, x, left, right, fun _ => Iff.rfl⟩

/-- 原隶属原子消费与等号原子相同的支撑放置关系。 -/
theoremₛ Sharp_query_table_d.row_mem_on_tuple_l
    {ω c X R B o p l w k v d h a n H D G q bit s f : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (program : Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit)
    (tuple : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (place : Bl_query_place_d h s f) :
    Rd_entry_d a n G ↔
      ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ M.mem x y := by
  obtain_dep ⟨nw, _, len, F, r, form, bound, read⟩ := program
  exact (table.read_l Z form nw bound num pair).trans
    ((code.read_tuple_l Z hw source.1 sub hB ind form nw bound num pair tuple inc).trans
      (read c X R source tr hB empty s f (tuple.mono_target_l sub) place))

/-- 任意覆盖编译坐标的枚举前缀都读取给定的同一原支撑赋值。 -/
theoremₛ Sharp_query_table_d.row_eq_on_enumeration_l
    {ω α c X R B o p l w k v d h a n H D G θ E f : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d α) (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (program : Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n)
    (place : Bl_query_place_d h E f) :
    Rd_entry_d a n G ↔
      ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ x = y := by
  have nw := program.1
  have dn := program.2.1
  obtain_dep ⟨len, F, r, form, _⟩ := program.2.2
  obtain_dep ⟨s, tuple, increasing, placed⟩ :=
    bl_query_place_tuple_l Z hw chart cover en inc place nw dn
  obtain_dep ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
  obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (hw.members_areOrdinals (ZF.modelsKP Z) q (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num))
    (hw.members_areOrdinals (ZF.modelsKP Z) n nw)
  exact table.row_eq_on_tuple_l Z code hw source tr sub hB empty ind
    program num pair tuple increasing placed

/-- 成员查询使用同一原支撑赋值，长度由实际程序证书决定。 -/
theoremₛ Sharp_query_table_d.row_mem_on_enumeration_l
    {ω α c X R B o p l w k v d h a n H D G θ E f : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d α) (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (program : Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n)
    (place : Bl_query_place_d h E f) :
    Rd_entry_d a n G ↔
      ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
        Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ M.mem x y := by
  have nw := program.1
  have dn := program.2.1
  obtain_dep ⟨len, F, r, form, _⟩ := program.2.2
  obtain_dep ⟨s, tuple, increasing, placed⟩ :=
    bl_query_place_tuple_l Z hw chart cover en inc place nw dn
  obtain_dep ⟨q, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
  obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (hw.members_areOrdinals (ZF.modelsKP Z) q (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num))
    (hw.members_areOrdinals (ZF.modelsKP Z) n nw)
  exact table.row_mem_on_tuple_l Z code hw source tr sub hB empty ind
    program num pair tuple increasing placed

/-- 两种实际程序从同一原支撑产生，并在同一枚举赋值上读取原行值。
程序各自延长其实际前缀以覆盖编译坐标。 -/
theoremₛ Sharp_query_table_d.row_programs_on_prefixes_l
    {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' d₀ h c X R H D G θ E : M.Domain} {d : Nat}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A)
    (nd : Num_d d d₀) (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d₀ h) :
    ∃ Carrier EqGraph MemGraph eq eqLength mem memLength f,
      Bl_query_program_graph_d Z ω B o p l w k v d₀ h Carrier EqGraph MemGraph ∧
      Rd_entry_d eq eqLength EqGraph ∧ Rd_entry_d mem memLength MemGraph ∧
      (Rd_entry_d eq eqLength G ↔
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ x = y) ∧
      (Rd_entry_d mem memLength G ↔
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ M.mem x y) := by
  obtain_dep ⟨Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, graph, eqRow, memRow⟩ :=
    bl_query_program_graph_l Z hw standard abc base label iω form mω word
      label' iω' form' mω' word' nd support
  have eqProgram := (graph.eq_rows eq eqLength).mp eqRow
  have memProgram := (graph.mem_rows mem memLength).mp memRow
  obtain_dep ⟨f, place, _⟩ := bl_query_place_prefixes_l Z hw (fn0_function_l (ZF.modelsKP Z) support.1)
    support.2.1 cover en inc
  exact ⟨Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, f, graph, eqRow, memRow,
    table.row_eq_on_enumeration_l Z code hw source tr sub hB empty ind
      (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc eqProgram place,
    table.row_mem_on_enumeration_l Z code hw source tr sub hB empty ind
      (fn0_function_l (ZF.modelsKP Z) support.1) cover en inc memProgram place⟩

/-- 由原两行直接选择共同支撑、实际程序图和同一原赋值上的纯码读回。 -/
theoremₛ Sharp_query_table_d.row_programs_l
    {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' c X R H D G θ E : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ord : M.IsOrdinal α)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A) :
    ∃ d h Carrier EqGraph MemGraph eq eqLength mem memLength f, M.mem d ω ∧
      Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h ∧
      Bl_query_program_graph_d Z ω B o p l w k v d h Carrier EqGraph MemGraph ∧
      Rd_entry_d eq eqLength EqGraph ∧ Rd_entry_d mem memLength MemGraph ∧
      (Rd_entry_d eq eqLength G ↔
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ x = y) ∧
      (Rd_entry_d mem memLength G ↔
        ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧ M.mem x y) := by
  obtain_dep ⟨d, h, dw, support⟩ := bl_query_support_exists_l Z hw standard ord abc base
    ⟨m, mω, word⟩ ⟨m', mω', word'⟩
  obtain_dep ⟨dNat, nd⟩ := standard d dw
  obtain_dep ⟨Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, f,
      graph, eqRow, memRow, eqRead, memRead⟩ :=
    table.row_programs_on_prefixes_l Z code hw standard source tr sub hB empty ind
      cover en inc abc base label iω form mω word label' iω' form' mω' word' nd support
  exact ⟨d, h, Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, f,
    dw, support, graph, eqRow, memRow, eqRead, memRead⟩

end YesMetaZFC.SetTheory.InnerModel
