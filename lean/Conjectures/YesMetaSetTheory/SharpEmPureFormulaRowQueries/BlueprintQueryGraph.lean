import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryCertificate

/-! # 两个实际查询程序的分离图 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

structure Bl_query_program_graph_d
    (ω B o p l w k v d h Carrier EqGraph MemGraph : M.Domain) : Prop where
  eq_relation : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) EqGraph Carrier
  mem_relation : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) MemGraph Carrier
  eq_rows : ∀ a n, Rd_entry_d a n EqGraph ↔
    Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n
  mem_rows : ∀ a n, Rd_entry_d a n MemGraph ↔
    Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP Z)) ω B o p l w k v d h a n

include Z in
theoremₛ bl_query_program_graph_exists_l
    {ω B o p l w k v d h : M.Domain}
    (hw : M.IsOmega ω) :
    ∃ Carrier EqGraph MemGraph,
      Bl_query_program_graph_d Z ω B o p l w k v d h Carrier EqGraph MemGraph := by
  obtain_dep ⟨C, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtainₛ Carrier, carrier := ⟪C ∪ ω⟫
  obtainₛ P, product := ⟪C ×ₖ ω⟫
  obtainₛ EqGraph, eqSpec :=
    ⟪q ∈ P | ∃ a n, KPair_d(q, a, n) ∧
      Bl_query_eq_program_d(ω, B, o, p, l, w, k, v, d, h, a, n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ MemGraph, memSpec :=
    ⟪q ∈ P | ∃ a n, KPair_d(q, a, n) ∧
      Bl_query_mem_program_d(ω, B, o, p, l, w, k, v, d, h, a, n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨Carrier, EqGraph, MemGraph, ⟨?_, ?_, ?_, ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · intro q hq
      obtain_dep ⟨_, a, n, pair, _⟩ := (eqSpec q).mp hq
      exact ⟨a, n, pair⟩
    · rintro a n ⟨q, pair, hq⟩
      obtain_dep ⟨inProduct, _⟩ := (eqSpec q).mp hq
      obtain_dep ⟨a', aC, n', nw, old⟩ := (product q).mp inProduct
      obtain ⟨ha, hn⟩ := kpair_injective_l M old pair
      rw [← ha, ← hn]
      exact ⟨(carrier a').mpr (Or.inl aC), (carrier n').mpr (Or.inr nw)⟩
  · refine ⟨?_, ?_⟩
    · intro q hq
      obtain_dep ⟨_, a, n, pair, _⟩ := (memSpec q).mp hq
      exact ⟨a, n, pair⟩
    · rintro a n ⟨q, pair, hq⟩
      obtain_dep ⟨inProduct, _⟩ := (memSpec q).mp hq
      obtain_dep ⟨a', aC, n', nw, old⟩ := (product q).mp inProduct
      obtain ⟨ha, hn⟩ := kpair_injective_l M old pair
      rw [← ha, ← hn]
      exact ⟨(carrier a').mpr (Or.inl aC), (carrier n').mpr (Or.inr nw)⟩
  · intro a n
    constructor
    · rintro ⟨q, pair, hq⟩
      obtain_dep ⟨_, a', n', old, query⟩ := (eqSpec q).mp hq
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M old pair
      exact query
    · intro query
      obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a n
      have aq : M.mem a C := by
        obtain_dep ⟨len, F, r, form, _⟩ := query.2.2
        exact (codes a).mpr ⟨len, F, r, form⟩
      exact ⟨q, pair, (eqSpec q).mpr
        ⟨(product q).mpr ⟨a, aq, n, query.1, pair⟩, a, n, pair, query⟩⟩
  · intro a n
    constructor
    · rintro ⟨q, pair, hq⟩
      obtain_dep ⟨_, a', n', old, query⟩ := (memSpec q).mp hq
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M old pair
      exact query
    · intro query
      obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a n
      have aq : M.mem a C := by
        obtain_dep ⟨len, F, r, form, _⟩ := query.2.2
        exact (codes a).mpr ⟨len, F, r, form⟩
      exact ⟨q, pair, (memSpec q).mpr
        ⟨(product q).mpr ⟨a, aq, n, query.1, pair⟩, a, n, pair, query⟩⟩

/-- 原两行产生的等号与成员程序都属于同一个实际程序图。 -/
theoremₛ bl_query_program_graph_l
    {ω α B B₀ A o p l w k v a i m len F r
      a' i' m' len' F' r' d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω)
    (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A)
    (nd : Num_d d d₀) (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d₀ h) :
    ∃ Carrier EqGraph MemGraph eq eqLength mem memLength,
      Bl_query_program_graph_d Z ω B o p l w k v d₀ h Carrier EqGraph MemGraph ∧
      Rd_entry_d eq eqLength EqGraph ∧ Rd_entry_d mem memLength MemGraph := by
  obtain_dep ⟨Carrier, EqGraph, MemGraph, graph⟩ :=
    bl_query_program_graph_exists_l Z (B := B) (o := o) (p := p)
      (l := l) (w := w) (k := k) (v := v) (d := d₀) (h := h) hw
  obtain_dep ⟨eqPrograms, memPrograms⟩ :=
    bl_query_programs_exists_l Z hw standard abc base label iω form mω word
      label' iω' form' mω' word' nd support
  obtain_dep ⟨eq, eqLength, eqProgram⟩ := eqPrograms
  obtain_dep ⟨mem, memLength, memProgram⟩ := memPrograms
  exact ⟨Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, graph,
    (graph.eq_rows eq eqLength).mpr eqProgram,
    (graph.mem_rows mem memLength).mpr memProgram⟩

end YesMetaZFC.SetTheory.Internal
