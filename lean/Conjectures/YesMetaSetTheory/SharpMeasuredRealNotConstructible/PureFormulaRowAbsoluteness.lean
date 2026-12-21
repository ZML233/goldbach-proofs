import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaRowRelation
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.BlueprintRowAssignment

/-! # 实际项平方上的纯码查询绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include ZM ZN inj full

/-- Evaluate every internal program certificate at the same shared set source.
Only its actual finite truth and the finite assignment cross the inclusion. -/
theoremₛ sharp_row_relations_image_l
    {ω α B B₀ A o p F T W C D X c R : M.Domain} {H θ E EqOut MemOut : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (standard : Omega_std_d ω)
    (ord : M.IsOrdinal α) (source : Smem_d (kp_pair_l (ZF.modelsKP ZM)) c X R) (tr : N.TransitiveSet (e X))
    (point : M.mem B X) (empty : ∀ x : N.Domain, ¬ N.mem x (e B))
    (sub : N.MemberSubset H (e X)) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e B) H)
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e X) (e R) H (e D))
    (cover : N.MemberSubset (e ω) θ) (en : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) E θ H)
    (inc : N.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP ZN)) E θ)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP ZM)) ω C) (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZM)) T C ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP ZM)) ω A W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZM)) F T W)
    (read : ∀ {a b l w k v : M.Domain} {f x y : N.Domain},
      M.mem a F → M.mem b F → KPair_d M a l w → KPair_d M b k v →
      Bl_place_d ZN H f → Bl_covers_d (e p) (e w) f → Bl_covers_d (e p) (e v) f →
      Ep_eval_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e o) (e p) (e l) (e w) f x →
      Ep_eval_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e o) (e p) (e k) (e v) f y →
      ∀ member : Bool,
        (if member then Rd_entry_d (e a) (e b) MemOut else Rd_entry_d (e a) (e b) EqOut) ↔
        (if member then N.mem x y else x = y)) :
    ∃ G EqRows MemRows, Sharp_query_table_d (kp_pair_l (ZF.modelsKP ZM)) ω D G ∧ Sharp_row_relations_d (kp_pair_l (ZF.modelsKP ZM)) ω α B o p G F EqRows MemRows ∧
      (∀ a b, M.mem a F → M.mem b F → (Rd_entry_d a b EqRows ↔ Rd_entry_d (e a) (e b) EqOut)) ∧
      ∀ a b, M.mem a F → M.mem b F → (Rd_entry_d a b MemRows ↔ Rd_entry_d (e a) (e b) MemOut) := by
  obtain_dep ⟨G, table⟩ := sharp_query_table_exists_l ZM hw (D := D)
  have outerTable := table.image_l ZM ZN e inj full hw
  obtain_dep ⟨EqRows, MemRows, rows⟩ := sharp_row_relations_exists_l ZM ω α B o p G F
  have src := image_smem_l e inj full (ZF.modelsKP ZM) (ZF.modelsKP ZN) source
  have point' := (image_member_l e inj full).mpr point
  have tr₀ : M.TransitiveSet X := fun a ha b hb => (image_member_l e inj full).mp
    (tr (e a) ((image_member_l e inj full).mpr ha) (e b) ((image_member_l e inj full).mpr hb))
  have empty₀ (a : M.Domain) : ¬ M.mem a B :=
    fun h => empty (e a) ((image_member_l e inj full).mpr h)
  have subB : M.MemberSubset B₀ X := fun b hb => (base b hb).symm ▸ point
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1
  have pairReads {t u : M.Domain} (ht : M.mem t F) (hu : M.mem u F) :
      (Rd_entry_d t u EqRows ↔ Rd_entry_d (e t) (e u) EqOut) ∧
      (Rd_entry_d t u MemRows ↔ Rd_entry_d (e t) (e u) MemOut) := by
    obtain_dep ⟨l, hl, w, hwW, left⟩ := (terms t).mp ht
    obtain_dep ⟨k, hk, v, hvW, right⟩ := (terms u).mp hu
    obtain_dep ⟨a, ha, i, iω, label⟩ := (labels l).mp hl
    obtain_dep ⟨b, hb, j, jω, label'⟩ := (labels k).mp hk
    obtain_dep ⟨len, Nodes, root, form⟩ := (codes a).mp ha
    obtain_dep ⟨len', Nodes', root', form'⟩ := (codes b).mp hb
    obtain_dep ⟨m, mω, word⟩ := (words w).mp hwW
    obtain_dep ⟨m', mω', word'⟩ := (words v).mp hvW
    have programRead {d h q n len₀ Nodes₀ root₀ : M.Domain} (member : Bool)
        (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP ZM)) α p w v d h) (nw : M.mem n ω) (dn : M.mem d n)
        (prog : Sformula_d (kp_pair_l (ZF.modelsKP ZM)) ω q len₀ Nodes₀ root₀) (bound : Sbound_d (kp_pair_l (ZF.modelsKP ZM)) Nodes₀ n)
        (cert : ∀ s f, Fn0_d n X s → Bl_query_place_d h s f →
          (Sft_query_d (kp_pair_l (ZF.modelsKP ZM)) ω X R q s ↔ ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP ZM)) ω c X B o p l w f x ∧
            Ep_eval_d (kp_pair_l (ZF.modelsKP ZM)) ω c X B o p k v f y ∧ (if member then M.mem x y else x = y))) :
        Rd_entry_d q n G ↔
          (if member then Rd_entry_d (e t) (e u) MemOut else Rd_entry_d (e t) (e u) EqOut) := by
      obtain_dep ⟨Q, s, f, sf, ff, place, cw, cv, sH, si, pf, cw', cv'⟩ :=
        bl_row_assignment_image_l ZM ZN e inj full hw hw' ord abc word word' support nw dn sub cover en inc
      obtain_dep ⟨x, x₀, x₁⟩ := bl_row_eval_common_l ZM ZN e inj full hw hw' source.1 point
        abc subB label iω form mω word ff cw
      obtain_dep ⟨y, y₀, y₁⟩ := bl_row_eval_common_l ZM ZN e inj full hw hw' source.1 point
        abc subB label' jω form' mω' word' ff cv
      have prog' := bl_row_sformula_image_l ZM ZN e inj full hw hw' prog
      have bound' := image_sbound_l e inj full ZM ZN hw' prog.2.1 nw bound
      have nw' := (image_member_l e inj full).mpr nw
      obtain_dep ⟨num, hnum⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP ZN)) ZN hw' prog'
      obtain_dep ⟨bit, hbit⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP ZN)) ZN
        (hw'.members_areOrdinals (ZF.modelsKP ZN) num (sc_num_natural_l (kp_pair_l (ZF.modelsKP ZN)) ZN hw' hnum))
        (hw'.members_areOrdinals (ZF.modelsKP ZN) (e n) nw')
      have truth := bl_row_finite_query_image_l ZM ZN e inj full (R := R) hw hw' prog nw bound sf
      have result : Sft_query_d (kp_pair_l (ZF.modelsKP ZM)) ω X R q s ↔ (if member then M.mem x y else x = y) := by
        refine (cert s f (fn0_of_function_l (ZF.modelsKP ZM) sf) place).trans ⟨?_, fun h => ⟨x, y, x₀, y₀, h⟩⟩
        rintro ⟨x', y', x₀', y₀', result⟩
        rw [Ep_eval_d.unique_l ZM x₀' x₀, Ep_eval_d.unique_l ZM y₀' y₀] at result
        exact result
      have cmp : (if member then M.mem x y else x = y) ↔
          (if member then N.mem (e x) (e y) else e x = e y) := by
        cases member
        · change (x = y) ↔ (e x = e y)
          exact ⟨congrArg e, fun same => inj same⟩
        · change M.mem x y ↔ N.mem (e x) (e y)
          exact (image_member_l e inj full).symm
      exact (edge q n G).trans ((outerTable.read_l ZN prog' nw' bound' hnum hbit).trans
        ((code.read_tuple_l ZN hw' src.1 sub point' ind prog' nw' bound' hnum hbit sH si).trans
          (truth.symm.trans (result.trans (cmp.trans (read ht hu left right pf cw' cv' x₁ y₁ member).symm)))))
    have eqProgram {d h q n} (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP ZM)) α p w v d h)
        (cert : Bl_query_eq_program_d (kp_pair_l (ZF.modelsKP ZM)) ω B o p l w k v d h q n) :
        Rd_entry_d q n G ↔ Rd_entry_d (e t) (e u) EqOut := by
      obtain_dep ⟨nw, dn, len₀, Nodes₀, root₀, prog, bound, spec⟩ := cert
      refine programRead false support nw dn prog bound (fun s f sf pf => ?_)
      refine (spec c X R source tr₀ point empty₀ s f sf pf).trans ⟨?_, ?_⟩
      · rintro ⟨x, y, hx, hy, same⟩
        exact ⟨x, y, hx, hy, ZM.1.eq_of_same_members x y same⟩
      · rintro ⟨x, y, hx, hy, rfl⟩
        exact ⟨x, x, hx, hy, fun _ => Iff.rfl⟩
    have memProgram {d h q n} (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP ZM)) α p w v d h)
        (cert : Bl_query_mem_program_d (kp_pair_l (ZF.modelsKP ZM)) ω B o p l w k v d h q n) :
        Rd_entry_d q n G ↔ Rd_entry_d (e t) (e u) MemOut := by
      obtain_dep ⟨nw, dn, len₀, Nodes₀, root₀, prog, bound, spec⟩ := cert
      exact programRead true support nw dn prog bound (spec c X R source tr₀ point empty₀)
    obtain_dep ⟨d, h, dw, support⟩ := bl_query_support_exists_l ZM hw standard ord abc base
      ⟨m, mω, word⟩ ⟨m', mω', word'⟩
    obtain_dep ⟨dNat, nd⟩ := standard d dw
    obtain_dep ⟨Carrier, EqGraph, MemGraph, eq, eqLength, mem, memLength, graph, eqRow, memRow⟩ :=
      bl_query_program_graph_l ZM hw standard abc base label iω form mω word label' jω form' mω' word' nd support
    refine ⟨(rows.eq_read_l ZM ht hu left right).trans ⟨?_, ?_⟩,
      (rows.mem_read_l ZM ht hu left right).trans ⟨?_, ?_⟩⟩
    · rintro ⟨d₀, h₀, q, n, _, hs, cert, hq⟩
      exact (eqProgram hs cert).mp hq
    · intro hq
      have cert := (graph.eq_rows eq eqLength).mp eqRow
      exact ⟨d, h, eq, eqLength, dw, support, cert, (eqProgram support cert).mpr hq⟩
    · rintro ⟨d₀, h₀, q, n, _, hs, cert, hq⟩
      exact (memProgram hs cert).mp hq
    · intro hq
      have cert := (graph.mem_rows mem memLength).mp memRow
      exact ⟨d, h, mem, memLength, dw, support, cert, (memProgram support cert).mpr hq⟩
  exact ⟨G, EqRows, MemRows, table, rows, fun _ _ ha hb => (pairReads ha hb).1,
    fun _ _ ha hb => (pairReads ha hb).2⟩

end YesMetaZFC.SetTheory.InnerModel
