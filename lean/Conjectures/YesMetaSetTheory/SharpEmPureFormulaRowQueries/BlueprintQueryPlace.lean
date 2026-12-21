import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowFormula
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 同一支撑赋值在实际递增列各前缀中的放置 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 全枚举上的同一放置在任意覆盖支撑的有限前缀中保持。 -/
theoremₛ bl_query_place_tuple_l
    {ω α d h θ E H f n : M.Domain}
    (hw : M.IsOmega ω) (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d α)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) (place : Bl_query_place_d h E f)
    (nw : M.mem n ω) (dn : M.mem d n) :
    ∃ s, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
      Bl_query_place_d h s f := by
  have on := hw.members_areOrdinals (ZF.modelsKP Z) n nw
  have nθ : M.MemberSubset n θ := fun j jn => cover j (hw.transitive (ZF.modelsKP Z) n nw j jn)
  obtain_dep ⟨L, s, _, inside, restriction, bij, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z on nθ en inc
  refine ⟨s, (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l inside, increasing, ?_⟩
  intro j a ja x
  have jn := on.transitive d dn j (chart.input_mem_of_pairMember ja)
  exact (restriction.2 j x).trans
    ((show (M.mem j n ∧ Rd_entry_d j x E) ↔ Rd_entry_d j x E from
      ⟨And.right, fun jx => ⟨jn, jx⟩⟩).trans (place j a ja x))

/-- 一次构造支撑赋值，任意覆盖该支撑的自然数前缀都读取同一个赋值。 -/
theoremₛ bl_query_place_prefixes_l
    {ω α d h θ E H : M.Domain}
    (hw : M.IsOmega ω) (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d α)
    (ordered : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) h d)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    ∃ f, Bl_query_place_d h E f ∧ ∀ n, M.mem n ω → M.mem d n →
      ∃ s, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
        Bl_query_place_d h s f := by
  have sameIndex {j k a : M.Domain} (ja : Rd_entry_d j a h) (ka : Rd_entry_d k a h) :
      j = k := by
    have jd := chart.input_mem_of_pairMember ja
    have kd := chart.input_mem_of_pairMember ka
    rcases ordered.1.1.1.wellOrder.linear.compare j jd k kd with eq | lt | gt
    · exact Z.1.eq_of_same_members j k eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (ordered.2 j jd k kd lt a a ja ka)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (ordered.2 k kd j jd gt a a ka ja)).elim
  obtainₛ P, product := ⟪α ×ₖ H⟫
  obtainₛ f, spec := ⟪q ∈ P | ∃ a x j, KPair_d(q, a, x) ∧
    Rd_entry_d(j, a, h) ∧ Rd_entry_d(j, x, E)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read (a x : M.Domain) : Rd_entry_d a x f ↔
      ∃ j, Rd_entry_d j a h ∧ Rd_entry_d j x E := by
    constructor
    · rintro ⟨q, pair, qf⟩
      obtain_dep ⟨_, a', x', j, old, ja, jx⟩ := (spec q).mp qf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M old pair
      exact ⟨j, ja, jx⟩
    · rintro ⟨j, ja, jx⟩
      obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a x
      exact ⟨q, pair, (spec q).mpr
        ⟨(product q).mpr ⟨a, chart.output_mem_of_pairMember ja,
          x, en.output_mem_of_pairMember jx, pair⟩, a, x, j, pair, ja, jx⟩⟩
  have full {j a : M.Domain} (ja : Rd_entry_d j a h) (x : M.Domain) :
      Rd_entry_d j x E ↔ Rd_entry_d a x f := by
    refine ⟨fun jx => (read a x).mpr ⟨j, ja, jx⟩, ?_⟩
    intro ax
    obtain_dep ⟨k, ka, kx⟩ := (read a x).mp ax
    exact sameIndex ka ja ▸ kx
  have place : Bl_query_place_d h E f := fun j a ja x => full ja x
  exact ⟨f, place, fun _ nw dn => bl_query_place_tuple_l Z hw chart cover en inc place nw dn⟩

end YesMetaZFC.SetTheory.Internal
