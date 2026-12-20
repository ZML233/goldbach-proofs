import Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum.PredicateCoreProjectum
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreQueries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage

/-! # 第一核对投影子集的回读

第一度 universality 给原层中每个投影子集提供一个由低序数实参和标准参数生成
的规范 Skolem 值。该值在第一壳中。沿逆坍塌取原像，再在第一核中截取，
即可把整个子集取回核中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 原层内的每个投影子集都是一个规范 Skolem 值在投影上的截口。 -/
def Ra_univ1_d (k : M.Models KP) (ω A C ρ p : M.Domain) : Prop :=
  ∀ β L, M.IsOrdinal β → Ra_order_value_d A β C L →
    ∀ W, M.mem W C → M.MemberSubset W ρ →
      ∃ v a n F r i e s, M.mem v C ∧ Ra_sw_val_d k A C L p a i s v ∧
        Ss1_formula_d (kp_pair_l k) ω a n F r ∧ M.mem i ω ∧ M.mem e ω ∧
        M.IsSetFunctionFromTo (kp_pair_l k) s e ρ ∧
        ∀ x, M.mem x W ↔ M.mem x v ∧ M.mem x ρ

private theoremₛ Ra_c1_d.trace_mem_of_hull_value_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b W v : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (wC : M.mem W C) (vH : M.mem v H)
    (read : ∀ x, M.mem x W ↔ M.mem x v ∧ M.mem x ρ) : M.mem W B := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  by_cases inside : M.mem ρ B
  · obtain_dep ⟨q, qB, qv⟩ := h.range.2 v vH
    obtain_dep ⟨_, _, _, _, src, dst, f⟩ := h.embedding
    let φ : Delta0UnarySchema 1 := {
      code := closedₛ .mem .newest (.bound 1)
      delta0 := deltaₛ .mem .. }
    let η : Env M 1 := ⟨fun _ => ρ, fun _ => ρ⟩
    obtain_dep ⟨E, eB, cut⟩ := ja_separation_l Z h.level.1 h.level.2.1 qB φ η (fun _ => inside)
    have trace x : M.mem x E ↔ M.mem x q ∧ M.mem x ρ :=
      (cut x).trans (and_congr_right fun _ => by
        simp only [φ, η, schema_read, Formula.satisfies_mem_iff]
        rfl)
    have same x (xr : M.mem x ρ) : M.mem x q ↔ M.mem x v :=
      (f.s0_l I).mem_l k src dst (h.fixed x xr) qv
    have eq : E = W := Z.1.eq_of_same_members E W fun x => (trace x).trans
      ((⟨fun ⟨hx, xr⟩ => ⟨(same x xr).mp hx, xr⟩,
         fun ⟨hx, xr⟩ => ⟨(same x xr).mpr hx, xr⟩⟩ :
         (M.mem x q ∧ M.mem x ρ) ↔ (M.mem x v ∧ M.mem x ρ)).trans (read x).symm)
    exact eq ▸ eB
  · obtain ⟨_, same, _, _, _⟩ := h.sound_at_core_height_l Z hw oa hC hs hp inside
    exact same.symm ▸ wC

/-- Universality 使原层与第一核包含相同的投影子集。 -/
theoremₛ Ra_c1_d.universal_readback_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (universal : Ra_univ1_d (ZF.modelsKP Z) ω A C ρ p) (sub : M.MemberSubset W ρ) :
    M.mem W B ↔ M.mem W C := by
  let I := kp_pair_l (ZF.modelsKP Z)
  refine ⟨fun wB => h.low_subset_mem_l Z hw oa hC hs hp wB sub, fun wC => ?_⟩
  obtain_dep ⟨T, β, L, seed, ob, order, hull⟩ := h.hull
  obtain_dep ⟨v, a, n, F, r, i, e, s, vC, val, ha, iw, ew, fn, read⟩ :=
    universal β L ob order W wC sub
  have low : M.MemberSubset ρ H := fun x hx => hull.1 x ((seed x).mpr (.inl hx))
  have pH := hull.1 p ((seed p).mpr (.inr rfl))
  have vH := hull.2.1.2 p pH a n F r ha i iw e ew s (fn.mono_target_l I low) v vC val
  exact h.trace_mem_of_hull_value_l Z hw oa hC hs hp wC vH read

/-- 取回原层的规范选值，得到核内的 universality 见证。 -/
theoremₛ Ra_c1_d.universality_preimage_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b d S u : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (hd : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B D S)
    (up : Rd_entry_d u p j) (universal : Ra_univ1_d (ZF.modelsKP Z) ω A C ρ p) :
    Ra_univ1_d (ZF.modelsKP Z) ω D B ρ u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  intro γ L' og ord' W wB sub
  have wC := h.low_subset_mem_l Z hw oa hC hs hp wB sub
  obtain_dep ⟨_, β, L, _, ob, ord, _⟩ := h.hull
  obtain_dep ⟨v, a, n, F, r, i, e, s, vC, val, ha, iw, ew, fn, read⟩ :=
    universal β L ob ord W wC sub
  obtain ⟨aa, ii, ss⟩ := h.fixes_query_parameters_l Z hw oa hC hs hp.1 ha iw ew fn
  obtain_dep ⟨d', S', c', R', src, dst, f⟩ := h.embedding
  obtain ⟨ed, es⟩ := spred_unique_l I Z.1 src hd
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 dst hs
  subst d'
  subst S'
  subst c'
  subst R'
  obtain_dep ⟨q, qv, value⟩ :=
    (f.sw_graph_l Z h.level.1 h.level.2.1 oa hC og ord' ob ord hd hs up aa ii ss).2 v vC val
  have same x (xr : M.mem x ρ) : M.mem x q ↔ M.mem x v :=
    (f.s0_l I).mem_l k hd hs (h.fixed x xr) qv
  exact ⟨q, a, n, F, r, i, e, s, f.inject.1.input_mem_of_pairMember qv, value, ha, iw, ew, fn,
    fun x => (read x).trans
      ⟨fun ⟨xv, xr⟩ => ⟨(same x xr).mpr xv, xr⟩, fun ⟨xq, xr⟩ => ⟨(same x xr).mp xq, xr⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
