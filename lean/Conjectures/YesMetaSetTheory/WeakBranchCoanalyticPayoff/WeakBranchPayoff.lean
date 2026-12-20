import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakTailLimitPayoff
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Enumeration
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 由分支阶段的实际枚举得到直极限收益码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 阶段与行内编号的乘积满射到实际带标号代表域。 -/
theorem it_tag_countable_l {ω α τ Q G B E A p R : M.Domain}
    (hω : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α τ Q G)
    (inside : M.MemberSubset B α) (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ω)
    (enum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω α Q E) (tags : It_tag_d B Q A p R) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω := by
  obtainₛ D, product := ⟪B × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  have coordinate {v i n : M.Domain} (hv : M.mem v D) (pair : KPair_d M v i n) :
      M.mem i B ∧ M.mem n ω := by
    obtain ⟨i', hi, n', hn, pair'⟩ := (product v).mp hv
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨hi, hn⟩
  obtain ⟨_, family⟩ := diagram.family_l Z
  obtainₛ f, fn, graph := ⟪v ∈ D ↦ a ∈ A |
    ∃ i n e x, KPair_d(v, i, n) ∧ Rd_entry_d(i, e, E) ∧
      Rd_entry_d(n, x, e) ∧ KPair_d(a, i, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro v hv
    obtain ⟨i, hi, n, hn, pair⟩ := (product v).mp hv
    obtain ⟨e, row⟩ := (enum.domain i).mp (inside i hi)
    obtain ⟨c, X, S, model, sm⟩ := diagram.model_l Z (inside i hi)
    obtain ⟨x, _, nx⟩ := (enum.rows i e c X S row model sm.1).1.2.1 n hn
    obtain ⟨a, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    exact ⟨a, i, n, e, x, pair, row, nx, tag⟩
  case unique =>
    rintro v hv a b ⟨i, n, e, x, pair, row, nx, tag⟩
      ⟨j, m, d, y, pair', row', my, tag'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    have sameRow := enum.function.2 i d e row' row
    subst d
    obtain ⟨c, X, S, model, sm⟩ := diagram.model_l Z (inside i (coordinate hv pair).1)
    have values := fn0_function_l (ZF.modelsKP Z) (enum.rows i e c X S row model sm.1).1
    have sameValue := values.1.2 n y x my nx
    subst y
    exact ((kp_pair_l (ZF.modelsKP Z))).unique tag tag'
  case bound =>
    rintro v a hv ⟨i, n, e, x, pair, row, nx, tag⟩
    have hi := (coordinate hv pair).1
    obtain ⟨c, X, S, model, sm⟩ := diagram.model_l Z (inside i hi)
    have hx := ((enum.rows i e c X S row model sm.1).1.bound_l nx).2
    exact (tags.nodes a).mpr ⟨i, x, hi, tag, (ep_at_read_l family model sm.1).mpr hx⟩
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f D A := by
    intro a ha
    obtain ⟨i, x, hi, tag, atStage⟩ := (tags.nodes a).mp ha
    obtain ⟨e, row⟩ := (enum.domain i).mp (inside i hi)
    obtain ⟨c, X, S, model, sm⟩ := diagram.model_l Z (inside i hi)
    have hx := (ep_at_read_l family model sm.1).mp atStage
    obtain ⟨n, hn, nx⟩ := (enum.rows i e c X S row model sm.1).2 x hx
    obtain ⟨v, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i n
    have hv := (product v).mpr ⟨i, hi, n, hn, pair⟩
    exact ⟨v, hv, (graph v a).mpr ⟨hv, i, n, e, x, pair, row, nx, tag⟩⟩
  obtainₛ g, hg := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have productCount := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hω count ⟨g, hg.1⟩ product
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z (hω.isOrdinal (ZF.modelsKP Z)) productCount fn onto

/-- 对带统一阶段枚举的可数分支，构造规范直极限和检测其良基性的实际实数。 -/
theorem it_branch_real_payoff_l {ω B J z o α τ Q G Cb E U : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α τ Q G) (branch : It_branch_d α τ Cb)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Cb ω) (enum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω α Q E)
    (payoff : ∀ w, M.mem w U ↔ M.mem w B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J z o w) :
    ∃ L A p H R q C S e w, It_system_d Cb L Q G A p H R ∧
      Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω ∧ M.mem w B ∧
      (∀ i, Wlp_field_d (kp_pair_l (ZF.modelsKP Z)) ω J z o w i ↔ ∃ a c, Rd_entry_d a c q ∧ Rd_entry_d c i e) ∧
      (∀ a b c d i j, Rd_entry_d a c q → Rd_entry_d b d q → Rd_entry_d c i e → Rd_entry_d d j e →
        (Wlp_edge_d (kp_pair_l (ZF.modelsKP Z)) ω J o w i j ↔ Di_rel_d p H R a b)) ∧
      (Wf_rel_d C S ↔ M.mem w U) := by
  obtain ⟨L, order, restricted⟩ := It_branch_d.order_l (ZF.modelsKP Z) diagram.order branch
  obtain ⟨A, p, H, R, system⟩ := it_system_l Z space.1 diagram order branch.subset restricted
  have countA := it_tag_countable_l Z space.1 diagram branch.subset count enum system.tags
  obtain ⟨q, C, S, limit, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  obtain ⟨e, w, inject, real, field, edges, wf⟩ :=
    di_limit_real_payoff_l Z space pairing hz ho different limit countA payoff
  exact ⟨L, A, p, H, R, q, C, S, e, w, system, limit, classes, inject, real, field, edges, wf⟩

end YesMetaZFC.SetTheory.LargeCardinal
