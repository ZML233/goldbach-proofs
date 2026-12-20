import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.MaximalBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 沿弱迭代博弈的极大分支构造应答模型 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- Accept 的应答取原表的良基末模型。原树到该模型的分支逐节点可读。 -/
theoremₛ it_weak_accept_l {α T Q G j d}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (last : M.SuccessorOf α j)
    (jd : Rd_entry_d j d Q) (wf : It_wf_d (kp_pair_l (ZF.modelsKP Z)) d) :
    ∃ B X S, It_maximal_branch_d α T B ∧
      (∀ i, M.mem i B ↔ Rd_entry_d i j T) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S ∧
      Wf_rel_d X S ∧ ∀ d', Rd_entry_d j d' Q → d' = d := by
  obtain ⟨B, branch, read⟩ := it_last_maximal_branch_l Z diagram.order last
  obtain ⟨X, S, model⟩ := diagram.models j d jd
  exact ⟨B, X, S, branch, read, model, wf.read_l (kp_pair_l (ZF.modelsKP Z)) model,
    fun d' jd' => diagram.model_function.2 j d' d jd' jd⟩

/-- 极大分支有终点时从原模型表读应答。无终点时，沿原图取规范直极限。
    原图的过渡边只需保持并反映原子关系，足以检验这次应答的良基性。 -/
theoremₛ It_maximal_branch_d.response_l {α T Q G B}
    (branch : It_maximal_branch_d α T B) (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) :
    (∃ j d X S, M.mem j B ∧ (∀ i, M.mem i B ↔ Rd_entry_d i j T) ∧
      Rd_entry_d j d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S ∧ (It_wf_d (kp_pair_l (ZF.modelsKP Z)) d ↔ Wf_rel_d X S)) ∨
    (∃ δ U L A p H R q d C S, M.IsUnionOf δ B ∧ M.IsLimitOrdinal δ ∧
      (δ = α ∨ M.mem δ α) ∧ It_order_d δ U ∧ It_branch_d δ U B ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j δ) ∧
      (M.mem δ α → ¬ ∀ i, M.mem i B → Rd_entry_d i δ T) ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B L Q G A p H R ∧ Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S ∧ (It_wf_d (kp_pair_l (ZF.modelsKP Z)) d ↔ Wf_rel_d C S)) := by
  rcases It_maximal_branch_d.last_or_later_l diagram.order branch with ⟨j, hj, tip⟩ | next
  · obtain ⟨d, jd⟩ := (diagram.model_domain j).mp (branch.subset j hj)
    obtain ⟨X, S, model⟩ := diagram.models j d jd
    exact Or.inl ⟨j, d, X, S, hj, tip, jd, model,
      fun h => h.read_l (kp_pair_l (ZF.modelsKP Z)) model, fun wf => ⟨X, S, model, wf⟩⟩
  · obtain ⟨δ, U, union, limit, _, cutoff, order, _, cofinal, read, stop⟩ :=
      It_maximal_branch_d.limit_prefix_l Z diagram.order branch next
    obtain ⟨L, directed, restricted⟩ := It_branch_d.order_l (ZF.modelsKP Z) order cofinal
    have ls i j : Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T := by
      refine (restricted i j).trans (and_congr_right fun _ => and_congr_right fun hj => ?_)
      exact (read i j).trans (and_iff_left (cofinal.subset j hj))
    obtain ⟨V, transitive, qV⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) Q
    obtain ⟨A, p, H, R, system⟩ :=
      it_rel_system_kp_l (ZF.modelsKP Z) (ZF.separates_l Z) transitive qV diagram directed branch.subset ls
    obtain ⟨q, C, S, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
    obtain ⟨i, hi⟩ := branch.nonempty
    obtain ⟨c, ic⟩ := (diagram.model_domain i).mp (branch.subset i hi)
    obtain ⟨X, W, mx⟩ := diagram.models i c ic
    obtain ⟨x, hx⟩ := mx.2.1
    obtain ⟨a, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    have ha := (system.tags.nodes a).mpr ⟨i, x, hi, tag, c, X, W, ic, mx.1, hx⟩
    obtain ⟨v, hv, _⟩ := quotient.projection.2.1 a ha
    obtain ⟨d, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total C S
    have reply : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S := ⟨pair, ⟨v, hv⟩, quotient.graph, quotient.bounded⟩
    exact Or.inr ⟨δ, U, L, A, p, H, R, q, d, C, S, union, limit, cutoff, order, cofinal, read, stop,
      ls, system, quotient, classes, reply, fun h => h.read_l (kp_pair_l (ZF.modelsKP Z)) reply, fun wf => ⟨C, S, reply, wf⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
