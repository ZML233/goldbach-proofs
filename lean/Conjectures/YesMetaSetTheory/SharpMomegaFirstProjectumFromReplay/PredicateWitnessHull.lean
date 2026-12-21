import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTarski
import YesMetaZFC.SetTheory.FinitaryHullCardinal

/-! # 在给定良序上的带谓词 Σ₁ 见证闭包

谓词只解释查询。选择见证时使用载体的给定良序，因而可以在同一个
Jensen 层增加顶谓词，仍用被动层的实际良序。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ra_s1_select_d / ra_s1_select_m (ω c X u W T S p x) in M using J :=
  ⟪x ∈ X ∧ ∃ t ∈ T, ∃ s ∈ S, ∃ a i,
    KPair_d(p, t, s) ∧ KPair_d(t, a, i) ∧ Ssk_wit_d(ω, c, X, u, a, i, s, x) ∧
    (∀ y ∈ X, Rd_entry_d(y, x, W) → ¬ Ssk_wit_d(ω, c, X, u, a, i, s, y))⟫

include Z in
private theoremₛ ra_s1_least_l {ω c X u W a i s : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (ex : ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x) :
    ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x ∧
      ∀ y, M.mem y X → Rd_entry_d y x W → ¬ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s y := by
  obtainₛ E, marks := ⟪x ∈ X | Ssk_wit_d(ω, c, X, u, a, i, s, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨x, xe, least⟩ := order.least E (fun y ye => ((marks y).mp ye).1)
    (ex.imp fun y hy => (marks y).mpr hy)
  have hx := (marks x).mp xe
  refine ⟨x, hx.1, hx.2, fun y yX yx yes => ?_⟩
  rcases (least y ((marks y).mpr ⟨yX, yes⟩)).imp_left (Z.1.eq_of_same_members x y) with eq | xy
  · exact order.linear.2.1.1 y yX (eq ▸ yx)
  · exact order.linear.2.1.1 y yX (order.linear.2.1.2 y yX x hx.1 y yX yx xy)

private theoremₛ ra_s1_select_unique_l {ω c X u W T S p x y : M.Domain}
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X)
    (hx : Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x) (hy : Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p y) :
    x = y := by
  obtain_dep ⟨xX, t, _, s, _, a, i, tag, label, yes, least⟩ := hx
  obtain_dep ⟨yX, t', _, s', _, a', i', tag', label', yes', least'⟩ := hy
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M label label'
  rcases (order.linear.2.2 x xX y yX).imp_left (Z.1.eq_of_same_members x y) with eq | xy | yx
  · exact eq
  · exact (least' x xX xy yes).elim
  · exact (least y yX yx yes').elim

/-- 实际见证表只包括合法内部 Σ₁ 查询。外层良序在每个非空见证集上选最小值。 -/
theoremₛ ra_s1_witness_table_l {ω c X u W : M.Domain}
    (hw : M.IsOmega ω) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) W X) :
    ∃ C T S D G,
      (∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) T ω ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D X ∧
      ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x := by
  obtain_dep ⟨Codes, forms⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtainₛ C, marks := ⟪a ∈ Codes | ∃ n F r, Ss1_formula_d(ω, a, n, F, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have codes a : M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r :=
    (marks a).trans ⟨And.right, fun h => by
      obtain_dep ⟨n, F, r, ha⟩ := h
      exact ⟨(forms a).mpr ⟨n, F, r, ha.1⟩, n, F, r, ha⟩⟩
  obtainₛ T, labels := ⟪C × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨S, params⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw X
  obtainₛ B, bound := ⟪T × S⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, dom := ⟪p ∈ B | ∃ x, ra_s1_select_sat_l(ω, c, X, u, W, T, S, p, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ G, graph, read :=
    ⟪p ∈ D ↦ x ∈ X | ra_s1_select_sat_l(ω, c, X, u, W, T, S, p, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound => exact fun _ _ _ yes => yes.1
  case unique => exact fun _ _ _ _ yes yes' => ra_s1_select_unique_l Z order yes yes'
  have lookup p x : Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p x :=
    (read p x).trans ⟨And.right, fun yes => by
      have pB : M.mem p B := by
        obtain_dep ⟨_, t, tT, s, sS, _, _, tag, _, _, _⟩ := yes
        exact (bound p).mpr ⟨t, tT, s, sS, tag⟩
      exact ⟨(dom p).mpr ⟨pB, x, yes⟩, yes⟩⟩
  obtain_dep ⟨i, inj⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun a ha => ((marks a).mp ha).1)
  obtain_dep ⟨j, codeInj⟩ := scode_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw forms
  obtainₛ J, id := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have labelCount :=
    ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inj codeInj) ⟨J, id.1⟩ labels
  exact ⟨C, T, S, D, G, codes, labels, labelCount, params, graph, lookup⟩

/-- 内部 ω 步闭包承接每个原生 Σ₁ 查询的见证。同一选择表用于有限参数列和大小界。 -/
theoremₛ ra_s1_witness_hull_l (ZC : M.Models ZFC) {ω c X u W A : M.Domain}
    (hw : M.IsOmega ω)
    (order : M.IsSetCodedWellOrder
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) W X)
    (sub : M.MemberSubset A X)
    (small : M.CardinalLessOrEqual
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A ω) :
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ C T S D G H,
      (∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d J ω a n F r) ∧
      M.IsCartesianProduct J T C ω ∧ Fseq_space_d J ω X S ∧
      M.IsSetFunctionFromTo J G D X ∧
      (∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d J ω c X u W T S p x) ∧
      Fc_hull_d J ω X T G A H ∧ M.CardinalLessOrEqual J H ω ∧ Ssk_closed_d J ω c X u C H := by
  let ZZ := ZFC.models_zf_l ZC
  let J := kp_pair_l (ZF.modelsKP ZZ)
  obtain_dep ⟨C, T, S, D, G, codes, labels, count, params, graph, read⟩ :=
    ra_s1_witness_table_l ZZ (c := c) (u := u) hw order
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l J ZZ hw (T := T) graph sub
  obtainₛ j, id := ⟪idₛ(ω)⟫ using J
  have inf : M.IsInfiniteCardinal J ω ω := ⟨ZF.omega_cardinal_l J ZZ hw, j, id.1⟩
  refine ⟨C, T, S, D, G, H, codes, labels, params, graph, read, hull,
    ZFC.fc_hull_bound_l J ZC hw inf graph count small hull, ?_⟩
  intro a i n s aC iω nω fs ex
  obtain_dep ⟨t, ht⟩ := J.total a i
  obtain_dep ⟨p, hp⟩ := J.total t s
  have tT := (labels t).mpr ⟨a, aC, i, iω, ht⟩
  have sS := (params s).mpr ⟨n, nω, fs.mono_target_l J hull.2.1⟩
  obtain_dep ⟨x, xX, yes, least⟩ := ra_s1_least_l ZZ order ex
  have gx := (read p x).mpr ⟨xX, t, tT, s, sS, a, i, hp, ht, yes, least⟩
  exact ⟨x, hull.2.2.1 x ⟨n, s, t, p, nω, fs, tT, hp, gx⟩, yes⟩

/-- 将闭包见证编译为内部查询，再取得实际 \(\Sigma_1\) 子结构和传递坍塌。 -/
theoremₛ spred_s1_witness_collapse_l {ω c X A R u C H : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (code : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (cl : Rd_closed_d X) (sub : M.MemberSubset H X) (uH : M.mem u H)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C H) :
    ∃ B D f j, Rd_closed_d H ∧ M.TransitiveSet B ∧ Mc_iso_d H B f ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H ∧ (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y f) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y f := by
  obtain_dep ⟨d, S, substructure⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP Z)) Z code.1 sub ⟨u, uH⟩
  have witness : ∀ {n} {p : Formula 1 (n+1)}, Pr_sigma1_d p → p.FreeClosed →
      ∀ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) code.1.2.1) n,
        (∀ i, M.mem (ρ.bound i).val H) → (∃ x, Formula.satisfies (ρ.push x) p) →
        ∃ x, M.mem x.val H ∧ Formula.satisfies (ρ.push x) p := by
    intro n p hp cp ρ inside ex
    obtain_dep ⟨a, m, F, r, i, b, s, ha, iω, bω, fs, read⟩ :=
      pr_s1_query_l Z hw code tr sub uH hp cp ρ inside
    have available : ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
      obtain ⟨y, hy⟩ := ex
      exact ⟨y.val, y.property, (read y).mpr hy⟩
    obtain_dep ⟨x, hx, yes⟩ := closed a i b s ((codes a).mpr ⟨m, F, r, ha⟩) iω bω fs available
    exact ⟨⟨x, sub x hx⟩, hx, (read ⟨x, sub x hx⟩).mp yes⟩
  have rud : Rd_closed_d H := by
    intro k x y z hx hy hz w val
    have xX := sub x hx
    have yX := sub y hy
    have zX := sub z hz
    have wX := cl k x y z xX yX zX w val
    let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) code.1.2.1) 3 :=
      ⟨Fin.cases ⟨x, xX⟩ (Fin.cases ⟨y, yX⟩ (fun _ => ⟨z, zX⟩)), fun _ => ⟨x, xX⟩⟩
    let q := (jc_rud_s k).code.erase
    have read (t : {y // M.mem y X}) :
        Formula.satisfies (ρ.push t) (pr_base_m q) ↔ Rd_fun_d k x y z t.val := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) code tr _ _ (jc_rud_s k).delta0]
      simp only [jc_rud_s, schema_read, rd_graph_sat_l (ZF.modelsKP Z)]
      rfl
    obtain_dep ⟨t, th, yes⟩ := witness
      (.bounded (.pure (jc_rud_s k).delta0)) (pr_base_closed_l q (jc_rud_s k).code.closed) ρ
      (Fin.cases hx (Fin.cases hy (fun _ => hz))) ⟨⟨w, wX⟩, (read ⟨w, wX⟩).mpr val⟩
    exact rd_fun_unique_l Z.1 ((read t).mp yes) val ▸ th
  obtain_dep ⟨B, D, f, j, trans, iso, elem, bij, inverse, pred⟩ := spred_s1sub_collapse_l Z hw tr code substructure
    (spred_s1sub_of_witness_l (ZF.modelsKP Z) code substructure witness)
  exact ⟨B, D, f, j, rud, trans, iso, elem, bij, inverse, pred⟩

end YesMetaZFC.SetTheory.InnerModel
