import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalMeasureReal
import YesMetaZFC.SetTheory.DependentChoice

/-! # 正规坍塌对角值的一阶证书与内部轨道界

把同一有界商、投影和 Mostowski 坍塌的字段写成原语言公式。
对角值的唯一性将该公式的所有输出识别为原复合图的值。
原 ZF 递归由此在对象 ω 上产生轨道，实际值域的序数界承载全部标准项。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 同一实际商和坍塌的集合字段，加上常值代表的投影与坍塌条目。 -/
private set_predicate Nu_diagonal_syntax_d / nu_diagonal_syntax_m (κ U a x) in M using I :=
  ⟪∃ X R c G p C T Y J,
    Formula.satisfies_isTransitive_iff(X) ∧
    (∀ f, f ∈ G ↔ Fn0_d(κ, X, f)) ∧
    (∀ v w, Rd_entry_d(v, w, R) ↔ v ∈ X ∧ w ∈ X ∧ v ∈ w) ∧
    rp_model_sat_l(κ, X, U, R, c, G, p, C, T) ∧
    Formula.satisfies_isTransitive_iff(Y) ∧ Wc_graph_d(C, T, J) ∧
    Formula.satisfies_isFunctionFromTo_iff(J, C, Y) ∧
    (∀ v w y, Formula.satisfies_orderedPairMem_iff(v, y, J) →
      Formula.satisfies_orderedPairMem_iff(w, y, J) → v = w) ∧
    (∀ y ∈ Y, ∃ v ∈ C, Formula.satisfies_orderedPairMem_iff(v, y, J)) ∧
    (∀ v w y z, Rd_entry_d(v, y, J) → Rd_entry_d(w, z, J) →
      (Rd_entry_d(v, w, T) ↔ y ∈ z)) ∧
    ∃ f b, Rs_const_d(κ, a, f) ∧ Rd_entry_d(f, b, p) ∧ Rd_entry_d(b, x, J)⟫

private noncomputable def nu_diagonal_iter_s : BinarySchema 3 where
  code := closedₛ .disj
    (.conj (Formula.isZeroLengthSequence 𝒞 (.bound 1))
      (Formula.extensionalEq .newest (.bound 2)))
    (.disj (.existsE
      (.conj (Formula.isSuccessorLengthSequenceWithLast 𝒞 (.bound 2) .newest)
        (nu_diagonal_syntax_m (𝒞 := 𝒞) (.bound 5) (.bound 4) .newest (.bound 1))))
      (Formula.isLimitLengthSequenceWithUnion 𝒞 (.bound 1) .newest))

private theorem nu_diagonal_iter_sat_l (hE : Extensional M)
    (ρ : Env M 3) (s x : M.Domain) :
    (nu_diagonal_iter_s (𝒞 := 𝒞)).denote ρ s x ↔
      M.IsZeroSuccessorLimitStep I (fun x => x = ρ.bound 0)
        (Nu_diagonal_syntax_d I (ρ.bound 2) (ρ.bound 1)) s x := by
  simp only [nu_diagonal_iter_s, schema_eval, Structure.IsZeroSuccessorLimitStep,
    Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_isZeroLengthSequence_iff I hE,
    Formula.satisfies_isSuccessorLengthSequenceWithLast_iff I hE,
    Formula.satisfies_isLimitLengthSequenceWithUnion_iff I hE,
    Formula.satisfies_extensionalEq_iff_eq hE, nu_diagonal_syntax_sat_l I hE,
    Definitional.Term.eval_newest]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
variable {ω κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)

/-- 一阶证书的常值商类，逐项给出原正规复合图的同一个对角值。 -/
private theorem nu_diagonal_syntax_read_l {a x : M.Domain}
    (cert : Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U a x) : Nu_diagonal_value_d (ZFC.models_zf_l hZFC) hU a x := by
  obtain ⟨X, R, c, G, p, C, T, Y, J, trX, functions, membership, model,
    trY, collapse, fn, inj, onto, member, f, b, const, fb, bx⟩ := cert
  have injective : M.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) J := fun v w y hv hw =>
    (ZFC.models_zf_l hZFC).1.eq_of_same_members v w (inj v w y hv hw)
  have h : Nu_bounded_collapse_d (ZFC.models_zf_l hZFC) κ U X R c G p C T Y J :=
    ⟨⟨trX, functions, membership, model⟩, trY, collapse, ⟨⟨fn, injective⟩, onto⟩, member⟩
  have bounded := model.map.functions f (model.map.projection.input_mem_of_pairMember fb)
  have ff := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) bounded
  let rep : Nu_rep_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ := ⟨f, ff.1, ff.2.1⟩
  exact ⟨nu_class_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 rep, ⟨rep, const, rfl⟩,
    X, R, c, G, p, C, T, Y, J, h, b, ⟨rep, fb, rfl⟩, bx⟩

include hU in
private theorem nu_diagonal_syntax_exists_l (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (complete : Ed_complete_d κ κ U) (a : M.Domain) :
    ∃ x, Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U a x := by
  obtain ⟨X, tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) a
  obtain ⟨R, c, G, p, C, T, stage⟩ :=
    nu_bounded_stage_exists_l (ZFC.models_zf_l hZFC) hU tc.1 ⟨a, tc.2.1⟩
  obtain ⟨Y, J, h⟩ := nu_bounded_collapse_exists_l hZFC hU hw wκ complete stage
  obtain ⟨q, f, const, fq⟩ := nu_image_total_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 (ZFC.models_zf_l hZFC) a
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) f.graph κ X :=
    ⟨f.function, f.domain, fun i hi => ⟨a, tc.2.1, const i hi⟩⟩
  obtain ⟨b, hb, fb⟩ := stage.model.map.projection.2.2 f.graph
    ((stage.functions f.graph).mpr (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) fn))
  obtain ⟨x, _, bx⟩ := h.bijection.1.1.2.2 b hb
  have injective (v w y : M.Domain) (hv : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) v y J) (hs : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) w y J) :
      M.SameMembers v w := by
    have eq := h.bijection.1.2 v w y hv hs
    subst w
    intro z
    exact Iff.rfl
  exact ⟨x, X, R, c, G, p, C, T, Y, J, stage.transitive, stage.functions,
    stage.membership, stage.model, h.transitive, h.graph, h.bijection.1.1,
    injective, h.bijection.2, h.member_iff, f.graph, b, const, fb, bx⟩

/-- 原对角图的一阶证书驱动内部 ω 递归，其实际值域给出外部标准轨道的序数严格上界。 -/
theoremₛ nu_diagonal_orbit_bound_l (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (complete : Ed_complete_d κ κ U)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) hU a (d a))
    (s : Nat → M.Domain) (ord : ∀ n, M.IsOrdinal (s n))
    (next : ∀ n, s (n + 1) = d (s n)) :
    ∃ b, M.IsOrdinal b ∧ ∀ n, M.mem (s n) b := by
  have total (a : M.Domain) :
      ∃ x, Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U a x ∧
        ∀ y, Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U a y → y = x := by
    obtain ⟨x, hx⟩ := nu_diagonal_syntax_exists_l hZFC hU hw wκ complete a
    exact ⟨x, hx, fun y hy => Nu_diagonal_value_d.unique_l
      (nu_diagonal_syntax_read_l hZFC hU hy) (nu_diagonal_syntax_read_l hZFC hU hx)⟩
  let ρ : Env M 3 := ⟨Fin.cases (s 0) (Fin.cases U (fun _ => κ)), fun _ => s 0⟩
  have sat (g x : M.Domain) :
      (nu_diagonal_iter_s (𝒞 := kpair_convention_l)).denote ρ g x ↔
        M.IsZeroSuccessorLimitStep (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (fun x => x = s 0) (Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U) g x :=
    nu_diagonal_iter_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC).1 ρ g x
  have hop : M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ((nu_diagonal_iter_s (𝒞 := kpair_convention_l)).denote ρ) := by
    have ht := ZF.zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences (ZFC.models_zf_l hZFC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      (fun x => x = s 0) (Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U)
      ⟨s 0, rfl, fun _ h => h⟩ total
    intro g hg
    obtain ⟨x, hx, unique⟩ := ht g hg
    exact ⟨x, (sat g x).mpr hx, fun y hy => unique y ((sat g y).mp hy)⟩
  obtain ⟨G, recursive⟩ := ZF.recursiveSequence_exists (ZFC.models_zf_l hZFC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ρ
    (nu_diagonal_iter_s (𝒞 := kpair_convention_l)) hop (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l hZFC)))
  have first (a : M.Domain) (empty : ∀ x, ¬ M.mem x a)
      (x : M.Domain) (edge : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a x G) : x = s 0 := by
    have aw := (recursive.1.2.2 a).mpr ⟨x, edge⟩
    obtain ⟨g, restriction, value⟩ := recursive.2 a aw x edge
    have zero : M.IsZeroLengthSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) g :=
      ⟨a, recursive.1.restriction aw restriction, empty⟩
    rcases (sat g x).mp value with hx | ⟨y, hy, _⟩ | hx
    · exact hx.2
    · exact (zero.not_successorLength (ZFC.models_zf_l hZFC).1 hy).elim
    · exact (zero.not_limitLength (ZFC.models_zf_l hZFC).1 hx).elim
  have step (i j x y : M.Domain) (succ : M.SuccessorOf j i)
      (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) i x G) (jy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) j y G) :
      Nu_diagonal_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ U x y := by
    have iw := (recursive.1.2.2 i).mpr ⟨x, ix⟩
    have jw := (recursive.1.2.2 j).mpr ⟨y, jy⟩
    obtain ⟨g, restriction, value⟩ := recursive.2 j jw y jy
    have last : M.IsSuccessorLengthSequenceWithLast (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) g x :=
      ⟨i, recursive.1.1.mem iw, j, succ, recursive.1.restriction jw restriction,
        (restriction.2 i x).mpr ⟨succ.predecessor_mem, ix⟩⟩
    rcases (sat g y).mp value with hy | ⟨z, hz, hy⟩ | hy
    · exact (hy.1.not_successorLength (ZFC.models_zf_l hZFC).1 last).elim
    · have same := hz.last_eq (ZFC.models_zf_l hZFC).1 last
      subst z
      exact hy
    · exact (last.not_limitLength (ZFC.models_zf_l hZFC).1 hy).elim
  have rows : ∀ n a, Num_d n a → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a (s n) G := by
    intro n
    induction n with
    | zero =>
      intro a na
      obtain ⟨x, ax⟩ := (recursive.1.2.2 a).mp (num_mem_l (ZFC.models_zf_l hZFC).1 hw na)
      exact first a na x ax ▸ ax
    | succ n ih =>
      intro a na
      have aω := num_mem_l (ZFC.models_zf_l hZFC).1 (k := n + 1) hw na
      obtain ⟨p, np, succ⟩ := na
      have hit := ih p np
      obtain ⟨y, ay⟩ := (recursive.1.2.2 a).mp aω
      have same : y = d (s n) := Nu_diagonal_value_d.unique_l
        (nu_diagonal_syntax_read_l hZFC hU (step p a (s n) y succ hit ay)) (values (s n))
      rw [next n]
      exact same ▸ ay
  obtain ⟨X, range⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l hZFC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) recursive.1.2.1 recursive.1.2.2
  obtain ⟨T, singleton⟩ := KP.exists_singleton (ZF.modelsKP (ZFC.models_zf_l hZFC)) X
  obtain ⟨b, ob, bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l (ZFC.models_zf_l hZFC)) T
  refine ⟨b, ob, fun n => ?_⟩
  obtain ⟨a, na⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) n
  exact bound X ((singleton X).mpr rfl) (s n) ((range (s n)).mpr ⟨a, rows n a na⟩) (ord n)

end YesMetaZFC.SetTheory.LargeCardinal
