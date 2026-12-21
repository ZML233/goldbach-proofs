import YesMetaZFC.SetTheory.Card.Aleph.Multiplication
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteCodeHistory
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.LayerPredicateTransport
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure

/-! # 同一正规测度给出的实数谓词源与有限后继码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原实数作为 Jensen 层中的名称。枚举、蓝图和扩张语言实数都使用同一个测度一集。 -/
structure Sharp_relative_measured_source_m (ω κ U a : M.Domain) where
  α : M.Domain
  X : M.Domain
  B : M.Domain
  c : M.Domain
  R : M.Domain
  H : M.Domain
  E : M.Domain
  J : M.Domain
  Δ : M.Domain
  D : M.Domain
  omega : M.IsOmega ω
  limit : M.IsLimitOrdinal κ
  real : M.MemberSubset a ω
  index_ordinal : M.IsOrdinal α
  layer : Ja_value_d a α X
  height : Ra_height_d κ X
  name_mem : M.mem a X
  empty : ∀ x, ¬ M.mem x B
  src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R
  measure : Nm_measure_d κ U
  large : M.mem H U
  enumeration : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ H
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E κ
  indiscernible : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H
  family : ∃ C Q S P T A F, Mc_family_d (ZF.modelsKP Z) ω κ c X B a C Q S P T J A F
  blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H J Δ
  code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H B D

/-- 从给定的正规测度和实数，构造高度恰为 κ 的命名层与内部公式码。 -/
theoremₛ sharp_relative_measured_source_exists_l {ω κ U a : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ)
    (measure : Nm_measure_d κ U) (real : M.MemberSubset a ω) :
    Nonempty (Sharp_relative_measured_source_m Z ω κ U a) := by
  have omegaCard := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω κ :=
    ⟨card, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (card.1.transitive ω above)⟩
  have limit := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw omegaCard infinite
  obtain ⟨α, X, oα, _, layer, height⟩ := ja_height_exists_l Z (A := a) hw limit
  have ωX : M.mem ω X := ((height ω).mp above).1
  have ha := sharp_predicate_real_mem_l Z oα layer ωX real
  obtain ⟨c, R, model, membership⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨a, ha⟩
  obtain ⟨B, empty, _⟩ := hw.1.1
  have small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ω :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun x hx => (empty x hx).elim)
  have omegaInfinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ω :=
    ⟨omegaCard, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ hx => hx)⟩
  obtain ⟨H, large, ind⟩ := mc_indiscernibles_l Z hw card.1 measure.ultra measure.normal
    measure.complete above omegaInfinite c X B a small
  obtain ⟨E, enumeration, increasing⟩ := nm_large_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z card.1
    measure.ultra measure.nonprincipal measure.complete large
  obtain ⟨C, Q, S, P, T, J, A, F, family⟩ := mc_family_exists_l Z hw κ c X B a
  obtain ⟨Δ, blueprint⟩ := bp_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ω c X B a H J
  obtain ⟨D, code⟩ := sharp_relative_real_exists_l Z ω c X B a H B
  exact ⟨{
    α := α
    X := X
    B := B
    c := c
    R := R
    H := H
    E := E
    J := J
    Δ := Δ
    D := D
    omega := hw
    limit := limit
    real := real
    index_ordinal := oα
    layer := layer
    height := height
    name_mem := ha
    empty := empty
    src := ⟨model, membership⟩
    measure := measure
    large := large
    enumeration := enumeration
    increasing := increasing
    indiscernible := ind
    family := ⟨C, Q, S, P, T, A, F, family⟩
    blueprint := blueprint
    code := code
  }⟩

/-- 实际枚举的值域严格共尾于原测度的基数。 -/
theoremₛ Sharp_relative_measured_source_m.cofinal_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a) : M.IsCofinalSubset source.H κ := by
  have cap := source.measure.ultra.1.1 source.H source.large
  have next := nm_large_unbounded_l Z source.limit.1 source.measure.ultra
    source.measure.nonprincipal source.measure.complete source.large
  exact ⟨source.limit, cap, fun x =>
    ⟨next x, fun ⟨y, hy, xy⟩ => source.limit.1.transitive y (cap y hy) x xy⟩⟩

/-- 从实际枚举的行取得命名模型中的坐标，同一蓝图证明这些坐标不可分辨。 -/
theoremₛ Sharp_relative_measured_source_m.relative_em_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a)
    {nx : Nonempty {x // M.mem x source.X}} :
    ∃ g : {i // M.mem i κ} → (rt_model_l source.X nx).Domain,
      (∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i.val (g i).val source.E) ∧
      (∀ x, M.mem x source.H ↔ ∃ i, (g i).val = x) ∧
      (∀ i j, M.mem i.val j.val → M.mem (g i).val (g j).val) ∧
      SharpRelativeIndiscernibles_d (N := rt_model_l source.X nx) ⟨a, source.name_mem⟩
        (fun b : {b // M.mem b source.B} => ⟨b.val, (source.empty b.val b.property).elim⟩) g := by
  let N := rt_model_l source.X nx
  have κX : M.MemberSubset κ source.X := fun x hx => ((source.height x).mp hx).1
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have Hκ : M.MemberSubset source.H κ := (source.cofinal_l Z).2.1
  have graph := source.enumeration.1.1
  have total (i : {i // M.mem i κ}) : ∃ x : N.Domain, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i.val x.val source.E := by
    obtain ⟨x, hx, row⟩ := graph.2.2 i.val i.property
    exact ⟨⟨x, κX x (Hκ x hx)⟩, row⟩
  obtain ⟨g, rows⟩ := Classical.axiomOfChoice total
  have inH (i : {i // M.mem i κ}) : M.mem (g i).val source.H :=
    graph.output_mem_of_pairMember (rows i)
  have ordered (i j : {i // M.mem i κ}) (ij : M.mem i.val j.val) : M.mem (g i).val (g j).val :=
    source.increasing.2 i.val i.property j.val j.property ij _ _ (rows i) (rows j)
  have range (x : M.Domain) : M.mem x source.H ↔ ∃ i, (g i).val = x := by
    constructor
    · intro hx
      obtain ⟨i, hi, row⟩ := source.enumeration.2 x hx
      exact ⟨⟨i, hi⟩, graph.1.2 i _ x (rows ⟨i, hi⟩) row⟩
    · rintro ⟨i, rfl⟩
      exact inH i
  obtain ⟨C, Q, S, P, T, A, F, family⟩ := source.family
  exact ⟨g, rows, range, ordered,
    sharp_relative_em_blueprint_l Z source.omega source.limit.1 source.src family source.blueprint
      source.indiscernible κX BX Hκ source.name_mem g inH ordered⟩

/-- 输出同一个真实实数中的公式编号、元数和码位，统一读取全部递增坐标元组。 -/
theoremₛ Sharp_relative_measured_source_m.read_expanded_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a)
    {nx : Nonempty {x // M.mem x source.X}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r i v, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q i ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i len v ∧ M.mem v ω ∧
      ∀ (g : Fin n → (rt_model_l source.X nx).Domain), (∀ j, M.mem (g j).val source.H) →
        (∀ j k, j < k → M.mem (g j).val (g k).val) →
        (M.mem v source.D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l source.X nx).Domain => M.mem x.val a)
          ⟨g, fun _ => ⟨a, source.name_mem⟩⟩ p) := by
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have Hκ : M.MemberSubset source.H κ := (source.cofinal_l Z).2.1
  have ext := rt_model_ext_l Z.1 (ja_value_trans_l (ZF.models_kpi_l Z) source.layer) nx
  exact source.code.read_expanded_l Z source.omega source.limit.1 source.src source.indiscernible
    BX Hκ source.empty source.name_mem ext p closed

/-- 用原测度源的四张资料图构造两行历史。递归取出的第二行就是同一个实数码。 -/
theoremₛ Sharp_relative_measured_source_m.two_row_history_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a) :
    ∃ one length C Xs Bs Hs F,
      M.SuccessorOf one source.B ∧ M.SuccessorOf length one ∧
      SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω source.B a length C Xs Bs Hs F ∧
      Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs source.B source.c source.X source.B source.H ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) one source.D F := by
  have zeroω := source.omega.empty_mem_l Z.1 source.empty
  obtain ⟨one, first, oneω⟩ := source.omega.1.2 source.B zeroω
  obtain ⟨length, second, lengthω⟩ := source.omega.1.2 one oneω
  have oneMem (x : M.Domain) : M.mem x one ↔ x = source.B := by
    constructor
    · intro hx
      rcases (first x).mp hx with hx | eq
      · exact (source.empty x hx).elim
      · exact Z.1.eq_of_same_members x source.B eq
    · rintro rfl
      exact first.predecessor_mem
  have constant (v : M.Domain) : ∃ G, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) source.B v G := by
    obtain ⟨target, singleton⟩ := KP.exists_singleton (ZF.modelsKP Z) v
    obtain ⟨G, graph, read⟩ :=
      ZF.exists_constantFunction Z (kp_pair_l (ZF.modelsKP Z)) (source := one) ((singleton v).mpr rfl)
    exact ⟨G, graph.1, (read source.B v).mpr ⟨first.predecessor_mem, rfl⟩⟩
  obtain ⟨C, funC, rowC⟩ := constant source.c
  obtain ⟨Xs, funX, rowX⟩ := constant source.X
  obtain ⟨Bs, funB, rowB⟩ := constant source.B
  obtain ⟨Hs, funH, rowH⟩ := constant source.H
  have sourceRow : Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs source.B source.c source.X source.B source.H :=
    ⟨rowC, rowX, rowB, rowH⟩
  have sources {s t : M.Domain} (ht : M.mem t length) (next : M.SuccessorOf t s) :
      ∃ c X B H, Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H := by
    have tOne : t = one := by
      rcases (second t).mp ht with small | eq
      · have tZero := (oneMem t).mp small
        rw [tZero] at next
        exact (source.empty s next.predecessor_mem).elim
      · exact Z.1.eq_of_same_members t one eq
    have hs : M.mem s one := by simpa only [tOne] using next.predecessor_mem
    have eq := (oneMem s).mp hs
    subst s
    exact ⟨source.c, source.X, source.B, source.H, sourceRow⟩
  have zeroIn := (second source.B).mpr (.inl first.predecessor_mem)
  obtain ⟨F, history⟩ := sharp_finite_code_history_l Z source.omega source.empty lengthω
    zeroIn source.real funC funX funB funH (@sources)
  obtain ⟨d, row⟩ := (history.sequence.2.2 one).mp second.predecessor_mem
  have eq := Sharp_relative_real_d.unique_l Z (history.step first history.start row sourceRow) source.code
  exact ⟨one, length, C, Xs, Bs, Hs, F, first, second, history, sourceRow, eq ▸ row⟩

end YesMetaZFC.SetTheory.InnerModel
