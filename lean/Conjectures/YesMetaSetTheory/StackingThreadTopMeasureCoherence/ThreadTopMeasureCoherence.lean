import Conjectures.YesMetaSetTheory.StackingThreadTopMeasureCoherence.ThreadTopMeasureTrace
import Conjectures.YesMetaSetTheory.StackingThreadTopMeasureCoherence.ThreadOrdinalReadback
import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadDoddSupport
import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadDoddSupportBound
import Conjectures.YesMetaSetTheory.StackingThreadTopExtenderRepresentativeSequence.TopExtenderRepresentatives

/-! # 贯穿迟阶段的顶扩张子测度行

Schimmerling 引理 4.6 的活跃侧在一个共同界之后搬运可数列上所有的
有限支撑。固定的低序数来自坍塌和极限投影，被移动的高坐标来自 Dodd
参数。带谓词映射比较两边实际顶扩张子测度行在测试集合上的值。
-/

namespace YesMetaZFC.SetTheory.Ideal

open Definitional.Project InnerModel Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同侧壳上的数据。映射图由真实坍塌图和真实极限投影给出。
    测度族的源载体可与携带谓词的壳载体不同。 -/
structure Thread_top_node_d
    (ω μ A p R H e' i X E Q G L J e j P c S X₀ V : M.Domain)
    {Y U c' S' : M.Domain} (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' Y U S') : Prop where
  stage : Thread_stage_d A p R i X E Q G
  predicate : Spred_d (kp_pair_l (ZF.modelsKP Z)) c Q P S
  elementary : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c S c' S' j predicate.1 target.1
  projection : ∀ b u, Rd_entry_d b u j ↔ ∃ x, Rd_entry_d x b G ∧ Rd_entry_d x u H
  closed : Rd_closed_d Q
  naturals : M.MemberSubset ω Q
  low : M.MemberSubset i L
  high : M.MemberSubset e L
  parameterImage : Rd_entry_d e e' j
  parameterFinite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω e
  indices : ∀ b, M.mem b J ↔ Ei_d ω L b
  measure : Em_source_d ω μ L X₀ V
  top : Thread_top_measure_trace_d V P

/-- 给定极限侧的可数超幂商列，在任意指定下界之后找到共同指标界。
    每个严格更后的壳都有实际原像支撑列。对应测度行在该壳映射所及的
    测试集合上相合，同时保留原商列的支撑与源函数代表。 -/
theorem stacking_thread_top_measure_coherence_l
    {ω κ μ ν B L₀ A p T R Y H P U c' e' ξ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν) (small : M.mem ω κ)
    (club : Oc_club_d ν B) (after : M.mem ξ ν)
    (index : ∀ i j, Rd_entry_d i j L₀ ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L₀ A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H → (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y))
    (moves : Thread_ordinal_moves_d A p R T)
    (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' Y U P)
    (shells : ∀ i, M.mem i B → ∃ X E Q G L J e j P₀ c S X₀ V,
      Thread_top_node_d Z ω μ A p R H e' i X E Q G L J e j P₀ c S X₀ V target)
    {L' X₁ R₁ V' J' O D A₁ p₁ T₁ R₂ q C W s : M.Domain}
    (family : Em_source_d ω μ L' X₁ V')
    (ultrapower : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L' X₁ R₁ V' J' O D A₁ p₁ T₁ R₂)
    (quotient : Di_limit_d A₁ p₁ T₁ R₂ q C W) (seq : Fn0_d ω C s)
    (supportSplit : ∀ z, M.mem z L' → M.mem z ν ∨ M.mem z e')
    (top : Thread_top_measure_trace_d V' U) :
    ∃ A' F' τ, Fn0_d ω J' A' ∧ Fn0_d ω X₁ F' ∧ M.mem τ B ∧ M.mem ξ τ ∧
      (∀ n a f x, Rd_entry_d n a A' → Rd_entry_d n f F' → Rd_entry_d n x s → Ep_repr_d q a f x) ∧
      ∀ i, M.mem i B → M.mem τ i → ∃ X E Q G L J e j P₀ c S X₀ V G',
        Thread_top_node_d Z ω μ A p R H e' i X E Q G L J e j P₀ c S X₀ V target ∧
        Fn0_d ω J G' ∧
        ∀ n b a, Rd_entry_d n b G' → Rd_entry_d n a A' →
          Rd_entry_d b a j ∧
          (∃ k, M.mem k ω ∧ Fn0_d k L b ∧ Fn0_d k L' a ∧
            ∀ m x y, Rd_entry_d m x b → Rd_entry_d m y a →
              Rd_entry_d x y j ∧ (M.mem y ν → M.mem y i ∧ x = y) ∧ (M.mem x e ↔ M.mem y e')) ∧
          ∃ U₀ U₁, Rd_entry_d b U₀ V ∧ Rd_entry_d a U₁ V' ∧
            ∀ w w', Rd_entry_d w w' j → (M.mem w U₀ ↔ M.mem w' U₁) := by
  obtain ⟨A', F', supports, functions, representatives⟩ :=
    stacking_top_representative_sequence_l Z hw dc family ultrapower quotient seq
  have split n a m z (na : Rd_entry_d n a A') (mz : Rd_entry_d m z a) :
      M.mem z ν ∨ M.mem z e' := by
    obtain ⟨k, _, support, _⟩ := (ultrapower.indices a).mp (supports.bound_l na).2
    exact supportSplit z (support.bound_l mz).2
  obtain ⟨τ, τB, ξτ, below, _⟩ :=
    stacking_thread_dodd_support_bound_l Z hw cofinality small club after
      (fun a aJ => (ultrapower.indices a).mp aJ) supports split
  obtain ⟨_, cofinal⟩ := cofinality.hasCofinalSequence
  have height := cofinal.isLimitOrdinal.1
  have stages i (hi : M.mem i B) : ∃ X E Q G, Thread_stage_d A p R i X E Q G := by
    obtain ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V, row⟩ := shells i hi
    exact ⟨X, E, Q, G, row.stage⟩
  refine ⟨A', F', τ, supports, functions, τB, ξτ, representatives, ?_⟩
  intro i iB τi
  obtain ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V, row⟩ := shells i iB
  have fixed z (zi : M.mem z i) : Rd_entry_d z z j := by
    obtain ⟨x, xX, xz⟩ := row.stage.collapse.onto z (row.stage.below z zi)
    have xA := ((row.stage.carrier x).mp xX).1
    obtain ⟨u, _, xu⟩ := limit.projection.2.1 x xA
    have eq := stacking_thread_fix_below_l Z height club index system limit transitive
      read stages moves iB row.stage z x u zi xz xu
    exact (row.projection z z).mpr ⟨x, xz, eq ▸ xu⟩
  have lowAt n a m z (na : Rd_entry_d n a A') (mz : Rd_entry_d m z a) (zν : M.mem z ν) :
      M.mem z i :=
    (height.mem (club.1.1 i iB)).transitive τ τi z (below n a m z na mz zν)
  have splitAt n a m z (na : Rd_entry_d n a A') (mz : Rd_entry_d m z a) :
      M.mem z i ∨ M.mem z e' :=
    (split n a m z na mz).imp (lowAt n a m z na mz) id
  obtain ⟨G', sourceSupports, transported⟩ :=
    stacking_thread_dodd_support_sequence_l Z hw row.predicate target row.elementary
      row.stage.collapse.transitive transitive row.closed row.naturals
      row.low row.high row.parameterImage row.parameterFinite fixed row.indices
      ultrapower.indices supports splitAt
  refine ⟨X, E, Q, G, L, J, e, j, P₀, c, S, X₀, V, G', row, sourceSupports, ?_⟩
  intro n b a nb na
  obtain ⟨ba, k, kω, bSupport, aSupport, coordinates⟩ := transported n b a nb na
  obtain ⟨U₀, bRow⟩ := row.measure.total k b kω bSupport
  obtain ⟨U₁, aRow⟩ := family.total k a kω aSupport
  refine ⟨ba, ⟨k, kω, bSupport, aSupport, ?_⟩, U₀, U₁, bRow, aRow, ?_⟩
  · intro m x y mx my
    obtain ⟨xy, lowFixed, parameter⟩ := coordinates m x y mx my
    exact ⟨xy, fun yν => ⟨lowAt n a m y na my yν, lowFixed (lowAt n a m y na my yν)⟩, parameter⟩
  · intro w w' ww'
    exact stacking_top_measure_rows_l Z row.predicate target row.elementary
      row.stage.collapse.transitive transitive row.closed row.top top ba ww' bRow aRow

end YesMetaZFC.SetTheory.Ideal
