import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorCoherence
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredWindowReadback

/-! # 同一正规历史的任意指定后继及两个具名实例 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个一元码位读取两个原层及两个目标枚举的临界行，并共用全类移位。 -/
def Sharp_measured_successor_critical_read_d {ω κ U zero a D : M.Domain}
    {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (p : LpExpandedFormula 1) : Prop :=
  let left := edge.short_window
  let right := edge.long_window
  Rd_entry_d κ κ (left.image edge.agreement.short_source.E) ∧
  Rd_entry_d κ κ (right.image edge.agreement.long_source.E) ∧
  ∃ len q l P r num bit, Num_d 1 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l P r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
    Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
    Sharp_measured_named_source_read_d Z left left.shift D bit p ∧
    Sharp_measured_named_source_read_d Z right left.shift D bit p ∧
    Sharp_measured_named_tuple_read_d Z left left.shift D bit p
      (fun _ => ⟨κ, left.inside κ left.critical_in_window⟩) ∧
    Sharp_measured_named_tuple_read_d Z right left.shift D bit p
      (fun _ => ⟨κ, right.inside κ right.critical_in_window⟩)

theoremₛ Sharp_measured_successor_readback_m.read_critical_l
    {ω κ U zero a D : M.Domain} {measure : Nm_measure_d κ U}
    (edge : Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed) :
    Sharp_measured_successor_critical_read_d Z edge p := by
  obtain ⟨len, q, l, P, r, num, bit, arity, form, number, pair, bitω,
    sourceLeft, sourceRight, left, right⟩ :=
    edge.read p closed
  refine ⟨edge.critical_rows.1, edge.critical_rows.2,
    len, q, l, P, r, num, bit, arity, form, number, pair, bitω, sourceLeft, sourceRight, ?_, ?_⟩
  · exact left (fun _ => ⟨κ, edge.short_window.inside κ edge.short_window.critical_in_window⟩)
      (fun _ => edge.short_window.critical_in_window) (fun i j lt => (by omega : False).elim)
  · exact right (fun _ => ⟨κ, edge.long_window.inside κ edge.long_window.critical_in_window⟩)
      (fun _ => edge.long_window.critical_in_window) (fun i j lt => (by omega : False).elim)

variable (C : M.Models ZFC)

/-- 在规范限制的短域中指定任一实际后继，沿长、短图取得同一对行及命名读回。 -/
theoremₛ SharpMeasuredCodeHistory_d.successor_readback_l
    {ω κ U zero A₀ n m F G s t : M.Domain}
    (short : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F)
    (long : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G)
    (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (next : M.SuccessorOf t s) (inShort : M.mem t n) :
    ∃ a D, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D G ∧
      Nonempty (Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) := by
  have sIn := short.sequence.1.transitive t inShort s next.predecessor_mem
  obtain ⟨a, prior⟩ := (short.sequence.2.2 s).mp sIn
  obtain ⟨D, row⟩ := (short.sequence.2.2 t).mp inShort
  obtain ⟨priorG, rowG, ⟨agreement⟩⟩ :=
    short.step_agree_l C long cut hw card above measure empty next prior row
  exact ⟨a, D, prior, row, priorG, rowG, agreement.successor_readback_l C above⟩

/-- 从同一个纯码独立生成两段历史，任意指定的内部有限后继有共同的原码位和全类移位。 -/
theoremₛ Sharp_pure_real_d.measured_successor_readback_l
    {ω κ U zero X R H A₀ n m s t : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω) (mω : M.mem m ω)
    (zeroIn : M.mem zero n) (lengths : M.MemberSubset n m)
    (next : M.SuccessorOf t s) (inShort : M.mem t n) :
    ∃ F G a D, SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D G ∧
      Nonempty (Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure) := by
  obtain ⟨F, G, short, long, cut⟩ :=
    code.measured_history_restriction_l (ZFC.models_zf_l C) hw card above measure empty nω mω zeroIn lengths
  obtain ⟨a, D, prior, row, priorG, rowG, readback⟩ :=
    short.successor_readback_l C long cut hw card above measure empty next inShort
  exact ⟨F, G, a, D, short, long, cut, prior, row, priorG, rowG, readback⟩

/-- 两条已构造的边分别读取 `zero-sharp-sharp` 和 `zero-3-sharp` 的实际后继实数。 -/
theoremₛ Sharp_pure_real_d.measured_two_successors_readback_l {ω κ U X R H A₀ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U) :
    ∃ zero one two n m F G A₁ A₂,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
      M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ G ∧
      ∃ (first : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero A₀ A₁ measure)
        (second : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero A₁ A₂ measure),
        (∀ (p : LpExpandedFormula 1), p.FreeClosed → Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) first p) ∧
        (∀ (p : LpExpandedFormula 1), p.FreeClosed → Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) second p) := by
  obtain ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
    short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, ⟨first⟩, ⟨second⟩⟩ :=
    code.measured_two_successors_agree_l C hw card above measure
  obtain ⟨firstRead⟩ := first.successor_readback_l C above
  obtain ⟨secondRead⟩ := second.successor_readback_l C above
  exact ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
    short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, firstRead, secondRead,
    firstRead.read_critical_l (ZFC.models_zf_l C), secondRead.read_critical_l (ZFC.models_zf_l C)⟩

end YesMetaZFC.SetTheory.InnerModel
