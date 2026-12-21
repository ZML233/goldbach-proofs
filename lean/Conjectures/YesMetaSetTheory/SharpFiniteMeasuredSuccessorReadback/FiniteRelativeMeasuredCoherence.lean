import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredHistory
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.PureFormulaReal

/-! # 同一正规测度的有限历史限制 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个历史在共同定义域的每个内部位置有同一个值。 -/
theoremₛ SharpMeasuredCodeHistory_d.row_agree_l {ω κ U zero A₀ n m F G : M.Domain}
    (short : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ n F)
    (long : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ m G)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω) (lengths : M.MemberSubset n m) :
    ∀ {i a b}, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i a F → M.PairMember (kp_pair_l (ZF.modelsKP Z)) i b G → a = b := by
  obtain ⟨P, power⟩ := ZF.exists_powerSet Z ω
  obtainₛ Bad, read := ⟪i ∈ n | ¬ (∃ a ∈ P, rd_entry0_sat_l(i,a,F) ∧ rd_entry0_sat_l(i,a,G))⟫ via₀ (ZF.modelsKP Z)
  have noBad (i : M.Domain) (hi : M.mem i Bad) : False := by
    obtain ⟨j, hj, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨i, hi⟩
    obtain ⟨jn, different⟩ := (read j).mp hj
    by_cases nonempty : ∃ k, M.mem k j
    · obtain ⟨k, _, next⟩ := hw.exists_predecessor_of_mem_of_nonempty Z
        (hw.transitive (ZF.modelsKP Z) n nω j jn) nonempty
      have kn := short.sequence.1.transitive j jn k next.predecessor_mem
      have previous : ∃ a, M.mem a P ∧ Rd_entry_d k a F ∧ Rd_entry_d k a G := by
        apply Classical.byContradiction
        intro missing
        exact minimal k ((read k).mpr ⟨kn, missing⟩) next.predecessor_mem
      obtain ⟨a, _, priorF, priorG⟩ := previous
      obtain ⟨x, rowF⟩ := (short.sequence.2.2 j).mp jn
      obtain ⟨y, rowG⟩ := (long.sequence.2.2 j).mp (lengths j jn)
      have eq := Sharp_measured_step_d.unique_l Z hw ord above measure
        (short.step next priorF rowF) (long.step next priorG rowG)
      subst y
      exact different ⟨x, (power x).mpr (short.real_row rowF), rowF, rowG⟩
    · have eq : j = zero := Z.1.eq_of_empty_l (fun k hk => nonempty ⟨k, hk⟩) empty
      subst j
      exact different ⟨A₀, (power A₀).mpr (short.real_row short.start), short.start, long.start⟩
  intro i a b rowF rowG
  have inFirst := (short.sequence.2.2 i).mpr ⟨a, rowF⟩
  have same : ∃ x, M.mem x P ∧ Rd_entry_d i x F ∧ Rd_entry_d i x G :=
    Classical.byContradiction (fun missing => noBad i ((read i).mpr ⟨inFirst, missing⟩))
  obtain ⟨x, _, first, second⟩ := same
  exact (short.sequence.2.1.2 i a x rowF first).trans (long.sequence.2.1.2 i b x rowG second).symm

/-- 短历史等于从长历史分离出的规范函数图限制。 -/
theoremₛ SharpMeasuredCodeHistory_d.canonical_restriction_l
    {ω κ U zero A₀ n m F G : M.Domain}
    (short : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ n F)
    (long : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ m G)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω) (lengths : M.MemberSubset n m) :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F G n := by
  obtain ⟨P, power⟩ := ZF.exists_powerSet Z ω
  have graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G m P := by
    refine ⟨long.sequence.2.1, long.sequence.2.2, ?_⟩
    intro i hi
    obtain ⟨a, row⟩ := (long.sequence.2.2 i).mp hi
    exact ⟨a, (power a).mpr (long.real_row row), row⟩
  obtain ⟨R, bounded⟩ := res0_exists_l (ZF.modelsKP Z) G n P
  have cut := res0_restriction_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) graph) bounded
  have eq : F = R := by
    apply short.sequence.2.1.1.eq_of_pairMember_iff Z.1 cut.1
    intro i a
    constructor
    · intro rowF
      have hi := (short.sequence.2.2 i).mpr ⟨a, rowF⟩
      obtain ⟨b, rowG⟩ := (long.sequence.2.2 i).mp (lengths i hi)
      have eq := short.row_agree_l Z long hw ord above measure empty nω lengths rowF rowG
      subst b
      exact (cut.2 i a).mpr ⟨hi, rowG⟩
    · intro row
      obtain ⟨hi, rowG⟩ := (cut.2 i a).mp row
      obtain ⟨b, rowF⟩ := (short.sequence.2.2 i).mp hi
      have eq := short.row_agree_l Z long hw ord above measure empty nω lengths rowF rowG
      subst b
      exact rowF
  exact eq.symm ▸ cut

/-- 从同一个纯公式码独立递归两次，较短输出就是较长输出的规范内部限制。 -/
theoremₛ Sharp_pure_real_d.measured_history_restriction_l
    {ω κ U zero X R H A₀ n m : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω) (mω : M.mem m ω)
    (zeroIn : M.mem zero n) (lengths : M.MemberSubset n m) :
    ∃ F G, SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F G n := by
  have real : M.MemberSubset A₀ ω := fun v hv => ((code v).mp hv).1
  obtain ⟨F, short⟩ := sharp_measured_code_history_l Z hw card above measure empty nω zeroIn real
  obtain ⟨G, long⟩ := sharp_measured_code_history_l Z hw card above measure empty mω
    (lengths zero zeroIn) real
  exact ⟨F, G, short, long, short.canonical_restriction_l Z long hw card.1 above measure empty nω lengths⟩

end YesMetaZFC.SetTheory.InnerModel
