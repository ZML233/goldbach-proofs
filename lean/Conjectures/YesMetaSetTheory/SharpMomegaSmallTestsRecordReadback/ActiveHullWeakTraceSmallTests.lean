import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTraceRecord
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullLeastReturn.ActiveHullRecordTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.Card.Finite

/-! # 原主动见证记录的小测试集

层内单射给出临界点长的满测试列。局部传递载体的序数截面给出层内支撑界，
用于生成原顶谓词的弱迹及原五字段见证记录。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Momega_trace_inverse_d / momega_trace_inverse_m (C f base T i) in M using ext :=
  ⟪rd_entry0_sat_l(T, i, f) ∨ (Formula.satisfies_extensionalEq_iff_eq(T, base) ∧
    ∀ S ∈ C, ¬ rd_entry0_sat_l(S, i, f))⟫

/-- 已有层内单射时，在同层反转其图并用指定成员填补未命中的索引。 -/
private theoremₛ momega_trace_enumerate_l {E α X κ C f base : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (κX : M.mem κ X)
    (cX : M.mem C X) (fX : M.mem f X) (baseC : M.mem base C)
    (inject : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ) :
    ∃ g, M.mem g X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C ∧
      ∀ T, M.mem T C → ∃ i, M.mem i κ ∧ Rd_entry_d i T g := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ momega_trace_inverse_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..)
      (.conj (.atom ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))) }
  let ρ : Env M 3 := ⟨fun i => [base, f, C].get i, fun _ => f⟩
  have sat T i : φ.toBinarySchema.denote ρ T i ↔ Momega_trace_inverse_d C f base T i := by
    simp only [φ, schema_read, momega_trace_inverse_sat_l Z.1] <;> rfl
  have total i (_ : M.mem i κ) : ∃ T, M.mem T C ∧ φ.toBinarySchema.denote ρ T i := by
    rcases Classical.em (∃ T, M.mem T C ∧ Rd_entry_d T i f) with ⟨T, tC, entry⟩ | miss
    · exact ⟨T, tC, (sat T i).mpr (.inl entry)⟩
    · exact ⟨base, baseC, (sat base i).mpr (.inr ⟨rfl, fun T tC row => miss ⟨T, tC, row⟩⟩)⟩
  have baseX := (ja_value_trans_l (ZF.models_kpi_l Z) source) C cX base baseC
  obtain_dep ⟨g, gX, fn, read⟩ := ja_uniform_l Z oa source κX cX φ ρ
    (Fin.cases baseX (Fin.cases fX (Fin.cases cX (fun i => i.elim0)))) total
  refine ⟨g, gX, fn0_function_l (ZF.modelsKP Z) fn, ?_⟩
  intro T tC
  obtain_dep ⟨i, iκ, Ti⟩ := inject.1.2.2 T tC
  obtain_dep ⟨S, _, iS⟩ := fn.2.1 i iκ
  rcases (sat S i).mp (read i S iS) with Si | ⟨_, miss⟩
  · have same := inject.2 S T i Si Ti
    exact ⟨i, iκ, same ▸ iS⟩
  · exact (miss T tC Ti).elim

include Z in
/-- 同一传递载体中的原支撑列落在载体序数部与顶长的交内。 -/
private theoremₛ momega_trace_support_l {E α X U L : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (uX : M.mem U X)
    (tu : M.TransitiveSet U) (oL : M.IsOrdinal L) :
    ∃ ξ, M.mem ξ X ∧ M.MemberSubset ξ L ∧
      ∀ b n, M.mem b U → Fn0_d n L b → Fn0_d n ξ b := by
  obtain_dep ⟨ξ, ξX, part⟩ := ja_ordinal_part_l Z oa source uX
  obtain_dep ⟨θ, oθ, θpart⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tu
  have same : θ = ξ := Z.1.eq_of_same_members θ ξ (fun t => (θpart t).trans (part t).symm)
  have oξ : M.IsOrdinal ξ := same ▸ oθ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oξ oL with eq | ξL | Lξ
  · exact ⟨L, eq ▸ ξX, fun _ h => h, fun _ _ _ fn => fn⟩
  · refine ⟨ξ, ξX, oL.transitive ξ ξL, ?_⟩
    intro b n bU fn
    exact fn.retarget_l (fun _ t entry => (part t).mpr
      ⟨(rd_entry_transitive_l tu bU entry).2, oL.mem (fn.bound_l entry).2⟩)
  · have lX := (ja_value_trans_l (ZF.models_kpi_l Z) source) ξ ξX L Lξ
    exact ⟨L, lX, fun _ h => h, fun _ _ _ fn => fn⟩

/-- 层内小测试集覆盖局部顶命中时，原记录表能读到原局部见证的同一首值。
内部有限测试集经同层有限序列闭性取得所需单射。记录在原主动层读回同一查询。 -/
theoremₛ sharp4MOmega_small_tests_record_l
    {ω E P B α β μ X Y j κ k K R L S₀ F zero one A C base
      U D e S u a i s x c Q n P₀ r : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y) (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ h, M.mem h Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (oneX : M.mem one X) (oL : M.IsOrdinal L)
    (cX : M.mem C X) (baseC : M.mem base C)
    (testSmall : (∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ) ∨ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω C)
    (uX : M.mem U X) (tu : M.TransitiveSet U) (cut : Ra_cut_d A U D)
    (localShape : Spred_d (kp_pair_l (ZF.modelsKP Z)) e U D S) (aX : M.mem a X) (uu : M.mem u U)
    (iw : M.mem i ω) (xu : M.mem x U) (localTrue : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω e U u a i s x)
    (tests : ∀ p b T q H, M.mem p U → KPair_d M p one q → KPair_d M q b T →
      Rd_entry_d b H F → M.mem T H → M.mem T C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A Q) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P₀ r) :
    ∃ w, M.mem w X ∧ Momega_record_value_d (ZF.modelsKP Z) A u a i s w x ∧
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
  have small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ := by
    rcases testSmall with inLayer | ⟨l, lw, bound⟩
    · exact inLayer
    · obtain_dep ⟨m, h, mw, _, bij⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z
        (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z sourceCode.omega) lw bound
      have cl := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
      have tr := sourceCode.transitive
      have hX := rd_finite_seq_mem_l Z sourceCode.omega cl cX mw (bij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (tr C cX))
      have mX := tr ω sourceCode.omega_mem m mw
      obtain_dep ⟨f, fX, inv, _⟩ := ja_inverse_bij_l Z lim.1 source mX cX hX bij
      have mκ := crit.ordinal.transitive m (sourceCode.below m mw)
      exact ⟨f, fX, inv.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) mκ, inv.1.2⟩
  obtain_dep ⟨f, fX, inject⟩ := small
  obtain_dep ⟨g, gX, gfn, onto⟩ := momega_trace_enumerate_l Z lim.1 source crit.source cX fX baseC inject
  obtain_dep ⟨ξ, ξX, support, finite⟩ := momega_trace_support_l Z lim.1 source uX tu oL
  have queries p b T q H (pu : M.mem p U) (tag : KPair_d M p one q)
      (pair : KPair_d M q b T) (row : Rd_entry_d b H F) (hit : M.mem T H) :
      (∃ m, M.mem m ω ∧ Fn0_d m ξ b) ∧ M.mem T C := by
    have qU := (tag.mem_l M tu pu).2
    have bU := (pair.mem_l M tu qU).1
    obtain_dep ⟨m, _, mw, fn, _, _⟩ := family.measure b H row
    exact ⟨⟨m, mw, finite b m bU fn⟩, tests p b T q H pu tag pair row hit⟩
  obtain_dep ⟨w, v, wX, head, _, _, record⟩ := sharp4MOmega_weak_trace_local_record_l
    Z lim ob ab source target sourceCode acceptable height μY large emb crit derived family active ne
    zeroX oneX ξX support gX cX gfn onto uX tu cut localShape aX uu iw xu localTrue queries
  have read := (momega_witness_record_value_l Z sourceCode.omega source hs ha iw wX record).2
  exact ⟨w, wX, momega_record_value_iff_l.mpr ⟨v, record, head⟩, head ▸ read⟩

end YesMetaZFC.SetTheory.InnerModel
