import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTrace
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActivePremouse

/-! # 原顶扩张子在有界支撑与测试集上的片段

主动顶扩张子的原子查询编码为支撑与测试集的有序对。有界片段保留同一派生图的
全部正答案，因此在其查询域上也核验负答案。两种构造分别使用原移位的弱迹与
原完成行给出的规范短图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
/-- 原顶扩张子在支撑界和测试集上的实际片段。 -/
set_predicate Momega_extender_fragment_d / momega_extender_fragment_m (ω ξ C F D) in M using ext :=
  ⟪∀ p, p ∈ D ↔ ∃ a T, kpair0_sat_l(p, a, T) ∧
    (∃ n ∈ ω, fn0_sat_l(n, ξ, a)) ∧ T ∈ C ∧
    ∃ U, rd_entry0_sat_l(a, U, F) ∧ T ∈ U⟫

theoremₛ Momega_extender_fragment_d.entry_l (k : M.Models KP)
    {ω ξ C F D a T : M.Domain} (fragment : Momega_extender_fragment_d ω ξ C F D) :
    Rd_entry_d a T D ↔
      (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ M.mem T C ∧ ∃ U, Rd_entry_d a U F ∧ M.mem T U := by
  constructor
  · rintro ⟨p, pair, pD⟩
    obtain_dep ⟨b, S, pair', hb, hS, test⟩ := (fragment p).mp pD
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨hb, hS, test⟩
  · rintro ⟨ha, hT, test⟩
    obtain_dep ⟨p, pair⟩ := (kp_pair_l k).total a T
    exact ⟨p, pair, (fragment p).mpr ⟨a, T, pair, ha, hT, test⟩⟩

theoremₛ Momega_extender_fragment_d.unique_l (ext : Extensional M)
    {ω ξ C F D D' : M.Domain} (fragment : Momega_extender_fragment_d ω ξ C F D)
    (other : Momega_extender_fragment_d ω ξ C F D') : D = D' :=
  ext.eq_of_same_members D D' (fun p => (fragment p).trans (other p).symm)

/-- 缩小支撑界和测试集，在同一原图上的小片段是大片段的实际有界限制。 -/
theoremₛ Momega_extender_fragment_d.restrict_l (k : M.Models KP)
    {ω ξ ξ' C C' F D D' S : M.Domain}
    (fragment : Momega_extender_fragment_d ω ξ C F D)
    (larger : Momega_extender_fragment_d ω ξ' C' F D')
    (space : Fseq_space_d (kp_pair_l k) ω ξ S)
    (support : M.MemberSubset ξ ξ') (tests : M.MemberSubset C C') :
    Res0_d D D' S C := by
  have widen {a : M.Domain} : (∃ n, M.mem n ω ∧ Fn0_d n ξ a) →
      ∃ n, M.mem n ω ∧ Fn0_d n ξ' a := by
    rintro ⟨n, nw, ha⟩
    exact ⟨n, nw, ha.mono_target_l support⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p pD
    obtain_dep ⟨a, T, pair, ha, hT, test⟩ := (fragment p).mp pD
    exact (larger p).mpr ⟨a, T, pair, widen ha, tests T hT, test⟩
  · intro p pD
    obtain_dep ⟨a, T, pair, ⟨n, nw, ha⟩, hT, _⟩ := (fragment p).mp pD
    exact ⟨a, (space a).mpr ⟨n, nw, fn0_function_l k ha⟩, T, hT, pair⟩
  · intro a ha T hT
    obtain_dep ⟨n, nw, fn⟩ := (space a).mp ha
    have short : ∃ n, M.mem n ω ∧ Fn0_d n ξ a := ⟨n, nw, fn0_of_function_l k fn⟩
    exact (fragment.entry_l k).trans
      ⟨fun h => (larger.entry_l k).mpr ⟨widen short, tests T hT, h.2.2⟩,
        fun h => ⟨short, hT, ((larger.entry_l k).mp h).2.2⟩⟩

variable (Z : M.Models ZF)

/-- Mitchell–Steel 1.1。把原弱迹的顶标签去掉，输出原扩张子的有序对片段。 -/
theoremₛ sharp4MOmega_extender_fragment_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g C : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (ξX : M.mem ξ X) (support : M.MemberSubset ξ L)
    (gX : M.mem g X) (cX : M.mem C X) (gfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C)
    (onto : ∀ T, M.mem T C → ∃ i, M.mem i κ ∧ Rd_entry_d i T g) :
    ∃ D, M.mem D X ∧ Momega_extender_fragment_d ω ξ C F D := by
  obtain_dep ⟨V, J, _, jX, cut, bounds⟩ :=
    sharp4MOmega_weak_top_trace_l Z lim ob ab source target sourceCode
      acceptable height μY large emb crit derived family active ne oneX ξX support gX cX gfn onto
  let KpI := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l KpI lim.1 source).1
  have tx := sourceCode.transitive
  obtain_dep ⟨D, dX, ran⟩ := cl.exists_l (ZF.modelsKP Z) .range jX jX jX
  refine ⟨D, dX, fun q => ?_⟩
  constructor
  · intro qD
    obtain_dep ⟨o, p, tag, pJ⟩ := (ran q).mp qD
    obtain ⟨pV, pA⟩ := ((ra_cut_iff_l.mp cut) p).mp pJ
    obtain_dep ⟨a, T, q', ha, hT, tag', pair⟩ := (bounds p).mp pV
    obtain rfl := (kpair_injective_l M tag' tag).2
    obtain_dep ⟨n, nw, fn⟩ := ha
    obtain_dep ⟨U, row⟩ := family.total n a nw (fn.mono_target_l support)
    have aX := rd_finite_seq_mem_l Z sourceCode.omega cl oneX nw
      (fn0_function_l (ZF.modelsKP Z) (fn.mono_target_l (tx ξ ξX)))
    have test := (active.measure_l ne family row ((active p).mp pA).1 aX (tx C cX T hT) tag' pair).mp pA
    exact ⟨a, T, pair, ⟨n, nw, fn⟩, hT, U, row, test⟩
  · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, hT, U, row, hit⟩
    obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total one q
    have aX := rd_finite_seq_mem_l Z sourceCode.omega cl oneX nw
      (fn0_function_l (ZF.modelsKP Z) (fn.mono_target_l (tx ξ ξX)))
    have tX := tx C cX T hT
    have qX := cl .opair a T a aX tX aX q (rd_opair_value_l Z.1 pair)
    have pX := cl .opair one q one oneX qX oneX p (rd_opair_value_l Z.1 tag)
    have pA := (active.measure_l ne family row pX aX tX tag pair).mpr hit
    have pV := (bounds p).mpr ⟨a, T, q, ⟨n, nw, fn⟩, hT, tag, pair⟩
    exact (ran q).mpr ⟨one, p, tag, ((ra_cut_iff_l.mp cut) p).mpr ⟨pV, pA⟩⟩

variable (ext : Extensional M) in
private set_predicate Momega_fragment_test_d / momega_fragment_test_m (S C H G p) in M using ext :=
  ⟪∃ a ∈ S, ∃ T ∈ C, ∃ U ∈ H,
    kpair0_sat_l(p, a, T) ∧ rd_entry0_sat_l(a, U, G) ∧ T ∈ U⟫

/-- 同一原图的实际短截取已在层中时，有界分离直接给出片段和原测度读法。 -/
theoremₛ momega_extender_fragment_of_short_l
    {E α X ω κ K R ξ C F G : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hξ : M.mem ξ X) (hC : M.mem C X) (hG : M.mem G X)
    (short : Momega_support_cut_d ω ξ F G) :
    ∃ D, M.mem D X ∧ Momega_extender_fragment_d ω ξ C F D := by
  obtain_dep ⟨S, sX, space⟩ := (source.sequences_l (ZF.modelsKP Z)).1 ξ hξ
  obtain_dep ⟨H, hX, th, gh⟩ := ja_transitive_enclosure_l Z level hG
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  obtain_dep ⟨P, pX, product⟩ := ja_prod_l (ZF.modelsKP Z) cl sX hC
  let ρ : Env M 4 := ⟨Fin.cases S (Fin.cases C (Fin.cases H (fun _ => G))), fun _ => G⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ momega_fragment_test_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Momega_fragment_test_d S C H G p := by
    simp only [φ, schema_read, momega_fragment_test_sat_l Z.1] <;> rfl
  obtain_dep ⟨D, dX, read⟩ := ja_separation_l Z oa level pX φ ρ
    (Fin.cases sX (Fin.cases hC (Fin.cases hX (fun _ => hG))))
  refine ⟨D, dX, fun p => (read p).trans ?_⟩
  constructor
  · rintro ⟨_, test⟩
    obtain_dep ⟨a, _, T, hT, U, _, pair, entry, hit⟩ := (sat p).mp test
    obtain_dep ⟨finite, row⟩ := short.entry_l.mp entry
    exact ⟨a, T, pair, finite, hT, U, row, hit⟩
  · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, hT, U, row, hit⟩
    have aS := (space a).mpr ⟨n, nw, fn0_function_l (ZF.modelsKP Z) fn⟩
    have entry := short.entry_l.mpr ⟨⟨n, nw, fn⟩, row⟩
    exact ⟨(product p).mpr ⟨a, aS, T, hT, pair⟩,
      (sat p).mpr ⟨a, aS, T, hT, U, (rd_entry_transitive_l th gh entry).2, pair, entry, hit⟩⟩

end YesMetaZFC.SetTheory.InnerModel
