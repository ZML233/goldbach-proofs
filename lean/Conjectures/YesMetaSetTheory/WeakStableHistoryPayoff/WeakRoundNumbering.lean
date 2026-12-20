import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite

/-! # 从同一份局史解码表编号稳定轮次

解码图以轮次和自然数为键。一个已解码的载体元素沿原轮次读出其自然数，
再对轮次和该自然数作内部配对。这给带标号代表域提供对象 ZF 中的单射。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

set_predicate It_round_decoded_d / it_round_decoded_m (F i t x) in M :=
  ⟪∃ a, KPair_d(a, i, t) ∧ Rd_entry_d(a, x, F)⟫

/-- 同一内部解码图记录每个被保留轮次的实际编号。轮次和编号唯一确定解码值，
    每轮载体由该轮的编号覆盖，且同一元素在该轮只有一个编号。 -/
structure It_round_decoding_d (I : kpair_convention_l.Interpretation M)
    (ω D Q F : M.Domain) : Prop where
  function : M.IsSetFunction I F
  natural : ∀ i t x, It_round_decoded_d F i t x → M.mem t ω
  total : ∀ i x, M.mem i D → Ep_at_d Q i x → ∃ t, It_round_decoded_d F i t x
  unique : ∀ i t s x, It_round_decoded_d F i t x → It_round_decoded_d F i s x → t = s

variable (Z : M.Models ZF)

/-- 带标号代表的编号同时读回轮次与原解码编号，只使用对象 ZF。 -/
theorem it_round_tag_numbering_l {ω J D Q A p R F : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (inside : M.MemberSubset D ω)
    (tags : It_tag_d D Q A p R) (decoding : It_round_decoding_d (kp_pair_l (ZF.modelsKP Z)) ω D Q F) :
    ∃ e, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A ω ∧
      ∀ a v, Rd_entry_d a v e ↔ M.mem a A ∧ ∃ i x t, KPair_d M a i x ∧
        It_round_decoded_d F i t x ∧ Np_d (kp_pair_l (ZF.modelsKP Z)) J i t v := by
  obtainₛ e, ef, entries := ⟪a ∈ A ↦ v ∈ ω | ∃ i x t, KPair_d(a, i, x) ∧
    It_round_decoded_d(F, i, t, x) ∧ Np_d(J, i, t, v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a ha
    obtain ⟨i, x, hi, tag, atStage⟩ := (tags.nodes a).mp ha
    obtain ⟨t, decode⟩ := decoding.total i x hi atStage
    obtain ⟨v, _, code⟩ := np_total_l (kp_pair_l (ZF.modelsKP Z)) pairing (inside i hi) (decoding.natural i t x decode)
    exact ⟨v, i, x, t, tag, decode, code⟩
  case unique =>
    rintro a _ v w ⟨i, x, t, tag, decode, code⟩ ⟨j, y, s, tag', decode', code'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    have eq := decoding.unique i t s x decode decode'
    subst s
    exact np_unique_l (kp_pair_l (ZF.modelsKP Z)) pairing code code'
  case bound =>
    rintro a v _ ⟨i, _, t, _, _, code⟩
    exact (np_type_l (kp_pair_l (ZF.modelsKP Z)) pairing code).2.2
  refine ⟨e, ⟨ef, ?_⟩, entries⟩
  intro a b v av bv
  obtain ⟨_, i, x, t, tag, decode, code⟩ := (entries a v).mp av
  obtain ⟨_, j, y, s, tag', decode', code'⟩ := (entries b v).mp bv
  obtain ⟨rfl, rfl⟩ := np_injective_l (kp_pair_l (ZF.modelsKP Z)) pairing code code'
  obtain ⟨c, ct, cx⟩ := decode
  obtain ⟨d, dt, dy⟩ := decode'
  have eq := kpair_unique_l M Z.1 dt ct
  have xy := decoding.function.2 c x y cx (eq ▸ dy)
  subst y
  exact ((kp_pair_l (ZF.modelsKP Z))).unique tag tag'

end YesMetaZFC.SetTheory.LargeCardinal
