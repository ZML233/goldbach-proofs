import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawTaggedAnswer

/-! # 首个终止轮及其有限收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

private set_predicate It_weak_maximal_answer_d / it_weak_maximal_answer_m (α T B) in M :=
  ⟪B ⊆ α ∧ (∃ i, i ∈ B) ∧
    (∀ i ∈ B, ∀ j ∈ B, Rd_entry_d(i,j,T) ∨ Rd_entry_d(j,i,T)) ∧
    (∀ i j, Rd_entry_d(i,j,T) → j ∈ B → i ∈ B) ∧
    ∀ j ∈ α, (∀ i ∈ B, Rd_entry_d(i,j,T) ∨ Rd_entry_d(j,i,T)) → j ∈ B⟫

variable (K : M.Models KP) in
/-- 普通载荷仍是合并实数原有的第六行。实际接受或选枝沿用同一请求和实际映射的读法。 -/
set_predicate It_weak_plain_answer_d / it_weak_plain_answer_m (ω J z o v b) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪∃ r w l t q g c d f e s α T Q G, It_weak_raw_round_rows_d(J,v,w,l,t,q,g,b) ∧
    It_weak_raw_request_d(ω,J,z,v,r) ∧ It_weak_pred_read_move_d(z,o,r,w,c,d,f) ∧
    It_weak_pred_round_input_d(r,w,c,e,s,α,T,Q,G) ∧
    (e = z ∨ (e = o ∧ It_weak_maximal_answer_d(α,T,s)))⟫

variable (K : M.Models KP) in
set_predicate It_weak_continue_at_d / it_weak_continue_at_m (ω J z o A U i) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪∃ v a b, Rd_entry_d(i,v,A) ∧ Rd_entry_d(i,a,U) ∧
    It_weak_tagged_answer_d(ω,J,a,z,z,b) ∧ It_weak_plain_answer_d(ω,J,z,o,v,b)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_challenge_at_d / it_weak_challenge_at_m (ω J z κ W U i) in M
    using I, (Extensional M) :=
  ⟪∃ w a, rd_entry0_sat_l(i,w,W) ∧ rd_entry0_sat_l(i,a,U) ∧
    It_weak_challenge_answer_d(ω,J,z,κ,w,a)⟫

variable (K : M.Models KP) in
/-- 首个终止轮要求所有严格较早的轮次均以合法普通应答继续。 -/
set_predicate It_weak_first_stop_d / it_weak_first_stop_m (ω J z o A U i) in M
    using K, K.1, (kp_pair_l K) :=
  ⟪i ∈ ω ∧ ¬ It_weak_continue_at_d(ω,J,z,o,A,U,i) ∧
    ∀ j ∈ i, It_weak_continue_at_d(ω,J,z,o,A,U,j)⟫

/-- 有限部分读取首个终止轮，处处继续的局则读取无限局收益。 -/
def It_weak_tagged_wins_d (K : M.Models KP) (ω J z o κ A W U : M.Domain) (infinite : Prop) : Prop :=
  (∃ i, It_weak_first_stop_d K ω J z o A U i ∧
    It_weak_challenge_at_d (kp_pair_l K) ω J z κ W U i) ∨
  ((∀ i, M.mem i ω → It_weak_continue_at_d K ω J z o A U i) ∧ infinite)

variable (Z : M.Models ZF)

/-- 用对象 ZF 分离终止轮并取成员极小元。该最小性适用于模型内部的 ω。 -/
theorem it_weak_first_stop_or_all_l {ω J z o A U : M.Domain}
    (hω : M.IsOmega ω) :
    (∃ i, It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i) ∨
      ∀ i, M.mem i ω → It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i := by
  classical
  obtainₛ S, read := ⟪i ∈ ω | ¬ It_weak_continue_at_d(ω,J,z,o,A,U,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  by_cases nonempty : ∃ i, M.mem i S
  · obtain ⟨i, iS, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    obtain ⟨iω, stop⟩ := (read i).mp iS
    refine Or.inl ⟨i, iω, stop, ?_⟩
    intro j ji
    exact Classical.byContradiction fun fails =>
      minimal j ((read j).mpr ⟨(hω.isOrdinal (ZF.modelsKP Z)).transitive i iω j ji, fails⟩) ji
  · exact Or.inr fun i iω => Classical.byContradiction fun stop =>
      nonempty ⟨i, (read i).mpr ⟨iω, stop⟩⟩

theorem It_weak_first_stop_d.unique_l {ω J z o A U i j : M.Domain}
    (hω : M.IsOmega ω)
    (left : It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i)
    (right : It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U j) : i = j := by
  rcases (hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 left.1 right.1 with eq | ij | ji
  · exact eq
  · exact (left.2.1 (right.2.2 i ij)).elim
  · exact (right.2.1 (left.2.2 j ji)).elim

theorem It_weak_continue_at_d.no_challenge_l {ω J z o κ A W U i : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (different : κ ≠ z) (replies : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U)
    (ordinary : It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U i) :
    ¬ It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i := by
  rintro ⟨w, a', _, ia', c, f, tag', _⟩
  obtain ⟨_, a, _, _, ia, tag, _⟩ := ordinary
  have same := replies.2 i a' a ia' ia
  subst a'
  exact different (tag'.read_unique_l Z pairing tag).1

/-- 合法质疑当轮胜。首个终止轮若没有有效质疑，则此前或此后的无限收益均无关。 -/
theorem It_weak_first_stop_d.wins_iff_l {ω J z o κ A W U i : M.Domain} {infinite : Prop}
    (hω : M.IsOmega ω) (stop : It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i) :
    It_weak_tagged_wins_d (ZF.modelsKP Z) ω J z o κ A W U infinite ↔
      It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i := by
  constructor
  · rintro (⟨j, other, wins⟩ | ⟨all, _⟩)
    · have eq := other.unique_l Z hω stop
      exact eq ▸ wins
    · exact (stop.2.1 (all i stop.1)).elim
  · exact fun wins => Or.inl ⟨i, stop, wins⟩

/-- 只截取实际图。只要保留首个终止轮，较早的合法性及该轮的质疑读值都保留。 -/
theorem It_weak_first_stop_d.cut_l {ω J z o κ A W U i k : M.Domain}
    (ok : M.IsOrdinal k) (ik : M.mem i k)
    (stop : It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A U i) :
    ∃ A₀ W₀ U₀, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) A₀ A k ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) W₀ W k ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) U₀ U k ∧ It_weak_first_stop_d (ZF.modelsKP Z) ω J z o A₀ U₀ i ∧
      (It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W₀ U₀ i ↔
        It_weak_challenge_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ W U i) := by
  obtainₛ A₀, cutA := ⟪A ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ W₀, cutW := ⟪W ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U₀, cutU := ⟪U ↾ k⟫ using (kp_pair_l (ZF.modelsKP Z))
  have ordinary (j : M.Domain) (jk : M.mem j k) :
      It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A₀ U₀ j ↔ It_weak_continue_at_d (ZF.modelsKP Z) ω J z o A U j := by
    constructor
    · rintro ⟨v, a, b, jv, ja, tag, plain⟩
      exact ⟨v, a, b, ((cutA.2 j v).mp jv).2, ((cutU.2 j a).mp ja).2, tag, plain⟩
    · rintro ⟨v, a, b, jv, ja, tag, plain⟩
      exact ⟨v, a, b, (cutA.2 j v).mpr ⟨jk, jv⟩, (cutU.2 j a).mpr ⟨jk, ja⟩, tag, plain⟩
  refine ⟨A₀, W₀, U₀, cutA, cutW, cutU, ⟨stop.1, fun go => stop.2.1 ((ordinary i ik).mp go),
    fun j ji => (ordinary j (ok.transitive i ik j ji)).mpr (stop.2.2 j ji)⟩, ?_⟩
  constructor
  · rintro ⟨w, a, iw, ia, hit⟩
    exact ⟨w, a, ((cutW.2 i w).mp iw).2, ((cutU.2 i a).mp ia).2, hit⟩
  · rintro ⟨w, a, iw, ia, hit⟩
    exact ⟨w, a, (cutW.2 i w).mpr ⟨ik, iw⟩, (cutU.2 i a).mpr ⟨ik, ia⟩, hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
