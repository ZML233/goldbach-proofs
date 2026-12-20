import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RootedPosition
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundHistory
import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundNumbering

/-! # 从局史的实际实数走法收集统一解码图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 从第 i 轮原走法的根实码读出起点模型的成员 x 和它在该码中的位置 t。 -/
set_predicate It_weak_rooted_value_d / it_weak_rooted_value_m (ω H E i t x) in M
    using I, (Extensional M) :=
  ⟪∃ c d f X S b, It_weak_round_entry_d(H,i,c,d,f) ∧ Smdl_d(c,X,S) ∧
    Rd_entry_d(i,b,E) ∧ Rc_numbered_member_d(ω,b,X,t,x)⟫

variable (Z : M.Models ZF)

private theorem weak_rooted_value_eq_l {ω H E i t s x y : M.Domain}
    (reals : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (left : It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x)
    (right : It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i s y) : t = s ↔ x = y := by
  obtain ⟨_, _, _, X, _, b, _, _, ib, tx⟩ := left
  obtain ⟨_, _, _, Y, _, b', _, _, ib', sy⟩ := right
  have same := reals.2 i b b' ib ib'
  subst b'
  exact tx.coordinate_eq_l Z sy

/-- 分离出稳定轮次中确有解码值的数字键，对这些键使用替代。
    由原实码同时得到统一函数、逐轮全域和编号的单射性。 -/
theorem it_weak_rooted_decode_l {ω n H E : M.Domain}
    (reals : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (rooted : ∀ i c d f X S, M.mem i ω → (n = i ∨ M.mem n i) →
      It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S →
      ∃ b, Rd_entry_d i b E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω b X) :
    ∃ F, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      (∀ i t x, It_round_decoded_d F i t x ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x) ∧
      (∀ i t x, It_round_decoded_d F i t x → M.mem t ω) ∧
      (∀ i t s x, It_round_decoded_d F i t x → It_round_decoded_d F i s x → t = s) ∧
      ∀ i c d f X S x, M.mem i ω → (n = i ∨ M.mem n i) →
        It_weak_round_entry_d H i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S → M.mem x X →
        ∃ t, It_round_decoded_d F i t x := by
  obtainₛ P, product := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, keys := ⟪a ∈ P | ∃ i t x, KPair_d(a,i,t) ∧ (n = i ∨ n ∈ i) ∧
    It_weak_rooted_value_d(ω,H,E,i,t,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have key (a i t : M.Domain) (tag : KPair_d M a i t) :
      M.mem a D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        ∃ x, It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x := by
    constructor
    · intro ha
      obtain ⟨aP, j, s, x, tag', later, value⟩ := (keys a).mp ha
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      obtain ⟨j, jω, s, _, tag'⟩ := (product a).mp aP
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨jω, later, x, value⟩
    · rintro ⟨iω, later, x, value⟩
      have tω : M.mem t ω := by
        obtain ⟨_, _, _, _, _, _, _, _, _, number⟩ := value
        exact number.1
      exact (keys a).mpr ⟨(product a).mpr ⟨i, iω, t, tω, tag⟩, i, t, x, tag, later, value⟩
  obtainₛ V, _range, F, fn, values := ⟪a ∈ D ↦ x |
    ∃ i t, KPair_d(a,i,t) ∧ It_weak_rooted_value_d(ω,H,E,i,t,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a ha
    obtain ⟨_, i, t, x, tag, _, value⟩ := (keys a).mp ha
    exact ⟨x, i, t, tag, value⟩
  case unique =>
    rintro a _ x y ⟨i, t, tag, value⟩ ⟨j, s, tag', value'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
    exact (weak_rooted_value_eq_l Z reals value value').mp rfl
  have read (i t x : M.Domain) : It_round_decoded_d F i t x ↔
      M.mem i ω ∧ (n = i ∨ M.mem n i) ∧ It_weak_rooted_value_d (kp_pair_l (ZF.modelsKP Z)) ω H E i t x := by
    constructor
    · rintro ⟨a, tag, ax⟩
      obtain ⟨ha, j, s, tag', value⟩ := (values a x).mp ax
      obtain ⟨hi, ht⟩ := kpair_injective_l M tag' tag
      subst j
      subst s
      obtain ⟨iω, later, _⟩ := (key a i t tag).mp ha
      exact ⟨iω, later, value⟩
    · rintro ⟨iω, later, value⟩
      obtain ⟨a, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i t
      have ha := (key a i t tag).mpr ⟨iω, later, x, value⟩
      exact ⟨a, tag, (values a x).mpr ⟨ha, i, t, tag, value⟩⟩
  refine ⟨F, fn.1, read, ?_, ?_, ?_⟩
  · intro i t x edge
    obtain ⟨_, _, _, _, _, _, _, _, _, number⟩ := ((read i t x).mp edge).2.2
    exact number.1
  · intro i t s x tx sx
    exact (weak_rooted_value_eq_l Z reals ((read i t x).mp tx).2.2
      ((read i s x).mp sx).2.2).mpr rfl
  · intro i c d f X S x iω later row model hx
    obtain ⟨b, ib, code⟩ := rooted i c d f X S iω later row model
    obtain ⟨t, number⟩ := code.numbered_member_l Z hx
    exact ⟨t, (read i t x).mpr ⟨iω, later, c, d, f, X, S, b, row, model, ib, number⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
