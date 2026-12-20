import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakMoveChallengeFailure

/-! # 普通应答和下降质疑的实数编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (pair : kpair_convention_l.Interpretation M) in
/-- 头部是常值实数，保存应答标签和被质疑的阶段编号。尾部是原普通
    应答实数或者下降实数。两部分以内部自然数双射逐坐标配对。 -/
set_predicate It_weak_tagged_answer_d / it_weak_tagged_answer_m (ω J a e c f) in M
    using pair, (Extensional M) :=
  ⟪e ∈ ω ∧ c ∈ ω ∧ Fn0_d(ω,ω,f) ∧ ∃ h m, Np_d(J,e,c,m) ∧
    Fn0_d(ω,ω,h) ∧ (∀ i ∈ ω, rd_entry0_sat_l(i,m,h)) ∧ Rp_d(J,h,f,a)⟫

variable (Z : M.Models ZF)

theorem It_weak_tagged_answer_d.real_l {ω J a e c f : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (code : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e c f) :
    Fn0_d ω ω a := by
  obtain ⟨_, _, body, h, _, _, head, _, packed⟩ := code
  exact fn0_of_function_l (ZF.modelsKP Z) (rp_type_l (kp_pair_l (ZF.modelsKP Z)) Z pairing
    (fn0_function_l (ZF.modelsKP Z) head) (fn0_function_l (ZF.modelsKP Z) body) packed)

theorem It_weak_tagged_answer_d.exists_l {ω J e c f : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (he : M.mem e ω) (hc : M.mem c ω) (body : Fn0_d ω ω f) :
    ∃ a, It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e c f := by
  obtain ⟨m, hm, tag⟩ := np_total_l (kp_pair_l (ZF.modelsKP Z)) pairing he hc
  obtain ⟨h, head, values⟩ := fn0_constant_l (ZF.modelsKP Z) (A := ω) hm
  obtain ⟨a, _, packed⟩ := rp_exists_l (kp_pair_l (ZF.modelsKP Z)) Z pairing (fn0_function_l (ZF.modelsKP Z) head) (fn0_function_l (ZF.modelsKP Z) body)
  exact ⟨a, he, hc, body, h, m, tag, head,
    fun i hi => (values i m).mpr ⟨hi, rfl⟩, packed⟩

/-- 逐点相等确定常值头部，再由配对唯一性确定可用于替代的应答图。 -/
theorem It_weak_tagged_answer_d.unique_l {ω J a a' e c f : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (left : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e c f)
    (right : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a' e c f) : a = a' := by
  obtain ⟨_, _, _, h, m, tag, head, values, packed⟩ := left
  obtain ⟨_, _, _, h', m', tag', head', values', packed'⟩ := right
  have sameTag := np_unique_l (kp_pair_l (ZF.modelsKP Z)) pairing tag tag'
  subst m'
  have sameHead : h = h' := head.ext_l Z.1 head' (fun i hi => ⟨m, values i hi, values' i hi⟩)
  subst h'
  exact rp_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 packed packed'

/-- 同一个扩充应答的标签、阶段和实际载荷均唯一。 -/
theorem It_weak_tagged_answer_d.read_unique_l {ω J a e c f e' c' f' : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (left : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e c f)
    (right : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J a e' c' f') :
    e = e' ∧ c = c' ∧ f = f' := by
  obtain ⟨he, _, body, h, m, tag, head, values, packed⟩ := left
  obtain ⟨_, _, body', h', m', tag', head', values', packed'⟩ := right
  have hf := fn0_function_l (ZF.modelsKP Z) head
  obtain ⟨sameHead, sameBody⟩ := rp_injective_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pairing hf (fn0_function_l (ZF.modelsKP Z) body)
    (fn0_function_l (ZF.modelsKP Z) head') (fn0_function_l (ZF.modelsKP Z) body') packed packed'
  subst h'
  have sameMark := hf.1.2 e m m' (values e he) (values' e he)
  subst m'
  obtain ⟨eqTag, eqStage⟩ := np_injective_l (kp_pair_l (ZF.modelsKP Z)) pairing tag tag'
  exact ⟨eqTag, eqStage, sameBody⟩

variable (pair : kpair_convention_l.Interpretation M) in
/-- 任意在原数字行上有效的下降实数都能赢得当轮质疑。 -/
set_predicate It_weak_challenge_answer_d / it_weak_challenge_answer_m (ω J z κ w a) in M
    using pair, (Extensional M) :=
  ⟪∃ c f, It_weak_tagged_answer_d(ω,J,a,κ,c,f) ∧ It_weak_raw_challenge_d(ω,J,z,w,c,f)⟫

variable (pair : kpair_convention_l.Interpretation M) in
/-- 策略只选最小失败行以及该行规范下降实数的唯一编码。 -/
set_predicate It_weak_canonical_answer_d / it_weak_canonical_answer_m (ω J z κ w a) in M
    using pair, (Extensional M) :=
  ⟪∃ c f, It_weak_tagged_answer_d(ω,J,a,κ,c,f) ∧ It_weak_raw_reply_d(ω,J,z,w,c,f)⟫

theorem It_weak_canonical_answer_d.valid_l {ω J z κ w a : M.Domain}
    (reply : It_weak_canonical_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a) :
    It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a := by
  obtain ⟨c, f, code, canonical⟩ := reply
  exact ⟨c, f, code, (canonical.valid_l Z).2⟩

/-- 对固定的检查实数，存在有效质疑等价于存在唯一的规范应答实数。 -/
theorem it_weak_canonical_answer_iff_l {ω J z κ w : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (hκ : M.mem κ ω) (wFn : Fn0_d ω ω w) :
    (∃ a, It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a) ↔
      ∃ a, It_weak_canonical_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a ∧
        ∀ b, It_weak_canonical_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w b → b = a := by
  constructor
  · rintro ⟨a, c, f, code, desc⟩
    have failure := desc.bad_l Z hω pairing wFn code.2.2.1 empty
    obtain ⟨d, g, reply, unique⟩ := (it_weak_raw_reply_exists_unique_l Z hω empty pairing wFn).mp
      ⟨c, failure⟩
    obtain ⟨b, enc⟩ := It_weak_tagged_answer_d.exists_l Z pairing hκ reply.1 (reply.valid_l Z).1
    refine ⟨b, ⟨d, g, enc, reply⟩, ?_⟩
    rintro b' ⟨d', g', enc', reply'⟩
    obtain ⟨rfl, rfl⟩ := unique d' g' reply'
    exact enc'.unique_l Z pairing enc
  · rintro ⟨a, reply, _⟩
    exact ⟨a, reply.valid_l Z⟩

/-- 对同一实际拟树请求，有效的扩充应答正好见证某个必查前段不良基。 -/
theorem It_weak_raw_request_d.tagged_challenge_l
    {ω B J z κ v r w₀ d₀ e₀ b α T Q G : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (hκ : M.mem κ ω) (raw : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r)
    (input : It_weak_pred_round_input_d r w₀ d₀ e₀ b α T Q G) (oα : M.IsOrdinal α)
    (stages : ∀ i, M.mem i α → ∃ d X S, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S) :
    ∃ H D L e w, It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α ∧
      Fn0_d ω ω w ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L ∧
      (∀ i X R, It_weak_check_stage_d L z i →
        (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R)) ∧
      ((∃ a, It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a) ↔
        ¬ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q) ∧
      ((¬ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q) ↔
        ∃ a, It_weak_canonical_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a ∧
          ∀ b, It_weak_canonical_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w b → b = a) := by
  obtain ⟨H, D, L, e, w, table, enum, wFn, length, rows, _, _, _, _, valid, _⟩ :=
    raw.challenge_failure_l Z space empty pairing input oα stages
  have equivalent : (∃ a, It_weak_challenge_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ w a) ↔
      ∃ c f, Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f := by
    constructor
    · rintro ⟨a, c, f, code, desc⟩
      exact ⟨c, f, code.2.2.1, desc⟩
    · rintro ⟨c, f, fFn, desc⟩
      have hc := (desc.bad_l Z space.1 pairing wFn fFn empty).1
      obtain ⟨a, code⟩ := It_weak_tagged_answer_d.exists_l Z pairing hκ hc fFn
      exact ⟨a, c, f, code, desc⟩
  have correct := equivalent.trans valid
  exact ⟨H, D, L, e, w, table, enum, wFn, length, rows, correct,
    correct.symm.trans (it_weak_canonical_answer_iff_l Z space.1 empty pairing hκ wFn)⟩

end YesMetaZFC.SetTheory.LargeCardinal
