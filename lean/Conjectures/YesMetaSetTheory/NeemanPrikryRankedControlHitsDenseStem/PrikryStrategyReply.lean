import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikrySupportedReply

/-! # 从原历史策略取出当前回合的应答图

应答图逐项读取原策略在实际追加历史上的值。追加历史及其应答唯一，
整张图由原策略、当前历史和测度一定义域确定，可沿支撑初等嵌入反射。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w k
variable {M : Structure.{u}} {L : Structure.{v}} {K : Structure.{w}} {N : Structure.{k}}

section Syntax

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate PrikryReplyRow_d / prikry_reply_row_m (ω F σ h A x) in M using I :=
  ⟪∃ t ∈ F, fseq_end_sat_l(ω, t, h, A) ∧ entry_sat_l(t, x, σ)⟫

set_predicate PrikryReplySlice_d / prikry_reply_slice_m (ω F σ h U H) in M using I :=
  ⟪(∀ p ∈ H, ∃ A x, kpair_sat_l(p, A, x)) ∧
    ∀ A x, entry_sat_l(A, x, H) ↔ A ∈ U ∧ prikry_reply_row_sat_l(ω, F, σ, h, A, x)⟫

end Syntax

variable (Z : M.Models ZF)

/-- 从原历史策略构造所有测度一出招的实际应答函数，逐项保留历史及原策略值。 -/
theoremₛ prikry_strategy_reply_slice_l {ω X F σ h U D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (strategy : Fn0_d F X σ) (history : M.mem h F)
    (moves : M.MemberSubset U X)
    (legal : ∀ A x, M.mem A U → PrikryReplyRow_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h A x →
      M.mem x D ∧ M.mem x A) :
    ∃ H, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H U D ∧ PrikryReplySlice_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h U H ∧
      ∀ A x, Entry_d M A x H → M.mem x A := by
  obtain ⟨n, hn, hfun⟩ := (space h).mp history
  obtainₛ H, funH, read := ⟪A ∈ U ↦ x ∈ D |
    prikry_reply_row_sat_l(ω, F, σ, h, A, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro A hA
    obtain ⟨m, t, hm, tfun, appended⟩ :=
      ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hfun (moves A hA)
    have ht := (space t).mpr ⟨m, hm, tfun⟩
    obtain ⟨x, _, tx⟩ := strategy.2.1 t ht
    exact ⟨x, t, ht, appended, tx⟩
  case unique =>
    intro A _ x y hx hy
    obtain ⟨s, _, hs, sx⟩ := hx
    obtain ⟨t, _, ht, ty⟩ := hy
    have eq := fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hs ht
    subst t
    exact (fn0_function_l (ZF.modelsKP Z) strategy).1.2 s x y sx ty
  refine ⟨H, funH, ⟨funH.1.1, fun A x => read A x⟩, ?_⟩
  intro A x edge
  obtain ⟨hA, row⟩ := (read A x).mp edge
  exact (legal A x hA row).2

private theorem prikry_reply_slice_unique_l (eM : Extensional M)
    {ω F σ h U H H' : M.Domain}
    {I₀ : kpair_convention_l.Interpretation M}
    (left : PrikryReplySlice_d I₀ ω F σ h U H)
    (right : PrikryReplySlice_d I₀ ω F σ h U H') : H = H' :=
  entry_ext_l M eM left.1 right.1 (fun A x => (left.2 A x).trans (right.2 A x).symm)

private theorem prikry_reply_slice_read_l (Z : M.Models ZF) (η : Env M 6) :
    Formula.satisfies η (prikry_reply_slice_m (𝒞 := kpair_convention_l)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) ↔
      PrikryReplySlice_d (kp_pair_l (ZF.modelsKP Z)) (η.bound 5) (η.bound 4) (η.bound 3)
        (η.bound 2) (η.bound 1) (η.bound 0) :=
  prikry_reply_slice_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 η _ _ _ _ _ _

/-- 取出实际应答图之后，只需原策略、当前历史、字母表的有限历史集、
    内部 ω 及测度一出招族在当前支撑内，即可将同一应答图反射回支撑。 -/
theorem prikry_strategy_reply_slice_support_l
    (f : L.Domain → M.Domain) (elem : Pe_d f) {ω F σ h U : L.Domain} {H : M.Domain}
    (slice : PrikryReplySlice_d (kp_pair_l (ZF.modelsKP Z)) (f ω) (f F) (f σ) (f h) (f U) H) :
    ∃ H₀, f H₀ = H := by
  let ρ : Env L 5 := ⟨fun i => [U, h, σ, F, ω].get i, fun _ => h⟩
  let φ : Formula 1 6 := prikry_reply_slice_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed :=
    prikry_reply_slice_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have target : Formula.satisfies (image_env_l f ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr
      ⟨H, (prikry_reply_slice_read_l Z ((image_env_l f ρ).push H)).mpr slice⟩
  obtain ⟨H₀, read⟩ := (Formula.satisfies_exists_iff ρ φ).mp ((elem (.existsE φ) closed ρ).mpr target)
  have moved := (elem φ closed (ρ.push H₀)).mp read
  rw [image_env_push_l] at moved
  have reflected := (prikry_reply_slice_read_l Z ((image_env_l f ρ).push (f H₀))).mp moved
  exact ⟨H₀, prikry_reply_slice_unique_l Z.1 reflected slice⟩

/-- 追加一项的实际有限历史，由支撑中的内部 ω、旧历史和追加值唯一确定。 -/
theorem prikry_appended_history_support_l
    (g : K.Domain → M.Domain) (elem : Pe_d g) {ω h x : K.Domain} {t : M.Domain}
    (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (g ω) t (g h) (g x)) :
    ∃ t₀, g t₀ = t := by
  let ρ : Env K 3 := ⟨fun i => [x, h, ω].get i, fun _ => h⟩
  let φ : Formula 1 4 :=
    fseq_end_m (𝒞 := kpair_convention_l) (.bound 3) .newest (.bound 2) (.bound 1)
  have closed : φ.FreeClosed :=
    fseq_end_m_freeClosed (𝒞 := kpair_convention_l) _ _ _ _ rfl rfl rfl rfl
  have read (η : Env M 4) : Formula.satisfies η φ ↔
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (η.bound 3) (η.bound 0) (η.bound 2) (η.bound 1) :=
    fseq_end_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 η _ _ _ _
  have target : Formula.satisfies (image_env_l g ρ) (.existsE φ) :=
    (Formula.satisfies_exists_iff _ _).mpr
      ⟨t, (read ((image_env_l g ρ).push t)).mpr appended⟩
  obtain ⟨t₀, rt⟩ := (Formula.satisfies_exists_iff ρ φ).mp ((elem (.existsE φ) closed ρ).mpr target)
  have rt' := (elem φ closed (ρ.push t₀)).mp rt
  rw [image_env_push_l] at rt'
  exact ⟨t₀, fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ((read ((image_env_l g ρ).push (g t₀))).mp rt') appended⟩

/-- Neeman 4.6.6 的相邻支撑应答。从原历史策略导出本轮图。命中所反射的
    原测度一应答集后，两次追加得到下一支撑中的完整新历史。 -/
theorem prikry_supported_strategy_reply_l (ZK : K.Models ZF)
    (ground : N.Domain → M.Domain) (f : L.Domain → M.Domain) (g : K.Domain → M.Domain)
    (first : Pe_d f) (next : Pe_d g)
    (full : ∀ a y, M.mem y (ground a) ↔ ∃ t, N.mem t a ∧ ground t = y)
    (increasing : ∀ a, ∃ b, g b = f a)
    (support : N.Domain → Prop)
    (trace : ∀ a, (∃ b, f b = ground a) ↔ support a)
    {ω X F σ h D x : M.Domain} {U : N.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (strategy : Fn0_d F X σ) (history : M.mem h F) (moves : M.MemberSubset (ground U) X)
    (omegaIn : ∃ a, f a = ω) (spaceIn : ∃ a, f a = F) (strategyIn : ∃ a, f a = σ)
    (historyIn : ∃ a, f a = h) (measureIn : ∃ a, f a = ground U) (valueIn : ∃ b, g b = x)
    (complete : PrikryMeasureComplete_d D (ground U))
    (legal : ∀ A y, M.mem A (ground U) → PrikryReplyRow_d (kp_pair_l (ZF.modelsKP Z)) ω F σ h A y →
      M.mem y D ∧ M.mem y A)
    (hit : ∀ A, N.mem A U → support A → M.mem x (ground A)) :
    ∃ A t u, N.mem A U ∧ M.mem x (ground A) ∧ (∃ b, g b = ground A) ∧
      M.mem t F ∧ M.mem u F ∧ Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h (ground A) ∧ Entry_d M t x σ ∧
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u t x ∧ (∃ b, g b = u) := by
  obtain ⟨H, funH, slice, legalH⟩ :=
    prikry_strategy_reply_slice_l Z hw space strategy history moves legal
  obtain ⟨ω₀, hω₀⟩ := omegaIn
  obtain ⟨F₀, hF₀⟩ := spaceIn
  obtain ⟨σ₀, hσ₀⟩ := strategyIn
  obtain ⟨h₀, hh₀⟩ := historyIn
  obtain ⟨U₀, hU₀⟩ := measureIn
  have imageSlice : PrikryReplySlice_d (kp_pair_l (ZF.modelsKP Z)) (f ω₀) (f F₀) (f σ₀) (f h₀) (f U₀) H := by
    simpa only [hω₀, hF₀, hσ₀, hh₀, hU₀] using slice
  have graphIn := prikry_strategy_reply_slice_support_l Z f first imageSlice
  obtain ⟨A, real, inside, edge, nextIn⟩ := prikry_supported_reply_l Z ZK
    ground f g first next full increasing support trace ⟨U₀, hU₀⟩ graphIn
      valueIn complete funH legalH hit
  obtain ⟨t, ht, appended, response⟩ := ((slice.2 (ground A) x).mp edge).2
  have xX := (strategy.bound_l response).2
  obtain ⟨n, hn, tfun⟩ := (space t).mp ht
  obtain ⟨m, u, hm, ufun, replied⟩ := ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn tfun xX
  obtain ⟨o, ho⟩ := increasing ω₀
  obtain ⟨r, hr⟩ := increasing h₀
  obtain ⟨a, ha⟩ := nextIn
  obtain ⟨v, hv⟩ := valueIn
  have omegaEq := ho.trans hω₀
  have historyEq := hr.trans hh₀
  have firstAppend : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (g o) t (g r) (g a) := by
    simpa only [omegaEq, historyEq, ha] using appended
  obtain ⟨t₀, ht₀⟩ := prikry_appended_history_support_l Z g next firstAppend
  have secondAppend : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (g o) u (g t₀) (g v) := by
    simpa only [omegaEq, ht₀, hv] using replied
  have nextHistory := prikry_appended_history_support_l Z g next secondAppend
  exact ⟨A, t, u, real, inside, ⟨a, ha⟩, ht, (space u).mpr ⟨m, hm, ufun⟩,
    appended, response, replied, nextHistory⟩

end YesMetaZFC.SetTheory.LargeCardinal
