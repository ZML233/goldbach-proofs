import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.SmallUltrapowerHeight
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 同一度数超幂的代表数界

FSIT §4。零度代表是原源中的函数。正度及极限度的代表由同一度数允许的
有限 Skolem 项码及原源参数求值，求得的函数图可以在源外。固定支撑的两
个标签如果包含同一求值函数，则由原测度分量的投影证明它们相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原度数超幂读取有限支撑分量和实际代表。正度的求值图以
    ⟨支撑, ⟨项码, 参数⟩⟩ 为输入。这里的函数标号仍由原分量解释。 -/
structure Js_degree_representatives_d (k : M.Models KP)
    (ω κ L F X degree A : M.Domain) : Prop where
  degree_bound : M.mem degree ω ∨ degree = ω
  components : ∀ a u B, M.mem u A → KPair_d M u a B →
    ∃ n D U G r C, M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧
      Rd_entry_d a U F ∧ FilterZF.Base_d D U ∧ Rp_map_d (kp_pair_l k) D X U G r C ∧
      ∀ v H, M.mem v A → KPair_d M v a H → M.mem H C
  names :
    ((∀ x, ¬ M.mem x degree) ∧ ∀ u a B, M.mem u A → KPair_d M u a B →
      ∃ f, M.mem f B ∧ M.mem f X) ∨
    ((∃ x, M.mem x degree) ∧
      ∃ eval, M.IsSetFunction (kp_pair_l k) eval ∧
        ∀ u a B, M.mem u A → KPair_d M u a B →
          ∃ f w c τ x m, M.mem f B ∧ KPair_d M w a c ∧ KPair_d M c τ x ∧
            M.mem m ω ∧ Fn0_d m ω τ ∧ M.mem x X ∧ Rd_entry_d w f eval)
  tagged : ∀ u, M.mem u A → ∃ a B, KPair_d M u a B

private set_predicate Js_rep_name_value_d / js_rep_name_value_m (Y H q e w y) in M :=
  ⟪y ∈ Y ∧ ∃ a c f, kpair0_sat_l(w, a, c) ∧
    rd_entry0_sat_l(w, f, H) ∧ Ep_value_d(q, e, a, f, y)⟫

private theoremₛ js_degree_named_image_size_l
    {ω κ L F X degree A p T R q C W e Y χ N H : M.Domain}
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ L F X degree A)
    (limit : Di_limit_d A p T R q C W)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (oχ : M.IsOrdinal χ) (names : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) N χ)
    (eval : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H)
    (cover : ∀ u a B, M.mem u A → KPair_d M u a B →
      ∃ w c f, M.mem w N ∧ KPair_d M w a c ∧ Rd_entry_d w f H ∧ M.mem f B) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Y χ := by
  obtainₛ D, read := ⟪w ∈ N | ∃ y ∈ Y, Js_rep_name_value_d(Y, H, q, e, w, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, fn, graph := ⟪w ∈ D ↦ y ∈ Y | Js_rep_name_value_d(Y, H, q, e, w, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro w hw
    obtain_dep ⟨_, y, _, value⟩ := (read w).mp hw
    exact ⟨y, value⟩
  case unique =>
    intro w _ y z hy hz
    obtain_dep ⟨_, a, c, f, wa, wf, yValue⟩ := hy
    obtain_dep ⟨_, b, d, g, wb, wg, zValue⟩ := hz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M wa wb
    have sameFunction := eval.2 w f g wf wg
    subst g
    obtain_dep ⟨Y₀, ⟨u, B, tag, hf, uY⟩, Yy⟩ := yValue
    obtain_dep ⟨Z₀, ⟨v, B', tag', hf', vZ⟩, Zz⟩ := zValue
    have hu := (limit.projection.bound_l uY).1
    have hv := (limit.projection.bound_l vZ).1
    obtain_dep ⟨_, D₀, U, G, r, C₀, _, _, _, _, base, map, inside⟩ := reps.components a u B hu tag
    have fB := map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 base (inside u B hu tag) hf
    have fB' := map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 base (inside v B' hv tag') hf'
    have eqB := map.projection.1.2 f B B' fB fB'
    subst B'
    have equ := (kp_pair_l (ZF.modelsKP Z)).unique tag tag'
    subst v
    have eq := (fn0_function_l (ZF.modelsKP Z) limit.projection).1.2 u Y₀ Z₀ uY vZ
    exact bij.1.1.1.2 Y₀ y z Yy (eq.symm ▸ Zz)
  case bound => exact fun _ _ _ value => value.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) h D Y := by
    intro y hy
    obtain_dep ⟨C₀, hC₀, C₀y⟩ := bij.2 y hy
    obtain_dep ⟨u, uC⟩ := (limit.range C₀).mp hC₀
    have hu := (limit.projection.bound_l uC).1
    obtain_dep ⟨a, B, tag⟩ := reps.tagged u hu
    obtain_dep ⟨w, c, f, wN, wa, wf, hf⟩ := cover u a B hu tag
    have hy' : Js_rep_name_value_d Y H q e w y :=
      ⟨hy, a, c, f, wa, wf, C₀, ⟨u, B, tag, hf, uC⟩, C₀y⟩
    have wD := (read w).mpr ⟨wN, y, hy, hy'⟩
    exact ⟨w, wD, (graph w y).mpr ⟨wD, hy'⟩⟩
  have sub : M.MemberSubset D N := fun w hw => ((read w).mp hw).1
  obtain ⟨i, inc⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
  obtain ⟨j, inj⟩ := names
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z oχ (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc inj) fn onto

private set_predicate Js_projection_name_d / js_projection_name_m (X w f) in M :=
  ⟪f ∈ X ∧ ∃ a, kpair0_sat_l(w, a, f)⟫

/-- 实际支撑、有限项码和原源参数共同控制同一坍塌超幂的大小。
    零度只用原源的函数图，正度则使用外部求值表。 -/
theoremₛ js_phalanx_degree_ultrapower_size_l
    {ω κ L F X degree A p T R q C W e Y χ : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ) (source : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ L F X degree A)
    (limit : Di_limit_d A p T R q C W)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Y χ := by
  obtain_dep ⟨S, finite⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw L
  have smallS := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf supports finite
  have support_mem {u a B} (hu : M.mem u A) (tag : KPair_d M u a B) : M.mem a S := by
    obtain_dep ⟨n, _, _, _, _, _, hn, ha, _⟩ := reps.components a u B hu tag
    exact (finite a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩
  rcases reps.names with ⟨_, own⟩ | ⟨_, H, eval, term⟩
  · obtainₛ N, prod := ⟪S × X⟫ using (kp_pair_l (ZF.modelsKP Z))
    have smallN := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf smallS source prod
    obtainₛ H, fn, graph := ⟪w ∈ N ↦ f ∈ X | Js_projection_name_d(X, w, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
    case total =>
      intro w hw'
      obtain_dep ⟨a, _, f, hf, pair⟩ := (prod w).mp hw'
      exact ⟨f, hf, a, pair⟩
    case unique =>
      intro w _ f g hf hg
      obtain_dep ⟨_, a, wa⟩ := hf
      obtain_dep ⟨_, b, wb⟩ := hg
      exact (kpair_injective_l M wa wb).2
    case bound => exact fun _ _ _ h => h.1
    apply js_degree_named_image_size_l Z reps limit bij inf.1.1 smallN fn.1
    intro u a B hu tag
    obtain_dep ⟨f, fB, fX⟩ := own u a B hu tag
    obtain_dep ⟨w, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
    have wN := (prod w).mpr ⟨a, support_mem hu tag, f, fX, pair⟩
    exact ⟨w, f, f, wN, pair, (graph w f).mpr ⟨wN, fX, a, pair⟩, fB⟩
  · obtain_dep ⟨U, words⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ω
    have smallU := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf inf.2 words
    obtainₛ P, parameters := ⟪U × X⟫ using (kp_pair_l (ZF.modelsKP Z))
    have smallP := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf smallU source parameters
    obtainₛ N, prod := ⟪S × P⟫ using (kp_pair_l (ZF.modelsKP Z))
    have smallN := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf smallS smallP prod
    apply js_degree_named_image_size_l Z reps limit bij inf.1.1 smallN eval
    intro u a B hu tag
    obtain_dep ⟨f, w, c, τ, x, m, fB, wc, cτ, hm, ft, xX, wf⟩ := term u a B hu tag
    have τU := (words τ).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) ft⟩
    have cP := (parameters c).mpr ⟨τ, τU, x, xX, cτ⟩
    exact ⟨w, c, f, (prod w).mpr ⟨a, support_mem hu tag, c, cP, wc⟩, wc, wf, fB⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
