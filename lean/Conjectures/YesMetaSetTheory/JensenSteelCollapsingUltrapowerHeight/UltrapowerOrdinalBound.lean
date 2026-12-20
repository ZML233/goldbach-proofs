import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 实际扩张子超幂的有界代表池

Jensen–Steel Claim 5.12。用有限支撑和源中取值于同一低序数的代表，
在背景模型内构造到该序数的超幂像的满射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_bounded_rep_value_d / js_bounded_rep_value_m (q e η u y) in M :=
  ⟪y ∈ η ∧ ∃ a f, kpair0_sat_l(u, a, f) ∧ Ep_value_d(q, e, a, f, y)⟫

/-- 把实际低序数像的全部成员从同一个有界代表池中数出。 -/
theoremₛ js_ultrapower_ordinal_bound_l
    {ω μ K L X R F c d Y S j b η Ω χ G : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (family : Em_source_d ω μ L X F) (ob : M.IsOrdinal b) (image : Rd_entry_d b η j)
    (oΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (χΩ : M.mem χ Ω) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ) (functions : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ)
    (cover : ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
      Fn0_d D b f → M.mem f G) : M.mem η Ω := by
  have transY := actual.transitive_l Z targetCode.1
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  have ηY := map.1.1.output_mem_of_pairMember image
  have bX := map.1.1.input_mem_of_pairMember image
  have oη := map.ordinal_l Z source.omega source.transitive transY sourceCode targetCode image ob
  obtain ⟨X', R', Y', S', J, O, A₀, A, p, maps, rel, q, w, C, W, i, e,
    codeX, codeY, system, limit, raw, collapse, bij, he, hi, constants, hj, comp⟩ := actual
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeY.1 targetCode.1
  obtain ⟨H, bH, Hη⟩ := (comp.2 b η).mp image
  obtain ⟨v, a, B, f, D, _, constantFn, constant, fB, tag, vH⟩ := constants b H bH
  have original : Ep_repr_d q a f H := ⟨v, B, tag, fB, vH⟩
  obtain ⟨_, n, hn, ha, D₀, space₀, fn₀⟩ := original.source_l Z family system limit
  have sameDomain := (constantFn.function_l source.transitive).domain_eq_l Z.1 fn₀
  subst D₀
  have collapseFn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  obtain ⟨A₁, finite⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega L
  have smallSupports := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega infinite supports finite
  obtainₛ P, box := ⟪A₁ × G⟫ using (kp_pair_l (ZF.modelsKP Z))
  have smallBox := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega infinite smallSupports functions box
  obtainₛ Q, read := ⟪u ∈ P | ∃ y ∈ η, Js_bounded_rep_value_d(q, e, η, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, fn, graph := ⟪u ∈ Q ↦ y ∈ η | Js_bounded_rep_value_d(q, e, η, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro u hu
    obtain ⟨_, y, _, val⟩ := (read u).mp hu
    exact ⟨y, val⟩
  case unique =>
    intro u _ y z hy hz
    obtain ⟨_, a₁, f₁, left, hy⟩ := hy
    obtain ⟨_, a₂, f₂, right, hz⟩ := hz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left right
    exact Ep_value_d.unique_l Z family system limit collapseFn hy hz
  case bound => exact fun _ _ _ value => value.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) h Q η := by
    intro y hy
    obtain ⟨E, _, Ey⟩ := bij.2 y (transY η ηY y hy)
    have edge := (collapse.member_l collapseFn bij.1.2 Ey Hη).mpr hy
    obtain ⟨m, s, D', g, hm, _, hs, space, gX, gg, value⟩ :=
      ep_repr_bounded_l Z source family system limit hn ha space₀ fn₀ constant original bX edge
    obtain ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total s g
    have uP := (box u).mpr ⟨s, (finite s).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) hs⟩,
      g, cover m D' g hm space gX gg, pair⟩
    have val : Js_bounded_rep_value_d q e η u y := ⟨hy, s, g, pair, E, value, Ey⟩
    have uQ := (read u).mpr ⟨uP, y, hy, val⟩
    exact ⟨u, uQ, (graph u y).mpr ⟨uQ, val⟩⟩
  have sub : M.MemberSubset Q P := fun u hu => ((read u).mp hu).1
  obtainₛ g, inc := ⟪Q ↪ P⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
  obtain ⟨t, inj⟩ := smallBox
  have smallQ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc inj
  have smallη := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z (oΩ.1.mem χΩ) smallQ fn onto
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη oΩ.1 with eq | lt | gt
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z oΩ χΩ (eq ▸ smallη)).elim
  · exact lt
  · obtainₛ g, inc := ⟪Ω ↪ η⟫ using (kp_pair_l (ZF.modelsKP Z)) via (oη.transitive Ω gt)
    obtain ⟨t, inj⟩ := smallη
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z oΩ χΩ (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc inj)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
