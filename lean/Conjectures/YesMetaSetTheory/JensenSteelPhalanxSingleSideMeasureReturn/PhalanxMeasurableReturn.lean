import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn.PhalanxMeasureIndex

/-! # 稳定 phalanx 中的内部可测性回返

目标中任何企图把临界点缩小的双射都能沿反向有限幂包含回到原测量源。
所以同一个正规测度在目标中仍见证原临界点的内部可测性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 回返的同一个 U 见证目标中的可测性。原源的基数性通过排除目标中的短双射保持。 -/
theoremₛ js_phalanx_numbered_measurable_return_l
    {ω Λ K X R K' Y S κ D e U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (agree : Ea_agree_d ω Λ X Y) (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y) (power : FilterZF.Source_d X κ D)
    (he : M.mem e X ∨ M.mem e Y) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Λ)
    (hU : M.mem U X)
    (measure : Nm_measure_d (M := rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩)
    (measurable : Measurable_d
      (rt_pair_l source.transitive ⟨⟨κ, hκX⟩⟩ Z.1 (source.algebra_l (ZF.modelsKP Z)).pair) ⟨κ, hκX⟩) :
    (∃ hu : M.mem U Y, Nm_measure_d (M := rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩) ∧
      Measurable_d (rt_pair_l target.transitive ⟨⟨κ, hκY⟩⟩ Z.1 (target.algebra_l (ZF.modelsKP Z)).pair) ⟨κ, hκY⟩ := by
  let nx : Nonempty {x // M.mem x X} := ⟨⟨κ, hκX⟩⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨⟨κ, hκY⟩⟩
  let N := rt_model_l X nx
  let L := rt_model_l Y ny
  let k : N.Domain := ⟨κ, hκX⟩
  let l : L.Domain := ⟨κ, hκY⟩
  let wx : N.Domain := ⟨ω, source.omega_mem⟩
  let wy : L.Domain := ⟨ω, target.omega_mem⟩
  let J := rt_pair_l source.transitive nx Z.1 (source.algebra_l (ZF.modelsKP Z)).pair
  let J' := rt_pair_l target.transitive ny Z.1 (target.algebra_l (ZF.modelsKP Z)).pair
  change Measurable_d J k at measurable
  obtain_dep ⟨card, w, _, wOmega, wκ, _⟩ := measurable
  have nxOmega := rt_omega_l source.transitive nx Z.1 wx source.omega
  have same := (rt_model_ext_l Z.1 source.transitive nx).eq_of_same_members w wx
    (fun a => ⟨wOmega.2 wx nxOmega.1 a, nxOmega.2 w wOmega.1 a⟩)
  have ωκ : M.mem ω κ := by
    change N.mem wx k
    exact same ▸ wκ
  have back : Ea_subset_d ω Λ Y X := fun n E A hn space sub => (agree n E A hn space sub).mpr
  have targetCard : L.IsCardinal J' l := by
    refine ⟨rt_ordinal_l target.transitive ny l ord, ?_⟩
    rintro μ hμ ⟨f, hf⟩
    have bij := (rt_bijection_l target.transitive ny Z.1 (KP.exists_pair (ZF.modelsKP Z))
      (target.algebra_l (ZF.modelsKP Z)).pair f μ l).mp hf
    have ff := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
    have fX := back.relation_l Z target source f.property (fun p hp => by
      obtain_dep ⟨a, ha, b, hb, pair⟩ := ff.1 p hp
      exact ⟨a, small a (ord.transitive μ.val hμ a ha), b, small b hb, pair⟩)
    let μ' : N.Domain := ⟨μ.val, source.transitive κ hκX μ.val hμ⟩
    let f' : N.Domain := ⟨f.val, fX⟩
    exact card.2 μ' hμ ⟨f', (rt_bijection_l source.transitive nx Z.1 (KP.exists_pair (ZF.modelsKP Z))
      (source.algebra_l (ZF.modelsKP Z)).pair f' μ' k).mpr bij⟩
  obtain_dep ⟨_, _, _, hu, normal⟩ :=
    js_phalanx_numbered_measure_return_l Z source target agree ord small hκX hκY power he index hU measure
  change (∃ hu : M.mem U Y, Nm_measure_d (M := L) l ⟨U, hu⟩) ∧ Measurable_d J' l
  exact ⟨⟨hu, normal⟩, targetCard, wy, ⟨U, hu⟩,
    rt_omega_l target.transitive ny Z.1 wy target.omega, ωκ,
    normal.ultra, normal.nonprincipal, normal.complete⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
