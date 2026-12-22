import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer

/-! # 后继扩张子的临界点分量

在原拥有者中读取支撑 ⟨κ⟩ 对应的同一测度，并构造从一坐标列空间到 κ
的双射。完备性和非主性均在原拥有者内部读出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 读取原拥有者中 ⟨κ⟩ 的分量及其唯一坐标。分量的完备性只量化原拥有者
    中的函数。 -/
theoremₛ js_phalanx_critical_component_l
    {ω K P R κ L F : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F) :
    ∃ n z a D V f, M.mem n ω ∧ M.mem z n ∧ Fn0_d n L a ∧ Rd_entry_d z κ a ∧
      Ep_space_d κ n D ∧ Rd_entry_d a V F ∧ M.mem f P ∧ Ep_coord_d κ D z f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ ∧
      ∃ hκ : M.mem κ P, ∃ hD : M.mem D P, ∃ hV : M.mem V P,
        let nx : Nonempty {x // M.mem x P} := ⟨⟨κ, hκ⟩⟩
        let N := rt_model_l P nx
        let U : N.Domain := ⟨V, hV⟩
        Maximal_d (ℳ := N) ⟨D, hD⟩ U ∧ Ed_nonprincipal_d (M := N) U ∧
          Ed_complete_d (M := N) ⟨κ, hκ⟩ ⟨D, hD⟩ U := by
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  obtain_dep ⟨hw, hκ, hL, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  let nx : Nonempty {x // M.mem x P} := ⟨⟨ω, hw⟩⟩
  let N := rt_model_l P nx
  let κN : N.Domain := ⟨κ, hκ⟩
  let LN : N.Domain := ⟨L, hL⟩
  let FN : N.Domain := ⟨F, hF⟩
  let ωN : N.Domain := ⟨ω, hw⟩
  let J := rt_pair_l owner.transitive nx Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair
  let ρ : Env N 4 := ⟨Fin.cases FN (Fin.cases LN (Fin.cases κN (fun _ => ωN))), fun _ => ωN⟩
  have eN := rt_model_ext_l Z.1 owner.transitive nx
  have pre : Ex_short_d J ωN κN LN FN := (ex_short_sat_l J eN ρ (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  obtain_dep ⟨c, code⟩ := owner.code
  obtain_dep ⟨K', source⟩ := owner.rebase_l hκ (ord.1.transitive ω pre.uncountable)
    (sc_ordinal_small_l Z owner.omega owner.transitive code owner.theory hκ ord.1)
  obtain_dep ⟨n, ⟨z, empty, succ⟩, hn⟩ := owner.omega.exists_ordinalOne_mem
  have single i (hi : M.mem i n) : i = z := ((succ i).mp hi).elim
    (fun h => (empty i h).elim) (Z.1.eq_of_same_members i z)
  have hκL : M.mem κ L := pre.above
  obtainₛ a, af, graph := ⟪n ↦ κ⟫ using (kp_pair_l (ZF.modelsKP Z)) via hκL
  have afin := fn0_of_function_l (ZF.modelsKP Z) af
  have haP := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair
    (owner.algebra_l (ZF.modelsKP Z)).union hw (owner.transitive L hL) hn afin
  let nN : N.Domain := ⟨n, owner.transitive ω hw n hn⟩
  let zN : N.Domain := ⟨z, owner.transitive n nN.property z succ.predecessor_mem⟩
  let aN : N.Domain := ⟨a, haP⟩
  have fnN := (rt_fn_l owner.transitive nx Z.1 nN LN aN).mpr afin
  have atκ := (graph z κ).mpr ⟨succ.predecessor_mem, rfl⟩
  have seed := (rt_entry_l owner.transitive nx Z.1 zN κN aN).mpr atκ
  obtain_dep ⟨V, row⟩ := pre.measures.total nN aN hn fnN
  obtain_dep ⟨D, hD, space⟩ := source.space_l Z hn
  let DN : N.Domain := ⟨D, hD⟩
  have spaceN (s : N.Domain) : N.mem s DN ↔ Fn0_d nN κN s :=
    (space s.val).trans (rt_fn_l owner.transitive nx Z.1 nN κN s).symm
  have maximal := pre.measures.at_l eN row fnN spaceN
  have free := pre.nonprincipal aN V zN κN row seed (KP.mem_irrefl_d (ZF.modelsKP Z) κ)
  have complete := pre.complete nN aN V DN fnN row spaceN
  obtain_dep ⟨f, hf, coord⟩ := source.coordinate_l Z hn space succ.predecessor_mem
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ := by
    refine ⟨⟨fn0_function_l (ZF.modelsKP Z) coord.1, ?_⟩, ?_⟩
    · intro s t x sx tx
      have hs := (coord.2 s x).mp sx
      have ht := (coord.2 t x).mp tx
      exact Fn0_d.ext_l Z.1 ((space s).mp hs.1) ((space t).mp ht.1) (fun i hi =>
        ⟨x, (single i hi).symm ▸ hs.2, (single i hi).symm ▸ ht.2⟩)
    · intro x hx
      obtainₛ s, sf, point := ⟪n ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
      have hs := (space s).mpr (fn0_of_function_l (ZF.modelsKP Z) sf)
      exact ⟨s, hs, (coord.2 s x).mpr ⟨hs, (point z x).mpr ⟨succ.predecessor_mem, rfl⟩⟩⟩
  exact ⟨n, z, a, D, V.val, f, hn, succ.predecessor_mem, afin, atκ, space,
    (rt_entry_l owner.transitive nx Z.1 aN V FN).mp row, hf, coord, bij,
    hκ, hD, V.property, maximal, free, complete⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
