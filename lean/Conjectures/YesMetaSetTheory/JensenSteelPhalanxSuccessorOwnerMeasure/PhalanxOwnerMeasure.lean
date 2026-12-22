import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxCriticalComponent
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxProjectedCompleteness
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxProjectedNormal

/-! # 后继原扩张子的所属模型测度

原扩张子 F 的临界点分量 V 沿单坐标双射给出同一个 U。实际 κ 幂集、
坐标逆像方程和四项正规测度性质都在这个原拥有者中核对。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def Js_owner_measure_d (ω P κ L F Q U : M.Domain) : Prop :=
  M.mem Q P ∧ Source_d P κ Q ∧
    (∃ n z a D V f, M.mem n ω ∧ M.mem z n ∧ Fn0_d n L a ∧ Rd_entry_d z κ a ∧
      Ep_space_d κ n D ∧ Rd_entry_d a V F ∧ M.mem f P ∧ Ep_coord_d κ D z f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ ∧ Ed_push_d D κ V f U) ∧
    ∃ hκ : M.mem κ P, ∃ hU : M.mem U P,
      Nm_measure_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩

/-- 从原所属判断取出 κ 上的正规测度，保留实际相对幂集和测度投影。 -/
theoremₛ js_phalanx_owner_normal_measure_l {ω K P R κ L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P R) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F)
    (powers : ∀ n D, M.mem n ω → M.mem D P → Ep_space_d κ n D → ∃ Q, M.mem Q P ∧ Source_d P D Q) :
    ∃ Q U, Js_owner_measure_d Z ω P κ L F Q U := by
  obtain_dep ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, hf, coord, bf, hκ, hD, hV, maximal, free, complete⟩ :=
    js_phalanx_critical_component_l Z owner loc
  obtain_dep ⟨S, hS, ps⟩ := powers n D hn hD space
  obtain_dep ⟨c, code⟩ := owner.code
  have hω := owner.omega
  have ht := owner.transitive
  have theory := owner.theory
  obtain_dep ⟨Q, hQ, pq⟩ := js_phalanx_project_power_l Z hω ht code theory hκ hD hf bf hS ps
  obtain_dep ⟨U, hU, push, ultra⟩ := js_phalanx_project_ultra_l Z hω ht code theory hκ hD hf bf hV hS ps hQ pq maximal
  have nonprincipal := js_phalanx_project_nonprincipal_l Z ht hκ hD hV hU bf push maximal free
  have complete' := js_phalanx_project_complete_l Z hω ht code theory hκ hD hf bf hV hU push complete
  have oκ := (loc.ordinals_l (ZF.modelsKP Z) ht owner.code).1
  obtain_dep ⟨_, _, _, _, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  have pre := ((Formula.satisfies_conj_iff _ _ _).mp sat).1
  simp only [ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have ωκ : M.mem ω κ := pre.2.2.1
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l hκ (oκ.transitive ω ωκ)
    (sc_ordinal_small_l Z hω ht code theory hκ oκ)
  have normal := js_phalanx_project_normal_l Z ownerκ loc powers hn hz fa az space aV hf coord hκ hU push
  exact ⟨Q, U, hQ, pq, ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, hf, coord, bf, push⟩,
    hκ, hU, ⟨ultra, nonprincipal, complete', normal⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
