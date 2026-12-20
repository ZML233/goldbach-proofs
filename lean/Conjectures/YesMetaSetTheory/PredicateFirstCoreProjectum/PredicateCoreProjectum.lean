import Conjectures.YesMetaSetTheory.PredicateCoreProjectumUpperBound
import Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum.PredicateCoreReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage

/-! # 可接受的谓词层与其核有相同的第一投影

投影以下的核侧原生 Σ₁ 查询可沿逆坍塌取像，包括完整的内部有限赋值列。
原层的最小性及可接受性把查询所得子集送回共同第一约化的载体。结合两侧
共有的缺失子集，得到第一核的第一投影及其在该截口上使用的主码结构。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Ra_c1_d.low_sigma1_subset_image_l (Z : M.Models ZF)
    {ω A α c U S ρ p H C D j b d T ξ W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : Ja_value_d A α U)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A S)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c U ρ)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (hc : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C D T)
    (sub : M.MemberSubset ξ ρ)
    (w : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω d C ξ W) :
    Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c U ξ W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let hC := core.level.2.1
  obtain_dep ⟨d', T', c', S', src, dst, f⟩ := core.embedding
  obtain ⟨ed, et⟩ := spred_unique_l I Z.1 src hc
  obtain ⟨ec, es⟩ := spred_unique_l I Z.1 dst hs
  subst d'
  subst T'
  subst c'
  subst S'
  obtain_dep ⟨a, n, F, r, m, s, u, i, ha, mw, fs, uc, iw, read⟩ := w
  let cl := (ja_value_closed_l K core.level.1 hC).1
  have sw := rd_finite_seq_mem_l Z hw cl uc mw fs
  obtain_dep ⟨u', uu, uq⟩ := f.inject.1.2.2 u uc
  obtain_dep ⟨s', _, sq⟩ := f.inject.1.2.2 s sw
  have ωρ := ja_pr1_omega_l Z hw oa hU hρ
  have fn := (f.s0_l I).function_image_l k src dst (ja_value_trans_l K hC) (ja_value_trans_l K hU)
    cl (core.fixed m (ωρ m mw)) sq fs
  obtain_dep ⟨V, closed, low, fixed⟩ := core.fixed_rud_l Z hw oa hU hs hρ.1.transitive
  have aa := fixed a (rd_sformula_mem_l Z hw closed (fun x xw => low x (ωρ x xw)) ha.1)
  have ii := core.fixed i (ωρ i iw)
  refine ⟨a, n, F, r, m, s', u', i, ha, mw, fn, uu, iw, fun x => (read x).trans ?_⟩
  exact and_congr_right fun hx =>
    f.native_truth_l Z hw core.level.1 oa hC hU src dst (core.fixed x (sub x hx)) uq aa ii sq ha iw

/-- 可接受性把投影以下的任一核侧原生 Σ₁ 子集降到共同约化的载体。 -/
theoremₛ Ra_c1_d.bounded_sigma1_subset_in_reduct_l (Z : M.Models ZF)
    {ω A α c U S ρ p H C D j b β V Q e R d T ξ W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : Ja_value_d A α U)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A S)
    (hp : Ra_pr1_d (ZF.modelsKP Z) ω c U ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c U ρ p β V Q e R)
    (hc : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C D T) (lt : M.mem ξ ρ)
    (w : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω d C ξ W) : M.mem W V := by
  have image := core.low_sigma1_subset_image_l Z hw oa hU hs hp hc (hp.1.transitive ξ lt) w
  have wu : M.mem W U := Classical.byContradiction fun absent => hp.2.2 ξ lt ⟨W, absent, image⟩
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, read⟩ := w
  exact reduct.small_subset_mem_l Z hw oa hU hs hp acc lt wu (fun x xw => ((read x).mp xw).1)

/-- 可接受的原谓词层与其第一核有相同的第一投影，并共享该投影的实际主码结构。
    核侧在第一投影上用原标准参数的坍塌原像解释查询。 -/
theoremₛ Ra_c1_d.projectum_eq_of_acceptable_l (Z : M.Models ZF)
    {ω A α c U S ρ p H C D j b β V Q e R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : Ja_value_d A α U)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A S)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c U ρ p)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c U ρ p β V Q e R) :
    ∃ u d T, Spred_d (kp_pair_l (ZF.modelsKP Z)) d C D T ∧ Rd_entry_d u p j ∧
      Ra_pr1_d (ZF.modelsKP Z) ω d C ρ ∧ Ra_r1_d (ZF.modelsKP Z) ω D b d C ρ u β V Q e R ∧
      (∀ x, M.mem x V → Rd_entry_d x x j) ∧ ∃ P, Ra_cut_d A V P ∧ Ra_cut_d D V P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨u, d, T, hc, up, shared, fix, cuts⟩ := core.shared_first_reduct_l Z hw oa hU hs hp reduct
  obtain_dep ⟨d', T', σ, hs', hσ, upper⟩ := core.projectum_upper_bound_l Z hw oa hU hs hp
  obtain ⟨ed, et⟩ := spred_unique_l I Z.1 hs' hc
  subst d'
  subst T'
  have eq : σ = ρ := by
    rcases KP.ordinal_trichotomy_l k hσ.1 hp.1.1 with eq | lt | gt
    · exact eq
    · obtain_dep ⟨W, no, w⟩ := hσ.2.1
      have wv := core.bounded_sigma1_subset_in_reduct_l Z hw oa hU hs hp.1 acc reduct hc lt w
      exact (no (shared.initial W wv)).elim
    · exact (KP.mem_irrefl_d k ρ (upper ρ gt)).elim
  exact ⟨u, d, T, hc, up, eq ▸ hσ, shared, fix, cuts⟩

end YesMetaZFC.SetTheory.InnerModel
