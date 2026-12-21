import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtender
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Length

/-! # Steel §3.2 中顶扩张子的超幂支撑

坐标代表从相对 Jensen 源层的有界统一化得到。以单点支撑送入同一张
派生测度图的超幂，计算坍塌后嵌入的临界点及其像的下界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_coordinate_value_l {ω A B P Q α β X Y j κ k L n D a i ξ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (hn : M.mem n ω) (hDX : M.mem D X)
    (space : Ep_space_d κ n D) (ha : Fn0_d n L a) (hi : Rd_entry_d i ξ a) :
    ∃ f, M.mem f X ∧ Fn0_d D X f ∧ Ee_value_d j a f ξ := by
  let K := ZF.modelsKP Z
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1.1
  have nκ := crit.ordinal.transitive ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit) n hn
  have ji := crit.fixed i (crit.ordinal.transitive n nκ i (ha.bound_l hi).1)
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => i, fun _ => i⟩
  have sat x s : φ.toBinarySchema.denote ρ x s ↔ Rd_entry_d i x s := by
    simp only [schema_eval, φ, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨f, hfX, hf, choose⟩ := ja_uniform_l Z oa source hDX crit.source φ ρ
    (fun _ => jfun.input_mem_of_pairMember ji) (fun s hs => by
      obtain_dep ⟨x, hx, hix⟩ := ((space s).mp hs).2.1 i (ha.bound_l hi).1
      exact ⟨x, hx, (sat x s).mpr hix⟩)
  have read s (hs : M.mem s D) x : Rd_entry_d s x f ↔ Rd_entry_d i x s := by
    refine ⟨fun hsx => (sat x s).mp (choose s x hsx), fun hix => ?_⟩
    obtain_dep ⟨y, _, hsy⟩ := hf.2.1 s hs
    have eq := (fn0_function_l K ((space s).mp hs)).1.2 i y x ((sat y s).mp (choose s y hsy)) hix
    exact eq ▸ hsy
  obtain_dep ⟨D', _, jD⟩ := jfun.2.2 D hDX
  obtain_dep ⟨f', _, jf⟩ := jfun.2.2 f hfX
  obtain_dep ⟨H, hHY, space'⟩ := ja_finite_space_l Z hw ob target
    (jfun.output_mem_of_pairMember crit.image) hn
  have haY := ty H hHY a ((space' a).mpr (fn0_function_l K (ha.mono_target_l bound)))
  have haD' := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty (crit.fixed n nκ) crit.image jD space bound haY ha
  let ψ : Formula 1 4 := Formula.forallMem (.bound 3) (Formula.forallMem (.bound 3)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 3)) (rd_entry0_m (.bound 2) .newest (.bound 1))))
  have tr := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty ψ
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    ⟨Fin.cases i (Fin.cases f (Fin.cases κ (fun _ => D))), fun _ => D⟩
    ⟨Fin.cases i (Fin.cases f' (Fin.cases k (fun _ => D'))), fun _ => D'⟩
    (Fin.cases ji (Fin.cases jf (Fin.cases crit.image (fun _ => jD))))
  simp only [ψ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, rd_entry0_sat_l Z.1] at tr
  have value := tr.mp (fun s hs x _ => read s hs x) a haD' ξ (bound ξ (ha.bound_l hi).2)
  exact ⟨f, hfX, hf.mono_target_l (tx κ crit.source), f', jf, value.mpr hi⟩

/-- 支撑界以下的每个序数都由这个实际超幂中的单点支撑读取。 -/
theoremₛ sharp4MOmega_support_node_l
    {ω A B P Q α β X Y j κ k L F R J O H D p T V q C W ξ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V) (limit : Di_limit_d D p T V q C W)
    (hξ : M.mem ξ L) : ∃ E u, M.mem E C ∧ Rd_entry_d u E q ∧ Ee_node_d j u ξ := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨one, ⟨zero, hz, hs⟩, h1ω⟩ := hw.exists_ordinalOne_mem
  obtainₛ a, ha, as := ⟪one ↦ ξ⟫ using (kp_pair_l (ZF.modelsKP Z)) via hξ
  have single i (hi : M.mem i one) : i = zero := ((hs i).mp hi).elim
    (fun he => (hz i he).elim) (Z.1.eq_of_same_members i zero)
  have fa := fn0_of_function_l K ha
  have haJ := (system.indices a).mpr ⟨one, h1ω, fa,
    fun i r x hi hr => (single i (ha.input_mem_of_pairMember hi)).trans
      (single r (ha.input_mem_of_pairMember hr)).symm⟩
  obtain_dep ⟨D₀, hD₀X, space₀⟩ := ja_finite_space_l Z hw oa source crit.source h1ω
  have space : Ep_space_d κ one D₀ := fun s =>
    (space₀ s).trans ⟨fn0_of_function_l K, fn0_function_l K⟩
  obtain_dep ⟨f, hfX, hf, value⟩ := momega_coordinate_value_l Z hw oa ob source target emb crit
    bound h1ω hD₀X space fa ((as zero ξ).mpr ⟨hs.predecessor_mem, rfl⟩)
  obtain_dep ⟨E, hEC, u, B₀, tag, hfB₀, huE⟩ := ep_repr_exists_l Z family system limit haJ fa space hfX hf
  exact ⟨E, u, hEC, huE, a, B₀, f, tag, hfB₀, value⟩

/-- 在派生的同一张图上装配实际超幂，其单点坐标遍及给定的支撑界。 -/
theoremₛ sharp4MOmega_top_ultrapower_l {ω A B P Q α β X Y j κ k L K R}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) :
    ∃ S F J O H D p T V q c C W, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧ Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F ∧
      Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V ∧ Di_limit_d D p T V q C W ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p T V ∧
      ∀ ξ, M.mem ξ L → ∃ E u, M.mem E C ∧ Rd_entry_d u E q ∧ Ee_node_d j u ξ := by
  obtain_dep ⟨S, F, hS, derived, family, coherent⟩ :=
    sharp4MOmega_top_extender_l Z hw oa ob source target emb crit bound
  obtain_dep ⟨J, O, H, D, p, T, V, q, c, C, W, system, limit, model, elem⟩ :=
    ep_ultrapower_l Z sourceCode family coherent
  exact_pack ⟨S, F, J, O, H, D, p, T, V, q, c, C, W, hS, derived, family, coherent, system, limit, model, elem,
    fun _ hξ => sharp4MOmega_support_node_l Z hw oa ob source target emb crit bound family system limit hξ⟩

private theoremₛ momega_factor_wf_l {Y j q C W}
    (factor : Ee_factor_d Z j Y q C W) (nonempty : ∃ x, M.mem x Y) : Wf_rel_d C W := by
  obtain_dep ⟨g, hg, _, rel, _⟩ := factor
  obtain_dep ⟨_, R, _, membership⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z nonempty
  have wf : Wf_rel_d Y R := by
    intro U _ hU
    obtain_dep ⟨x, hx, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hU
    exact ⟨x, hx, fun y hy hyx => least y hy (((membership y x).mp hyx).2.2)⟩
  exact wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hg.1)
    (fun E H x y hEH hx hy => (membership x y).mpr
      ⟨hg.1.output_mem_of_pairMember hx, hg.1.output_mem_of_pairMember hy, (rel E H x y hx hy).mp hEH⟩)

/-- 原移位的实际求值因子使超幂良基。坍塌因子固定支撑以下的序数，
因此坍塌后嵌入的临界点是 κ，临界点的像至少为 L。 -/
theoremₛ sharp4MOmega_top_length_l
    {ω A B P Q α β X Y j κ k L K R F J O H D p T V q c C W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (oL : M.IsOrdinal L) (hκL : M.mem κ L) (bound : M.MemberSubset L k)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V) (limit : Di_limit_d D p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) (elem : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p T V)
    (factor : Ee_factor_d Z j Y q C W) : Wf_rel_d C W ∧ Ep_length_d Z ω κ L X R j Y q c C W := by
  have jfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1.1
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have wf := momega_factor_wf_l Z factor ⟨k, jfun.output_mem_of_pairMember crit.image⟩
  have collapse := ep_collapse_l Z sourceCode family system limit model elem wf
  have comparison := ep_comparison_l Z hw emb sourceCode.transitive ty collapse factor
  exact ⟨wf, ep_length_l Z comparison sourceCode.transitive crit oL hκL bound
    (fun _ hξ => sharp4MOmega_support_node_l Z hw oa ob source target emb crit bound family system limit hξ)⟩

end YesMetaZFC.SetTheory.InnerModel
