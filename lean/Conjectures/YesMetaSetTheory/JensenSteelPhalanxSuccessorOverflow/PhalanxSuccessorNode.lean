import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorMiniUniverse
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.JensenUltrapowerLowHeight
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 原迭代树后继溢出的临界点

Jensen–Steel 引理 4.8 的后继步。填充边保持原载体。活动边从原树读取
操作拥有者、施加前驱、原载荷和常值箭头。三种 Jensen 源的计数见证排除
低源与无最大基数两支，并在坍塌 weasel 一支读得同一扩张子的临界共尾数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 供原后继估计使用的三个源情形。`b` 的截点容纳原有限列空间及 `b`。 -/
noncomputable def Js_successor_source_d (k : M.Models KP) (X K Ω : M.Domain) : Prop :=
  (∃ A a δ, M.IsOrdinal a ∧ Ja_value_d A a X ∧ Ra_height_d δ X ∧ M.mem δ Ω) ∨
  (∃ A a, M.IsOrdinal a ∧ Ja_value_d A a X ∧ Ra_acceptable_d k A a ∧
    ∀ b, M.mem b X → M.IsOrdinal b → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
      Ja_value_d A β C ∧ Ra_height_d μ C ∧ Ra_cardinal_cut_d k X θ μ ∧
      M.mem μ Ω ∧ M.mem K C ∧ M.mem b C) ∨
  (∃ A a γ η, M.IsOrdinal a ∧ Ja_value_d A a X ∧ Ra_acceptable_d k A a ∧
    M.mem γ X ∧ M.mem γ Ω ∧ Js_internal_cofinality_d X η γ ∧
    (∀ b, M.mem b γ → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
      Ja_value_d A β C ∧ Ra_height_d μ C ∧ Ra_cardinal_cut_d k X θ μ ∧
      M.mem μ Ω ∧ M.mem K C ∧ M.mem b C) ∧
    ∀ b, M.mem b X → M.IsOrdinal b → ∃ f, M.mem f X ∧ Sc_index_d γ b f)

/-- 目标含有 `Ω` 时，由原树的活动边导出施加前驱的内部共尾数等于
    该扩张子的原临界点，同时保留拥有者和同一扩张子载荷。 -/
theoremₛ js_phalanx_successor_overflow_l
    {ω Ω α T Q G E c₀ i s d Y S : M.Domain}
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (tree : It_tree_d Z ω c₀ α T Q G E) (hs : M.mem s α) (succ : M.SuccessorOf s i)
    (row : Rd_entry_d s d Q) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ h c, Rd_entry_d h c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (earlier : ∀ h c X R, M.mem h s → Rd_entry_d h c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (powers : ∀ c P R κ L F, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R → It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F →
      ∀ n D, M.mem n ω → M.mem D P → Ep_space_d κ n D → ∃ H, M.mem H P ∧ FilterZF.Source_d P D H)
    (classify : ∀ k c X R K κ, It_pred_d T k s → Rd_entry_d k c Q → Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R →
      Js_successor_source_d (ZF.modelsKP Z) X K Ω) (overflow : M.mem Ω Y) :
    ∃ k c b P R X V j p κ L F γ, It_pred_d T k s ∧ Rd_entry_d i c Q ∧ Rd_entry_d k b Q ∧
      It_map_d G k s j ∧ Rd_entry_d i p E ∧ It_payload_d p κ L F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b X V ∧
      It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F ∧ Ea_agree_d ω κ P X ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F b d j ∧
      M.mem γ X ∧ Js_internal_cofinality_d X κ γ := by
  obtain_dep ⟨k, c, b, d₀, j, p, pred, hc, hb, hd, hj, hp, valid⟩ := tree.steps i s hs succ
  have sameTarget := tree.diagram.model_function.2 s d₀ d hd row
  subst d₀
  rcases valid with ⟨_, _, same, _⟩ | active
  · subst c
    exact (earlier i d Y S succ.predecessor_mem hc my overflow).elim
  obtain_dep ⟨P, R, mp, tp⟩ := literal i c hc
  obtain_dep ⟨P₀, R₀, _, mp₀, owner⟩ := (tree.sources i c hc).mem_l Z ⟨P, R, mp, tp⟩
  obtain ⟨eqP, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp₀.1 mp.1
  subst P₀ R₀
  obtain_dep ⟨X, V, mx, tx⟩ := literal k b hb
  obtain_dep ⟨X₀, V₀, _, mx₀, parent⟩ := (tree.sources k b hb).mem_l Z ⟨X, V, mx, tx⟩
  obtain ⟨eqX, eqV⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  subst X₀ V₀
  have payloadRead := active
  obtain_dep ⟨κ, L, F, _, _, _, _, payload, _⟩ := payloadRead
  obtain_dep ⟨loc, agree, K, _, _, _, _, _, _, _, _, _, _, source, _⟩ :=
    active.system_l Z owner parent mp mx payload
  obtain_dep ⟨_, _, actual⟩ := active.read_l Z owner parent mp mx my ty payload
  have ownerFamily := loc.measures_l Z tree.omega (owner.read_source_l Z) owner.code owner.theory
    (powers c P R κ L F hc mp loc)
  have family := ownerFamily.transfer_l agree
  have oκL := loc.ordinals_l (ZF.modelsKP Z) tp ⟨c, mp⟩
  have oΩ := regular.isCardinal.1
  have LΩ : M.mem L Ω := by
    obtain_dep ⟨_, _, LP, _, _⟩ := loc
    have noΩ := earlier i c P R succ.predecessor_mem hc mp
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oκL.2 oΩ with eq | below | above
    · exact (noΩ (eq ▸ LP)).elim
    · exact below
    · exact (noΩ (tp L LP Ω above)).elim
  have background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω := ⟨regular.isCardinal, ωΩ⟩
  rcases classify k b X V K κ pred hb source with
    ⟨A, a, δ, oa, level, height, δΩ⟩ | ⟨A, a, oa, level, acc, cuts⟩ |
      ⟨A, a, γ, η, oa, level, acc, γX, γΩ, cf, cuts, indices⟩
  · obtain_dep ⟨ht, _, htΩ, read⟩ := js_predicate_ultrapower_low_height_l Z tree.omega oa level height δΩ
      mx my actual family background LΩ (fun _ h => h)
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) Ω (oΩ.transitive ht htΩ Ω ((read Ω).mpr ⟨overflow, oΩ⟩))).elim
  · exact (js_phalanx_mini_successor_height_le_l Z source mx my family actual background LΩ
      oa level acc cuts overflow).elim
  · have same : η = κ := by
      apply Classical.byContradiction
      intro different
      have reverse : Ea_agree_d ω κ X P := fun n D A hn hd sub => (agree n D A hn hd sub).symm
      obtain_dep ⟨_, ownerκ⟩ := reverse.subset_l.alphabet_l Z source owner oκL.1
      obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
      simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
      have map := actual.elementary_l Z mx.1 my.1
      obtain_dep ⟨κ', _, kk⟩ := map.1.1.2.2 κ source.cardinal_mem
      have crit := actual.critical_l Z source family ownerκ reverse loc pre.1.2.2.2.2.1 mx my kk
      obtain_dep ⟨Γ, _, image⟩ := map.1.1.2.2 γ γX
      exact (js_phalanx_collapsing_successor_height_l Z source mx my family actual crit cf different
        regular ωΩ LΩ γΩ image oa level acc cuts indices).2 overflow
    have criticalCofinality : Js_internal_cofinality_d X κ γ := same ▸ cf
    exact_pack ⟨k, c, b, P, R, X, V, j, p, κ, L, F, γ, pred, hc, hb, hj, hp, payload, mp, mx,
      loc, agree, actual, γX, criticalCofinality⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
