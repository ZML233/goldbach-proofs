import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtenderEvaluation
import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtenderLength

/-! # Steel §3.2 顶扩张子超幂的实际因子

两份代表在共同支撑上计算等号及隶属。由替代得到同一个超幂到移位目标的
实际求值图，再将它交给坍塌及长度计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_repr_evaluation_atoms_l
    {ω A B P Q α β X Y j κ k L K R S F J O H D p T V q C W a b f g E G y z}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V) (limit : Di_limit_d D p T V q C W)
    (repF : Ep_repr_d q a f E) (repG : Ep_repr_d q b g G)
    (ey : Ee_value_d j a f y) (ez : Ee_value_d j b g z) :
    (E = G ↔ y = z) ∧ (Rd_entry_d E G W ↔ M.mem y z) := by
  obtain_dep ⟨hfX, m, hm, ha, D₀, hD₀, hf⟩ := repF.source_l Z family system limit
  obtain_dep ⟨hgX, n, hn, hb, D₁, hD₁, hg⟩ := repG.source_l Z family system limit
  obtain_dep ⟨l, c, r, s, hl, hc, hr, ra, hs, sb⟩ := ec_join_l Z sourceCode.omega hm hn ha hb
  have fc := fn0_of_function_l (ZF.modelsKP Z) hc.1
  have hcJ := (system.indices c).mpr ⟨l, hl, fc, hc.2⟩
  obtain_dep ⟨D₂, _, hD₂⟩ := sourceCode.space_l Z hl
  obtain_dep ⟨f', hf'X, ff', pullF, repF'⟩ :=
    ep_repr_reindex_l Z sourceCode family system limit hm hl hr hcJ fc ra hD₀ hD₂ hfX hf repF
  obtain_dep ⟨g', hg'X, gg', pullG, repG'⟩ :=
    ep_repr_reindex_l Z sourceCode family system limit hn hl hs hcJ fc sb hD₁ hD₂ hgX hg repG
  obtain_dep ⟨y', _, ey', _⟩ := sharp4MOmega_seed_evaluation_l Z ob target sourceCode emb crit
    bound hl hD₂ fc hf'X ff'
  obtain_dep ⟨z', _, ez', _⟩ := sharp4MOmega_seed_evaluation_l Z ob target sourceCode emb crit
    bound hl hD₂ fc hg'X gg'
  have eyEq := sharp4MOmega_top_evaluation_pull_l Z ob target sourceCode emb crit bound hm hl hr fc ra
    hfX hf'X pullF ey ey'
  have ezEq := sharp4MOmega_top_evaluation_pull_l Z ob target sourceCode emb crit bound hn hl hs fc sb
    hgX hg'X pullG ez ez'
  obtain_dep ⟨U, hU⟩ := family.total l c hl fc
  have quotient := ep_repr_atoms_l Z family system limit hU repF' repG'
  have targetAtoms := sharp4MOmega_top_evaluation_atoms_l Z oa ob source target sourceCode emb crit bound
    derived family hl hD₂ fc hU hf'X ff' hg'X gg' (eyEq.symm ▸ ey') (ezEq.symm ▸ ez')
  exact ⟨quotient.1.trans targetAtoms.1, quotient.2.trans targetAtoms.2⟩

/-- 同一个超幂商的所有代表都按原移位在其支撑处求值。
该求值图是保持并反映隶属的实际单射。 -/
theoremₛ sharp4MOmega_top_factor_l
    {ω A B P Q α β X Y j κ k L K R S F J O H D p T V q C W}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V) (limit : Di_limit_d D p T V q C W) :
    Ee_factor_d Z j Y q C W := by
  have atoms {a b f g E G y z} (repF : Ep_repr_d q a f E) (repG : Ep_repr_d q b g G)
      (ey : Ee_value_d j a f y) (ez : Ee_value_d j b g z) :=
    momega_repr_evaluation_atoms_l Z oa ob source target sourceCode emb crit bound derived family
      system limit repF repG ey ez
  have eval {a f E} (rep : Ep_repr_d q a f E) :
      ∃ y, M.mem y Y ∧ Ee_value_d j a f y ∧ ∀ z, Ee_value_d j a f z → z = y := by
    obtain_dep ⟨hfX, n, hn, ha, H₀, hH₀, hf⟩ := rep.source_l Z family system limit
    exact sharp4MOmega_seed_evaluation_l Z ob target sourceCode emb crit bound hn hH₀ ha hfX hf
  have read {E y} (value : ∃ u, Rd_entry_d u E q ∧ Ee_node_d j u y) :
      ∃ a f, Ep_repr_d q a f E ∧ Ee_value_d j a f y := by
    obtain_dep ⟨u, huE, a, B₀, f, tag, hfB₀, ey⟩ := value
    exact ⟨a, f, ⟨u, B₀, tag, hfB₀, huE⟩, ey⟩
  obtainₛ g, hg, spec := ⟪E ∈ C ↦ y ∈ Y | ∃ u, Rd_entry_d(u, E, q) ∧ Ee_node_d(j, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro E hEC
    obtain_dep ⟨_, a, _, f, _, _, _, _, _, _, rep⟩ := ep_repr_surjective_l Z family system limit hEC
    obtain_dep ⟨y, _, ey, _⟩ := eval rep
    obtain_dep ⟨u, B₀, tag, hfB₀, huE⟩ := rep
    exact ⟨y, u, huE, a, B₀, f, tag, hfB₀, ey⟩
  case unique =>
    intro E _ y z hy hz
    obtain_dep ⟨_, _, repF, ey⟩ := read hy
    obtain_dep ⟨_, _, repG, ez⟩ := read hz
    exact (atoms repF repG ey ez).1.mp rfl
  case bound =>
    intro E y _ hy
    obtain_dep ⟨_, _, rep, ey⟩ := read hy
    obtain_dep ⟨z, hz, _, unique⟩ := eval rep
    exact (unique y ey).symm ▸ hz
  have rep {E y} (edge : Rd_entry_d E y g) := read ((spec E y).mp edge).2
  refine ⟨g, ⟨hg, ?_⟩, spec, ?_, ?_⟩
  · intro E G y he hg'
    obtain_dep ⟨_, _, repF, ey⟩ := rep he
    obtain_dep ⟨_, _, repG, ez⟩ := rep hg'
    exact (atoms repF repG ey ez).1.mpr rfl
  · intro E G y z he hg'
    obtain_dep ⟨_, _, repF, ey⟩ := rep he
    obtain_dep ⟨_, _, repG, ez⟩ := rep hg'
    exact (atoms repF repG ey ez).2
  · intro u a B₀ f E y huE tag hfB₀ edge
    have repF : Ep_repr_d q a f E := ⟨u, B₀, tag, hfB₀, huE⟩
    obtain_dep ⟨z, _, ez, _⟩ := eval repF
    obtain_dep ⟨_, _, repG, ey⟩ := rep edge
    exact (atoms repF repG ez ey).1.mp rfl ▸ ez

/-- 从已给的层间移位构造同一个顶扩张子、良基超幂和求值因子，
并计算坍塌后嵌入的临界点及其像的长度下界。 -/
theoremₛ sharp4MOmega_top_wellfounded_length_l {ω A B P Q α β X Y j κ k L K R}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (oL : M.IsOrdinal L) (hκL : M.mem κ L) (bound : M.MemberSubset L k) :
    ∃ S F J O H D p T V q c C W, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧ Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F ∧
      Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V ∧ Di_limit_d D p T V q C W ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p T V ∧
      Ee_factor_d Z j Y q C W ∧ Wf_rel_d C W ∧ Ep_length_d Z ω κ L X R j Y q c C W := by
  obtain_dep ⟨S, F, J, O, H, D, p, T, V, q, c, C, W, hS, derived, family, coherent,
    system, limit, model, elem, _⟩ :=
    sharp4MOmega_top_ultrapower_l Z sourceCode.omega oa ob source target emb crit bound sourceCode
  have factor := sharp4MOmega_top_factor_l Z oa ob source target sourceCode emb crit bound
    derived family system limit
  obtain ⟨wf, length⟩ := sharp4MOmega_top_length_l Z sourceCode.omega oa ob source target emb crit
    oL hκL bound sourceCode family system limit model elem factor
  exact_pack ⟨S, F, J, O, H, D, p, T, V, q, c, C, W, hS, derived, family, coherent,
    system, limit, model, elem, factor, wf, length⟩

end YesMetaZFC.SetTheory.InnerModel
