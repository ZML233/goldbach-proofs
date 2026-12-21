import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinCanonicalUncollapse
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.RemarkableTerms
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaCollapse
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Devlin V.4.2 的 ω₁ 个不可分辨元与同一公式实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 原嵌入和 ω₁ 型顶部证据产生实际不可数不可分辨集。沿同一个坐标图的
    混合壳移动得到原项值等式，沿同一个纯公式实数得到每个无限序型的实际
    Jensen 坍塌及其生成元真值。 -/
theoremₛ sharp_devlin_uncountable_readback_l (ZC : M.Models ZFC)
    {ω κ θ τ χ U F W : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (first : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω)
    (layer : Jh_value_d κ C)
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ →
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ U F)
    (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) :
    let Z := ZFC.models_zf_l ZC
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ c R B E H D T J Δ,
      Smem_d I c C R ∧ M.MemberSubset H C ∧ M.mem B C ∧ (∀ x, ¬ M.mem x B) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      ¬ M.CardinalLessOrEqual I H ω ∧ Mc_indiscernible_d I ω c C B B H ∧
      Bp_set_d I ω c C B B H J Δ ∧ Sharp_pure_real_d I ω C R H D ∧
      SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) ∧
      SharpRemarkable_d I ω T (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) ∧
      ∀ α, M.IsOrdinal α → M.MemberSubset ω α →
        ∃ qM : Bl_model_m (Bp_atom_d I ω B α T Δ),
          Sharp_em_diagram_d Z (real := D) qM ∧ ∃ b V, J_d b V ∧
          ∃ nv : Nonempty {x // M.mem x V}, ∃ j : qM.model.Domain → (rt_model_l V nv).Domain,
            (Function.Injective j ∧ Function.Surjective j) ∧
            (∀ x y, qM.model.mem x y ↔ (rt_model_l V nv).mem (j x) (j y)) ∧
            ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l V nv).Domain),
              Sharp_formula_truth_d Z ω D φ.formula ↔
                (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
                  Env (rt_model_l V nv) φ.arity) φ.formula := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have standard := (std_omega_acc_iff_l k hw).mp (wf.apply ω)
  have self : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have wc := ZF.omega_cardinal_l I Z hw
  have reg := ZFC.hartogs_regular_l I ZC hw ⟨wc, self⟩ first
  have above := (first.2 ω (hw.isOrdinal k)).mpr self
  obtain_dep ⟨c, R, _, _, B, E, H, D, src, card, HC, _, _, _, bC, empty, bij, inc,
      _, _, bounds, _, ind, code, _, _, moves⟩ :=
    sharp_devlin_canonical_uncollapse_l ZC hw standard layer γ critical e elem moved
      fixedLower fixedZero history ord root top point reg.isLimitOrdinal
  have uncountable : ¬ M.CardinalLessOrEqual I H ω := by
    intro countable
    obtain ⟨_, small⟩ := countable
    have smallTheta : M.CardinalLessOrEqual I θ ω :=
      ZF.exists_compositionInjection Z I bij.1 small
    exact first.not_cardinalLessOrEqual k smallTheta
  have tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  have cap : M.MemberSubset H κ := fun x hx => (bounds x hx).1
  have κC : M.MemberSubset κ C := fun x hx =>
    ((jh_uncountable_cardinal_height_l ZC hw card.1 card.2 layer x).mp hx).1
  have BX : M.MemberSubset B C := fun x hx => (empty x hx).elim
  have tailTr (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val H) : ((rt_model_l C hn)).TransitiveSet x :=
    fun y hy z hz => (card.1.1.mem (cap x.val hx)).transitive y.val hy z.val hz
  obtain_dep ⟨D₀, S, T, D₁, K, weak⟩ := wsk_exists_l I Z hw c bC
  obtain_dep ⟨Cf, Q, S₀, P, Tf, J, A, Ff, family⟩ := mc_family_exists_l Z hw κ c C B B
  obtain_dep ⟨Δ, blueprint⟩ := bp_exists_l I Z ω c C B B H J
  have remarkable : SharpRemarkable_d I ω T (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) :=
    moves.remarkable_l (I := I) (ω := ω) (T := T) (rt_model_ext_l Z.1 tr hn) tailTr
  refine ⟨c, R, B, E, H, D, T, J, Δ, src, HC, bC, empty, bij, inc,
    uncountable, ind, blueprint, code, moves, remarkable, ?_⟩
  intro α oa infinite
  obtain_dep ⟨qM, diagram, b, _, _, _, _, _, _, _, _, _, V, _, _, _, hV, _, _, _, _, _, _, _, _,
      nv, j, bijJ, mem, _, truth⟩ := Sharp_pure_real_d.stretch_internal_collapse_l ZC
    code hw wf reg.isCardinal above card.1.1 layer card.1.1 oa infinite bij.1.1 inc
    src weak BX HC κC cap family blueprint ind
  exact ⟨qM, diagram, b, V, hV, nv, j, bijJ, mem, truth⟩

end YesMetaZFC.SetTheory.InnerModel
