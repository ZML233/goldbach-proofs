import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedSeedWitness
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.MeasuredSeedClosure
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages

/-! # 原测度窗口中固定传递种子名的各短项商 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原平坦项像在相对 Jensen 评价层中已有存在见证闭包。故同一原正规测度、
    源码和递增枚举产生全窗及每个极限初段上的实际坍塌。 -/
theorem sharp_seed_measured_window_of_named_seed_l
    {ω B S u₀ κ U H e c X R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ωX : M.mem ω X)
    (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (base : M.MemberSubset B X) (defaultNamed : M.mem u₀ B)
    (ts : M.TransitiveSet S) (names : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c X B u₀ H) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ) :
    ∃ W : SharpSeedMeasuredWindow_m Z ω B S u₀, W.height = κ ∧ W.measureSet = U ∧ W.enumeration = e ∧
      W.target = X ∧ W.code = c ∧ W.relation = R ∧ W.indiscernibles = H ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  have collapse {L V A T P D f} (_ : M.MemberSubset L H)
      (union : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L)
      (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f) :
      ∃ C k, SharpSeedTermCollapse_d Z S C X κ k D f R := by
    have seedNames x (hx : x = S ∨ M.mem x S) := (union x).mpr (Or.inl (names x hx))
    exact sharp_seed_term_collapse_of_witness_l Z hw source tr ts native flat seedNames
      (sharp_seed_flat_witness_l Z hw standard ωX source tr native flat
        ((union u₀).mpr (Or.inl defaultNamed)) seedNames lim.1 cut level) lim.1 cut level
  obtain ⟨W, hκ, hU, he, hX, hc, hH, stages⟩ :=
    sharp_seed_measured_window_data_l Z hw lim source tr (base u₀ defaultNamed) base
      (fun a ha => ((cut a).mp ha).1) measure large ready en inc collapse
  have src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X W.relation := by
    rw [← hX, ← hc]
    exact W.source
  exact ⟨W, hκ, hU, he, hX, hc, (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src source).2, hH, stages⟩

/-- 原正规测度齐化同一评价层的命名公式与尾部项，产出的蓝图和短项商
    使用同一个大集和递增枚举。 -/
theorem sharp_seed_named_measured_stages_at_layer_l
    {ω B S u₀ κ U μ c X R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ωX : M.mem ω X)
    (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (base : M.MemberSubset B X) (defaultNamed : M.mem u₀ B)
    (ts : M.TransitiveSet S) (names : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B μ) :
    ∃ (W : SharpSeedMeasuredWindow_m Z ω B S u₀) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ W.target = X ∧ W.code = c ∧ W.relation = R ∧
      SharpSeedMeasuredBlueprint_d Z W D ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) ts level
  obtain ⟨H, e, A, Q, P₀, P₁, T, J, A₀, f, D, large, en, inc, ind, family, bp, ready⟩ :=
    sharp_seed_measured_basis_l Z (c := c) (X := X) (u₀ := u₀) hw lim.1 measure below infinite small
  obtain ⟨W, hκ, hU, _, hX, hc, hR, hH, stages⟩ :=
    sharp_seed_measured_window_of_named_seed_l Z hw standard ωX lim source tr base defaultNamed
      ts names native level cut measure large ready en inc
  have blueprint : SharpSeedMeasuredBlueprint_d Z W D := by
    constructor
    · simpa only [hc, hX, hH] using ind
    · refine ⟨A, Q, P₀, P₁, T, J, A₀, f, ?_, ?_⟩
      · simpa only [hκ, hc, hX] using family
      · simpa only [hc, hX, hH] using bp
  exact ⟨W, D, hκ, hU, hX, hc, hR, blueprint, stages⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
