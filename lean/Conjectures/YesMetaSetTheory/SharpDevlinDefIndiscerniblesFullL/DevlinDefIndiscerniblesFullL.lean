import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefJensenLayer
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinIndiscerniblesFullL
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefOrdinals
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 从 Devlin 原 Def 层的不可分辨元构造全 L 移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 原序数集的秩图给出完整递增枚举，其 ω₁ 初段是同一个图的限制。 -/
private theoremₛ sharp_devlin_omega_one_enumeration_l {ω α H : M.Domain}
    (hw : M.IsOmega ω) (oα : M.IsOrdinal α) (below : M.MemberSubset H α)
    (uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω) :
    ∃ θ τ rankGraph E U G, M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ∧ Or_subset_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H τ rankGraph ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E τ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E τ ∧
      (∀ i x, Rd_entry_d i x E ↔ Rd_entry_d x i rankGraph) ∧
      M.MemberSubset U H ∧ Bp_initial_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ U ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G E θ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ U ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ := by
  obtain_dep ⟨θ, first⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have reg := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, self⟩ first
  have card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ :=
    ⟨reg.isCardinal, (first.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))).mpr self⟩
  obtain_dep ⟨τ, R, rank⟩ := or_subset_rank_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oα below
  have oτ := rank.1
  have bij := rank.2.1
  have enough : M.MemberSubset θ τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) first.1 oτ with eq | earlier | later
    · subst τ
      exact fun _ h => h
    · exact oτ.transitive θ earlier
    · obtain_dep ⟨f, hf⟩ := (first.2 τ oτ).mp later
      exact (uncountable (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) bij.1 hf)).elim
  obtainₛ E, inv, rows := ⟪invₛ(R)⟫ via bij
  have fn := inv.1.1
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E τ := by
    refine ⟨⟨⟨oτ, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
    · intro i _ x ix
      exact oα.mem (below x (fn.output_mem_of_pairMember ix))
    · intro i _ j _ ij x y ix jy
      obtain_dep ⟨v, _, vy, vi⟩ := (rank.2.2 y j ((rows j y).mp jy) i).mp ij
      have same := bij.1.2 v x i vi ((rows i x).mp ix)
      exact same ▸ vy
  obtain_dep ⟨U, G, image, sub, cut, en, inc⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) first.1 enough fn increasing
  exact ⟨θ, τ, R, E, U, G, first, card, reg, rank, inv, increasing, rows, sub, image, cut, en, inc⟩

/-- Devlin V.2.16(iii) 到 (i) 的原 Def 呈示。从原不可数集构造 ω₁ 枚举。
    原载体、关系码和基点保持不变，所得真值启动 Jensen 最小层证明。
    最小 ω 行沿实际凝聚图给出 remarkable 实数码和全 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 上的初等移位。 -/
theoremₛ sharp_devlin_def_indiscernibles_full_l_l {ω α A₀ e H₀ c₀ R₀ b₀ : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) (empty : ∀ x, ¬ M.mem x e)
    (defLayer : Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l e) ω α A₀)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ A₀ R₀) (bA : M.mem b₀ A₀) (bEmpty : ∀ x, ¬ M.mem x b₀)
    (inside : M.MemberSubset H₀ A₀) (ordinals : ∀ x, M.mem x H₀ → M.IsOrdinal x)
    (uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H₀ ω) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ A₀ b₀ b₀ H₀) :
    ∃ θ τ rankGraph E₀ U₀ G₀,
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω ∧ M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ ∧ M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H₀ τ rankGraph ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ τ H₀ ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ τ ∧
      (∀ i x, Rd_entry_d i x E₀ ↔ Rd_entry_d x i rankGraph) ∧
      M.MemberSubset U₀ H₀ ∧ Bp_initial_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ U₀ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₀ E₀ θ ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₀ θ U₀ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₀ θ ∧
      Jh_value_d α A₀ ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ A₀ b₀ b₀ U₀ ∧
      ∃ a A H E d S q z X β B F δ V G c R b T real,
      M.IsLimitOrdinal a ∧ (∀ i, M.mem i a → ¬ Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ i) ∧
      Jh_value_d a A ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d A S ∧ M.mem q A ∧ (∀ x, ¬ M.mem x q) ∧
      M.MemberSubset H A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω d A q q H ∧ Rd_entry_d ω z E ∧
      (∀ x, M.mem x z → ¬ Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ A d q x) ∧
      J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
      (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      M.IsCofinalSubset V δ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R ∧ M.mem b B ∧ (∀ x, ¬ M.mem x b) ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c B b b V ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B R V real ∧
      Sharp_remarkable_formula_code_d (ZFC.models_zf_l ZC) ω T real ∧
      ∃ (source : Sharp_remarkable_source_m ZC ω δ) (shift : Sharp_remarkable_l_shift_m ZC source),
      source.real = real ∧ source.X = B ∧ source.H = V ∧ source.T = T ∧
      SharpOrderIndiscernible_d shift.generator ∧
      (∀ x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, SharpDefinableFrom_d (fun y => ∃ i, shift.generator i = y) x) ∧
      (∀ (j : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain), Pe_d j →
        (∀ i k, M.SuccessorOf k.val i.val → j (shift.generator i) = shift.generator k) →
        j = shift.map) := by
  have below (x : M.Domain) (hx : M.mem x H₀) : M.mem x α :=
    (jpdef_ordinal_height_zf_l (ZFC.models_zf_l ZC) lp_set_membership_schema (lp_set_membership_env_l e)
      hw card.1.1 defLayer (ordinals x hx)).mp (inside x hx)
  obtain_dep ⟨θ, τ, F₀, E₀, U₀, G₀, first, length, reg, rank, enumerate, grows, rows, sub, image, cut, en, inc⟩ :=
    sharp_devlin_omega_one_enumeration_l ZC hw card.1.1 below uncountable
  have level := sharp_devlin_def_jensen_layer_l ZC hw wf card empty defLayer
  have restricted : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c₀ A₀ b₀ b₀ U₀ := by
    intro a l F r n m p s t formula hn hm hp hs ht si ti
    exact ind a l F r n m p s t formula hn hm hp (hs.mono_target_l sub) (ht.mono_target_l sub) si ti
  have initial : Devlin_indiscernible_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ α :=
    ⟨card.1.1, A₀, U₀, G₀, c₀, R₀, b₀, level, src, bA, bEmpty, fun x hx => inside x (sub x hx), en, inc,
      restricted⟩
  exact ⟨θ, τ, F₀, E₀, U₀, G₀, first, length, reg, rank, enumerate, grows, rows, sub, image, cut, en, inc,
    level, restricted, sharp_devlin_indiscernibles_full_l_l ZC hw wf length reg card.1.1 initial⟩

end YesMetaZFC.SetTheory.InnerModel
