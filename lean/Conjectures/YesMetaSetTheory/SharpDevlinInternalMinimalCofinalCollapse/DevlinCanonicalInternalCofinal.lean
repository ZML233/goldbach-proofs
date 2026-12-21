import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinCanonicalUncollapse
import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.DevlinInternalCofinality

/-! # 原混合行产生内部最小 Jensen 层及共尾坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}
variable (ZC : M.Models ZFC)

/-- Devlin V.4.2 的同一实际混合行同时给出全内部初等性和首坐标下方的原固定边。
    用它启动 V.2.16 的内部最小层论证，并保留原坐标图及其纯公式实数。 -/
theoremₛ sharp_devlin_canonical_internal_cofinal_l {ω κ θ τ χ U F W : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ)
    (layer : Jh_value_d κ C) (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e) (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ → Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ U F) (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧ Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) :
    ∃ c R G₀ d E₀ H₀ real a A H E b X β B P δ V G c' R',
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R ∧ M.mem d C ∧ (∀ x, ¬ M.mem x d) ∧ M.MemberSubset H₀ C ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ H₀ ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₀ θ ∧
      (∀ i y, Rd_entry_d i y E₀ ↔
        M.mem i θ ∧ Sharp_history_coordinate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c C d γ.val G₀ i y) ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c C d d H₀ ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω C R H₀ real ∧
      Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c C H₀ ∧ M.IsLimitOrdinal a ∧ Jh_value_d a A ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' A R' ∧ Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c' A H ∧
      (∀ p, M.mem p a → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ p) ∧
      ∃ ha : Nonempty {x // M.mem x A}, ∃ hb : M.mem b A,
        M.MemberSubset H A ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H ∧
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ ∧
        SharpTailMoves_d (fun x : (rt_model_l A ha).Domain => M.mem x.val H) ∧
        (∀ x, ¬ M.mem x b) ∧
        SharpOrdinalHull_d ha (⟨b, hb⟩ : (rt_model_l A ha).Domain) H X ∧
        SharpHullCofinal_d X H ∧ SharpTermCofinal_d ha H ∧
        J_d β B ∧ Mc_iso_d X B P ∧ M.IsOrdinal δ ∧
        (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ V ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G θ ∧
        (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y P) ∧
        M.IsCofinalSubset V δ := by
  obtain_dep ⟨c, R, _, G₀, d, E₀, H₀, real, src, card, inside, _, _, _, dC, empty,
    bij, inc, coords, range, _, _, ind, code, _, mixed, _⟩ :=
    sharp_devlin_canonical_uncollapse_l ZC hw standard layer γ critical e elem moved
      fixedLower fixedZero history ord root top point reg.isLimitOrdinal
  have trC := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  have precedes {i l a b : M.Domain} (ia : Rd_entry_d i a E₀) (lb : Rd_entry_d l b E₀)
      (ab : M.mem a b) : M.mem i l := by
    have hi := ((coords i a).mp ia).1
    have hl := ((coords l b).mp lb).1
    rcases reg.isLimitOrdinal.1.compare_eq_l (ZFC.models_zf_l ZC).1 hi hl with eq | il | li
    · subst l
      have same := inc.1.1.2.1.2 i a b ia lb
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) a (same.symm ▸ ab)).elim
    · exact il
    · have ba := inc.2 l hl i hi li b a lb ia
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) a ((inc.1.2 i hi a ia).transitive b ba a ab)).elim
  have maps : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c C H₀ := by
    intro a ha b hb ab
    obtain ⟨i, ia⟩ := (range a).mp ha
    obtain ⟨l, lb⟩ := (range b).mp hb
    obtain_dep ⟨_, _, _, Q, a', _, _, av, _, _, _, _, map, reverse, j, _, graph,
      _, edge, lower, later⟩ := mixed i l a b (precedes ia lb ab) ia lb
    refine ⟨Q, map, edge, ?_, ?_⟩
    · intro x hx
      let y : ((rt_model_l C hn)).Domain := ⟨x, trC a (inside a ha) x hx⟩
      have hit := graph y
      have fixed := lower y (av.symm ▸ hx)
      rw [fixed] at hit
      exact (reverse x x).mpr hit
    · intro y hy by'
      obtain ⟨r, ry⟩ := (range y).mp hy
      exact (later r y (precedes lb ry by') ry).1
  have initial : Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ κ :=
    ⟨card.1.1, C, H₀, E₀, c, R, layer, src, inside, bij, inc, maps⟩
  obtain_dep ⟨a, A, H, E, b, X, β, B, P, δ, V, G, c', R', limit, levelA, srcA,
    mapsA, least, ha, hb, sub, enum, increasing, slides, emptyB, shell, hullCofinal,
    termCofinal, levelB, iso, oδ, height, out, grows, graph, cofinal⟩ :=
    sharp_devlin_internal_minimal_cofinal_collapse_l (ZFC.models_zf_l ZC) hw standard reg card.1.1 initial
  exact ⟨c, R, G₀, d, E₀, H₀, real, a, A, H, E, b, X, β, B, P, δ, V, G, c', R',
    src, dC, empty, inside, bij, inc, coords, ind, code, maps, limit, levelA, srcA, mapsA,
    least, ha, hb, sub, enum, increasing, slides, emptyB, shell, hullCofinal, termCofinal,
    levelB, iso, oδ, height, out, grows, graph, cofinal⟩

end YesMetaZFC.SetTheory.InnerModel
