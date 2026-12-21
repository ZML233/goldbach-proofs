import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinSmallCondensation
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # Devlin 原异层嵌入的相对超滤与种子比较

相对超滤只在原临界点的可构造子集上判定。小壳坍塌后的函数图可用
原嵌入在同一个种子求值，测度一成员比较保留为目标中的实际成员关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure DevlinStageMeasure_d (ω α A B j γ γ' P U : M.Domain) : Prop where
  source : J_d α A
  targetTransitive : M.TransitiveSet B
  embedding : ∃ a b, Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω A a B b j
  criticalRow : Rd_entry_d γ γ' j
  seed : M.mem γ γ'
  covers : ∀ s, L_d s → M.MemberSubset s γ → M.mem s A
  power : Source_d A γ P
  trace : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j γ γ U
  ultra : Rel_ultra_d γ P U

/-- V.4.4(i–iv) 对原异层初等图成立。容许域由 V.4.3 的基数界及凝聚
    保证恰为 L 的 γ 子集。 -/
theoremₛ sharp_devlin_stage_measure_l (ZC : M.Models ZFC)
    {ω ν α A B j γ γ' a b : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (src : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (trB : M.TransitiveSet B)
    (elem : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A a B b j)
    (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ') :
    ∃ P U, DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨P, U, power, trace, ultra⟩ := ed_source_ultrafilter_l I Z hw elem
    (jh_value_transitive_l K src.2) trB (jh_value_closed_l K src.1 src.2) row seed
  exact ⟨P, U, src, trB, ⟨a, b, elem⟩, row, seed,
    fun _ ls sub => sharp_devlin_constructible_subset_cover_l ZC hw inf src.1 thin oγ small src.2 ls sub,
    power, trace, ultra⟩

/-- 原源和原目标上的种子求值保持超滤商的一条实际降边。
    只需源内参数可构造，且临界点的所有可构造子集已在源层中。 -/
theoremₛ sharp_devlin_source_seed_mem_l
    {ω A B a b j γ γ' P U : M.Domain} (hw : M.IsOmega ω)
    (trA : M.TransitiveSet A) (trB : M.TransitiveSet B)
    (elem : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω A a B b j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (constructible : ∀ x, M.mem x A → L_d x)
    (covers : ∀ s, L_d s → M.MemberSubset s γ → M.mem s A)
    (power : Source_d A γ P) (trace : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j γ γ U) (ultra : Rel_ultra_d γ P U)
    {f g x y W : M.Domain} (hf : Sfun_d A γ f) (hg : Sfun_d A γ g)
    (evf : Ee_value_d j γ f x) (evg : Ee_value_d j γ g y) (large : M.mem W U)
    (pointwise : ∀ v, M.mem v W → ∃ s t, Rd_entry_d v s f ∧ Rd_entry_d v t g ∧ M.mem s t) :
    M.mem x y := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j A B := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := elem
    exact h.1.1
  obtain_dep ⟨hfA, F, hFA, hfF⟩ := hf
  obtain_dep ⟨hgA, G, hGA, hgG⟩ := hg
  obtain ⟨f', ff', γx⟩ := evf
  obtain ⟨g', gg', γy⟩ := evg
  obtain ⟨F', _, FF'⟩ := map.2.2 F hFA
  obtain ⟨G', _, GG'⟩ := map.2.2 G hGA
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (.mem (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ := (((⟨fun _ => F, fun _ => F⟩ : Env M 1).push G).push f).push g
  let η := (((⟨fun _ => F', fun _ => F'⟩ : Env M 1).push G').push f').push g'
  have read (ξ : Env M 4) v : ψ.toUnarySchema.denote ξ v ↔ ∃ s, M.mem s (ξ.bound 3) ∧
      ∃ t, M.mem t (ξ.bound 2) ∧ Rd_entry_d v s (ξ.bound 1) ∧ Rd_entry_d v t (ξ.bound 0) ∧ M.mem s t := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  have γA := map.input_mem_of_pairMember row
  have params : ∀ i, L_d (ρ.bound i) := Fin.cases (constructible g hgA) (Fin.cases (constructible f hfA)
      (Fin.cases (constructible G hGA) (fun _ => constructible F hFA)))
  obtain_dep ⟨H, hL, spec⟩ := l_separation_l (ZF.models_kpi_l Z) ψ ρ params (X := γ) (constructible γ γA)
  have sub : M.MemberSubset H γ := fun v hv => ((spec v).mp hv).1
  have HP := (power H).mpr ⟨covers H hL sub, sub⟩
  have hit := ultra.upward W H large HP (fun v hv => by
    obtain ⟨s, t, vs, vt, st⟩ := pointwise v hv
    exact (spec v).mpr ⟨ultra.base.bounds W large v hv, (read ρ v).mpr
      ⟨s, (hfF.bound_l vs).2, t, (hgG.bound_l vt).2, vs, vt, st⟩⟩)
  have transfer := ed_value_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw elem trA trB row seed trace
    ψ ρ η (Fin.cases gg' (Fin.cases ff' (Fin.cases GG' (fun _ => FF'))))
    (covers H hL sub) spec
  obtain ⟨s, _, t, _, γs, γt, st⟩ := (read η γ).mp (transfer.mp hit)
  have fnf := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw elem trA trB row FF' ff').mp hfF
  have fng := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw elem trA trB row GG' gg').mp hgG
  have eqf := (fn0_function_l (ZF.modelsKP Z) fnf).1.2 γ s x γs γx
  have eqg := (fn0_function_l (ZF.modelsKP Z) fng).1.2 γ t y γt γy
  exact eqf ▸ eqg ▸ st

namespace DevlinStageMeasure_d

variable {Z} {ω α A B j γ γ' P U : M.Domain}

/-- 某个容许集合属于原代数，恰当它是可构造的 γ 子集。 -/
theoremₛ constructible_power_l (d : DevlinStageMeasure_d Z ω α A B j γ γ' P U) (s : M.Domain) :
    M.mem s P ↔ L_d s ∧ M.MemberSubset s γ := by
  refine (d.power s).trans ⟨?_, ?_⟩
  · rintro ⟨hs, sub⟩
    exact ⟨⟨α, A, d.source, hs⟩, sub⟩
  · exact fun ⟨ls, sub⟩ => ⟨d.covers s ls sub, sub⟩

/-- V.4.6 的一条降边。函数图限制在原嵌入的定义域内，比较集由 L 分离
    后仍在原定义域内。原种子处的两个图值保留严格成员关系。 -/
theoremₛ local_seed_mem_l
    (d : DevlinStageMeasure_d Z ω α A B j γ γ' P U) (hw : M.IsOmega ω)
    {f g x y W : M.Domain} (hf : Sfun_d A γ f) (hg : Sfun_d A γ g)
    (evf : Ee_value_d j γ f x) (evg : Ee_value_d j γ g y) (large : M.mem W U)
    (pointwise : ∀ v, M.mem v W → ∃ s t, Rd_entry_d v s f ∧ Rd_entry_d v t g ∧ M.mem s t) :
    M.mem x y := by
  obtain ⟨a, b, elem⟩ := d.embedding
  exact sharp_devlin_source_seed_mem_l Z hw (jh_value_transitive_l (ZF.models_kpi_l Z) d.source.2)
    d.targetTransitive elem d.criticalRow d.seed (fun t ht => ⟨α, A, d.source, ht⟩)
    d.covers d.power d.trace d.ultra hf hg evf evg large pointwise

end DevlinStageMeasure_d
end YesMetaZFC.SetTheory.InnerModel
