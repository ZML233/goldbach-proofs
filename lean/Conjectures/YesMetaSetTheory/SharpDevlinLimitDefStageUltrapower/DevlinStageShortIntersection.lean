import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageMeasure
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # Devlin V.4.4(v) 中可构造短序列的交

在小壳中同时保留临界点以下的序数和原函数的值域。凝聚固定每个
坐标，故原函数已经属于给定的 Jensen 源。它的短交随后沿原嵌入
在原测度种子处读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_short_graph_cover_l {ω ν A γ μ U f : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (fits : ∀ β H, J_d β H → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) β ν → M.MemberSubset H A)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (low : M.mem μ γ) (cf : L_d f) (fn : Fn0_d μ U f)
    (below : ∀ i s, Rd_entry_d i s f → M.MemberSubset s γ) :
    M.mem f A := by
  obtain_dep ⟨height, V, stage, inside⟩ := l_finite_bound_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (n := 2)
    (Fin.cases γ (fun _ => f)) (Fin.cases (l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ) (fun _ => cf))
  have γV : M.mem γ V := inside 0
  have fV : M.mem f V := inside 1
  have trV := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2
  obtain ⟨R, range⟩ := rd_fun_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) .range f f f
  have RV := (jh_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1 stage.2) .range f f f fV fV fV R range
  have fnR : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f μ R :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (fn.retarget_l (fun i s hs => (range s).mpr ⟨i, hs⟩))
  obtain ⟨p, hp⟩ := ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC fnR (fun s hs => by
    obtain ⟨i, hi⟩ := (range s).mp hs
    exact ⟨i, fnR.input_mem_of_pairMember hi, hi⟩)
  obtain ⟨q, hq⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oγ.transitive μ low)
  obtain ⟨r, hr⟩ := small
  obtain ⟨s, hs⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hq hr
  have smallR := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hp hs
  obtainₛ D, hD := ⟪γ ∪ R⟫
  obtainₛ T, hT := ⟪D ∪ {R}⟫
  obtainₛ S, hS := ⟪T ∪ {f}⟫
  have trD : M.TransitiveSet D := by
    intro x hx y hy
    apply (hD y).mpr
    left
    rcases (hD x).mp hx with hx | hx
    · exact oγ.transitive x hx y hy
    · obtain ⟨i, row⟩ := (range x).mp hx
      exact below i x row y hy
  have DV : M.MemberSubset D V :=
    fun x hx => ((hD x).mp hx).elim (trV γ γV x) (trV R RV x)
  have TV : M.MemberSubset T V :=
    fun x hx => ((hT x).mp hx).elim (DV x) (fun eq => eq ▸ RV)
  have SV : M.MemberSubset S V :=
    fun x hx => ((hS x).mp hx).elim (TV x) (fun eq => eq ▸ fV)
  have sizeD : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) D ν :=
    ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf ⟨r, hr⟩ smallR hD
  have sizeT := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf sizeD hT
  have sizeS := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf sizeT hS
  obtain_dep ⟨X, b, H, F, j, _, _, _, _, seeds, bound, hH, iso, hSrc, hTgt, hMap, rows, fixed⟩ :=
    sharp_devlin_small_condensation_bound_l ZC hw inf stage ⟨f, fV⟩ SV sizeS
  have DX : M.MemberSubset D X :=
    fun x hx => seeds x ((hS x).mpr (.inl ((hT x).mpr (.inl hx))))
  have point {x} (hx : M.mem x D) (sub : M.MemberSubset x D) : Rd_entry_d x x j :=
    (rows x x).mpr (fixed D trD DX x (DX x hx) sub)
  have μμ := point ((hD μ).mpr (.inl low))
    (fun i hi => (hD i).mpr (.inl (oγ.transitive μ low i hi)))
  have RR : Rd_entry_d R R j := (rows R R).mpr (fixed D trD DX R
    (seeds R ((hS R).mpr (.inl ((hT R).mpr (.inr rfl)))))
    (fun s hs => (hD s).mpr (.inr hs)))
  obtain ⟨g, gH, fg⟩ := iso.function.2.1 f (seeds f ((hS f).mpr (.inr rfl)))
  have gf := (rows f g).mpr fg
  have trH := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hH.2
  have native := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fnR
  have gn := (Smap_d.function_l (ZFC.models_zf_l ZC) hw trH trV hSrc hTgt hMap μμ RR gf).mpr native
  have eq : g = f := gn.ext_l (ZFC.models_zf_l ZC).1 native (fun i hi => by
    obtain ⟨s, sR, row⟩ := fnR.2.2 i hi
    have ii := point ((hD i).mpr (.inl (oγ.transitive μ low i hi)))
      (fun x hx => (hD x).mpr (.inl (oγ.transitive i (oγ.transitive μ low i hi) x hx)))
    have ss := point ((hD s).mpr (.inr sR))
      (fun x hx => (hD x).mpr (.inl (below i s row x hx)))
    exact ⟨s, (Smap_d.entry_l (ZFC.models_zf_l ZC) hw trH trV hSrc hTgt hMap ii ss gf).mpr row, row⟩)
  exact eq ▸ fits b H hH bound g gH

/-- 原构造性短图的交沿原嵌入在原种子读回。小凝聚壳固定原图，
    因而其源内性可由该壳的容量和包含关系证明。 -/
theoremₛ sharp_devlin_source_short_intersection_l
    {ω ν A B a b j γ γ' P U μ f : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (trA : M.TransitiveSet A) (trB : M.TransitiveSet B) (closedA : Rd_closed_d A)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A a B b j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (trace : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U) (ultra : Rel_ultra_d γ P U)
    (constructible : ∀ x, M.mem x A → L_d x)
    (covers : ∀ s, L_d s → M.MemberSubset s γ → M.mem s A)
    (fits : ∀ β H, J_d β H → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) β ν → M.MemberSubset H A)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (low : M.mem μ γ) (cf : L_d f) (fn : Fn0_d μ U f) :
    ∃ H, L_d H ∧ M.mem H U ∧
      ∀ x, M.mem x H ↔ M.mem x γ ∧ ∀ i s, Rd_entry_d i s f → M.mem x s := by
  have fA := devlin_short_graph_cover_l ZC hw inf fits oγ small low cf fn
    (fun i s hs => ultra.base.bounds s (fn.bound_l hs).2)
  obtain ⟨R, range⟩ := rd_fun_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) .range f f f
  have RA := closedA .range f f f fA fA fA R range
  have fnR : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f μ R :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (fn.retarget_l (fun i s hs => (range s).mpr ⟨i, hs⟩))
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j A B := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain ⟨f', _, ff'⟩ := map.2.2 f fA
  obtain ⟨R', _, RR'⟩ := map.2.2 R RA
  have fnR' := (spred_function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw emb trA trB (fixed μ low) RR' ff').mp
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fnR)
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.forallMem (.bound 3) (Formula.forallMem (.bound 3)
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)))
    delta0 := deltaₛ .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _))) }
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases R (fun _ => μ)), fun _ => μ⟩
  let η : Env M 3 := ⟨Fin.cases f' (Fin.cases R' (fun _ => μ)), fun _ => μ⟩
  have read (ξ : Env M 3) x : ψ.toUnarySchema.denote ξ x ↔
      ∀ i, M.mem i (ξ.bound 2) → ∀ s, M.mem s (ξ.bound 1) →
        Rd_entry_d i s (ξ.bound 0) → M.mem x s := by
    simp only [ψ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l (ZFC.models_zf_l ZC).1]
    rfl
  have cR : L_d R := constructible R RA
  have cμ := l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (oγ.mem low)
  obtain_dep ⟨H, cH, cut⟩ := l_separation_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ψ ρ (Fin.cases cf (Fin.cases cR (fun _ => cμ)))
    (l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ)
  have subH : M.MemberSubset H γ := fun x hx => ((cut x).mp hx).1
  have hit := ed_value_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw emb trA trB row seed trace
    ψ ρ η (Fin.cases ff' (Fin.cases RR' (fun _ => fixed μ low))) (covers H cH subH) cut
  refine ⟨H, cH, hit.mpr ((read η γ).mpr ?_), fun x => (cut x).trans (and_congr_right fun _ => ?_)⟩
  · intro i hi s hs edge
    obtain ⟨t, _, row⟩ := fnR.2.2 i hi
    obtain_dep ⟨_, t', tt', seed⟩ := (trace t).mp (fn.bound_l row).2
    have ii := fixed i (oγ.transitive μ low i hi)
    have row' := (spred_entry_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw emb trA trB ii tt' ff').mp row
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fnR').1.2 i t' s row' edge ▸ seed
  · exact (read ρ x).trans ⟨fun all i s edge =>
      all i (fnR.input_mem_of_pairMember edge) s (fnR.output_mem_of_pairMember edge) edge,
      fun all i _ s _ edge => all i s edge⟩

/-- V.4.4(v) 对任何 L 中的实际短序列成立。交限制在临界点上，
    空序列的交因而就是临界点。 -/
theoremₛ sharp_devlin_stage_short_intersection_l {ω ν α A B j γ γ' P U μ f : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν) (oγ : M.IsOrdinal γ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (d : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (fixed : ∀ i, M.mem i γ → Rd_entry_d i i j)
    (low : M.mem μ γ) (cf : L_d f) (fn : Fn0_d μ U f) :
    ∃ H, L_d H ∧ M.mem H U ∧
      ∀ x, M.mem x H ↔ M.mem x γ ∧ ∀ i s, Rd_entry_d i s f → M.mem x s := by
  obtain ⟨a, b, emb⟩ := d.embedding
  have trA := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) d.source.2
  have fits (β H : M.Domain) (level : J_d β H) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) β ν) :
      M.MemberSubset H A :=
    trA H (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (sharp_devlin_ordinal_below_l (ZFC.models_zf_l ZC) d.source.1 level.1 thin bound)
      level.2 d.source.2)
  exact sharp_devlin_source_short_intersection_l ZC hw inf oγ small trA d.targetTransitive
    (jh_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) d.source.1 d.source.2) emb d.criticalRow d.seed d.trace d.ultra
    (fun x hx => ⟨α, A, d.source, hx⟩) d.covers fits fixed low cf fn

end YesMetaZFC.SetTheory.InnerModel
