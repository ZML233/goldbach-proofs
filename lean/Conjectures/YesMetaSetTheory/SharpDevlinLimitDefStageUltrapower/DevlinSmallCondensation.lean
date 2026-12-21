import YesMetaZFC.SetTheory.InnerModel.GCH.Model

/-! # Devlin V.4.3–4.6 的小壳凝聚

壳的基数界把同一个实际坍塌送入原嵌入的定义域。可构造临界点子集
由这种坍塌逐点保持，不要求临界点是背景模型的基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 内部小种子的一次实际初等取壳和凝聚。保留同一坍塌层的内部索引单射，
    逆图保持内部全部公式码，坍塌固定由种子覆盖的传递参数及其子集。 -/
theoremₛ sharp_devlin_small_condensation_bound_l
    {ω ν height V A : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (stage : J_d height V) (ne : ∃ x, M.mem x V) (sub : M.MemberSubset A V)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A ν) :
    ∃ X b B F j c R d S, M.MemberSubset A X ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b ν ∧ J_d b B ∧
      Mc_iso_d X B F ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d V S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d B V j ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
      ∀ D, M.TransitiveSet D → M.MemberSubset D X →
        ∀ x, M.mem x X → M.MemberSubset x D → Rd_entry_d x x F := by
  obtain_dep ⟨d, S, model, hS⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ne
  have src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d V S := ⟨model, hS⟩
  obtain_dep ⟨X, e, T, hX, seeds, size, elem⟩ := selem_hull_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw inf model sub small
  have sigma := selem_sigma1_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src hX elem
  obtain_dep ⟨b, B, F, hB, iso, height, fixed⟩ :=
    jc_bounded_condensation_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1 stage.2 sigma
  obtain ⟨p, hp⟩ := height
  obtain ⟨q, hq⟩ := size
  have bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b ν := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hp hq
  obtain_dep ⟨c, R, j, hR, _, _, graph, inverse⟩ := mc_smaps_l (ZFC.models_zf_l ZC) hw iso (smem_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src hX)
  exact ⟨X, b, B, F, j, c, R, d, S, seeds, bound, hB, iso, hR, src,
    inverse.target_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 hX elem, graph, fixed⟩

/-- 容量较小的序数严格低于原源层索引。 -/
theoremₛ sharp_devlin_ordinal_below_l (W : M.Models ZF) {α b ν : M.Domain}
    (oα : M.IsOrdinal α) (ob : M.IsOrdinal b)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) α ν)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) b ν) : M.mem b α := by
  let kp := ZF.modelsKP W
  let J := kp_pair_l kp
  rcases KP.ordinal_trichotomy_l kp ob oα with eq | lt | gt
  · exact (thin (eq ▸ bound)).elim
  · exact lt
  · obtain ⟨s, hs⟩ := ZF.exists_inclusionInjection W J (ob.transitive α gt)
    obtain ⟨t, ht⟩ := bound
    exact (thin (ZF.exists_compositionInjection W J hs ht)).elim

/-- 对原 Jensen 源，宏索引较小足以将同一坍塌放入源层。 -/
theoremₛ sharp_devlin_small_condensation_l
    {ω ν α height V A : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oα : M.IsOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (stage : J_d height V) (ne : ∃ x, M.mem x V) (sub : M.MemberSubset A V)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A ν) :
    ∃ X b B F j c R d S, M.MemberSubset A X ∧ M.mem b α ∧ J_d b B ∧
      Mc_iso_d X B F ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c B R ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d V S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d B V j ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
      ∀ D, M.TransitiveSet D → M.MemberSubset D X →
        ∀ x, M.mem x X → M.MemberSubset x D → Rd_entry_d x x F := by
  obtain_dep ⟨X, b, B, F, j, c, R, d, S, seeds, bound, hB, iso, hR, src, elem, graph, fixed⟩ :=
    sharp_devlin_small_condensation_bound_l ZC hw inf stage ne sub small
  exact ⟨X, b, B, F, j, c, R, d, S, seeds, sharp_devlin_ordinal_below_l (ZFC.models_zf_l ZC) oα hB.1 thin bound,
    hB, iso, hR, src, elem, graph, fixed⟩

/-- V.4.3 的容许幂集包含，从一个可构造子集的实际壳坍塌读回。
    ν 只界定 γ 的背景大小。 -/
theoremₛ sharp_devlin_constructible_subset_condensation_l
    {ω ν γ x : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (cx : L_d x) (xγ : M.MemberSubset x γ) :
    ∃ b B, J_d b B ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b ν ∧ M.mem x B := by
  obtain_dep ⟨a, V, hV, bounds⟩ := l_finite_bound_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (n := 2) (Fin.cases γ (fun _ => x))
    (Fin.cases (l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oγ) (fun _ => cx))
  obtainₛ A, seeds := ⟪γ ∪ {x}⟫
  have γV : M.mem γ V := bounds 0
  have xV : M.mem x V := bounds 1
  have sub : M.MemberSubset A V := fun y hy => ((seeds y).mp hy).elim
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hV.2 γ γV y) (fun eq => eq ▸ xV)
  obtain_dep ⟨X, b, B, F, _, _, _, _, _, inside, bound, hB, iso, _, _, _, _, fixed⟩ :=
    sharp_devlin_small_condensation_bound_l ZC hw inf hV ⟨x, xV⟩ sub
      (ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf small seeds)
  have xF := fixed γ oγ.transitive (fun y hy => inside y ((seeds y).mpr (.inl hy)))
    x (inside x ((seeds x).mpr (.inr rfl))) xγ
  exact ⟨b, B, hB, bound, (iso.function.bound_l xF).2⟩

/-- V.4.3 中容许幂集在原 Jensen 源内的覆盖。 -/
theoremₛ sharp_devlin_constructible_subset_cover_l
    {ω ν α γ C x : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (oα : M.IsOrdinal α) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (oγ : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (stage : Jh_value_d α C) (cx : L_d x) (xγ : M.MemberSubset x γ) : M.mem x C := by
  obtain_dep ⟨b, B, hB, bound, xB⟩ :=
    sharp_devlin_constructible_subset_condensation_l ZC hw inf oγ small cx xγ
  have bα := sharp_devlin_ordinal_below_l (ZFC.models_zf_l ZC) oα hB.1 thin bound
  exact jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage B (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) bα hB.2 stage) x xB

end YesMetaZFC.SetTheory.InnerModel
