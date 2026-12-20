import YesMetaZFC.Model.Forcing.Collapse.Iteration
import YesMetaZFC.Model.Forcing.Collapse.PartialFunctionCertificate

/-! # 二元 Lévy 坍缩的内部偏序

`Col(κ,Y)` 使用定义域含于 `κ` 且大小严格小于 `κ` 的部分函数。
模型内部任意长度 `δ ∈ κ` 的下降链有由并图给出的下界。
源坐标和值的稠密性使每条条件都迫使旧 `κ` 到旧 `Y` 的满射存在。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Levy_pair_cond_d / levy_pair_cond_m (κ X Y p) in M using I :=
  ⟪∃ μ ∈ κ, coll_sat_l(μ, X, Y, p)⟫

variable (hZF : M.Models ZF)

/-- 分离从内部幂集取得实际条件集，反向包含给出加强序。 -/
theoremₛ levy_pair_order_l (κ Y : M.Domain) : ∃ B R,
    (∀ p, M.mem p B ↔ Levy_pair_cond_d
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ κ Y p) ∧
    (∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧
    Cond_order_d M B R B := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtainₛ P, hP := ⟪κ × Y⟫ using I
  obtainₛ B, hB := ⟪p ∈ 𝒫(P) | Levy_pair_cond_d(κ, κ, Y, p)⟫ using I
  obtain_dep ⟨R, hR, order, _⟩ := subset_order_l M hZF B
  refine ⟨B, R, fun p => (hB p).trans ⟨And.right, ?_⟩, hR, order⟩
  rintro ⟨μ, hμ, hp⟩
  refine ⟨?_, μ, hμ, hp⟩
  intro a ha
  obtain_dep ⟨x, y, code⟩ := hp.1.1 a ha
  obtain ⟨hx, hy⟩ := hp.2.1 x y ⟨a, code, ha⟩
  exact (hP a).mpr ⟨x, hx, y, hy, code⟩

/-- 内部 Lévy 坍缩偏序的存在性可直接用基线中的部分函数谓词陈述。 -/
theoremₛ levy_pair_order_exists_l (κ Y : M.Domain) : ∃ B R,
    (∀ p, M.mem p B ↔ ∃ μ, M.mem μ κ ∧
      Coll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) μ κ Y p) ∧
    (∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧
    Cond_order_d M B R B := by
  exact levy_pair_order_l hZF κ Y

/-- 长度严格小于正则 `κ` 的链有实际并图下界。 -/
theoremₛ levy_pair_chain_l (hZFC : M.Models ZFC) {ω κ Y B R δ f}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ)
    (hB : ∀ p, M.mem p B ↔ Levy_pair_cond_d
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ κ Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hδ : M.mem δ κ) (hf : M.IsSetFunctionFromTo
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) f δ B)
    (decreasing : ∀ i j p q, M.mem i j → M.PairMember
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) i p f → M.PairMember
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) j q f → Entry_d M q p R) :
    ∃ q, M.mem q B ∧ ∀ i p, M.PairMember
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) i p f → Entry_d M q p R := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtainₛ A, hA := ⟪ranₛ(f)⟫
  obtainₛ q, hq := ⟪⋃A⟫
  have hδOrd := hκ.isCardinal.1.mem hδ
  have hcond {p} (hp : M.mem p A) : Levy_pair_cond_d I κ κ Y p := by
    obtain_dep ⟨i, hip⟩ := (hA p).mp hp
    exact (hB p).mp (hf.output_mem_of_pairMember hip)
  have sub {i p} (hip : M.PairMember I i p f) : M.MemberSubset p q := fun a ha =>
    (hq a).mpr ⟨p, (hA p).mpr ⟨i, hip⟩, ha⟩
  have fn : M.IsSetFunctionFromTo I f δ A := ⟨hf.1, hf.2.1, fun i hi => by
    obtain_dep ⟨p, _, hip⟩ := hf.2.2 i hi
    exact ⟨p, (hA p).mpr ⟨i, hip⟩, hip⟩⟩
  have sizeA : M.CardinalLessOrEqual I A δ := ZF.ordinal_image_bound_l I hZF hδOrd
    (ZF.exists_inclusionInjection hZF I (fun _ h => h)) fn (fun p hp =>
      ((hA p).mp hp).imp fun i hip => ⟨hf.input_mem_of_pairMember hip, hip⟩)
  obtain_dep ⟨μ, hμ, sizeq⟩ := ZFC.small_union_l I hZFC hω hκ hωκ hδ sizeA hq (fun p hp => by
    obtain_dep ⟨ν, hn, hc⟩ := hcond hp
    exact ⟨ν, hn, hc.2.2⟩)
  have qCond : Levy_pair_cond_d I κ κ Y q := by
    refine ⟨μ, hμ, ⟨⟨?_, ?_⟩, ?_, sizeq⟩⟩
    · intro a ha
      obtain_dep ⟨p, hp, hap⟩ := (hq a).mp ha
      obtain_dep ⟨_, _, hc⟩ := hcond hp
      exact hc.1.1 a hap
    · rintro x y z ⟨a, hay, ha⟩ ⟨b, hbz, hb⟩
      obtain_dep ⟨p, hp, hap⟩ := (hq a).mp ha
      obtain_dep ⟨r, hr, hbr⟩ := (hq b).mp hb
      obtain_dep ⟨i, hip⟩ := (hA p).mp hp
      obtain_dep ⟨j, hjr⟩ := (hA r).mp hr
      obtain_dep ⟨_, _, cp⟩ := hcond hp
      obtain_dep ⟨_, _, cr⟩ := hcond hr
      rcases hδOrd.compare_eq_l hZF.1 (hf.input_mem_of_pairMember hip) (hf.input_mem_of_pairMember hjr)
        with eq | ij | ji
      · subst j
        have eq := hf.1.2 i p r hip hjr
        subst r
        exact cp.1.2 x y z ⟨a, hay, hap⟩ ⟨b, hbz, hbr⟩
      · have pr := ((hR r p).mp (decreasing i j p r ij hip hjr)).2.2
        exact cr.1.2 x y z ⟨a, hay, pr a hap⟩ ⟨b, hbz, hbr⟩
      · have rp := ((hR p r).mp (decreasing j i r p ji hjr hip)).2.2
        exact cp.1.2 x y z ⟨a, hay, hap⟩ ⟨b, hbz, rp b hbr⟩
    · rintro x y ⟨a, hxy, ha⟩
      obtain_dep ⟨p, hp, hap⟩ := (hq a).mp ha
      obtain_dep ⟨_, _, hc⟩ := hcond hp
      exact hc.2.1 x y ⟨a, hxy, hap⟩
  have hqB := (hB q).mpr qCond
  exact ⟨q, hqB, fun i p hip => (hR q p).mpr ⟨hqB, hf.output_mem_of_pairMember hip, sub hip⟩⟩

/-- `Col(κ,Y)` 在每条条件上迫使旧 `κ` 到旧 `Y` 的满射。 -/
theoremₛ levy_pair_forces_surjection_l {ω κ Y B R a}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsCardinal
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ)
    (hY : ∃ y, M.mem y Y)
    (hB : ∀ p, M.mem p B ↔ Levy_pair_cond_d
      (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) κ κ Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B) (ha : M.mem a B) : Collapses_d B R B a κ Y := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  classical
  have extend {p x y} (hp : M.mem p B) (hx : M.mem x κ) (hy : M.mem y Y)
      (fresh : ¬ ∃ z, M.PairMember I x z p) :
      ∃ q, Below_d M B R B q p ∧ Entry_d M x y q := by
    obtain_dep ⟨μ, hμ, hc⟩ := (hB p).mp hp
    obtain_dep ⟨ν, hν, hInf, hbound, _⟩ := ZF.common_cardinal_l I hZF hκ.1 hωκ hμ hμ
    obtain ⟨F, hF⟩ := hc.2.2
    obtain ⟨G, hG⟩ := hbound
    have small : M.CardinalLessOrEqual I p ν := ZF.exists_compositionInjection hZF I hF hG
    obtain_dep ⟨q, s, _, hq, qFn, hxy⟩ := ZF.pfn_insert_l I hZF ⟨hc.1, hc.2.1⟩ hx hy fresh
    have sizeq := ZF.infinite_insert_l I hZF hω hInf small hq
    have hqB := (hB q).mpr ⟨ν, hν, qFn.1, qFn.2, sizeq⟩
    exact ⟨q, subset_below_l hZF hR hp hqB (fun v hv => (hq v).mpr (Or.inl hv)), hxy⟩
  have certificate : Psurj_d hZF B R B κ Y := by
    refine ⟨?_, fun p q hpq => ((hR p q).mp hpq).2.2, ?_, ?_⟩
    · intro p hp
      obtain_dep ⟨_, _, hc⟩ := (hB p).mp hp
      exact ⟨hc.1, hc.2.1⟩
    · intro x hx p hp nz
      by_cases existsValue : ∃ y, Entry_d M x y p
      · exact ⟨p, below_refl_l O hp nz, existsValue⟩
      · obtain_dep ⟨y, hy⟩ := hY
        obtain_dep ⟨q, hqp, hxy⟩ := extend hp hx hy existsValue
        exact ⟨q, hqp, y, hxy⟩
    · intro y hy p hp _
      obtain_dep ⟨μ, hμ, hc⟩ := (hB p).mp hp
      obtain_dep ⟨x, hx, fresh⟩ := coll_fresh_l I hZF hc (ZF.cardinal_not_le_member_l I hZF hκ hμ)
      obtain_dep ⟨q, hqp, hxy⟩ := extend hp hx hy fresh
      exact ⟨q, hqp, x, hxy⟩
  exact certificate.collapse_l hZF O ha (fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) B (eq ▸ ha))

end YesMetaZFC.Model.Forcing.Internal
