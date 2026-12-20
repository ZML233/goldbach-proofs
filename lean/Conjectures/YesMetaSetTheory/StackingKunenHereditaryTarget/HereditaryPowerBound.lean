import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # Stacking mice，坍塌认证目标所需的遗传层大小

以刻画传递闭包的带根关系码代替累计秩层的大小估计。
根和载体的标记保证同一份代码只解出一个对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenHereditaryTarget
open Definitional.Project
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_rooted_code_d / stacking_rooted_code_m (p x) in M using (Extensional M) :=
  ⟪∃ D R i q V f, kpair0_sat_l(q, D, R) ∧ kpair0_sat_l(p, q, i) ∧
    wc_iso_sat_l(D, R, V, f) ∧ rd_entry0_sat_l(i, x, f)⟫

private theoremₛ stacking_rooted_code_unique_l (Z : M.Models ZF) {p x y : M.Domain}
    (a : Stacking_rooted_code_d p x) (b : Stacking_rooted_code_d p y) : x = y := by
  obtain_dep ⟨D,R,i,q,V,f,d,pair,iso,ix⟩ := a
  obtain_dep ⟨D',R',j,q',W,g,d',pair',iso',jy⟩ := b
  obtain ⟨h₁,h₂⟩ := kpair_injective_l M pair pair'
  subst q' j
  obtain ⟨h₁,h₂⟩ := kpair_injective_l M d d'
  subst D' R'
  exact wc_value_unique_l Z.1 (ZF.separates_l Z) (iso.well_founded_l (ZF.modelsKP Z))
    ⟨f,iso.graph_l,ix⟩ ⟨g,iso'.graph_l,jy⟩

variable (C : M.Models ZFC)

/-- 用子集载体、成员矩阵和根编码 Hχ 的元素。源 ZFC 按实际解码满射选取
    截面，其中 χ 是 γ 的 Hartogs 序数。 -/
theoremₛ stacking_hereditary_power_bound_l {ω γ χ H P : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ)
    (next : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ γ) (small : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ H)
    (pow : M.IsPowerSetOf P γ) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H P := by
  obtainₛ S,sq := ⟪γ × γ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ Q,powQ := ⟪𝒫(S)⟫
  obtainₛ U,up := ⟪P × Q⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ B,bp := ⟪U × γ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have codes {x} (xH : M.mem x H) : ∃ p, M.mem p B ∧ Stacking_rooted_code_d p x := by
    obtain_dep ⟨V,ν,tc,νχ,hV⟩ := (small x).mp xH
    obtain_dep ⟨g,gg⟩ := (next.2 ν (next.1.mem νχ)).mp νχ
    obtain_dep ⟨f,ff⟩ := hV
    obtain_dep ⟨D,R,d,sub,rel,iso⟩ :=
      wc_numeric_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) tc.1 (ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ff gg)
    obtain_dep ⟨r,rD,rx⟩ := iso.onto x tc.2.1
    have rsub : M.MemberSubset R S := by
      intro p hp
      obtain_dep ⟨i,j,pair⟩ := rel.1 p hp
      obtain ⟨iD,jD⟩ := rel.2 i j ⟨p,pair,hp⟩
      exact (sq p).mpr ⟨i,sub i iD,j,sub j jD,pair⟩
    obtain_dep ⟨q,hq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))).total D R
    obtain_dep ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))).total q r
    exact ⟨p,(bp p).mpr ⟨q,(up q).mpr ⟨D,(pow D).mpr sub,R,(powQ R).mpr rsub,hq⟩,
      r,sub r rD,hp⟩,D,R,r,q,V,d,hq,hp,iso,rx⟩
  obtainₛ A,aa := ⟪p ∈ B | ∃ x ∈ H, Stacking_rooted_code_d(p, x)⟫
  obtainₛ F,ff,fr := ⟪p ∈ A ↦ x ∈ H | x ∈ H ∧ Stacking_rooted_code_d(p, x)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case unique => exact fun _ _ _ _ h g => stacking_rooted_code_unique_l (ZFC.models_zf_l C) h.2 g.2
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F A H := by
    intro x xH
    obtain_dep ⟨p,pB,px⟩ := codes xH
    have pA := (aa p).mpr ⟨pB,x,xH,px⟩
    exact ⟨p,pA,(fr p x).mpr ⟨pA,xH,px⟩⟩
  have smallA : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A B :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun p hp => ((aa p).mp hp).1)
  obtain_dep ⟨μ,card⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C P
  obtain_dep ⟨g,gg⟩ := card.2.symm (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtain_dep ⟨i,ii⟩ := ZF.exists_singletonInjectionToPowerSet (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) pow
  have sizeγ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ii gg.1
  obtain_dep ⟨j,jj⟩ := inf.2
  have infμ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ := by
    obtain_dep ⟨v,vv⟩ := sizeγ
    exact ⟨card.1,ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) jj vv⟩
  have reflγ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ γ := ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h)
  obtain_dep ⟨e,ee⟩ := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf reflγ reflγ sq
  obtain_dep ⟨h,hh⟩ := ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) powQ pow ee
  have sizeQ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hh gg.1
  have sizeU := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw infμ ⟨g,gg.1⟩ sizeQ up
  have sizeB := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw infμ sizeU sizeγ bp
  obtain_dep ⟨a,ha⟩ := ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C ff onto
  obtain_dep ⟨b,hb⟩ := smallA
  obtain_dep ⟨m,hm⟩ := sizeB
  obtain_dep ⟨n,hn⟩ := card.2
  obtain_dep ⟨l,hl⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ha hb
  obtain_dep ⟨k,hk⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hl hm
  exact ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hk hn.1

/-- 若大遗传层的指标超过 2^γ，则其中已包含后继指标 χ 和整个 Hχ。
    认证可直接反射这两项，其载体使用上面构造的带根关系码估计。 -/
theoremₛ stacking_kunen_hereditary_target_power_l {ω θ T γ : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ)
    (lim : M.IsLimitOrdinal θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (bound : ∃ P μ, M.IsPowerSetOf P γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) P μ) :
    ∃ χ H, M.mem χ θ ∧ M.mem χ T ∧ M.mem H T ∧
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ H := by
  obtain_dep ⟨P,μ,pow,μθ,g,gg⟩ := bound
  obtain_dep ⟨χ,next⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ
  have χθ : M.mem χ θ := by
    have oμ := lim.1.mem μθ
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) next.1 oμ with same | χμ | μχ
    · exact same.symm ▸ μθ
    · exact lim.1.transitive μ μθ χ χμ
    · obtain_dep ⟨f,ff⟩ := (next.2 μ oμ).mp μχ
      have cantor := ZF.cardinalLess_powerSet (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) pow
      exact (cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) cantor.1
        (ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) gg ff))).elim
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) (next.isCardinal (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  obtain_dep ⟨e,ee⟩ := stacking_hereditary_power_bound_l C hw inf next hH pow
  have hHT : Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ H := ZF.hmem_of_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) lim (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hH)
    (fun _ h => h) μθ (ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ee gg)
  exact ⟨χ,H,χθ,ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) lim hT χθ,(hT H).mpr hHT,next,hH⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenHereditaryTarget
