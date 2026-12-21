import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.DevlinStageMeasure
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # Devlin V.4.6 的小壳下降列论证

将商下降列的实际代表收入同一个小初等壳。坍塌后的代表属于
原异层嵌入的定义域，固定临界点以下的逆图把大集上的每条降边读回。
在原种子统一化这些值，得到背景模型中实际的下降图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 沿实际初等图反射函数的源内值域界。 -/
private theoremₛ devlin_source_function_pull_l {ω X Y c R d S j D f g : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tgt : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y j)
    (DD : Rd_entry_d D D j) (fg : Rd_entry_d f g j) (hg : Sfun_d Y D g) : Sfun_d X D f := by
  obtain_dep ⟨_, C, hC, fn⟩ := hg
  let φ : Formula 1 3 := .neg (fn0_m (.bound 2) .newest (.bound 1))
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => D), fun _ => D⟩
  let η : Env M 2 := ⟨Fin.cases g (fun _ => D), fun _ => D⟩
  have read (ξ : Env M 2) a : Formula.satisfies (ξ.push a) φ ↔ ¬ Fn0_d (ξ.bound 1) a (ξ.bound 0) := by
    exact (Formula.satisfies_neg_iff _ _).trans (not_congr (fn0_sat_l (ZFC.models_zf_l ZC).1 _ (.bound 2) .newest (.bound 1)))
  have transfer := Smap_d.forall_delta_l (ZFC.models_zf_l ZC) hw trX trY src tgt map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.neg (fn0_delta_l ..)) ρ η (Fin.cases fg (fun _ => DD))
  apply Classical.byContradiction
  intro no
  have source a (ha : M.mem a X) : Formula.satisfies (ρ.push a) φ :=
    (read ρ a).mpr fun fa => no ⟨map.1.1.input_mem_of_pairMember fg, a, ha, fa⟩
  exact (read η C).mp (transfer.mp source C hC) fn

/-- 同一个小壳坍塌保留原商下降列的代表边。
    由该壳的内部容量判定它是否落在原嵌入定义域，随后在原种子读回降边。 -/
theoremₛ sharp_devlin_source_ultrapower_wf_l
    {ω ν A B a b j γ γ' P U height V c R G d q C T : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (trA : M.TransitiveSet A) (trB : M.TransitiveSet B)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A a B b j) (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (constructible : ∀ x, M.mem x A → L_d x)
    (covers : ∀ s, L_d s → M.MemberSubset s γ → M.mem s A)
    (source : Source_d A γ P) (trace : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j γ γ U) (ultra : Rel_ultra_d γ P U)
    (fits : ∀ i H, J_d i H → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i ν → M.MemberSubset H A)
    (stage : J_d height V) (γV : M.mem γ V) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R)
    (inside : M.MemberSubset G V) (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ V U R d G q C T) :
    Wf_rel_d C T := by
  have trV := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.2
  have closed := jh_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1 stage.2
  have sourceFun f (hf : M.mem f G) : Sfun_d V γ f := by
    obtain ⟨D, range⟩ := rd_fun_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) .range f f f
    have fV := inside f hf
    exact ⟨fV, D, closed .range f f f fV fV fV D range,
      (power.map.functions f hf).retarget_l (fun a b ab => (range b).mpr ⟨a, ab⟩)⟩
  apply wf_of_no_desc_l (ZFC.models_zf_l ZC) (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC hw)
  intro e fe desc
  obtain_dep ⟨Aseq, ha, reps⟩ := rp_representatives_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC power.map (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fe)
  obtainₛ L, range := ⟪ranₛ(Aseq)⟫
  have fnL : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Aseq ω L := ⟨ha.1, ha.2.1, fun i hi => by
    obtain ⟨f, _, iF⟩ := ha.2.2 i hi
    exact ⟨f, (range f).mpr ⟨i, iF⟩, iF⟩⟩
  obtain ⟨p, hp⟩ := ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC fnL (fun f hf => by
    obtain ⟨i, iF⟩ := (range f).mp hf
    exact ⟨i, ha.input_mem_of_pairMember iF, iF⟩)
  obtain ⟨n, hn⟩ := inf.2
  have smallL := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hp hn
  obtainₛ J, addγ := ⟪γ ∪ {γ}⟫
  obtainₛ S, hSeeds := ⟪J ∪ L⟫
  have seedV : M.MemberSubset S V := by
    intro x hx
    rcases (hSeeds x).mp hx with hJ | hL
    · exact ((addγ x).mp hJ).elim (trV γ γV x) (fun eq => eq ▸ γV)
    · obtain ⟨i, ix⟩ := (range x).mp hL
      exact inside x (ha.output_mem_of_pairMember ix)
  obtain_dep ⟨X, β, H, F, u, cH, RH, cV, RV, seeds, bound, hH, iso, hSrc, hTgt, hMap, rows, fixed⟩ :=
    sharp_devlin_small_condensation_bound_l ZC hw inf stage ⟨γ, γV⟩ seedV
      (ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf (ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw inf small addγ) smallL hSeeds)
  have trH := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hH.2
  have oldInside := fits β H hH bound
  have belowIn : M.MemberSubset γ X := fun v hv =>
    seeds v ((hSeeds v).mpr (.inl ((addγ v).mpr (.inl hv))))
  have γX := seeds γ ((hSeeds γ).mpr (.inl ((addγ γ).mpr (.inr rfl))))
  have γu : Rd_entry_d γ γ u := (rows γ γ).mpr (fixed γ og.transitive belowIn γ γX (fun _ h => h))
  have fixPoint v (hv : M.mem v γ) : Rd_entry_d v v u :=
    (rows v v).mpr (fixed γ og.transitive belowIn v (belowIn v hv) (og.transitive v hv))
  have collapseFun {f f₀ : M.Domain} (hf : M.mem f G) (edge : Rd_entry_d f f₀ F) :
      Sfun_d H γ f₀ ∧ Sfun_d A γ f₀ := by
    have localized := devlin_source_function_pull_l ZC hw trH trV hSrc hTgt hMap γu
      ((rows f f₀).mpr edge) (sourceFun f hf)
    obtain_dep ⟨fH, D, hD, fn⟩ := localized
    exact ⟨⟨fH, D, hD, fn⟩, ⟨oldInside f₀ fH, D, oldInside D hD, fn⟩⟩
  let η : Env M 4 := ⟨Fin.cases Aseq (Fin.cases F (Fin.cases j (fun _ => γ))), fun _ => γ⟩
  let ψ : BinarySchema 4 := ⟨closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 5)) (.existsE (.conj
        (rd_entry0_m (.bound 1) .newest (.bound 7)) (rd_entry0_m (.bound 8) (.bound 3) .newest))))))⟩
  have read i x : ψ.denote η i x ↔ ∃ f f₀, Rd_entry_d i f Aseq ∧ Rd_entry_d f f₀ F ∧ Ee_value_d j γ f₀ x := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l (ZFC.models_zf_l ZC).1] <;> rfl
  obtain_dep ⟨t, ft, values⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC ψ η (X := ω) (Y := B) (by
    intro i hi
    obtain ⟨f, fG, ifa⟩ := ha.2.2 i hi
    have fX := seeds f ((hSeeds f).mpr (.inr ((range f).mpr ⟨i, ifa⟩)))
    obtain ⟨f₀, _, ff₀⟩ := iso.function.2.1 f fX
    obtain_dep ⟨x, xB, ev, _⟩ := ed_evaluation_l (ZFC.models_zf_l ZC) hw emb
      trA trB row seed (collapseFun fG ff₀).2
    exact ⟨x, xB, (read i x).mpr ⟨f, f₀, ifa, ff₀, ev⟩⟩)
  obtain_dep ⟨N, wf, memN⟩ := wf_membership_l (ZFC.models_zf_l ZC) B
  apply wf_no_desc_l (ZFC.models_zf_l ZC) hw wf (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ft)
  intro i l x y il ix ly
  have hi := ft.input_mem_of_pairMember ix
  have hl := ft.input_mem_of_pairMember ly
  obtain ⟨f, f₀, ifa, ff₀, evf⟩ := (read i x).mp (values i x ix)
  obtain ⟨g, g₀, lga, gg₀, evg⟩ := (read l y).mp (values l y ly)
  have fG := ha.output_mem_of_pairMember ifa
  have gG := ha.output_mem_of_pairMember lga
  obtain ⟨Dx, _, fDx⟩ := power.map.projection.2.2 f fG
  obtain ⟨Dy, _, gDy⟩ := power.map.projection.2.2 g gG
  obtain_dep ⟨W, large, comparison⟩ := (power.relation g f Dy Dx gDy fDx).mp
    (desc i l Dx Dy il (reps i hi f Dx ifa fDx) (reps l hl g Dy lga gDy))
  have localF := collapseFun fG ff₀
  have localG := collapseFun gG gg₀
  have low : M.mem y x := sharp_devlin_source_seed_mem_l (ZFC.models_zf_l ZC) hw trA trB emb row seed
    constructible covers source trace ultra localG.2 localF.2 evg evf large (by
    intro v hv
    have vγ := ultra.base.bounds W large v hv
    obtain ⟨s, sH, vs⟩ := (localG.1.function_l trH).2.1 v vγ
    obtain ⟨r, rH, vr⟩ := (localF.1.function_l trH).2.1 v vγ
    obtain ⟨s', _, su⟩ := hMap.1.1.2.2 s sH
    obtain ⟨r', _, ru⟩ := hMap.1.1.2.2 r rH
    have vsg := (Smap_d.entry_l (ZFC.models_zf_l ZC) hw trH trV hSrc hTgt hMap (fixPoint v vγ) su ((rows g g₀).mpr gg₀)).mp vs
    have vrf := (Smap_d.entry_l (ZFC.models_zf_l ZC) hw trH trV hSrc hTgt hMap (fixPoint v vγ) ru ((rows f f₀).mpr ff₀)).mp vr
    obtain ⟨s₁, _, r₁, _, vsg₁, vrf₁, sr₁⟩ := comparison v hv
    have es := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (power.map.functions g gG)).1.2 v s₁ s' vsg₁ vsg
    have er := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (power.map.functions f fG)).1.2 v r₁ r' vrf₁ vrf
    have sr' := ((src.2 s₁ r₁).mp sr₁).2.2
    exact ⟨s, r, vs, vr, (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw hSrc hTgt hMap su ru).mpr (es ▸ er ▸ sr')⟩)
  exact (memN y x).mpr ⟨ft.output_mem_of_pairMember ly, ft.output_mem_of_pairMember ix, low⟩

/-- V.4.6 对由原相对超滤形成的实际函数商成立。代表族中的图属于原
    Jensen 层，函数性直接读取同一商的输入证明。 -/
theoremₛ sharp_devlin_stage_ultrapower_wf_l
    {ω ν α A B j γ γ' P U height V c R G d q C T : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (measure : DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U)
    (stage : J_d height V) (γV : M.mem γ V) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R)
    (inside : M.MemberSubset G V) (power : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ V U R d G q C T) :
    Wf_rel_d C T := by
  obtain ⟨a, b, emb⟩ := measure.embedding
  have trA := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) measure.source.2
  have fits (i H : M.Domain) (hH : J_d i H) (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i ν) :
      M.MemberSubset H A :=
    trA H (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (sharp_devlin_ordinal_below_l (ZFC.models_zf_l ZC) measure.source.1 hH.1 thin bound)
      hH.2 measure.source.2)
  exact sharp_devlin_source_ultrapower_wf_l ZC hw inf og small trA measure.targetTransitive
    emb measure.criticalRow measure.seed (fun x hx => ⟨α, A, measure.source, hx⟩)
    measure.covers measure.power measure.trace measure.ultra fits stage γV src inside power

/-- 从整个 Jensen 层的合法代表构造 V.4.6 的实际内部良基商。 -/
theoremₛ sharp_devlin_stage_ultrapower_l
    {ω ν α A B cA RA cB RB j γ γ' height V : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ν)
    (og : M.IsOrdinal γ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ν)
    (source : J_d α A) (thin : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α ν)
    (trB : M.TransitiveSet B) (srcA : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cA A RA) (srcB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) cB B RB)
    (elem : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω cA cB A B j)
    (row : Rd_entry_d γ γ' j) (seed : M.mem γ γ')
    (stage : J_d height V) (γV : M.mem γ V) :
    ∃ P U c R G d q C T, DevlinStageMeasure_d (ZFC.models_zf_l ZC) ω α A B j γ γ' P U ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R ∧
      (∀ f, M.mem f G ↔ M.mem f V ∧ Fn0_d γ V f) ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ V U R d G q C T ∧ Wf_rel_d C T := by
  obtainₛ empty, hEmpty := ⟪∅[M]⟫
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A empty B empty j :=
    ⟨cA, RA, cB, RB, srcA.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hEmpty, srcB.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hEmpty, elem⟩
  obtain_dep ⟨P, U, measure⟩ := sharp_devlin_stage_measure_l ZC hw inf source thin og small trB emb row seed
  obtain_dep ⟨c, R, hm, spec⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨γ, γV⟩
  have src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c V R := ⟨hm, spec⟩
  obtain_dep ⟨f, fV, fn⟩ := FilterZF.source_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (jh_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1 stage.2) γV
  obtain_dep ⟨G, d, q, C, T, family, power⟩ := rp_family_model_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) measure.ultra.base fV fn R
  exact ⟨P, U, c, R, G, d, q, C, T, measure, src, family, power,
    sharp_devlin_stage_ultrapower_wf_l ZC hw inf og small thin measure stage γV src
      (fun g hg => ((family g).mp hg).1) power⟩

end YesMetaZFC.SetTheory.InnerModel
