import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction

/-! # Stacking mice，Lemma 5.1 Claim 3 的遗传层限制

在 N 的 Hθ 中读取 γ 的 Hartogs 数及相应的 H，沿原初等图取得原像。
收缩后的原图保留 κ、扩张子各行和源壳的 ω 序列闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 后继基数所用的注入图全在大遗传层内。若一个序数能注入 γ，
    它自身也在该层内，故内部 Hartogs 公式覆盖外部的全部候选。 -/
private theoremₛ stacking_hartogs_in_hereditary_l
    {ω θ T} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP Z)) θ T) (nt : Nonempty {x // M.mem x T})
    (χ γ : (rt_model_l T nt).Domain) (γθ : M.mem γ.val θ) :
    Formula.satisfies (⟨Fin.cases χ (fun _ => γ),fun _ => γ⟩ : Env (rt_model_l T nt) 2)
      (hartogs_m kpair_convention_l (.bound 0) (.bound 1)) ↔ M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ.val γ.val := by
  let tr := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP Z)) Z hT
  let kp := ZF.modelsKP Z
  let L := rt_model_l T nt
  have inj (a : L.Domain) :
      (∃ f : L.Domain, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val a.val γ.val) ↔
        M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a.val γ.val := by
    refine ⟨fun ⟨f,hf⟩ => ⟨f.val,hf⟩,?_⟩
    rintro ⟨f,hf⟩
    obtainₛ B, prod := ⟪a.val × γ.val⟫ using (kp_pair_l (ZF.modelsKP Z))
    have bT := ZF.h_product_limit_l Z hw lim wθ hT a.property γ.property prod
    have fT := ZF.h_subsets_l (kp_pair_l (ZF.modelsKP Z)) Z lim hT bT f
      (fun p hp => (prod p).mpr ((fn0_of_function_l kp hf.1).1 p hp))
    exact ⟨⟨f,fT⟩,hf⟩
  simp only [hartogs_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_mem_iff,Formula.cardinalLessOrEqual,Formula.satisfies_exists_iff,
    rt_injection_formula_l tr nt Z.1 (KP.exists_pair kp),
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  change (L.IsOrdinal χ ∧ ∀ a : L.Domain, L.IsOrdinal a →
    (M.mem a.val χ.val ↔ ∃ f : L.Domain, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val a.val γ.val)) ↔ _
  constructor
  · rintro ⟨ord,read⟩
    refine ⟨(rt_ordinal_iff_l tr nt kp χ).mp ord,fun a oa => ⟨?_,?_⟩⟩
    · intro aχ
      let b : L.Domain := ⟨a,tr χ.val χ.property a aχ⟩
      exact (inj b).mp ((read b (rt_ordinal_l tr nt b oa)).mp aχ)
    · intro count
      have aT := (hT a).mpr (ZF.hmem_of_subset_l (kp_pair_l (ZF.modelsKP Z)) Z lim oa.transitive (fun _ h => h) γθ count)
      let b : L.Domain := ⟨a,aT⟩
      exact (read b (rt_ordinal_l tr nt b oa)).mpr ((inj b).mpr count)
  · intro actual
    exact ⟨rt_ordinal_l tr nt χ actual.1,fun a oa =>
      (actual.2 a.val ((rt_ordinal_iff_l tr nt kp a).mp oa)).trans (inj a).symm⟩

private noncomputable def stacking_hereditary_successor_body_m : Formula 1 3 :=
  .conj
    (hartogs_m kpair_convention_l (.bound 1) (.bound 2))
    (.conj (h_m (𝒞 := kpair_convention_l) (.bound 1) .newest)
      (Formula.isTransitive .newest))

/-- 在 N 中构造 γ 的 Hartogs 数与其遗传层。若 Vχ 有 θ 以下的基数界，
    分离出的 Hχ 连同指标都属于 Hθ。 -/
theoremₛ stacking_kunen_hereditary_target_l
    {θ T γ} (lim : M.IsLimitOrdinal θ) (hT : H_d (kp_pair_l (ZF.modelsKP Z)) θ T)
    (rankBound : ∀ χ, M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ γ →
      ∃ V μ, V_d (kp_pair_l (ZF.modelsKP Z)) χ V ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) V μ) :
    ∃ χ H, M.mem χ θ ∧ M.mem χ T ∧ M.mem H T ∧
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP Z)) χ H := by
  obtain_dep ⟨χ,hχ⟩ := ZF.exists_hartogsNumber Z (kp_pair_l (ZF.modelsKP Z)) γ
  obtain_dep ⟨V,μ,rank,μθ,size⟩ := rankBound χ hχ
  have card := hχ.isCardinal Z (kp_pair_l (ZF.modelsKP Z))
  have trV := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have ordV : M.MemberSubset χ V :=
    fun a ha => ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank ha
  have χT := (hT χ).mpr (ZF.hmem_of_subset_l (kp_pair_l (ZF.modelsKP Z)) Z lim trV ordV μθ size)
  obtain_dep ⟨ν,νθ,small⟩ := ZF.hmem_size_l (kp_pair_l (ZF.modelsKP Z)) Z ((hT χ).mp χT)
  have χθ : M.mem χ θ := by
    let kp := ZF.modelsKP Z
    rcases hχ.1.trichotomy Z.1 (lim.1.mem νθ) (KP.difference_exists_d kp)
      (KP.intersection_exists_d kp χ ν) with same | below | above
    · exact (Z.1.eq_of_same_members χ ν same).symm ▸ νθ
    · exact lim.1.transitive ν νθ χ below
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card above small).elim
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l (kp_pair_l (ZF.modelsKP Z)) Z card
  have sub : M.MemberSubset H V := by
    intro x hx
    obtain_dep ⟨U,ν,tc,νχ,bound⟩ := (hH x).mp hx
    exact ZF.rk_transitive_bound_l (kp_pair_l (ZF.modelsKP Z)) Z tc.1 card νχ bound rank x tc.2.1
  exact ⟨χ,H,χθ,χT,(hT H).mpr (ZF.hmem_of_subset_l (kp_pair_l (ZF.modelsKP Z)) Z lim trV sub μθ size),hχ,hH⟩

/-- 把目标的后继基数和原遗传层视为同一存在式的两个见证。
    源见证的实际像由目标中的 Hartogs 唯一性与遗传层唯一性识别。 -/
theoremₛ stacking_kunen_hereditary_preimage_l
    {ω θ P T k κ γ χ H p t R S}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP Z)) θ T) (trP : M.TransitiveSet P)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p t P T k)
    (edge : Rd_entry_d κ γ k) (γθ : M.mem γ θ) (χθ : M.mem χ θ)
    (χT : M.mem χ T) (HT : M.mem H T)
    (next : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ γ) (small : H_d (kp_pair_l (ZF.modelsKP Z)) χ H) :
    ∃ α A, M.TransitiveSet A ∧ Rd_entry_d α χ k ∧ Rd_entry_d A H k := by
  let u : {x // M.mem x T} := ⟨γ,map.1.1.output_mem_of_pairMember edge⟩
  let nt : Nonempty {x // M.mem x T} := ⟨u⟩
  let ρ : Env (rt_model_l T nt) 1 := ⟨fun _ => u,fun _ => u⟩
  let ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) 1 :=
    ⟨fun _ => ⟨κ,map.1.1.input_mem_of_pairMember edge⟩,
      fun _ => ⟨κ,map.1.1.input_mem_of_pairMember edge⟩⟩
  let ψ := stacking_hereditary_successor_body_m
  let φ : Formula 1 1 := .existsE (.existsE ψ)
  have closed : ψ.FreeClosed := ⟨hartogs_m_freeClosed _ _ _ rfl rfl,
    h_m_freeClosed _ _ rfl rfl,Formula.isTransitive_freeClosed _ rfl⟩
  have closedExists : φ.FreeClosed := closed
  let q : (rt_model_l T nt).Domain := ⟨χ,χT⟩
  let D : (rt_model_l T nt).Domain := ⟨H,HT⟩
  have target : Formula.satisfies ρ φ := by
    apply (Formula.satisfies_exists_iff _ _).mpr
    refine ⟨q,(Formula.satisfies_exists_iff _ _).mpr ⟨D,?_⟩⟩
    simp only [ψ,stacking_hereditary_successor_body_m,Formula.satisfies_conj_iff]
    refine ⟨?_,?_,?_⟩
    · exact (stacking_hartogs_in_hereditary_l Z hw lim wθ hT nt q u γθ).mpr next
    · exact (Pmax.mh_h_absolute_l Z hw lim wθ hT nt ((ρ.push q).push D)
        (.bound 1) .newest χθ).mpr small
    · exact (Formula.satisfies_isTransitive_iff _ _).mpr
        (fun a ha b hb => ZF.h_transitive_l (kp_pair_l (ZF.modelsKP Z)) Z small a.val ha b.val hb)
  have sourceExists := (smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 map φ closedExists ξ
    ⟨ρ.bound,ρ.free⟩ (fun _ => edge)).mpr ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) dst nt φ ρ).mp target)
  obtain_dep ⟨α,hα⟩ := (Formula.satisfies_exists_iff _ _).mp sourceExists
  obtain_dep ⟨A,body⟩ := (Formula.satisfies_exists_iff _ _).mp hα
  obtain_dep ⟨β,βT,αβ⟩ := map.1.1.2.2 α.val α.property
  obtain_dep ⟨B,bT,AB⟩ := map.1.1.2.2 A.val A.property
  let β₀ : (rt_model_l T nt).Domain := ⟨β,βT⟩
  let B₀ : (rt_model_l T nt).Domain := ⟨B,bT⟩
  let ζ := (ξ.push α).push A
  let η := (ρ.push β₀).push B₀
  have images : ∀ i, Rd_entry_d (ζ.bound i).val (η.bound i).val k :=
    Fin.cases AB (Fin.cases αβ (Fin.cases edge (fun i => i.elim0)))
  have image : Formula.satisfies η ψ :=
    (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) dst nt ψ η).mpr
      ((smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 map ψ closed ζ ⟨η.bound,η.free⟩ images).mp body)
  have facts := (Formula.satisfies_conj_iff _ _ _).mp image
  have βnext := (stacking_hartogs_in_hereditary_l Z hw lim wθ hT nt β₀ u γθ).mp facts.1
  have eqβ : β = χ := Z.1.eq_of_same_members β χ fun a => ⟨fun ha =>
    (next.2 a (βnext.1.mem ha)).mpr ((βnext.2 a (βnext.1.mem ha)).mp ha),fun ha =>
    (βnext.2 a (next.1.mem ha)).mpr ((next.2 a (next.1.mem ha)).mp ha)⟩
  have Bsmall := (Pmax.mh_h_absolute_l Z hw lim wθ hT nt η
    (.bound 1) .newest (show M.mem β θ from eqβ.symm ▸ χθ)).mp
      ((Formula.satisfies_conj_iff _ _ _).mp facts.2).1
  have eqB := h_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (eqβ ▸ Bsmall : H_d (kp_pair_l (ZF.modelsKP Z)) χ B) small
  have trA : M.TransitiveSet A.val := by
    have inner := ((Formula.satisfies_conj_iff _ _ _).mp
      ((Formula.satisfies_conj_iff _ _ _).mp body).2).2
    let ξA := (ξ.push α).push A
    exact (Formula.satisfies_isTransitive_iff _ _).mp
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) src trP (Formula.isTransitive_delta0 .newest) ξA).mp inner)
  exact ⟨α.val,A.val,trA,eqβ ▸ αβ,eqB ▸ AB⟩

variable (C : M.Models ZFC)

/-- 限制同一张图后，每一行恰好是原图中落在新目标层内的行。
    因此原栈的全部幂集行仍可用于派生扩张子，源壳仍包含内部的 ω 序列。 -/
theoremₛ stacking_kunen_restrict_to_hereditary_l
    {ω P T k κ γ χ H A p t R S}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wP : M.mem ω P)
    (trP : M.TransitiveSet P) (trT : M.TransitiveSet T) (trA : M.TransitiveSet A)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k)
    (AH : Rd_entry_d A H k) (κγ : Rd_entry_d κ γ k)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ) (wχ : M.mem ω χ) (γχ : M.mem γ χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ H)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P) :
    ∃ a b D E j, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a A D ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b H E ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω a b A H j ∧
      Rd_entry_d κ γ j ∧
      (∀ x y, Rd_entry_d x y j ↔ Rd_entry_d x y k ∧ M.mem y H) ∧
      (∀ x y, M.MemberSubset x κ → Rd_entry_d x y k → Rd_entry_d x y j) ∧
      ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω A → M.mem f A := by
  let kp := ZF.modelsKP (ZFC.models_zf_l C)
  have lim := reg.isLimitOrdinal
  have γH := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) lim hH γχ
  have κA := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst κγ AH).mpr γH
  obtain_dep ⟨a,D,asrc,amem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ⟨κ,κA⟩
  obtain_dep ⟨b,E,bdst,bmem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ⟨γ,γH⟩
  let left : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a A D := ⟨asrc,amem⟩
  let right : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) b H E := ⟨bdst,bmem⟩
  obtain_dep ⟨j,jmap,read⟩ := map.transitive_restrict_l (ZFC.models_zf_l C) wf hw trP trT src dst AH trA
    (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hH) left right
  have edges x y : Rd_entry_d x y j ↔ Rd_entry_d x y k ∧ M.mem y H := by
    exact (read x y).trans ⟨fun ⟨hx,xy⟩ =>
      ⟨xy,(map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst xy AH).mp hx⟩,
      fun ⟨xy,hy⟩ => ⟨(map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst xy AH).mpr hy,xy⟩⟩
  refine ⟨a,b,D,E,j,left,right,jmap,(edges κ γ).mpr ⟨κγ,γH⟩,edges,?_,?_⟩
  · intro x y sub xy
    have yγ := (map.subset_l (ZFC.models_zf_l C) hw trP trT src dst xy κγ).mp sub
    exact (edges x y).mpr ⟨xy,ZF.h_subsets_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) lim hH γH y yγ⟩
  · intro f fn
    have aP : M.MemberSubset A P := trP A (map.1.1.input_mem_of_pairMember AH)
    have fP := closed f (fn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) aP)
    obtain_dep ⟨g,_,fg⟩ := map.1.1.2.2 f fP
    have ww := map.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw trP trT src dst wP
    have gn := (map.function_l (ZFC.models_zf_l C) hw trP trT src dst ww AH fg).mp (fn0_of_function_l kp fn)
    have wH := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) lim hH wχ
    have gH := ZFC.h_function_l C hw reg wχ hH wH (fn0_function_l kp gn)
    exact (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst fg AH).mpr gH

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
