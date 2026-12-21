import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.BlueprintRowImage
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.TermPrefixCardinality
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model

/-! # 由同一构造内项图取得极限坐标的内部基数界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ sharp_l_val_inj_l (hZF : M.Models ZF) :
    Function.Injective (Subtype.val : (l_model_l (ZF.models_kpi_l hZF)).Domain → M.Domain) :=
  fun _ _ h => Subtype.ext h

/-- 构造模型包含其每个集合的全部实际成员。 -/
theoremₛ sharp_l_val_full_l (a : ((l_model_l (ZF.models_kpi_l Z))).Domain) (x : M.Domain) :
    M.mem x a.val ↔ ∃ b : ((l_model_l (ZF.models_kpi_l Z))).Domain, ((l_model_l (ZF.models_kpi_l Z))).mem b a ∧ b.val = x :=
  ⟨fun hx => ⟨⟨x, l_transitive_l (ZF.models_kpi_l Z) a.property hx⟩, hx, rfl⟩,
    fun ⟨_, hx, eq⟩ => eq ▸ hx⟩

/-- 构造内的原项图与其背景像读取同一条边。 -/
theoremₛ sharp_l_entry_iff_l (i x f : ((l_model_l (ZF.models_kpi_l Z))).Domain) :
    Rd_entry_d i x f ↔ Rd_entry_d i.val x.val f.val := by
  have entry := image_entry_iff_l (M := (l_model_l (ZF.models_kpi_l Z))) (N := M) (Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)
    (sharp_l_val_inj_l Z) (sharp_l_val_full_l Z) (KP.exists_pair (ZF.modelsKP (l_model_zf_l Z))) Z.1 i x f
  exact entry

private theoremₛ sharp_l_prefix_alphabet_bound_l {w β B A o p ν : ((l_model_l (ZF.models_kpi_l Z))).Domain}
    (hw : ((l_model_l (ZF.models_kpi_l Z))).IsOmega w) (inf : ((l_model_l (ZF.models_kpi_l Z))).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w ν)
    (alphabet : Ep_alphabet_d β B A o p)
    (base : ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) B ν) (index : ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) β ν) :
    ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) A ν := by
  obtain_dep ⟨S, left⟩ := ZF.exists_cartesianRow (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) o B
  obtain_dep ⟨T, right⟩ := ZF.exists_cartesianRow (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) p β
  obtain_dep ⟨i, hi⟩ := (ZF.equinumerous_cartesianRow (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) left).symm (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  obtain_dep ⟨j, hj⟩ := (ZF.equinumerous_cartesianRow (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) right).symm (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  obtain ⟨f, hf⟩ := base
  obtain ⟨g, hg⟩ := index
  exact ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw inf
    (ZF.exists_compositionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) hi.1 hf)
    (ZF.exists_compositionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) hj.1 hg)
    (fun x => (alphabet.read x).trans (or_congr (left x).symm (right x).symm))

/-- 截口下每个实际成员都有原项的较早支撑。由构造模型制造前缀词空间，
    再限制原内部图给出到该截口的满射。 -/
theoremₛ Bl_model_m.constructible_prefix_size_l
    {w α β a ν B B₀ o p T F U g : ((l_model_l (ZF.models_kpi_l Z))).Domain}
    {c X C S D K₀ Δ A W B' T' : M.Domain}
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) w.val B' α.val T' Δ))
    {nu : Nonempty {x // M.mem x U.val}}
    (j : qM.model.Domain → (rt_model_l U.val nu).Domain)
    (sameB : B.val = B') (sameT : T.val = T')
    (hw : ((l_model_l (ZF.models_kpi_l Z))).IsOmega w) (ord : M.IsOrdinal α.val)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) w.val c X B' C S T' D K₀)
    (empty : ∀ x, ¬ M.mem x B')
    (base : ∀ x, M.mem x B₀.val ↔ M.mem x B' ∨ x = B')
    (alphabet : Ep_alphabet_d α.val B₀.val A o.val p.val)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w.val A W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F.val T' W)
    (values : Fn0_d F U g)
    (read : ∀ t l s r, M.mem t F.val → KPair_d M t l s → Bl_code_d Z o.val p.val l s r →
      Rd_entry_d t (j (qM.term r)).val g.val)
    (capture : ∀ x, M.mem x a.val → ∃ s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) w.val B' α.val T',
      Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) β.val s ∧ (j (qM.term s)).val = x)
    (inf : ((l_model_l (ZF.models_kpi_l Z))).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w ν) (index : ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) β ν) :
    ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) a ν := by
  subst B' T'
  have hZF : ((l_model_l (ZF.models_kpi_l Z))).Models ZF := (l_model_zf_l Z)
  have injective := sharp_l_val_inj_l Z
  have full := sharp_l_val_full_l Z
  have omegaOuter := image_omega_kp_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full (l_model_zf_l Z) (ZF.modelsKP Z) hw
  have entry := sharp_l_entry_iff_l Z
  obtain_dep ⟨Aβ, alphabetβ⟩ := bl_alphabet_l (l_model_zf_l Z) β B₀ o p
    (fun eq => alphabet.distinct (congrArg Subtype.val eq))
  obtain_dep ⟨Wβ, wordsβ⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw Aβ
  obtain_dep ⟨Codes, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw
  obtainₛ Labels, labels := ⟪Codes × w⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  obtainₛ Fβ, product := ⟪T × Wβ⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  have alphabetOuter := bl_row_alphabet_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full alphabetβ
  have wordsOuter := image_fseq_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full hw omegaOuter wordsβ
  have codesOuter := Internal.image_scode_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full (l_model_zf_l Z) Z hw omegaOuter codes
  have labelsOuter := image_product_l (hEM := (l_model_zf_l Z).1) (hPM := KP.exists_pair (ZF.modelsKP (l_model_zf_l Z)))
    (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full labels
  have productOuter := image_product_l (hEM := (l_model_zf_l Z).1) (hPM := KP.exists_pair (ZF.modelsKP (l_model_zf_l Z)))
    (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) injective full product
  have emptyBound : ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) B ν :=
    ZF.exists_inclusionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (fun x hx => (empty x.val hx).elim)
  have base₀ (x : ((l_model_l (ZF.models_kpi_l Z))).Domain) : ((l_model_l (ZF.models_kpi_l Z))).mem x B₀ ↔ ((l_model_l (ZF.models_kpi_l Z))).mem x B ∨ x = B :=
    (base x.val).trans (or_congr Iff.rfl ⟨fun h => injective h, congrArg ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain))⟩)
  have baseBound := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw inf emptyBound base₀
  have alphabetBound := sharp_l_prefix_alphabet_bound_l Z hw inf alphabetβ baseBound index
  have labelSize := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw inf
    (by
      obtain ⟨i, hi⟩ := scode_countable_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw codes
      obtain ⟨j, hj⟩ := inf.2
      exact ZF.exists_compositionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) hi hj) inf.2 labels
  have sameLabels : T = Labels := injective (Z.1.eq_of_same_members T.val Labels.val fun x =>
    (weak.labels x).trans ((exists_congr fun v => and_congr ((weak.codes v).trans (codesOuter v).symm)
      Iff.rfl).trans (labelsOuter x).symm))
  have labelBound : ((l_model_l (ZF.models_kpi_l Z))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) T ν := sameLabels.symm ▸ labelSize
  have termBound := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw inf labelBound
    (ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw inf alphabetBound wordsβ) product
  obtainₛ h, identity := ⟪idₛ(β.val)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have idFn := identity.1.1
  have hit (x : ((l_model_l (ZF.models_kpi_l Z))).Domain) (hx : ((l_model_l (ZF.models_kpi_l Z))).mem x a) :
      ∃ t : ((l_model_l (ZF.models_kpi_l Z))).Domain, ((l_model_l (ZF.models_kpi_l Z))).mem t Fβ ∧ Rd_entry_d t x g := by
    obtain_dep ⟨s, supported, sx⟩ := capture x.val hx
    obtain_dep ⟨t, l, w₀, ht, pair, code⟩ := bl_code_l Z omegaOuter ord weak alphabet
      ((base B.val).mpr (Or.inr rfl)) (fun b hb => (base b).mpr (Or.inl hb)) words terms s
    obtain_dep ⟨l', hl, w', w'W, pair'⟩ := (terms t).mp ht
    have same := kpair_injective_l M pair' pair
    have lT : M.mem l T.val := same.1 ▸ hl
    have wW : M.mem w₀ W := same.2 ▸ w'W
    have covers := (code.covers_l Z alphabet.distinct).mpr (fun i hi =>
      (idFn.2.2 i.val (supported i hi)).imp fun y hy => hy.2)
    obtain_dep ⟨m, mw, word⟩ := (words w₀).mp wW
    have short : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w₀ m Aβ.val := by
      refine ⟨word.1, word.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨y, yA, iy⟩ := word.2.2 i hi
      refine ⟨y, (alphabetOuter.read y).mpr ?_, iy⟩
      rcases (alphabet.read y).mp yA with fixed | ⟨k, _, tag⟩
      · exact Or.inl fixed
      · obtain_dep ⟨z, kz⟩ := covers k ⟨i, y, iy, tag⟩
        exact Or.inr ⟨k, idFn.input_mem_of_pairMember kz, tag⟩
    have htβ : M.mem t Fβ.val :=
      (productOuter t).mpr ⟨l, lT, w₀, (wordsOuter w₀).mpr ⟨m, mw, short⟩, pair⟩
    obtain ⟨t₀, _, sameRow⟩ := (full F t).mp ht
    have t₀Fβ : M.mem t₀.val Fβ.val := sameRow.symm ▸ htβ
    have tx : Rd_entry_d t x.val g.val := sx ▸ read t l w₀ s ht pair code
    exact ⟨t₀, t₀Fβ, (entry t₀ x g).mpr (sameRow.symm ▸ tx)⟩
  obtainₛ V, rows := ⟪t ∈ Fβ | ∃ x ∈ a, Rd_entry_d(t, x, g)⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  obtainₛ f, fn, edges := ⟪t ∈ V ↦ x ∈ a | x ∈ a ∧ Rd_entry_d(t, x, g)⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  case unique =>
    intro t _ x y hx hy
    exact (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) values).1.2 t x y hx.2 hy.2
  have onto : ((l_model_l (ZF.models_kpi_l Z))).IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) f V a := by
    intro x hx
    obtain_dep ⟨t, ht, tx⟩ := hit x hx
    have tV := (rows t).mpr ⟨ht, x, hx, tx⟩
    exact ⟨t, tV, (edges t x).mpr ⟨tV, hx, tx⟩⟩
  obtain ⟨u, hu⟩ := ZF.exists_inclusionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (fun t ht => ((rows t).mp ht).1)
  obtain ⟨b, hb⟩ := termBound
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) inf.1.1
    (ZF.exists_compositionInjection (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) hu hb) fn onto

end YesMetaZFC.SetTheory.InnerModel
