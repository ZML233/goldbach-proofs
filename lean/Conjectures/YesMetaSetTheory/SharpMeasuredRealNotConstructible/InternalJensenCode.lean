import YesMetaZFC.Model.SetTheory.EM.BlueprintImage
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenEnumeration
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaQuery

/-! # 同一坍塌层和生成元在 L 内的真值与原实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The same actual generators interpret the same code in (l_model_l (ZF.models_kpi_l Z)). The finite
programs, numeric codes and assignments are transported through the inclusion. -/
theoremₛ sharp_l_generator_code_l {w α U B E H d : ((l_model_l (ZF.models_kpi_l Z))).Domain} {c R : M.Domain}
    (hw : ((l_model_l (ZF.models_kpi_l Z))).IsOmega w) (cover : ((l_model_l (ZF.models_kpi_l Z))).MemberSubset w α)
    (enum : ((l_model_l (ZF.models_kpi_l Z))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α H) (range : ((l_model_l (ZF.models_kpi_l Z))).IsRangeOf (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) H E)
    (inc : ((l_model_l (ZF.models_kpi_l Z))).IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α)
    (sub : ((l_model_l (ZF.models_kpi_l Z))).MemberSubset H U) (point : ((l_model_l (ZF.models_kpi_l Z))).mem B U) (empty : ∀ x, ¬ M.mem x B.val)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c U.val R) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) w.val c U.val B.val B.val H.val)
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) w.val U.val R H.val d.val) :
    ∃ c₀ R₀ : ((l_model_l (ZF.models_kpi_l Z))).Domain, Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) c₀ U R₀ ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w c₀ U B B H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w U R₀ H d := by
  have inj := sharp_l_val_inj_l Z
  have full := sharp_l_val_full_l Z
  have hw' := image_omega_kp_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z) (ZF.modelsKP Z) hw
  have emptyBase : ((l_model_l (ZF.models_kpi_l Z))).MemberSubset B U := fun x hx => (empty x.val hx).elim
  have outerSub : M.MemberSubset H.val U.val := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (full H x).mp hx
    exact sub y hy
  have ordH (a : ((l_model_l (ZF.models_kpi_l Z))).Domain) (ha : ((l_model_l (ZF.models_kpi_l Z))).mem a H) : ((l_model_l (ZF.models_kpi_l Z))).IsOrdinal a := by
    obtain ⟨i, ia⟩ := (range a).mp ha
    exact inc.1.2 i (enum.input_mem_of_pairMember ia) a ia
  have incImage {n s : ((l_model_l (ZF.models_kpi_l Z))).Domain} (hn : ((l_model_l (ZF.models_kpi_l Z))).mem n w) (hs : Fn0_d n H s)
      (si : ((l_model_l (ZF.models_kpi_l Z))).IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) s n) :
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s.val n.val :=
    (bp_inc_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) hs) (hw.members_areOrdinals (ZF.modelsKP (l_model_zf_l Z)) n hn) ordH).mp si
  obtain_dep ⟨c₀, R₀, mdl, relations⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) ⟨B, point⟩
  have src₀ : Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) c₀ U R₀ := ⟨mdl, relations⟩
  obtain ⟨ec, eR⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (image_smem_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) src₀) src
  change c₀.val = c at ec
  change R₀.val = R at eR
  subst c R
  have ind₀ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w c₀ U B B H := by
    intro a l F r n m p s t ha hn hm params hs ht si ti
    have read {v : ((l_model_l (ZF.models_kpi_l Z))).Domain} (hv : Fn0_d n H v) :=
      image_mc_truth_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full hw hw' src₀.1 emptyBase point hn hm (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) params)
        (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) (hv.mono_target_l sub)) ha
    have moved := ind a.val l.val F.val r.val n.val m.val p.val s.val t.val
      (bl_row_sformula_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full hw hw' ha) hn hm
      ((sharp_l_fn0_iff_l Z _ _ _).mp params) ((sharp_l_fn0_iff_l Z _ _ _).mp hs)
      ((sharp_l_fn0_iff_l Z _ _ _).mp ht) (incImage hn hs si) (incImage hn ht ti)
    exact (read hs).trans (moved.trans (read ht).symm)
  refine ⟨c₀, R₀, src₀, ind₀, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    obtain_dep ⟨vw, a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩ := (code v.val).mp hv
    obtain ⟨n₀, hn₀, rfl⟩ := (full w n).mp hn
    obtain_dep ⟨l₀, F₀, prog, rfl, rfl⟩ := image_sfm_pull_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z) Z hw hw' ha.2.1
    obtain ⟨r₀, hr₀, rfl⟩ := (full l₀ r).mp ha.2.2
    obtain_dep ⟨a₀, pair₀⟩ := (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))).total F₀ r₀
    have ha₀ : Sformula_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w a₀ l₀ F₀ r₀ := ⟨pair₀, prog, hr₀⟩
    have innerPairImage : KPair_d M a₀.val F₀.val r₀.val :=
      image_kpair_l (M := (l_model_l (ZF.models_kpi_l Z))) (N := M) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full pair₀
    have outerPair : KPair_d M a F₀.val r₀.val := ha.1
    have eqA : a₀.val = a := kpair_unique_l M Z.1 innerPairImage outerPair
    subst a
    have bound₀ : Sbound_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) F₀ n₀ := by
      have imageCode (pair left right : ((l_model_l (ZF.models_kpi_l Z))).Domain) (h : ((kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))).Codes pair left right) :
          ((kp_pair_l (ZF.modelsKP Z))).Codes pair.val left.val right.val := by
        change KPair_d M pair.val left.val right.val
        exact image_kpair_l (M := (l_model_l (ZF.models_kpi_l Z))) (N := M) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full (show KPair_d (l_model_l (ZF.models_kpi_l Z)) pair left right from h)
      rintro j i k ⟨instruction, o, p, row, op, args⟩
      have operands : Scoord_d (kp_pair_l (ZF.modelsKP Z)) F₀.val j.val i.val k.val :=
        ⟨instruction.val, o.val, p.val, (sharp_l_entry_iff_l Z j instruction F₀).mp row,
          imageCode instruction o p op, imageCode p i k args⟩
      exact bound j.val i.val k.val operands
    obtain_dep ⟨q₀, num₀⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw ha₀
    have eqQ : q₀.val = q :=
      sc_num_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (sharp_query_sc_num_up_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full hw hw' num₀) num
    subst q
    obtain_dep ⟨v₀, bit₀⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z)
      (hw.members_areOrdinals (ZF.modelsKP (l_model_zf_l Z)) q₀ (sc_num_natural_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z) hw num₀))
      (hw.members_areOrdinals (ZF.modelsKP (l_model_zf_l Z)) n₀ hn₀)
    have eqV : v₀ = v := inj (oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (oc_pair_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full bit₀) pair)
    subst v₀
    refine ⟨vw, a₀, n₀, l₀, F₀, r₀, q₀, hn₀, num₀, bit₀, ha₀, bound₀, ?_⟩
    intro s hs si
    exact (bl_row_finite_query_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (R := R₀) hw hw' ha₀ hn₀ bound₀
      (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) (hs.mono_target_l sub))).mpr
        (all s.val ((sharp_l_fn0_iff_l Z _ _ _).mp hs) (incImage hn₀ hs si))
  · rintro ⟨_, a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
    obtain_dep ⟨W, s, _, inside, _, bij, si⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) (l_model_zf_l Z)
      (hw.members_areOrdinals (ZF.modelsKP (l_model_zf_l Z)) n hn) (fun i hi => cover i (hw.transitive (ZF.modelsKP (l_model_zf_l Z)) n hn i hi)) enum inc
    have hs := (fn0_of_function_l (ZF.modelsKP (l_model_zf_l Z)) bij.1.1).mono_target_l inside
    have ha' := bl_row_sformula_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full hw hw' ha
    have bound' := image_sbound_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z) Z hw' ha.2.1 hn bound
    have num' := sharp_query_sc_num_up_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full hw hw' num
    have pair' := oc_pair_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full pair
    have hit := (bl_row_finite_query_image_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (R := R₀) hw hw' ha hn bound
      (fn0_function_l (ZF.modelsKP (l_model_zf_l Z)) (hs.mono_target_l sub))).mp (all s hs si)
    exact (code.read_tuple_l Z hw' src.1 outerSub point ind ha' hn bound' num' pair'
      ((sharp_l_fn0_iff_l Z _ _ _).mp hs) (incImage hn hs si)).mpr hit

end YesMetaZFC.SetTheory.InnerModel
