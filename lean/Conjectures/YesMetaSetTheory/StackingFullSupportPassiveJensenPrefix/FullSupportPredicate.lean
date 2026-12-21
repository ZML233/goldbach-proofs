import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportEvaluation
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicatePrincipal

/-! # 全长坍塌因子上的扩张子谓词

源代表的值域截迹随原栈限制图搬到目标。它的指标逆像在同一
支撑种子上命中，当且仅当实际求值属于目标扩张子序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 当栈像所带的序列也是背景嵌入的像时，原限制图搬运每个实际谓词截迹。 -/
theoremₛ stacking_restriction_predicate_cuts_l
    {ω X Y c d R S π : M.Domain}
    (ny : Nonempty {x // M.mem x Y}) (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    {j E E' : (rt_model_l Y ny).Domain}
    (subset : ∀ x y, Rd_entry_d x y j → Rd_entry_d x.val y.val π)
    (sequence : Rd_entry_d E.val E'.val π)
    {U V P Q : (rt_model_l Y ny).Domain}
    (uv : Rd_entry_d U V j) (pq : Rd_entry_d P Q j) (cut : Ra_cut_d E U P) :
    Ra_cut_d E' V Q := by
  let N := rt_model_l Y ny
  let φ := ra_cut_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (A C D : N.Domain) : Env N 3 :=
    ⟨Fin.cases A (Fin.cases C (fun _ => D)), fun _ => A⟩
  have read (A C D : N.Domain) : Formula.satisfies (ρ A C D) φ ↔ Ra_cut_d A C D :=
    readₛ ra_cut_sat_l _ _ _ _
  have dp : φ.IsDelta0 := ra_cut_delta_l ..
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY src dst map φ
    (ra_cut_m_freeClosed _ _ _ rfl rfl rfl) dp
    (image_env_l Subtype.val (ρ E U P)) (image_env_l Subtype.val (ρ E' V Q))
    (Fin.cases sequence (Fin.cases (subset U V uv) (fun _ => subset P Q pq)))
  exact (read E' V Q).mp ((rt_model_delta_l trY ny dp (ρ E' V Q)).mpr
    (transport.mp ((rt_model_delta_l trY ny dp (ρ E U P)).mp ((read E U P).mpr cut))))

private theoremₛ stacking_full_predicate_seed_l {κ lam A B j a E E' G f g ξ y : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (cutImage : ∀ ⦃U V P Q⦄, Rd_entry_d U V j → Rd_entry_d P Q j →
      Ra_cut_d E U P → Ra_cut_d E' V Q)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (fG : M.mem f G) (fg : Rd_entry_d f g j) (ξlam : M.mem ξ lam)
    (gy : Rd_entry_d ξ y g) :
    Dj_ext_pred_hit_d j E f ξ ↔ M.mem y E' := by
  have frame := map.frame_l Z oa lev
  have closedLayer := ja_value_closed_l (ZF.models_kpi_l Z) oa lev
  obtain ⟨fFn, fA⟩ := (pool.read f).mp fG
  obtain_dep ⟨L, lA, ran⟩ := closedLayer.1.exists_l (ZF.modelsKP Z) .range fA fA fA
  obtain_dep ⟨L', _, ll'⟩ := map.inject.1.2.2 L lA
  let rangeFormula := rd_graph_m .range (.newest : Term 2) .newest .newest (.bound 1)
  let rangeEnv (r s : M.Domain) : Env M 2 := ⟨Fin.cases r (fun _ => s), fun _ => r⟩
  have readRange r s : Formula.satisfies (rangeEnv r s) rangeFormula ↔ Rd_fun_d .range r r r s :=
    rd_graph_sat_l (ZF.modelsKP Z) ..
  have moveRange := frame.delta (p := rangeFormula) (rd_graph_delta_l ..)
    (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (rangeEnv f L) (rangeEnv g L')
    (Fin.cases fg (fun _ => ll'))
  have ran' := (readRange g L').mp (moveRange.mp ((readRange f L).mpr ran))
  obtain_dep ⟨P, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E L
  obtain_dep ⟨Q, _, pq⟩ := map.inject.1.2.2 P (closedLayer.2 L lA P cut)
  have cut' := cutImage ll' pq cut
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ (r h : M.Domain) : Env M 2 := ⟨Fin.cases r (fun _ => h), fun _ => r⟩
  have read r h i : φ.denote (ρ r h) i ↔ ∃ v, M.mem v r ∧ Rd_entry_d i v h := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨U, V, uv, laws, laws'⟩ :=
    frame.separate_l Z map.move φ (ρ P f) (ρ Q g) (Fin.cases pq (fun _ => fg))
  have source i : M.mem i U ↔ M.mem i κ ∧ Dj_ext_pred_value_d E f i :=
    (laws i).trans (and_congr_right fun _ => (read P f i).trans
      ⟨fun ⟨v, vP, iv⟩ => ⟨v, ((ra_cut_iff_l.mp cut v).mp vP).2, iv⟩,
       fun ⟨v, vE, iv⟩ => ⟨v, (ra_cut_iff_l.mp cut v).mpr ⟨(ran v).mpr ⟨i, iv⟩, vE⟩, iv⟩⟩)
  have target : M.mem ξ V ↔ M.mem y E' := by
    refine (laws' ξ).trans ((and_iff_right ξlam).trans ((read Q g ξ).trans ⟨?_, ?_⟩))
    · rintro ⟨v, vQ, iv⟩
      have gFn := map.function_image_l Z fg fFn
      have eq := (fn0_function_l (ZF.modelsKP Z) gFn).1.2 ξ v y iv gy
      exact eq ▸ ((ra_cut_iff_l.mp cut' v).mp vQ).2
    · intro yE'
      exact ⟨y, (ra_cut_iff_l.mp cut' y).mpr ⟨(ran' y).mpr ⟨ξ, gy⟩, yE'⟩, gy⟩
  refine ⟨?_, fun marked => ⟨U, V, uv, target.mpr marked, fun i iu => ((source i).mp iu).2⟩⟩
  intro hit
  obtain_dep ⟨T, T', tt', ξT', all⟩ := frame.inter_l Z (frame.principal_l Z ξlam) hit
  have sub : M.MemberSubset T U := fun i it => (source i).mpr (all i it)
  let p := Formula.subset (.newest : Term 2) (.bound 1)
  have moveSubset := frame.delta (p := p) (.atom ..)
    ((Formula.subset_freeClosed_iff ..).mpr ⟨rfl, rfl⟩)
    (ρ T U) (ρ T' V) (Fin.cases tt' (fun _ => uv))
  have sub' : M.MemberSubset T' V := (Formula.satisfies_subset_iff ..).mp
    (moveSubset.mp ((Formula.satisfies_subset_iff ..).mpr sub))
  exact target.mp (sub' ξ ξT')

/-- 诱导谓词在同一坍塌上存在，沿实际求值因子与原栈像逐点一致。
原栈内每个谓词截迹的常值像也给出这一诱导谓词的实际截迹。 -/
theoremₛ stacking_full_support_predicate_factor_l
    {κ lam A B j a E E' G D V T F p h : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (cutImage : ∀ ⦃U V P Q⦄, Rd_entry_d U V j → Rd_entry_d P Q j →
      Ra_cut_d E U P → Ra_cut_d E' V Q)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F)
    (main : Dj_principal_d κ lam A G T F p)
    (factor : ∀ x y, Rd_entry_d x y h ↔ ∃ t, M.mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t y V)
    (eval : ∀ t y, Rd_entry_d t y V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧
      KPair_d M t f ξ ∧ ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ y g) :
    ∃ P, Dj_ext_predicate_d lam G T F j E P ∧
      (∀ x y, Rd_entry_d x y h → (M.mem x P ↔ M.mem y E')) ∧
      ∀ U V C Q, Rd_entry_d U V p → Rd_entry_d C Q p → Ra_cut_d E U C → Ra_cut_d P V Q := by
  have traces := ja_ext_pred_traces_l Z oa lev pool.index (fun f hf => ((pool.read f).mp hf).2)
  obtain_dep ⟨P, marked⟩ := dj_ext_predicate_exists_l Z lam G T F j E
  refine ⟨P, marked, ?_, fun _ _ _ _ uv cq cut => real.principal_predicate_cut_l Z main traces marked uv cq cut⟩
  intro x y xy
  obtain_dep ⟨t, _, tx, ty⟩ := (factor x y).mp xy
  obtain_dep ⟨f, fG, ξ, ξlam, tag, g, fg, gy⟩ := (eval t y).mp ty
  let s : Dj_term_m G lam := ⟨f, ξ, fG, ξlam⟩
  exact (real.predicate_read_l Z traces marked (a := s) ⟨t, tag, tx⟩).trans
    (stacking_full_predicate_seed_l Z map oa lev cutImage pool fG fg ξlam gy)

end YesMetaZFC.SetTheory.InnerModel.Stacking
