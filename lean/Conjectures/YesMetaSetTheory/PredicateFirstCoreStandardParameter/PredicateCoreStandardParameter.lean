import Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum.PredicateCoreProjectum
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreQueries
import Conjectures.YesMetaSetTheory.PredicateFirstCoreStandardParameter.PredicateCoreUniversality
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKey
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite

/-! # 第一核的标准参数

沿逆坍塌搬运任意核侧候选的内部见证。原层的 universality 把原层已有的投影
子集送回第一核，所以核侧缺失的见证在原层也缺失。比较见证所用参数的像，
再反射降序字典序，得到原标准参数的坍塌原像在第一核中仍然最小。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Ra_c1_d.image_candidate_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b d S q t : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (hd : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B D S)
    (universal : Ra_univ1_d (ZF.modelsKP Z) ω A C ρ p)
    (qt : Rd_entry_d q t j) (candidate : Ra_p1_candidate_d (ZF.modelsKP Z) ω d B ρ q) :
    Ra_p1_candidate_d (ZF.modelsKP Z) ω c C ρ t := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨qfin, qord, W, absent, w⟩ := candidate
  have transported := (h.one_parameter_subset_iff_l Z hw oa hC hs hp.1 hd qt).mp w
  have small : M.MemberSubset W ρ := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := w
    exact fun x hx => ((read x).mp hx).1
  have noC (wC : M.mem W C) :=
    absent ((h.universal_readback_l Z hw oa hC hs hp universal small).mpr wC)
  obtain_dep ⟨d', S', c', R', src, dst, f⟩ := h.embedding
  obtain ⟨ed, es⟩ := spred_unique_l I Z.1 src hd
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 dst hs
  subst d'
  subst S'
  subst c'
  subst R'
  have g := f.s0_l I
  have trB := ja_value_trans_l K h.level.2.1
  have trC := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K h.level.1 h.level.2.1).1
  have nt : M.MemberSubset ω B := fun x hx =>
    f.inject.1.input_mem_of_pairMember (h.fixed x (ja_pr1_omega_l Z hw oa hC hp.1 x hx))
  obtain ⟨fin, members⟩ := g.finite_image_l Z hw hd hs trB trC cl nt qt qfin
  refine ⟨fin, ?_, W, noC, transported⟩
  intro y yt
  obtain_dep ⟨x, xq, xy⟩ := (members y).mp yt
  exact (g.ordinal_l k hd hs trB trC xy).mp (qord x xq)

/-- 在可接受的谓词层上，第一投影相等。第一标准参数的坍塌原像是核的
    第一标准参数，继承 universality，并在这个参数上取得同一第一约化和谓词截面。 -/
theoremₛ Ra_c1_d.standard_parameter_of_acceptable_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b β V Q e S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β V Q e S)
    (universal : Ra_univ1_d (ZF.modelsKP Z) ω A C ρ p) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ u d T, Spred_d I d B D T ∧ Rd_entry_d u p j ∧
      Ra_p1_d k ω d B ρ u ∧ Ra_univ1_d k ω D B ρ u ∧ Ra_r1_d k ω D b d B ρ u β V Q e S ∧
      (∀ x, M.mem x V → Rd_entry_d x x j) ∧ ∃ P, Ra_cut_d A V P ∧ Ra_cut_d D V P := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨u, d, T, hd, up, proj, shared, fix, cuts⟩ :=
    h.projectum_eq_of_acceptable_l Z hw oa hC hs hp acc reduct
  obtain_dep ⟨u', d', T', W, hd', up', _, absent, _, candidate, _⟩ :=
    h.shared_omitted_subset_l Z hw oa hC hs hp
  obtain ⟨ed, et⟩ := spred_unique_l I Z.1 hd' hd
  subst d'
  subst T'
  have eu := h.range.1.2 u' u p up' up
  subst u'
  obtain_dep ⟨F, iso, back, _⟩ := h.collapse
  have trB := ja_value_trans_l K h.level.2.1
  have trC := ja_value_trans_l K hC
  obtain ⟨fin, ord, _⟩ :=
    iso.ordinal_parameter_l Z hw trB ((back p u).mp up) hp.2.1.1 hp.2.1.2.1
  refine ⟨u, d, T, hd, up, ⟨proj, ⟨fin, ord, W, absent, candidate⟩, ?_⟩,
    h.universality_preimage_l Z hw oa hC hs hp hd up universal, shared, fix, cuts⟩
  intro q cand
  obtain_dep ⟨d', T', c', R', src, dst, f⟩ := h.embedding
  obtain ⟨ed, et⟩ := spred_unique_l I Z.1 src hd
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 dst hs
  subst d'
  subst T'
  subst c'
  subst R'
  obtain_dep ⟨t, _, qt⟩ := f.inject.1.2.2 q (cand.2.2.elim fun _ w => w.2.1)
  rcases hp.2.2 t (h.image_candidate_l Z hw oa hC hs hp hd universal qt cand) with eq | lt
  · exact .inl (f.inject.2 u q t (eq ▸ up) qt)
  · exact .inr (((f.s0_l I).parameter_order_l k hd hs trB trC up qt).mpr lt)

end YesMetaZFC.SetTheory.InnerModel
