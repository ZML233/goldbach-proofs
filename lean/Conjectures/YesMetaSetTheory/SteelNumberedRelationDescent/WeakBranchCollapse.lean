import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # 弱迭代分支的外延性与传递呈现 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 在共同后继分量中检验外延性。该分量的每个前驱见证都可用同一商图读回。 -/
theoremₛ It_system_d.limit_ext_l {α T Q G B L A p H R q C S}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (inside : M.MemberSubset B α)
    (system : It_system_d B L Q G A p H R) (quotient : Di_limit_d A p H R q C S)
    (stages : ∀ i c X W, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W → Wc_ext_d X W) :
    Wc_ext_d C S := by
  obtain ⟨D, family⟩ := it_model_family_l (ZF.modelsKP Z) diagram.model_function diagram.model_domain
  let sys := system.system
  intro a ha b hb same
  obtain ⟨x, xqa⟩ := (quotient.range a).mp ha
  obtain ⟨y, yqb⟩ := (quotient.range b).mp hb
  obtain ⟨i, u, v, ui, vi, xu, yv⟩ :=
    sys.common_l (quotient.projection.bound_l xqa).1 (quotient.projection.bound_l yqb).1
  have hi := (sys.index.bound_l ui).2
  obtain ⟨c, ic⟩ := (diagram.model_domain i).mp (inside i hi)
  obtain ⟨X, W, mx⟩ := diagram.models i c ic
  obtain ⟨s, us, sAt⟩ := system.tags.label_l ui
  obtain ⟨t, vt, tAt⟩ := system.tags.label_l vi
  have hs := (ep_at_read_l family ic mx.1).mp sAt
  have ht := (ep_at_read_l family ic mx.1).mp tAt
  obtain ⟨a', _, uq⟩ := quotient.projection.2.1 u (sys.index.bound_l ui).1
  obtain ⟨b', _, vq⟩ := quotient.projection.2.1 v (sys.index.bound_l vi).1
  have ea := Di_limit_d.commute_l sys quotient xu xqa uq
  have eb := Di_limit_d.commute_l sys quotient yv yqb vq
  subst a' b'
  have read {l m P D r z} (li : Rd_entry_d l i p) (mi : Rd_entry_d m i p)
      (lq : Rd_entry_d l P q) (mq : Rd_entry_d m D q)
      (lr : KPair_d M l i r) (mz : KPair_d M m i z) :
      Rd_entry_d P D S ↔ Rd_entry_d r z W := by
    have hl := (sys.index.bound_l li).1
    have hm := (sys.index.bound_l mi).1
    exact (quotient.relation l m P D lq mq).trans
      ((sys.rel_at_l li mi (sys.identity l hl) (sys.identity m hm)).trans
        ((system.tags.relation_l lr mz).trans
          ((and_iff_right hl).trans ((and_iff_right hm).trans (ep_rel_read_l family ic mx.1)))))
  have eq : s = t := by
    apply stages i c X W hi ic mx s hs t ht
    intro z hz
    obtain ⟨j, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i z
    have hj := (system.tags.nodes j).mpr ⟨i, z, hi, tag, c, X, W, ic, mx.1, hz⟩
    have ji := (system.tags.index j i z tag).mpr hj
    obtain ⟨E, hE, jq⟩ := quotient.projection.2.1 j hj
    exact (read ji ui jq uq tag us).symm.trans
      ((same E hE).trans (read ji vi jq vq tag vt))
  have euv := ((kp_pair_l (ZF.modelsKP Z))).unique (eq ▸ us) vt
  exact (quotient.kernel x y a b xqa yqb).mpr ⟨u, xu, euv.symm ▸ yv⟩

/-- 外延关系阶段产生外延的商。良基性恰好对应于这个商的实际传递坍塌。
    同一坍塌图把商关系逐边送到传递集合的隶属码。 -/
theoremₛ it_branch_membership_collapse_l {α T Q G B L A p H R q C S d}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (inside : M.MemberSubset B α)
    (system : It_system_d B L Q G A p H R) (quotient : Di_limit_d A p H R q C S)
    (response : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d C S)
    (stages : ∀ i c X W, M.mem i B → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      Wc_ext_d X W) :
    Wc_ext_d C S ∧ (Wf_rel_d C S ↔ ∃ Y F e V,
      Wc_iso_d C S Y F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y V ∧
      ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
        (Rd_entry_d a b S ↔ Rd_entry_d x y V)) := by
  have ext := It_system_d.limit_ext_l Z diagram inside system quotient stages
  refine ⟨ext, ⟨?_, ?_⟩⟩
  · intro wf
    obtain ⟨Y, F, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf ext
    obtain ⟨a, ha⟩ := response.2.1
    obtain ⟨y, hy, _⟩ := iso.function.2.1 a ha
    obtain ⟨e, V, model, native⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y, hy⟩
    refine ⟨Y, F, e, V, iso, ⟨model, native⟩, ?_⟩
    intro a b x y ax by'
    obtain ⟨ha, hx⟩ := iso.function.bound_l ax
    obtain ⟨hb, hy⟩ := iso.function.bound_l by'
    exact (iso.member a ha b hb x hx y hy ax by').trans
      ((native x y).trans ((and_iff_right hx).trans (and_iff_right hy))).symm
  · rintro ⟨Y, F, _, _, iso, _, _⟩
    exact iso.well_founded_l (ZF.modelsKP Z)

end YesMetaZFC.SetTheory.LargeCardinal
