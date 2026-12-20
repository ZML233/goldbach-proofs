import Conjectures.YesMetaSetTheory.StackingCanonicalThreadLimit.ThreadIndexOrder
import Conjectures.YesMetaSetTheory.StackingCanonicalThreadLimit.ThreadLimitMembership
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 规范贯穿上定向系统的传递极限

在 Schimmerling 引理 4.6 的两侧，分量的实际隶属关系由各自的
传递载体给出。用指标的不可数共尾度排除直极限上的下降列，再把
同一商的隶属成分坍塌，保留各个分量的谓词值和过渡映射。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 同侧贯穿系统有实际的良基带谓词传递极限。 -/
theorem stacking_thread_transitive_limit_l (Z : M.Models ZF)
    {ω κ ν B L A p T R : M.Domain}
    (hw : M.IsOmega ω) (cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν)
    (small : M.mem ω κ) (club : Oc_club_d ν B) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (order : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (nonempty : ∃ x, M.mem x A)
    (stages : ∀ i, M.mem i B → ∃ X E Y F,
      (∀ x, M.mem x X ↔ M.mem x A ∧ Rd_entry_d x i p) ∧ Wc_iso_d X E Y F ∧
      ∀ x y, M.mem x X → M.mem y X → (Rd_entry_d x y E ↔ Rd_entry_d x y R ∧ x ≠ y)) :
    ∃ q C S E Y F U c P H,
      Di_limit_d A p T R q C S ∧ Di_mem_d C S E ∧ Wf_rel_d C E ∧
      Wc_iso_d C E Y F ∧ Di_mark_d S Y F U ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c Y U P ∧
      Di_limit_d A p T R H Y P ∧
      (∀ x y, Rd_entry_d x y H ↔ ∃ v, Rd_entry_d x v q ∧ Rd_entry_d v y F) ∧
      (∀ x y u v, Rd_entry_d x y T → Rd_entry_d x u H → Rd_entry_d y v H → u = v) ∧
      ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p → Rd_entry_d x u H → Rd_entry_d y v H →
        (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y) ∧ (M.mem u U ↔ Rd_entry_d x x R) := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨q, C, S, limit⟩ := di_limit_exists_l Z system
  obtain ⟨G, E, componentMem, limitMem, strict, strictLimit⟩ :=
    di_membership_direct_limit_l K system limit
  have stagesWf : Di_wf_d A p G := by
    intro i D sub index hD
    obtain ⟨a, ha⟩ := hD
    obtain ⟨X, E₀, Y, F, stage, iso, read⟩ := stages i (system.index.bound_l (index a ha)).2
    have inside : M.MemberSubset D X := fun x hx => (stage x).mpr ⟨sub x hx, index x hx⟩
    obtain ⟨x, hx, minimal⟩ := iso.well_founded_l K D inside ⟨a, ha⟩
    exact ⟨x, hx, fun y hy yx => minimal y hy
      ((read y x (inside y hy) (inside x hx)).mpr ((componentMem.2 y x).mp yx).2.2)⟩
  have sigma := stacking_thread_indices_sigma_l Z cofinality small club order
  have wellFounded := di_sigma_wf_l Z hw dc strict sigma stagesWf strictLimit
  have extensional : Wc_ext_d C E := by
    apply di_mem_ext_l system limit limitMem
    intro i x y xi yi same
    obtain ⟨X, E₀, Y, F, stage, iso, read⟩ := stages i (system.index.bound_l xi).2
    have xX := (stage x).mpr ⟨(system.index.bound_l xi).1, xi⟩
    have yX := (stage y).mpr ⟨(system.index.bound_l yi).1, yi⟩
    exact iso.extensional_l Z.1 x xX y yX fun w hw =>
      (read w x hw xX).trans ((same w ((stage w).mp hw).2).trans (read w y hw yX).symm)
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨v, hv, _⟩ := limit.projection.2.1 a ha
  obtain ⟨Y, F, U, c, P, iso, mark, pred, atoms⟩ :=
    di_pred_collapse_l Z ⟨v, hv⟩ limitMem extensional wellFounded
  obtain ⟨H, comp⟩ := cp0_exists_l K limit.projection iso.function
  have read Hx Hy := comp.entry_l limit.projection iso.function (x := Hx) (z := Hy)
  have ontoDiagram : Di_limit_d A p T R H Y P :=
    di_limit_iso_l K limit (iso.bijection_l K) comp.1
      (fun x y => (read x y).trans
        ⟨fun h => ⟨(comp.1.bound_l ((read x y).mpr h)).1, h⟩, And.right⟩)
      ⟨pred.1.2.2.1, pred.1.2.2.2⟩ atoms
  refine ⟨q, C, S, E, Y, F, U, c, P, H, limit, limitMem, wellFounded, iso, mark, pred,
    ontoDiagram, read, fun _ _ _ _ xy xu yv => ontoDiagram.commute_l system xy xu yv, ?_⟩
  intro i x y u v xi yi xu yv
  have idxX := system.identity x (system.index.bound_l xi).1
  have idxY := system.identity y (system.index.bound_l yi).1
  have relation := (ontoDiagram.relation x y u v xu yv).trans (system.rel_at_l xi yi idxX idxY)
  have equal := (ontoDiagram.kernel x y u v xu yv).trans (system.eq_at_l xi yi)
  have membership := (spred_read_l I K pred u v).2.trans
    ((and_iff_right (ontoDiagram.projection.bound_l xu).2).trans
      (and_iff_right (ontoDiagram.projection.bound_l yv).2))
  exact ⟨membership.symm.trans (and_congr relation (not_congr equal)),
    (spred_read_l I K pred u u).1.symm.trans
      ((ontoDiagram.relation x x u u xu xu).trans (system.rel_at_l xi xi idxX idxX))⟩

end YesMetaZFC.SetTheory.Ideal
