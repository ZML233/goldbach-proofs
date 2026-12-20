import Conjectures.YesMetaSetTheory.SteelProjectingCut.ProjectingCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta

/-! # 从截点以下的比较得到共同底部

在第一投影候选上把左比较图限制到高度 δ 的初段。传递性和候选谓词的
实际迹给出该限制图的有界初等性。于是只需核对 δ 以下的序数图边，
即可识别另一条序列的同高初段，并得到两张比较图在共同初段上的同一限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在高度 δ 以下一致的两张比较图具有同一个实际底部限制。 -/
theoremₛ Steel_first_projecting_layer_d.common_cut_of_low_ordinal_agreement_l
    (Z : M.Models ZF) {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (ob : M.IsOrdinal b)
    (first : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (right : Ja_value_d B b V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U P R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (st : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C Q T)
    (hf : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R e T f sx.1 st.1)
    (hg : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e T g sy.1 st.1)
    (target : M.TransitiveSet C)
    (ord : ∀ x y, M.mem x δ → Rd_entry_d x y f → Rd_entry_d x y g) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β L D q W,
      Ja_value_d A β L ∧ Ja_value_d B β L ∧ Ra_height_d δ L ∧
      (L = U ∨ M.mem L U) ∧ (L = V ∨ M.mem L V) ∧
      Ra_cut_d A L D ∧ Ra_cut_d B L D ∧
      M.IsSetInjectionFromTo I q L C ∧ M.IsRestrictionOf I q f L ∧ M.IsRestrictionOf I q g L ∧
      M.MemberSubset W ρ ∧ M.MemberSubset W δ ∧
      ¬ M.mem W L ∧ ¬ M.mem W U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨β, L, D, W, oβ, _, lower, height, _, leftInitial, sub, cut, pCut,
    small, noU, noL, defined⟩ := first.cut_l Z hw limit
  have ρδ : M.mem ρ δ := first.layer.2.2.2.2.2.1
  have nonempty : ∃ x, M.mem x L := ⟨ρ, ((height ρ).mp ρδ).1⟩
  obtain_dep ⟨l, H, sl⟩ := spred_exists_l I Z nonempty (fun x hx => (pCut.1 x hx).1)
  have tl := ja_value_trans_l K lower
  have tu := ja_value_trans_l K first.layer.1
  obtainₛ q, restrict := ⟪f ↾ L⟫ using I
  have qInj : M.IsSetInjectionFromTo I q L C :=
    ⟨restrict.isSetFunctionFromTo hf.inject.1 sub, fun x y z xz yz =>
      hf.inject.2 x y z ((restrict.2 x z).mp xz).2 ((restrict.2 y z).mp yz).2⟩
  have qS0 : Spred_s0map_d I l H e T q sl.1 st.1 := by
    refine ⟨qInj, ?_⟩
    intro n φ cp dp ξ η par
    let lift : Env (smdl_structure_l I (R := R) sx.1.2.1) n :=
      ⟨fun i => ⟨(ξ.bound i).val, sub _ (ξ.bound i).property⟩,
        fun i => ⟨(ξ.free i).val, sub _ (ξ.free i).property⟩⟩
    let values : Env M (n + 1) := ⟨Fin.cases D (fun i => (ξ.bound i).val), fun _ => D⟩
    obtain_dep ⟨ψ, _, _, read⟩ := pr_trace_delta_l I dp cp (m := n + 1) Fin.succ .newest rfl
    have smallSat := read k sl tl tl ξ values (fun i => ⟨rfl, (ξ.bound i).property⟩)
      (fun _ _ => Iff.rfl)
    have largeSat := read k sx tu tl lift values (fun i => ⟨rfl, (ξ.bound i).property⟩)
      (fun x hx => ⟨fun h => pCut.2 x hx h, fun h => (pCut.1 x h).2⟩)
    have arrows : ∀ i, Rd_entry_d (lift.bound i).val (η.bound i).val f :=
      fun i => ((restrict.2 _ _).mp (par i)).2
    exact smallSat.trans (largeSat.symm.trans (hf.source φ cp dp lift η arrows))
  have low x y (ox : M.IsOrdinal x) (xy : Rd_entry_d x y q) : Rd_entry_d x y g := by
    have ⟨xL, xf⟩ := (restrict.2 x y).mp xy
    exact ord x y ((height x).mpr ⟨xL, ox⟩) xf
  have localLevel := ja_value_trace_l K oβ lower cut
  obtain_dep ⟨lowerB, forward, marked⟩ :=
    qS0.agrees_on_initial_l Z hw oβ ob localLevel right sl sy st hg target low
  have cutB : Ra_cut_d B L D := ra_cut_iff_l.mpr fun x =>
    ⟨fun h => ⟨sl.2.1 x h, (marked x (sl.2.1 x h)).mp h⟩,
      fun h => (marked x h.1).mpr h.2⟩
  have restrictG : M.IsRestrictionOf I q g L := by
    refine ⟨restrict.1, fun x y => ⟨?_, ?_⟩⟩
    · intro xy
      exact ⟨qInj.1.input_mem_of_pairMember xy, forward x y xy⟩
    · rintro ⟨xL, xy⟩
      obtain_dep ⟨z, _, xz⟩ := qInj.1.2.2 x xL
      have eq := hg.inject.1.1.2 x z y (forward x z xz) xy
      exact eq ▸ xz
  have subRight : M.MemberSubset δ V := by
    intro x hx
    obtain_dep ⟨y, _, xy⟩ := qInj.1.2.2 x ((height x).mp hx).1
    exact hg.inject.1.input_mem_of_pairMember (forward x y xy)
  obtain_dep ⟨_, rightInitial, _⟩ :=
    steel_jensen_cut_initial_l Z hw ob oβ right lowerB height subRight
  have smallδ : M.MemberSubset W δ := fun x hx => limit.1.transitive ρ ρδ x (small x hx)
  exact ⟨β, L, D, q, W, lower, lowerB, height, leftInitial, rightInitial, cut, cutB,
    qInj, restrict, restrictG, small, smallδ, noL, noU, defined⟩

end YesMetaZFC.SetTheory.InnerModel
