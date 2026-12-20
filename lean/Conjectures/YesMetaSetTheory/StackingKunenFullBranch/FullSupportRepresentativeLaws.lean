import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportEvaluation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderDifference

/-! # 原栈代表族的有界见证

将两张图放进层内的同一个传递集合。用这个集合而非整个栈给
代表取值设界，因而测试矩阵及换坐标后的函数都仍属于原栈。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

private theoremₛ stacking_jensen_graph_bound_l {a E A f g : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) (fA : M.mem f A) (gA : M.mem g A) :
    ∃ T, M.mem T A ∧ M.TransitiveSet T ∧
      (∀ i x, Rd_entry_d i x f → M.mem x T) ∧ (∀ i x, Rd_entry_d i x g → M.mem x T) := by
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  obtain_dep ⟨U,uA,pair⟩ := cl.exists_l (ZF.modelsKP Z) .pair fA gA fA
  obtain_dep ⟨T,tA,tr,uT⟩ := ja_transitive_enclosure_l Z lev uA
  have bound {h : M.Domain} (hU : M.mem h U) i x (ix : Rd_entry_d i x h) : M.mem x T := by
    obtain ⟨p,tag,ph⟩ := ix
    obtain_dep ⟨s,sp,xs⟩ := (kpair_union_l M tag x).mpr (.inr rfl)
    exact tr s (tr p (tr h (tr U uT h hU) p ph) s sp) x xs
  exact ⟨T,tA,tr,bound ((pair f).mpr (.inl rfl)),bound ((pair g).mpr (.inr rfl))⟩

theoremₛ stacking_jensen_representative_matrix_l {κ a E A G Q f g : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun t => M.mem t A))
    (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q κ κ) (qA : M.mem Q A)
    (fG : M.mem f G) (gG : M.mem g G) (φ : Delta0BinarySchema 0) (ρ : Env M 0) :
    Dj_matrix_in_d κ A (Dj_apply_d f g (φ.denote ρ)) := by
  obtain ⟨ff,fA⟩ := (pool.read f).mp fG
  obtain ⟨fg,gA⟩ := (pool.read g).mp gG
  obtain_dep ⟨T,tA,_,bf,bg⟩ := stacking_jensen_graph_bound_l Z oa lev fA gA
  obtain_dep ⟨H,small⟩ := stacking_jensen_representatives_l Z (C := T) oa lev pool.index
  have fH := (small.read f).mpr ⟨ff.retarget_l bf,fA⟩
  have gH := (small.read g).mpr ⟨fg.retarget_l bg,gA⟩
  exact small.matrix_l Z sq qA (fun _ _ h => h) tA (fun _ h => h) fH gH φ ρ (fun i => i.elim0)

theoremₛ stacking_jensen_representative_project_l {κ a E A G : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun t => M.mem t A)) : Dj_projectable_d κ A A G := by
  intro p f pA fp fG
  obtain ⟨ff,fA⟩ := (pool.read f).mp fG
  obtain_dep ⟨T,tA,_,bf,_⟩ := stacking_jensen_graph_bound_l Z oa lev fA fA
  have sub := ja_value_trans_l (ZF.models_kpi_l Z) lev T tA
  obtain_dep ⟨H,small⟩ := stacking_jensen_representatives_l Z (C := T) oa lev pool.index
  have fH := (small.read f).mpr ⟨ff.retarget_l bf,fA⟩
  obtain_dep ⟨g,gH,comp⟩ := (small.reindex_l Z tA (fun _ h => h) (fun _ h _ => h)) p f pA fp fH
  have gA := (small.read g).mp gH
  have fg := gA.1.mono_target_l sub
  refine ⟨g,(pool.read g).mpr ⟨fg,gA.2⟩,fg,fun i ik => ?_⟩
  obtain_dep ⟨u,uk,v,vT,iu,uv,iv⟩ := comp.2 i ik
  exact ⟨u,uk,v,sub v vT,iu,uv,iv⟩

theoremₛ stacking_jensen_representative_distinguish_l {κ a E A G : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun t => M.mem t A)) : Dj_distinguish_d G := by
  intro f g fG gG
  obtain ⟨ff,fA⟩ := (pool.read f).mp fG
  obtain ⟨fg,gA⟩ := (pool.read g).mp gG
  obtain_dep ⟨T,tA,tr,bf,bg⟩ := stacking_jensen_graph_bound_l Z oa lev fA gA
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 5))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
          (.imp (.iff (.mem (.bound 3) (.bound 1)) (.mem (.bound 3) .newest))
            (Formula.extensionalEq (.bound 1) .newest)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.imp (.iff (.mem ..) (.mem ..)) (.atom ..))))) }
  let ρ : Env M 3 := ⟨Fin.cases T (Fin.cases f (fun _ => g)), fun _ => T⟩
  have sat i z : φ.denote ρ z i ↔ ∃ u, M.mem u T ∧ ∃ v, M.mem v T ∧
      Rd_entry_d i u f ∧ Rd_entry_d i v g ∧ ((M.mem z u ↔ M.mem z v) → u = v) := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨r,rA,rf,select⟩ := pool.select tA φ ρ (Fin.cases tA (Fin.cases fA (fun _ => gA))) (by
    intro i ik
    obtain_dep ⟨u,_,iu⟩ := ff.2.1 i ik
    obtain_dep ⟨v,_,iv⟩ := fg.2.1 i ik
    have uT := bf i u iu
    have vT := bg i v iv
    have find : ∃ z, M.mem z T ∧ ((M.mem z u ↔ M.mem z v) → u = v) := by
      by_cases eq : u = v
      · exact ⟨u,uT,fun _ => eq⟩
      apply Classical.byContradiction
      intro none
      have same z (hz : M.mem z T) : M.mem z u ↔ M.mem z v := by
        apply Classical.byContradiction
        intro ne
        exact none ⟨z,hz,fun h => (ne h).elim⟩
      exact eq (Z.1.eq_of_same_members u v fun z =>
        ⟨fun h => (same z (tr u uT z h)).mp h,fun h => (same z (tr v vT z h)).mpr h⟩)
    obtain ⟨z,zT,diff⟩ := find
    exact ⟨z,zT,(sat i z).mpr ⟨u,uT,v,vT,iu,iv,diff⟩⟩)
  have rG := (pool.read r).mpr ⟨rf.mono_target_l (ja_value_trans_l (ZF.models_kpi_l Z) lev T tA),rA⟩
  refine ⟨r,rG,fun i x y z ix iy iz hit => ?_⟩
  obtain_dep ⟨u,_,v,_,iu,iv,test⟩ := (sat i z).mp (select i z iz)
  have ex := (fn0_function_l (ZF.modelsKP Z) ff).1.2 i u x iu ix
  have ey := (fn0_function_l (ZF.modelsKP Z) fg).1.2 i v y iv iy
  subst u v
  exact test hit

end YesMetaZFC.SetTheory.InnerModel.Stacking
