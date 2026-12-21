import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrdinalChart
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 正规有限支撑坍塌中临界点像的序数下界 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

private theoremₛ nm_ground_eval_l {S G X x t p y : M.Domain}
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) {ω ℓ : M.Domain}
    (term : Nm_term_d (ZFC.models_zf_l C) ω ℓ G t) (ground : Nm_ground_term_d S x t)
    (eval : Nm_eval_d p t y) : y = x := by
  obtain_dep ⟨f,s,ts,constant,_⟩ := ground
  obtain_dep ⟨g,v,b,tv,by₀,_⟩ := eval
  obtain_dep ⟨g',v',_,tv',inG,_⟩ := term
  have fn := (funs f).mp ((kpair_injective_l M tv' ts).1 ▸ inG)
  have by₁ : Rd_entry_d b y f := (kpair_injective_l M tv ts).1 ▸ by₀
  exact fn.1.2 b y x by₁ (constant b (fn.input_mem_of_pairMember by₁))

/-- 原空支撑常值 `κ` 的同一坍塌值包含支撑长度以下的全部原序数。 -/
theoremₛ nm_stage_ground_contains_l {ω κ ℓ U S G X c R D q f Y d K j b : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) (xt : M.TransitiveSet X) (κX : M.mem κ X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d K) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d X Y j)
    (ground : ∀ x t y, M.mem x X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y j ↔ Nm_stage_value_d q f t y))
    (κb : Rd_entry_d κ b j) : M.IsOrdinal b ∧ M.MemberSubset ℓ b := by
  obtain_dep ⟨A,Q,E,B,T,c₀,terms,edge,eqv,quot,model,_,yt,dst,bj,iso⟩ := stage
  have ob := map.ordinal_l (ZFC.models_zf_l C) hw xt yt src dst κb oκ
  have atom a c x y (ax : Rd_entry_d a x f) (cy : Rd_entry_d c y f) :
      Rd_entry_d a c T ↔ M.mem x y :=
    (iso.relation_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw model dst.1 ax cy).trans ⟨fun h => ((dst.2 x y).mp h).2.2,
      fun h => (dst.2 x y).mpr ⟨bj.1.1.output_mem_of_pairMember ax,
        bj.1.1.output_mem_of_pairMember cy,h⟩⟩
  obtain_dep ⟨H,rows,read,inc⟩ := nm_seed_table_l (ZFC.models_zf_l C) hw oκ wκ oℓ space funs
    (xt κ κX) diag measure.ultra.1.2.1 terms edge eqv quot bj.1.1 atom
  obtain_dep ⟨u,ut,uk⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw funs κX
  obtain_dep ⟨c',uc,cb⟩ := (ground κ u b κX ut uk).mp κb
  have under {i y : M.Domain} (iy : Rd_entry_d i y H) : M.mem y b := by
    obtain_dep ⟨_,t,tt,point,c,tc,cy⟩ := (read i y).mp iy
    obtain_dep ⟨g,s,v,ts,vi⟩ := point.1
    have ⟨g',s',us,_,_⟩ := uk
    have raw : Nm_edge_d (ZFC.models_zf_l C) κ t u := ⟨g,s,g',s',ts,us,fun p place cover _ x z tx uz => by
      obtain_dep ⟨ξ,iξ⟩ := cover v i vi
      obtain_dep ⟨P,fp⟩ := place.1
      have ξκ := fp.output_mem_of_pairMember iξ
      exact (point.2.2 p ξ x iξ tx).symm ▸ (nm_ground_eval_l C funs ut uk uz).symm ▸ ξκ⟩
    exact (atom c c' y b cy cb).mp ((quot.membership t u c c' tc uc).mpr
      ((edge t u).mpr ⟨(terms t).mpr tt,(terms u).mpr ut,κ,measure.ultra.1.2.1,raw⟩))
  have noDrop := nm_no_drop_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) oℓ rows inc
  refine ⟨ob,fun i hi => ?_⟩
  obtain_dep ⟨y,_,iy⟩ := rows.2.2 i hi
  have yb := under iy
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) (oℓ.mem hi) (ob.mem yb) with eq | lower | upper
  · exact eq.symm ▸ yb
  · exact ob.transitive y yb i lower
  · exact (noDrop i y iy upper).elim

/-- 同一正规测度的长支撑坍塌、空支撑初等图和临界点像共用原项投影。 -/
theoremₛ nm_support_ground_height_l {ω κ ℓ U X c R : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    (measure : Nm_measure_d κ U) (xt : M.TransitiveSet X) (κX : M.mem κ X)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R) :
    ∃ S G D q f Y d K j b,
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X ∧
      Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d K ∧ (∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) ∧
      M.TransitiveSet Y ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y K ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d X Y j ∧ Rd_entry_d κ b j ∧ M.IsOrdinal b ∧ M.MemberSubset ℓ b ∧
      ∀ x t y, M.mem x X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
        (Rd_entry_d x y j ↔ Nm_stage_value_d q f t y) := by
  obtain_dep ⟨S,G,A,Q,space,funs,terms,edge,wf⟩ :=
    nm_support_wf_l C (ℓ := ℓ) (X := X) hw card wκ lim.1 measure
  obtain_dep ⟨D,_,_,_,_,diag,_,quot⟩ :=
    nm_quotient_l (ZFC.models_zf_l C) hw card.1 wκ lim.1 measure space funs terms edge wf
  have sub : M.MemberSubset ℓ ℓ := fun _ h => h
  obtain_dep ⟨q,f,Y,d,K,stage⟩ := nm_stage_realize_l (ZFC.models_zf_l C) C hw card.1 wκ lim.1 sub
    measure space funs xt src diag terms edge quot
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,yt,dst,_,_⟩ := stage
  obtain_dep ⟨j,map,ground⟩ := nm_stage_ground_l (ZFC.models_zf_l C) C hw card.1 wκ lim.1 measure
    space funs src diag stage
  obtain_dep ⟨b,_,κb⟩ := map.1.1.2.2 κ κX
  have bound := nm_stage_ground_contains_l C hw card.1 wκ lim.1 measure space funs
    xt κX src diag stage map ground κb
  exact ⟨S,G,D,q,f,Y,d,K,j,b,space,funs,stage,diag,yt,dst,map,κb,bound.1,bound.2,ground⟩

end YesMetaZFC.SetTheory.LargeCardinal
