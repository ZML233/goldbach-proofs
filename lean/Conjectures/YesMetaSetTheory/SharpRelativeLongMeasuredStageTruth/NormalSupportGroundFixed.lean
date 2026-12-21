import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLow
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 同一长支撑常值图逐点固定低秩对象 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 有限幂的短交沿原测度的同一次短交取得公共齐性见证。 -/
private theoremₛ nm_power_short_inter_l {κ U n P W : M.Domain}
    (measure : Nm_measure_d κ U) (full : ∀ s, M.mem s P ↔ Fn0_d n κ s)
    (pow : Nm_power_d (ZFC.models_zf_l C) n P U W) : Ed_complete_d κ P W := by
  intro μ μκ F fn
  let ρ : Env M 3 := ⟨fun i => [F,n,W].get i,fun _ => F⟩
  let φ : BinarySchema 3 := {code := closedₛ Formula.existsMem (.bound 4) (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (mh_positive_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 1) .newest))}
  have sat i H : φ.denote ρ i H ↔ ∃ A, M.mem A W ∧ Rd_entry_d i A F ∧ Mh_positive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) n H A := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l (ZFC.models_zf_l C).1,mh_positive_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1]
    rfl
  obtain_dep ⟨g,fg,choice⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := μ) (Y := U) (by
    intro i hi
    obtain_dep ⟨A,hA,ia⟩ := fn.2.1 i hi
    obtain_dep ⟨_,H,hH,pos⟩ := (pow A).mp hA
    exact ⟨H,hH,(sat i H).mpr ⟨A,hA,ia,pos⟩⟩)
  obtain_dep ⟨H,hH,meet⟩ := measure.complete μ μκ g (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fg)
  obtainₛ B, read := ⟪s ∈ P | Ed_all_d(μ,W,F,s)⟫
  have positive : Mh_positive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) n H B := by
    intro s hs ordered
    have meetAll : Ed_all_d μ W F s := by
      intro i hi A hA ia
      obtain_dep ⟨J,hJ,ij⟩ := fg.2.2 i hi
      obtain_dep ⟨D,hD,id,pos⟩ := (sat i J).mp (choice i J ij)
      have eq := fn.2.2 i hi A hA D hD ia id
      exact eq.symm ▸ pos s (hs.mono_target_l (fun x hx => ((meet x).mp hx).2 i hi J hJ ij)) ordered
    have base := (full s).mpr (hs.mono_target_l (measure.ultra.1.1 H hH))
    exact (read s).mpr ⟨base,meetAll⟩
  exact ⟨B,(pow B).mpr ⟨fun s hs => ((read s).mp hs).1,H,hH,positive⟩,read⟩

/-- 长支撑中小集合的每个前驱仍由原集合的某个常值代表。 -/
private theoremₛ nm_stage_ground_small_pred_l {ω κ ℓ U S G X c R D q f Y d K j x x' y μ e : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) (xt : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d K) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d X Y j)
    (ground : ∀ x t y, M.mem x X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y j ↔ Nm_stage_value_d q f t y))
    (μκ : M.mem μ κ) (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e x μ)
    (xx' : Rd_entry_d x x' j) (yx' : M.mem y x') : ∃ v, M.mem v x ∧ Rd_entry_d v y j := by
  have ⟨A,Q,E,B,T,c₀,terms,edge,eqv,quot,_,_,yt,dst,bj,_⟩ := stage
  have xX := map.1.1.input_mem_of_pairMember xx'
  have xY := map.1.1.output_mem_of_pairMember xx'
  have yY := yt x' xY y yx'
  obtain_dep ⟨b,hb,by₀⟩ := bj.2 y yY
  obtain_dep ⟨t,tb⟩ := (quot.projection.range b).mp hb
  have term := (terms t).mp (quot.projection.function.bound_l tb).1
  have ⟨h,s,_,ts,_⟩ := term
  obtain_dep ⟨A₀,finite,sub,ran⟩ := nm_term_support_l (ZFC.models_zf_l C) hw term ts
  have contains (g s' : M.Domain) (ts' : KPair_d M t g s') (i a : M.Domain)
      (ia : Rd_entry_d i a s') : M.mem a A₀ :=
    (ran a).mpr ⟨i,(kpair_injective_l M ts' ts).2 ▸ ia⟩
  have supported : Nm_supported_d A₀ t := ⟨h,s,ts,contains h s ts⟩
  obtain_dep ⟨n,iota,hn,bije,inc⟩ := nm_support_order_l (ZFC.models_zf_l C) hw oℓ finite sub
  obtainₛ P, hP := ⟪n ⟶ κ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have full s := (hP s).trans ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)),fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C))⟩
  obtain_dep ⟨W,pow⟩ := nm_power_exists_l (ZFC.models_zf_l C) (n := n) (D := P) (U := U)
  have ultra := nm_power_ultra_l (ZFC.models_zf_l C) hw oκ wκ measure hn full pow
  obtain_dep ⟨G₀,d₀,p,Y₀,T₀,l,fs,model,move,read,_⟩ := nm_stage_chart_l (ZFC.models_zf_l C) hw oκ wκ oℓ
    measure space funs src diag stage hn bije inc sub full pow
  obtain_dep ⟨F,ff,represent⟩ := nm_component_rep_l (ZFC.models_zf_l C) space funs term bije full contains
  obtain_dep ⟨u,ut,ux⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw funs xX
  obtain_dep ⟨H,hH,cx,reprx⟩ := nm_component_ground_rep_l (ZFC.models_zf_l C) space funs ut bije full ux
  obtain_dep ⟨a,_,Fa⟩ := model.map.projection.2.2 F ((fs F).mpr ff)
  obtain_dep ⟨z,_,Hz⟩ := model.map.projection.2.2 H ((fs H).mpr hH)
  have ay := (read t F a y term supported Fa represent).mpr ⟨b,tb,by₀⟩
  have zx' := (read u H z x' ut ux.supports_l Hz reprx).mpr ((ground x u x' xX ut ux).mp xx')
  have az := (move.relation_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw model.code dst.1 ay zx').mpr ((dst.2 y x').mpr ⟨yY,xY,yx'⟩)
  obtain_dep ⟨L,hL,rel⟩ := (model.relation F H a z Fa Hz).mp az
  have values ξ (hξ : M.mem ξ L) : ∃ v, M.mem v x ∧ Rd_entry_d ξ v F := by
    obtain_dep ⟨v,_,w,_,Fξ,Hξ,vw⟩ := rel ξ hξ
    have eq := hH.1.2 ξ w x Hξ (cx ξ (hH.input_mem_of_pairMember Hξ))
    exact ⟨v,eq ▸ ((src.2 v w).mp vw).2.2,Fξ⟩
  obtain_dep ⟨ξ,hξ⟩ := ultra.2.1 L hL
  obtain_dep ⟨v,vx,_⟩ := values ξ hξ
  obtain_dep ⟨g,cut⟩ := mh_cut_exists_l (ZFC.models_zf_l C) (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) ff) vx
  have complete := nm_power_short_inter_l C measure full pow
  obtain_dep ⟨w,B₀,wx,hB,fiber,_⟩ := nm_small_fiber_l (ZFC.models_zf_l C) ultra complete μκ small cut.1
  have wX := xt x xX w wx
  obtain_dep ⟨t',term',ground'⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw funs wX
  obtain_dep ⟨F',fF',cw,rep'⟩ := nm_component_ground_rep_l (ZFC.models_zf_l C) space funs term' bije full ground'
  obtain_dep ⟨a',_,F'a'⟩ := model.map.projection.2.2 F' ((fs F').mpr fF')
  obtain_dep ⟨J₀,hJ,lJ,bJ⟩ := ultra.1.2.2.2 L B₀ hL hB
  have same := (rp_kernel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 ultra.1.base_l model.map Fa F'a').mpr (by
    refine ⟨J₀,hJ,fun ξ hξ => ?_⟩
    obtain_dep ⟨r,rx,Fr⟩ := values ξ (lJ ξ hξ)
    have ξP := ultra.1.1 J₀ hJ ξ hξ
    have gr := cut.2.1 ξ ξP r rx Fr
    have gw := ((fiber ξ).mp (bJ ξ hξ)).2
    have eq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) cut.1).1.2 ξ r w gr gw
    exact ⟨w,wX,eq ▸ Fr,cw ξ ξP⟩)
  have a'y : Rd_entry_d a' y l := same ▸ ay
  exact ⟨w,wx,(ground w t' y wX term' ground').mpr
    ((read t' F' a' y term' ground'.supports_l F'a' rep').mp a'y)⟩

/-- 所有原 `V_κ` 元素的空支撑坍塌值与该元素本身相同。 -/
theoremₛ nm_stage_ground_fixed_l {ω κ ℓ U S G X c R D q f Y d K j V : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) (xt : M.TransitiveSet X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d K) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d X Y j)
    (ground : ∀ x t y, M.mem x X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y j ↔ Nm_stage_value_d q f t y))
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V) : ∀ x, M.mem x X → M.mem x V → Rd_entry_d x x j := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_,_⟩ := stage
  have meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ := ⟨ed_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) oκ measure.ultra measure.nonprincipal measure.complete,
    ω,U,hw,wκ,measure.ultra,measure.nonprincipal,measure.complete⟩
  have regular := meas.regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C)
  have strong := meas.strong_limit_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C
  have small x (hx : M.mem x V) : ∃ μ e, M.mem μ κ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e x μ := by
    obtain_dep ⟨α,W,ακ,level,xW⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) rank regular.isLimitOrdinal.2.2 x).mp hx
    obtain_dep ⟨μ,μκ,e,inj⟩ := ZFC.inaccessible_level_small_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw wκ regular strong ακ level
    obtainₛ i, incl := ⟪x ↪ W⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via ((v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) level) x xW)
    obtain_dep ⟨g,gi⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) incl inj
    exact ⟨μ,g,μκ,gi⟩
  let φ : UnarySchema 3 := {code := closedₛ (.imp (.mem .newest (.bound 1))
    (.imp (.mem .newest (.bound 2)) (rd_entry0_m .newest .newest (.bound 3))))}
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases V (fun _ => j)),fun _ => j⟩
  have sat x : φ.denote ρ x ↔ M.mem x X → M.mem x V → Rd_entry_d x x j := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l (ZFC.models_zf_l C).1]
    rfl
  intro x
  apply (sat x).mp
  refine ZF.mem_ind_l M (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) φ ρ ?_ x
  intro t ih
  apply (sat t).mpr
  intro ht hV
  obtain_dep ⟨y,_,ty⟩ := map.1.1.2.2 t ht
  obtain_dep ⟨μ,e,μκ,inj⟩ := small t hV
  have fixed v (vt : M.mem v t) : Rd_entry_d v v j :=
    (sat v).mp (ih v vt) (xt t ht v vt) (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank t hV v vt)
  have eq : y = t := by
    apply (ZFC.models_zf_l C).1.eq_of_same_members
    intro v
    refine ⟨?_,fun vt => (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst (fixed v vt) ty).mp vt⟩
    intro vy
    obtain_dep ⟨w,wt,wv⟩ := nm_stage_ground_small_pred_l C hw oκ wκ oℓ measure space funs
      xt src diag stage map ground μκ inj ty vy
    exact (map.1.1.1.2 w w v (fixed w wt) wv) ▸ wt
  exact eq ▸ ty

end YesMetaZFC.SetTheory.LargeCardinal
