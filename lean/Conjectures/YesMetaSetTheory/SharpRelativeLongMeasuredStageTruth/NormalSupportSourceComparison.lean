import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportSourceCut

/-! # Comparison of transitive collapses over nested sources at fixed support length -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

private set_predicate Nm_source_agreement_d / nm_source_agreement_m (q f p g x) in M :=
  ⟪∀ y t, (Nm_stage_value_d(q,f,t,x) ∧ Nm_stage_value_d(p,g,t,y)) → esp_eq(x,y)⟫

private theorem nm_source_space_eq_l {ω κ S S' : M.Domain}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S) (space' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S') : S = S' :=
  (ZFC.models_zf_l C).1.eq_of_same_members S S' fun x => (space x).trans (space' x).symm

private theoremₛ nm_source_member_l {ω A Q E q B T c Y d J f s t x y : M.Domain}
    (hw : M.IsOmega ω) (quot : Nm_quotient_d (ZFC.models_zf_l C) A Q E q B T) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c B T)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J) (iso : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d B Y f)
    (sx : Nm_stage_value_d q f s x) (ty : Nm_stage_value_d q f t y) :
    Rd_entry_d s t Q ↔ M.mem x y := by
  obtain_dep ⟨a,sa,ax⟩ := sx
  obtain_dep ⟨b,tb,by₀⟩ := ty
  exact (quot.membership s t a b sa tb).symm.trans
    ((iso.relation_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw model dst.1 ax by₀).trans
      ⟨fun h => ((dst.2 x y).mp h).2.2,fun h => (dst.2 x y).mpr
        ⟨iso.1.1.output_mem_of_pairMember ax,iso.1.1.output_mem_of_pairMember by₀,h⟩⟩)

/-- At a fixed length, a term over the smaller source has the same actual collapse value in both stages. -/
theoremₛ nm_stage_source_agrees_l
    {ω κ ℓ U S S' G G' X X' D D' q q' f f' Y Y' d d' J J' t x x' : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S) (space' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S')
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) (funs' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G' S' X')
    (sub : M.MemberSubset X X') (xt : M.TransitiveSet X)
    (yt : M.TransitiveSet Y) (yt' : M.TransitiveSet Y')
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J) (dst' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d' Y' J')
    (_diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (diag' : ∀ x y, Rd_entry_d x y D' ↔ M.mem x X' ∧ x = y)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d J) (stage' : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G' D' q' f' Y' d' J')
    (ht : Nm_term_d (ZFC.models_zf_l C) ω ℓ G t) (hx : Nm_stage_value_d q f t x)
    (hx' : Nm_stage_value_d q' f' t x') : x = x' := by
  have seqEq := nm_source_space_eq_l C space space'
  subst S'
  have ⟨A,Q,E,B,T,c,terms,edge,_,quot,model,_,_,_,bij,iso⟩ := stage
  have ⟨A',Q',E',B',T',c',terms',edge',eqv',quot',model',_,_,_,bij',iso'⟩ := stage'
  have promote {s : M.Domain} (hs : M.mem s A) : M.mem s A' :=
    (terms' s).mpr (nm_term_source_mono_l (ZFC.models_zf_l C) funs funs' sub ((terms s).mp hs))
  have sharedEdge {s t : M.Domain} (hs : M.mem s A) (ht : M.mem t A) :
      Rd_entry_d s t Q ↔ Rd_entry_d s t Q' :=
    ⟨fun h => (edge' s t).mpr ⟨promote hs,promote ht,((edge s t).mp h).2.2⟩,
      fun h => (edge s t).mpr ⟨hs,ht,((edge' s t).mp h).2.2⟩⟩
  have smallPoint {s : M.Domain} (hs : M.mem s A) : ∃ u, Nm_stage_value_d q f s u := by
    obtain_dep ⟨a,ha,sa⟩ := quot.projection.function.2.1 s hs
    obtain_dep ⟨u,_,au⟩ := bij.1.1.2.2 a ha
    exact ⟨u,a,sa,au⟩
  have largePoint {s : M.Domain} (hs : M.mem s A') : ∃ u, Nm_stage_value_d q' f' s u := by
    obtain_dep ⟨a,ha,sa⟩ := quot'.projection.function.2.1 s hs
    obtain_dep ⟨u,_,au⟩ := bij'.1.1.2.2 a ha
    exact ⟨u,a,sa,au⟩
  have smallRep {u : M.Domain} (hu : M.mem u Y) : ∃ s, Nm_stage_value_d q f s u := by
    obtain_dep ⟨a,ha,au⟩ := bij.2 u hu
    obtain_dep ⟨s,sa⟩ := (quot.projection.range a).mp ha
    exact ⟨s,a,sa,au⟩
  have largeRep {u : M.Domain} (hu : M.mem u Y') : ∃ s, Nm_stage_value_d q' f' s u := by
    obtain_dep ⟨a,ha,au⟩ := bij'.2 u hu
    obtain_dep ⟨s,sa⟩ := (quot'.projection.range a).mp ha
    exact ⟨s,a,sa,au⟩
  have smallTerm {s u : M.Domain} (su : Nm_stage_value_d q f s u) : M.mem s A :=
    (quot.projection.function.bound_l su.choose_spec.1).1
  have smallMem {s t u v : M.Domain} (su : Nm_stage_value_d q f s u) (tv : Nm_stage_value_d q f t v) :
      Rd_entry_d s t Q ↔ M.mem u v :=
    nm_source_member_l C hw quot model dst iso su tv
  have largeMem {s t u v : M.Domain} (su : Nm_stage_value_d q' f' s u) (tv : Nm_stage_value_d q' f' t v) :
      Rd_entry_d s t Q' ↔ M.mem u v :=
    nm_source_member_l C hw quot' model' dst' iso' su tv
  have ⟨a,empty,aω⟩ := hw.1.1
  have fn : Fn0_d a κ a :=
    ⟨fun p hp => (empty p hp).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  have aS := (space a).mpr ⟨a,aω,fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fn⟩
  obtain_dep ⟨F,_,_,_,hF,_⟩ := ht
  obtain_dep ⟨b,hb,_⟩ := ((funs F).mp hF).2.2 a aS
  let φ : UnarySchema 4 := {
    code := closedₛ nm_source_agreement_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env M 4 := ⟨Fin.cases q (Fin.cases f (Fin.cases q' (fun _ => f'))),fun _ => q⟩
  have decode u : φ.denote ρ u ↔ Nm_source_agreement_d q f q' f' u :=
    readₛ nm_source_agreement_sat_l (ZFC.models_zf_l C).1 ..
  have sat u : φ.denote ρ u ↔
      ∀ v s, Nm_stage_value_d q f s u ∧ Nm_stage_value_d q' f' s v → u = v := decode u
  have all := ZF.mem_ind_l M (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) φ ρ (by
    intro u ih
    apply (sat u).mpr
    rintro v s ⟨su,sv⟩
    have uY := bij.1.1.output_mem_of_pairMember su.choose_spec.2
    have vY := bij'.1.1.output_mem_of_pairMember sv.choose_spec.2
    have hs := smallTerm su
    apply (ZFC.models_zf_l C).1.eq_of_same_members
    intro z
    constructor
    · intro zu
      obtain_dep ⟨r,rz⟩ := smallRep (yt u uY z zu)
      have hr := smallTerm rz
      obtain_dep ⟨z',rz'⟩ := largePoint (promote hr)
      have eq := (sat z).mp (ih z zu) z' r ⟨rz,rz'⟩
      have z'v := (largeMem rz' sv).mp ((sharedEdge hr hs).mp ((smallMem rz su).mpr zu))
      exact eq.symm ▸ z'v
    · intro zv
      obtain_dep ⟨r,rz⟩ := largeRep (yt' v vY z zv)
      have read := (edge' r s).mp ((largeMem rz sv).mpr zv)
      obtain_dep ⟨w,wt,rw⟩ := nm_stage_source_cut_l (ZFC.models_zf_l C) hw oκ wκ oℓ measure space funs funs' sub xt hb
        diag' ((terms' r).mp read.1) ((terms s).mp hs) read.2.2
      have hwA := (terms w).mpr wt
      have wz : Nm_stage_value_d q' f' w z := by
        obtain_dep ⟨a,ra,az⟩ := rz
        obtain_dep ⟨b,_,wb⟩ := quot'.projection.function.2.1 w (promote hwA)
        have eq := (quot'.projection.kernel_l (ZFC.models_zf_l C).1 quot'.equal ra wb).mpr
          ((eqv' r w).mpr ⟨read.1,promote hwA,rw⟩)
        exact ⟨b,wb,eq ▸ az⟩
      obtain_dep ⟨z₀,wz₀⟩ := smallPoint hwA
      have z₀u := (smallMem wz₀ su).mp ((sharedEdge hwA hs).mpr ((largeMem wz sv).mpr zv))
      exact ((sat z₀).mp (ih z₀ z₀u) z w ⟨wz₀,wz⟩) ▸ z₀u)
  exact (sat x).mp (all x) x' t ⟨hx,hx'⟩

/-- The constant representative gives the same ground value over both ambient sources. -/
theoremₛ nm_stage_source_ground_agrees_l
    {ω κ ℓ U S S' G G' X X' D D' q q' f f' Y Y' d d' J J' j j' x y y' : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S) (space' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ S')
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G S X) (funs' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G' S' X')
    (sub : M.MemberSubset X X') (xt : M.TransitiveSet X)
    (yt : M.TransitiveSet Y) (yt' : M.TransitiveSet Y')
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y J) (dst' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d' Y' J')
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (diag' : ∀ x y, Rd_entry_d x y D' ↔ M.mem x X' ∧ x = y)
    (stage : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G D q f Y d J) (stage' : Nm_stage_d (ZFC.models_zf_l C) ω ℓ U G' D' q' f' Y' d' J')
    (ground : ∀ x t y, M.mem x X → Nm_term_d (ZFC.models_zf_l C) ω ℓ G t → Nm_ground_term_d S x t →
      (Rd_entry_d x y j ↔ Nm_stage_value_d q f t y))
    (ground' : ∀ x t y, M.mem x X' → Nm_term_d (ZFC.models_zf_l C) ω ℓ G' t → Nm_ground_term_d S' x t →
      (Rd_entry_d x y j' ↔ Nm_stage_value_d q' f' t y))
    (live : M.mem x X) (hx : Rd_entry_d x y j) (hx' : Rd_entry_d x y' j') : y = y' := by
  have seqEq := nm_source_space_eq_l C space space'
  subst S'
  obtain_dep ⟨t,term,const⟩ := nm_ground_term_l (ZFC.models_zf_l C) (ℓ := ℓ) hw funs live
  have term' := nm_term_source_mono_l (ZFC.models_zf_l C) funs funs' sub term
  exact nm_stage_source_agrees_l C hw oκ wκ oℓ measure space space funs funs' sub xt yt yt'
    dst dst' diag diag' stage stage' term ((ground x t y live term const).mp hx)
    ((ground' x t y' (sub x live) term' const).mp hx')

end YesMetaZFC.SetTheory.LargeCardinal
