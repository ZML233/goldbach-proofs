import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportQuotient
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow

/-! # Cutting a finite-support predecessor to a transitive source -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A term over the smaller carrier uses the same graph and support in the larger carrier. -/
theoremₛ nm_term_source_mono_l {ω ℓ S G G' X X' t : M.Domain}
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) G S X) (funs' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) G' S X')
    (sub : M.MemberSubset X X') (term : Nm_term_d Z ω ℓ G t) :
    Nm_term_d Z ω ℓ G' t := by
  obtain_dep ⟨f,s,n,ts,hf,hn,fs,inc⟩ := term
  exact ⟨f,s,n,ts,(funs' f).mpr (((funs f).mp hf).mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub),hn,fs,inc⟩

/-- A predecessor of an old term has a smaller-source representative in the same larger quotient. -/
theoremₛ nm_stage_source_cut_l {ω κ ℓ U S G G' X X' D' t u b : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) G S X) (funs' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) G' S X')
    (sub : M.MemberSubset X X') (xt : M.TransitiveSet X) (hb : M.mem b X)
    (diag' : ∀ x y, Rd_entry_d x y D' ↔ M.mem x X' ∧ x = y)
    (ht : Nm_term_d Z ω ℓ G' t) (hu : Nm_term_d Z ω ℓ G u)
    (below : ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) :
    ∃ v, Nm_term_d Z ω ℓ G v ∧ Nm_cmp_d Z U D' t v := by
  have ⟨f,s,n,ts,hf,hn,fs,inc⟩ := ht
  have ff := (funs' f).mp hf
  obtain_dep ⟨g,cut⟩ := mh_cut_exists_l Z (fn0_of_function_l (ZF.modelsKP Z) ff) hb
  obtain_dep ⟨v,gv⟩ := (kp_pair_l (ZF.modelsKP Z)).total g s
  have hv : Nm_term_d Z ω ℓ G v :=
    ⟨g,s,n,gv,(funs g).mpr (fn0_function_l (ZF.modelsKP Z) cut.1),hn,fs,inc⟩
  have hu' := nm_term_source_mono_l Z funs funs' sub hu
  have hv' := nm_term_source_mono_l Z funs funs' sub hv
  obtain_dep ⟨H,hH,f₀,s₀,g₀,s₁,ts₀,us₁,edge⟩ := below
  refine ⟨v,hv,nm_cmp_of_samples_l Z hw oκ oℓ measure space funs' ht hv' ?_⟩
  intro A hA
  obtain_dep ⟨J,hJ,jH,jA⟩ := measure.ultra.1.2.2.2 H A hH hA
  let rows : Fin 2 → M.Domain := Fin.cases t (fun _ => u)
  have valid : ∀ i, Nm_term_d Z ω ℓ G' (rows i) := Fin.cases ht (fun _ => hu')
  obtain_dep ⟨p,place,cover,values,read⟩ :=
    nm_joint_eval_l Z hw wκ oκ oℓ measure space funs' hJ rows valid
  have member : M.mem (values 0) (values 1) :=
    edge p (Bl_place_d.mono_l Z place jH) (cover 0 f₀ s₀ ts₀) (cover 1 g₀ s₁ us₁)
      (values 0) (values 1) (read 0).2 (read 1).2
  have yX := nm_eval_mem_l Z funs hu (read 1).2
  have xX := xt (values 1) yX (values 0) member
  have eval : Nm_eval_d p v (values 0) := by
    obtain_dep ⟨f',s',a,ts',ax,spec⟩ := (read 0).2
    have same := kpair_injective_l M ts' ts
    have ax₀ : Rd_entry_d a (values 0) f := same.1 ▸ ax
    exact ⟨g,s,a,gv,cut.2.1 a (ff.input_mem_of_pairMember ax₀) (values 0) xX ax₀,same.2 ▸ spec⟩
  have coverCopy f' s' (pair : KPair_d M v f' s') : Nm_cover_d p s' :=
    (kpair_injective_l M pair gv).2.symm ▸ cover 0 f s ts
  exact ⟨p,values 0,values 0,Bl_place_d.mono_l Z place jA,cover 0,coverCopy,
    (read 0).2,eval,(diag' _ _).mpr ⟨sub _ xX,rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
