import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal

/-! # 第一归约上可小枚举的主码截口

先把查询集上的主码读成原层的统一 Σ₁ 式。沿低层单射取像，在投影以下分离
实际像集。可接受性将像集送回低层，在那里取原像得到所需截口。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 局部主码的界可以取作层内参数，即使整个投影界是原层的高度。 -/
theoremₛ Ra_mc_d.locally_definable_l (Z : M.Models ZF) {ω A α c C R ρ p Q W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (oρ : M.IsOrdinal ρ)
    (pC : M.mem p C) (wC : M.mem W C)
    (code : Ra_mc_d (ZF.modelsKP Z) ω c C ρ p Q) :
    ∃ θ, ∃ θC : M.mem θ C, ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ q : {z // M.mem z C}, M.mem q.val W → (Formula.satisfies
        (⟨fun j => [q,⟨θ,θC⟩,⟨p,pC⟩].get j,fun _ => ⟨p,pC⟩⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 3) φ ↔
        M.mem q.val Q) := by
  classical
  by_cases ρC : M.mem ρ C
  · obtain_dep ⟨φ,hφ,cφ,read⟩ := code.definable_l Z hw oa hC hs ρC pC
    exact ⟨ρ,ρC,φ,hφ,cφ,fun q _ => read q⟩
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  obtain_dep ⟨T,tC,trT,wT⟩ := ja_transitive_enclosure_l Z hC wC
  obtain_dep ⟨θ,θC,ord⟩ := ja_ordinal_part_l Z oa hC tC
  have bound : M.MemberSubset θ ρ := by
    intro x xθ
    obtain ⟨xT,ox⟩ := (ord x).mp xθ
    have xC := tr T tC x xT
    rcases KP.ordinal_trichotomy_l k ox oρ with e | lt | lt
    · exact (ρC (e ▸ xC)).elim
    · exact lt
    · exact (ρC (tr x xC ρ lt)).elim
  obtain_dep ⟨D,hD⟩ := ra_mc_exists_l Z (c := c) (C := C) (ρ := θ) (p := p) hw
  have same q (qw : M.mem q W) : M.mem q D ↔ M.mem q Q := by
    constructor
    · intro qD
      obtain_dep ⟨x,t,j,s,tag,key,xθ,⟨m,mw,fs⟩,z,i,a,n,F,r,iw,ix,num,ha,truth⟩ := (hD q).mp qD
      exact (code q).mpr ⟨x,t,j,s,tag,key,bound x xθ,⟨m,mw,fs.mono_target_l I bound⟩,
        z,i,a,n,F,r,iw,ix,num,ha,truth⟩
    · intro qQ
      obtain_dep ⟨x,t,j,s,tag,key,xρ,⟨m,mw,fs⟩,z,i,a,n,F,r,iw,ix,num,ha,truth⟩ := (code q).mp qQ
      obtain ⟨xT,tT⟩ := tag.mem_l M trT (trT W wT q qw)
      have sT := (key.mem_l M trT tT).2
      have localFn := (fn0_of_function_l k fs).retarget_l (C := θ) fun a b ab =>
        (ord b).mpr ⟨(rd_entry_transitive_l trT sT ab).2,oρ.mem (fs.output_mem_of_pairMember ab)⟩
      exact (hD q).mpr ⟨x,t,j,s,tag,key,(ord x).mpr ⟨xT,oρ.mem xρ⟩,
        ⟨m,mw,fn0_function_l k localFn⟩,z,i,a,n,F,r,iw,ix,num,ha,truth⟩
  obtain_dep ⟨φ,hφ,cφ,read⟩ := hD.definable_l Z hw oa hC hs θC pC
  exact ⟨θ,θC,φ,hφ,cφ,fun q qw => (read q).trans (same q.val qw)⟩

/-- Σ₁ 分离转移到每个在第一归约中单射进投影以下序数的定义域。 -/
theoremₛ Ra_r1_d.separate_small_injection_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S ξ W G D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (lt : M.mem ξ ρ) (wB : M.mem W B) (gB : M.mem G B)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G W ξ)
    {n} {φ : Formula 1 (n + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n)
    (test : ∀ q : {z // M.mem z C}, M.mem q.val W →
      (Formula.satisfies (η.push q) φ ↔ M.mem q.val D)) :
    ∃ V, M.mem V B ∧ Ra_cut_d D W V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have tr := ja_value_trans_l K hC
  have wC := h.initial W wB
  have gC := h.initial G gB
  have ξC := h.initial ξ ((h.height ξ).mp lt).1
  let σ : Env N (n + 2) := ⟨Fin.cases ⟨W,wC⟩ (Fin.cases ⟨G,gC⟩ η.bound),fun _ => ⟨p,pC⟩⟩
  let guard : Formula 1 (n + 4) :=
    .conj (.mem .newest (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 3))
  let arg : Fin (n + 1) → Term (n + 4) :=
    Fin.cases .newest (fun j => .bound j.succ.succ.succ.succ)
  have dg : guard.IsDelta0 := .conj (.mem ..) (rd_entry0_delta_l ..)
  have cg : guard.FreeClosed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun j => by
      exact Fin.cases rfl (fun _ => rfl) j) φ).mpr cφ)
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,run⟩ := pr_s1_query_l Z hw hs tr (fun _ h => h) pC
    (.existsE hψ) cψ σ (fun j => (σ.bound j).property)
  have row (z q : N.Domain) : Formula.satisfies ((σ.push z).push q) ψ ↔
      (M.mem q.val W ∧ Rd_entry_d q.val z.val G) ∧ Formula.satisfies (η.push q) φ := by
    have base : Formula.satisfies ((σ.push z).push q) (pr_base_m guard) ↔
        M.mem q.val W ∧ Rd_entry_d q.val z.val G := by
      rw [pr_base_sat_l I k hs tr _ _ dg]
      simp only [guard,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,pr_eval_l]
      rfl
    have truth : Formula.satisfies ((σ.push z).push q) (φ.bind arg) ↔ Formula.satisfies (η.push q) φ := by
      refine (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ _ .newest arg).trans ?_
      apply Formula.closed_env_l _ cφ
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    exact (read ((σ.push z).push q)).trans (and_congr base truth)
  have image (z : N.Domain) : Ssk_wit_d I ω c C p a i s z.val ↔
      ∃ q, M.mem q W ∧ M.mem q D ∧ Rd_entry_d q z.val G := by
    refine (run z).trans ((Formula.satisfies_exists_iff ..).trans ⟨?_,?_⟩)
    · rintro ⟨q,yes⟩
      obtain ⟨⟨qw,g⟩,value⟩ := (row z q).mp yes
      exact ⟨q.val,qw,(test q qw).mp value,g⟩
    · rintro ⟨q,qw,qd,g⟩
      let x : N.Domain := ⟨q,tr W wC q qw⟩
      exact ⟨x,(row z x).mpr ⟨⟨qw,g⟩,(test x qw).mpr qd⟩⟩
  obtain_dep ⟨E,eC,hE⟩ := hρ.separation_l Z lt ha bw fs pC iw
  have marked z : M.mem z E ↔ M.mem z ξ ∧ ∃ q, M.mem q W ∧ M.mem q D ∧ Rd_entry_d q z G :=
    (hE z).trans (and_congr_right fun zξ => image ⟨z,tr ξ ξC z zξ⟩)
  have eB := h.small_subset_mem_l Z hw oa hC hs hρ acc lt eC (fun z ze => ((hE z).mp ze).1)
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let τ : Env M 2 := ⟨Fin.cases E (fun _ => G),fun _ => G⟩
  have entry q : χ.toUnarySchema.denote τ q ↔ ∃ z, M.mem z E ∧ Rd_entry_d q z G := by
    simp only [χ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨V,vB,hV⟩ := ja_separation_l Z h.index.1 h.level wB χ τ (Fin.cases eB (fun _ => gB))
  refine ⟨V,vB,ra_cut_iff_l.mpr fun q => ((hV q).trans (and_congr_right fun _ => entry q)).trans ⟨?_,?_⟩⟩
  · rintro ⟨qw,z,ze,qz⟩
    obtain_dep ⟨q',_,q'D,q'z⟩ := ((marked z).mp ze).2
    exact ⟨qw,(inj.2 q' q z q'z qz) ▸ q'D⟩
  · rintro ⟨qw,qd⟩
    obtain_dep ⟨z,zξ,qz⟩ := inj.1.2.2 q qw
    exact ⟨qw,z,(marked z).mpr ⟨zξ,q,qw,qd,qz⟩,qz⟩

/-- 第一主码在由层内实际单射证明小于投影的集合上有实际低层截口。 -/
theoremₛ Ra_r1_d.cut_of_small_injection_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S ξ W G}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (lt : M.mem ξ ρ) (wB : M.mem W B) (gB : M.mem G B)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G W ξ) :
    ∃ V, M.mem V B ∧ Ra_cut_d Q W V := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
  obtain_dep ⟨θ,θC,φ,hφ,cφ,read⟩ := h.code.locally_definable_l Z hw oa hC hs hρ.1 pC (h.initial W wB)
  let η : Env N 2 := ⟨Fin.cases ⟨θ,θC⟩ (fun _ => ⟨p,pC⟩),fun _ => ⟨p,pC⟩⟩
  apply h.separate_small_injection_l Z hw oa hC hs hρ acc pC lt wB gB inj hφ cφ η
  intro q qw
  refine (Formula.closed_env_l _ cφ ?_).trans (read q qw)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))

end YesMetaZFC.SetTheory.InnerModel
