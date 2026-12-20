import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 第一投影以下的 Σ₁ 对角

假设原结构中的单值 Σ₁ 关系从某个比投影小的序数覆盖整个投影初段。
在原层内分离实际对角集，再由可接受性将它送回被覆盖的初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 投影以下的单值 Σ₁ 关系不能覆盖第一归约的载体。 -/
theoremₛ Ra_r1_d.no_small_sigma1_surjection_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S ξ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (lt : M.mem ξ ρ)
    {n} {φ : Formula 1 (n + 2)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n)
    (single : ∀ z x y : {v // M.mem v C}, M.mem z.val ξ →
      Formula.satisfies ((η.push z).push x) φ → Formula.satisfies ((η.push z).push y) φ → x = y)
    (onto : ∀ x : {v // M.mem v C}, M.mem x.val B → ∃ z : {v // M.mem v C},
      M.mem z.val ξ ∧ Formula.satisfies ((η.push z).push x) φ) :
    False := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have tr := ja_value_trans_l K hC
  let guard : Formula 1 (n + 2) := .neg (.mem (.bound 1) .newest)
  have dg : guard.IsDelta0 := .neg (.mem ..)
  have cg : guard.FreeClosed := ⟨rfl,rfl⟩
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) hφ cφ
  obtain_dep ⟨a,l,F,r,i,b,s,ha,iw,bw,fs,run⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) pC (.existsE hψ) cψ η (fun j => (η.bound j).property)
  have row (z x : N.Domain) : Formula.satisfies ((η.push z).push x) ψ ↔
      ¬ M.mem z.val x.val ∧ Formula.satisfies ((η.push z).push x) φ := by
    refine (read ((η.push z).push x)).trans (and_congr ?_ Iff.rfl)
    rw [pr_base_sat_l I k hs tr _ _ dg]
    simp only [guard,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,pr_eval_l]
    rfl
  have spec (z : N.Domain) : Ssk_wit_d I ω c C p a i s z.val ↔
      ∃ x : N.Domain, ¬ M.mem z.val x.val ∧ Formula.satisfies ((η.push z).push x) φ :=
    (run z).trans ((Formula.satisfies_exists_iff ..).trans (exists_congr (row z)))
  obtain_dep ⟨E,eC,hE⟩ := hρ.separation_l Z lt ha bw fs pC iw
  have eB := h.small_subset_mem_l Z hw oa hC hs hρ acc lt eC (fun z ze => ((hE z).mp ze).1)
  let x : N.Domain := ⟨E,eC⟩
  obtain_dep ⟨z,zξ,zx⟩ := onto x eB
  have diag : M.mem z.val E ↔ ¬ M.mem z.val E := by
    refine ((hE z.val).trans (and_iff_right zξ)).trans ((spec z).trans ⟨?_,?_⟩)
    · rintro ⟨y,no,zy⟩
      have eq := single z y x zξ zy zx
      change ¬ M.mem z.val x.val
      simpa only [eq] using no
    · intro no
      exact ⟨x,no,zx⟩
  by_cases mem : M.mem z.val E
  · exact (diag.mp mem) mem
  · exact mem (diag.mpr mem)

end YesMetaZFC.SetTheory.InnerModel
