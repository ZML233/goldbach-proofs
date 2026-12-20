import Conjectures.YesMetaSetTheory.PredicateCoreOrdinalHeight

/-! # 第一核的省略见证

取原层标准参数所界定的第一个缺失子集，并以坍塌参数解释同一查询。
若第一核已含该子集，则将它的像截在第一投影以下可在原层恢复原见证。
这使第一核的第一投影至多等于原层的第一投影。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 核中属于第一投影的子集可由逆坍塌的像在原层内恢复。 -/
theoremₛ Ra_c1_d.low_subset_mem_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b W}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (wB : M.mem W B) (small : M.MemberSubset W ρ) : M.mem W C := by
  classical
  by_cases ρC : M.mem ρ C
  · let k := ZF.modelsKP Z
    let I := kp_pair_l k
    obtain_dep ⟨_, _, _, _, src, dst, f⟩ := h.embedding
    obtain_dep ⟨V, vC, wv⟩ := f.inject.1.2.2 W wB
    let φ : Delta0UnarySchema 1 := {
      code := closedₛ .mem .newest (.bound 1)
      delta0 := deltaₛ .mem .. }
    let η : Env M 1 := ⟨fun _ => ρ, fun _ => ρ⟩
    obtain_dep ⟨E, eC, cut⟩ := ja_separation_l Z oa hC vC φ η (fun _ => ρC)
    have read x : M.mem x E ↔ M.mem x V ∧ M.mem x ρ :=
      (cut x).trans (and_congr_right fun _ => by
        simp only [φ, η, schema_read, Formula.satisfies_mem_iff]
        rfl)
    have eq : E = W := by
      refine Z.1.eq_of_same_members E W fun x => (read x).trans ⟨?_, ?_⟩
      · rintro ⟨xv, xr⟩
        exact ((f.s0_l I).mem_l k src dst (h.fixed x xr) wv).mpr xv
      · intro xw
        have xr := small x xw
        exact ⟨((f.s0_l I).mem_l k src dst (h.fixed x xr) wv).mp xw, xr⟩
    exact eq ▸ eC
  · obtain ⟨_, bc, _, _, _⟩ := h.sound_at_ordinal_height_l Z hw oa hC hs hp ρC
    exact bc ▸ wB

/-- 同一缺失子集在原层和第一核中都由真实原生 Σ₁ 程序定义，且两层都省略它。 -/
theoremₛ Ra_c1_d.shared_omitted_subset_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ u d S W, Spred_d I d B D S ∧ Rd_entry_d u p j ∧
      ¬ M.mem W C ∧ ¬ M.mem W B ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c C ρ p W ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω d B ρ u W ∧ Ra_s1_subset_d I ω d B ρ W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨_, _, W, omitted, pC, a, n, F, r, i, iw, e, ew, zero, ha, spec⟩ := hp.2.1
  obtain_dep ⟨u, d, S, src, up, tr⟩ := h.truth_l Z hw oa hC hs hp.1
  have uB := h.range.1.1.input_mem_of_pairMember up
  have small : M.MemberSubset W ρ := fun x xW => ((spec x).mp xW).1
  have empty := Structure.IsSequenceOfLength.empty I zero
  have fn : M.IsSetFunctionFromTo I e e ρ :=
    ⟨empty.2.1, empty.2.2, fun x hx => (zero x hx).elim⟩
  have fnB := fn.mono_target_l I (fun x xr => h.range.1.1.input_mem_of_pairMember (h.fixed x xr))
  have read x : M.mem x W ↔ M.mem x ρ ∧ Ssk_wit_d I ω d B u a i e x :=
    (spec x).trans (and_congr_right fun xr => (tr xr ha iw ew fn).symm)
  refine ⟨u, d, S, W, src, up, omitted, fun wB => omitted (h.low_subset_mem_l Z hw oa hC hs hp wB small),
    ⟨pC, a, n, F, r, i, iw, e, ew, zero, ha, spec⟩,
    ⟨uB, a, n, F, r, i, iw, e, ew, zero, ha, read⟩, ?_⟩
  exact ⟨a, n, F, r, e, e, u, i, ha, ew, fnB, uB, iw, read⟩

/-- 上面的实际省略见证给出第一核第一投影的上界。 -/
theoremₛ Ra_c1_d.projectum_upper_bound_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
      ∃ d S σ, Spred_d (kp_pair_l (ZF.modelsKP Z)) d B D S ∧
        Ra_pr1_d (ZF.modelsKP Z) ω d B σ ∧ M.MemberSubset σ ρ := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨_, d, S, W, src, _, _, omitted, _, _, witness⟩ :=
    h.shared_omitted_subset_l Z hw oa hC hs hp
  obtain_dep ⟨σ, hσ, _⟩ := ra_pr1_exists_l Z hw src (ja_value_trans_l (ZF.models_kpi_l Z) h.level.2.1)
  refine ⟨d, S, σ, src, hσ, ?_⟩
  rcases KP.ordinal_trichotomy_l k hσ.1 hp.1.1 with eq | lt | lt
  · exact eq ▸ (fun _ hx => hx)
  · exact hp.1.1.transitive σ lt
  · exact (hσ.2.2 ρ lt ⟨W, omitted, witness⟩).elim

end YesMetaZFC.SetTheory.InnerModel
