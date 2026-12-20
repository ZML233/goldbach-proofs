import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta

/-! # Jensen 层中的有界谓词分离

在层内选一个覆盖参数和被分离集合的传递界。谓词在这个界上的迹是层内参数，
由此可将带谓词的有界式译为普通有界式并在同一层取分离集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ ja_predicate_separation_l (Z : M.Models ZF) {A a C B c R D}
    (oa : M.IsOrdinal a) (lev : Ja_value_d A a C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ t, M.mem t C → (M.mem t A ↔ M.mem t B))
    (hD : M.mem D C) {n} {p : Formula 1 (n + 1)}
    (dp : Pr_delta_d p) (cp : p.FreeClosed)
    (σ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n) :
    ∃ E, M.mem E C ∧ ∀ x : {t // M.mem t C},
      M.mem x.val E ↔ M.mem x.val D ∧ Formula.satisfies (σ.push x) p := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have cl := ja_value_closed_l K oa lev
  have tr := ja_value_trans_l K lev
  obtain_dep ⟨T, tC, tT, dT⟩ := ja_transitive_enclosure_l Z lev hD
  obtain_dep ⟨U, uC, tU, tu, params⟩ := rd_finite_enclosed_l k cl.1 tC tT
    (List.ofFn fun i => (σ.bound i).val) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ja_transitive_enclosure_l Z lev (σ.bound i).property)
  obtain ⟨P, cut⟩ := ra_cut_exists_l k A U
  have pC := cl.2 U uC P cut
  have mark t (ht : M.mem t U) : M.mem t B ↔ M.mem t P :=
    (same t (tr U uC t ht)).symm.trans
      (((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht)).symm
  let slot : Fin (n + 1) → Fin (n + 2) := Fin.cases 0 (fun i => i.succ.succ)
  obtain_dep ⟨q, dq, cq, read⟩ := pr_trace_delta_l I dp cp slot (.bound 1) rfl
  let ψ : Delta0UnarySchema (n + 1) := { code := closedₛ[cq] q, delta0 := dq.of_open_l cq }
  let η : Env M (n + 1) := (pr_env_l I (hs := hs) σ).push P
  obtain_dep ⟨E, eC, sep⟩ := ja_separation_l Z oa lev hD ψ η
    (Fin.cases pC (fun i => (σ.bound i).property))
  refine ⟨E, eC, fun x => (sep x.val).trans (and_congr_right fun xd => ?_)⟩
  have xU := tU D (tu D dT) x.val xd
  have sameArgs : ∀ i, ((σ.push x).bound i).val = (η.push x.val).bound (slot i) ∧
      M.mem ((σ.push x).bound i).val U :=
    Fin.cases ⟨rfl, xU⟩ (fun i => ⟨rfl, params _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩)
  simpa only [ψ, schema_read] using (read k hs tr tU (σ.push x) (η.push x.val) sameArgs mark).symm

end YesMetaZFC.SetTheory.InnerModel
