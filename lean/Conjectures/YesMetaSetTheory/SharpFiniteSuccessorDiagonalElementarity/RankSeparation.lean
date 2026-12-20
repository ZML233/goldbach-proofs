import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassModel
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 类谓词秩切片上的一阶分离

秩切片及其谓词迹都属于 Jensen 并类。用并类的纯 ZF 构造切片的带谓词结构码，
再按该码相对化任意有限参数公式，得到并类内的实际分离集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 公式的量词在秩切片中解释。自由参数可为切片的任意有限元组，公式可含不限于
    有界量词的子式。谓词迹与关系码均由并类中的集合给出。 -/
theoremₛ lp_rank_predicate_separation_l {n : Nat} (P : UnarySchema n) (π : Env M n)
    {r V : M.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r V)
    (D : (lp_model_l Z P π).Domain) (dV : M.mem D.val V) :
    let N := lp_model_l Z P π
    let I := kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π)))
    ∃ (U T c R : N.Domain) (spec : Spred_d I c U T R),
      (∀ x : N.Domain, N.mem x U ↔ M.mem x.val V) ∧
      (∀ x : N.Domain, N.mem x T ↔ N.mem x U ∧ P.denote π x.val) ∧
      ∀ {m} (p : UnarySchema m) (η : Env (smdl_structure_l I (R := R) spec.1.2.1) m),
        ∃ E : N.Domain, ∀ x : N.Domain, N.mem x E ↔
          N.mem x D ∧ ∃ hx : N.mem x U, p.denote η ⟨x, hx⟩ := by
  let N := lp_model_l Z P π
  let zf : N.Models ZF := lp_model_zf_l Z (φ := P) (ρ := π)
  let I := kp_pair_l (ZF.modelsKP zf)
  obtain_dep ⟨u, hu, cut⟩ := lp_rank_cut_l Z (φ := P) (ρ := π) rank
  let U : N.Domain := ⟨u, hu⟩
  have cutU (x : N.Domain) : N.mem x U ↔ M.mem x.val V :=
    (cut x.val).trans (and_iff_left x.property)
  obtain_dep ⟨t, ht, trace⟩ := lp_predicate_trace_l (ZF.models_kpi_l Z) (φ := P) (ρ := π) hu
  let T : N.Domain := ⟨t, ht⟩
  have cutT (x : N.Domain) : N.mem x T ↔ N.mem x U ∧ P.denote π x.val := trace x.val
  obtain_dep ⟨c, R, spec⟩ := spred_exists_l I zf ⟨D, (cutU D).mpr dV⟩ (fun x hx => ((cutT x).mp hx).1)
  refine ⟨U, T, c, R, spec, cutU, cutT, ?_⟩
  intro m p η
  let S := smdl_structure_l I (R := R) spec.1.2.1
  let ρ : Env N (m + 2) := ((image_env_l (M := S) (N := N) Subtype.val η).push R).push U
  let slots : Fin (m + 1) → Term (m + 3) :=
    Fin.cases .newest (fun i => .bound ⟨i.val + 3, by omega⟩)
  let q := rr_rel_m kpair_convention_l p.code.erase (.bound 1) (.bound 2) slots
  have cq : q.FreeClosed := rr_rel_closed_l kpair_convention_l p.code.erase p.code.closed
    (.bound 1) (.bound 2) slots rfl rfl (Fin.cases rfl (fun _ => rfl))
  let ψ : UnarySchema (m + 2) := ⟨closedₛ[cq] q⟩
  obtain ⟨E, cutE⟩ := ZF.separation_exists_d zf ψ ρ D
  refine ⟨E, fun x => (cutE x).trans (and_congr_right fun xd => ?_)⟩
  have xu : N.mem x U := (cutU x).mpr (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank D.val dV x.val xd)
  have read (hx : N.mem x U) : ψ.denote ρ x ↔ p.denote η ⟨x, hx⟩ := by
    refine (UnarySchema.read_open q cq ρ x).trans ?_
    exact (rr_rel_sat_l I spec.1.2.1 p.code.erase p.code.closed (η.push ⟨x, hx⟩) (ρ.push x)
      (.bound 1) (.bound 2) slots rfl rfl (Fin.cases rfl (fun _ => rfl))).trans
      (UnarySchema.denote_iff p η ⟨x, hx⟩).symm
  constructor
  · intro h
    exact ⟨xu, (read xu).mp h⟩
  · intro h
    obtain ⟨hx, sat⟩ := h
    exact (read hx).mpr sat

end YesMetaZFC.SetTheory.InnerModel
