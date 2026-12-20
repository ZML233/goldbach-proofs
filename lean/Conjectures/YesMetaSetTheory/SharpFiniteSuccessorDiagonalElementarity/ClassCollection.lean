import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassModel
import YesMetaZFC.Model.SetTheory.Source.Basic

/-! # 类谓词并类上的一阶收集

全类结构沿用集合谓词结构的对角边编码。把关系原子翻译到背景模型，
用并类成员公式限定量词与收集见证，然后取并类中的共同秩切片。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)

/-- 与 `Spred_d` 的集合关系码一致的类谓词结构。 -/
def lp_predicate_structure_l : Structure.{u} where
  Domain := (lp_model_l Z P π).Domain
  nonempty := (lp_model_l Z P π).nonempty
  mem x y := M.mem x.val y.val ∨ x.val = y.val ∧ P.denote π x.val

noncomputable def lp_class_rel_m :
    {n d : Nat} → Formula 0 n → (Fin k → Term d) → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, v, w => .disj (.mem (s.bind w) (t.bind w))
      (.conj (Formula.extensionalEq (s.bind w) (t.bind w)) (pred_m P v (s.bind w)))
  | _, _, .atom _ h _, _, _ => (Nat.not_lt_zero _ h).elim
  | _, _, .neg f, v, w => .neg (lp_class_rel_m f v w)
  | _, _, .conj f g, v, w => .conj (lp_class_rel_m f v w) (lp_class_rel_m g v w)
  | _, _, .disj f g, v, w => .disj (lp_class_rel_m f v w) (lp_class_rel_m g v w)
  | _, _, .imp f g, v, w => .imp (lp_class_rel_m f v w) (lp_class_rel_m g v w)
  | _, _, .iff f g, v, w => .iff (lp_class_rel_m f v w) (lp_class_rel_m g v w)
  | _, _, .existsE f, v, w => .existsE
      (.conj (lp_m P (fun i => (v i).weaken) .newest)
        (lp_class_rel_m f (fun i => (v i).weaken) (Fin.cases .newest (fun i => (w i).weaken))))
  | _, _, .forallE f, v, w => .forallE
      (.imp (lp_m P (fun i => (v i).weaken) .newest)
        (lp_class_rel_m f (fun i => (v i).weaken) (Fin.cases .newest (fun i => (w i).weaken))))

theoremₛ lp_class_rel_closed_l {n d} (f : Formula 0 n) (cf : f.FreeClosed)
    (v : Fin k → Term d) (w : Fin n → Term d)
    (cv : ∀ i, (v i).freeSupport = []) (cw : ∀ i, (w i).freeSupport = []) :
    (lp_class_rel_m P f v w).FreeClosed := by
  induction f generalizing d with
  | falsum | truth => trivial
  | mem s t =>
    have hs := (Definitional.Term.freeSupport_bind_of_closed w cw s).trans cf.1
    have ht := (Definitional.Term.freeSupport_bind_of_closed w cw t).trans cf.2
    exact ⟨⟨hs, ht⟩, (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨hs, ht⟩,
      pred_m_freeClosed P v _ cv hs⟩
  | atom _ h _ => exact (Nat.not_lt_zero _ h).elim
  | neg f ih => exact ih cf v w cv cw
  | conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    exact ⟨ih cf.1 v w cv cw, jh cf.2 v w cv cw⟩
  | existsE f ih | forallE f ih =>
    have cV (i : Fin k) : (v i).weaken.freeSupport = [] :=
      (Definitional.Term.freeSupport_weaken (v i)).trans (cv i)
    exact ⟨lp_m_freeClosed P _ _ cV rfl, ih cf _ _ cV
      (Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken (w i)).trans (cw i)))⟩

theoremₛ lp_class_rel_sat_l {n d} (f : Formula 0 n) (cf : f.FreeClosed)
    (v : Fin k → Term d) (w : Fin n → Term d)
    (θ : Env M d) (η : Env (lp_predicate_structure_l Z P π) n)
    (hv : (⟨fun i => (v i).eval θ, θ.free⟩ : Env M k) = π)
    (hw : ∀ i, (w i).eval θ = (η.bound i).val) :
    Formula.satisfies θ (lp_class_rel_m P f v w) ↔
      Definitional.Semantics.satisfies Semantics.interpretation η f := by
  induction f generalizing d with
  | falsum | truth => rfl
  | mem s t =>
    have coord (a : Term _) (closed : a.freeSupport = []) :
        (a.bind w).eval θ = (a.eval η).val := by
      cases a with
      | bound i => exact hw i
      | free i => simp at closed
    simp only [lp_class_rel_m, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1, pred_sat_l M,
      hv, coord s cf.1, coord t cf.2, Definitional.Semantics.satisfies, lp_predicate_structure_l]
  | atom _ h _ => exact (Nat.not_lt_zero _ h).elim
  | neg f ih => exact not_congr (ih cf v w θ η hv hw)
  | conj f g ih jh => exact and_congr (ih cf.1 v w θ η hv hw) (jh cf.2 v w θ η hv hw)
  | disj f g ih jh => exact or_congr (ih cf.1 v w θ η hv hw) (jh cf.2 v w θ η hv hw)
  | imp f g ih jh => exact imp_congr (ih cf.1 v w θ η hv hw) (jh cf.2 v w θ η hv hw)
  | iff f g ih jh => exact iff_congr (ih cf.1 v w θ η hv hw) (jh cf.2 v w θ η hv hw)
  | existsE f ih | forallE f ih =>
    have keep (x : M.Domain) :
        (⟨fun i => (v i).weaken.eval (θ.push x), (θ.push x).free⟩ : Env M k) = π := by
      rw [show (θ.push x).free = θ.free from rfl]
      simpa only [Definitional.Term.eval_weaken] using hv
    have guard (x : M.Domain) :
        Formula.satisfies (θ.push x) (lp_m P (fun i => (v i).weaken) .newest) ↔
          Lp_d P π x := by
      rw [lp_sat_l (ZF.modelsKP Z), keep x, Definitional.Term.eval_newest]
    have step (x : (lp_predicate_structure_l Z P π).Domain) :=
      ih cf (fun i => (v i).weaken) (Fin.cases .newest (fun i => (w i).weaken))
        (θ.push x.val) (η.push x) (keep x.val)
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken θ x.val (w i)).trans (hw i)))
    first
    | simp only [lp_class_rel_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard,
        Definitional.Semantics.satisfies]
      exact ⟨fun ⟨x, hx, sat⟩ => ⟨⟨x, hx⟩, (step ⟨x, hx⟩).mp sat⟩,
        fun ⟨x, sat⟩ => ⟨x.val, x.property, (step x).mpr sat⟩⟩
    | simp only [lp_class_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard,
        Definitional.Semantics.satisfies]
      exact ⟨fun all x => (step x).mp (all x.val x.property),
        fun all x hx => (step ⟨x, hx⟩).mpr (all ⟨x, hx⟩)⟩

/-- 对全类谓词语言中的任意一阶全定义关系，实际收集见证的集合属于 Jensen 并类。 -/
theoremₛ lp_predicate_collection_l {m} (p : BinarySchema m)
    (η : Env (lp_predicate_structure_l Z P π) m) (D : (lp_model_l Z P π).Domain)
    (total : ∀ x : (lp_predicate_structure_l Z P π).Domain,
      M.mem x.val D.val → ∃ y, p.denote η x y) :
    ∃ B : (lp_model_l Z P π).Domain,
      ∀ x : (lp_predicate_structure_l Z P π).Domain, M.mem x.val D.val →
        ∃ y : (lp_predicate_structure_l Z P π).Domain, M.mem y.val B.val ∧ p.denote η x y := by
  let S := lp_predicate_structure_l Z P π
  let θ : Env M (m + k) := ⟨Fin.addCases (fun i => (η.bound i).val) π.bound, π.free⟩
  let v (i : Fin k) : Term (m + k + 2) := .bound ((i.natAdd m).succ.succ)
  let w : Fin (m + 2) → Term (m + k + 2) :=
    Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound ((i.castAdd k).succ.succ)))
  let f := source_core_l p.code.erase
  let q := lp_class_rel_m P f v w
  let g := lp_m P v .newest
  have cq : q.FreeClosed :=
    lp_class_rel_closed_l P f (source_core_closed_l _ p.code.closed) v w
      (fun _ => rfl) (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have cg : g.FreeClosed := lp_m_freeClosed P v _ (fun _ => rfl) rfl
  let ψ : BinarySchema (m + k) := ⟨closedₛ[⟨cg, cq⟩] .conj g q⟩
  have params (x y : M.Domain) :
      (⟨fun i => (v i).eval ((θ.push x).push y), ((θ.push x).push y).free⟩ : Env M k) = π := by
    change (⟨fun i => θ.bound (i.natAdd m), θ.free⟩ : Env M k) = ⟨π.bound, π.free⟩
    rw [Env.mk.injEq]
    refine ⟨funext fun i => ?_, rfl⟩
    change Fin.addCases (fun j : Fin m => (η.bound j).val) π.bound (i.natAdd m) = π.bound i
    exact Fin.addCases_right i
  have sat (x y : M.Domain) : ψ.denote θ x y ↔
      Lp_d P π y ∧ Formula.satisfies ((θ.push x).push y) q := by
    simp only [ψ, g, schema_eval, Formula.satisfies_conj_iff, lp_sat_l (ZF.modelsKP Z),
      params, Definitional.Term.eval_newest]
  have read (x y : S.Domain) :
      Formula.satisfies ((θ.push x.val).push y.val) q ↔ p.denote η x y := by
    have coords : ∀ i, (w i).eval ((θ.push x.val).push y.val) = (((η.push x).push y).bound i).val := by
      refine Fin.cases rfl (Fin.cases rfl (fun i => ?_))
      change Fin.addCases (fun j : Fin m => (η.bound j).val) π.bound (i.castAdd k) = (η.bound i).val
      exact Fin.addCases_left i
    exact (lp_class_rel_sat_l Z P π f (source_core_closed_l _ p.code.closed) v w _
      ((η.push x).push y) (params x.val y.val) coords).trans
      ((source_core_sat_l p.code.erase ((η.push x).push y)).trans (BinarySchema.denote_iff p η x y).symm)
  obtain_dep ⟨A, pool⟩ := ZF.collection_exists_d Z ψ θ D.val (by
    intro a ad
    let x : S.Domain := ⟨a, lp_transitive_l (ZF.models_kpi_l Z) D.property ad⟩
    obtain ⟨y, hy⟩ := total x ad
    exact ⟨y.val, (sat a y.val).mpr ⟨y.property, (read x y).mpr hy⟩⟩)
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨r, V, rank, av⟩ := ZF.v_cover_l I Z A
  obtain_dep ⟨B, hB, cut⟩ := lp_rank_cut_l Z (φ := P) (ρ := π) rank
  refine ⟨⟨B, hB⟩, fun x xd => ?_⟩
  obtain_dep ⟨b, ba, test⟩ := pool x.val xd
  obtain ⟨hb, hq⟩ := (sat x.val b).mp test
  let y : S.Domain := ⟨b, hb⟩
  exact ⟨y, (cut b).mpr ⟨v_transitive_l I rank A av b ba, hb⟩, (read x y).mp hq⟩

end YesMetaZFC.SetTheory.InnerModel
