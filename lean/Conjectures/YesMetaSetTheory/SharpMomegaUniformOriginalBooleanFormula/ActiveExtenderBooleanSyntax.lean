import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalBooleanFormula.ActiveExtenderNumberedRows
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 原活跃三元原子的有限布尔语法

一棵语法树的每个扩张子原子都指定同一编号表的一行。被动有界叶子保留自身
的含义，布尔节点按原结构核验。整棵树只读取同一个正索引集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

inductive MomegaExtenderBoolean (m d : Nat) where
  | atom : Fin m → MomegaExtenderBoolean m d
  | passive (φ : Formula 1 d) : Pr_delta_d φ → φ.FreeClosed → MomegaExtenderBoolean m d
  | neg : MomegaExtenderBoolean m d → MomegaExtenderBoolean m d
  | conj : MomegaExtenderBoolean m d → MomegaExtenderBoolean m d → MomegaExtenderBoolean m d
  | disj : MomegaExtenderBoolean m d → MomegaExtenderBoolean m d → MomegaExtenderBoolean m d

noncomputable def MomegaExtenderBoolean.holds {m d} (ρ : Env M d) (bit : Fin m → Prop) :
    MomegaExtenderBoolean m d → Prop
  | .atom i => bit i
  | .passive φ _ _ => Formula.satisfies ρ φ
  | .neg p => ¬ holds ρ bit p
  | .conj p q => holds ρ bit p ∧ holds ρ bit q
  | .disj p q => holds ρ bit p ∨ holds ρ bit q

theoremₛ MomegaExtenderBoolean.holds_congr_l {m d} (p : MomegaExtenderBoolean m d)
    (ρ : Env M d) {a b : Fin m → Prop} (same : ∀ i, a i ↔ b i) :
    MomegaExtenderBoolean.holds ρ a p ↔ MomegaExtenderBoolean.holds ρ b p := by
  induction p with
  | atom i => exact same i
  | passive => exact Iff.rfl
  | neg p ih => exact not_congr ih
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

noncomputable def MomegaExtenderBoolean.compile {m d e} (arg : Fin d → Fin e)
    (n Pos : Term e) : MomegaExtenderBoolean m d → Formula 1 e
  | .atom i => pr_base_m (momega_numbered_probe_m i.val n (.mem .newest Pos.weaken))
  | .passive φ _ _ => φ.bind (fun j => .bound (arg j))
  | .neg p => .neg (compile arg n Pos p)
  | .conj p q => .conj (compile arg n Pos p) (compile arg n Pos q)
  | .disj p q => .disj (compile arg n Pos p) (compile arg n Pos q)

theoremₛ MomegaExtenderBoolean.compile_delta_l {m d e} (p : MomegaExtenderBoolean m d)
    (arg : Fin d → Fin e) (n Pos : Term e) :
    Pr_delta_d (MomegaExtenderBoolean.compile arg n Pos p) := by
  induction p with
  | atom i => exact .pure (momega_numbered_probe_delta_l i.val n (.mem ..))
  | passive φ delta closed => exact delta.bind_l _
  | neg p ih => exact .neg ih
  | conj p q hp hq => exact .conj hp hq
  | disj p q hp hq => exact .disj hp hq

theoremₛ MomegaExtenderBoolean.compile_closed_l {m d e} (p : MomegaExtenderBoolean m d)
    (arg : Fin d → Fin e) (n Pos : Term e) (hn : n.freeSupport = []) (hp : Pos.freeSupport = []) :
    (MomegaExtenderBoolean.compile arg n Pos p).FreeClosed := by
  induction p with
  | atom i =>
    exact pr_base_closed_l _ (momega_numbered_probe_closed_l i.val n hn
      ⟨rfl, (Definitional.Term.freeSupport_weaken Pos).trans hp⟩)
  | passive φ delta closed =>
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed (fun j => .bound (arg j))
      (fun _ => rfl) φ).mpr closed
  | neg p ih => exact ih
  | conj p q hp hq => exact ⟨hp, hq⟩
  | disj p q hp hq => exact ⟨hp, hq⟩

theoremₛ MomegaExtenderBoolean.compile_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tx : M.TransitiveSet X) {m d e}
    (p : MomegaExtenderBoolean m d) (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) e)
    (arg : Fin d → Fin e) (n Pos : Term e) :
    Formula.satisfies ρ (MomegaExtenderBoolean.compile arg n Pos p) ↔
      MomegaExtenderBoolean.holds (ρ.reindex arg)
        (fun j => ∃ i, M.mem i (n.eval ρ).val ∧ Num_d j.val i ∧ M.mem i (Pos.eval ρ).val) p := by
  induction p with
  | atom i =>
    let test : Formula 1 (e + 1) := .mem .newest Pos.weaken
    change Formula.satisfies ρ (pr_base_m (momega_numbered_probe_m i.val n test)) ↔ _
    rw [pr_base_sat_l (kp_pair_l k) k hs tx ρ _ (momega_numbered_probe_delta_l i.val n (.mem ..))]
    simp only [momega_numbered_probe_sat_l k.1, test, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken, pr_eval_l (kp_pair_l k) (hs := hs),
      MomegaExtenderBoolean.holds]
  | passive φ delta closed => exact Formula.satisfies_bind ρ (fun j => .bound (arg j)) φ
  | neg p ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr ih)
  | conj p q hp hq => exact (Formula.satisfies_conj_iff ..).trans (and_congr hp hq)
  | disj p q hp hq => exact (Formula.satisfies_disj_iff ..).trans (or_congr hp hq)

end YesMetaZFC.SetTheory.InnerModel
