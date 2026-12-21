import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.ClassExpandedLanguage
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax

/-! # 带谓词集合结构的内部公式还原 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

private def jpdef_eq_atom_m {d} (i j : Fin d) : LpExpandedFormula d :=
  .atom .equal (Nat.zero_lt_succ 0) (Definitional.TermVector.ofFn (Fin.cases (.bound i) (fun _ => .bound j)))

private def jpdef_mark_atom_m {d} (i : Fin d) : LpExpandedFormula d :=
  .atom .predicate (Nat.zero_lt_succ 0) (Definitional.TermVector.singleton (.bound i))

private theorem jpdef_eq_atom_closed_l {d} (i j : Fin d) : (jpdef_eq_atom_m i j).FreeClosed := by
  intro t
  change ((Definitional.TermVector.ofFn
    (Fin.cases (.bound i) (fun _ => .bound j))).get t).freeSupport = []
  rw [Definitional.TermVector.get_ofFn]
  exact Fin.cases rfl (fun _ => rfl) t

private theorem jpdef_mark_atom_closed_l {d} (i : Fin d) : (jpdef_mark_atom_m i).FreeClosed := by
  intro t
  have ht : t = 0 := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ t.isLt) (Nat.zero_le _))
  subst t
  rfl

private theorem jpdef_mark_atom_sat_l {A : Structure.{u}} (Q : A.Domain → Prop) {d}
    (ρ : Env A d) (i : Fin d) :
    lp_expanded_satisfies_l Q ρ (jpdef_mark_atom_m i) ↔ Q (ρ.bound i) := by
  change (∃ e : A = A, Q (cast (congrArg (fun S : Structure.{u} => S.Domain) e)
    (ρ.bound i))) ↔ Q (ρ.bound i)
  constructor
  · rintro ⟨e, h⟩
    simpa only [cast_eq] using h
  · exact fun h => ⟨rfl, h⟩

variable {M : Structure.{u}} (Z : M.Models ZF)
variable {U T : M.Domain} (ne : Nonempty {x : M.Domain // M.mem x U})


/-- 在外部良基背景下还原合法程序的任一根行及其全部赋值。
    关系指令读回原隶属与标记自环，等号指令读回对象相等。 -/
theoremₛ jpdef_program_formula_l (wf : WellFounded M.mem) {ω c R E F n r : M.Domain}
    (hw : M.IsOmega ω) (spec : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R) (space : M.IsFunctionSpace ((kp_pair_l (ZF.modelsKP Z))) E ω U)
    (program : Sfm_d ((kp_pair_l (ZF.modelsKP Z))) ω n F) (root : M.mem r n) :
    ∃ (d : Nat) (v : Fin d → M.Domain) (φ : LpExpandedFormula d),
      (∀ i, M.mem (v i) ω) ∧ φ.FreeClosed ∧
      ∀ f, M.mem f E → ∀ ρ : Env ((rt_model_l (M := M) U ne)) d,
        (∀ i, M.PairMember ((kp_pair_l (ZF.modelsKP Z))) (v i) (ρ.bound i).val f) →
        (Ssat_d ((kp_pair_l (ZF.modelsKP Z))) U R E F n r f ↔ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ φ) := by
  classical
  let K := ZF.modelsKP Z
  obtain_dep ⟨b, hb, bound⟩ := sbound_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z hw program
  obtain_dep ⟨d, hd⟩ := std_of_acc_l K hw (wf.apply b) hb
  obtain_dep ⟨v, numeral⟩ := Classical.axiomOfChoice (fun i : Fin d => num_exists_l K i.val)
  have injective : Function.Injective v := fun i j eq =>
    Fin.ext (num_injective_l K (numeral i) (eq.symm ▸ numeral j))
  have inOmega (i : Fin d) := num_mem_l Z.1 hw (numeral i)
  have coord (i : M.Domain) (hi : M.mem i b) : ∃ k, v k = i := by
    obtain_dep ⟨k, hk⟩ := (num_members_l Z.1 hd).mp hi
    exact ⟨k, num_unique_l Z.1 (numeral k) hk⟩
  obtain_dep ⟨H, eval⟩ := seval_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z U R E F program.2.1.1
  have decode (r : M.Domain) (hr : M.mem r n) : ∃ φ : LpExpandedFormula d,
      φ.FreeClosed ∧ ∀ f, M.mem f E → ∀ ρ : Env ((rt_model_l (M := M) U ne)) d,
        (∀ i, M.PairMember ((kp_pair_l (ZF.modelsKP Z))) (v i) (ρ.bound i).val f) →
        (Ssat_d ((kp_pair_l (ZF.modelsKP Z))) U R E F n r f ↔ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ φ) := by
    induction r using wf.induction with
    | h r ih =>
      obtain_dep ⟨a, row⟩ := (program.2.1.2.2 r).mp hr
      have below x (hx : M.mem x r) := program.2.1.1.transitive r hr x hx
      rcases program.2.2 r a row with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
      · obtain ⟨i, rfl⟩ := coord i (bound.operands_l ((kp_pair_l (ZF.modelsKP Z))) row op).1
        obtain ⟨j, rfl⟩ := coord j (bound.operands_l ((kp_pair_l (ZF.modelsKP Z))) row op).2
        refine ⟨.disj (.mem (.bound i) (.bound j)) (.conj (jpdef_eq_atom_m i j) (jpdef_mark_atom_m i)),
          ⟨⟨rfl, rfl⟩, jpdef_eq_atom_closed_l i j, jpdef_mark_atom_closed_l i⟩, fun f hf ρ p => ?_⟩
        refine (ssat_rel_l ((kp_pair_l (ZF.modelsKP Z))) Z program eval row op space hf (p i) (p j)).trans ?_
        let x := ρ.bound i
        let y := ρ.bound j
        have convert :
            (M.mem x.val y.val ∨ x.val = y.val ∧ M.mem x.val T) ↔
              (M.mem x.val y.val ∨ x = y ∧ M.mem x.val T) :=
          or_congr Iff.rfl (and_congr ⟨Subtype.ext, congrArg Subtype.val⟩ Iff.rfl)
        have rel : M.PairMember ((kp_pair_l (ZF.modelsKP Z))) x.val y.val R ↔ M.mem x.val y.val ∨ x = y ∧ M.mem x.val T :=
          (spec.2.2 x.val y.val).trans
            ⟨fun h => convert.mp h.2.2, fun h => ⟨x.property, y.property, convert.mpr h⟩⟩
        refine rel.trans ?_
        change (M.mem x.val y.val ∨ x = y ∧ M.mem x.val T) ↔
          (M.mem x.val y.val ∨ x = y ∧ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ (jpdef_mark_atom_m i))
        exact or_congr Iff.rfl (and_congr Iff.rfl (jpdef_mark_atom_sat_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) ρ i).symm)
      · obtain ⟨i, rfl⟩ := coord i (bound.operands_l ((kp_pair_l (ZF.modelsKP Z))) row op).1
        obtain ⟨j, rfl⟩ := coord j (bound.operands_l ((kp_pair_l (ZF.modelsKP Z))) row op).2
        refine ⟨jpdef_eq_atom_m i j, jpdef_eq_atom_closed_l i j, fun f hf ρ p => ?_⟩
        refine (ssat_eq_l ((kp_pair_l (ZF.modelsKP Z))) Z program eval row op space hf (p i) (p j)).trans ?_
        change (ρ.bound i).val = (ρ.bound j).val ↔ ρ.bound i = ρ.bound j
        exact ⟨Subtype.ext, congrArg Subtype.val⟩
      · obtain_dep ⟨φ, hφ, readφ⟩ := ih i hi (below i hi)
        obtain_dep ⟨ψ, hψ, readψ⟩ := ih j hj (below j hj)
        refine ⟨.neg (.disj φ ψ), ⟨hφ, hψ⟩, fun f hf ρ p => ?_⟩
        exact (ssat_nor_l ((kp_pair_l (ZF.modelsKP Z))) Z program eval row op hf).trans
          (not_congr (or_congr (readφ f hf ρ p) (readψ f hf ρ p)))
      · obtain ⟨i, rfl⟩ := coord i (bound.operands_l ((kp_pair_l (ZF.modelsKP Z))) row op).1
        obtain_dep ⟨φ, hφ, read⟩ := ih j hj (below j hj)
        let s (k : Fin d) : Term (d + 1) := if k = i then .newest else .bound k.succ
        have closed (k : Fin d) : (s k).freeSupport = [] := by simp [s, apply_ite]
        refine ⟨.existsE (φ.bind s),
          (Definitional.Formula.freeClosed_bind_iff_of_closed s closed φ).mpr hφ,
          fun f hf ρ p => ?_⟩
        have fn := (space f).mp hf
        have pull (x : ((rt_model_l (M := M) U ne)).Domain) (g : M.Domain) (upd : Senv_update_d ((kp_pair_l (ZF.modelsKP Z))) f (v i) x.val g) :
            Ssat_d ((kp_pair_l (ZF.modelsKP Z))) U R E F n j g ↔ lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push x) (φ.bind s) := by
          simp only [lp_expanded_satisfies_l, Definitional.Semantics.satisfies_bind]
          apply read g ((space g).mpr (upd.function_l ((kp_pair_l (ZF.modelsKP Z))) fn (inOmega i) x.property))
          intro k
          by_cases eq : k = i
          · subst k
            simp only [Definitional.Env.substitute, s]
            exact (upd.2 (v i) x.val).mpr (Or.inl ⟨rfl, rfl⟩)
          · simp only [Definitional.Env.substitute, s, ite_eq_right eq]
            exact (upd.2 (v k) (ρ.bound k).val).mpr (Or.inr ⟨fun h => eq (injective h), p k⟩)
        refine (ssat_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z program eval row op hf).trans ?_
        change _ ↔ ∃ x : ((rt_model_l (M := M) U ne)).Domain, lp_expanded_satisfies_l ((fun x : ((rt_model_l (M := M) U ne)).Domain => M.mem x.val T)) (ρ.push x) (φ.bind s)
        refine ⟨fun ⟨x, g, hx, upd, truth⟩ => ⟨⟨x, hx⟩, (pull ⟨x, hx⟩ g upd).mp truth⟩, ?_⟩
        rintro ⟨x, truth⟩
        obtain_dep ⟨g, upd, _⟩ := senv_update_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z fn (inOmega i) x.property
        exact ⟨x.val, g, x.property, upd, (pull x g upd).mpr truth⟩
  obtain_dep ⟨φ, closed, truth⟩ := decode r root
  exact ⟨d, v, φ, inOmega, closed, truth⟩

end YesMetaZFC.SetTheory.InnerModel
