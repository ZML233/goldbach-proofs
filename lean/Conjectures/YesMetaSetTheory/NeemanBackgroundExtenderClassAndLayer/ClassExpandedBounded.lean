import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassExpandedLanguage
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

/-! # 类谓词扩展语言的有界公式

有界量词在纯隶属载体中解释。对角编码中的有界量词
同时检验实际成员关系，等号则用两个有界的纯隶属包含式读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u

def lp_expanded_forallMem_m {n : Nat} (s : Term n) (f : LpExpandedFormula (n + 1)) :
    LpExpandedFormula n :=
  .forallE (.imp (.mem .newest s.weaken) f)

def lp_expanded_existsMem_m {n : Nat} (s : Term n) (f : LpExpandedFormula (n + 1)) :
    LpExpandedFormula n :=
  .existsE (.conj (.mem .newest s.weaken) f)

inductive LpExpandedDelta0 : {n : Nat} → LpExpandedFormula n → Prop where
  | falsum {n : Nat} : LpExpandedDelta0 (.falsum : LpExpandedFormula n)
  | truth {n : Nat} : LpExpandedDelta0 (.truth : LpExpandedFormula n)
  | mem {n : Nat} (s t : Term n) : LpExpandedDelta0 (.mem s t)
  | atom {n : Nat} (r : LpExpandedAtom) (stage : lp_expanded_signature.stage r < 1)
      (args : Definitional.TermVector (lp_expanded_signature.arity r) n) :
      LpExpandedDelta0 (.atom r stage args)
  | neg {n : Nat} {f : LpExpandedFormula n} : LpExpandedDelta0 f → LpExpandedDelta0 (.neg f)
  | conj {n : Nat} {f g : LpExpandedFormula n} :
      LpExpandedDelta0 f → LpExpandedDelta0 g → LpExpandedDelta0 (.conj f g)
  | disj {n : Nat} {f g : LpExpandedFormula n} :
      LpExpandedDelta0 f → LpExpandedDelta0 g → LpExpandedDelta0 (.disj f g)
  | imp {n : Nat} {f g : LpExpandedFormula n} :
      LpExpandedDelta0 f → LpExpandedDelta0 g → LpExpandedDelta0 (.imp f g)
  | iff {n : Nat} {f g : LpExpandedFormula n} :
      LpExpandedDelta0 f → LpExpandedDelta0 g → LpExpandedDelta0 (.iff f g)
  | forallMem {n : Nat} (s : Term n) {f : LpExpandedFormula (n + 1)} :
      LpExpandedDelta0 f → LpExpandedDelta0 (lp_expanded_forallMem_m s f)
  | existsMem {n : Nat} (s : Term n) {f : LpExpandedFormula (n + 1)} :
      LpExpandedDelta0 f → LpExpandedDelta0 (lp_expanded_existsMem_m s f)

private def lp_bounded_mem_m {n : Nat} (s t : Term n) : Formula 1 n :=
  lp_expanded_to_diagonal_m (.mem s t)

private theorem lp_bounded_mem_delta_l {n : Nat} (s t : Term n) :
    (lp_bounded_mem_m s t).IsDelta0 :=
  .conj (.mem s t) (.neg (.mem t s))

private def lp_diagonal_forallMem_m {n : Nat} (s : Term n) (g : Formula 1 (n + 1)) :
    Formula 1 n :=
  Formula.forallMem s (.imp (lp_bounded_mem_m .newest s.weaken) g)

private def lp_diagonal_existsMem_m {n : Nat} (s : Term n) (g : Formula 1 (n + 1)) :
    Formula 1 n :=
  Formula.existsMem s (.conj (lp_bounded_mem_m .newest s.weaken) g)

private theorem lp_diagonal_env_push_l {A : Structure.{u}} (Q : A.Domain → Prop)
    {n : Nat} (ρ : Env A n) (x : A.Domain) :
    lp_expanded_diagonal_env_l Q (ρ.push x) = (lp_expanded_diagonal_env_l Q ρ).push x :=
  rfl

section Decoding

variable {A : Structure.{u}} (Q : A.Domain → Prop)
variable (asymm : ∀ x y : A.Domain, A.mem x y → ¬ A.mem y x) (ext : Extensional A)

include asymm ext in
private theorem lp_diagonal_bound_read_l {n : Nat} (ρ : Env A n) (s : Term n) (x : A.Domain) :
    Formula.satisfies ((lp_expanded_diagonal_env_l Q ρ).push x)
        (lp_bounded_mem_m .newest s.weaken) ↔ A.mem x (s.eval ρ) := by
  have read := lp_expanded_to_diagonal_sat_l Q asymm ext (.mem .newest s.weaken) (ρ.push x)
  change Formula.satisfies ((lp_expanded_diagonal_env_l Q ρ).push x)
      (lp_bounded_mem_m .newest s.weaken) ↔
    A.mem (Definitional.Term.eval (ρ.push x) .newest)
      (Definitional.Term.eval (ρ.push x) s.weaken) at read
  simpa only [Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using read

private theorem lp_diagonal_bound_mem_l {n : Nat} (ρ : Env A n) (s : Term n) (x : A.Domain)
    (h : A.mem x (s.eval ρ)) :
    (lp_predicate_expansion_l A Q).mem x (s.eval (lp_expanded_diagonal_env_l Q ρ)) := by
  have eval : s.eval (lp_expanded_diagonal_env_l Q ρ) = s.eval ρ := by
    cases s <;> rfl
  exact Or.inl (by simpa only [eval] using h)

include asymm ext in
private theorem lp_diagonal_forallMem_sat_l {n : Nat}
    (ρ : Env A n) (s : Term n) (g : Formula 1 (n + 1)) :
    Formula.satisfies (lp_expanded_diagonal_env_l Q ρ) (lp_diagonal_forallMem_m s g) ↔
      ∀ x : A.Domain, A.mem x (s.eval ρ) →
        Formula.satisfies ((lp_expanded_diagonal_env_l Q ρ).push x) g := by
  simp only [lp_diagonal_forallMem_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff]
  constructor
  · intro h x hx
    exact h x (lp_diagonal_bound_mem_l Q ρ s x hx)
      ((lp_diagonal_bound_read_l Q asymm ext ρ s x).mpr hx)
  · intro h x _ hx
    exact h x ((lp_diagonal_bound_read_l Q asymm ext ρ s x).mp hx)

include asymm ext in
private theorem lp_diagonal_existsMem_sat_l {n : Nat}
    (ρ : Env A n) (s : Term n) (g : Formula 1 (n + 1)) :
    Formula.satisfies (lp_expanded_diagonal_env_l Q ρ) (lp_diagonal_existsMem_m s g) ↔
      ∃ x : A.Domain, A.mem x (s.eval ρ) ∧
        Formula.satisfies ((lp_expanded_diagonal_env_l Q ρ).push x) g := by
  simp only [lp_diagonal_existsMem_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨x, _, hx, h⟩
    exact ⟨x, (lp_diagonal_bound_read_l Q asymm ext ρ s x).mp hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, lp_diagonal_bound_mem_l Q ρ s x hx,
      (lp_diagonal_bound_read_l Q asymm ext ρ s x).mpr hx, h⟩

end Decoding

private def lp_bounded_equal_m {n : Nat} (s t : Term n) : Formula 1 n :=
  .conj (lp_diagonal_forallMem_m s (lp_bounded_mem_m .newest t.weaken))
        (lp_diagonal_forallMem_m t (lp_bounded_mem_m .newest s.weaken))

private theorem lp_bounded_equal_delta_l {n : Nat} (s t : Term n) :
    (lp_bounded_equal_m s t).IsDelta0 :=
  .conj (.forallMem s (.imp (lp_bounded_mem_delta_l _ _) (lp_bounded_mem_delta_l _ _)))
        (.forallMem t (.imp (lp_bounded_mem_delta_l _ _) (lp_bounded_mem_delta_l _ _)))

private theorem lp_bounded_equal_sat_l {A : Structure.{u}} (Q : A.Domain → Prop)
    (asymm : ∀ x y : A.Domain, A.mem x y → ¬ A.mem y x) (ext : Extensional A)
    {n : Nat} (ρ : Env A n) (s t : Term n) :
    Formula.satisfies (lp_expanded_diagonal_env_l Q ρ) (lp_bounded_equal_m s t) ↔
      s.eval ρ = t.eval ρ := by
  simp only [lp_bounded_equal_m, Formula.satisfies_conj_iff,
    lp_diagonal_forallMem_sat_l Q asymm ext, lp_diagonal_bound_read_l Q asymm ext]
  constructor
  · rintro ⟨forward, reverse⟩
    exact ext.eq_of_same_members _ _ fun x => ⟨forward x, reverse x⟩
  · intro h
    rw [h]
    exact ⟨fun _ hm => hm, fun _ hm => hm⟩

/-- 有界扩展公式有同样有界的对角编码，其解释统一于任意满足条件的载体。 -/
theoremₛ lp_expanded_bounded_encoding_l {n : Nat} {f : LpExpandedFormula n}
    (h : LpExpandedDelta0 f) :
    ∃ g : Formula 1 n, g.IsDelta0 ∧
      ∀ (A : Structure.{u}) (Q : A.Domain → Prop)
        (asymm : ∀ x y : A.Domain, A.mem x y → ¬ A.mem y x)
        (ext : Extensional A) (ρ : Env A n),
        Formula.satisfies (lp_expanded_diagonal_env_l Q ρ) g ↔ lp_expanded_satisfies_l Q ρ f := by
  induction h with
  | falsum => exact ⟨.falsum, .falsum, fun _ _ _ _ _ => Iff.rfl⟩
  | truth => exact ⟨.truth, .truth, fun _ _ _ _ _ => Iff.rfl⟩
  | mem s t =>
    exact ⟨lp_bounded_mem_m s t, lp_bounded_mem_delta_l s t, fun _ Q asymm ext ρ =>
      lp_expanded_to_diagonal_sat_l Q asymm ext (.mem s t) ρ⟩
  | atom r stage args =>
    cases r with
    | predicate =>
      exact ⟨.mem (args 0) (args 0), .mem (args 0) (args 0), fun _ Q asymm ext ρ =>
        lp_expanded_to_diagonal_sat_l Q asymm ext (.atom .predicate stage args) ρ⟩
    | equal =>
      exact ⟨lp_bounded_equal_m (args 0) (args 1), lp_bounded_equal_delta_l (args 0) (args 1),
        fun _ Q asymm ext ρ => lp_bounded_equal_sat_l Q asymm ext ρ (args 0) (args 1)⟩
  | neg _ ih =>
    obtain ⟨g, dg, read⟩ := ih
    exact ⟨.neg g, .neg dg, fun A Q a e ρ => not_congr (read A Q a e ρ)⟩
  | conj _ _ ih jh =>
    obtain ⟨g, dg, readG⟩ := ih
    obtain ⟨k, dk, readK⟩ := jh
    exact ⟨.conj g k, .conj dg dk, fun A Q a e ρ => and_congr (readG A Q a e ρ) (readK A Q a e ρ)⟩
  | disj _ _ ih jh =>
    obtain ⟨g, dg, readG⟩ := ih
    obtain ⟨k, dk, readK⟩ := jh
    exact ⟨.disj g k, .disj dg dk, fun A Q a e ρ => or_congr (readG A Q a e ρ) (readK A Q a e ρ)⟩
  | imp _ _ ih jh =>
    obtain ⟨g, dg, readG⟩ := ih
    obtain ⟨k, dk, readK⟩ := jh
    exact ⟨.imp g k, .imp dg dk, fun A Q a e ρ => imp_congr (readG A Q a e ρ) (readK A Q a e ρ)⟩
  | iff _ _ ih jh =>
    obtain ⟨g, dg, readG⟩ := ih
    obtain ⟨k, dk, readK⟩ := jh
    exact ⟨.iff g k, .iff dg dk, fun A Q a e ρ => iff_congr (readG A Q a e ρ) (readK A Q a e ρ)⟩
  | forallMem s _ ih =>
    obtain ⟨g, dg, read⟩ := ih
    refine ⟨lp_diagonal_forallMem_m s g, .forallMem s (.imp (lp_bounded_mem_delta_l _ _) dg), ?_⟩
    intro A Q asymm ext ρ
    refine (lp_diagonal_forallMem_sat_l Q asymm ext ρ s g).trans ?_
    simpa only [lp_expanded_forallMem_m, lp_expanded_satisfies_l, Definitional.Semantics.satisfies,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken, lp_diagonal_env_push_l] using
      forall_congr' (fun x : A.Domain => imp_congr
        (Iff.rfl : A.mem x (s.eval ρ) ↔ A.mem x (s.eval ρ)) (read A Q asymm ext (ρ.push x)))
  | existsMem s _ ih =>
    obtain ⟨g, dg, read⟩ := ih
    refine ⟨lp_diagonal_existsMem_m s g, .existsMem s (.conj (lp_bounded_mem_delta_l _ _) dg), ?_⟩
    intro A Q asymm ext ρ
    refine (lp_diagonal_existsMem_sat_l Q asymm ext ρ s g).trans ?_
    simpa only [lp_expanded_existsMem_m, lp_expanded_satisfies_l, Definitional.Semantics.satisfies,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken, lp_diagonal_env_push_l] using
      exists_congr (fun x : A.Domain => and_congr
        (Iff.rfl : A.mem x (s.eval ρ) ↔ A.mem x (s.eval ρ)) (read A Q asymm ext (ρ.push x)))

/-- 传递切片中，实际谓词迹对全部有界扩展公式给出与原结构一致的真值。 -/
theoremₛ lp_expanded_bounded_slice_l {A : Structure.{u}}
    (ext : Extensional A) (asymm : ∀ x y : A.Domain, A.mem x y → ¬ A.mem y x)
    {U : A.Domain} (tr : A.TransitiveSet U)
    (inhabited : Nonempty {x : A.Domain // A.mem x U})
    (Q : A.Domain → Prop) (T : A.Domain)
    (trace : ∀ x, A.mem x T ↔ A.mem x U ∧ Q x)
    {n : Nat} {f : LpExpandedFormula n} (bounded : LpExpandedDelta0 f)
    (ρ : Env (rt_model_l (M := A) U inhabited) n) :
    lp_expanded_satisfies_l (fun x : (rt_model_l (M := A) U inhabited).Domain => A.mem x.val T) ρ f ↔
      lp_expanded_satisfies_l Q (image_env_l (M := rt_model_l (M := A) U inhabited) (N := A) Subtype.val ρ) f := by
  let C := rt_model_l (M := A) U inhabited
  let R (x : C.Domain) := A.mem x.val T
  have asymmC (x y : C.Domain) : C.mem x y → ¬ C.mem y x := by
    exact asymm x.val y.val
  let B := lp_predicate_expansion_l A Q
  let D := lp_predicate_expansion_l C R
  let j : D.Domain → B.Domain := Subtype.val
  have inj : Function.Injective j := fun _ _ eq => Subtype.ext eq
  have marks (x : C.Domain) : R x ↔ Q x.val :=
    (trace x.val).trans (and_iff_right x.property)
  have full (x : D.Domain) (y : B.Domain) :
      B.mem y (j x) ↔ ∃ z, D.mem z x ∧ j z = y := by
    constructor
    · intro h
      rcases h with hy | ⟨equal, mark⟩
      · exact ⟨⟨y, tr x.val x.property y hy⟩, Or.inl hy, rfl⟩
      · have same : y = x.val := equal
        subst y
        exact ⟨x, Or.inr ⟨rfl, (marks x).mpr mark⟩, rfl⟩
    · rintro ⟨z, h, hzy⟩
      have same : z.val = y := hzy
      subst y
      rcases h with mem | ⟨equal, mark⟩
      · exact Or.inl mem
      · exact Or.inr ⟨congrArg Subtype.val equal, (marks z).mp mark⟩
  obtain ⟨g, dg, read⟩ := lp_expanded_bounded_encoding_l bounded
  exact (read C R asymmC (rt_model_ext_l ext tr inhabited) ρ).symm.trans
    ((delta0_image_l (M := D) (N := B) j inj full dg (lp_expanded_diagonal_env_l R ρ)).trans
      (read A Q asymm ext (image_env_l (M := C) (N := A) Subtype.val ρ)))

end YesMetaZFC.SetTheory.InnerModel
