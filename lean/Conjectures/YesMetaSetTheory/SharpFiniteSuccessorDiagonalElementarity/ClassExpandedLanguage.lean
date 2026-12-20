import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassSeparation
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassReplacement
import YesMetaZFC.SetTheory.Foundation

/-! # 带等号、纯隶属与类谓词的一阶语言

全类结果使用对角边编码。由正向边和反向边的否定读回原隶属，
由自环读回谓词。等号在扩展签名中解释为对象相等，在编码公式中
比较两对象的纯隶属前驱，由纯隶属结构的外延性读回相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

inductive LpExpandedAtom where
  | predicate
  | equal

abbrev lp_expanded_signature : Definitional.AtomSignature where
  Symbol := LpExpandedAtom
  arity
    | .predicate => 1
    | .equal => 2
  stage _ := 0
  maxStage := 1
  stage_lt_maxStage _ := Nat.zero_lt_succ _

abbrev LpExpandedFormula (n : Nat) :=
  Definitional.Formula lp_expanded_signature .named 1 n

private def lp_expanded_interpretation_l {N : Structure.{u}} (Q : N.Domain → Prop) :
    Definitional.Interpretation.{0, u} lp_expanded_signature where
  atom := by
    intro A symbol args free
    cases symbol with
    | predicate =>
      exact ∃ e : A = N, Q (cast (congrArg (fun X : Structure.{u} => X.Domain) e) (args 0))
    | equal => exact args 0 = args 1

private theorem lp_predicate_atom_l {N : Structure.{u}} (Q : N.Domain → Prop)
    (a : Fin 1 → N.Domain) (free : FreeVarId → N.Domain) :
    (lp_expanded_interpretation_l Q).atom (ℳ := N) .predicate a free ↔ Q (a 0) := by
  constructor
  · rintro ⟨e, h⟩
    have he : e = rfl := Subsingleton.elim _ _
    simpa [he] using h
  · exact fun h => ⟨rfl, h⟩

def lp_expanded_satisfies_l {A : Structure.{u}} {n} (Q : A.Domain → Prop)
    (ρ : Env A n) (f : LpExpandedFormula n) : Prop :=
  Definitional.Semantics.satisfies (lp_expanded_interpretation_l Q) ρ f

def lp_predicate_expansion_l (A : Structure.{u}) (Q : A.Domain → Prop) : Structure.{u} where
  Domain := A.Domain
  nonempty := A.nonempty
  mem x y := A.mem x y ∨ x = y ∧ Q x

section Diagonal

variable {A : Structure.{u}} (Q : A.Domain → Prop)
variable (asymm : ∀ x y : A.Domain, A.mem x y → ¬ A.mem y x)

include asymm in
private theorem lp_diagonal_mem_l (x y : A.Domain) :
    ((lp_predicate_expansion_l A Q)).mem x y ∧ ¬ ((lp_predicate_expansion_l A Q)).mem y x ↔ A.mem x y := by
  constructor
  · rintro ⟨forward, noReverse⟩
    rcases forward with mem | ⟨same, mark⟩
    · exact mem
    · have reverseMark : Q y := same ▸ mark
      exact (noReverse (Or.inr ⟨same.symm, reverseMark⟩)).elim
  · intro forward
    refine ⟨Or.inl forward, ?_⟩
    rintro (reverse | ⟨same, _⟩)
    · exact asymm x y forward reverse
    · subst y
      exact asymm x x forward forward

include asymm in
private theorem lp_diagonal_atom_l (x : A.Domain) :
    ((lp_predicate_expansion_l A Q)).mem x x ↔ Q x := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact (asymm x x h h).elim
    · exact h
  · exact fun h => Or.inr ⟨rfl, h⟩

private def lp_diagonal_mem_m {n} (s t : Term n) : Formula 1 n :=
  .conj (.mem s t) (.neg (.mem t s))

private def lp_diagonal_eq_m {n} (s t : Term n) : Formula 1 n :=
  .forallE (.iff (lp_diagonal_mem_m .newest s.weaken) (lp_diagonal_mem_m .newest t.weaken))

private theorem lp_diagonal_mem_closed_l {n} (s t : Term n)
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (lp_diagonal_mem_m s t).FreeClosed :=
  ⟨⟨hs, ht⟩, ⟨ht, hs⟩⟩

private theorem lp_diagonal_eq_closed_l {n} (s t : Term n)
    (hs : s.freeSupport = []) (ht : t.freeSupport = []) :
    (lp_diagonal_eq_m s t).FreeClosed :=
  ⟨lp_diagonal_mem_closed_l .newest s.weaken rfl ((Definitional.Term.freeSupport_weaken s).trans hs),
   lp_diagonal_mem_closed_l .newest t.weaken rfl ((Definitional.Term.freeSupport_weaken t).trans ht)⟩

include asymm in
private theorem lp_diagonal_mem_sat_l {n} (ρ : Env ((lp_predicate_expansion_l A Q)) n) (s t : Term n) :
    Formula.satisfies ρ (lp_diagonal_mem_m s t) ↔
      A.mem (Definitional.Term.eval (ℳ := (lp_predicate_expansion_l A Q)) ρ s)
        (Definitional.Term.eval (ℳ := (lp_predicate_expansion_l A Q)) ρ t) := by
  simp only [lp_diagonal_mem_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff]
  exact lp_diagonal_mem_l Q asymm _ _

include asymm in
private theorem lp_diagonal_eq_sat_l (ext : Extensional A) {n} (ρ : Env ((lp_predicate_expansion_l A Q)) n) (s t : Term n) :
    Formula.satisfies ρ (lp_diagonal_eq_m s t) ↔ s.eval ρ = t.eval ρ := by
  simp only [lp_diagonal_eq_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    lp_diagonal_mem_sat_l Q asymm, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  constructor
  · exact ext.eq_of_same_members _ _
  · intro same x
    rw [same]

def lp_expanded_to_diagonal_m : {n : Nat} → LpExpandedFormula n → Formula 1 n
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => lp_diagonal_mem_m s t
  | _, .atom .predicate _ args => .mem (args 0) (args 0)
  | _, .atom .equal _ args => lp_diagonal_eq_m (args 0) (args 1)
  | _, .neg f => .neg (lp_expanded_to_diagonal_m f)
  | _, .conj f g => .conj (lp_expanded_to_diagonal_m f) (lp_expanded_to_diagonal_m g)
  | _, .disj f g => .disj (lp_expanded_to_diagonal_m f) (lp_expanded_to_diagonal_m g)
  | _, .imp f g => .imp (lp_expanded_to_diagonal_m f) (lp_expanded_to_diagonal_m g)
  | _, .iff f g => .iff (lp_expanded_to_diagonal_m f) (lp_expanded_to_diagonal_m g)
  | _, .forallE f => .forallE (lp_expanded_to_diagonal_m f)
  | _, .existsE f => .existsE (lp_expanded_to_diagonal_m f)

theorem lp_expanded_to_diagonal_closed_l {n} (f : LpExpandedFormula n)
    (closed : f.FreeClosed) : (lp_expanded_to_diagonal_m f).FreeClosed := by
  induction f with
  | falsum | truth => trivial
  | mem s t => exact lp_diagonal_mem_closed_l s t closed.1 closed.2
  | atom r _ args =>
    cases r with
    | predicate => exact ⟨closed 0, closed 0⟩
    | equal => exact lp_diagonal_eq_closed_l (args 0) (args 1) (closed 0) (closed 1)
  | neg f ih | forallE f ih | existsE f ih => exact ih closed
  | conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    exact ⟨ih closed.1, jh closed.2⟩

def lp_expanded_diagonal_env_l {n} (ρ : Env A n) : Env ((lp_predicate_expansion_l A Q)) n :=
  ⟨ρ.bound, ρ.free⟩

private theorem lp_diagonal_eval_l {n} (ρ : Env A n) (t : Term n) :
    t.eval (lp_expanded_diagonal_env_l Q ρ) = t.eval ρ := by
  cases t <;> rfl

include asymm in
theorem lp_expanded_to_diagonal_sat_l (ext : Extensional A) {n} (f : LpExpandedFormula n)
    (ρ : Env A n) :
    Formula.satisfies (lp_expanded_diagonal_env_l Q ρ) (lp_expanded_to_diagonal_m f) ↔
      lp_expanded_satisfies_l Q ρ f := by
  induction f with
  | falsum | truth => rfl
  | mem s t =>
    simp only [lp_expanded_to_diagonal_m, lp_diagonal_mem_sat_l Q asymm,
      lp_diagonal_eval_l Q, lp_expanded_satisfies_l, Definitional.Semantics.satisfies]
  | atom symbol h args =>
    cases symbol with
    | predicate =>
      simp only [lp_expanded_to_diagonal_m, Formula.satisfies_mem_iff, lp_diagonal_eval_l Q,
        lp_expanded_satisfies_l, Definitional.Semantics.satisfies, lp_predicate_atom_l,
        Definitional.TermVector.eval]
      exact lp_diagonal_atom_l Q asymm _
    | equal =>
      simp only [lp_expanded_to_diagonal_m, lp_diagonal_eq_sat_l Q asymm ext,
        lp_diagonal_eval_l Q, lp_expanded_satisfies_l, Definitional.Semantics.satisfies,
        lp_expanded_interpretation_l, Definitional.TermVector.eval]
      rfl
  | neg f ih => exact not_congr (ih ρ)
  | conj f g ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj f g ih jh => exact or_congr (ih ρ) (jh ρ)
  | imp f g ih jh => exact imp_congr (ih ρ) (jh ρ)
  | iff f g ih jh => exact iff_congr (ih ρ) (jh ρ)
  | forallE f ih => exact forall_congr' fun x => ih (ρ.push x)
  | existsE f ih => exact exists_congr fun x => ih (ρ.push x)

end Diagonal

theorem lp_mem_asymm_l {M : Structure.{u}} (Z : M.Models ZF) {x y : M.Domain} (hxy : M.mem x y) :
    ¬ M.mem y x := by
  intro hyx
  let K := ZF.modelsKP Z
  obtain ⟨p, hp⟩ := KP.exists_pair K x y
  have hx := (hp x).mpr (Or.inl rfl)
  have hy := (hp y).mpr (Or.inr rfl)
  obtain ⟨z, hz, minimal⟩ := KP.mem_minimal_exists_d K ⟨x, hx⟩
  rcases (hp z).mp hz with h | h
  · subst z
    exact minimal y hy hyx
  · subst z
    exact minimal x hx hxy

variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)

def lp_expanded_sat_l {n} (ρ : Env ((lp_model_l Z P π)) n) (f : LpExpandedFormula n) : Prop :=
  lp_expanded_satisfies_l (fun x : ((lp_model_l Z P π)).Domain => P.denote π x.val) ρ f

def lp_class_diagonal_env_l {n} (ρ : Env ((lp_model_l Z P π)) n) : Env ((lp_predicate_structure_l Z P π)) n :=
  ⟨ρ.bound, ρ.free⟩

theorem lp_expanded_class_encoding_l {n} (f : LpExpandedFormula n) (ρ : Env ((lp_model_l Z P π)) n) :
    Formula.satisfies (lp_class_diagonal_env_l Z P π ρ) (lp_expanded_to_diagonal_m f) ↔
      lp_expanded_sat_l Z P π ρ f := by
  let Q (x : ((lp_model_l Z P π)).Domain) := P.denote π x.val
  let A := lp_predicate_expansion_l ((lp_model_l Z P π)) Q
  let e : A.Domain → ((lp_predicate_structure_l Z P π)).Domain := fun x => x
  have mem (x y : A.Domain) : A.mem x y ↔ ((lp_predicate_structure_l Z P π)).mem (e x) (e y) := by
    change (M.mem x.val y.val ∨ x = y ∧ P.denote π x.val) ↔
      (M.mem x.val y.val ∨ x.val = y.val ∧ P.denote π x.val)
    have eq : x = y ↔ x.val = y.val := ⟨congrArg Subtype.val, Subtype.ext⟩
    exact or_congr Iff.rfl (and_congr eq Iff.rfl)
  have asymm (x y : ((lp_model_l Z P π)).Domain) (h : ((lp_model_l Z P π)).mem x y) : ¬ ((lp_model_l Z P π)).mem y x :=
    lp_mem_asymm_l Z (x := x.val) (y := y.val) h
  have transport := formula_image_l (M := A) (N := (lp_predicate_structure_l Z P π)) e (fun x => ⟨x, rfl⟩) mem
    (lp_expanded_to_diagonal_m f) (lp_expanded_diagonal_env_l Q ρ)
  exact transport.symm.trans
    (lp_expanded_to_diagonal_sat_l Q asymm (lp_model_zf_l Z (φ := P) (ρ := π)).1 f ρ)

/-- 带等号和类谓词的语言中，任意带参数一阶公式给出并类中的实际分离集。 -/
theoremₛ lp_expanded_separation_l {m} (f : LpExpandedFormula (m + 1))
    (closed : f.FreeClosed) (ρ : Env ((lp_model_l Z P π)) m) (D : ((lp_model_l Z P π)).Domain) :
    ∃ E : ((lp_model_l Z P π)).Domain, ∀ x : ((lp_model_l Z P π)).Domain,
      ((lp_model_l Z P π)).mem x E ↔ ((lp_model_l Z P π)).mem x D ∧ lp_expanded_sat_l Z P π (ρ.push x) f := by
  let g := lp_expanded_to_diagonal_m f
  let cg := lp_expanded_to_diagonal_closed_l f closed
  let q : UnarySchema m := ⟨closedₛ[cg] g⟩
  let η := lp_class_diagonal_env_l Z P π ρ
  obtain ⟨E, cut⟩ := lp_predicate_separation_l Z P π q η D
  exact ⟨E, fun x => (cut x).trans (and_congr_right (fun _ =>
    (UnarySchema.read_open g cg η x).trans
      (lp_expanded_class_encoding_l Z P π f (ρ.push x))))⟩

/-- 在带等号和类谓词的语言中定义的单值关系给出并类中的实际函数图与精确值域。 -/
theoremₛ lp_expanded_replacement_l {m} (f : LpExpandedFormula (m + 2))
    (closed : f.FreeClosed) (ρ : Env ((lp_model_l Z P π)) m) (D : ((lp_model_l Z P π)).Domain)
    (total : ∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D →
      ∃ y, lp_expanded_sat_l Z P π ((ρ.push x).push y) f)
    (unique : ∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D → ∀ y z,
      lp_expanded_sat_l Z P π ((ρ.push x).push y) f →
      lp_expanded_sat_l Z P π ((ρ.push x).push z) f → y = z) :
    ∃ F B : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).IsSetFunctionFromTo ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) F D B ∧ ((lp_model_l Z P π)).IsRangeOf ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) B F ∧
      (∀ x y : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).PairMember ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) x y F ↔
        ((lp_model_l Z P π)).mem x D ∧ lp_expanded_sat_l Z P π ((ρ.push x).push y) f) ∧
      ∀ y : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem y B ↔
        ∃ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x D ∧ lp_expanded_sat_l Z P π ((ρ.push x).push y) f := by
  let g := lp_expanded_to_diagonal_m f
  let cg := lp_expanded_to_diagonal_closed_l f closed
  let q : BinarySchema m := ⟨closedₛ[cg] g⟩
  let η := lp_class_diagonal_env_l Z P π ρ
  have read (x y : ((lp_model_l Z P π)).Domain) :
      q.denote η x y ↔ lp_expanded_sat_l Z P π ((ρ.push x).push y) f :=
    (BinarySchema.read_open g cg η x y).trans
      (lp_expanded_class_encoding_l Z P π f ((ρ.push x).push y))
  have total' (x : ((lp_model_l Z P π)).Domain) (hx : ((lp_model_l Z P π)).mem x D) : ∃ y, q.denote η x y :=
    (total x hx).imp fun y hy => (read x y).mpr hy
  have unique' (x : ((lp_model_l Z P π)).Domain) (hx : ((lp_model_l Z P π)).mem x D) (y z : ((lp_model_l Z P π)).Domain)
      (hy : q.denote η x y) (hz : q.denote η x z) : y = z :=
    unique x hx y z ((read x y).mp hy) ((read x z).mp hz)
  obtain_dep ⟨F, B, fn, range, graph, image⟩ :=
    lp_predicate_replacement_l Z P π q η D total' unique'
  exact ⟨F, B, fn, range,
    fun x y => (graph x y).trans (and_congr_right (fun _ => read x y)),
    fun y => (image y).trans (exists_congr fun x => and_congr_right (fun _ => read x y))⟩

end YesMetaZFC.SetTheory.InnerModel
