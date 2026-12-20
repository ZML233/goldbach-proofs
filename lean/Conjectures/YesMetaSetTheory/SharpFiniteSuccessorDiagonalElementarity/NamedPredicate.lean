import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassExpandedLanguage

/-! # 用层内集合命名实数谓词

只有谓词原子需要读取额外参数。量词仍在原载体中解释，原等号由载体的
外延性读回。把所得纯公式交给相对化，可同时控制层内全部量词。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u

def sharp_named_formula_m :
    {n d : Nat} → LpExpandedFormula n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, _, v => .mem (s.bind v) (t.bind v)
  | _, _, .atom .predicate _ a, D, v => .mem ((a 0).bind v) D
  | _, _, .atom .equal _ a, _, v => Formula.extensionalEq ((a 0).bind v) ((a 1).bind v)
  | _, _, .neg f, D, v => .neg (sharp_named_formula_m f D v)
  | _, _, .conj f g, D, v => .conj (sharp_named_formula_m f D v) (sharp_named_formula_m g D v)
  | _, _, .disj f g, D, v => .disj (sharp_named_formula_m f D v) (sharp_named_formula_m g D v)
  | _, _, .imp f g, D, v => .imp (sharp_named_formula_m f D v) (sharp_named_formula_m g D v)
  | _, _, .iff f g, D, v => .iff (sharp_named_formula_m f D v) (sharp_named_formula_m g D v)
  | _, _, .forallE f, D, v => .forallE
      (sharp_named_formula_m f D.weaken (Fin.cases .newest (fun i => (v i).weaken)))
  | _, _, .existsE f, D, v => .existsE
      (sharp_named_formula_m f D.weaken (Fin.cases .newest (fun i => (v i).weaken)))

theorem sharp_named_formula_closed_l {n d} (f : LpExpandedFormula n) (closed : f.FreeClosed)
    (D : Term d) (v : Fin n → Term d) (cd : D.freeSupport = [])
    (cv : ∀ i, (v i).freeSupport = []) :
    (sharp_named_formula_m f D v).FreeClosed := by
  induction f generalizing d with
  | falsum | truth => trivial
  | mem s t =>
    exact ⟨(Definitional.Term.freeSupport_bind_of_closed v cv s).trans closed.1,
      (Definitional.Term.freeSupport_bind_of_closed v cv t).trans closed.2⟩
  | atom symbol _ args =>
    cases symbol with
    | predicate =>
      exact ⟨(Definitional.Term.freeSupport_bind_of_closed v cv (args 0)).trans (closed 0), cd⟩
    | equal =>
      exact (Formula.extensionalEq_freeClosed_iff _ _).mpr
        ⟨(Definitional.Term.freeSupport_bind_of_closed v cv (args 0)).trans (closed 0),
          (Definitional.Term.freeSupport_bind_of_closed v cv (args 1)).trans (closed 1)⟩
  | neg f ih => exact ih closed D v cd cv
  | conj f g hf hg | disj f g hf hg | imp f g hf hg | iff f g hf hg =>
    exact ⟨hf closed.1 D v cd cv, hg closed.2 D v cd cv⟩
  | forallE f ih | existsE f ih =>
    exact ih closed _ _ ((Definitional.Term.freeSupport_weaken D).trans cd)
      (Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken (v i)).trans (cv i)))

theorem sharp_named_formula_sat_l {M : Structure.{u}} (ext : Extensional M)
    {n d} (f : LpExpandedFormula n) (closed : f.FreeClosed) (A : M.Domain)
    (D : Term d) (v : Fin n → Term d) (η : Env M d) (ρ : Env M n)
    (hd : D.eval η = A) (hv : ∀ i, (v i).eval η = ρ.bound i) :
    Formula.satisfies η (sharp_named_formula_m f D v) ↔
      lp_expanded_satisfies_l (fun x : M.Domain => M.mem x A) ρ f := by
  have term {n d} (v : Fin n → Term d) (η : Env M d) (ρ : Env M n)
      (hv : ∀ i, (v i).eval η = ρ.bound i) (s : Term n) (hs : s.freeSupport = []) :
      (s.bind v).eval η = s.eval ρ := by
    cases s with
    | bound i => exact hv i
    | free i => cases hs
  induction f generalizing d with
  | falsum | truth => rfl
  | mem s t =>
    change M.mem ((s.bind v).eval η) ((t.bind v).eval η) ↔ M.mem (s.eval ρ) (t.eval ρ)
    rw [term v η ρ hv s closed.1, term v η ρ hv t closed.2]
  | atom symbol _ args =>
    cases symbol with
    | predicate =>
      change M.mem (((args 0).bind v).eval η) (D.eval η) ↔
        ∃ e : M = M, M.mem (cast (congrArg (fun N : Structure.{u} => N.Domain) e)
          ((args 0).eval ρ)) A
      rw [term v η ρ hv (args 0) (closed 0), hd]
      exact ⟨fun h => ⟨rfl, h⟩, fun ⟨e, h⟩ => by simpa only [cast_eq] using h⟩
    | equal =>
      change Formula.satisfies η (Formula.extensionalEq ((args 0).bind v) ((args 1).bind v)) ↔
        (args 0).eval ρ = (args 1).eval ρ
      rw [Formula.satisfies_extensionalEq_iff_eq ext,
        term v η ρ hv (args 0) (closed 0), term v η ρ hv (args 1) (closed 1)]
  | neg f ih => exact not_congr (ih closed D v η ρ hd hv)
  | conj f g hf hg => exact and_congr (hf closed.1 D v η ρ hd hv) (hg closed.2 D v η ρ hd hv)
  | disj f g hf hg => exact or_congr (hf closed.1 D v η ρ hd hv) (hg closed.2 D v η ρ hd hv)
  | imp f g hf hg => exact imp_congr (hf closed.1 D v η ρ hd hv) (hg closed.2 D v η ρ hd hv)
  | iff f g hf hg => exact iff_congr (hf closed.1 D v η ρ hd hv) (hg closed.2 D v η ρ hd hv)
  | forallE f ih | existsE f ih =>
    have read (x : M.Domain) :=
      ih closed D.weaken (Fin.cases .newest (fun i => (v i).weaken)) (η.push x) (ρ.push x)
        ((Definitional.Term.eval_weaken η x D).trans hd)
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken η x (v i)).trans (hv i)))
    first
    | exact forall_congr' read
    | exact exists_congr read

end YesMetaZFC.SetTheory.InnerModel
