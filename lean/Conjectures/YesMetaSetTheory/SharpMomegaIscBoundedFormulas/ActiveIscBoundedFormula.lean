import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedAtom

/-! # 共同 ISC 查询界内的主动有界公式

有界量词在原赋值所给的集合的全部元素上解释。新绑定的值可以进入三元主动原子的
任一槽。查询界是原子的一部分，否定则按整个带界原子的真值解释。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

inductive MomegaIscBounded : Nat → Type where
  | pure {d} (p : Formula 1 d) (bounded : p.IsDelta0) (closed : p.FreeClosed) : MomegaIscBounded d
  | active {d} (D g ζ : Fin d) : MomegaIscBounded d
  | neg {d} (p : MomegaIscBounded d) : MomegaIscBounded d
  | conj {d} (p q : MomegaIscBounded d) : MomegaIscBounded d
  | disj {d} (p q : MomegaIscBounded d) : MomegaIscBounded d
  | all {d} (s : Fin d) (p : MomegaIscBounded (d + 1)) : MomegaIscBounded d
  | some {d} (s : Fin d) (p : MomegaIscBounded (d + 1)) : MomegaIscBounded d

def MomegaIscBounded.sat (atom : M.Domain → M.Domain → M.Domain → Prop) :
    {d : Nat} → MomegaIscBounded d → Env M d → Prop
  | _, .pure p _ _, ρ => Formula.satisfies ρ p
  | _, .active D g ζ, ρ => atom (ρ.bound D) (ρ.bound g) (ρ.bound ζ)
  | _, .neg p, ρ => ¬ p.sat atom ρ
  | _, .conj p q, ρ => p.sat atom ρ ∧ q.sat atom ρ
  | _, .disj p q, ρ => p.sat atom ρ ∨ q.sat atom ρ
  | _, .all s p, ρ => ∀ x, M.mem x (ρ.bound s) → p.sat atom (ρ.push x)
  | _, .some s p, ρ => ∃ x, M.mem x (ρ.bound s) ∧ p.sat atom (ρ.push x)

theoremₛ MomegaIscBounded.sat_congr_l {a b : M.Domain → M.Domain → M.Domain → Prop}
    (same : ∀ D g ζ, a D g ζ ↔ b D g ζ) {n} (p : MomegaIscBounded n) (ρ : Env M n) :
    p.sat a ρ ↔ p.sat b ρ := by
  induction p with
  | pure => exact Iff.rfl
  | active D g ζ => exact same _ _ _
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => exact or_congr (ih ρ) (jh ρ)
  | all s p ih => exact forall_congr' (fun x => imp_congr Iff.rfl (ih (ρ.push x)))
  | some s p ih => exact exists_congr (fun x => and_congr Iff.rfl (ih (ρ.push x)))

noncomputable def MomegaIscBounded.compile :
    {n d : Nat} → MomegaIscBounded n → (Fin n → Term d) →
      Term d → Term d → Term d → Term d → Term d → Formula 1 d
  | _, _, .pure p _ _, args, _, _, _, _, _ => p.bind args
  | _, _, .active D g ζ, args, U, ω, κ, ξ, G =>
    .conj (.mem (args ζ) ξ) (momega_isc_bounded_atom_m U ω κ (args ζ) G (args D) (args g))
  | _, _, .neg p, args, U, ω, κ, ξ, G => .neg (p.compile args U ω κ ξ G)
  | _, _, .conj p q, args, U, ω, κ, ξ, G => .conj (p.compile args U ω κ ξ G) (q.compile args U ω κ ξ G)
  | _, _, .disj p q, args, U, ω, κ, ξ, G => .disj (p.compile args U ω κ ξ G) (q.compile args U ω κ ξ G)
  | _, _, .all s p, args, U, ω, κ, ξ, G => Formula.forallMem (args s)
      (p.compile (Term.liftSubstitution args) U.weaken ω.weaken κ.weaken ξ.weaken G.weaken)
  | _, _, .some s p, args, U, ω, κ, ξ, G => Formula.existsMem (args s)
      (p.compile (Term.liftSubstitution args) U.weaken ω.weaken κ.weaken ξ.weaken G.weaken)

theoremₛ MomegaIscBounded.compile_delta_l {n d} (p : MomegaIscBounded n)
    (args : Fin n → Term d) (U ω κ ξ G : Term d) : (p.compile args U ω κ ξ G).IsDelta0 := by
  induction p generalizing d with
  | pure p h _ => exact h.bind_l args
  | active D g ζ => exact .conj (.mem ..) (momega_isc_bounded_atom_delta_l ..)
  | neg p ih => exact .neg (ih ..)
  | conj p q ih jh => exact .conj (ih ..) (jh ..)
  | disj p q ih jh => exact .disj (ih ..) (jh ..)
  | all s p ih => exact .forallMem _ (ih ..)
  | some s p ih => exact .existsMem _ (ih ..)

private theoremₛ momega_isc_lift_closed_l {n d} {args : Fin n → Term d}
    (closed : ∀ i, (args i).freeSupport = []) :
    ∀ i, (Term.liftSubstitution args i).freeSupport = [] :=
  Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken (args i)).trans (closed i))

theoremₛ MomegaIscBounded.compile_closed_l {n d} (p : MomegaIscBounded n)
    (args : Fin n → Term d) (U ω κ ξ G : Term d) (ha : ∀ i, (args i).freeSupport = [])
    (hU : U.freeSupport = []) (hω : ω.freeSupport = []) (hκ : κ.freeSupport = [])
    (hξ : ξ.freeSupport = []) (hG : G.freeSupport = []) : (p.compile args U ω κ ξ G).FreeClosed := by
  induction p generalizing d with
  | pure p _ closed => exact (Definitional.Formula.freeClosed_bind_iff_of_closed args ha p).mpr closed
  | active D g ζ =>
    exact ⟨⟨ha ζ, hξ⟩, momega_isc_bounded_atom_m_freeClosed _ _ _ _ _ _ _ hU hω hκ (ha ζ) hG (ha D) (ha g)⟩
  | neg p ih => exact ih args U ω κ ξ G ha hU hω hκ hξ hG
  | conj p q ih jh => exact ⟨ih args U ω κ ξ G ha hU hω hκ hξ hG, jh args U ω κ ξ G ha hU hω hκ hξ hG⟩
  | disj p q ih jh => exact ⟨ih args U ω κ ξ G ha hU hω hκ hξ hG, jh args U ω κ ξ G ha hU hω hκ hξ hG⟩
  | all s p ih =>
    exact (Formula.forallMem_freeClosed _ _).mpr ⟨ha s,
      ih _ _ _ _ _ _ (momega_isc_lift_closed_l ha) (by simpa using hU) (by simpa using hω)
        (by simpa using hκ) (by simpa using hξ) (by simpa using hG)⟩
  | some s p ih =>
    exact (Formula.existsMem_freeClosed _ _).mpr ⟨ha s,
      ih _ _ _ _ _ _ (momega_isc_lift_closed_l ha) (by simpa using hU) (by simpa using hω)
        (by simpa using hκ) (by simpa using hξ) (by simpa using hG)⟩

private theoremₛ momega_isc_lift_inside_l {n d} (ρ : Env M d) (args : Fin n → Term d)
    {U x : M.Domain} (hx : M.mem x U) (inside : ∀ i, M.mem ((args i).eval ρ) U) :
    ∀ i, M.mem ((Term.liftSubstitution args i).eval (ρ.push x)) U := by
  change ∀ i, M.mem ((Definitional.Env.substitute (ρ.push x) (Term.liftSubstitution args)).bound i) U
  rw [Definitional.Semantics.substitute_lift]
  exact Fin.cases hx inside

/-- 在含全部实参的同一传递包络中，以原主动原子解释编译式。 -/
theoremₛ MomegaIscBounded.compile_sat_l (ext : Extensional M)
    {U ω κ ξ G : M.Domain} (tr : M.TransitiveSet U)
    {atom : M.Domain → M.Domain → M.Domain → Prop}
    (read : ∀ D g ζ, M.mem D U → M.mem g U → M.mem ζ U →
      ((M.mem ζ ξ ∧ Momega_isc_bounded_atom_d U ω κ ζ G D g) ↔ atom D g ζ))
    {n} (p : MomegaIscBounded n) : ∀ {d} (ρ : Env M d) (args : Fin n → Term d) (u w k b f : Term d),
      u.eval ρ = U → w.eval ρ = ω → k.eval ρ = κ → b.eval ρ = ξ → f.eval ρ = G →
      (∀ i, M.mem ((args i).eval ρ) U) →
      (Formula.satisfies ρ (p.compile args u w k b f) ↔ p.sat atom (Definitional.Env.substitute ρ args)) := by
  induction p with
  | pure p _ _ =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    exact Formula.satisfies_bind ρ args p
  | active D g ζ =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    rw [MomegaIscBounded.compile, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      momega_isc_bounded_atom_sat_l ext, hu, hw, hk, hb, hf]
    exact read _ _ _ (inside D) (inside g) (inside ζ)
  | neg p ih =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ args u w k b f hu hw hk hb hf inside))
  | conj p q ih jh =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (ih ρ args u w k b f hu hw hk hb hf inside) (jh ρ args u w k b f hu hw hk hb hf inside))
  | disj p q ih jh =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    exact (Formula.satisfies_disj_iff ..).trans
      (or_congr (ih ρ args u w k b f hu hw hk hb hf inside) (jh ρ args u w k b f hu hw hk hb hf inside))
  | all s p ih =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    rw [MomegaIscBounded.compile, MomegaIscBounded.sat, Formula.satisfies_forallMem_iff]
    have body (x : M.Domain) (hx : M.mem x ((args s).eval ρ)) :=
      ih (ρ.push x) (Term.liftSubstitution args) u.weaken w.weaken k.weaken b.weaken f.weaken
        (by simpa only [Definitional.Term.eval_weaken] using hu) (by simpa only [Definitional.Term.eval_weaken] using hw)
        (by simpa only [Definitional.Term.eval_weaken] using hk) (by simpa only [Definitional.Term.eval_weaken] using hb)
        (by simpa only [Definitional.Term.eval_weaken] using hf)
        (momega_isc_lift_inside_l ρ args (tr _ (inside s) x hx) inside)
    exact ⟨fun h x hx => by
      rw [← Definitional.Semantics.substitute_lift ρ x args]
      exact (body x hx).mp (h x hx), fun h x hx => (body x hx).mpr (by
      rw [Definitional.Semantics.substitute_lift]
      exact h x hx)⟩
  | some s p ih =>
    intro d ρ args u w k b f hu hw hk hb hf inside
    rw [MomegaIscBounded.compile, MomegaIscBounded.sat, Formula.satisfies_existsMem_iff]
    have body (x : M.Domain) (hx : M.mem x ((args s).eval ρ)) :=
      ih (ρ.push x) (Term.liftSubstitution args) u.weaken w.weaken k.weaken b.weaken f.weaken
        (by simpa only [Definitional.Term.eval_weaken] using hu) (by simpa only [Definitional.Term.eval_weaken] using hw)
        (by simpa only [Definitional.Term.eval_weaken] using hk) (by simpa only [Definitional.Term.eval_weaken] using hb)
        (by simpa only [Definitional.Term.eval_weaken] using hf)
        (momega_isc_lift_inside_l ρ args (tr _ (inside s) x hx) inside)
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      rw [← Definitional.Semantics.substitute_lift ρ x args]
      exact (body x hx).mp h
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, (body x hx).mpr ?_⟩
      rw [Definitional.Semantics.substitute_lift]
      exact h

end YesMetaZFC.SetTheory.InnerModel

