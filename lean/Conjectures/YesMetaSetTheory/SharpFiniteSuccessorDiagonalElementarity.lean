import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.FiniteSuccessor

theorem Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω C R H A κ : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z A
  let Bit (v : M.Domain) : Prop :=
    ∃ a n l F r q, M.mem n ω ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a q ∧
      YesMetaZFC.SetTheory.Oc_pair_d I q n v ∧
      YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l F r ∧
      YesMetaZFC.SetTheory.Internal.Sbound_d I F n ∧
      ∀ s, YesMetaZFC.SetTheory.InnerModel.Fn0_d n H s →
        M.IsIncreasingOrdinalSequence I s n →
        YesMetaZFC.SetTheory.Internal.Sft_query_d I ω C R a s
  let D : YesMetaZFC.SetTheory.Structure :=
    ⟨L.Domain, L.nonempty, fun x y => L.mem x y ∨ x = y ∧ M.mem x.val A⟩
  (∀ v, M.mem v A ↔ M.mem v ω ∧ Bit v) →
  M.IsOmega ω → M.IsOrdinal κ → M.mem ω κ →
  ∀ (f : M.Domain → N.Domain), N.Models YesMetaZFC.SetTheory.ZF → YesMetaZFC.SetTheory.Pe_d f →
  ∀ (i : N.Domain → M.Domain), Function.Injective i →
  (∀ (a : N.Domain) (y : M.Domain), M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y) →
  (∀ (a : M.Domain), M.IsOrdinal a → ∃ b, M.mem a (i b)) →
  M.mem κ (i (f κ)) → (∀ x, M.mem x κ → i (f x) = x) →
  ∃ (j : L.Domain → L.Domain) (γ a : L.Domain),
    @YesMetaZFC.SetTheory.Pe_d L L j ∧ (∀ x, (j x).val = i (f x.val)) ∧
    γ.val = κ ∧ M.mem γ.val (j γ).val ∧ j γ ≠ γ ∧
    (∀ x, M.mem x.val γ.val → j x = x) ∧
    a.val = A ∧ j a = a ∧
    (∀ x : L.Domain, M.mem x.val a.val ↔ M.mem x.val ω ∧ Bit x.val) ∧
    @YesMetaZFC.SetTheory.Pe_d D D j := by
  intro M N Z ω C R H A κ
  dsimp only
  intro code hw ok wκ f W elem i inj full cofinal move fixed
  let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z A
  let Q (x : L.Domain) : Prop := M.mem x.val A
  let D := YesMetaZFC.SetTheory.InnerModel.lp_predicate_expansion_l L Q
  obtain ⟨j, γ, a, ej, read, hγ, shift, ne, below, ha, keep, bits, expanded⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d.successor_embedding_l
      Z (ω := ω) (C := C) (R := R) (H := H) (A := A) (κ := κ)
      code hw ok wκ f W elem i inj full cofinal move fixed
  refine ⟨j, γ, a, ej, read, hγ, shift, ne, below, ha, keep, bits, ?_⟩
  change @YesMetaZFC.SetTheory.Pe_d D D j
  let erase {n : Nat} (ρ : YesMetaZFC.SetTheory.Env D n) :
      YesMetaZFC.SetTheory.Env L n := ⟨ρ.bound, ρ.free⟩
  let one {n : Nat} (s : YesMetaZFC.SetTheory.Definitional.Term n) :
      YesMetaZFC.SetTheory.Definitional.TermVector 1 n := ⟨#[s], rfl⟩
  let mark {n : Nat} (s t : YesMetaZFC.SetTheory.Definitional.Term n) :
      YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n :=
    .disj (.mem s t)
      (.conj
        (.atom .equal (Nat.zero_lt_succ 0)
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.pairArguments s t))
        (.atom .predicate (Nat.zero_lt_succ 0) (one s)))
  have mark_closed {n : Nat} (s t : YesMetaZFC.SetTheory.Definitional.Term n)
      (cs : s.freeSupport = []) (ct : t.freeSupport = []) : (mark s t).FreeClosed := by
    have unary : (one s).FreeClosed := by
      intro k
      refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) k
      exact cs
    exact ⟨⟨cs, ct⟩,
      YesMetaZFC.SetTheory.Definitional.Project.Formula.pairArguments_freeClosed s t cs ct,
      unary⟩
  have mark_under_closed {n : Nat} (s : YesMetaZFC.SetTheory.Definitional.Term n)
      (cs : s.freeSupport = []) : (mark .newest s.weaken).FreeClosed :=
    mark_closed _ _ rfl
      ((YesMetaZFC.SetTheory.Definitional.Term.freeSupport_weaken s).trans cs)
  have mark_truth {n : Nat} (ρ : YesMetaZFC.SetTheory.Env D n)
      (s t : YesMetaZFC.SetTheory.Definitional.Term n) :
      D.mem (s.eval ρ) (t.eval ρ) ↔
        YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l Q (erase ρ) (mark s t) := by
    have ev (u : YesMetaZFC.SetTheory.Definitional.Term n) :
        u.eval (erase ρ) = u.eval ρ := by
      cases u <;> rfl
    let x := @YesMetaZFC.SetTheory.Definitional.Term.eval D n ρ s
    let y := @YesMetaZFC.SetTheory.Definitional.Term.eval D n ρ t
    change (L.mem x y ∨ x = y ∧ Q x) ↔
      (L.mem (s.eval (erase ρ)) (t.eval (erase ρ)) ∨
        s.eval (erase ρ) = t.eval (erase ρ) ∧
          ∃ e : L = L, Q (cast
            (congrArg (fun B : YesMetaZFC.SetTheory.Structure => B.Domain) e)
            (s.eval (erase ρ))))
    rw [show s.eval (erase ρ) = x from ev s, show t.eval (erase ρ) = y from ev t]
    exact or_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h => ⟨rfl, h⟩, fun ⟨e, h⟩ => by
        have he : e = rfl := Subsingleton.elim _ _
        cases he
        exact h⟩)
  have mark_under_truth {n : Nat} (ρ : YesMetaZFC.SetTheory.Env D n)
      (x : D.Domain) (s : YesMetaZFC.SetTheory.Definitional.Term n) :
      D.mem x (s.eval ρ) ↔
        YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l Q (erase (ρ.push x))
          (mark .newest s.weaken) := by
    simpa only [YesMetaZFC.SetTheory.Definitional.Term.eval_newest,
      YesMetaZFC.SetTheory.Definitional.Term.eval_weaken] using
      mark_truth (ρ.push x) .newest s.weaken
  have translate {n : Nat} (p : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n)
      (closed : p.FreeClosed) :
      ∃ q : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n, q.FreeClosed ∧
        ∀ ρ : YesMetaZFC.SetTheory.Env D n,
          YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ p ↔
            YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l Q (erase ρ) q := by
    induction p with
    | falsum => exact ⟨.falsum, trivial, fun _ => Iff.rfl⟩
    | truth => exact ⟨.truth, trivial, fun _ => Iff.rfl⟩
    | mem s t =>
      exact ⟨mark s t, mark_closed s t closed.1 closed.2, fun ρ =>
        (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_mem_iff ρ s t).trans
          (mark_truth ρ s t)⟩
    | atom symbol stage args =>
      cases symbol with
      | extensionalEq =>
        refine ⟨.forallE (.iff (mark .newest (args 0).weaken) (mark .newest (args 1).weaken)),
          ⟨mark_under_closed (args 0) (closed 0), mark_under_closed (args 1) (closed 1)⟩, ?_⟩
        intro ρ
        exact (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_atom_extensionalEq_iff
          ρ stage args).trans (forall_congr' fun x =>
            iff_congr (mark_under_truth ρ x (args 0)) (mark_under_truth ρ x (args 1)))
      | subset =>
        refine ⟨.forallE (.imp (mark .newest (args 0).weaken) (mark .newest (args 1).weaken)),
          ⟨mark_under_closed (args 0) (closed 0), mark_under_closed (args 1) (closed 1)⟩, ?_⟩
        intro ρ
        exact (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_atom_subset_iff
          ρ stage args).trans (forall_congr' fun x =>
            imp_congr (mark_under_truth ρ x (args 0)) (mark_under_truth ρ x (args 1)))
    | neg p ih =>
      obtain ⟨q, cq, sat⟩ := ih closed
      exact ⟨.neg q, cq, fun ρ => not_congr (sat ρ)⟩
    | conj p p' ih ih' =>
      obtain ⟨q, cq, sat⟩ := ih closed.1
      obtain ⟨q', cq', sat'⟩ := ih' closed.2
      exact ⟨.conj q q', ⟨cq, cq'⟩, fun ρ => and_congr (sat ρ) (sat' ρ)⟩
    | disj p p' ih ih' =>
      obtain ⟨q, cq, sat⟩ := ih closed.1
      obtain ⟨q', cq', sat'⟩ := ih' closed.2
      exact ⟨.disj q q', ⟨cq, cq'⟩, fun ρ => or_congr (sat ρ) (sat' ρ)⟩
    | imp p p' ih ih' =>
      obtain ⟨q, cq, sat⟩ := ih closed.1
      obtain ⟨q', cq', sat'⟩ := ih' closed.2
      exact ⟨.imp q q', ⟨cq, cq'⟩, fun ρ => imp_congr (sat ρ) (sat' ρ)⟩
    | iff p p' ih ih' =>
      obtain ⟨q, cq, sat⟩ := ih closed.1
      obtain ⟨q', cq', sat'⟩ := ih' closed.2
      exact ⟨.iff q q', ⟨cq, cq'⟩, fun ρ => iff_congr (sat ρ) (sat' ρ)⟩
    | forallE p ih =>
      obtain ⟨q, cq, sat⟩ := ih closed
      exact ⟨.forallE q, cq, fun ρ => forall_congr' (fun x => sat (ρ.push x))⟩
    | existsE p ih =>
      obtain ⟨q, cq, sat⟩ := ih closed
      exact ⟨.existsE q, cq, fun ρ => exists_congr (fun x => sat (ρ.push x))⟩
  intro n p closed ρ
  obtain ⟨q, cq, sat⟩ := translate p closed
  exact (sat ρ).trans ((expanded q cq (erase ρ)).trans
    (sat (@YesMetaZFC.SetTheory.image_env_l D D j n ρ)).symm)
