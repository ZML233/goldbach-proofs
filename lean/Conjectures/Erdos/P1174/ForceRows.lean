import Conjectures.Erdos.P1174.StarDefs

/-!
For each history, choose a centre and an action using only its predecessors.
After all rows have been chosen, one point records the restrictions of all
their colour functions. The history selection is made at this last point.
-/

namespace E1174

variable {H I J : Type} [LinearOrder I] [LinearOrder J]

/-- Only require rows whose earlier tags agree with the current history.
The selected histories will agree since their tags all come from one point. -/
private def accepts (T : Hist H) (B : Blocks H I J) (g : I → Action H I → I → ℕ)
    (h : H) (past : ∀ t, T.r t h → I × Action H I) (v : I) : Prop :=
  ∀ (t : H) (ht : T.r t h), (∀ u, T.r u t → T.tag t u = T.tag h u) →
    meets T B (past t ht).1 (past t ht).2 v ∧
      g (past t ht).1 (past t ht).2 v = T.tag h t

private theorem chooseRows [Nonempty I] (T : Hist H) (B : Blocks H I J)
    (g : I → Action H I → I → ℕ) :
    ∃ R : H → I × Action H I,
      (∀ h, (R h).2.1 = h) ∧
      (∀ h t, T.r t h → (R h).2.2 t = g (R t).1 (R t).2) ∧
      ∀ h, (∃ y, accepts T B g h (fun t _ => R t) y) →
        accepts T B g h (fun t _ => R t) (R h).1 := by
  classical
  let step (h : H) (past : ∀ t, T.r t h → I × Action H I) : I × Action H I :=
    (Classical.epsilon (accepts T B g h past), h,
      fun t => if ht : T.r t h then g (past t ht).1 (past t ht).2 else fun _ => 0)
  let R : H → I × Action H I := T.wf.fix step
  have eqn (h : H) : R h = step h (fun t _ => R t) := WellFounded.fix_eq T.wf step h
  refine ⟨R, ?_, ?_, ?_⟩
  · intro h
    rw [eqn h]
  · intro h t ht
    rw [eqn h]
    dsimp only [step]
    exact dite_eq_left ht
  · intro h ex
    rw [eqn h]
    exact Classical.epsilon_spec ex

theorem forceRows {H I J : Type} [LinearOrder I] [LinearOrder J] [Nonempty I]
    (T : Hist H) (B : Blocks H I J) : Forcing (meets T B) := by
  intro g
  obtain ⟨R, node, table, good⟩ := chooseRows T B g
  let z : H → I → ℕ := fun h => g (R h).1 (R h).2
  obtain ⟨y, later, label, record⟩ := B.cover (fun h => B.b (R h).1) z
  obtain ⟨s, c, inc, same, tag⟩ := T.repeatColor (fun h => z h y)
  have valid (m : ℕ) : accepts T B g (s m) (fun t _ => R t) (R (s m)).1 := by
    apply good
    refine ⟨y, ?_⟩
    intro t ht agree
    refine ⟨?_, (tag m t ht).symm⟩
    refine ⟨later t, ?_, ?_⟩
    · rw [node t]
      exact label t
    · intro u hu
      rw [node t] at hu
      rw [node t, table t u hu]
      exact ⟨record u, (tag m u (T.trans hu ht)).symm.trans (agree u hu).symm⟩
  have edge (n m : ℕ) (lt : n < m) :
      meets T B (R (s n)).1 (R (s n)).2 (R (s m)).1 ∧
      g (R (s n)).1 (R (s n)).2 (R (s m)).1 = c := by
    have hn := inc n m lt
    obtain ⟨hit, col⟩ := valid m (s n) hn
      (fun u hu => (tag n u hu).trans (tag m u (T.trans hu hn)).symm)
    exact ⟨hit, col.trans ((tag m (s n) hn).trans (same n))⟩
  exact ⟨fun n => (R (s n)).1, fun n => (R (s n)).2, c,
    fun n m lt => B.earlier (edge n m lt).1.1, edge⟩

end E1174
