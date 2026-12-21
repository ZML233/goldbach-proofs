import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
open SimpleGraph Finset
namespace AG85
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma count (h : G.Connected) : Fintype.card V ≤ G.edgeFinset.card+1 := by
  simpa only [Nat.card_eq_fintype_card,← edgeFinset_card] using h.card_vert_le_card_edgeSet_add_one
lemma size (h : G.Connected) (nt : ¬G.IsTree) : 3 ≤ Fintype.card V := by
  have l := count h
  have u := G.card_edgeFinset_le_card_choose_two
  have p := Fintype.card_pos_iff.mpr h.nonempty
  by_contra! e
  apply nt
  apply isTree_iff_connected_and_card.mpr
  refine ⟨h,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card]
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with q|q
  · rw [q] at u; change G.edgeFinset.card ≤ 0 at u; omega
  · rw [q] at u; change G.edgeFinset.card ≤ 1 at u; omega
lemma reg (h : G.Connected) (hv : 3 ≤ Fintype.card V) {d : ℕ}
    (r : G.IsRegularOfDegree d) : 2 ≤ d := by
  have l := count h
  have e := G.sum_degrees_eq_twice_card_edges
  simp only [show ∀ x, G.degree x = d from r,sum_const,card_univ,smul_eq_mul] at e
  by_contra! b
  have a := Nat.mul_le_mul_left (Fintype.card V) (show d ≤ 1 by omega)
  rw [mul_one] at a
  omega
lemma iso (h : G.Connected) (e : Fintype.card V = 2) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have l := count h
  have eq : G = ⊤ := by
    apply edgeFinset_inj.mp
    apply eq_of_subset_of_card_le (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two,e]
    change 1 ≤ G.edgeFinset.card
    omega
  rw [eq]
  exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq e)⟩
end AG85

theorem Conjectures.AntimagicGraphs.LosslessAssembly : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let P_A2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2 ≤ d → G.IsRegularOfDegree d → IsAntimagic G
  let P_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
      IsAntimagic G
  let P_A4 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → Fintype.card V ≤ G.maxDegree + 3 →
      IsAntimagic G
  let P_B0 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → IsAntimagic G
  let P_TreeGeTwoDegTwo : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card →
      IsAntimagic G
  let P_SubcubicCore : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      G.maxDegree + 3 < Fintype.card V →
      IsAntimagic G
  let P_HigherNonTreeCore : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → 4 ≤ G.maxDegree →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      G.maxDegree + 3 < Fintype.card V →
      IsAntimagic G
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → 3 ≤ Fintype.card V) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.Connected → 3 ≤ Fintype.card V → G.IsRegularOfDegree d → 2 ≤ d) ∧
    ((P_A3 ∧ P_TreeGeTwoDegTwo) → P_B1) ∧
    ((P_A2 ∧ P_A4 ∧ P_SubcubicCore) → P_B2) ∧
    ((P_A2 ∧ P_A4 ∧ P_B1 ∧ P_B2 ∧ P_HigherNonTreeCore) → P_B0) ∧
    ((P_A2 ∧ P_A3 ∧ P_A4 ∧ P_TreeGeTwoDegTwo ∧ P_SubcubicCore ∧ P_HigherNonTreeCore) → P_B0) ∧
    (P_B0 →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Fintype.card V ≠ 2 → IsAntimagic G) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) → IsAntimagic G))) := by
  classical
  intro I a2 a3 a4 b0 b1 b2 tree sub high
  have tr : a3 ∧ tree → b1 := by
    intro h V _ _ G _ ht n
    rcases le_or_gt ((univ.filter (fun v : V => G.degree v = 2)).card) 1 with l|l
    · exact h.1 V G ht n l
    exact h.2 V G ht n l
  have su : a2 ∧ a4 ∧ sub → b2 := by
    intro h V _ _ G _ co nt d
    have n := AG85.size co nt
    by_cases r : ∃ k, G.IsRegularOfDegree k
    · obtain ⟨k,r⟩ := r
      exact h.1 V G k (AG85.reg co n r) r
    rcases le_or_gt (Fintype.card V) (G.maxDegree+3) with l|l
    · exact h.2.1 V G co n l
    exact h.2.2 V G co nt d r l
  have all : a2 ∧ a4 ∧ b1 ∧ b2 ∧ high → b0 := by
    rintro ⟨r,a,t,b,g⟩ V _ _ G _ co n
    by_cases ht : G.IsTree
    · exact t V G ht n
    rcases le_or_gt G.maxDegree 3 with d|d
    · exact b V G co ht d
    by_cases reg : ∃ k, G.IsRegularOfDegree k
    · obtain ⟨k,z⟩ := reg
      exact r V G k (AG85.reg co n z) z
    rcases le_or_gt (Fintype.card V) (G.maxDegree+3) with l|l
    · exact a V G co n l
    exact g V G co ht d reg l
  refine ⟨fun _ _ _ _ _ => AG85.size,fun _ _ _ _ _ _ h v r => AG85.reg h v r,tr,su,all,?_,?_⟩
  · rintro ⟨r,a,m,t,s,g⟩
    exact all ⟨r,m,tr ⟨a,t⟩,su ⟨r,m,s⟩,g⟩
  intro h
  have f (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (co : G.Connected) (ne : Fintype.card V ≠ 2) : I G := by
    by_cases n : 3 ≤ Fintype.card V
    · exact h V G co n
    haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have e : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem (by
      intro x
      induction x with
      | _ x y => exact fun a => (show G.Adj x y from a).ne (Subsingleton.elim _ _))
    have z : G.edgeFinset = ∅ := edgeFinset_eq_empty.mpr (edgeSet_eq_empty.mp e)
    refine ⟨fun _ => 0,?_,fun _ _ _ => Subsingleton.elim _ _⟩
    rw [e,z,card_empty,Set.Icc_eq_empty_of_lt (by decide)]
    exact Set.bijOn_empty _
  exact ⟨f,fun V _ _ G _ co ne => f V G co (fun e => ne (AG85.iso co e))⟩
