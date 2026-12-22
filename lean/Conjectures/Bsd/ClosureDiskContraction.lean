import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorDisk

open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

-- Compare the ordered-pair area from the question with the recursive
-- area used by the verified TensorDisk contraction theorem.
private lemma diskWedgeSum (p : Plane) (l : List Plane) :
    (l.map (wedge p)).sum = wedge p l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp [wedge_add, ih]

private lemma diskAreaEq (l : List Plane) :
    (∑ i : Fin l.length, ∑ j : Fin l.length,
      if i.val < j.val then wedge (l.get i) (l.get j) else 0) = area l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp at ih
    simp [Fin.sum_univ_succ, diskWedgeSum, ih, area_cons]
    exact add_comm _ _

-- Every path inside a fibre lifts to the map induced on that fibre.
private lemma diskPart {V I : Type} (G : Map V) (p : V → I)
    (conn : ∀ i : I, ∀ x y : V, p x = i → p y = i →
      Relation.ReflTransGen
        (fun a b : V => ∃ q : Fin 4, p (G.flip (a, q)).1 = i ∧ (G.flip (a, q)).1 = b) x y) :
    G.Part p := by
  intro i x y
  let F := G.induce (p · = i)
  have lift (u v : V) (path : Relation.ReflTransGen
      (fun a b : V => ∃ q : Fin 4, p (G.flip (a, q)).1 = i ∧ (G.flip (a, q)).1 = b) u v)
      (hu : p u = i) (hv : p v = i) : F.Reach ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction path with
    | refl => exact .refl _
    | @tail b c prev step ih =>
      obtain ⟨q, hq, rfl⟩ := step
      have hb : p b = i := by
        cases prev with
        | refl => exact hu
        | tail _ edge =>
          obtain ⟨r, hr, rfl⟩ := edge
          exact hr
      refine (ih hb).trans (Map.Adj.reach ?_)
      refine ⟨q, ?_⟩
      dsimp [F]
      rw [induce_flip_of_pos _ _ _ hq]
  exact lift x y (conn i x y x.property y.property) x.property y.property

theorem Conjectures.Bsd.ClosureDiskContraction : (by
  classical
  exact
    ∀ {V I : Type} [Fintype I] [Finite V]
        (flip : V × Fin 4 → V × Fin 4) (k : ℕ) (p : V → I) (s : Finset I),
        Function.Involutive flip →
        (let wedge : ℚ × ℚ → ℚ × ℚ → ℚ := fun x y => x.1 * y.2 - x.2 * y.1
         let area : List (ℚ × ℚ) → ℚ := fun l =>
           ∑ i : Fin l.length, ∑ j : Fin l.length,
             if i.val < j.val then wedge (l.get i) (l.get j) else 0
         let vertexArea : (V × Fin 4 → ℚ × ℚ) → V → ℚ := fun u v =>
           wedge (u (v, 0)) (u (v, 1) + u (v, 2) + u (v, 3)) +
             wedge (u (v, 1)) (u (v, 2) + u (v, 3)) + wedge (u (v, 2)) (u (v, 3))
         let Limited : Prop :=
           ∃ test : ((V × Fin 4) → ℚ) →ₗ[ℚ] (Fin k → ℚ),
             ∀ u : V × Fin 4 → ℚ × ℚ,
               (∀ v, ∑ q : Fin 4, u (v, q) = 0) → (∀ d, u (flip d) = -u d) →
               test (fun d => (u d).1) = 0 → (∑ᶠ v, vertexArea u v) = 0
         let Arc : I → I → Prop := fun i j =>
           i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ ∃ d : V × Fin 4, p d.1 = i ∧ p (flip d).1 = j
         let LowRank : (I → List I) → Prop := fun l =>
           ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ x y : I → I → ℚ,
             (∀ i j, x j i = -x i j) → (∀ i j, y j i = -y i j) →
             (∀ i, ((l i).map (x i)).sum = 0) → (∀ i, ((l i).map (y i)).sum = 0) →
             r x = 0 → ∑ i, area ((l i).map (fun j => (x i j, y i j))) = 0
         Limited →
         (∀ i : I, ∀ x y : V, p x = i → p y = i →
           Relation.ReflTransGen
             (fun a b : V => ∃ q : Fin 4, p (flip (a, q)).1 = i ∧ (flip (a, q)).1 = b) x y) →
         (∃ l : I → List I, (∀ i, (l i).Nodup) ∧ (∀ i j, j ∈ l i ↔ Arc i j) ∧ LowRank l) ∧
         (∀ (t : Finset I) (l : I → List I), (∀ i, (l i).Nodup) → (∀ i, i ∉ l i) →
           (∀ i ∉ t, l i = []) → LowRank l → ∑ i, (l i).length ≤ 200 * (t.card + k)))) := by
  classical
  intro V I inst fin flip k p s hf w ar va lim arcs low hl hp
  let G : Map V := ⟨flip, hf⟩
  have limited : G.Limited k := by
    obtain ⟨test, ht⟩ := hl
    refine ⟨test, fun u hu hz => ?_⟩
    have eq : Map.vertexArea u = va u := by
      funext v
      simp [Map.vertexArea, area_cons, va, w, Map.wedge]
      ring
    unfold totalArea
    rw [eq]
    exact ht u hu.sum (fun d => hu.neg d (by simp)) hz
  have eArea : ar = Map.area := funext diskAreaEq
  have eRank (l : I → List I) : low l ↔ Minor.LowRank l k := by
    unfold low
    rw [eArea]
    rfl
  constructor
  · obtain ⟨l, nod, mem, lr⟩ := Minor.contraction limited p (diskPart G p hp) s
    exact ⟨l, nod, fun i j => (mem i j).trans (G.mem_arcs p s (i,j)), (eRank l).mpr lr⟩
  · intro t l nod noLoops outside lr
    exact Minor.length_bound t l nod noLoops outside k ((eRank l).mp lr)
