import Conjectures.CaccettaHaggkvist.SmallOutdegreeFrontierEndpoint
import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow
import Conjectures.CaccettaHaggkvist.FullBipartiteGirthAndSeymourSpirkl

/- SPDX-License-Identifier: Apache-2.0
The remaining hypothesis concerns only nonbipartite digraphs without
triangles. The degree-seven window and the bipartite endpoint close
two cases outright. In the last case use the shortest cycle to invoke
the appropriate general order estimate on the constant unit weights.
-/

open Finset Conjectures.CaccettaHaggkvist in
theorem Conjectures.CaccettaHaggkvist.NonbipartiteGeneralGirthParentAssembly : (
by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Frontier : Rel → Finset V → Finset V := fun A X =>
        Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let StrongConn : Rel → Prop := fun A => ∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v
      let Oriented : Rel → Prop := fun A => ∀ u v : V, A u v → ¬ A v u
      let VertexTrans : Rel → Prop := fun A =>
        ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      ∀ A r, Prem A r → 5 ≤ r → r ≠ 7 → StrongConn A → Oriented A → ¬ VertexTrans A →
        (¬ ∃ f : V → Bool, ∀ u v : V, A u v → f u ≠ f v) →
        (∃ S : Finset V, IndepSet A S ∧ (Fintype.card V + r - 1) / r + 2 ≤ 2 * S.card) →
        (∃ X : Finset V, X.Nonempty ∧ X ∪ Frontier A X ≠ Finset.univ ∧ (Frontier A X).card < r) →
        2 * r < Fintype.card V → Fintype.card V + 3 * r ≤ 2 * r * r →
        (3 * r < Fintype.card V → Fintype.card V ≤ 4 * r → 100000 * r < 28866 * Fintype.card V) →
        ¬ Cycle A 3 →
        (∃ m, 4 ≤ m ∧ Cycle A m ∧ T m * (r : ℝ) ≤ (Fintype.card V : ℝ)) →
        Target A r) →
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      ∀ A r, Prem A r → Target A r)
) := by
  classical
  intro T core
  apply SmallOutdegreeFrontierEndpoint
  intro V _ _ R O Walk Fr C Prem Target Conn Orient VT Indep A r p five conn orient vt indep
    cut low high dense anyCycle
  have rp : 0 < r := p.1
  by_cases seven : r = 7
  · subst r
    -- The frontier already gives 14 < n and n + 21 ≤ 98.
    exact TargetOutdegreeSevenWindow V A p (by omega) (by omega)
  by_cases alt : ∃ f : V → Bool, ∀ u v, A u v → f u ≠ f v
  · obtain ⟨f,col⟩ := alt
    obtain ⟨m,mp,_,l,h⟩ := (FullBipartiteGirthAndSeymourSpirkl.2.1 V A f r
      p.2.1 col rp p.2.2).1
    exact ⟨m,mp,(Nat.le_div_iff_mul_le rp).mpr (by omega),h⟩
  by_cases triangle : C A 3
  · exact ⟨3,by decide,(Nat.le_div_iff_mul_le rp).mpr (by omega),triangle⟩
  apply core V A r p five seven conn orient vt alt indep cut low high dense triangle
  have get : ∃ m, 2 ≤ m ∧ C A m := by
    obtain ⟨k,u,_,v⟩ := anyCycle
    exact ⟨k,u,v⟩
  let m := Nat.find get
  have mp : 2 ≤ m := (Nat.find_spec get).1
  have cyc : C A m := (Nat.find_spec get).2
  have few : ∀ k, 2 ≤ k → k < m → ¬ C A k :=
    fun k u l h => Nat.find_min get l ⟨u,h⟩
  have ne2 : m ≠ 2 := by
    rintro eq
    have two : C A 2 := eq ▸ cyc
    obtain ⟨f,_,e⟩ := two
    have a : A (f 0) (f 1) := e 0
    have b : A (f 1) (f 0) := e 1
    exact orient _ _ a b
  have ne3 : m ≠ 3 := fun eq => triangle (eq ▸ cyc)
  have ge : 4 ≤ m := by omega
  refine ⟨m,ge,cyc,?_⟩
  have deg (x : V) : (r:ℝ) ≤ ∑ _ ∈ O A x, (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast p.2.2 x
  have g : T m * r ≤ ∑ _ : V, (1:ℝ) := by
    by_cases range : 6 ≤ m ∧ m ≤ 16
    · exact ReturningWalkMidGirthOrderBound V A (fun _ => 1) r m p.2.1
        (fun _ => zero_lt_one) (by positivity) deg range.1 range.2 few
    exact WeightedHarmonicAndHighGirthOrderBound.2.2 V A (fun _ => 1) r m p.2.1
      (fun _ => zero_lt_one) (by positivity) deg (by omega) few
  simpa using g
