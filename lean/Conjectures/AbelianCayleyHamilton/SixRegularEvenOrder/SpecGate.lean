/-
Adapted from AlspachSixReg 1.2.0, DOI 10.5281/zenodo.25157893.
We split the finite certificates, give their tables directly, and check
them with the original soundness theorems. The target module supplies
the five classical hypotheses in the same development.

MIT License

Copyright (c) 2026 Qian Peng and Peiwei Wu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace AlspachSixReg

structure FinAbelianGroup where
  order : Nat
  order_pos : 0 < order
  zero : Fin order
  add : Fin order → Fin order → Fin order
  neg : Fin order → Fin order
  assocLaw : ∀ x y z, add (add x y) z = add x (add y z)
  commLaw : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  negLaw : ∀ x, add (neg x) x = zero

namespace FinAbelianGroup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem add_zero (A : FinAbelianGroup) (x : Fin A.order) : A.add x A.zero = x := by
  rw [A.commLaw, A.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem add_right_neg (A : FinAbelianGroup) (x : Fin A.order) : A.add x (A.neg x) = A.zero := by
  rw [A.commLaw, A.negLaw]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem add_left_cancel (A : FinAbelianGroup) {x y z : Fin A.order}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.assocLaw, ← A.assocLaw, A.negLaw, A.zero_add, A.zero_add] at h1
  exact h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem add_right_cancel (A : FinAbelianGroup) {x y z : Fin A.order}
    (h : A.add y x = A.add z x) : y = z := by
  rw [A.commLaw y x, A.commLaw z x] at h
  exact A.add_left_cancel h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem neg_neg (A : FinAbelianGroup) (x : Fin A.order) : A.neg (A.neg x) = x := by
  apply A.add_left_cancel (x := A.neg x)
  rw [A.add_right_neg, A.negLaw]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem neg_zero (A : FinAbelianGroup) : A.neg A.zero = A.zero := by
  apply A.add_left_cancel (x := A.zero)
  rw [A.add_right_neg, A.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem neg_add (A : FinAbelianGroup) (x y : Fin A.order) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply A.add_left_cancel (x := A.add x y)
  rw [A.add_right_neg]
  calc
    A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
    _ = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by rw [A.add_right_neg, A.add_right_neg]
    _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := A.assocLaw _ _ _
    _ = A.add x (A.add (A.add y (A.neg x)) (A.neg y)) := by
      rw [← A.assocLaw (A.neg x) y (A.neg y), A.commLaw (A.neg x) y]
    _ = A.add x (A.add y (A.add (A.neg x) (A.neg y))) := by rw [A.assocLaw y (A.neg x) (A.neg y)]
    _ = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := (A.assocLaw x y _).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def IsInvolution (A : FinAbelianGroup) (x : Fin A.order) : Prop :=
  x ≠ A.zero ∧ A.add x x = A.zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem isInvolution_iff_neg (A : FinAbelianGroup) (x : Fin A.order) :
    A.IsInvolution x ↔ x ≠ A.zero ∧ A.neg x = x := by
  constructor
  · rintro ⟨hne, h2⟩
    refine ⟨hne, ?_⟩
    apply A.add_left_cancel (x := x)
    rw [A.add_right_neg, h2]
  · rintro ⟨hne, hneg⟩
    refine ⟨hne, ?_⟩
    conv => lhs; rhs; rw [← hneg]
    exact A.add_right_neg x

end FinAbelianGroup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def CayleyAdj (A : FinAbelianGroup) {d : Nat} (gens : Fin d → Fin A.order)
    (u v : Fin A.order) : Prop :=
  ∃ i : Fin d, A.add u (gens i) = v

inductive CayleyReach (A : FinAbelianGroup) {d : Nat} (gens : Fin d → Fin A.order) :
    Fin A.order → Fin A.order → Prop where
  | refl (x : Fin A.order) : CayleyReach A gens x x
  | step {x y z : Fin A.order} :
      CayleyReach A gens x y → CayleyAdj A gens y z → CayleyReach A gens x z

structure SixRegCayley (A : FinAbelianGroup) where
  gens : Fin 6 → Fin A.order
  gens_ne_zero : ∀ i : Fin 6, gens i ≠ A.zero
  gens_inj : Function.Injective gens
  gens_neg_closed : ∀ i : Fin 6, ∃ j : Fin 6, A.neg (gens i) = gens j
  connected : ∀ x y : Fin A.order, CayleyReach A gens x y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem SixRegCayley.adj_symm {A : FinAbelianGroup} (S : SixRegCayley A)
    {u v : Fin A.order} (h : CayleyAdj A S.gens u v) : CayleyAdj A S.gens v u := by
  rcases h with ⟨i, hi⟩
  rcases S.gens_neg_closed i with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [← hi, ← hj, A.assocLaw, A.add_right_neg, A.add_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem SixRegCayley.adj_irrefl {A : FinAbelianGroup} (S : SixRegCayley A)
    (u : Fin A.order) : ¬ CayleyAdj A S.gens u u := by
  rintro ⟨i, hi⟩
  have h0 : A.add u (S.gens i) = A.add u A.zero := by rw [hi, A.add_zero]
  exact S.gens_ne_zero i (A.add_left_cancel h0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def SameUndirEdge {n : Nat} (u v a b : Fin n) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem SameUndirEdge.refl {n : Nat} (u v : Fin n) : SameUndirEdge u v u v :=
  Or.inl ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem SameUndirEdge.symm_pair {n : Nat} {u v a b : Fin n}
    (h : SameUndirEdge u v a b) : SameUndirEdge v u a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem SameUndirEdge.comm {n : Nat} {u v a b : Fin n}
    (h : SameUndirEdge u v a b) : SameUndirEdge a b u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def cycNext {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def IsBijective {α β : Type _} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem IsBijective.comp {α β γ : Type _} {f : β → γ} {g : α → β}
    (hf : IsBijective f) (hg : IsBijective g) : IsBijective (fun x => f (g x)) :=
  ⟨fun _ _ h => hg.1 _ _ (hf.1 _ _ h), fun z =>
    let ⟨y, hy⟩ := hf.2 z
    let ⟨x, hx⟩ := hg.2 y
    ⟨x, by dsimp only; rw [hx, hy]⟩⟩

structure IsHamiltonCycle (n : Nat) (adj : Fin n → Fin n → Prop) (cyc : Fin n → Fin n) : Prop where
  n_ge_three : 3 ≤ n
  bijective : IsBijective cyc
  step_adj : ∀ i : Fin n, adj (cyc i) (cyc (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) n_ge_three) i))

structure SimpleThreeDecomp (n : Nat) (adj : Fin n → Fin n → Prop) where
  n_ge_three : 3 ≤ n
  cyc : Fin 3 → Fin n → Fin n
  is_ham : ∀ c : Fin 3, IsHamiltonCycle n adj (cyc c)
  edge_disjoint : ∀ (c₁ c₂ : Fin 3), c₁ ≠ c₂ → ∀ (i j : Fin n),
    ¬ SameUndirEdge
        (cyc c₁ i) (cyc c₁ (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) n_ge_three) i))
        (cyc c₂ j) (cyc c₂ (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) n_ge_three) j))
  edge_cover : ∀ u v : Fin n, adj u v →
    ∃ (c : Fin 3) (i : Fin n),
      SameUndirEdge u v (cyc c i) (cyc c (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) n_ge_three) i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def HasSimpleThreeDecomp (n : Nat) (adj : Fin n → Fin n → Prop) : Prop :=
  Nonempty (SimpleThreeDecomp n adj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def HasThreeHamiltonDecomp (A : FinAbelianGroup) (S : SixRegCayley A) : Prop :=
  HasSimpleThreeDecomp A.order (CayleyAdj A S.gens)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem HasSimpleThreeDecomp.transport {n m : Nat}
    {adj₁ : Fin n → Fin n → Prop} {adj₂ : Fin m → Fin m → Prop}
    (f : Fin n → Fin m) (hf : IsBijective f)
    (hadj : ∀ u v : Fin n, adj₁ u v ↔ adj₂ (f u) (f v))
    (h : HasSimpleThreeDecomp n adj₁) :
    HasSimpleThreeDecomp m adj₂ := by
  rcases h with ⟨h⟩
  have hnm : n = m := by
    have fin_le : ∀ {a b : Nat} (g : Fin a → Fin b), (∀ x y, g x = g y → x = y) → a ≤ b := by
      intro a
      induction a with
      | zero => intro _ _ _; exact Nat.zero_le _
      | succ a ih =>
        intro b g hg
        cases b with
        | zero => exact False.elim (Fin.elim0 (g ⟨0, Nat.zero_lt_succ a⟩))
        | succ b =>
          apply Nat.succ_le_succ
          let last : Fin (b + 1) := g ⟨a, Nat.lt_succ_self a⟩
          let g' : Fin a → Fin b := fun x =>
            let y := g ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self a)⟩
            if hlt : y.val < last.val then
              ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ last.isLt)⟩
            else
              ⟨y.val - 1, by
                have hne : y ≠ last := fun heq =>
                  Nat.ne_of_lt x.isLt (congrArg Fin.val (hg _ _ heq))
                have hgt : last.val < y.val := by
                  cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
                  | inl h1 => exact h1
                  | inr h1 => exact False.elim (hne (Fin.ext h1.symm))
                omega⟩
          apply ih g'
          intro x₁ x₂ hx
          let y₁ := g ⟨x₁.val, Nat.lt_trans x₁.isLt (Nat.lt_succ_self a)⟩
          let y₂ := g ⟨x₂.val, Nat.lt_trans x₂.isLt (Nat.lt_succ_self a)⟩
          have hne₁ : y₁ ≠ last := fun heq => Nat.ne_of_lt x₁.isLt (congrArg Fin.val (hg _ _ heq))
          have hne₂ : y₂ ≠ last := fun heq => Nat.ne_of_lt x₂.isLt (congrArg Fin.val (hg _ _ heq))
          have hv : (g' x₁).val = (g' x₂).val := congrArg Fin.val hx
          have hy_eq : y₁ = y₂ := by
            by_cases h1 : y₁.val < last.val <;> by_cases h2 : y₂.val < last.val
            · have hv' : y₁.val = y₂.val := by
                simpa only [g', y₁, y₂, dite_eq_left h1, dite_eq_left h2] using hv
              exact Fin.ext hv'
            · have hv' : y₁.val = y₂.val - 1 := by
                simpa only [g', y₁, y₂, dite_eq_left h1, dite_eq_right h2] using hv
              have hgt2 : last.val < y₂.val := by
                cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h2) with
                | inl h => exact h
                | inr h => exact False.elim (hne₂ (Fin.ext h.symm))
              omega
            · have hv' : y₁.val - 1 = y₂.val := by
                simpa only [g', y₁, y₂, dite_eq_right h1, dite_eq_left h2] using hv
              have hgt1 : last.val < y₁.val := by
                cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h1) with
                | inl h => exact h
                | inr h => exact False.elim (hne₁ (Fin.ext h.symm))
              omega
            · have hv' : y₁.val - 1 = y₂.val - 1 := by
                simpa only [g', y₁, y₂, dite_eq_right h1, dite_eq_right h2] using hv
              have hgt1 : last.val < y₁.val := by
                cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h1) with
                | inl h => exact h
                | inr h => exact False.elim (hne₁ (Fin.ext h.symm))
              have hgt2 : last.val < y₂.val := by
                cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h2) with
                | inl h => exact h
                | inr h => exact False.elim (hne₂ (Fin.ext h.symm))
              exact Fin.ext (by omega)
          have hfin := hg ⟨x₁.val, Nat.lt_trans x₁.isLt (Nat.lt_succ_self a)⟩
                          ⟨x₂.val, Nat.lt_trans x₂.isLt (Nat.lt_succ_self a)⟩ hy_eq
          have hval : x₁.val = x₂.val := congrArg (fun z : Fin (a + 1) => z.val) hfin
          exact Fin.ext hval
    have hle1 : n ≤ m := fin_le f hf.1
    have hinv_ex : ∀ y : Fin m, ∃ x : Fin n, f x = y := hf.2
    let inv : Fin m → Fin n := fun y => Classical.choose (hinv_ex y)
    have hinv_inj : ∀ y₁ y₂, inv y₁ = inv y₂ → y₁ = y₂ := by
      intro y₁ y₂ heq
      have h1 : f (inv y₁) = y₁ := Classical.choose_spec (hinv_ex y₁)
      have h2 : f (inv y₂) = y₂ := Classical.choose_spec (hinv_ex y₂)
      rw [← h1, ← h2, heq]
    have hle2 : m ≤ n := fin_le inv hinv_inj
    exact Nat.le_antisymm hle1 hle2
  subst hnm
  exact ⟨
    { n_ge_three := h.n_ge_three
      cyc := fun c i => f (h.cyc c i)
      is_ham := fun c =>
        { n_ge_three := h.n_ge_three
          bijective := IsBijective.comp hf (h.is_ham c).bijective
          step_adj := fun i => (hadj _ _).mp ((h.is_ham c).step_adj i) }
      edge_disjoint := fun c₁ c₂ hne i j hsame => by
        apply h.edge_disjoint c₁ c₂ hne i j
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hf.1 _ _ h1, hf.1 _ _ h2⟩
        · exact Or.inr ⟨hf.1 _ _ h1, hf.1 _ _ h2⟩
      edge_cover := fun u v huv => by
        rcases hf.2 u with ⟨u', rfl⟩
        rcases hf.2 v with ⟨v', rfl⟩
        rcases h.edge_cover u' v' ((hadj u' v').mpr huv) with ⟨c, i, hsame⟩
        refine ⟨c, i, ?_⟩
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩ }⟩

structure EdgeIdGraph (n m : Nat) where
  ends : Fin m → Fin n × Fin n
  no_loops : ∀ e : Fin m, (ends e).1 ≠ (ends e).2

structure IsEdgeIdHamiltonCycle {n m : Nat} (G : EdgeIdGraph n m)
    (verts : Fin n → Fin n) (edges : Fin n → Fin m) : Prop where
  n_ge_three : 3 ≤ n
  verts_bij : IsBijective verts
  edges_inj : Function.Injective edges
  step_ends : ∀ i : Fin n,
    SameUndirEdge
      (verts i)
      (verts (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) n_ge_three) i))
      (G.ends (edges i)).1
      (G.ends (edges i)).2

structure EdgeIdTwoDecomp {n : Nat} (G : EdgeIdGraph n (2 * n)) where
  n_ge_three : 3 ≤ n
  verts : Fin 2 → Fin n → Fin n
  edges : Fin 2 → Fin n → Fin (2 * n)
  is_ham : ∀ c : Fin 2, IsEdgeIdHamiltonCycle G (verts c) (edges c)
  edge_disjoint : ∀ i j : Fin n, edges ⟨0, by decide⟩ i ≠ edges ⟨1, by decide⟩ j
  edge_cover : ∀ e : Fin (2 * n), ∃ (c : Fin 2) (i : Fin n), edges c i = e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def HasEdgeIdTwoDecomp {n : Nat} (G : EdgeIdGraph n (2 * n)) : Prop :=
  Nonempty (EdgeIdTwoDecomp G)

structure EdgeIdThreeDecomp {n : Nat} (G : EdgeIdGraph n (3 * n)) where
  n_ge_three : 3 ≤ n
  verts : Fin 3 → Fin n → Fin n
  edges : Fin 3 → Fin n → Fin (3 * n)
  is_ham : ∀ c : Fin 3, IsEdgeIdHamiltonCycle G (verts c) (edges c)
  edge_disjoint : ∀ (c₁ c₂ : Fin 3), c₁ ≠ c₂ → ∀ i j : Fin n, edges c₁ i ≠ edges c₂ j
  edge_cover : ∀ e : Fin (3 * n), ∃ (c : Fin 3) (i : Fin n), edges c i = e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def HasEdgeIdThreeDecomp {n : Nat} (G : EdgeIdGraph n (3 * n)) : Prop :=
  Nonempty (EdgeIdThreeDecomp G)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem HasEdgeIdThreeDecomp.toSimple {n : Nat} {adj : Fin n → Fin n → Prop}
    (G : EdgeIdGraph n (3 * n))
    (hsimple : ∀ e₁ e₂ : Fin (3 * n),
      SameUndirEdge (G.ends e₁).1 (G.ends e₁).2 (G.ends e₂).1 (G.ends e₂).2 → e₁ = e₂)
    (hmatch : ∀ u v : Fin n, adj u v ↔ ∃ e : Fin (3 * n), SameUndirEdge u v (G.ends e).1 (G.ends e).2)
    (hadj_symm : ∀ u v : Fin n, adj u v → adj v u)
    (h : HasEdgeIdThreeDecomp G) :
    HasSimpleThreeDecomp n adj := by
  have _ := hadj_symm
  rcases h with ⟨h⟩
  exact ⟨
    { n_ge_three := h.n_ge_three
      cyc := h.verts
      is_ham := fun c =>
        { n_ge_three := h.n_ge_three
          bijective := (h.is_ham c).verts_bij
          step_adj := fun i => (hmatch _ _).mpr ⟨h.edges c i, (h.is_ham c).step_ends i⟩ }
      edge_disjoint := fun c₁ c₂ hne i j hsame => by
        have h1 := (h.is_ham c₁).step_ends i
        have h2 := (h.is_ham c₂).step_ends j
        have heq : SameUndirEdge (G.ends (h.edges c₁ i)).1 (G.ends (h.edges c₁ i)).2
                                 (G.ends (h.edges c₂ j)).1 (G.ends (h.edges c₂ j)).2 := by
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
          rcases hsame with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [SameUndirEdge]
        exact h.edge_disjoint c₁ c₂ hne i j (hsimple _ _ heq)
      edge_cover := fun u v huv => by
        rcases (hmatch u v).mp huv with ⟨e, he⟩
        rcases h.edge_cover e with ⟨c, i, rfl⟩
        refine ⟨c, i, ?_⟩
        have hs := (h.is_ham c).step_ends i
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hs with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · exact Or.inl ⟨ha.trans hc.symm, hb.trans hd.symm⟩
        · exact Or.inr ⟨ha.trans hd.symm, hb.trans hc.symm⟩
        · exact Or.inr ⟨ha.trans hd.symm, hb.trans hc.symm⟩
        · exact Or.inl ⟨ha.trans hc.symm, hb.trans hd.symm⟩ }⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem spec_gate_rfl_1 : cycNext (by decide : 0 < 5) ⟨4, by decide⟩ = ⟨0, by decide⟩ := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem spec_gate_rfl_2 : cycNext (by decide : 0 < 5) ⟨2, by decide⟩ = ⟨3, by decide⟩ := rfl

end AlspachSixReg
