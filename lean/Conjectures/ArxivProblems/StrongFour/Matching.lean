import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Each edge is stored in one direction. A maximal matching ensures that
   every remaining edge has a saturated endpoint. -/
namespace FourBlocks
open Finset
variable {V : Type} [DecidableEq V]

abbrev Edges (V : Type) := Finset (V × V)

def hit (e : V × V) (i : V) : ℕ :=
  if i = e.1 ∨ i = e.2 then 1 else 0

def deg (E : Edges V) (i : V) : ℕ := ∑ e ∈ E, hit e i

def Clean (E : Edges V) := ∀ e ∈ E, e.1 ≠ e.2

def Matching (M : Edges V) := ∀ i, deg M i ≤ 1

def Covered (M U : Edges V) :=
  ∀ e ∈ U, deg M e.1 = 1 ∨ deg M e.2 = 1

def Balanced (M U : Edges V) (a : V → ℕ) :=
  ∀ i, a i + deg U i + 2 * deg M i = 3

lemma deg_ins {e : V × V} {E : Edges V} (h : e ∉ E) (i : V) :
    deg (insert e E) i = hit e i + deg E i := sum_insert h

lemma hit_fst (e : V × V) : hit e e.1 = 1 := ite_eq_left (Or.inl rfl)
lemma hit_snd (e : V × V) : hit e e.2 = 1 := ite_eq_left (Or.inr rfl)

lemma miss_of_zero {E : Edges V} {i : V} (hz : deg E i = 0) {e : V × V} (he : e ∈ E) :
    i ≠ e.1 ∧ i ≠ e.2 := by
  rw [← insert_erase he, deg_ins (notMem_erase e E)] at hz
  exact ⟨fun hi => by rw [hi, hit_fst] at hz; omega,
    fun hi => by rw [hi, hit_snd] at hz; omega⟩

omit [DecidableEq V] in
lemma Clean.sub {E T : Edges V} (h : Clean E) (ht : T ⊆ E) : Clean T :=
  fun _ he => h _ (ht he)

lemma maximal_edges [Fintype V] (E : Edges V) (h : ∀ i, deg E i ≤ 2) :
    ∃ M U : Edges V, ∃ a : V → ℕ, M ∪ U = E ∧ Matching M ∧
      Covered M U ∧ Balanced M U a := by
  classical
  let S := E.powerset.filter Matching
  have h0 : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun i => by simp [deg]⟩
  obtain ⟨M,hM,hm⟩ := exists_max_image S card ⟨_,h0⟩
  obtain ⟨hsub,hmatch⟩ := mem_filter.mp hM
  have hme := mem_powerset.mp hsub
  let U := E \ M
  have hu : M ∪ U = E := union_sdiff_of_subset hme
  refine ⟨M, U, fun i => 3 - (deg U i + 2 * deg M i), hu, hmatch, ?_, ?_⟩
  · intro e he
    obtain ⟨heE,heM⟩ := mem_sdiff.mp he
    by_contra hn
    have hin : insert e M ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heE hme), ?_⟩
      intro i
      rw [deg_ins heM, hit]
      split
      next hi =>
        rcases hi with h₁ | h₂
        · subst i
          have := hmatch e.1
          have := not_or.mp hn
          omega
        · subst i
          have := hmatch e.2
          have := not_or.mp hn
          omega
      next => simpa using hmatch i
    have hh := hm _ hin
    rw [card_insert_of_notMem heM] at hh
    omega
  · intro i
    have hh : deg M i + deg U i = deg E i := by
      unfold deg
      rw [← sum_union (show Disjoint M U from disjoint_sdiff), hu]
    have he := h i
    have hm1 := hmatch i
    dsimp only
    omega

theorem orient_edges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ 2) :
    ∃ E : Edges V, Clean E ∧ (∀ i, deg E i ≤ 2) ∧
      ∀ i j, G.Adj i j → (i,j) ∈ E ∨ (j,i) ∈ E := by
  let f := Fintype.equivFin V
  let E : Edges V := univ.filter fun e => G.Adj e.1 e.2 ∧ f e.1 < f e.2
  have mem (e : V × V) : e ∈ E ↔ G.Adj e.1 e.2 ∧ f e.1 < f e.2 := by simp [E]
  refine ⟨E, fun e he => ((mem e).mp he).1.ne, ?_, ?_⟩
  · intro i
    apply le_trans _ (hd i)
    rw [← G.card_neighborFinset_eq_degree]
    unfold deg hit
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    let other (e : V × V) := if i = e.1 then e.2 else e.1
    apply card_le_card_of_injOn other
    · intro e he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      have had := ((mem e).mp he).1
      rw [mem_coe, G.mem_neighborFinset]
      unfold other
      split
      next hh => rw [hh]; exact had
      next hh => rw [hi.resolve_left hh]; exact had.symm
    · intro e he g hg heq
      obtain ⟨he,hi⟩ := mem_filter.mp he
      obtain ⟨hg,hj⟩ := mem_filter.mp hg
      have l := ((mem e).mp he).2
      have r := ((mem g).mp hg).2
      unfold other at heq
      split at heq <;> split at heq
      · exact Prod.ext (by grind) heq
      · have h₁ : i = g.2 := by grind
        have h₂ : e.1 = g.2 := by grind
        rw [h₂, heq] at l
        exact (lt_asymm l r).elim
      · have h₁ : i = e.2 := by grind
        have h₂ : e.2 = g.1 := by grind
        rw [h₂, heq] at l
        exact (lt_asymm l r).elim
      · exact Prod.ext heq (by grind)
  · intro i j hij
    rcases lt_or_gt_of_ne (f.injective.ne hij.ne) with h|h
    · exact Or.inl ((mem _).mpr ⟨hij,h⟩)
    · exact Or.inr ((mem _).mpr ⟨hij.symm,h⟩)

end FourBlocks
