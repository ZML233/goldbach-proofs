import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

theorem Conjectures.Vizing.DiameterTwoExteriorDegreeSumBound :
(by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let cov : SimpleGraph V → Finset V → Finset V → Prop :=
      fun K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : SimpleGraph V → Finset V → ℕ → Prop :=
      fun K T k => IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ cov K S T} k
    let N : SimpleGraph V → V → Finset V :=
      fun K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let deg : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
    minD G Finset.univ 4 →
    (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
    (∀ u : V, (∑ w ∈ (Finset.univ \ N G u), deg w) + 3 * (Fintype.card V - 1) ≤
      (Fintype.card V - 2) * (Finset.univ \ N G u).card) ∧
    (∀ (u : V) (d : ℕ), (∀ v : V, d ≤ deg v) →
      d ≤ Fintype.card V - 2 ∧
      3 * (Fintype.card V - 1) ≤ (Finset.univ \ N G u).card * (Fintype.card V - 2 - d))) := by
  classical
  intro V _ G
  dsimp only
  intro hdom hing
  let n := Fintype.card V
  let A (x y : V) := x = y ∨ G.Adj x y
  let D (w : V) : ℕ := (univ.filter (G.Adj w)).card
  let B (u : V) : Finset V := univ.filter (fun w => ¬ A u w)
  have hB (u : V) : univ \ (univ.filter (fun w => A w u)) = B u := by
    ext w
    simp [B,A,eq_comm,G.adj_comm]
  have hmin (S : Finset V) (hS : ∀ v : V, ∃ u ∈ S, A u v) : 4 ≤ S.card :=
    hdom.2 ⟨S, rfl, fun v _ => hS v⟩
  have hn : 4 ≤ n := by
    simpa [n] using hmin univ (fun v => ⟨v, mem_univ v, Or.inl rfl⟩)
  have hmiss (u v : V) : 3 ≤ ((B u).filter (fun w => ¬ A v w)).card := by
    let T := (B u).filter (fun w => ¬ A v w)
    change 3 ≤ T.card
    by_contra! h
    have hex : ∃ z : V, ∀ w ∈ T, A z w := by
      by_cases h2 : T.card = 2
      · obtain ⟨x,y,_,ht⟩ := card_eq_two.mp h2
        obtain ⟨z,hx,hy⟩ := hing x y
        have flip (t : V) (a : A t z) : A z t :=
          a.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
        refine ⟨z, fun w hw => ?_⟩
        have hv : w = x ∨ w = y := by simpa [ht] using hw
        rcases hv with rfl|rfl
        · exact flip w hx
        · exact flip w hy
      · let : Nonempty V := ⟨u⟩
        obtain ⟨z,hz⟩ := card_le_one_iff_subset_singleton.mp (show T.card ≤ 1 by omega)
        exact ⟨z, fun w hw => Or.inl ((mem_singleton.mp (hz hw)).symm)⟩
    obtain ⟨z,hz⟩ := hex
    have h4 := hmin {u,v,z} (fun w => by
      by_cases hu : A u w
      · exact ⟨u, by simp, hu⟩
      by_cases hv : A v w
      · exact ⟨v, by simp, hv⟩
      have hw : w ∈ T := by simp [T,B,hu,hv]
      exact ⟨z, by simp, hz w hw⟩)
    have h3 : ({u,v,z} : Finset V).card ≤ 3 := by
      have h1 := card_insert_le u ({v,z} : Finset V)
      have h2' := @card_le_two V _ v z
      omega
    omega
  have hbound (u : V) :
      (∑ w ∈ B u, D w) + 3 * (n-1) ≤ (n-2)*(B u).card := by
    let S : Finset V := univ.erase u
    let f (v w : V) : ℕ := if ¬ A v w then 1 else 0
    have hS : S.card = n-1 := by simp [S,n]
    have lower : 3 * (n-1) ≤ ∑ v ∈ S, ∑ w ∈ B u, f v w := by
      rw [← hS, Nat.mul_comm 3, ← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun v _ => by
        have h := sum_boole (R := ℕ) (fun w => ¬ A v w) (B u)
        have he : (∑ w ∈ B u, f v w) = ((B u).filter (fun w => ¬ A v w)).card := h
        rw [he]
        exact hmiss u v)
    have cols (w : V) (hw : w ∈ B u) : (∑ v ∈ S, f v w) + D w = n-2 := by
      have huw : ¬ A u w := (mem_filter.mp hw).2
      have hne : w ≠ u := fun e => huw (Or.inl e.symm)
      have hwa : ¬ G.Adj w u := fun ha => huw (Or.inr ha.symm)
      let R := S.erase w
      have hR : R.card = n-2 := by
        rw [show R.card = S.card - 1 from card_erase_of_mem (by simp [S,hne]), hS]
        omega
      have hr1 : (∑ v ∈ S, f v w) = ((R.filter (fun v => ¬ G.Adj w v))).card := by
        rw [show (∑ v ∈ S, f v w) = ∑ v ∈ R, f v w from by
          rw [← sum_erase_add _ _ (show w ∈ S by simp [S,hne])]
          simp [f,A,R]]
        have hboole : (∑ v ∈ R, if ¬ G.Adj w v then (1 : ℕ) else 0) =
            (R.filter (fun v => ¬ G.Adj w v)).card := sum_boole (R := ℕ) (fun v => ¬ G.Adj w v) R
        rw [← hboole]
        refine sum_congr rfl (fun v hv => ?_)
        have hnv : v ≠ w := (mem_erase.mp hv).1
        simp only [f,A,hnv,false_or]
        rw [G.adj_comm]
      have hr2 : D w = (R.filter (G.Adj w)).card := by
        unfold D
        congr 1
        ext v
        simp only [R,S,mem_filter,mem_erase,mem_univ,and_true,true_and]
        exact ⟨fun h => ⟨⟨fun e => by subst v; exact (G.ne_of_adj h rfl), fun e => by subst v; exact hwa h⟩,h⟩,
          fun h => h.2⟩
      rw [hr1,hr2,add_comm,card_filter_add_card_filter_not,hR]
    have hs : (∑ w ∈ B u, ∑ v ∈ S, f v w) + (∑ w ∈ B u, D w)
        = (n-2)*(B u).card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ w ∈ B u, (n-2) := sum_congr rfl cols
        _ = _ := by simp [Nat.mul_comm]
    rw [sum_comm] at lower
    omega
  constructor
  · intro u
    rw [hB]
    exact hbound u
  · intro u d hd
    rw [hB]
    have hu : D u ≤ n-2 := by
      have hm := hmiss u u
      have he : (B u).card + (D u + 1) = n := by
        have hb : B u = (univ.erase u).filter (fun w => ¬ G.Adj u w) := by
          ext w
          simp [B,A,eq_comm, and_comm]
        have hf : (univ.erase u).filter (G.Adj u) = univ.filter (G.Adj u) := by
          ext w
          simp only [mem_filter,mem_erase,mem_univ,and_true,true_and]
          exact ⟨fun h => h.2,fun h => ⟨fun e => by subst w; exact G.ne_of_adj h rfl,h⟩⟩
        have h := card_filter_add_card_filter_not (s := univ.erase u) (p := G.Adj u)
        rw [hf,← hb] at h
        simp [n,D] at *
        omega
      have hh := card_filter_le (B u) (fun w => ¬ A u w)
      omega
    have hd' : d ≤ n-2 := le_trans (hd u) hu
    refine ⟨hd', ?_⟩
    have hh : (B u).card*d ≤ ∑ w ∈ B u, D w := by
      simpa only [sum_const, Nat.nsmul_eq_mul] using
        (sum_le_sum (s := B u) (f := fun _ => d) (g := D) (fun w _ => hd w))
    have hb := hbound u
    change 3 * (n-1) ≤ (B u).card * (n-2-d)
    rw [Nat.mul_sub (B u).card (n-2) d, Nat.mul_comm (B u).card (n-2)]
    omega
