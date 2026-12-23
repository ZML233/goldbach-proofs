import Conjectures.ArxivProblems.TriangularMinusOne.StarContourThree
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPath4
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairsHelper
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoPairsCase1

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.2 (`ExcessTwoPairs2`): **Lemma 6.2 (`lemma_pairs`)**.
On a `HomotopyDiskPlane` with `(7, 7, 5, 5)` exceptional vertices `{u₁, u₂, v₁, v₂}`,
if `u₁ ~ v₁`, then `u₂ ~ v₂`.

Proof by taking a shortest path `P` from `u₂` to `v₂` and splitting on `u₁, v₁ ∈ V_P`:
- **Case 1 (`u₁ ∉ V_P ∧ v₁ ∉ V_P`)**: `pairs_case1_disjoint` (`ExcessTwoPairsCase1`).
- **Case 2 (`u₁ ∈ V_P ∧ v₁ ∉ V_P`)**: `three_star_contour_eq` at `u₁` forces a parallel
  regular strip between `P_L` and `P_R`; `adj_of_parallel_strip_cw`/`ccw` yields `u₂ ~ v₂`.
- **Case 3 (`v₁ ∈ V_P ∧ u₁ ∉ V_P`)**: `three_star_contour_eq` at `v₁` has no solution.
- **Case 4 (`u₁ ∈ V_P ∧ v₁ ∈ V_P`)**: `u₁, v₁` are consecutive on `P`; `deg5_shortest_gap_mid`
  gives `b₂.1 + b₂.2 ≥ 1`, contradicting `four_vert_path_contour_eq` (`-2` or `-1`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.2.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoPairs2

variable {D V : Type*}

/-! ### Part 0: Concrete `unitVec` and `Fin 6` reduction lemmas -/

private lemma unitVec_0 : unitVec 0 = (1, 0) := rfl
private lemma unitVec_1 : unitVec 1 = (0, 1) := rfl
private lemma unitVec_2 : unitVec 2 = (-1, 1) := rfl
private lemma unitVec_3 : unitVec 3 = (-1, 0) := rfl
private lemma unitVec_4 : unitVec 4 = (0, -1) := rfl
private lemma unitVec_5 : unitVec 5 = (1, -1) := rfl

private lemma fin6_neg_ofNat_1 : (-Fin.ofNat 6 1 : Fin 6) = 5 := by decide
private lemma fin6_neg_ofNat_2 : (-Fin.ofNat 6 2 : Fin 6) = 4 := by decide
private lemma fin6_neg_ofNat_3 : (-Fin.ofNat 6 3 : Fin 6) = 3 := by decide
private lemma fin6_neg_ofNat_4 : (-Fin.ofNat 6 4 : Fin 6) = 2 := by decide
private lemma fin6_neg_ofNat_5 : (-Fin.ofNat 6 5 : Fin 6) = 1 := by decide
private lemma fin6_neg_ofNat_6 : (-Fin.ofNat 6 6 : Fin 6) = 0 := by decide

private lemma fin6_eq (d : Fin 6) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  fin_cases d <;> simp

private lemma cone_fin6_coords (d : Fin 6) (p q : ℕ) (hp : 1 ≤ p) (a : Eis)
    (h : a = (p * (unitVec d).1 + q * (unitVec (d + 1)).1, p * (unitVec d).2 + q * (unitVec (d + 1)).2) ∨
         a = (p * (unitVec d).1 + q * (unitVec (d - 1)).1, p * (unitVec d).2 + q * (unitVec (d - 1)).2)) :
    (d = 0 → (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (1 ≤ a.1 ∧ a.2 ≤ 0 ∧ 1 ≤ a.1 + a.2)) ∧
    (d = 1 → (a.1 ≤ 0 ∧ 1 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2 ∧ 1 ≤ a.2)) ∧
    (d = 2 → (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ 0) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2)) ∧
    (d = 3 → (a.1 ≤ -1 ∧ a.2 ≤ 0 ∧ a.1 + a.2 ≤ -1) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ -1)) ∧
    (d = 4 → (a.1 ≤ 0 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1) ∨ (0 ≤ a.1 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1)) ∧
    (d = 5 → (0 ≤ a.1 ∧ a.2 ≤ -1) ∨ (1 ≤ a.1 ∧ a.2 ≤ -1)) := by
  rcases fin6_eq d with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h with h | h <;>
    (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
     simp only [show (0 : Fin 6) + 1 = 1 by decide, show (1 : Fin 6) + 1 = 2 by decide,
       show (2 : Fin 6) + 1 = 3 by decide, show (3 : Fin 6) + 1 = 4 by decide,
       show (4 : Fin 6) + 1 = 5 by decide, show (5 : Fin 6) + 1 = 0 by decide,
       show (0 : Fin 6) - 1 = 5 by decide, show (1 : Fin 6) - 1 = 0 by decide,
       show (2 : Fin 6) - 1 = 1 by decide, show (3 : Fin 6) - 1 = 2 by decide,
       show (4 : Fin 6) - 1 = 3 by decide, show (5 : Fin 6) - 1 = 4 by decide,
       unitVec_0, unitVec_1, unitVec_2, unitVec_3, unitVec_4, unitVec_5] at h1 h2
     refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hd <;> (try exact absurd hd (by decide))
     all_goals (first | left; omega | right; omega))

/-! ### Part 1: Cone and turn-characterization lemmas for shortest regular-interior paths -/

private lemma sum_unitVec_pair_split {n : ℕ} (f : Fin n → Fin 6) (d₁ d₂ : Fin 6) (hne : d₁ ≠ d₂)
    (hmem : ∀ i, f i = d₁ ∨ f i = d₂) (h0 : 0 < n) (hf0 : f ⟨0, h0⟩ = d₁) :
    ∃ p q : ℕ, 1 ≤ p ∧ p + q = n ∧
      (∑ i : Fin n, unitVec (f i)) =
        (p * (unitVec d₁).1 + q * (unitVec d₂).1, p * (unitVec d₁).2 + q * (unitVec d₂).2) ∧
      (Finset.univ.filter (fun i : Fin n => f i = d₁)).card = p ∧
      (Finset.univ.filter (fun i : Fin n => f i = d₂)).card = q := by
  let S₁ := Finset.univ.filter (fun i : Fin n => f i = d₁)
  let S₂ := Finset.univ.filter (fun i : Fin n => f i = d₂)
  refine ⟨S₁.card, S₂.card, ?_, ?_, ?_, rfl, rfl⟩
  · exact Finset.card_pos.mpr ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩⟩
  · have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hun : S₁ ∪ S₂ = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
      exact hmem i
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
  · have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hun : S₁ ∪ S₂ = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
      exact hmem i
    rw [← hun, Finset.sum_union hdisj]
    have hs1 : (∑ i ∈ S₁, unitVec (f i)) = ((S₁.card : ℤ) * (unitVec d₁).1, (S₁.card : ℤ) * (unitVec d₁).2) := by
      calc (∑ i ∈ S₁, unitVec (f i)) = ∑ _i ∈ S₁, unitVec d₁ :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = (S₁.card : ℕ) • unitVec d₁ := Finset.sum_const _
        _ = ((S₁.card : ℤ) * (unitVec d₁).1, (S₁.card : ℤ) * (unitVec d₁).2) := by
            ext <;> simp [nsmul_eq_mul]
    have hs2 : (∑ i ∈ S₂, unitVec (f i)) = ((S₂.card : ℤ) * (unitVec d₂).1, (S₂.card : ℤ) * (unitVec d₂).2) := by
      calc (∑ i ∈ S₂, unitVec (f i)) = ∑ _i ∈ S₂, unitVec d₂ :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = (S₂.card : ℕ) • unitVec d₂ := Finset.sum_const _
        _ = ((S₂.card : ℤ) * (unitVec d₂).1, (S₂.card : ℤ) * (unitVec d₂).2) := by
            ext <;> simp [nsmul_eq_mul]
    rw [hs1, hs2]; rfl

private lemma cone_fin6_elim {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (r : ℕ) (d : Fin 6) (hd : (-Fin.ofNat 6 r : Fin 6) = d) (a : Eis)
    (ha : (∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg (-Fin.ofNat 6 r) i)) = a) :
    (d = 0 → (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (1 ≤ a.1 ∧ a.2 ≤ 0 ∧ 1 ≤ a.1 + a.2)) ∧
    (d = 1 → (a.1 ≤ 0 ∧ 1 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2 ∧ 1 ≤ a.2)) ∧
    (d = 2 → (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ 0) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2)) ∧
    (d = 3 → (a.1 ≤ -1 ∧ a.2 ≤ 0 ∧ a.1 + a.2 ≤ -1) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ -1)) ∧
    (d = 4 → (a.1 ≤ 0 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1) ∨ (0 ≤ a.1 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1)) ∧
    (d = 5 → (0 ≤ a.1 ∧ a.2 ≤ -1) ∨ (1 ≤ a.1 ∧ a.2 ≤ -1)) := by
  subst hd; subst ha
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  rcases shortest_reg_path_two_dirs huv hS hreg (-Fin.ofNat 6 r) with hL | hR
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg (-Fin.ofNat 6 r)) (-Fin.ofNat 6 r) ((-Fin.ofNat 6 r) + 1)
      (by generalize -Fin.ofNat 6 r = k; fin_cases k <;> decide) hL hpos (pathDirs_zero G P hS.1 hreg _)
    exact cone_fin6_coords (-Fin.ofNat 6 r) p q hp _ (Or.inl hsp)
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg (-Fin.ofNat 6 r)) (-Fin.ofNat 6 r) ((-Fin.ofNat 6 r) - 1)
      (by generalize -Fin.ofNat 6 r = k; fin_cases k <;> decide) (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg _)
    exact cone_fin6_coords (-Fin.ofNat 6 r) p q hp _ (Or.inr hsp)

private lemma cone_ne_zero (d : Fin 6) {a : Eis}
    (h : (d = 0 → (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (1 ≤ a.1 ∧ a.2 ≤ 0 ∧ 1 ≤ a.1 + a.2)) ∧
         (d = 1 → (a.1 ≤ 0 ∧ 1 ≤ a.2 ∧ 1 ≤ a.1 + a.2) ∨ (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 1 ≤ a.1 + a.2 ∧ 1 ≤ a.2)) ∧
         (d = 2 → (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ 0) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2)) ∧
         (d = 3 → (a.1 ≤ -1 ∧ a.2 ≤ 0 ∧ a.1 + a.2 ≤ -1) ∨ (a.1 ≤ -1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ -1)) ∧
         (d = 4 → (a.1 ≤ 0 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1) ∨ (0 ≤ a.1 ∧ a.2 ≤ -1 ∧ a.1 + a.2 ≤ -1)) ∧
         (d = 5 → (0 ≤ a.1 ∧ a.2 ≤ -1) ∨ (1 ≤ a.1 ∧ a.2 ≤ -1))) :
    a ≠ (0, 0) := by
  intro ha; rw [ha] at h; fin_cases d <;> simp_all

private lemma shortest_reg_path_cone {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) :
    let a := ∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg dir₀ i)
    (∃ p q : ℕ, 1 ≤ p ∧ p + q = P.length ∧
      a = (p * (unitVec dir₀).1 + q * (unitVec (dir₀ + 1)).1,
           p * (unitVec dir₀).2 + q * (unitVec (dir₀ + 1)).2)) ∨
    (∃ p q : ℕ, 1 ≤ p ∧ p + q = P.length ∧
      a = (p * (unitVec dir₀).1 + q * (unitVec (dir₀ - 1)).1,
           p * (unitVec dir₀).2 + q * (unitVec (dir₀ - 1)).2)) := by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  rcases shortest_reg_path_two_dirs huv hS hreg dir₀ with hL | hR
  · left
    obtain ⟨p, q, hp, hsum, ha, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg dir₀) dir₀ (dir₀ + 1) (by fin_cases dir₀ <;> decide)
      hL hpos (pathDirs_zero G P hS.1 hreg dir₀)
    exact ⟨p, q, hp, hsum, ha⟩
  · right
    obtain ⟨p, q, hp, hsum, ha, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg dir₀) dir₀ (dir₀ - 1) (by fin_cases dir₀ <;> decide)
      (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg dir₀)
    exact ⟨p, q, hp, hsum, ha⟩

private lemma shortest_reg_path_straight_of_disp {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ dir_t : Fin 6) (m : ℕ) (hm : 1 ≤ m)
    (ha : (∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg dir₀ i)) =
      (m * (unitVec dir_t).1, m * (unitVec dir_t).2)) :
    dir₀ = dir_t ∧ P.length = m ∧
    ∀ i : Fin (P.length - 1),
      regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = 3 := by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  have hcheck : ∀ (d₂ : Fin 6), d₂ ≠ dir₀ →
      (∀ i, pathDirs G P hS.1 hreg dir₀ i = dir₀ ∨ pathDirs G P hS.1 hreg dir₀ i = d₂) →
      (d₂ = dir₀ + 1 ∨ d₂ = dir₀ - 1) →
      dir₀ = dir_t ∧ P.length = m ∧
      ∀ i : Fin (P.length - 1),
        regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = 3 := by
    intro d₂ hne hmem hd2
    obtain ⟨p, q, hp, hpq, hsp, hc1, hc2⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg dir₀) dir₀ d₂ hne.symm hmem hpos (pathDirs_zero G P hS.1 hreg dir₀)
    have heq := hsp.symm.trans ha
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    have hpq_eq : dir₀ = dir_t ∧ p = m ∧ q = 0 := by
      rcases hd2 with rfl | rfl <;>
        (rcases fin6_eq dir₀ with rfl | rfl | rfl | rfl | rfl | rfl <;>
         rcases fin6_eq dir_t with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [show (0 : Fin 6) + 1 = 1 by decide, show (1 : Fin 6) + 1 = 2 by decide,
            show (2 : Fin 6) + 1 = 3 by decide, show (3 : Fin 6) + 1 = 4 by decide,
            show (4 : Fin 6) + 1 = 5 by decide, show (5 : Fin 6) + 1 = 0 by decide,
            show (0 : Fin 6) - 1 = 5 by decide, show (1 : Fin 6) - 1 = 0 by decide,
            show (2 : Fin 6) - 1 = 1 by decide, show (3 : Fin 6) - 1 = 2 by decide,
            show (4 : Fin 6) - 1 = 3 by decide, show (5 : Fin 6) - 1 = 4 by decide,
            unitVec_0, unitVec_1, unitVec_2, unitVec_3, unitVec_4, unitVec_5] at h1 h2 <;>
          first | exact ⟨rfl, by omega, by omega⟩ | (exfalso; omega))
    obtain ⟨hdir, hpm, hq0⟩ := hpq_eq
    have hS2_empty : Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg dir₀ i = d₂) = ∅ :=
      Finset.card_eq_zero.mp (hc2.trans hq0)
    have hall : ∀ i : Fin P.length, pathDirs G P hS.1 hreg dir₀ i = dir₀ := fun i => by
      rcases hmem i with h | h
      · exact h
      · exfalso; have : i ∈ Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg dir₀ i = d₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hS2_empty] at this; exact Finset.notMem_empty _ this
    refine ⟨hdir, by omega, fun i => ?_⟩
    have hs := pathDirs_succ G P hS.1 hreg dir₀ i.val (by omega)
    rw [hall ⟨i.val + 1, by omega⟩, hall ⟨i.val, by omega⟩] at hs
    generalize regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = idx at hs ⊢
    fin_cases dir₀ <;> fin_cases idx <;> (try rfl) <;> (exfalso; exact absurd hs (by decide))
  rcases shortest_reg_path_two_dirs huv hS hreg dir₀ with hL | hR
  · exact hcheck (dir₀ + 1) (by fin_cases dir₀ <;> decide) hL (Or.inl rfl)
  · exact hcheck (dir₀ - 1) (by fin_cases dir₀ <;> decide) (fun i => (hR i).symm) (Or.inr rfl)

private lemma shortest_reg_path_one_step_cw {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (m : ℕ) (hm : 1 ≤ m)
    (ha : (∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg 3 i)) = (-1, -(m : ℤ))) :
    P.length = m + 1 ∧
    regRotIdx G (P[0]'(by have := List.length_pos_of_ne_nil hS.1.1; omega))
      (P[1]'(by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 3 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega))
      (hS.1.2 ⟨0, by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 3 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega⟩)
      (hreg ⟨0, by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 3 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega⟩) = 4 ∧
    ∀ i : Fin (P.length - 1), 1 ≤ i.val →
      regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = 3 := by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  rcases shortest_reg_path_two_dirs huv hS hreg 3 with hL | hR
  · obtain ⟨p, q, hp, hpq, hsp, hc1, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg 3) 3 4 (by decide) hL hpos (pathDirs_zero G P hS.1 hreg 3)
    have heq := hsp.symm.trans ha
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    simp [unitVec, rotEis] at h1 h2
    have hp1 : p = 1 := by omega
    have hq_m : q = m := by omega
    have hlen : P.length = m + 1 := by omega
    have hS1_eq : Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 3 i = 3) = {⟨0, hpos⟩} := by
      have hsub : {⟨0, hpos⟩} ⊆ Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 3 i = 3) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pathDirs_zero G P hS.1 hreg 3⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hc1, hp1])).symm
    have hall4 : ∀ i : Fin P.length, 1 ≤ i.val → pathDirs G P hS.1 hreg 3 i = 4 := fun i hi => by
      rcases hL i with h | h
      · exfalso; have hmem : i ∈ Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 3 i = 3) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hS1_eq, Finset.mem_singleton] at hmem
        have := congrArg Fin.val hmem; dsimp only at this; omega
      · exact h
    refine ⟨hlen, ?_, fun i hi => ?_⟩
    · have hs := pathDirs_succ G P hS.1 hreg 3 0 (by omega)
      rw [hall4 ⟨1, by omega⟩ (le_refl 1), pathDirs_zero G P hS.1 hreg 3] at hs
      generalize regRotIdx G (P[0]'hpos) (P[1]'(by omega)) (hS.1.2 ⟨0, by omega⟩) (hreg ⟨0, by omega⟩) = idx at hs ⊢
      fin_cases idx <;> (try rfl) <;> (exfalso; exact absurd hs (by decide))
    · have hs := pathDirs_succ G P hS.1 hreg 3 i.val (by omega)
      rw [hall4 ⟨i.val + 1, by omega⟩ (Nat.le_succ_of_le hi), hall4 ⟨i.val, by omega⟩ hi] at hs
      generalize regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = idx at hs ⊢
      fin_cases idx <;> (try rfl) <;> (exfalso; exact absurd hs (by decide))
  · exfalso
    obtain ⟨p, q, hp, hpq, hsp, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg 3) 3 2 (by decide) (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg 3)
    have heq := hsp.symm.trans ha
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    simp [unitVec, rotEis] at h1 h2; omega

private lemma shortest_reg_path_one_step_ccw {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (m : ℕ) (hm : 1 ≤ m)
    (ha : (∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg 2 i)) = (-1, (m : ℤ) + 1)) :
    P.length = m + 1 ∧
    regRotIdx G (P[0]'(by have := List.length_pos_of_ne_nil hS.1.1; omega))
      (P[1]'(by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 2 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega))
      (hS.1.2 ⟨0, by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 2 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega⟩)
      (hreg ⟨0, by
        have hlen : P.length = m + 1 := by
          rcases shortest_reg_path_cone huv hS hreg 2 with ⟨p, q, hp, hpq, hsp⟩ | ⟨p, q, hp, hpq, hsp⟩ <;>
            (have heq := hsp.symm.trans ha; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
             simp [unitVec, rotEis] at h1 h2; omega)
        omega⟩) = 2 ∧
    ∀ i : Fin (P.length - 1), 1 ≤ i.val →
      regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = 3 := by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  rcases shortest_reg_path_two_dirs huv hS hreg 2 with hL | hR
  · exfalso
    obtain ⟨p, q, hp, hpq, hsp, _, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg 2) 2 3 (by decide) hL hpos (pathDirs_zero G P hS.1 hreg 2)
    have heq := hsp.symm.trans ha
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    simp [unitVec, rotEis] at h1 h2; omega
  · obtain ⟨p, q, hp, hpq, hsp, hc1, _⟩ := sum_unitVec_pair_split
      (pathDirs G P hS.1 hreg 2) 2 1 (by decide) (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg 2)
    have heq := hsp.symm.trans ha
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    simp [unitVec, rotEis] at h1 h2
    have hp1 : p = 1 := by omega
    have hq_m : q = m := by omega
    have hlen : P.length = m + 1 := by omega
    have hS1_eq : Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 2 i = 2) = {⟨0, hpos⟩} := by
      have hsub : {⟨0, hpos⟩} ⊆ Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 2 i = 2) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pathDirs_zero G P hS.1 hreg 2⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hc1, hp1])).symm
    have hall1 : ∀ i : Fin P.length, 1 ≤ i.val → pathDirs G P hS.1 hreg 2 i = 1 := fun i hi => by
      rcases hR i with h | h
      · exact h
      · exfalso; have hmem : i ∈ Finset.univ.filter (fun i : Fin P.length => pathDirs G P hS.1 hreg 2 i = 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hS1_eq, Finset.mem_singleton] at hmem
        have := congrArg Fin.val hmem; dsimp only at this; omega
    refine ⟨hlen, ?_, fun i hi => ?_⟩
    · have hs := pathDirs_succ G P hS.1 hreg 2 0 (by omega)
      rw [hall1 ⟨1, by omega⟩ (le_refl 1), pathDirs_zero G P hS.1 hreg 2] at hs
      generalize regRotIdx G (P[0]'hpos) (P[1]'(by omega)) (hS.1.2 ⟨0, by omega⟩) (hreg ⟨0, by omega⟩) = idx at hs ⊢
      fin_cases idx <;> (try rfl) <;> (exfalso; exact absurd hs (by decide))
    · have hs := pathDirs_succ G P hS.1 hreg 2 i.val (by omega)
      rw [hall1 ⟨i.val + 1, by omega⟩ (Nat.le_succ_of_le hi), hall1 ⟨i.val, by omega⟩ hi] at hs
      generalize regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i) = idx at hs ⊢
      fin_cases idx <;> (try rfl) <;> (exfalso; exact absurd hs (by decide))

/-! ### Part 2: Pure integer-algebra elimination lemmas -/

private lemma case2a_alg (a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub (1, 0) (rotEis 1 (1, 0)))
      (rotEis 1 (eSub a₂ (rotEis 5 a₂)))) (rotEis (1 + 5) (eSub a₃ (rotEis 1 a₃))) = (0, 0))
    (hsh : -eCross (1, 0) (rotEis 1 (1, 0)) - eCross a₂ (rotEis 5 a₂) - eCross a₃ (rotEis 1 a₃) +
      eCross (eSub (1, 0) (rotEis 1 (1, 0))) (rotEis 1 (eSub a₂ (rotEis 5 a₂))) = -2) :
    a₂.1 = 0 ∧ a₃ = (-1, a₂.2) := by
  rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hx3 : x3 = x2 - 1 := by omega
  have hy3 : y3 = y2 := by omega
  subst hx3; subst hy3
  have hx2 : x2 = 0 := by nlinarith
  exact ⟨hx2, by ext <;> omega⟩

private lemma case2b_alg (a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub (1, 0) (rotEis 1 (1, 0)))
      (rotEis 1 (eSub a₂ (rotEis 1 a₂)))) (rotEis (1 + 1) (eSub a₃ (rotEis 5 a₃))) = (0, 0))
    (hsh : -eCross (1, 0) (rotEis 1 (1, 0)) - eCross a₂ (rotEis 1 a₂) - eCross a₃ (rotEis 5 a₃) +
      eCross (eSub (1, 0) (rotEis 1 (1, 0))) (rotEis 1 (eSub a₂ (rotEis 1 a₂))) = -2) :
    a₂.1 = -1 ∧ a₃ = (0, a₂.2 - 1) := by
  rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hx3 : x3 = x2 + 1 := by omega
  have hy3 : y3 = y2 - 1 := by omega
  subst hx3; subst hy3
  have hx2 : x2 = -1 := by nlinarith
  exact ⟨hx2, by ext <;> omega⟩

private lemma case3a_alg (a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub (1, 0) (rotEis 5 (1, 0)))
      (rotEis 5 (eSub a₂ (rotEis 5 a₂)))) (rotEis (5 + 5) (eSub a₃ (rotEis 1 a₃))) = (0, 0))
    (hsh : -eCross (1, 0) (rotEis 5 (1, 0)) - eCross a₂ (rotEis 5 a₂) - eCross a₃ (rotEis 1 a₃) +
      eCross (eSub (1, 0) (rotEis 5 (1, 0))) (rotEis 5 (eSub a₂ (rotEis 5 a₂))) = -2) :
    a₂.1 + a₂.2 = 1 ∧ a₃ = (a₂.1, a₂.2 + 1) := by
  rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hx3 : x3 = x2 := by omega
  have hy3 : y3 = y2 + 1 := by omega
  rw [hx3, hy3] at hsh
  have hxy : x2 + y2 = 1 := by nlinarith
  exact ⟨hxy, by ext <;> omega⟩

private lemma case3b_alg (a₂ a₃ : Eis)
    (hsum : eAdd (eAdd (eSub (1, 0) (rotEis 5 (1, 0)))
      (rotEis 5 (eSub a₂ (rotEis 1 a₂)))) (rotEis (5 + 1) (eSub a₃ (rotEis 5 a₃))) = (0, 0))
    (hsh : -eCross (1, 0) (rotEis 5 (1, 0)) - eCross a₂ (rotEis 1 a₂) - eCross a₃ (rotEis 5 a₃) +
      eCross (eSub (1, 0) (rotEis 5 (1, 0))) (rotEis 5 (eSub a₂ (rotEis 1 a₂))) = -2) :
    a₂.1 + a₂.2 = 2 ∧ a₃ = (a₂.1 - 1, a₂.2) := by
  rcases a₂ with ⟨x2, y2⟩; rcases a₃ with ⟨x3, y3⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hy3 : y3 = y2 := by omega
  have hx3 : x3 = x2 - 1 := by omega
  rw [hx3, hy3] at hsh
  have hxy : x2 + y2 = 2 := by nlinarith
  exact ⟨hxy, by ext <;> omega⟩

private lemma case4a_alg (b₁ b₂ : Eis)
    (hsum : eAdd (eAdd (eSub b₁ (rotEis 5 b₁))
      (rotEis 5 (eSub (1, 0) (rotEis 2 (1, 0))))) (rotEis 5 (eSub b₂ (rotEis 1 b₂))) = (0, 0))
    (hsh : -eCross b₁ (rotEis 5 b₁) - eCross b₂ (rotEis 1 b₂) - eCross (1, 0) (rotEis 2 (1, 0)) +
      eCross (eAdd (1, 0) (rotEis 2 (1, 0))) (eSub b₂ (rotEis 1 b₂)) = -2) :
    b₂.1 + b₂.2 = -2 := by
  rcases b₁ with ⟨x1, y1⟩; rcases b₂ with ⟨x2, y2⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hx1 : x1 = x2 + 1 := by omega
  have hy1 : y1 = y2 + 1 := by omega
  subst hx1; subst hy1
  nlinarith

private lemma case4b_alg (b₁ b₂ : Eis)
    (hsum : eAdd (eAdd (eSub b₁ (rotEis 1 b₁))
      (rotEis 1 (eSub (1, 0) (rotEis 0 (1, 0))))) (rotEis 1 (eSub b₂ (rotEis 5 b₂))) = (0, 0))
    (hsh : -eCross b₁ (rotEis 1 b₁) - eCross b₂ (rotEis 5 b₂) - eCross (1, 0) (rotEis 0 (1, 0)) +
      eCross (eAdd (1, 0) (rotEis 0 (1, 0))) (eSub b₂ (rotEis 5 b₂)) = -2) :
    b₂.1 + b₂.2 = -1 := by
  rcases b₁ with ⟨x1, y1⟩; rcases b₂ with ⟨x2, y2⟩
  have h1 := congrArg Prod.fst hsum; have h2 := congrArg Prod.snd hsum
  simp [eAdd, eSub, rotEis, eCross] at h1 h2 hsh
  have hx1 : x1 = x2 := by omega
  have hy1 : y1 = y2 := by omega
  subst hx1; subst hy1
  nlinarith

/-! ### Part 3: Helper to split a shortest path at an interior vertex -/

private lemma shortest_path_split_at {T : DartTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath T u v P) {m : ℕ} (hm0 : 0 < m) (hmlt : m < P.length) :
    let w := T.vert (P[m]'hmlt)
    let PL := dartPathRev T (P.take m)
    let PR := P.drop m
    IsShortestDartPath T w u PL ∧ IsShortestDartPath T w v PR ∧
    PL.length = m ∧ PR.length = P.length - m := by
  dsimp only
  have hT_sub := isShortestDartPath_sub hS hm0 (le_of_lt hmlt)
  have hP := hS.1
  have hP_s : dartPathStart T P hP.1 = u := hS.2.1
  have hP_e : dartPathEnd T P hP.1 = v := hS.2.2.1
  have htake_eq : (P.drop 0).take (m - 0) = P.take m := by simp
  have hhead_m1 : T.head (P[m - 1]'(by omega)) = T.vert (P[m]'hmlt) := by
    have h1 := hP.2 ⟨m - 1, by omega⟩; dsimp only at h1
    exact h1.trans (by congr 2; omega)
  rw [htake_eq, hhead_m1] at hT_sub
  have hPL_s : IsShortestDartPath T (T.vert (P[m]'hmlt)) u (dartPathRev T (P.take m)) := by
    have h0 : T.vert (P[0]'(by omega)) = u := hP_s
    rw [h0] at hT_sub
    exact dartPathRev_isShortest hT_sub
  have hR_sub := isShortestDartPath_sub hS hmlt (le_refl P.length)
  have hdrop_eq : (P.drop m).take (P.length - m) = P.drop m := by
    exact List.take_of_length_le (by rw [List.length_drop])
  have hhead_last : T.head (P[P.length - 1]'(by omega)) = v := by
    rw [← hP_e]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
  rw [hdrop_eq, hhead_last] at hR_sub
  have hPL_len : (dartPathRev T (P.take m)).length = m := by
    rw [dartPathRev_length, List.length_take, Nat.min_eq_left (le_of_lt hmlt)]
  exact ⟨hPL_s, hR_sub, hPL_len, List.length_drop⟩

/-! ### Part 4: Case 2 (`u₁ ∈ V_P, v₁ ∉ V_P`) -/

private lemma pairs_case2_u1_on_P (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (hpair1 : G.toPlaneTri.adj u₁ v₁)
    (P : List D) (hPshort : IsShortestDartPath G.T u₂ v₂ P)
    (hu1_inP : u₁ ∈ (P.map G.T.vert).toFinset ∪ {v₂})
    (hv1_notP : v₁ ∉ (P.map G.T.vert).toFinset ∪ {v₂}) :
    G.toPlaneTri.adj u₂ v₂ := by
  set T := G.T
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hu2v2 hPshort
  have hP := hPshort.1
  have hP_s : dartPathStart T P hP.1 = u₂ := hPshort.2.1
  have hP_e : dartPathEnd T P hP.1 = v₂ := hPshort.2.2.1
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  have hP_s0 : T.vert (P[0]'hPpos) = u₂ := hP_s
  obtain ⟨m, hm_lt, hwm⟩ : ∃ m, ∃ hm : m < P.length, T.vert (P[m]'hm) = u₁ := by
    rcases Finset.mem_union.mp hu1_inP with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
      exact ⟨m, hm, rfl⟩
    · exact absurd (Finset.mem_singleton.mp h2) hu1v2
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hu12 (by subst h; exact hwm.symm.trans hP_s0)
  obtain ⟨hPL_short, hPR_short, hPL_len, hPR_len⟩ := shortest_path_split_at hu2v2 hPshort hm0 hm_lt
  rw [hwm] at hPL_short hPR_short
  set PL := dartPathRev T (P.take m)
  set PR := P.drop m
  have hPL := hPL_short.1; have hPR := hPR_short.1
  have hPL_s := hPL_short.2.1; have hPL_e := hPL_short.2.2.1
  have hPR_s := hPR_short.2.1; have hPR_e := hPR_short.2.2.1
  obtain ⟨hPL_nod, hPL_no_end⟩ := isShortestDartPath_simple hu12 hPL_short
  obtain ⟨hPR_nod, hPR_no_end⟩ := isShortestDartPath_simple hu1v2 hPR_short
  have hPL_pos : 0 < PL.length := List.length_pos_of_ne_nil hPL.1
  have hPR_pos : 0 < PR.length := List.length_pos_of_ne_nil hPR.1
  have hlen_t : (P.take m).length = m := by simp [List.length_take, Nat.min_eq_left (le_of_lt hm_lt)]
  have hPL_vert_inP : ∀ i : Fin PL.length, ∃ j, ∃ hj : j < P.length, j ≤ m ∧ T.vert (PL[i.val]'i.isLt) = T.vert (P[j]'hj) := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨m, hm_lt, le_refl m, (hPL_s.trans hwm.symm)⟩
    · have hj_lt : m - i < P.length := by omega
      refine ⟨m - i, hj_lt, by omega, ?_⟩
      change T.vert ((dartPathRev T (P.take m))[i]'hi) = _
      rw [dartPathRev_getElem, List.getElem_take]
      have h1 := hP.2 ⟨m - 1 - i, by omega⟩; dsimp only at h1
      calc T.head (P[(P.take m).length - 1 - i]'(by rw [hlen_t]; omega))
          = T.head (P[m - 1 - i]'(by omega)) := by congr 2; rw [hlen_t]
        _ = T.vert (P[m - 1 - i + 1]'(by omega)) := h1
        _ = T.vert (P[m - i]'hj_lt) := by congr 2; omega
  have hPR_vert_inP : ∀ i : Fin PR.length, ∃ j, ∃ hj : j < P.length, m ≤ j ∧ T.vert (PR[i.val]'i.isLt) = T.vert (P[j]'hj) := by
    intro ⟨i, hi⟩
    exact ⟨m + i, by omega, by omega, by simp [PR, List.getElem_drop]⟩
  have hPL_reg : ∀ i : Fin (PL.length - 1), G.deg (T.vert (PL[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, hjm, hjeq⟩ := hPL_vert_inP ⟨i.val + 1, by omega⟩
    have hin : T.vert (PL[i.val + 1]'(by omega)) ∈ (P.map T.vert).toFinset ∪ {v₂} :=
      hjeq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    rcases honly _ hne6 with h | h | h | h
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩) (by simpa using hjeq.symm.trans (h.trans hwm.symm)))
      dsimp only at this
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPL_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPL_pos]⟩) (by simpa using h.trans (show u₁ = T.vert (PL[0]'hPL_pos) from hPL_s.symm)))
      dsimp only at this; omega
    · exact hPL_no_end _ (List.getElem_mem _) h
    · exact hv1_notP (h ▸ hin)
    · exact hP_no_end _ (List.getElem_mem hj) (hjeq.symm.trans h)
  have hPR_reg : ∀ i : Fin (PR.length - 1), G.deg (T.vert (PR[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, hjm, hjeq⟩ := hPR_vert_inP ⟨i.val + 1, by omega⟩
    have hin : T.vert (PR[i.val + 1]'(by omega)) ∈ (P.map T.vert).toFinset ∪ {v₂} :=
      hjeq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    rcases honly _ hne6 with h | h | h | h
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPR_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPR_pos]⟩) (by simpa using h.trans (show u₁ = T.vert (PR[0]'hPR_pos) from hPR_s.symm)))
      dsimp only at this; omega
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hjeq.symm.trans (h.trans hP_s0.symm)))
      dsimp only at this
      have hj_eq : j = m + (i.val + 1) := by
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
          (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m + (i.val + 1), by simp; omega⟩) (by simpa [PR, List.getElem_drop] using hjeq.symm))
        dsimp only at this; exact this
      omega
    · exact hv1_notP (h ▸ hin)
    · exact hPR_no_end _ (List.getElem_mem _) h
  obtain ⟨e, hev, heh⟩ := hpair1
  have hP1 : DartPath T [e] := ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => by simp at hi⟩
  have hP1_s : dartPathStart T [e] hP1.1 = u₁ := hev
  have hP1_e : dartPathEnd T [e] hP1.1 = v₁ := heh
  have hP1_nod : (([e] : List D).map T.vert).Nodup := by simp
  have hP1_no_end : ∀ d ∈ ([e] : List D), T.vert d ≠ v₁ := by
    intro d hd; simp at hd; rw [hd, hev]; exact hu1v1
  have hP1_reg : ∀ i : Fin (([e] : List D).length - 1), G.deg (T.vert (([e] : List D)[i.val + 1]'(by omega))) = 6 :=
    fun ⟨i, hi⟩ => by simp at hi
  have hdisj1L : ∀ x, x ∈ (([e] : List D).map T.vert).tail ∨ x = v₁ → x ∉ (PL.map T.vert).tail ∧ x ≠ u₂ := by
    intro x hx; rcases hx with hx | rfl
    · simp at hx
    · refine ⟨fun ht => ?_, hu2v1.symm⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
      rw [List.getElem_tail, List.getElem_map] at hieq
      obtain ⟨j, hj, _, hjeq⟩ := hPL_vert_inP ⟨i + 1, by simp at hi; omega⟩
      exact hv1_notP (by rw [← hieq, hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj))))
  have hdisj1R : ∀ x, x ∈ (([e] : List D).map T.vert).tail ∨ x = v₁ → x ∉ (PR.map T.vert).tail ∧ x ≠ v₂ := by
    intro x hx; rcases hx with hx | rfl
    · simp at hx
    · refine ⟨fun ht => ?_, hv12⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
      rw [List.getElem_tail, List.getElem_map] at hieq
      obtain ⟨j, hj, _, hjeq⟩ := hPR_vert_inP ⟨i + 1, by simp at hi; omega⟩
      exact hv1_notP (by rw [← hieq, hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj))))
  have hdisjLR : ∀ x, x ∈ (PL.map T.vert).tail ∨ x = u₂ → x ∉ (PR.map T.vert).tail ∧ x ≠ v₂ := by
    intro x hx
    have hL_idx : ∃ j, ∃ hj : j < P.length, j < m ∧ T.vert (P[j]'hj) = x := by
      rcases hx with ht | rfl
      · obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
        rw [List.getElem_tail, List.getElem_map] at hieq
        obtain ⟨j, hj, hjm, hjeq⟩ := hPL_vert_inP ⟨i + 1, by simp at hi; omega⟩
        have hlt : j < m := by
          by_contra hge
          have hj_eq : j = m := by omega
          subst hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPL_nod)
            (a₁ := ⟨i + 1, by simp; simp at hi; omega⟩) (a₂ := ⟨0, by simp [hPL_pos]⟩) (by simpa using hjeq.trans (hwm.trans (show u₁ = T.vert (PL[0]'hPL_pos) from hPL_s.symm))))
          dsimp only at this; omega
        exact ⟨j, hj, hlt, hjeq.symm.trans hieq⟩
      · exact ⟨0, hPpos, hm0, hP_s0⟩
    obtain ⟨jL, hjL, hjLm, hjLx⟩ := hL_idx
    refine ⟨fun ht => ?_, fun hxv => hP_no_end _ (List.getElem_mem hjL) (hjLx.trans hxv)⟩
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
    rw [List.getElem_tail, List.getElem_map] at hieq
    have hjR_lt : m + (i + 1) < P.length := by simp at hi; omega
    have hR_eq : T.vert (P[m + (i + 1)]'hjR_lt) = x := by
      simpa [PR, List.getElem_drop] using hieq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
      (a₁ := ⟨jL, by simp [hjL]⟩) (a₂ := ⟨m + (i + 1), by simp [hjR_lt]⟩) (by simpa using hjLx.trans hR_eq.symm))
    dsimp only at this; omega
  set dL := PL[0]'hPL_pos
  set dR := PR[0]'hPR_pos
  have hdL_v : T.vert dL = u₁ := hPL_s
  have hdR_v : T.vert dR = u₁ := hPR_s
  have he_ne_dL : e ≠ dL := fun h => hv1_notP (by
    rw [← heh, h]
    change T.head (PL[0]'hPL_pos) ∈ _
    by_cases h1 : 1 < PL.length
    · rw [hPL.2 ⟨0, by omega⟩]
      obtain ⟨j, hj, _, hjeq⟩ := hPL_vert_inP ⟨1, h1⟩
      rw [hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    · have : PL[0]'hPL_pos = PL.getLast hPL.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [this]; change dartPathEnd T PL hPL.1 ∈ _; rw [hPL_e, ← hP_s0]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos))))
  have he_ne_dR : e ≠ dR := fun h => hv1_notP (by
    rw [← heh, h]
    change T.head (PR[0]'hPR_pos) ∈ _
    by_cases h1 : 1 < PR.length
    · rw [hPR.2 ⟨0, by omega⟩]
      obtain ⟨j, hj, _, hjeq⟩ := hPR_vert_inP ⟨1, h1⟩
      rw [hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    · have : PR[0]'hPR_pos = PR.getLast hPR.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [this]; change dartPathEnd T PR hPR.1 ∈ _; rw [hPR_e]; simp)
  have hdL_ne_dR : dL ≠ dR := fun h => by
    have hv := congrArg T.head h
    have hL_h : T.head dL = T.vert (P[m - 1]'(by omega)) := by
      change T.head ((dartPathRev T (P.take m))[0]'hPL_pos) = _
      rw [dartPathRev_getElem, List.getElem_take]; unfold DartTri.head; rw [T.twin_invol]; congr 2; rw [hlen_t]; omega
    rw [hL_h] at hv
    by_cases h1 : m + 1 < P.length
    · have hR_h : T.head dR = T.vert (P[m + 1]'h1) := by
        simpa [dR, PR, List.getElem_drop] using hP.2 ⟨m, by omega⟩
      rw [hR_h] at hv
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
        (a₁ := ⟨m - 1, by simp; omega⟩) (a₂ := ⟨m + 1, by simp [h1]⟩) (by simpa using hv))
      dsimp only at this; omega
    · have hR_h : T.head dR = v₂ := by
        have : dR = PR.getLast hPR.1 := by dsimp only [dR]; rw [List.getLast_eq_getElem]; congr 1; omega
        rw [this]; exact hPR_e
      rw [hR_h] at hv; exact hP_no_end _ (List.getElem_mem _) hv
  obtain ⟨rL, hrL_lt, hrL_eq⟩ := rotVInv_trans G.toPlaneTri e dL (hev.trans hdL_v.symm)
  obtain ⟨rR, hrR_lt, hrR_eq⟩ := rotVInv_trans G.toPlaneTri e dR (hev.trans hdR_v.symm)
  rw [hev, hdu1] at hrL_lt hrR_lt
  have hrL_pos : 0 < rL := Nat.pos_of_ne_zero fun h => he_ne_dL (by rw [h] at hrL_eq; exact hrL_eq)
  have hrR_pos : 0 < rR := Nat.pos_of_ne_zero fun h => he_ne_dR (by rw [h] at hrR_eq; exact hrR_eq)
  have hrL_ne_rR : rL ≠ rR := fun h => hdL_ne_dR (by rw [← hrL_eq, h, hrR_eq])
  have ha1_eq : (∑ i : Fin ([e] : List D).length, unitVec (pathDirs G.toPlaneTri [e] hP1 hP1_reg 0 i)) = (1, 0) := by
    change (∑ i : Fin 1, unitVec (pathDirs G.toPlaneTri [e] hP1 hP1_reg 0 i)) = (1, 0)
    rw [Fin.sum_univ_one]; rfl
  have hk5 : (-Fin.ofNat 6 5 : Fin 6) = 1 := by decide
  have hk7 : (-Fin.ofNat 6 7 : Fin 6) = 5 := by decide
  rcases lt_or_gt_of_ne hrL_ne_rR with hlt | hgt
  · -- Order 2a: `(v₁, u₂, v₂)`!
    have h3 := three_star_contour_eq G u₁ v₁ u₂ v₂ hu1v1 hu12 hu1v2 hu2v1.symm hv12 hu2v2
      (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)))
      [e] PL PR hP1 hPL hPR hP1_s hP1_e hPL_s hPL_e hPR_s hPR_e hP1_nod hPL_nod hPR_nod
      hP1_no_end hPL_no_end hPR_no_end hP1_reg hPL_reg hPR_reg hdisj1L hdisj1R hdisjLR
      rL rR hrL_pos hlt (by rw [hdu1]; exact hrR_lt) hrL_eq hrR_eq
    dsimp only at h3
    rw [ha1_eq, hdv1, hdu2, hdv2, hk5, hk7] at h3
    set a₂ := ∑ i : Fin PL.length, unitVec (pathDirs G.toPlaneTri PL hPL hPL_reg (-Fin.ofNat 6 rL) i)
    set a₃ := ∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg (-Fin.ofNat 6 rR) i)
    obtain ⟨hx2, ha3_eq⟩ := case2a_alg a₂ a₃ h3.1 h3.2
    have hc2 := fun d hd => cone_fin6_elim hu12 hPL_short hPL_reg rL d hd a₂ rfl
    have hc3 := fun d hd => cone_fin6_elim hu1v2 hPR_short hPR_reg rR d hd a₃ rfl
    have hθL : (-Fin.ofNat 6 rL : Fin 6) = 5 ∨ (-Fin.ofNat 6 rL : Fin 6) = 4 ∨ (-Fin.ofNat 6 rL : Fin 6) = 3 ∨
        (-Fin.ofNat 6 rL : Fin 6) = 2 ∨ (-Fin.ofNat 6 rL : Fin 6) = 1 := by
      have : rL = 1 ∨ rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl fin6_neg_ofNat_1
      · exact Or.inr (Or.inl fin6_neg_ofNat_2)
      · exact Or.inr (Or.inr (Or.inl fin6_neg_ofNat_3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl fin6_neg_ofNat_4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fin6_neg_ofNat_5)))
    have hy2_neg : a₂.2 < 0 := by
      by_contra hge; push Not at hge
      by_cases h0 : a₂.2 = 0
      · have ha2_0 : a₂ = (0, 0) := Prod.ext hx2 h0
        rcases hθL with h | h | h | h | h <;> exact cone_ne_zero _ (hc2 _ h) ha2_0
      · have hm_pos : 1 ≤ a₂.2.toNat := by omega
        have hdisp2 : a₂ = ((a₂.2.toNat : ℤ) * (unitVec 1).1, (a₂.2.toNat : ℤ) * (unitVec 1).2) := by
          rw [unitVec_1]; ext <;> dsimp only <;> omega
        have hst2 := shortest_reg_path_straight_of_disp hu12 hPL_short hPL_reg (-Fin.ofNat 6 rL) 1 a₂.2.toNat hm_pos hdisp2
        have hrL5 : rL = 5 := by
          have := hst2.1
          have h15 : rL = 1 ∨ rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 := by omega
          rcases h15 with rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;>
            (simp only [fin6_neg_ofNat_1, fin6_neg_ofNat_2, fin6_neg_ofNat_3, fin6_neg_ofNat_4, fin6_neg_ofNat_5] at this; exact absurd this (by decide))
        have hrR6 : rR = 6 := by omega
        have h0 := (hc3 0 (by rw [hrR6]; exact fin6_neg_ofNat_6)).1 rfl
        rw [ha3_eq] at h0; dsimp only at h0; omega
    set k : ℕ := (-a₂.2).toNat
    have hk_pos : 1 ≤ k := by omega
    have hdisp2 : a₂ = ((k : ℤ) * (unitVec 4).1, (k : ℤ) * (unitVec 4).2) := by
      rw [unitVec_4]; ext <;> dsimp only <;> omega
    have hst2 := shortest_reg_path_straight_of_disp hu12 hPL_short hPL_reg (-Fin.ofNat 6 rL) 4 k hk_pos hdisp2
    have hrL2 : rL = 2 := by
      have := hst2.1
      have h15 : rL = 1 ∨ rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 := by omega
      rcases h15 with rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;>
        (simp only [fin6_neg_ofNat_1, fin6_neg_ofNat_2, fin6_neg_ofNat_3, fin6_neg_ofNat_4, fin6_neg_ofNat_5] at this; exact absurd this (by decide))
    have ha3_val : a₃ = (-1, -(k : ℤ)) := by rw [ha3_eq]; ext <;> dsimp only <;> omega
    have hrR3 : rR = 3 := by
      have h36 : rR = 3 ∨ rR = 4 ∨ rR = 5 ∨ rR = 6 := by omega
      rcases h36 with rfl | rfl | rfl | rfl
      · rfl
      · have h := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl; rw [ha3_val] at h; dsimp only at h; omega
      · have h := (hc3 1 fin6_neg_ofNat_5).2.1 rfl; rw [ha3_val] at h; dsimp only at h; omega
      · have h := (hc3 0 fin6_neg_ofNat_6).1 rfl; rw [ha3_val] at h; dsimp only at h; omega
    have hrot0 : T.rotVInv dL = dR := by
      rw [← hrL_eq, ← hrR_eq, hrL2, hrR3]; rfl
    have ha3_3 : (∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg 3 i)) = (-1, -(k : ℤ)) := by
      rw [show (3 : Fin 6) = -Fin.ofNat 6 rR by rw [hrR3]; exact fin6_neg_ofNat_3.symm]; exact ha3_val
    obtain ⟨hPR_k, hturn0, hstrR⟩ := shortest_reg_path_one_step_cw hu1v2 hPR_short hPR_reg k hk_pos ha3_3
    have hlen_eq : PR.length = PL.length + 1 := by rw [hPR_k, hst2.2.1]
    have hadj := adj_of_parallel_strip_cw G.toPlaneTri PL PR hPL hPR hPL_reg hPR_reg
      hlen_eq hrot0 hst2.2.2 hturn0 (fun i => hstrR ⟨i.val + 1, by have := i.isLt; omega⟩ (Nat.succ_pos _))
    rw [hPR_e, hPL_e] at hadj; exact G.adj_symm hadj
  · -- Order 2b: `(v₁, v₂, u₂)`!
    have h3 := three_star_contour_eq G u₁ v₁ v₂ u₂ hu1v1 hu1v2 hu12 hv12 hu2v1.symm hu2v2.symm
      (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)))
      [e] PR PL hP1 hPR hPL hP1_s hP1_e hPR_s hPR_e hPL_s hPL_e hP1_nod hPR_nod hPL_nod
      hP1_no_end hPR_no_end hPL_no_end hP1_reg hPR_reg hPL_reg hdisj1R hdisj1L
      (fun x hx => by
        rcases hx with ht | rfl
        · exact ⟨fun h => (hdisjLR x (Or.inl h)).1 ht, fun h => (hdisjLR u₂ (Or.inr rfl)).1 (h ▸ ht)⟩
        · exact ⟨fun h => (hdisjLR x (Or.inl h)).2 rfl, hu2v2.symm⟩)
      rR rL hrR_pos hgt (by rw [hdu1]; exact hrL_lt) hrR_eq hrL_eq
    dsimp only at h3
    rw [ha1_eq, hdv1, hdv2, hdu2, hk5, hk7] at h3
    set a₂ := ∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg (-Fin.ofNat 6 rR) i)
    set a₃ := ∑ i : Fin PL.length, unitVec (pathDirs G.toPlaneTri PL hPL hPL_reg (-Fin.ofNat 6 rL) i)
    obtain ⟨hx2, ha3_eq⟩ := case2b_alg a₂ a₃ h3.1 h3.2
    have hc2 := fun d hd => cone_fin6_elim hu1v2 hPR_short hPR_reg rR d hd a₂ rfl
    have hc3 := fun d hd => cone_fin6_elim hu12 hPL_short hPL_reg rL d hd a₃ rfl
    have hθL : (-Fin.ofNat 6 rL : Fin 6) = 4 ∨ (-Fin.ofNat 6 rL : Fin 6) = 3 ∨ (-Fin.ofNat 6 rL : Fin 6) = 2 ∨
        (-Fin.ofNat 6 rL : Fin 6) = 1 ∨ (-Fin.ofNat 6 rL : Fin 6) = 0 := by
      have : rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 ∨ rL = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl fin6_neg_ofNat_2
      · exact Or.inr (Or.inl fin6_neg_ofNat_3)
      · exact Or.inr (Or.inr (Or.inl fin6_neg_ofNat_4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl fin6_neg_ofNat_5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fin6_neg_ofNat_6)))
    have hy2_ge2 : 2 ≤ a₂.2 := by
      by_contra hlt2; push Not at hlt2
      by_cases h1 : a₂.2 = 1
      · have ha3_0 : a₃ = (0, 0) := by rw [ha3_eq, h1]; rfl
        rcases hθL with h | h | h | h | h <;> exact cone_ne_zero _ (hc3 _ h) ha3_0
      · set k : ℕ := (1 - a₂.2).toNat
        have hk_pos : 1 ≤ k := by omega
        have hdisp3 : a₃ = ((k : ℤ) * (unitVec 4).1, (k : ℤ) * (unitVec 4).2) := by
          rw [ha3_eq, unitVec_4]; ext <;> dsimp only <;> omega
        have hst3 := shortest_reg_path_straight_of_disp hu12 hPL_short hPL_reg (-Fin.ofNat 6 rL) 4 k hk_pos hdisp3
        have hrL2 : rL = 2 := by
          have := hst3.1
          have h26 : rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 ∨ rL = 6 := by omega
          rcases h26 with rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;>
            (simp only [fin6_neg_ofNat_2, fin6_neg_ofNat_3, fin6_neg_ofNat_4, fin6_neg_ofNat_5, fin6_neg_ofNat_6] at this; exact absurd this (by decide))
        have hrR1 : rR = 1 := by omega
        have h := (hc2 5 (by rw [hrR1]; exact fin6_neg_ofNat_1)).2.2.2.2.2 rfl
        omega
    set k : ℕ := (a₂.2 - 1).toNat
    have hk_pos : 1 ≤ k := by omega
    have hdisp3 : a₃ = ((k : ℤ) * (unitVec 1).1, (k : ℤ) * (unitVec 1).2) := by
      rw [ha3_eq, unitVec_1]; ext <;> dsimp only <;> omega
    have hst3 := shortest_reg_path_straight_of_disp hu12 hPL_short hPL_reg (-Fin.ofNat 6 rL) 1 k hk_pos hdisp3
    have hrL5 : rL = 5 := by
      have := hst3.1
      have h26 : rL = 2 ∨ rL = 3 ∨ rL = 4 ∨ rL = 5 ∨ rL = 6 := by omega
      rcases h26 with rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;>
        (simp only [fin6_neg_ofNat_2, fin6_neg_ofNat_3, fin6_neg_ofNat_4, fin6_neg_ofNat_5, fin6_neg_ofNat_6] at this; exact absurd this (by decide))
    have ha2_val : a₂ = (-1, (k : ℤ) + 1) := by ext <;> dsimp only <;> omega
    have hrR4 : rR = 4 := by
      have h14 : rR = 1 ∨ rR = 2 ∨ rR = 3 ∨ rR = 4 := by omega
      rcases h14 with rfl | rfl | rfl | rfl
      · have h := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl; rw [ha2_val] at h; dsimp only at h; omega
      · have h := (hc2 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl; rw [ha2_val] at h; dsimp only at h; omega
      · have h := (hc2 3 fin6_neg_ofNat_3).2.2.2.1 rfl; rw [ha2_val] at h; dsimp only at h; omega
      · rfl
    have hrot0 : T.rotVInv dR = dL := by
      rw [← hrL_eq, ← hrR_eq, hrL5, hrR4]; rfl
    have ha2_2 : (∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg 2 i)) = (-1, (k : ℤ) + 1) := by
      rw [show (2 : Fin 6) = -Fin.ofNat 6 rR by rw [hrR4]; exact fin6_neg_ofNat_4.symm]; exact ha2_val
    obtain ⟨hPR_k, hturn0, hstrR⟩ := shortest_reg_path_one_step_ccw hu1v2 hPR_short hPR_reg k hk_pos ha2_2
    have hlen_eq : PR.length = PL.length + 1 := by rw [hPR_k, hst3.2.1]
    have hadj := adj_of_parallel_strip_ccw G.toPlaneTri PL PR hPL hPR hPL_reg hPR_reg
      hlen_eq hrot0 hst3.2.2 hturn0 (fun i => hstrR ⟨i.val + 1, by have := i.isLt; omega⟩ (Nat.succ_pos _))
    rw [hPR_e, hPL_e] at hadj; exact G.adj_symm hadj

/-! ### Part 5: Case 3 (`v₁ ∈ V_P, u₁ ∉ V_P`) — impossible -/

private lemma pairs_case3_v1_on_P (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (hpair1 : G.toPlaneTri.adj u₁ v₁)
    (P : List D) (hPshort : IsShortestDartPath G.T u₂ v₂ P)
    (hu1_notP : u₁ ∉ (P.map G.T.vert).toFinset ∪ {v₂})
    (hv1_inP : v₁ ∈ (P.map G.T.vert).toFinset ∪ {v₂}) :
    False := by
  set T := G.T
  obtain ⟨hP_nod, hP_no_end⟩ := isShortestDartPath_simple hu2v2 hPshort
  have hP := hPshort.1
  have hP_s : dartPathStart T P hP.1 = u₂ := hPshort.2.1
  have hP_e : dartPathEnd T P hP.1 = v₂ := hPshort.2.2.1
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  have hP_s0 : T.vert (P[0]'hPpos) = u₂ := hP_s
  obtain ⟨m, hm_lt, hwm⟩ : ∃ m, ∃ hm : m < P.length, T.vert (P[m]'hm) = v₁ := by
    rcases Finset.mem_union.mp hv1_inP with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
      exact ⟨m, hm, rfl⟩
    · exact absurd (Finset.mem_singleton.mp h2) hv12
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hu2v1 (by subst h; exact hP_s0.symm.trans hwm)
  obtain ⟨hPL_short, hPR_short, hPL_len, hPR_len⟩ := shortest_path_split_at hu2v2 hPshort hm0 hm_lt
  rw [hwm] at hPL_short hPR_short
  set PL := dartPathRev T (P.take m)
  set PR := P.drop m
  have hPL := hPL_short.1; have hPR := hPR_short.1
  have hPL_s := hPL_short.2.1; have hPL_e := hPL_short.2.2.1
  have hPR_s := hPR_short.2.1; have hPR_e := hPR_short.2.2.1
  obtain ⟨hPL_nod, hPL_no_end⟩ := isShortestDartPath_simple hu2v1.symm hPL_short
  obtain ⟨hPR_nod, hPR_no_end⟩ := isShortestDartPath_simple hv12 hPR_short
  have hPL_pos : 0 < PL.length := List.length_pos_of_ne_nil hPL.1
  have hPR_pos : 0 < PR.length := List.length_pos_of_ne_nil hPR.1
  have hlen_t : (P.take m).length = m := by simp [List.length_take, Nat.min_eq_left (le_of_lt hm_lt)]
  have hPL_vert_inP : ∀ i : Fin PL.length, ∃ j, ∃ hj : j < P.length, j ≤ m ∧ T.vert (PL[i.val]'i.isLt) = T.vert (P[j]'hj) := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨m, hm_lt, le_refl m, hPL_s.trans hwm.symm⟩
    · have hj_lt : m - i < P.length := by omega
      refine ⟨m - i, hj_lt, by omega, ?_⟩
      change T.vert ((dartPathRev T (P.take m))[i]'hi) = _
      rw [dartPathRev_getElem, List.getElem_take]
      have h1 := hP.2 ⟨m - 1 - i, by omega⟩; dsimp only at h1
      calc T.head (P[(P.take m).length - 1 - i]'(by rw [hlen_t]; omega))
          = T.head (P[m - 1 - i]'(by omega)) := by congr 2; rw [hlen_t]
        _ = T.vert (P[m - 1 - i + 1]'(by omega)) := h1
        _ = T.vert (P[m - i]'hj_lt) := by congr 2; omega
  have hPR_vert_inP : ∀ i : Fin PR.length, ∃ j, ∃ hj : j < P.length, m ≤ j ∧ T.vert (PR[i.val]'i.isLt) = T.vert (P[j]'hj) :=
    fun ⟨i, hi⟩ => ⟨m + i, by omega, by omega, by simp [PR, List.getElem_drop]⟩
  have hPL_reg : ∀ i : Fin (PL.length - 1), G.deg (T.vert (PL[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, _, hjeq⟩ := hPL_vert_inP ⟨i.val + 1, by omega⟩
    have hin : T.vert (PL[i.val + 1]'(by omega)) ∈ (P.map T.vert).toFinset ∪ {v₂} :=
      hjeq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    rcases honly _ hne6 with h | h | h | h
    · exact hu1_notP (h ▸ hin)
    · exact hPL_no_end _ (List.getElem_mem _) h
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPL_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPL_pos]⟩) (by simpa using h.trans (show v₁ = T.vert (PL[0]'hPL_pos) from hPL_s.symm)))
      dsimp only at this; omega
    · exact hP_no_end _ (List.getElem_mem hj) (hjeq.symm.trans h)
  have hPR_reg : ∀ i : Fin (PR.length - 1), G.deg (T.vert (PR[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, _, hjeq⟩ := hPR_vert_inP ⟨i.val + 1, by omega⟩
    have hin : T.vert (PR[i.val + 1]'(by omega)) ∈ (P.map T.vert).toFinset ∪ {v₂} :=
      hjeq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    rcases honly _ hne6 with h | h | h | h
    · exact hu1_notP (h ▸ hin)
    · have hj_eq : j = m + (i.val + 1) := by
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
          (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨m + (i.val + 1), by simp; omega⟩) (by simpa [PR, List.getElem_drop] using hjeq.symm))
        dsimp only at this; exact this
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hPpos]⟩) (by simpa using hjeq.symm.trans (h.trans hP_s0.symm)))
      dsimp only at this; omega
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPR_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hPR_pos]⟩) (by simpa using h.trans (show v₁ = T.vert (PR[0]'hPR_pos) from hPR_s.symm)))
      dsimp only at this; omega
    · exact hPR_no_end _ (List.getElem_mem _) h
  obtain ⟨e0, he0_v, he0_h⟩ := hpair1
  set e := T.twin e0
  have hev : T.vert e = v₁ := he0_h
  have heh : T.head e = u₁ := by unfold DartTri.head; rw [T.twin_invol]; exact he0_v
  have hP1 : DartPath T [e] := ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => by simp at hi⟩
  have hP1_s : dartPathStart T [e] hP1.1 = v₁ := hev
  have hP1_e : dartPathEnd T [e] hP1.1 = u₁ := heh
  have hP1_nod : (([e] : List D).map T.vert).Nodup := by simp
  have hP1_no_end : ∀ d ∈ ([e] : List D), T.vert d ≠ u₁ := by
    intro d hd; simp at hd; rw [hd, hev]; exact hu1v1.symm
  have hP1_reg : ∀ i : Fin (([e] : List D).length - 1), G.deg (T.vert (([e] : List D)[i.val + 1]'(by omega))) = 6 :=
    fun ⟨i, hi⟩ => by simp at hi
  have hdisj1L : ∀ x, x ∈ (([e] : List D).map T.vert).tail ∨ x = u₁ → x ∉ (PL.map T.vert).tail ∧ x ≠ u₂ := by
    intro x hx; rcases hx with hx | rfl
    · simp at hx
    · refine ⟨fun ht => ?_, hu12⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
      rw [List.getElem_tail, List.getElem_map] at hieq
      obtain ⟨j, hj, _, hjeq⟩ := hPL_vert_inP ⟨i + 1, by simp at hi; omega⟩
      exact hu1_notP (by rw [← hieq, hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj))))
  have hdisj1R : ∀ x, x ∈ (([e] : List D).map T.vert).tail ∨ x = u₁ → x ∉ (PR.map T.vert).tail ∧ x ≠ v₂ := by
    intro x hx; rcases hx with hx | rfl
    · simp at hx
    · refine ⟨fun ht => ?_, hu1v2⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
      rw [List.getElem_tail, List.getElem_map] at hieq
      obtain ⟨j, hj, _, hjeq⟩ := hPR_vert_inP ⟨i + 1, by simp at hi; omega⟩
      exact hu1_notP (by rw [← hieq, hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj))))
  have hdisjLR : ∀ x, x ∈ (PL.map T.vert).tail ∨ x = u₂ → x ∉ (PR.map T.vert).tail ∧ x ≠ v₂ := by
    intro x hx
    have hL_idx : ∃ j, ∃ hj : j < P.length, j < m ∧ T.vert (P[j]'hj) = x := by
      rcases hx with ht | rfl
      · obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
        rw [List.getElem_tail, List.getElem_map] at hieq
        obtain ⟨j, hj, hjm, hjeq⟩ := hPL_vert_inP ⟨i + 1, by simp at hi; omega⟩
        have hlt : j < m := by
          by_contra hge
          have hj_eq : j = m := by omega
          subst hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPL_nod)
            (a₁ := ⟨i + 1, by simp; simp at hi; omega⟩) (a₂ := ⟨0, by simp [hPL_pos]⟩) (by simpa using hjeq.trans (hwm.trans (show v₁ = T.vert (PL[0]'hPL_pos) from hPL_s.symm))))
          dsimp only at this; omega
        exact ⟨j, hj, hlt, hjeq.symm.trans hieq⟩
      · exact ⟨0, hPpos, hm0, hP_s0⟩
    obtain ⟨jL, hjL, _, hjLx⟩ := hL_idx
    refine ⟨fun ht => ?_, fun hxv => hP_no_end _ (List.getElem_mem hjL) (hjLx.trans hxv)⟩
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ht
    rw [List.getElem_tail, List.getElem_map] at hieq
    have hjR_lt : m + (i + 1) < P.length := by simp at hi; omega
    have hR_eq : T.vert (P[m + (i + 1)]'hjR_lt) = x := by
      simpa [PR, List.getElem_drop] using hieq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
      (a₁ := ⟨jL, by simp [hjL]⟩) (a₂ := ⟨m + (i + 1), by simp [hjR_lt]⟩) (by simpa using hjLx.trans hR_eq.symm))
    dsimp only at this; omega
  set dL := PL[0]'hPL_pos
  set dR := PR[0]'hPR_pos
  have he_ne_dL : e ≠ dL := fun h => hu1_notP (by
    rw [← heh, h]
    change T.head (PL[0]'hPL_pos) ∈ _
    by_cases h1 : 1 < PL.length
    · rw [hPL.2 ⟨0, by omega⟩]
      obtain ⟨j, hj, _, hjeq⟩ := hPL_vert_inP ⟨1, h1⟩
      rw [hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    · have : PL[0]'hPL_pos = PL.getLast hPL.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [this]; change dartPathEnd T PL hPL.1 ∈ _; rw [hPL_e, ← hP_s0]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hPpos))))
  have he_ne_dR : e ≠ dR := fun h => hu1_notP (by
    rw [← heh, h]
    change T.head (PR[0]'hPR_pos) ∈ _
    by_cases h1 : 1 < PR.length
    · rw [hPR.2 ⟨0, by omega⟩]
      obtain ⟨j, hj, _, hjeq⟩ := hPR_vert_inP ⟨1, h1⟩
      rw [hjeq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hj)))
    · have : PR[0]'hPR_pos = PR.getLast hPR.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [this]; change dartPathEnd T PR hPR.1 ∈ _; rw [hPR_e]; simp)
  have hdL_ne_dR : dL ≠ dR := fun h => by
    have hv := congrArg T.head h
    have hL_h : T.head dL = T.vert (P[m - 1]'(by omega)) := by
      change T.head ((dartPathRev T (P.take m))[0]'hPL_pos) = _
      rw [dartPathRev_getElem, List.getElem_take]; unfold DartTri.head; rw [T.twin_invol]; congr 2; rw [hlen_t]; omega
    rw [hL_h] at hv
    by_cases h1 : m + 1 < P.length
    · have hR_h : T.head dR = T.vert (P[m + 1]'h1) := by
        simpa [dR, PR, List.getElem_drop] using hP.2 ⟨m, by omega⟩
      rw [hR_h] at hv
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nod)
        (a₁ := ⟨m - 1, by simp; omega⟩) (a₂ := ⟨m + 1, by simp [h1]⟩) (by simpa using hv))
      dsimp only at this; omega
    · have hR_h : T.head dR = v₂ := by
        have : dR = PR.getLast hPR.1 := by dsimp only [dR]; rw [List.getLast_eq_getElem]; congr 1; omega
        rw [this]; exact hPR_e
      rw [hR_h] at hv; exact hP_no_end _ (List.getElem_mem _) hv
  obtain ⟨rL, hrL_lt, hrL_eq⟩ := rotVInv_trans G.toPlaneTri e dL (hev.trans hPL_s.symm)
  obtain ⟨rR, hrR_lt, hrR_eq⟩ := rotVInv_trans G.toPlaneTri e dR (hev.trans hPR_s.symm)
  rw [hev, hdv1] at hrL_lt hrR_lt
  have hrL_pos : 0 < rL := Nat.pos_of_ne_zero fun h => he_ne_dL (by rw [h] at hrL_eq; exact hrL_eq)
  have hrR_pos : 0 < rR := Nat.pos_of_ne_zero fun h => he_ne_dR (by rw [h] at hrR_eq; exact hrR_eq)
  have hrL_ne_rR : rL ≠ rR := fun h => hdL_ne_dR (by rw [← hrL_eq, h, hrR_eq])
  have ha1_eq : (∑ i : Fin ([e] : List D).length, unitVec (pathDirs G.toPlaneTri [e] hP1 hP1_reg 0 i)) = (1, 0) := by
    change (∑ i : Fin 1, unitVec (pathDirs G.toPlaneTri [e] hP1 hP1_reg 0 i)) = (1, 0)
    rw [Fin.sum_univ_one]; rfl
  have hk5 : (-Fin.ofNat 6 5 : Fin 6) = 1 := by decide
  have hk7 : (-Fin.ofNat 6 7 : Fin 6) = 5 := by decide
  rcases lt_or_gt_of_ne hrL_ne_rR with hlt | hgt
  · -- Order 3a: `(u₁, u₂, v₂)`!
    have h3 := three_star_contour_eq G v₁ u₁ u₂ v₂ hu1v1.symm hu2v1.symm hv12 hu12 hu1v2 hu2v2
      (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
      [e] PL PR hP1 hPL hPR hP1_s hP1_e hPL_s hPL_e hPR_s hPR_e hP1_nod hPL_nod hPR_nod
      hP1_no_end hPL_no_end hPR_no_end hP1_reg hPL_reg hPR_reg hdisj1L hdisj1R hdisjLR
      rL rR hrL_pos hlt (by rw [hdv1]; exact hrR_lt) hrL_eq hrR_eq
    dsimp only at h3
    rw [ha1_eq, hdu1, hdu2, hdv2, hk5, hk7] at h3
    set a₂ := ∑ i : Fin PL.length, unitVec (pathDirs G.toPlaneTri PL hPL hPL_reg (-Fin.ofNat 6 rL) i)
    set a₃ := ∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg (-Fin.ofNat 6 rR) i)
    obtain ⟨hxy2, ha3_eq⟩ := case3a_alg a₂ a₃ h3.1 h3.2
    have hc2 := fun d hd => cone_fin6_elim hu2v1.symm hPL_short hPL_reg rL d hd a₂ rfl
    have hc3 := fun d hd => cone_fin6_elim hv12 hPR_short hPR_reg rR d hd a₃ rfl
    have hL : rL = 1 ∨ rL = 2 ∨ rL = 3 := by omega
    have hR : rR = 2 ∨ rR = 3 ∨ rR = 4 := by omega
    rcases hL with rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl <;> (try omega)
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      have h3 := (hc3 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
  · -- Order 3b: `(u₁, v₂, u₂)`!
    have h3 := three_star_contour_eq G v₁ u₁ v₂ u₂ hu1v1.symm hv12 hu2v1.symm hu1v2 hu12 hu2v2.symm
      (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)))
      [e] PR PL hP1 hPR hPL hP1_s hP1_e hPR_s hPR_e hPL_s hPL_e hP1_nod hPR_nod hPL_nod
      hP1_no_end hPR_no_end hPL_no_end hP1_reg hPR_reg hPL_reg hdisj1R hdisj1L
      (fun x hx => by
        rcases hx with ht | rfl
        · refine ⟨fun h => (hdisjLR x (Or.inl h)).1 ht, fun h => (hdisjLR x (Or.inr h)).1 ht⟩
        · exact ⟨fun h => (hdisjLR x (Or.inl h)).2 rfl, hu2v2.symm⟩)
      rR rL hrR_pos hgt (by rw [hdv1]; exact hrL_lt) hrR_eq hrL_eq
    dsimp only at h3
    rw [ha1_eq, hdu1, hdv2, hdu2, hk5, hk7] at h3
    set a₂ := ∑ i : Fin PR.length, unitVec (pathDirs G.toPlaneTri PR hPR hPR_reg (-Fin.ofNat 6 rR) i)
    set a₃ := ∑ i : Fin PL.length, unitVec (pathDirs G.toPlaneTri PL hPL hPL_reg (-Fin.ofNat 6 rL) i)
    obtain ⟨hxy2, ha3_eq⟩ := case3b_alg a₂ a₃ h3.1 h3.2
    have hc2 := fun d hd => cone_fin6_elim hv12 hPR_short hPR_reg rR d hd a₂ rfl
    have hc3 := fun d hd => cone_fin6_elim hu2v1.symm hPL_short hPL_reg rL d hd a₃ rfl
    have hR : rR = 1 ∨ rR = 2 ∨ rR = 3 := by omega
    have hL : rL = 2 ∨ rL = 3 ∨ rL = 4 := by omega
    rcases hR with rfl | rfl | rfl <;> rcases hL with rfl | rfl | rfl <;> (try omega)
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 5 fin6_neg_ofNat_1).2.2.2.2.2 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      have h3 := (hc3 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 4 fin6_neg_ofNat_2).2.2.2.2.1 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega
    · have h2 := (hc2 3 fin6_neg_ofNat_3).2.2.2.1 rfl
      have h3 := (hc3 2 fin6_neg_ofNat_4).2.2.1 rfl
      rw [ha3_eq] at h3; dsimp only at h3; omega

/-! ### Part 6: Case 4 (`u₁ ∈ V_P, v₁ ∈ V_P`) — impossible -/

private lemma deg5_shortest_gap_mid (G : PlaneTri D V) {u v w : V} {Q : List D}
    (hS : IsShortestDartPath G.T u v Q) {i : ℕ} (hi : i + 1 < Q.length)
    (hdeg : G.deg (G.T.head (Q[i]'(by omega))) = 5)
    (r₂ : ℕ) (hr2_pos : 0 < r₂) (hr2_lt : r₂ < 5)
    (hrot : G.T.rotVInv^[r₂] (G.T.twin (Q[i]'(by omega))) = Q[i + 1]'hi)
    (hw : G.T.head (Q[i + 1]'hi) = w) :
    r₂ = 2 ∨ r₂ = 3 := by
  set T := G.T
  set e' := Q[i]'(by omega)
  set d₂ := Q[i + 1]'hi
  have hno_edge : ∀ f : D, T.vert f = T.vert e' → T.head f = w → False := fun f hfv hfh => by
    set Q' := Q.take i ++ [f] ++ Q.drop (i + 2)
    have hQ'path : DartPath T Q' := by
      refine ⟨by simp [Q'], fun ⟨j, hj⟩ => ?_⟩
      dsimp only
      have hlen_t : (Q.take i).length = i := by simp [List.length_take, Nat.min_eq_left (by omega : i ≤ Q.length)]
      have hlen_Q' : Q'.length = i + 1 + (Q.length - (i + 2)) := by
        simp [Q', hlen_t, List.length_drop]; omega
      by_cases h1 : j + 1 < i
      · have hL : Q'[j]'(by omega) = Q[j]'(by omega) := by
          dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]
        have hR : Q'[j + 1]'(by omega) = Q[j + 1]'(by omega) := by
          dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]
        rw [hL, hR]; exact hS.1.2 ⟨j, by omega⟩
      · by_cases h2 : j + 1 = i
        · have hLHS : Q'[j]'(by omega) = Q[i - 1]'(by omega) := by
            dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]
            congr 1; omega
          have hRHS : Q'[j + 1]'(by omega) = f := by
            dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_right (by simp [hlen_t]; omega)]
            simp [hlen_t, h2]
          rw [hLHS, hRHS, hfv]; exact (hS.1.2 ⟨i - 1, by omega⟩).trans (by dsimp only [e']; congr 2; omega)
        · by_cases h3 : j = i
          · have hLHS : Q'[j]'(by omega) = f := by
              dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_right (by simp [hlen_t]; omega)]
              simp [hlen_t, h3]
            have hRHS : Q'[j + 1]'(by omega) = Q[i + 2]'(by omega) := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega)]
              simp [hlen_t, h3]
            rw [hLHS, hRHS, hfh, ← hw]; exact hS.1.2 ⟨i + 1, by omega⟩
          · have hj_ge : i + 1 ≤ j := by omega
            have hLHS : Q'[j]'(by omega) = Q[j + 1]'(by omega) := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega), List.getElem_drop]
              congr 1; simp [hlen_t]; omega
            have hRHS : Q'[j + 1]'(by omega) = Q[j + 2]'(by omega) := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega), List.getElem_drop]
              congr 1; simp [hlen_t]; omega
            rw [hLHS, hRHS]; exact hS.1.2 ⟨j + 1, by omega⟩
    have hlen_t : (Q.take i).length = i := by simp [List.length_take, Nat.min_eq_left (by omega : i ≤ Q.length)]
    have hQ's : dartPathStart T Q' hQ'path.1 = u := by
      rw [← hS.2.1]; unfold dartPathStart
      by_cases hi0 : i = 0
      · subst hi0; dsimp only [Q']; simp only [List.take_zero, List.nil_append, List.singleton_append, List.getElem_cons_zero]
        exact hfv
      · dsimp only [Q']; rw [List.getElem_append_left (by rw [List.length_append, List.length_singleton, hlen_t]; omega), List.getElem_append_left (by rw [hlen_t]; exact Nat.pos_of_ne_zero hi0), List.getElem_take]
    have hQ'e : dartPathEnd T Q' hQ'path.1 = v := by
      rw [← hS.2.2.1]; unfold dartPathEnd
      by_cases hend : i + 2 = Q.length
      · dsimp only [Q']; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        have hdrop_nil : Q.drop (i + 2) = [] := by rw [hend]; exact List.drop_length
        simp only [hdrop_nil, List.append_nil, List.length_append, List.length_singleton, hlen_t]
        rw [List.getElem_append_right (by simp [hlen_t])]
        simp only [hlen_t, Nat.add_sub_cancel, Nat.sub_self, List.getElem_singleton]
        have hlast_eq : Q[i + 1]'hi = Q[Q.length - 1]'(by omega) := by congr 1; omega
        rw [hfh, ← hw]; exact congrArg T.head hlast_eq
      · dsimp only [Q']; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        rw [List.getElem_append_right (by simp [hlen_t, List.length_drop]; omega), List.getElem_drop]
        congr 2; simp [hlen_t, List.length_drop]; omega
    have hle := hS.2.2.2 Q' hQ'path hQ's hQ'e
    have hlen_Q' : Q'.length = Q.length - 1 := by simp [Q', hlen_t, List.length_drop]; omega
    omega
  by_contra hne; push Not at hne
  have h14 : r₂ = 1 ∨ r₂ = 4 := by omega
  rcases h14 with rfl | rfl
  · -- `r₂ = 1`: `d₂ = T.nextF e'`, shortcut `f := T.twin (T.nextF (T.nextF e'))`!
    have hd2_eq : d₂ = T.nextF e' := by
      change T.rotVInv (T.twin e') = d₂ at hrot
      unfold DartTri.rotVInv at hrot; rw [T.twin_invol] at hrot; exact hrot.symm
    let f := T.twin (T.nextF (T.nextF e'))
    refine hno_edge f ?_ ?_
    · change T.head (T.nextF (T.nextF e')) = T.vert e'
      unfold DartTri.head; rw [← T.vert_nextF, T.nextF_cube]
    · unfold DartTri.head; rw [T.twin_invol, T.vert_nextF, ← hd2_eq]; exact hw
  · -- `r₂ = 4`: `d₂ = T.rotV (T.twin e')`, shortcut `f := T.nextF (T.twin e')`!
    have hd2_eq : d₂ = T.rotV (T.twin e') := by
      have h5 : T.rotVInv^[5] (T.twin e') = T.twin e' := hdeg ▸ rotVInv_pow_deg G (T.twin e')
      have hstep : T.rotVInv d₂ = T.twin e' := by
        rw [← hrot, ← Function.iterate_succ_apply' T.rotVInv 4 (T.twin e')]; exact h5
      have := congrArg T.rotV hstep; rwa [T.rotV_rotVInv] at this
    let f := T.nextF (T.twin e')
    refine hno_edge f ?_ ?_
    · rw [T.vert_nextF, T.twin_invol]
    · rw [hd2_eq] at hw
      unfold DartTri.head at hw ⊢
      rw [← T.vert_nextF]
      have hpf : T.nextF f = T.prevF (T.twin e') := rfl
      rw [hpf]
      unfold DartTri.rotV at hw; rw [T.twin_invol] at hw; exact hw

private lemma shortest_path_adj_consecutive (G : PlaneTri D V) {u v u₁ v₁ : V} {P : List D}
    (hS : IsShortestDartPath G.T u v P) (hadj : G.adj u₁ v₁)
    {i₁ i₂ : ℕ} (hi1 : i₁ < P.length) (hi2 : i₂ < P.length)
    (hu1 : G.T.vert (P[i₁]'hi1) = u₁) (hv1 : G.T.vert (P[i₂]'hi2) = v₁) (hne : u₁ ≠ v₁) :
    i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by
  set T := G.T
  have hno_jump : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length), a + 1 < b →
      G.adj (T.vert (P[a]'ha)) (T.vert (P[b]'hb)) → False := by
    rintro a b ha hb hlt ⟨f, hfv, hfh⟩
    let Q' : List D := P.take a ++ [f] ++ P.drop b
    have hlen_t : (P.take a).length = a := by simp [List.length_take, Nat.min_eq_left (le_of_lt ha)]
    have hQ'path : DartPath T Q' := by
      refine ⟨by simp [Q'], fun ⟨j, hj⟩ => ?_⟩
      dsimp only
      have hlen_Q' : Q'.length = a + 1 + (P.length - b) := by
        dsimp only [Q']; rw [List.length_append, List.length_append, List.length_singleton, hlen_t, List.length_drop]
      by_cases h1 : j + 1 < a
      · have hL : Q'[j]'(by omega) = P[j]'(by omega) := by
          dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]
        have hR : Q'[j + 1]'(by omega) = P[j + 1]'(by omega) := by
          dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]
        rw [hL, hR]; exact hS.1.2 ⟨j, by omega⟩
      · by_cases h2 : j + 1 = a
        · have hL : Q'[j]'(by omega) = P[a - 1]'(by omega) := by
            dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_take]; congr 1; omega
          have hR : Q'[j + 1]'(by omega) = f := by
            dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_right (by simp [hlen_t]; omega)]; simp [hlen_t, h2]
          rw [hL, hR, hfv]
          have h1 := hS.1.2 ⟨a - 1, by omega⟩; dsimp only at h1
          exact h1.trans (by congr 2; omega)
        · by_cases h3 : j = a
          · have hL : Q'[j]'(by omega) = f := by
              dsimp only [Q']; rw [List.getElem_append_left (by simp [hlen_t]; omega), List.getElem_append_right (by simp [hlen_t]; omega)]; simp [hlen_t, h3]
            have hR : Q'[j + 1]'(by omega) = P[b]'hb := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega)]; simp [hlen_t, h3]
            rw [hL, hR, hfh]
          · have hL : Q'[j]'(by omega) = P[b + (j - (a + 1))]'(by omega) := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega), List.getElem_drop]; congr 1; simp [hlen_t]
            have hR : Q'[j + 1]'(by omega) = P[b + (j - (a + 1)) + 1]'(by omega) := by
              dsimp only [Q']; rw [List.getElem_append_right (by simp [hlen_t]; omega), List.getElem_drop]; congr 1; simp [hlen_t]; omega
            rw [hL, hR]; exact hS.1.2 ⟨b + (j - (a + 1)), by omega⟩
    have hQ's : dartPathStart T Q' hQ'path.1 = u := by
      rw [← hS.2.1]; unfold dartPathStart
      by_cases ha0 : a = 0
      · subst ha0; dsimp only [Q']; simp only [List.take_zero, List.nil_append, List.singleton_append, List.getElem_cons_zero]; exact hfv
      · dsimp only [Q']; rw [List.getElem_append_left (by rw [List.length_append, List.length_singleton, hlen_t]; omega), List.getElem_append_left (by rw [hlen_t]; exact Nat.pos_of_ne_zero ha0), List.getElem_take]
    have hQ'e : dartPathEnd T Q' hQ'path.1 = v := by
      rw [← hS.2.2.1]; unfold dartPathEnd
      dsimp only [Q']; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      rw [List.getElem_append_right (by simp [hlen_t, List.length_drop]; omega), List.getElem_drop]
      congr 2; simp [hlen_t, List.length_drop]; omega
    have hle := hS.2.2.2 Q' hQ'path hQ's hQ'e
    have hlen_Q' : Q'.length = a + 1 + (P.length - b) := by
      dsimp only [Q']; rw [List.length_append, List.length_append, List.length_singleton, hlen_t, List.length_drop]
    omega
  have hi12 : i₁ ≠ i₂ := fun h => hne (by subst h; exact hu1.symm.trans hv1)
  by_contra hcon; push Not at hcon
  rcases lt_or_gt_of_ne hi12 with hlt | hgt
  · exact hno_jump hi1 hi2 (by omega) (by rw [hu1, hv1]; exact hadj)
  · exact hno_jump hi2 hi1 (by omega) (by rw [hu1, hv1]; exact G.adj_symm hadj)

private lemma cone_sum_ge_one {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) (hdir : dir₀ = 0 ∨ dir₀ = 1) :
    let b := ∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg dir₀ i)
    1 ≤ b.1 + b.2 := by
  dsimp only
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hS.1.1
  rcases hdir with rfl | rfl <;>
  rcases shortest_reg_path_two_dirs huv hS hreg _ with hL | hR
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split (pathDirs G P hS.1 hreg 0) 0 1 (by decide) hL hpos (pathDirs_zero G P hS.1 hreg 0)
    have h := (cone_fin6_coords 0 p q hp _ (Or.inl hsp)).1 rfl; omega
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split (pathDirs G P hS.1 hreg 0) 0 5 (by decide) (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg 0)
    have h := (cone_fin6_coords 0 p q hp _ (Or.inr hsp)).1 rfl; omega
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split (pathDirs G P hS.1 hreg 1) 1 2 (by decide) hL hpos (pathDirs_zero G P hS.1 hreg 1)
    have h := (cone_fin6_coords 1 p q hp _ (Or.inl hsp)).2.1 rfl; omega
  · obtain ⟨p, q, hp, _, hsp, _, _⟩ := sum_unitVec_pair_split (pathDirs G P hS.1 hreg 1) 1 0 (by decide) (fun i => (hR i).symm) hpos (pathDirs_zero G P hS.1 hreg 1)
    have h := (cone_fin6_coords 1 p q hp _ (Or.inr hsp)).2.1 rfl; omega

private lemma pairs_case4_orient (G : HomotopyDiskPlane D V)
    (w₁ w₂ : V) (hww : w₁ ≠ w₂)
    (u₁ v₁ : V) (hu1v1 : u₁ ≠ v₁)
    (hu1w1 : u₁ ≠ w₁) (hu1w2 : u₁ ≠ w₂) (hv1w1 : v₁ ≠ w₁) (hv1w2 : v₁ ≠ w₂)
    (hdv1 : G.deg v₁ = 5)
    (hdw1 : G.deg w₁ = 7 ∨ G.deg w₁ = 5) (hdw2 : G.deg w₂ = 7 ∨ G.deg w₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = v₁ ∨ w = w₁ ∨ w = w₂)
    (hpair_ord : (G.deg w₁ = 7 ∧ G.deg w₂ = 5) ∨ (G.deg w₁ = 5 ∧ G.deg w₂ = 7))
    (Q : List D) (hQshort : IsShortestDartPath G.T w₁ w₂ Q)
    (i₁ : ℕ) (hi1 : i₁ + 1 < Q.length)
    (hu1 : G.T.vert (Q[i₁]'(by omega)) = u₁) (hv1 : G.T.vert (Q[i₁ + 1]'hi1) = v₁) :
    False := by
  set T := G.T
  obtain ⟨hQ_nod, hQ_no_end⟩ := isShortestDartPath_simple hww hQshort
  have hQ := hQshort.1
  have hQ_s := hQshort.2.1; have hQ_e := hQshort.2.2.1
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.1
  have hQ_s0 : T.vert (Q[0]'hQpos) = w₁ := hQ_s
  have hi1_pos : 0 < i₁ := Nat.pos_of_ne_zero fun h => hu1w1 (by subst h; exact hu1.symm.trans hQ_s0)
  have hi2_lt : i₁ + 1 < Q.length := hi1
  -- Split `Q` into `P₁ := dartPathRev T (Q.take i₁)`, `e' := Q[i₁]`, `P₂ := Q.drop (i₁ + 1)`!
  obtain ⟨hP1_short, _, hP1_len, _⟩ := shortest_path_split_at hww hQshort hi1_pos (by omega)
  rw [hu1] at hP1_short
  obtain ⟨_, hP2_short, _, hP2_len⟩ := shortest_path_split_at hww hQshort (by omega : 0 < i₁ + 1) hi2_lt
  rw [hv1] at hP2_short
  set P₁ := dartPathRev T (Q.take i₁)
  set e' := Q[i₁]'(by omega)
  set P₂ := Q.drop (i₁ + 1)
  have hP₁ := hP1_short.1; have hP₂ := hP2_short.1
  have hP₁_s := hP1_short.2.1; have hP₁_e := hP1_short.2.2.1
  have hP₂_s := hP2_short.2.1; have hP₂_e := hP2_short.2.2.1
  obtain ⟨hP₁_nod, hP₁_no_end⟩ := isShortestDartPath_simple hu1w1 hP1_short
  obtain ⟨hP₂_nod, hP₂_no_end⟩ := isShortestDartPath_simple hv1w2 hP2_short
  have hP1pos : 0 < P₁.length := List.length_pos_of_ne_nil hP₁.1
  have hP2pos : 0 < P₂.length := List.length_pos_of_ne_nil hP₂.1
  have hP₁_s0 : T.vert (P₁[0]'hP1pos) = u₁ := hP₁_s
  have hP₂_s0 : T.vert (P₂[0]'hP2pos) = v₁ := hP₂_s
  have hlen_t : (Q.take i₁).length = i₁ := by simp [List.length_take, Nat.min_eq_left (by omega : i₁ ≤ Q.length)]
  have hP1_in : ∀ i : Fin P₁.length, ∃ j, ∃ hj : j < Q.length, j ≤ i₁ ∧ T.vert (P₁[i.val]'i.isLt) = T.vert (Q[j]'hj) := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨i₁, by omega, le_refl i₁, hP₁_s.trans hu1.symm⟩
    · have hj_lt : i₁ - i < Q.length := by omega
      refine ⟨i₁ - i, hj_lt, by omega, ?_⟩
      change T.vert ((dartPathRev T (Q.take i₁))[i]'hi) = _
      rw [dartPathRev_getElem, List.getElem_take]
      have h1 := hQ.2 ⟨i₁ - 1 - i, by omega⟩; dsimp only at h1
      calc T.head (Q[(Q.take i₁).length - 1 - i]'(by rw [hlen_t]; omega))
          = T.head (Q[i₁ - 1 - i]'(by omega)) := by congr 2; rw [hlen_t]
        _ = T.vert (Q[i₁ - 1 - i + 1]'(by omega)) := h1
        _ = T.vert (Q[i₁ - i]'hj_lt) := by congr 2; omega
  have hP2_in : ∀ i : Fin P₂.length, ∃ j, ∃ hj : j < Q.length, i₁ + 1 ≤ j ∧ T.vert (P₂[i.val]'i.isLt) = T.vert (Q[j]'hj) :=
    fun ⟨i, hi⟩ => ⟨i₁ + 1 + i, by omega, by omega, by simp [P₂, List.getElem_drop]⟩
  have hP₁_reg : ∀ i : Fin (P₁.length - 1), G.deg (T.vert (P₁[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, hji, hjeq⟩ := hP1_in ⟨i.val + 1, by omega⟩
    rcases honly _ hne6 with h | h | h | h
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP₁_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hP1pos]⟩) (by simpa using h.trans hP₁_s0.symm))
      dsimp only at this; omega
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i₁ + 1, by simp [hi2_lt]⟩) (by simpa using hjeq.symm.trans (h.trans hv1.symm)))
      dsimp only at this; omega
    · exact hP₁_no_end _ (List.getElem_mem _) h
    · exact hQ_no_end _ (List.getElem_mem hj) (hjeq.symm.trans h)
  have hP₂_reg : ∀ i : Fin (P₂.length - 1), G.deg (T.vert (P₂[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne6
    obtain ⟨j, hj, hji, hjeq⟩ := hP2_in ⟨i.val + 1, by omega⟩
    rcases honly _ hne6 with h | h | h | h
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i₁, by simp; omega⟩) (by simpa using hjeq.symm.trans (h.trans hu1.symm)))
      dsimp only at this; omega
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP₂_nod)
        (a₁ := ⟨i.val + 1, by simp; omega⟩) (a₂ := ⟨0, by simp [hP2pos]⟩) (by simpa using h.trans hP₂_s0.symm))
      dsimp only at this; omega
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
        (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨0, by simp [hQpos]⟩) (by simpa using hjeq.symm.trans (h.trans hQ_s0.symm)))
      dsimp only at this; omega
    · exact hP₂_no_end _ (List.getElem_mem _) h
  have hdisj : ∀ x, (x ∈ P₁.map T.vert ∨ x = w₁) → x ∉ P₂.map T.vert ∧ x ≠ w₂ := by
    intro x hx
    have hL : ∃ j, ∃ hj : j < Q.length, j ≤ i₁ ∧ T.vert (Q[j]'hj) = x := by
      rcases hx with hm | rfl
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        obtain ⟨j, hj, hji, hjeq⟩ := hP1_in ⟨i, hi⟩
        exact ⟨j, hj, hji, hjeq.symm⟩
      · exact ⟨0, hQpos, Nat.zero_le _, hQ_s0⟩
    obtain ⟨j1, hj1, hj1_le, hj1_x⟩ := hL
    refine ⟨fun hm => ?_, fun hxw => hQ_no_end _ (List.getElem_mem hj1) (hj1_x.trans hxw)⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨j2, hj2, hj2_ge, hj2_x⟩ := hP2_in ⟨i, hi⟩
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
      (a₁ := ⟨j1, by simp [hj1]⟩) (a₂ := ⟨j2, by simp [hj2]⟩) (by simpa using hj1_x.trans hj2_x))
    dsimp only at this; omega
  have he'_h : T.head e' = v₁ := (hQ.2 ⟨i₁, by omega⟩).trans hv1
  have hd1_ne_e' : P₁[0]'hP1pos ≠ e' := fun h => by
    have hv := congrArg T.head h
    have h1 : T.head (P₁[0]'hP1pos) = T.vert (Q[i₁ - 1]'(by omega)) := by
      change T.head ((dartPathRev T (Q.take i₁))[0]'hP1pos) = _
      rw [dartPathRev_getElem, List.getElem_take]; unfold DartTri.head; rw [T.twin_invol]; congr 2; rw [hlen_t]; omega
    rw [h1, he'_h] at hv
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
      (a₁ := ⟨i₁ - 1, by simp; omega⟩) (a₂ := ⟨i₁ + 1, by simp [hi2_lt]⟩) (by simpa using hv.trans hv1.symm))
    dsimp only at this; omega
  have htwe_ne_d2 : T.twin e' ≠ P₂[0]'hP2pos := fun h => by
    have hv := congrArg T.head h
    have h1 : T.head (T.twin e') = u₁ := by unfold DartTri.head; rw [T.twin_invol]; exact hu1
    rw [h1] at hv
    have h2 : T.head (P₂[0]'hP2pos) = (if h : i₁ + 2 < Q.length then T.vert (Q[i₁ + 2]'h) else w₂) := by
      simp only [P₂, List.getElem_drop]
      by_cases hi2 : i₁ + 2 < Q.length
      · rw [dite_eq_left hi2]; exact hQ.2 ⟨i₁ + 1, by omega⟩
      · rw [dite_eq_right hi2]
        have : Q[i₁ + 1 + 0]'(by omega) = Q.getLast hQ.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [this]; exact hQ_e
    rw [h2] at hv
    by_cases hi2 : i₁ + 2 < Q.length
    · rw [dite_eq_left hi2] at hv
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQ_nod)
        (a₁ := ⟨i₁, by simp; omega⟩) (a₂ := ⟨i₁ + 2, by simp [hi2]⟩) (by simpa using hu1.trans hv))
      dsimp only at this; omega
    · rw [dite_eq_right hi2] at hv; exact hu1w2 hv
  obtain ⟨r₁, hr1_lt, hr1_eq⟩ := rotVInv_trans G.toPlaneTri (P₁[0]'hP1pos) e' (hP₁_s.trans hu1.symm)
  obtain ⟨r₂, hr2_lt, hr2_eq⟩ := rotVInv_trans G.toPlaneTri (T.twin e') (P₂[0]'hP2pos) (he'_h.trans hP₂_s.symm)
  rw [hP₁_s0] at hr1_lt
  rw [show T.vert (T.twin e') = v₁ from he'_h, hdv1] at hr2_lt
  have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h => hd1_ne_e' (by rw [h] at hr1_eq; exact hr1_eq)
  have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h => htwe_ne_d2 (by rw [h] at hr2_eq; exact hr2_eq)
  have hr2_mid : r₂ = 2 ∨ r₂ = 3 := deg5_shortest_gap_mid G.toPlaneTri hQshort hi1
    (by rw [hQ.2 ⟨i₁, by omega⟩, hv1]; exact hdv1) r₂ hr2_pos hr2_lt
    (by simpa [P₂, List.getElem_drop] using hr2_eq) rfl
  have h4 := four_vert_path_contour_eq G u₁ v₁ w₁ w₂ hu1v1 hu1w1 hu1w2 hv1w1 hv1w2 hww honly
    P₁ P₂ hP₁ hP₂ hP₁_s hP₁_e hP₂_s hP₂_e hP₁_nod hP₂_nod hP₁_no_end hP₂_no_end
    hP₁_reg hP₂_reg hdisj e' hu1 he'_h r₁ r₂ hr1_pos hr1_lt
    hr2_pos (by rw [hdv1]; exact hr2_lt) hr1_eq hr2_eq
  dsimp only at h4
  set θ_e : Fin 6 := -Fin.ofNat 6 r₁
  set θ₂ : Fin 6 := θ_e + 3 - Fin.ofNat 6 r₂
  set a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg 0 i)
  set a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg θ₂ i)
  set b₁ := rotEis (-θ_e) a₁
  set b₂ := rotEis (-θ_e) a₂
  have he_rot : rotEis (-θ_e) (unitVec θ_e) = (1, 0) := by
    rw [unitVec_add, show -θ_e + θ_e = 0 by abel]; rfl
  have hrot_sub : ∀ (m k : Fin 6) (u : Eis), rotEis m (eSub u (rotEis k u)) = eSub (rotEis m u) (rotEis k (rotEis m u)) :=
    fun m k ⟨x, y⟩ => by fin_cases m <;> fin_cases k <;> (ext <;> simp [rotEis, eSub] <;> ring)
  have hcr_rot : ∀ (m k : Fin 6) (u : Eis), eCross (rotEis m u) (rotEis k (rotEis m u)) = eCross u (rotEis k u) :=
    fun m k u => by rw [rotEis_add, add_comm k m, ← rotEis_add, eCross_rotEis]
  have hb2_eq : b₂ = ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg (3 - Fin.ofNat 6 r₂) i) := by
    dsimp only [b₂, a₂]
    rw [← sum_unitVec_pathDirs_shift G.toPlaneTri P₂ hP₂ hP₂_reg (-θ_e) θ₂]
    congr 1; funext i; congr 1; dsimp only [θ₂]; abel
  have hdir_pos : (3 - Fin.ofNat 6 r₂ : Fin 6) = 0 ∨ (3 - Fin.ofNat 6 r₂ : Fin 6) = 1 := by
    rcases hr2_mid with rfl | rfl <;> decide
  have hb2_ge1 : 1 ≤ b₂.1 + b₂.2 := by
    rw [hb2_eq]; exact cone_sum_ge_one hv1w2 hP2_short hP₂_reg (3 - Fin.ofNat 6 r₂) hdir_pos
  have hk5 : (-Fin.ofNat 6 5 : Fin 6) = 1 := by decide
  have hk7 : (-Fin.ofNat 6 7 : Fin 6) = 5 := by decide
  have hrot_zero : ∀ m : Fin 6, rotEis m (0, 0) = (0, 0) := fun m => by fin_cases m <;> rfl
  have hcomm : ∀ (k : Fin 6) (u : Eis), rotEis (-θ_e) (rotEis k u) = rotEis k (rotEis (-θ_e) u) :=
    fun k u => by rw [rotEis_add, add_comm (-θ_e) k, ← rotEis_add]
  rcases hpair_ord with ⟨hw1_7, hw2_5⟩ | ⟨hw1_5, hw2_7⟩
  · -- Order 4a: `w₁ = u₂ (7), w₂ = v₂ (5)` → `b₂.1 + b₂.2 = -2`!
    rw [hw1_7, hw2_5, hdv1, hk5, hk7, show (1 + 1 : Fin 6) = 2 by decide] at h4
    have hs := congrArg (rotEis (-θ_e)) h4.1
    rw [rotEis_eAdd, rotEis_eAdd, hrot_zero, hrot_sub (-θ_e) 5 a₁,
        hcomm 5 (eSub (unitVec θ_e) (rotEis 2 (unitVec θ_e))), hrot_sub (-θ_e) 2 (unitVec θ_e), he_rot,
        hcomm 5 (eSub a₂ (rotEis 1 a₂)), hrot_sub (-θ_e) 1 a₂] at hs
    have hsh := h4.2
    rw [← hcr_rot (-θ_e) 5 a₁, ← hcr_rot (-θ_e) 1 a₂, ← hcr_rot (-θ_e) 2 (unitVec θ_e), he_rot] at hsh
    have hlast : eCross (eAdd (unitVec θ_e) (rotEis 2 (unitVec θ_e))) (eSub a₂ (rotEis 1 a₂)) =
        eCross (eAdd (1, 0) (rotEis 2 (1, 0))) (eSub b₂ (rotEis 1 b₂)) := by
      have h1 := eCross_rotEis (-θ_e) (eAdd (unitVec θ_e) (rotEis 2 (unitVec θ_e))) (eSub a₂ (rotEis 1 a₂))
      rw [rotEis_eAdd, hcomm, he_rot, hrot_sub] at h1
      exact h1.symm
    rw [hlast] at hsh
    have := case4a_alg b₁ b₂ hs hsh; omega
  · -- Order 4b: `w₁ = v₂ (5), w₂ = u₂ (7)` → `b₂.1 + b₂.2 = -1`!
    rw [hw1_5, hw2_7, hdv1, hk5, hk7, show (5 + 1 : Fin 6) = 0 by decide] at h4
    have hs := congrArg (rotEis (-θ_e)) h4.1
    rw [rotEis_eAdd, rotEis_eAdd, hrot_zero, hrot_sub (-θ_e) 1 a₁,
        hcomm 1 (eSub (unitVec θ_e) (rotEis 0 (unitVec θ_e))), hrot_sub (-θ_e) 0 (unitVec θ_e), he_rot,
        hcomm 1 (eSub a₂ (rotEis 5 a₂)), hrot_sub (-θ_e) 5 a₂] at hs
    have hsh := h4.2
    rw [← hcr_rot (-θ_e) 1 a₁, ← hcr_rot (-θ_e) 5 a₂, ← hcr_rot (-θ_e) 0 (unitVec θ_e), he_rot] at hsh
    have hlast : eCross (eAdd (unitVec θ_e) (rotEis 0 (unitVec θ_e))) (eSub a₂ (rotEis 5 a₂)) =
        eCross (eAdd (1, 0) (rotEis 0 (1, 0))) (eSub b₂ (rotEis 5 b₂)) := by
      have h1 := eCross_rotEis (-θ_e) (eAdd (unitVec θ_e) (rotEis 0 (unitVec θ_e))) (eSub a₂ (rotEis 5 a₂))
      rw [rotEis_eAdd, hcomm, he_rot, hrot_sub] at h1
      exact h1.symm
    rw [hlast] at hsh
    have := case4b_alg b₁ b₂ hs hsh; omega

/-! ### Part 7: Main Theorem — Lemma 6.2 (`lemma_pairs`) -/

/-- **Lemma 6.2 (`pairs`)** of Wang–Yue–Zeng (arXiv:2612.21789v1):
on a `HomotopyDiskPlane` whose exceptional vertices are exactly four distinct vertices
`{u₁, u₂, v₁, v₂}` of degrees `(7, 7, 5, 5)`, if `u₁ ~ v₁`, then `u₂ ~ v₂`! -/
theorem lemma_pairs (G : HomotopyDiskPlane D V)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (hpair1 : G.toPlaneTri.adj u₁ v₁) :
    G.toPlaneTri.adj u₂ v₂ := by
  obtain ⟨P, hPshort⟩ := exists_shortest_path_of_homotopy G hu2v2
  set V_P : Finset V := (P.map G.T.vert).toFinset ∪ {v₂}
  by_cases hu1 : u₁ ∈ V_P <;> by_cases hv1 : v₁ ∈ V_P
  · exfalso
    obtain ⟨i₁, hi1, hiu1⟩ : ∃ i, ∃ hi : i < P.length, G.T.vert (P[i]'hi) = u₁ := by
      rcases Finset.mem_union.mp hu1 with h | h
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd; exact ⟨i, hi, rfl⟩
      · exact absurd (Finset.mem_singleton.mp h) hu1v2
    obtain ⟨i₂, hi2, hiv1⟩ : ∃ i, ∃ hi : i < P.length, G.T.vert (P[i]'hi) = v₁ := by
      rcases Finset.mem_union.mp hv1 with h | h
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd; exact ⟨i, hi, rfl⟩
      · exact absurd (Finset.mem_singleton.mp h) hv12
    rcases shortest_path_adj_consecutive G.toPlaneTri hPshort hpair1 hi1 hi2 hiu1 hiv1 hu1v1 with h12 | h21
    · exact pairs_case4_orient G u₂ v₂ hu2v2 u₁ v₁ hu1v1 hu12 hu1v2 hu2v1.symm hv12 hdv1
        (Or.inl hdu2) (Or.inr hdv2) (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl <;> tauto)
        (Or.inl ⟨hdu2, hdv2⟩) P hPshort i₁ (by omega) hiu1
        ((show G.T.vert (P[i₁ + 1]'(by omega)) = G.T.vert (P[i₂]'hi2) by congr 2; exact h12.symm).trans hiv1)
    · set Pr := dartPathRev G.T P
      have hPr_short := dartPathRev_isShortest hPshort
      have hlen_r : Pr.length = P.length := dartPathRev_length G.T P
      have hi2_pos : 0 < i₂ := Nat.pos_of_ne_zero fun h => by
        have hP_s0 : G.T.vert (P[0]'(by omega)) = u₂ := hPshort.2.1
        exact hu2v1 (hP_s0.symm.trans (by subst h; exact hiv1))
      have hj1_lt : P.length - i₁ < Pr.length := by omega
      have hj2_lt : P.length - i₁ + 1 < Pr.length := by omega
      have hPr_u1 : G.T.vert (Pr[P.length - i₁]'hj1_lt) = u₁ := by
        change G.T.vert ((dartPathRev G.T P)[P.length - i₁]'hj1_lt) = u₁
        rw [dartPathRev_getElem]
        have h1 := hPshort.1.2 ⟨i₂, by omega⟩; dsimp only at h1
        calc G.T.head (P[P.length - 1 - (P.length - i₁)]'(by omega))
            = G.T.head (P[i₂]'(by omega)) := by congr 2; omega
          _ = G.T.vert (P[i₂ + 1]'(by omega)) := h1
          _ = G.T.vert (P[i₁]'hi1) := by congr 2; omega
          _ = u₁ := hiu1
      have hPr_v1 : G.T.vert (Pr[P.length - i₁ + 1]'hj2_lt) = v₁ := by
        change G.T.vert ((dartPathRev G.T P)[P.length - i₁ + 1]'hj2_lt) = v₁
        rw [dartPathRev_getElem]
        have h1 := hPshort.1.2 ⟨i₂ - 1, by omega⟩; dsimp only at h1
        calc G.T.head (P[P.length - 1 - (P.length - i₁ + 1)]'(by omega))
            = G.T.head (P[i₂ - 1]'(by omega)) := by congr 2; omega
          _ = G.T.vert (P[i₂ - 1 + 1]'(by omega)) := h1
          _ = G.T.vert (P[i₂]'hi2) := by congr 2; omega
          _ = v₁ := hiv1
      exact pairs_case4_orient G v₂ u₂ hu2v2.symm u₁ v₁ hu1v1 hu1v2 hu12 hv12 hu2v1.symm hdv1
        (Or.inr hdv2) (Or.inl hdu2) (fun w hw => by rcases honly w hw with rfl | rfl | rfl | rfl <;> tauto)
        (Or.inr ⟨hdv2, hdu2⟩) Pr hPr_short (P.length - i₁) hj2_lt hPr_u1 hPr_v1
  · exact pairs_case2_u1_on_P G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
      hdu1 hdu2 hdv1 hdv2 honly hpair1 P hPshort hu1 hv1
  · exact False.elim (pairs_case3_v1_on_P G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
      hdu1 hdu2 hdv1 hdv2 honly hpair1 P hPshort hu1 hv1)
  · exact pairs_case1_disjoint G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
      hdu1 hdu2 hdv1 hdv2 honly hpair1 P hPshort hu1 hv1

end ExcessTwoPairs2

end Conjectures.ArxivProblems.TriangularMinusOneAux
