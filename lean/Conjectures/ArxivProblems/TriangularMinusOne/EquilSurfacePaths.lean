import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceBridge
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceTree
import Conjectures.ArxivProblems.TriangularMinusOne.StructConseq

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Discrete straight geodesics on regular interior paths (`shortest_reg_path_two_dirs`,
`shortest_reg_path_eNormSq`), single-tree contour shoelace identity (`single_tree_contour_area`),
and combinatorial exterior lattice bijection (`exterior_lattice_bij_of_contour`) for Sections 6–8
of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Part 1: Discrete straight geodesics on `deg = 6` interior paths -/

section ShortestRegPath

variable {D V : Type*}

/-- A valid nonempty directed dart path in `T`. -/
def DartPath (T : DartTri D V) (P : List D) : Prop :=
  P ≠ [] ∧ ∀ i : Fin (P.length - 1),
    T.head (P[i.val]'(by omega)) = T.vert (P[i.val + 1]'(by omega))

/-- Starting vertex of a nonempty dart path. -/
def dartPathStart (T : DartTri D V) (P : List D) (h : P ≠ []) : V :=
  T.vert (P[0]'(List.length_pos_of_ne_nil h))

/-- Ending vertex of a nonempty dart path. -/
def dartPathEnd (T : DartTri D V) (P : List D) (h : P ≠ []) : V :=
  T.head (P.getLast h)

/-- A dart path `P` from `u` to `v` has minimum length among all dart paths from `u` to `v`. -/
def IsShortestDartPath (T : DartTri D V) (u v : V) (P : List D) : Prop :=
  ∃ h : DartPath T P,
    dartPathStart T P h.1 = u ∧ dartPathEnd T P h.1 = v ∧
    ∀ Q : List D, ∀ hQ : DartPath T Q,
      dartPathStart T Q hQ.1 = u → dartPathEnd T Q hQ.1 = v → P.length ≤ Q.length

/-- Existence of a shortest dart path whenever any dart path connects `u` to `v`. -/
lemma exists_shortest_dartPath (T : DartTri D V) {u v : V}
    (hex : ∃ P : List D, ∃ h : DartPath T P, dartPathStart T P h.1 = u ∧ dartPathEnd T P h.1 = v) :
    ∃ P : List D, IsShortestDartPath T u v P := by
  let pred : ℕ → Prop := fun n =>
    ∃ P : List D, P.length = n ∧ ∃ h : DartPath T P, dartPathStart T P h.1 = u ∧ dartPathEnd T P h.1 = v
  have hne : ∃ n, pred n := by rcases hex with ⟨P, h, hs, he⟩; exact ⟨P.length, P, rfl, h, hs, he⟩
  obtain ⟨P, hPlen, hP, hs, he⟩ := Nat.find_spec hne
  refine ⟨P, hP, hs, he, fun Q hQ hQs hQe => ?_⟩
  rw [hPlen]; exact Nat.find_min' hne ⟨Q, rfl, hQ, hQs, hQe⟩

/-- Concatenation of two matching dart paths. -/
lemma dartPath_append {T : DartTri D V} {P Q : List D}
    (hP : DartPath T P) (hQ : DartPath T Q)
    (hjoin : dartPathEnd T P hP.1 = dartPathStart T Q hQ.1) :
    ∃ hPQ : DartPath T (P ++ Q),
      dartPathStart T (P ++ Q) hPQ.1 = dartPathStart T P hP.1 ∧
      dartPathEnd T (P ++ Q) hPQ.1 = dartPathEnd T Q hQ.1 := by
  have hne : P ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hP.1 Q
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  have hchain : ∀ i : Fin ((P ++ Q).length - 1),
      T.head ((P ++ Q)[i.val]'(by omega)) = T.vert ((P ++ Q)[i.val + 1]'(by omega)) := by
    intro ⟨i, hi⟩; dsimp only
    by_cases h1 : i + 1 < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hP.2 ⟨i, by omega⟩
    · by_cases h2 : i + 1 = P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast : P[i]'(by omega) = P.getLast hP.1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hzero : i + 1 - P.length = 0 := by omega
        rw [hlast]; simp only [hzero]; exact hjoin
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - P.length = (i - P.length) + 1 := by omega
        simp only [hsub]
        exact hQ.2 ⟨i - P.length, by rw [List.length_append] at hi; omega⟩
  refine ⟨⟨hne, hchain⟩, ?_, ?_⟩
  · unfold dartPathStart; rw [List.getElem_append_left hPpos]
  · unfold dartPathEnd; simp [hQ.1]

/-- Any contiguous slice of a shortest dart path is itself a shortest dart path. -/
lemma isShortestDartPath_sub {T : DartTri D V} {u v : V} {P : List D}
    (hS : IsShortestDartPath T u v P) {a b : ℕ} (hab : a < b) (hb : b ≤ P.length) :
    IsShortestDartPath T (T.vert (P[a]'(by omega))) (T.head (P[b - 1]'(by omega)))
      ((P.drop a).take (b - a)) := by
  rcases hS with ⟨hP, hPs, hPe, hmin⟩
  set M := (P.drop a).take (b - a)
  have hMlen : M.length = b - a := by simp [M]; omega
  have hMne : M ≠ [] := by intro h; rw [h, List.length_nil] at hMlen; omega
  have hMget : ∀ j (hj : j < M.length), M[j]'hj = P[a + j]'(by omega) := fun j hj => by simp [M]
  have hMpath : DartPath T M := ⟨hMne, fun ⟨j, hj⟩ => by
    dsimp only
    rw [hMget j (by omega), hMget (j + 1) (by omega)]
    have hidx : a + (j + 1) = (a + j) + 1 := by omega
    simp only [hidx]; exact hP.2 ⟨a + j, by omega⟩⟩
  have hMs : dartPathStart T M hMne = T.vert (P[a]'(by omega)) := by
    unfold dartPathStart; rw [hMget 0 (by omega)]; simp
  have hMe : dartPathEnd T M hMne = T.head (P[b - 1]'(by omega)) := by
    unfold dartPathEnd; rw [List.getLast_eq_getElem, hMget (M.length - 1) (by omega)]
    congr 2; omega
  refine ⟨hMpath, hMs, hMe, fun Q hQ hQs hQe => ?_⟩
  have hlen_le : b - a ≤ Q.length := by
    by_cases ha0 : a = 0 <;> by_cases hbl : b = P.length
    · have h1 := hmin Q hQ (by rw [hQs, ← hPs]; unfold dartPathStart; congr 2)
        (by rw [hQe, ← hPe]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega)
      omega
    · set R := P.drop b
      have hRlen : R.length = P.length - b := List.length_drop
      have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
      have hRpath : DartPath T R := ⟨hRne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [R, List.getElem_drop]
        have hidx : b + (j + 1) = (b + j) + 1 := by omega
        simp only [hidx]; exact hP.2 ⟨b + j, by omega⟩⟩
      have hRs : dartPathStart T R hRne = T.vert (P[b]'(by omega)) := by unfold dartPathStart; simp [R]
      have hRe : dartPathEnd T R hRne = v := by
        unfold dartPathEnd; rw [← hPe]; unfold dartPathEnd
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
      have hjoin : dartPathEnd T Q hQ.1 = dartPathStart T R hRne := by
        rw [hQe, hRs]; have h1 := hP.2 ⟨b - 1, by omega⟩; dsimp only at h1
        rw [h1]; congr 2; omega
      obtain ⟨hQR, hQRs, hQRe⟩ := dartPath_append hQ hRpath hjoin
      have h1 := hmin (Q ++ R) hQR
        (by rw [hQRs, hQs, ← hPs]; unfold dartPathStart; congr 2)
        (hQRe.trans hRe)
      rw [List.length_append, hRlen] at h1; omega
    · set L := P.take a
      have hLlen : L.length = a := by simp [L]; omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨j, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by
        unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd T L hLne = T.head (P[a - 1]'(by omega)) := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]; congr 2; rw [List.length_take]; omega
      have hjoin : dartPathEnd T L hLpath.1 = dartPathStart T Q hQ.1 := by
        rw [hLe, hQs]; have h1 := hP.2 ⟨a - 1, by omega⟩; dsimp only at h1
        rw [h1]; congr 2; omega
      obtain ⟨hLQ, hLQs, hLQe⟩ := dartPath_append hLpath hQ hjoin
      have h1 := hmin (L ++ Q) hLQ (hLQs.trans hLs)
        (by rw [hLQe, hQe, ← hPe]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega)
      rw [List.length_append, hLlen] at h1; omega
    · set L := P.take a; set R := P.drop b
      have hLlen : L.length = a := by simp [L]; omega
      have hRlen : R.length = P.length - b := List.length_drop
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨j, by omega⟩⟩
      have hRpath : DartPath T R := ⟨hRne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [R, List.getElem_drop]
        have hidx : b + (j + 1) = (b + j) + 1 := by omega
        simp only [hidx]; exact hP.2 ⟨b + j, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by
        unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd T L hLne = T.head (P[a - 1]'(by omega)) := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]; congr 2; rw [List.length_take]; omega
      have hRs : dartPathStart T R hRne = T.vert (P[b]'(by omega)) := by unfold dartPathStart; simp [R]
      have hRe : dartPathEnd T R hRne = v := by
        unfold dartPathEnd; rw [← hPe]; unfold dartPathEnd
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
      have hjoin1 : dartPathEnd T L hLpath.1 = dartPathStart T Q hQ.1 := by
        rw [hLe, hQs]; have h1 := hP.2 ⟨a - 1, by omega⟩; dsimp only at h1
        rw [h1]; congr 2; omega
      obtain ⟨hLQ, hLQs, hLQe⟩ := dartPath_append hLpath hQ hjoin1
      have hjoin2 : dartPathEnd T (L ++ Q) hLQ.1 = dartPathStart T R hRne := by
        rw [hLQe, hQe, hRs]; have h1 := hP.2 ⟨b - 1, by omega⟩; dsimp only at h1
        rw [h1]; congr 2; omega
      obtain ⟨hLQR, hLQRs, hLQRe⟩ := dartPath_append hLQ hRpath hjoin2
      have h1 := hmin ((L ++ Q) ++ R) hLQR (hLQRs.trans (hLQs.trans hLs)) (hLQRe.trans hRe)
      rw [List.length_append, List.length_append, hLlen, hRlen] at h1; omega
  omega

/-- Direction step between two consecutive darts `(d₁, d₂)` at a `deg = 6` vertex `v`:
`rotV^[k] (twin d₁) = d₂`, returning the unique `k : Fin 6`. -/
noncomputable def regRotIdx (G : PlaneTri D V) (d₁ d₂ : D)
    (hjoin : G.T.head d₁ = G.T.vert d₂) (hdeg : G.deg (G.T.vert d₂) = 6) : Fin 6 :=
  have hex := G.rotV_trans (G.T.twin d₁) d₂ hjoin
  ⟨hex.choose, by
    have hlt := hex.choose_spec.1
    change hex.choose < G.deg (G.T.head d₁) at hlt
    rwa [hjoin, hdeg] at hlt⟩

lemma regRotIdx_spec (G : PlaneTri D V) (d₁ d₂ : D)
    (hjoin : G.T.head d₁ = G.T.vert d₂) (hdeg : G.deg (G.T.vert d₂) = 6) :
    G.T.rotV^[(regRotIdx G d₁ d₂ hjoin hdeg).val] (G.T.twin d₁) = d₂ :=
  (G.rotV_trans (G.T.twin d₁) d₂ hjoin).choose_spec.2

/-- Developed direction sequence of a `deg = 6`-interior dart path starting at `dir₀ : Fin 6`. -/
noncomputable def pathDirs (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) : Fin P.length → Fin 6 :=
  fun ⟨i, hi⟩ =>
    Nat.rec (motive := fun n => n < P.length → Fin 6)
      (fun _ => dir₀)
      (fun n ih hn =>
        ih (by omega) + 3 + regRotIdx G (P[n]'(by omega)) (P[n + 1]'hn)
          (hP.2 ⟨n, by omega⟩) (hreg ⟨n, by omega⟩))
      i hi

lemma pathDirs_zero (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) :
    pathDirs G P hP hreg dir₀ ⟨0, List.length_pos_of_ne_nil hP.1⟩ = dir₀ := rfl

lemma pathDirs_succ (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) (n : ℕ) (hn : n + 1 < P.length) :
    pathDirs G P hP hreg dir₀ ⟨n + 1, hn⟩ =
      pathDirs G P hP hreg dir₀ ⟨n, by omega⟩ + 3 +
        regRotIdx G (P[n]'(by omega)) (P[n + 1]'hn) (hP.2 ⟨n, by omega⟩) (hreg ⟨n, by omega⟩) := rfl

private lemma rotV_five_eq_inv (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[5] d = G.T.rotVInv d := by
  have h6 : G.T.rotV^[6] d = d := hdeg ▸ G.rotV_pow_deg d
  have hstep : G.T.rotV (G.T.rotV^[5] d) = d := by
    rw [← Function.iterate_succ_apply' G.T.rotV 5 d]; exact h6
  have := congrArg G.T.rotVInv hstep
  rwa [G.T.rotVInv_rotV] at this

private lemma rotV_four_eq_inv_two (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[4] d = G.T.rotVInv (G.T.rotVInv d) := by
  have h5 := rotV_five_eq_inv G d hdeg
  have hstep : G.T.rotV (G.T.rotV^[4] d) = G.T.rotVInv d := by
    rw [← Function.iterate_succ_apply' G.T.rotV 4 d]; exact h5
  have := congrArg G.T.rotVInv hstep
  rwa [G.T.rotVInv_rotV] at this

private lemma rotV_three_eq_inv_three (G : PlaneTri D V) (d : D) (hdeg : G.deg (G.T.vert d) = 6) :
    G.T.rotV^[3] d = G.T.rotVInv (G.T.rotVInv (G.T.rotVInv d)) := by
  have h4 := rotV_four_eq_inv_two G d hdeg
  have hstep : G.T.rotV (G.T.rotV^[3] d) = G.T.rotVInv (G.T.rotVInv d) := by
    rw [← Function.iterate_succ_apply' G.T.rotV 3 d]; exact h4
  have := congrArg G.T.rotVInv hstep
  rwa [G.T.rotVInv_rotV] at this

/-- At any `deg = 6` interior vertex of a shortest dart path between distinct vertices `u ≠ v`,
the transition index `k` lies in `{2, 3, 4}` (direction changes by `-1, 0, +1`). -/
lemma shortest_reg_turn_mem {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (i : Fin (P.length - 1)) :
    let k := regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hS.1.2 i) (hreg i)
    k = 2 ∨ k = 3 ∨ k = 4 := by
  dsimp only
  set T := G.T
  set d₁ := P[i.val]'(by omega)
  set d₂ := P[i.val + 1]'(by omega)
  have hk := regRotIdx_spec G d₁ d₂ (hS.1.2 i) (hreg i)
  have hsub := isShortestDartPath_sub hS (a := i.val) (b := i.val + 2) (by omega) (by omega)
  have hlen2 : ((P.drop i.val).take (i.val + 2 - i.val)).length = 2 := by simp; omega
  have hmin2 := hsub.2.2.2
  have hdeg_tw : G.deg (T.vert (T.twin d₁)) = 6 := by
    change G.deg (T.head d₁) = 6; rw [hS.1.2 i]; exact hreg i
  generalize hke : regRotIdx G d₁ d₂ (hS.1.2 i) (hreg i) = k at hk ⊢
  fin_cases k
  · -- k = 0: `d₂ = twin d₁`, so `head d₂ = vert d₁`!
    exfalso
    have hhd : T.head d₂ = T.vert d₁ := by
      simp only [Function.iterate_zero, id_eq] at hk
      rw [← hk]; unfold DartTri.head; rw [T.twin_invol]
    rcases hS with ⟨hP, hPs, hPe, hmin⟩
    by_cases hi0 : i.val = 0 <;> by_cases hil : i.val + 2 = P.length
    · apply huv
      have hu : u = T.vert d₁ := by rw [← hPs]; unfold dartPathStart; simp only [d₁, hi0]
      have hv : v = T.head d₂ := by
        rw [← hPe]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
        congr 2; omega
      exact hu.trans (hhd.symm.trans hv.symm)
    · set R := P.drop 2
      have hRlen : R.length = P.length - 2 := List.length_drop
      have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
      have hRpath : DartPath T R := ⟨hRne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [R, List.getElem_drop]
        have hidx : 2 + (j + 1) = (2 + j) + 1 := by omega
        simp only [hidx]; exact hP.2 ⟨2 + j, by omega⟩⟩
      have hRs : dartPathStart T R hRne = u := by
        unfold dartPathStart; simp only [R, List.getElem_drop, add_zero]
        have h1 := (hP.2 ⟨1, by omega⟩).symm; dsimp only at h1
        have h2 : P[1]'(by omega) = d₂ := by dsimp only [d₂]; congr 1; omega
        rw [h1, h2, hhd, ← hPs]; unfold dartPathStart; dsimp only [d₁]; congr 2
      have hRe : dartPathEnd T R hRne = v := by
        unfold dartPathEnd; rw [← hPe]; unfold dartPathEnd
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
      have := hmin R hRpath hRs hRe; omega
    · set L := P.take i.val
      have hLlen : L.length = i.val := by simp [L]; omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨j, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by
        unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd T L hLne = v := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]
        have h1 := hP.2 ⟨i.val - 1, by omega⟩; dsimp only at h1
        have h2 : i.val - 1 + 1 = i.val := by omega
        have h3 : T.head (P[i.val - 1]'(by omega)) = T.vert d₁ := by simpa [h2, d₁] using h1
        have hlenL : (P.take i.val).length - 1 = i.val - 1 := by rw [List.length_take]; omega
        simp only [hlenL, h3, ← hhd, ← hPe]
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; dsimp only [d₂]; congr 2; omega
      have := hmin L hLpath hLs hLe; omega
    · set L := P.take i.val; set R := P.drop (i.val + 2)
      have hLlen : L.length = i.val := by simp [L]; omega
      have hRlen : R.length = P.length - (i.val + 2) := List.length_drop
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨j, by omega⟩⟩
      have hRpath : DartPath T R := ⟨hRne, fun ⟨j, hj⟩ => by
        dsimp only; simp only [R, List.getElem_drop]
        have hidx : i.val + 2 + (j + 1) = (i.val + 2 + j) + 1 := by omega
        simp only [hidx]; exact hP.2 ⟨i.val + 2 + j, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by
        unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hRe : dartPathEnd T R hRne = v := by
        unfold dartPathEnd; rw [← hPe]; unfold dartPathEnd
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
      have hjoin : dartPathEnd T L hLne = dartPathStart T R hRne := by
        unfold dartPathEnd dartPathStart; rw [List.getLast_eq_getElem]
        simp only [L, R, List.getElem_take, List.getElem_drop, add_zero]
        have h1 := hP.2 ⟨i.val - 1, by omega⟩; dsimp only at h1
        have h2 : i.val - 1 + 1 = i.val := by omega
        have h3 : T.head (P[i.val - 1]'(by omega)) = T.vert d₁ := by simpa [h2, d₁] using h1
        have h4 := hP.2 ⟨i.val + 1, by omega⟩; dsimp only at h4
        have hlenL : (P.take i.val).length - 1 = i.val - 1 := by rw [List.length_take]; omega
        simp only [hlenL, h3, ← hhd]; exact h4
      obtain ⟨hLR, hLRs, hLRe⟩ := dartPath_append hLpath hRpath hjoin
      have := hmin (L ++ R) hLR (hLRs.trans hLs) (hLRe.trans hRe)
      rw [List.length_append, hLlen, hRlen] at this; omega
  · -- k = 1: `d₂ = rotV (twin d₁) = twin (prevF (twin d₁))`, shortcut `[nextF (twin d₁)]`!
    exfalso
    simp only [Function.iterate_one] at hk
    let q := T.nextF (T.twin d₁)
    have hq_path : DartPath T [q] := ⟨List.cons_ne_nil _ _, fun ⟨j, hj⟩ => by simp at hj⟩
    have hq_s : dartPathStart T [q] hq_path.1 = T.vert d₁ := by
      change T.vert q = T.vert d₁; dsimp only [q]; rw [T.vert_nextF, T.twin_invol]
    have hq_e : dartPathEnd T [q] hq_path.1 = T.head d₂ := by
      change T.head q = T.head d₂; dsimp only [q]
      rw [← hk]; unfold DartTri.rotV DartTri.head; rw [T.twin_invol, ← T.vert_nextF]; rfl
    have hle := hmin2 [q] hq_path hq_s hq_e
    simp only [hlen2, List.length_singleton] at hle; omega
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · -- k = 5: `d₂ = rotVInv (twin d₁) = nextF d₁`, shortcut `[twin (prevF d₁)]`!
    exfalso
    have h5 : d₂ = T.nextF d₁ := by
      have hk5 : G.T.rotV^[5] (G.T.twin d₁) = d₂ := hk
      rw [← hk5, rotV_five_eq_inv G (T.twin d₁) hdeg_tw]
      unfold DartTri.rotVInv; rw [T.twin_invol]
    let q := T.twin (T.prevF d₁)
    have hq_path : DartPath T [q] := ⟨List.cons_ne_nil _ _, fun ⟨j, hj⟩ => by simp at hj⟩
    have hq_s : dartPathStart T [q] hq_path.1 = T.vert d₁ := by
      change T.vert q = T.vert d₁; dsimp only [q]; change T.head (T.prevF d₁) = T.vert d₁
      unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
    have hq_e : dartPathEnd T [q] hq_path.1 = T.head d₂ := by
      change T.head q = T.head d₂; dsimp only [q]
      unfold DartTri.head; rw [T.twin_invol, h5, ← T.vert_nextF]; rfl
    have hle := hmin2 [q] hq_path hq_s hq_e
    simp only [hlen2, List.length_singleton] at hle; omega

/-- No shortest regular-interior path can make two `+1` (left) turns separated only by straight steps. -/
lemma shortest_reg_no_left_bend {G : PlaneTri D V} {u v : V} {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    {a b : ℕ} (hab : a < b) (hb : b + 1 < P.length)
    (ha4 : regRotIdx G (P[a]'(by omega)) (P[a + 1]'(by omega)) (hS.1.2 ⟨a, by omega⟩) (hreg ⟨a, by omega⟩) = 4)
    (hmid : ∀ j : ℕ, (hj1 : a < j) → (hj2 : j < b) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'(by omega)) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 3)
    (hb4 : regRotIdx G (P[b]'(by omega)) (P[b + 1]'(by omega)) (hS.1.2 ⟨b, by omega⟩) (hreg ⟨b, by omega⟩) = 4) :
    False := by
  set T := G.T
  have hrot_eq_nf : ∀ j : ℕ, (hj : j + 1 < P.length) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 4 →
      T.rotV (P[j + 1]'hj) = T.nextF (P[j]'(by omega)) := by
    intro j hj h4
    have hdeg_tw : G.deg (T.vert (T.twin (P[j]'(by omega)))) = 6 := by
      change G.deg (T.head (P[j]'(by omega))) = 6; rw [hS.1.2 ⟨j, by omega⟩]; exact hreg ⟨j, by omega⟩
    have hsp := regRotIdx_spec G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩)
    rw [h4, show (4 : Fin 6).val = 4 by rfl, rotV_four_eq_inv_two G _ hdeg_tw] at hsp
    rw [← hsp, T.rotV_rotVInv]; unfold DartTri.rotVInv; rw [T.twin_invol]
  have hrot2_eq_nf : ∀ j : ℕ, (hj : j + 1 < P.length) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 3 →
      T.rotV (T.rotV (P[j + 1]'hj)) = T.nextF (P[j]'(by omega)) := by
    intro j hj h3
    have hdeg_tw : G.deg (T.vert (T.twin (P[j]'(by omega)))) = 6 := by
      change G.deg (T.head (P[j]'(by omega))) = 6; rw [hS.1.2 ⟨j, by omega⟩]; exact hreg ⟨j, by omega⟩
    have hsp := regRotIdx_spec G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩)
    rw [h3, show (3 : Fin 6).val = 3 by rfl, rotV_three_eq_inv_three G _ hdeg_tw] at hsp
    rw [← hsp, T.rotV_rotVInv, T.rotV_rotVInv]; unfold DartTri.rotVInv; rw [T.twin_invol]
  have hopp_a : G.oppLeft (P[a]'(by omega)) = G.oppLeft (P[a + 1]'(by omega)) := by
    have h1 : T.head (T.rotV (P[a + 1]'(by omega))) = T.vert (T.prevF (P[a + 1]'(by omega))) := by
      unfold DartTri.rotV DartTri.head; rw [T.twin_invol]
    have h2 : T.head (T.nextF (P[a]'(by omega))) = T.vert (T.prevF (P[a]'(by omega))) := by
      unfold DartTri.head; rw [← T.vert_nextF]; rfl
    exact h2.symm.trans ((congrArg T.head (hrot_eq_nf a (by omega) ha4)).symm.trans h1)
  have hopp_b : G.oppLeft (P[b]'(by omega)) = G.oppLeft (P[b + 1]'(by omega)) := by
    have h1 : T.head (T.rotV (P[b + 1]'(by omega))) = T.vert (T.prevF (P[b + 1]'(by omega))) := by
      unfold DartTri.rotV DartTri.head; rw [T.twin_invol]
    have h2 : T.head (T.nextF (P[b]'(by omega))) = T.vert (T.prevF (P[b]'(by omega))) := by
      unfold DartTri.head; rw [← T.vert_nextF]; rfl
    exact h2.symm.trans ((congrArg T.head (hrot_eq_nf b (by omega) hb4)).symm.trans h1)
  let q0 : D := T.twin (T.prevF (P[a]'(by omega)))
  let qLast : D := T.twin (T.nextF (P[b + 1]'(by omega)))
  let qMid : List D := List.ofFn (fun t : Fin (b - (a + 1)) =>
    T.twin (T.nextF (T.rotV (P[a + 1 + t.val + 1]'(by omega)))))
  let Q : List D := q0 :: (qMid ++ [qLast])
  have hQlen : Q.length = b - a + 1 := by simp [Q, qMid]; omega
  have hQne : Q ≠ [] := List.cons_ne_nil _ _
  have hq0_v : T.vert q0 = T.vert (P[a]'(by omega)) := by
    dsimp only [q0]; change T.head (T.prevF (P[a]'(by omega))) = _
    unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
  have hq0_h : T.head q0 = G.oppLeft (P[a + 1]'(by omega)) := by
    rw [← hopp_a]; dsimp only [q0]; unfold DartTri.head PlaneTri.oppLeft; rw [T.twin_invol]
  have hqLast_v : T.vert qLast = G.oppLeft (P[b]'(by omega)) := by
    rw [hopp_b]; dsimp only [qLast]; change T.head (T.nextF (P[b + 1]'(by omega))) = _
    unfold DartTri.head PlaneTri.oppLeft; rw [← T.vert_nextF]; rfl
  have hqLast_h : T.head qLast = T.head (P[b + 1]'(by omega)) := by
    dsimp only [qLast]; unfold DartTri.head; rw [T.twin_invol, ← T.vert_nextF]
  have hqMid_vh : ∀ t : Fin (b - (a + 1)),
      T.vert (qMid[t.val]'(by simp [qMid])) = G.oppLeft (P[a + 1 + t.val]'(by omega)) ∧
      T.head (qMid[t.val]'(by simp [qMid])) = G.oppLeft (P[a + 1 + t.val + 1]'(by omega)) := by
    intro t
    simp only [qMid, List.getElem_ofFn]
    set j := a + 1 + t.val
    have hr := hrot2_eq_nf j (by omega) (hmid j (by omega) (by omega))
    constructor
    · change T.head (T.nextF (T.rotV (P[j + 1]'(by omega)))) = T.vert (T.prevF (P[j]'(by omega)))
      have h1 : T.head (T.nextF (T.rotV (P[j + 1]'(by omega)))) =
          T.head (T.rotV (T.rotV (P[j + 1]'(by omega)))) := by
        unfold DartTri.rotV DartTri.head; rw [T.twin_invol, ← T.vert_nextF]; rfl
      rw [h1, hr]; unfold DartTri.head; rw [← T.vert_nextF]; rfl
    · unfold DartTri.head PlaneTri.oppLeft
      rw [T.twin_invol, T.vert_nextF]; unfold DartTri.rotV; rw [T.twin_invol]
  have hQpath : DartPath T Q := by
    refine ⟨hQne, fun ⟨k, hk⟩ => ?_⟩; dsimp only
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Q, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
      by_cases hm0 : qMid.length = 0
      · have hab1 : b = a + 1 := by simp [qMid] at hm0; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hm0, Nat.sub_zero, List.getElem_singleton]
        rw [hq0_h, hqLast_v]; congr 2; omega
      · rw [List.getElem_append_left (by omega)]
        have h0 := (hqMid_vh ⟨0, by simp [qMid] at hm0; omega⟩).1
        simpa only [add_zero] using hq0_h.trans h0.symm
    · have hk1 : k - 1 < qMid.length := by rw [hQlen] at hk; simp [qMid]; omega
      have hleft : Q[k]'(by omega) = qMid[k - 1]'hk1 := by
        have hsub : Q[k]'(by omega) = Q[(k - 1) + 1]'(by omega) := by congr 1; omega
        rw [hsub]; dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_left hk1]
      rw [hleft]
      by_cases hlast : k < qMid.length
      · have hright : Q[k + 1]'(by omega) = qMid[k]'hlast := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_left hlast]
        have h2 := (hqMid_vh ⟨k - 1, by simp [qMid] at hk1; exact hk1⟩).2
        have h1 := (hqMid_vh ⟨k, by simp [qMid] at hlast; exact hlast⟩).1
        dsimp only at h2 h1
        rw [hright, h2, h1]; congr 2; omega
      · have hright : Q[k + 1]'(by omega) = qLast := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
          have hz : k - qMid.length = 0 := by simp [qMid] at hk1 hlast; omega
          simp only [hz, List.getElem_singleton]
        have h2 := (hqMid_vh ⟨k - 1, by simp [qMid] at hk1; exact hk1⟩).2
        dsimp only at h2
        rw [hright, h2, hqLast_v]; congr 2; simp [qMid] at hk1 hlast; omega
  have hQs : dartPathStart T Q hQne = T.vert (P[a]'(by omega)) := hq0_v
  have hQe : dartPathEnd T Q hQne = T.head (P[b + 2 - 1]'(by omega)) := by
    unfold dartPathEnd
    have heq : Q.getLast hQne = qLast := by
      have h1 : Q = (q0 :: qMid) ++ [qLast] := rfl
      simp only [Q, ← List.cons_append, List.getLast_append_singleton]
    rw [heq]; exact hqLast_h
  have hsub := isShortestDartPath_sub hS (a := a) (b := b + 2) (by omega) (by omega)
  have hle := hsub.2.2.2 Q hQpath hQs hQe
  have hmlen : ((P.drop a).take (b + 2 - a)).length = b - a + 2 := by simp; omega
  omega

/-- Symmetric to `shortest_reg_no_left_bend`: no shortest regular-interior path can make two `-1`
(right) turns separated only by straight steps. -/
lemma shortest_reg_no_right_bend {G : PlaneTri D V} {u v : V} {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    {a b : ℕ} (hab : a < b) (hb : b + 1 < P.length)
    (ha2 : regRotIdx G (P[a]'(by omega)) (P[a + 1]'(by omega)) (hS.1.2 ⟨a, by omega⟩) (hreg ⟨a, by omega⟩) = 2)
    (hmid : ∀ j : ℕ, (hj1 : a < j) → (hj2 : j < b) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'(by omega)) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 3)
    (hb2 : regRotIdx G (P[b]'(by omega)) (P[b + 1]'(by omega)) (hS.1.2 ⟨b, by omega⟩) (hreg ⟨b, by omega⟩) = 2) :
    False := by
  set T := G.T
  have hrot2 : ∀ j : ℕ, (hj : j + 1 < P.length) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 2 →
      T.rotV (T.rotV (T.twin (P[j]'(by omega)))) = P[j + 1]'hj := by
    intro j hj h2
    have hsp := regRotIdx_spec G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩)
    rw [h2] at hsp; exact hsp
  have hrot3 : ∀ j : ℕ, (hj : j + 1 < P.length) →
      regRotIdx G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩) = 3 →
      T.rotV (T.rotV (T.rotV (T.twin (P[j]'(by omega))))) = P[j + 1]'hj := by
    intro j hj h3
    have hsp := regRotIdx_spec G (P[j]'(by omega)) (P[j + 1]'hj) (hS.1.2 ⟨j, by omega⟩) (hreg ⟨j, by omega⟩)
    rw [h3] at hsp; exact hsp
  have hhead_rot_tw : ∀ d : D, T.head (T.rotV (T.twin d)) = G.oppRight d := fun d => by
    unfold DartTri.rotV DartTri.head PlaneTri.oppRight; rw [T.twin_invol]
  have hoppR_eq : ∀ d x : D, T.rotV x = d → G.oppRight d = T.head x := fun d x hx => by
    have hinv : x = T.rotVInv d := by rw [← hx, T.rotVInv_rotV]
    rw [hinv]; unfold DartTri.rotVInv DartTri.head PlaneTri.oppRight; rw [← T.vert_nextF]; rfl
  have hopp_a : G.oppRight (P[a]'(by omega)) = G.oppRight (P[a + 1]'(by omega)) := by
    rw [hoppR_eq _ _ (hrot2 a (by omega) ha2), hhead_rot_tw]
  have hopp_b : G.oppRight (P[b]'(by omega)) = G.oppRight (P[b + 1]'(by omega)) := by
    rw [hoppR_eq _ _ (hrot2 b (by omega) hb2), hhead_rot_tw]
  let q0 : D := T.nextF (T.twin (P[a]'(by omega)))
  let qLast : D := T.prevF (T.twin (P[b + 1]'(by omega)))
  let qMid : List D := List.ofFn (fun t : Fin (b - (a + 1)) =>
    T.nextF (T.rotV (T.twin (P[a + 1 + t.val]'(by omega)))))
  let Q : List D := q0 :: (qMid ++ [qLast])
  have hQlen : Q.length = b - a + 1 := by simp [Q, qMid]; omega
  have hQne : Q ≠ [] := List.cons_ne_nil _ _
  have hq0_v : T.vert q0 = T.vert (P[a]'(by omega)) := by
    dsimp only [q0]; rw [T.vert_nextF, T.twin_invol]
  have hq0_h : T.head q0 = G.oppRight (P[a + 1]'(by omega)) := by
    rw [← hopp_a]; dsimp only [q0]; unfold DartTri.head PlaneTri.oppRight; rw [← T.vert_nextF]; rfl
  have hqLast_v : T.vert qLast = G.oppRight (P[b]'(by omega)) := by
    rw [hopp_b]; rfl
  have hqLast_h : T.head qLast = T.head (P[b + 1]'(by omega)) := by
    dsimp only [qLast]; unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
  have hqMid_vh : ∀ t : Fin (b - (a + 1)),
      T.vert (qMid[t.val]'(by simp [qMid])) = G.oppRight (P[a + 1 + t.val]'(by omega)) ∧
      T.head (qMid[t.val]'(by simp [qMid])) = G.oppRight (P[a + 1 + t.val + 1]'(by omega)) := by
    intro t
    simp only [qMid, List.getElem_ofFn]
    set j := a + 1 + t.val
    have hr := hrot3 j (by omega) (hmid j (by omega) (by omega))
    constructor
    · rw [T.vert_nextF]; exact hhead_rot_tw _
    · rw [hoppR_eq _ _ hr]
      unfold DartTri.head DartTri.rotV; rw [T.twin_invol, ← T.vert_nextF]; rfl
  have hQpath : DartPath T Q := by
    refine ⟨hQne, fun ⟨k, hk⟩ => ?_⟩; dsimp only
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Q, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
      by_cases hm0 : qMid.length = 0
      · have hab1 : b = a + 1 := by simp [qMid] at hm0; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hm0, Nat.sub_zero, List.getElem_singleton]
        rw [hq0_h, hqLast_v]; congr 2; omega
      · rw [List.getElem_append_left (by omega)]
        have h0 := (hqMid_vh ⟨0, by simp [qMid] at hm0; omega⟩).1
        simpa only [add_zero] using hq0_h.trans h0.symm
    · have hk1 : k - 1 < qMid.length := by rw [hQlen] at hk; simp [qMid]; omega
      have hleft : Q[k]'(by omega) = qMid[k - 1]'hk1 := by
        have hsub : Q[k]'(by omega) = Q[(k - 1) + 1]'(by omega) := by congr 1; omega
        rw [hsub]; dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_left hk1]
      rw [hleft]
      by_cases hlast : k < qMid.length
      · have hright : Q[k + 1]'(by omega) = qMid[k]'hlast := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_left hlast]
        have h2 := (hqMid_vh ⟨k - 1, by simp [qMid] at hk1; exact hk1⟩).2
        have h1 := (hqMid_vh ⟨k, by simp [qMid] at hlast; exact hlast⟩).1
        dsimp only at h2 h1
        rw [hright, h2, h1]; congr 2; omega
      · have hright : Q[k + 1]'(by omega) = qLast := by
          dsimp only [Q]; rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
          have hz : k - qMid.length = 0 := by simp [qMid] at hk1 hlast; omega
          simp only [hz, List.getElem_singleton]
        have h2 := (hqMid_vh ⟨k - 1, by simp [qMid] at hk1; exact hk1⟩).2
        dsimp only at h2
        rw [hright, h2, hqLast_v]; congr 2; simp [qMid] at hk1 hlast; omega
  have hQs : dartPathStart T Q hQne = T.vert (P[a]'(by omega)) := hq0_v
  have hQe : dartPathEnd T Q hQne = T.head (P[b + 2 - 1]'(by omega)) := by
    unfold dartPathEnd
    have heq : Q.getLast hQne = qLast := by
      simp only [Q, ← List.cons_append, List.getLast_append_singleton]
    rw [heq]; exact hqLast_h
  have hsub := isShortestDartPath_sub hS (a := a) (b := b + 2) (by omega) (by omega)
  have hle := hsub.2.2.2 Q hQpath hQs hQe
  have hmlen : ((P.drop a).take (b + 2 - a)).length = b - a + 2 := by simp; omega
  omega

/-- **Discrete Straight Geodesic Theorem**: every shortest dart path `P` between distinct vertices
`u ≠ v` whose internal vertices all have `deg = 6` uses ONLY two adjacent lattice directions
`{k₀, k₀ + 1}` (in particular either `{dir₀, dir₀ + 1}` or `{dir₀ - 1, dir₀}`). -/
theorem shortest_reg_path_two_dirs {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) :
    (∀ i : Fin P.length, pathDirs G P hS.1 hreg dir₀ i = dir₀ ∨ pathDirs G P hS.1 hreg dir₀ i = dir₀ + 1) ∨
    (∀ i : Fin P.length, pathDirs G P hS.1 hreg dir₀ i = dir₀ - 1 ∨ pathDirs G P hS.1 hreg dir₀ i = dir₀) := by
  set d := pathDirs G P hS.1 hreg dir₀
  let idx (j : Fin (P.length - 1)) : Fin 6 :=
    regRotIdx G (P[j.val]'(by omega)) (P[j.val + 1]'(by omega)) (hS.1.2 j) (hreg j)
  have hd_succ : ∀ (r : ℕ) (hn : r + 1 < P.length),
      d ⟨r + 1, hn⟩ = d ⟨r, by omega⟩ + 3 + idx ⟨r, by omega⟩ :=
    fun r hn => pathDirs_succ G P hS.1 hreg dir₀ r hn
  -- Check whether there is ANY non-straight turn (`idx j ≠ 3`):
  by_cases hall3 : ∀ j : Fin (P.length - 1), idx j = 3
  · left; rintro ⟨n, hn⟩; induction n with
    | zero => left; rfl
    | succ r ih =>
      rw [hd_succ r hn, hall3 ⟨r, by omega⟩]; rcases ih (by omega) with h | h
      · left; rw [h]; fin_cases dir₀ <;> decide
      · right; rw [h]; fin_cases dir₀ <;> decide
  · -- Take the FIRST non-straight turn `j₀`:
    push Not at hall3
    let pred : ℕ → Prop := fun j => ∃ hj : j < P.length - 1, idx ⟨j, hj⟩ ≠ 3
    have hne : ∃ j, pred j := by rcases hall3 with ⟨⟨j, hj⟩, hne⟩; exact ⟨j, hj, hne⟩
    set j₀ := Nat.find hne
    obtain ⟨hj₀, hne₀⟩ := Nat.find_spec hne
    have hbefore : ∀ j < j₀, ∀ hj : j < P.length - 1, idx ⟨j, hj⟩ = 3 := by
      intro j hjlt hj; by_contra h; exact Nat.find_min hne hjlt ⟨hj, h⟩
    -- Non-straight turns alternate strictly between `4` and `2` (by `no_left_bend` and `no_right_bend`)!
    have hturn_idx : ∀ j : Fin (P.length - 1), idx j = 2 ∨ idx j = 3 ∨ idx j = 4 :=
      fun j => shortest_reg_turn_mem huv hS hreg j
    have hno_same : ∀ a b : ℕ, (hab : a < b) → (hb : b < P.length - 1) →
        (∀ j, (hj1 : a < j) → (hj2 : j < b) → idx ⟨j, by omega⟩ = 3) →
        idx ⟨a, by omega⟩ ≠ 3 → idx ⟨b, hb⟩ ≠ 3 →
        idx ⟨a, by omega⟩ ≠ idx ⟨b, hb⟩ := by
      intro a b hab hb hmid ha hb' heq
      rcases hturn_idx ⟨a, by omega⟩ with h2 | h3 | h4
      · exact shortest_reg_no_right_bend hS hreg hab (by omega) h2 (fun j h1 h2' => hmid j h1 h2') (heq.symm.trans h2)
      · exact ha h3
      · exact shortest_reg_no_left_bend hS hreg hab (by omega) h4 (fun j h1 h2' => hmid j h1 h2') (heq.symm.trans h4)
    have hfind_prev : ∀ r : ℕ, j₀ < r → (hrlt : r < P.length - 1) →
        ∃ a, ∃ (har : a < r), idx ⟨a, by omega⟩ ≠ 3 ∧ ∀ j, (h1 : a < j) → (h2 : j < r) → idx ⟨j, by omega⟩ = 3 := by
      intro r hjr hrlt
      have hex_prev : ∃ m : ℕ, m < r ∧ idx ⟨r - 1 - m, by omega⟩ ≠ 3 :=
        ⟨r - 1 - j₀, by omega, by
          have heq : (⟨r - 1 - (r - 1 - j₀), by omega⟩ : Fin (P.length - 1)) = ⟨j₀, hj₀⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq]; exact hne₀⟩
      set m₀ := Nat.find hex_prev
      obtain ⟨hm0_lt, hm0_ne⟩ := Nat.find_spec hex_prev
      refine ⟨r - 1 - m₀, by omega, hm0_ne, fun j h1 h2 => ?_⟩
      by_contra hne3
      have hlt' : r - 1 - j < m₀ := by omega
      exact Nat.find_min hex_prev hlt' ⟨by omega, by
        have heq : (⟨r - 1 - (r - 1 - j), by omega⟩ : Fin (P.length - 1)) = ⟨j, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [heq]; exact hne3⟩
    rcases hturn_idx ⟨j₀, hj₀⟩ with hfirst2 | hfirst3 | hfirst4
    · right
      have hinv : ∀ n : ℕ, (hn : n < P.length) →
          (d ⟨n, hn⟩ = dir₀ ∧ (∀ a, (ha : a < n) → idx ⟨a, by omega⟩ = 2 →
            ∃ b, ∃ (_ : a < b), ∃ (_ : b < n), idx ⟨b, by omega⟩ = 4)) ∨
          (d ⟨n, hn⟩ = dir₀ - 1 ∧ ∃ a, ∃ (_ : a < n), idx ⟨a, by omega⟩ = 2 ∧
            ∀ b, (h1 : a < b) → (h2 : b < n) → idx ⟨b, by omega⟩ = 3) := by
        intro n; induction n with
        | zero => intro _; left; exact ⟨rfl, fun a ha => by omega⟩
        | succ r ih =>
          intro hn
          have hturn := hturn_idx ⟨r, by omega⟩
          rcases ih (by omega) with ⟨hdr, hno2⟩ | ⟨hdr, a, har, ha2, hmid⟩
          · rcases hturn with hr2 | hr3 | hr4
            · right; refine ⟨?_, r, by omega, hr2, fun b h1 h2 => by omega⟩
              rw [hd_succ r hn, hdr, hr2]; fin_cases dir₀ <;> decide
            · left; refine ⟨?_, fun a ha ha2 => ?_⟩
              · rw [hd_succ r hn, hdr, hr3]; fin_cases dir₀ <;> decide
              · by_cases har' : a < r
                · obtain ⟨b, h1, h2, h3⟩ := hno2 a har' ha2; exact ⟨b, h1, by omega, h3⟩
                · have haeq : a = r := by omega
                  subst haeq; rw [hr3] at ha2; exact absurd ha2 (by decide)
            · exfalso
              by_cases hlt : r < j₀
              · exact absurd (hbefore r hlt (by omega)) (by rw [hr4]; decide)
              · by_cases heq : r = j₀
                · subst heq; rw [hfirst2] at hr4; exact absurd hr4 (by decide)
                · obtain ⟨a, har, ha_ne, hmid_ar⟩ := hfind_prev r (by omega) (by omega)
                  rcases hturn_idx ⟨a, by omega⟩ with ha2 | ha3 | ha4
                  · obtain ⟨b, h1, h2, h3⟩ := hno2 a har ha2
                    have := hmid_ar b h1 h2; rw [h3] at this; exact absurd this (by decide)
                  · exact ha_ne ha3
                  · exact hno_same a r har (by omega) hmid_ar ha_ne (by rw [hr4]; decide) (ha4.trans hr4.symm)
          · rcases hturn with hr2 | hr3 | hr4
            · exact absurd (ha2.trans hr2.symm)
                (hno_same a r har (by omega) hmid (by rw [ha2]; decide) (by rw [hr2]; decide))
            · right; refine ⟨?_, a, by omega, ha2, fun b h1 h2 => ?_⟩
              · rw [hd_succ r hn, hdr, hr3]; fin_cases dir₀ <;> decide
              · by_cases hbr : b < r
                · exact hmid b h1 hbr
                · have : b = r := by omega
                  subst this; exact hr3
            · left; refine ⟨?_, fun c hc hc2 => ?_⟩
              · rw [hd_succ r hn, hdr, hr4]; fin_cases dir₀ <;> decide
              · refine ⟨r, ?_, by omega, hr4⟩
                by_cases hcr : c < r
                · exact hcr
                · exfalso; have : c = r := by omega
                  subst this; rw [hr4] at hc2; exact absurd hc2 (by decide)
      rintro ⟨n, hn⟩; rcases hinv n hn with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inr h; exact Or.inl h
    · exact absurd hfirst3 hne₀
    · left
      have hinv : ∀ n : ℕ, (hn : n < P.length) →
          (d ⟨n, hn⟩ = dir₀ ∧ (∀ a, (ha : a < n) → idx ⟨a, by omega⟩ = 4 →
            ∃ b, ∃ (_ : a < b), ∃ (_ : b < n), idx ⟨b, by omega⟩ = 2)) ∨
          (d ⟨n, hn⟩ = dir₀ + 1 ∧ ∃ a, ∃ (_ : a < n), idx ⟨a, by omega⟩ = 4 ∧
            ∀ b, (h1 : a < b) → (h2 : b < n) → idx ⟨b, by omega⟩ = 3) := by
        intro n; induction n with
        | zero => intro _; left; exact ⟨rfl, fun a ha => by omega⟩
        | succ r ih =>
          intro hn
          have hturn := hturn_idx ⟨r, by omega⟩
          rcases ih (by omega) with ⟨hdr, hno4⟩ | ⟨hdr, a, har, ha4, hmid⟩
          · rcases hturn with hr2 | hr3 | hr4
            · exfalso
              by_cases hlt : r < j₀
              · exact absurd (hbefore r hlt (by omega)) (by rw [hr2]; decide)
              · by_cases heq : r = j₀
                · subst heq; rw [hfirst4] at hr2; exact absurd hr2 (by decide)
                · obtain ⟨a, har, ha_ne, hmid_ar⟩ := hfind_prev r (by omega) (by omega)
                  rcases hturn_idx ⟨a, by omega⟩ with ha2 | ha3 | ha4
                  · exact hno_same a r har (by omega) hmid_ar ha_ne (by rw [hr2]; decide) (ha2.trans hr2.symm)
                  · exact ha_ne ha3
                  · obtain ⟨b, h1, h2, h3⟩ := hno4 a har ha4
                    have := hmid_ar b h1 h2; rw [h3] at this; exact absurd this (by decide)
            · left; refine ⟨?_, fun a ha ha4 => ?_⟩
              · rw [hd_succ r hn, hdr, hr3]; fin_cases dir₀ <;> decide
              · by_cases har' : a < r
                · obtain ⟨b, h1, h2, h3⟩ := hno4 a har' ha4; exact ⟨b, h1, by omega, h3⟩
                · have haeq : a = r := by omega
                  subst haeq; rw [hr3] at ha4; exact absurd ha4 (by decide)
            · right; refine ⟨?_, r, by omega, hr4, fun b h1 h2 => by omega⟩
              rw [hd_succ r hn, hdr, hr4]; fin_cases dir₀ <;> decide
          · rcases hturn with hr2 | hr3 | hr4
            · left; refine ⟨?_, fun c hc hc4 => ?_⟩
              · rw [hd_succ r hn, hdr, hr2]; fin_cases dir₀ <;> decide
              · refine ⟨r, ?_, by omega, hr2⟩
                by_cases hcr : c < r
                · exact hcr
                · exfalso; have : c = r := by omega
                  subst this; rw [hr2] at hc4; exact absurd hc4 (by decide)
            · right; refine ⟨?_, a, by omega, ha4, fun b h1 h2 => ?_⟩
              · rw [hd_succ r hn, hdr, hr3]; fin_cases dir₀ <;> decide
              · by_cases hbr : b < r
                · exact hmid b h1 hbr
                · have : b = r := by omega
                  subst this; exact hr3
            · exact absurd (ha4.trans hr4.symm)
                (hno_same a r har (by omega) hmid (by rw [ha4]; decide) (by rw [hr4]; decide))
      rintro ⟨n, hn⟩; rcases hinv n hn with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h

/-- Norm-squared formula for any vector sum of `L` unit vectors in `{k₀, k₀ + 1}`! -/
lemma eNormSq_sum_two_adj_dirs {L : ℕ} (k₀ : Fin 6) (d : Fin L → Fin 6)
    (hd : ∀ i : Fin L, d i = k₀ ∨ d i = k₀ + 1) :
    ∃ a b : ℕ, a + b = L ∧
      (∑ i : Fin L, unitVec (d i)) = ((a : ℤ) • unitVec k₀) + ((b : ℤ) • unitVec (k₀ + 1)) ∧
      eNormSq (∑ i : Fin L, unitVec (d i)) = (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
  let S0 := (Finset.univ : Finset (Fin L)).filter (fun i => d i = k₀)
  let S1 := (Finset.univ : Finset (Fin L)).filter (fun i => d i ≠ k₀)
  have hsplit : S0.card + S1.card = L := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L))) (p := fun i => d i = k₀)
    simpa [S0, S1] using h
  have hsum : ∑ i : Fin L, unitVec (d i) = ((S0.card : ℤ) • unitVec k₀) + ((S1.card : ℤ) • unitVec (k₀ + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = k₀)]
    have h0 : ∑ i ∈ S0, unitVec (d i) = (S0.card : ℤ) • unitVec k₀ := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, natCast_zsmul]
    have h1 : ∑ i ∈ S1, unitVec (d i) = (S1.card : ℤ) • unitVec (k₀ + 1) := by
      rw [Finset.sum_congr rfl fun i hi => by
        rcases hd i with h | h
        · exact absurd h (Finset.mem_filter.mp hi).2
        · rw [h], Finset.sum_const, natCast_zsmul]
    exact congrArg₂ (· + ·) h0 h1
  refine ⟨S0.card, S1.card, hsplit, hsum, ?_⟩
  rw [hsum]
  fin_cases k₀ <;> simp [unitVec, rotEis, eNormSq] <;> ring

/-- Exact quantitative consequences of `shortest_reg_path_two_dirs` on `eNormSq Δ`! -/
theorem shortest_reg_path_eNormSq {G : PlaneTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath G.T u v P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (dir₀ : Fin 6) :
    let Δ := ∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg dir₀ i)
    (eNormSq Δ = 1 ↔ P.length = 1) ∧
    (P.length = 2 → eNormSq Δ = 3 ∨ eNormSq Δ = 4) ∧
    (2 ≤ P.length → 3 ≤ eNormSq Δ) ∧
    (3 ≤ P.length → 7 ≤ eNormSq Δ) ∧
    (eNormSq Δ ≤ 4 → P.length ≤ 2) := by
  dsimp only
  set Δ := ∑ i : Fin P.length, unitVec (pathDirs G P hS.1 hreg dir₀ i)
  have hLpos : 1 ≤ P.length := List.length_pos_of_ne_nil hS.1.1
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 6, ∀ i : Fin P.length,
      pathDirs G P hS.1 hreg dir₀ i = k₀ ∨ pathDirs G P hS.1 hreg dir₀ i = k₀ + 1 := by
    rcases shortest_reg_path_two_dirs huv hS hreg dir₀ with h | h
    · exact ⟨dir₀, h⟩
    · refine ⟨dir₀ - 1, fun i => ?_⟩
      rcases h i with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by rw [h2]; fin_cases dir₀ <;> decide)
  obtain ⟨a, b, hab, _, hnorm⟩ := eNormSq_sum_two_adj_dirs k₀ (pathDirs G P hS.1 hreg dir₀) hk₀
  have h1 : eNormSq Δ = 1 ↔ P.length = 1 := by
    rw [hnorm]; constructor
    · intro heq; nlinarith
    · intro hL1; have : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have h2 : P.length = 2 → eNormSq Δ = 3 ∨ eNormSq Δ = 4 := by
    intro hL2; rw [hnorm]
    have : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hge2 : 2 ≤ P.length → 3 ≤ eNormSq Δ := by
    intro hL2; rw [hnorm]
    have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    have hsum : (2 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast (show 2 ≤ a + b by omega)
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  have hge3 : 3 ≤ P.length → 7 ≤ eNormSq Δ := by
    intro hL3; rw [hnorm]
    have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    have hsum : (3 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast (show 3 ≤ a + b by omega)
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  have hle4 : eNormSq Δ ≤ 4 → P.length ≤ 2 := by
    intro h4; by_contra hgt; have := hge3 (by omega); omega
  exact ⟨h1, h2, hge2, hge3, hle4⟩

end ShortestRegPath

/-! ### Part 2: Single-tree flat development and contour shoelace identity (`= -2`) -/

section SingleTreeContour

variable {D V : Type*}

/-- **Single-Tree Flat Development & Contour Shoelace Identity**:
given any finite strictly-interior acyclic `twin`-closed cut `Cut` covering all exceptional
vertices of `G : HomotopyDiskPlane D V`, `DiskD \ Cut` develops flatly with `frame : D → DevFrame`
agreeing with `bdryFrame` on `∂DiskD`, and `∑ d ∈ Cut, dartShoelace (frame d) = -2`. -/
theorem single_tree_contour_area (G : HomotopyDiskPlane D V)
    (F₀ Cut : Finset D) (V_T : Finset V)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hCut_V : ∀ d ∈ Cut, G.T.vert d ∈ V_T)
    (hCut_sub_F0 : Cut ⊆ F₀)
    (hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (G.T.head d) = α (G.T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c)
    (hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T)
    (hVT_ne : ∀ v ∈ V_T, ∃ d ∈ F₀, G.T.vert d = v)
    (hforest : IsForestDarts G.T Cut) :
    ∃ (R : ℕ) (DiskD : Finset D) (bdryFrame frame : D → DevFrame),
      2 ≤ R ∧ F₀ ⊆ DiskD ∧ (∀ d ∈ DiskD, G.T.nextF d ∈ DiskD) ∧
      DiskD.card = 3 * (R ^ 2 - 2) ∧
      (∀ d ∈ DiskD, frame (G.T.nextF d) = stepNextF (frame d)) ∧
      (∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut → frame (G.T.twin d) = stepTwin (frame d)) ∧
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → frame d = bdryFrame d) ∧
      (∑ d ∈ Cut, dartShoelace (frame d) = -2) := by
  obtain ⟨R, DiskD, bdryFrame, d_bd, hR2, hF0sub, hD_nf, hsupp, hF0int, hcard, hH1, hD_conn,
    _, hd_bd, hbdry_cyc, hbdry_conn, hbdry_deg6, hint_full, hbdry_sum, hbdry_vec0, hcollar⟩ :=
    G.large_disk_h1 F₀
  set T := G.T
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  set Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
  set C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
  set C := C_all \ Cut
  have hC_sub : C ⊆ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
  have hC_tw : ∀ d ∈ C, T.twin d ∈ C := by
    intro d hd; have ⟨hdC, hdCut⟩ := Finset.mem_sdiff.mp hd
    have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩,
      fun h => hdCut (by have := hCut_tw _ h; rwa [T.twin_invol] at this)⟩
  have hC_int : ∀ d ∈ C, T.twin d ∈ DiskD := fun d hd => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
  have hVT_int : ∀ v ∈ V_T, ∀ d : D, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro v hv d hd; obtain ⟨e, heF0, hev⟩ := hVT_ne v hv
    exact hF0int e heF0 d (Or.inl (hd.trans hev.symm))
  have hVT_disj_bd : Disjoint V_T V_bd := Finset.disjoint_left.mpr fun v hv hvbd => by
    rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
    exact (Finset.mem_filter.mp hxB).2 (hVT_int _ hv x rfl).2
  have hCcolC : C_col ⊆ C := by
    intro d hd; have ⟨hdC, hdV⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hdC, fun hdCut => ?_⟩
    rcases hdV with h | h
    · exact Finset.disjoint_left.mp hVT_disj_bd (hCut_V d hdCut) h
    · exact Finset.disjoint_left.mp hVT_disj_bd (hCut_V (T.twin d) (hCut_tw d hdCut)) h
  have hd_bd_D : d_bd ∈ DiskD := (Finset.mem_filter.mp hd_bd).1
  have hColS : Collar ⊆ DiskD := Finset.filter_subset _ _
  have hD_reach : ∀ d ∈ DiskD, DualReach T DiskD C d_bd d :=
    dual_connected_of_forest_cut G.toPlaneTri DiskD Cut hD_nf hCut_tw hD_conn hforest d_bd hd_bd_D
      (fun d hd htw => by
        obtain ⟨w, hv, he, _⟩ := hcollar d (Finset.mem_filter.mpr ⟨hd, htw⟩)
        have hmono : ∀ (x : D) (wl : List DartStep),
            DualWalkValid T Collar C_col x wl → DualWalkValid T DiskD C x wl := by
          intro x wl; induction wl generalizing x with
          | nil => exact fun h => hColS h
          | cons s ss ih =>
            intro h; cases s with
            | nextF => exact ⟨hColS h.1, ih _ h.2⟩
            | prevF => exact ⟨hColS h.1, ih _ h.2⟩
            | twin  => exact ⟨hCcolC h.1, ih _ h.2⟩
        exact ⟨w, hmono d_bd w hv, he⟩)
  have hint_full_dir : ∀ v ∈ C_all.image T.head,
      (∀ d ∈ DiskD, T.twin d ∉ DiskD → T.vert d ≠ v ∧ T.head d ≠ v) →
      ∀ d : D, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD := by
    intro v hv hnot
    refine hint_full v hv fun hvbd => ?_
    rcases Finset.mem_image.mp hvbd with ⟨x, hxB, rfl⟩
    exact (hnot x (Finset.mem_filter.mp hxB).1 (Finset.mem_filter.mp hxB).2).1 rfl
  have hVT_sub_int : V_T ⊆ C_all.image T.head := by
    intro v hv; obtain ⟨d, hdF, hdv⟩ := hVT_ne v hv
    have ⟨h1, h2⟩ := hVT_int v hv d hdv
    exact Finset.mem_image.mpr ⟨T.twin d, Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩,
      by unfold DartTri.head; rw [T.twin_invol]; exact hdv⟩
  have hVT_bal : ∑ v ∈ V_T, G.defc v = 0 := by
    have h1 : ∑ v ∈ V_T, G.defc v = ∑ v ∈ V_T ∪ G.suppV, G.defc v := by
      refine Finset.sum_subset Finset.subset_union_left fun v _ hnv => ?_
      have h6 : G.deg v = 6 := by by_contra hne; exact hnv (hVT_exc v hne)
      simp [PlaneTri.defc, h6]
    have h2 : ∑ v ∈ G.suppV, G.defc v = ∑ v ∈ V_T ∪ G.suppV, G.defc v := by
      refine Finset.sum_subset Finset.subset_union_right fun v _ hnv => G.defc_eq_zero_of_notMem hnv
    rw [h1, ← h2]; exact G.sum_defc_zero
  obtain ⟨dir, hdir0, hdir_nf_r, hdir_tw_r⟩ := build_dir_of_primal_H1 G.toPlaneTri DiskD DiskD C
    hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
    (fun α hα => by
      obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
      exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
    (fun d hd htw => hbdry_deg6 d (Finset.mem_filter.mpr ⟨hd, htw⟩))
    hint_full_dir
    (fun α _ hα_out => by
      obtain ⟨c, hc⟩ := hVT_conn α (fun d hd => hα_out d (hF0sub (hCut_sub_F0 hd))
        (fun hC => (Finset.mem_sdiff.mp hC).2 hd))
      rw [← Finset.sum_subset hVT_sub_int]
      · rw [Finset.sum_congr rfl (fun v hv => by rw [hc v hv]), ← Finset.smul_sum, ← Int.cast_sum, hVT_bal]; simp
      · intro v _ hnot
        have h6 : G.deg v = 6 := by by_contra hne; exact hnot (hVT_exc v hne)
        simp [PlaneTri.defc, h6])
    d_bd hd_bd_D (bdryFrame d_bd).2
  have hdir_nf : ∀ d ∈ DiskD, dir (T.nextF d) = dir d + 2 := fun d hd => hdir_nf_r d (hD_reach d hd) hd
  have hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3 := fun d hd => hdir_tw_r d (hD_reach d (hC_sub hd)) hd
  have hdir_bdry : ∀ d ∈ B, dir d = (bdryFrame d).2 := by
    intro d hd
    obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
    have hmono : ∀ (x : D) (wl : List DartStep),
        DualWalkValid T Collar C_col x wl → DualWalkValid T DiskD C x wl := by
      intro x wl; induction wl generalizing x with
      | nil => exact fun h => hColS h
      | cons s ss ih =>
        intro h; cases s with
        | nextF => exact ⟨hColS h.1, ih _ h.2⟩
        | prevF => exact ⟨hColS h.1, ih _ h.2⟩
        | twin  => exact ⟨hCcolC h.1, ih _ h.2⟩
    have hindep : ∀ (p1 p2 : Eis) (k : Fin 6) (wl : List DartStep),
        (walkDevFrame (p1, k) wl).2 = (walkDevFrame (p2, k) wl).2 := by
      intro p1 p2 k wl; induction wl generalizing p1 p2 k with
      | nil => rfl
      | cons s' ss' ih' => cases s' <;> simp only [walkDevFrame, stepNextF, stepTwin] <;> exact ih' _ _ _
    have hdir_walk : ∀ (x : D) (wl : List DartStep),
        DualWalkValid T DiskD C x wl → dir (walkDart T x wl) = (walkDevFrame ((0, 0), dir x) wl).2 := by
      intro x wl; induction wl generalizing x with
      | nil => exact fun _ => rfl
      | cons s ss ih =>
        intro h; cases s with
        | nextF =>
          simp only [walkDart, stepDart, walkDevFrame, stepNextF]
          rw [ih _ h.2, hdir_nf x h.1]; exact hindep _ _ _ ss
        | prevF =>
          simp only [walkDart, stepDart, walkDevFrame, stepNextF]
          rw [ih _ h.2]
          have hpf : dir (T.prevF x) = dir x + 2 + 2 := by unfold DartTri.prevF; rw [hdir_nf _ (hD_nf x h.1), hdir_nf x h.1]
          rw [hpf]; exact hindep _ _ _ ss
        | twin =>
          simp only [walkDart, stepDart, walkDevFrame, stepTwin]
          rw [ih _ h.2, hdir_tw x h.1]; exact hindep _ _ _ ss
    have h1 := hdir_walk d_bd w (hmono d_bd w hv)
    rw [he, hdir0] at h1
    rw [h1, hindep (0, 0) (bdryFrame d_bd).1 (bdryFrame d_bd).2 w, hfr]
  obtain ⟨pos, hpos0, hpos_nf_r, hpos_tw_r⟩ := build_pos_of_primal_H1 G.toPlaneTri DiskD DiskD C dir
    hD_nf Finset.Subset.rfl hD_nf hC_sub hC_tw hC_int hH1
    (fun α hα => by
      obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => hα d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
      exact ⟨c₀, fun d hd htw => hc₀ d (Finset.mem_filter.mpr ⟨hd, htw⟩)⟩)
    (fun d hd htw => hbdry_cyc d (Finset.mem_filter.mpr ⟨hd, htw⟩))
    (fun d hd htw hhead => hCcolC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, Or.inr hhead⟩))
    hdir_nf (fun d hd _ => hd) hdir_tw
    (by rw [Finset.sum_congr rfl fun d hd => by rw [hdir_bdry d hd]]; exact hbdry_vec0)
    hint_full
    (fun α _ hα_out => by
      obtain ⟨c, hc⟩ := hVT_conn α (fun d hd => hα_out d (hF0sub (hCut_sub_F0 hd))
        (fun hC => (Finset.mem_sdiff.mp hC).2 hd))
      exact ⟨c, fun v hv hnv ⟨d, hdD, htwD, hhd, hdnotC⟩ => by
        have hdCut : d ∈ Cut := by
          by_contra hnot; exact hdnotC (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hdD, htwD⟩, hnot⟩)
        exact hc v (hhd ▸ hCut_V (T.twin d) (hCut_tw d hdCut))⟩)
    d_bd hd_bd_D (bdryFrame d_bd).1
  let frame : D → DevFrame := fun d => (pos d, dir d)
  have hfr_nf : ∀ d ∈ DiskD, frame (T.nextF d) = stepNextF (frame d) := fun d hd =>
    Prod.ext (hpos_nf_r d (hD_reach d hd) hd) (hdir_nf d hd)
  have hfr_tw : ∀ d ∈ C, frame (T.twin d) = stepTwin (frame d) := fun d hd =>
    Prod.ext (hpos_tw_r d (hD_reach d (hC_sub hd)) hd) (hdir_tw d hd)
  have hfr_bdry : ∀ d ∈ B, frame d = bdryFrame d := by
    intro d hd
    obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
    have hmono : ∀ (x : D) (wl : List DartStep),
        DualWalkValid T Collar C_col x wl → DualWalkValid T DiskD C x wl := by
      intro x wl; induction wl generalizing x with
      | nil => exact fun h => hColS h
      | cons s ss ih =>
        intro h; cases s with
        | nextF => exact ⟨hColS h.1, ih _ h.2⟩
        | prevF => exact ⟨hColS h.1, ih _ h.2⟩
        | twin  => exact ⟨hCcolC h.1, ih _ h.2⟩
    have h1 := frame_walkDart_eq hD_nf hfr_nf hfr_tw (hmono d_bd w hv)
    have h0 : frame d_bd = bdryFrame d_bd := Prod.ext hpos0 hdir0
    rw [he, h0, hfr] at h1; exact h1
  have hCut_sub_C : Cut ⊆ C_all := fun d hd =>
    Finset.mem_filter.mpr (hVT_int _ (hCut_V d hd) d rfl)
  -- Inline Discrete Green's theorem with cut `C`:
  have hgreen : 3 * ∑ d ∈ DiskD.filter (fun d => d ∉ C), dartShoelace (frame d) = (DiskD.card : ℤ) := by
    have hsum1 : ∑ d ∈ DiskD, dartShoelace (frame (T.nextF d)) = ∑ d ∈ DiskD, dartShoelace (frame d) :=
      Finset.sum_nbij T.nextF hD_nf
        (fun a _ b _ h => by have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this)
        (fun b hb => ⟨T.prevF b, by unfold DartTri.prevF; exact hD_nf _ (hD_nf b hb), T.nextF_prevF b⟩) (fun _ _ => rfl)
    have hsum2 : ∑ d ∈ DiskD, dartShoelace (frame (T.prevF d)) = ∑ d ∈ DiskD, dartShoelace (frame d) :=
      Finset.sum_nbij T.prevF (fun d hd => by unfold DartTri.prevF; exact hD_nf _ (hD_nf d hd))
        (fun a _ b _ h => by have := congrArg T.nextF h; rwa [T.nextF_prevF, T.nextF_prevF] at this)
        (fun b hb => ⟨T.nextF b, hD_nf b hb, T.prevF_nextF b⟩) (fun _ _ => rfl)
    have htot : 3 * ∑ d ∈ DiskD, dartShoelace (frame d) = (DiskD.card : ℤ) := by
      have h3 : 3 * ∑ d ∈ DiskD, dartShoelace (frame d) =
          ∑ d ∈ DiskD, (dartShoelace (frame d) + dartShoelace (frame (T.nextF d)) + dartShoelace (frame (T.prevF d))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2]; ring
      rw [h3]
      have h1 : ∑ d ∈ DiskD, (dartShoelace (frame d) + dartShoelace (frame (T.nextF d)) + dartShoelace (frame (T.prevF d))) =
          ∑ _d ∈ DiskD, (1 : ℤ) :=
        Finset.sum_congr rfl fun d hd => by
          unfold DartTri.prevF; rw [hfr_nf _ (hD_nf d hd), hfr_nf d hd]; exact dartShoelace_face (frame d)
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hC0 : ∑ d ∈ C, dartShoelace (frame d) = 0 := by
      have hneg : ∑ d ∈ C, dartShoelace (frame d) = ∑ d ∈ C, (-dartShoelace (frame d)) := by
        calc ∑ d ∈ C, dartShoelace (frame d) = ∑ d ∈ C, dartShoelace (frame (T.twin d)) :=
              Finset.sum_nbij T.twin hC_tw
                (fun a _ b _ h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
                (fun b hb => ⟨T.twin b, hC_tw b hb, T.twin_invol b⟩) (fun a _ => by rw [T.twin_invol])
          _ = ∑ d ∈ C, (-dartShoelace (frame d)) :=
              Finset.sum_congr rfl fun d hd => by rw [hfr_tw d hd, dartShoelace_twin]
      rw [Finset.sum_neg_distrib] at hneg; omega
    have hpart := Finset.sum_filter_add_sum_filter_not DiskD (fun d => d ∈ C) (fun d => dartShoelace (frame d))
    have hfiltC : DiskD.filter (fun d => d ∈ C) = C := by
      ext d; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hC_sub h
    rw [hfiltC, hC0, zero_add] at hpart
    rw [hpart, htot]
  have hdiff : DiskD.filter (fun d => d ∉ C) = B ∪ Cut := by
    ext d; simp only [Finset.mem_filter, Finset.mem_union, B, C, C_all, Finset.mem_sdiff]
    constructor
    · rintro ⟨hdD, hnotC⟩
      by_cases htw : T.twin d ∈ DiskD
      · right; by_contra hnc; exact hnotC ⟨⟨hdD, htw⟩, hnc⟩
      · left; exact ⟨hdD, htw⟩
    · rintro (⟨hdD, hntw⟩ | hdCut)
      · exact ⟨hdD, fun h => hntw h.1.2⟩
      · exact ⟨(Finset.mem_filter.mp (hCut_sub_C hdCut)).1, fun h => h.2 hdCut⟩
  have hdisj_BC : Disjoint B Cut := by
    rw [Finset.disjoint_left]; intro d hB hdCut
    exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp (hCut_sub_C hdCut)).2
  rw [hdiff, Finset.sum_union hdisj_BC, Finset.sum_congr rfl (fun d hd => by rw [hfr_bdry d hd]), hbdry_sum, hcard] at hgreen
  have hRsq : 2 ≤ R ^ 2 := by nlinarith
  have hcast : ((3 * (R ^ 2 - 2) : ℕ) : ℤ) = 3 * ((R : ℤ) ^ 2 - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub hRsq]; push_cast; rfl
  rw [hcast] at hgreen
  refine ⟨R, DiskD, bdryFrame, frame, hR2, hF0sub, hD_nf, hcard, hfr_nf, ?_, ?_, by omega⟩
  · intro d hd htw hnc; exact hfr_tw d (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd, htw⟩, hnc⟩)
  · intro d hd hntw; exact hfr_bdry d (Finset.mem_filter.mpr ⟨hd, hntw⟩)

end SingleTreeContour

/-! ### Part 3: Combinatorial exterior lattice bijection via multiplicity counting -/

section ExteriorLatticeBij

variable {D V : Type*}

/-- Standard Eisenstein lattice dart triangulation on `DevFrame`. -/
def latDartTri : DartTri DevFrame Eis where
  twin := stepTwin
  nextF := stepNextF
  vert := fun fr => fr.1
  twin_invol := stepTwin_invol
  nextF_cube := stepNextF_cube
  twin_ne := fun ⟨_, d⟩ h => by
    have := congrArg Prod.snd h; unfold stepTwin at this; dsimp only at this; fin_cases d <;> simp at this
  nextF_ne := fun ⟨_, d⟩ h => by
    have := congrArg Prod.snd h; unfold stepNextF at this; dsimp only at this; fin_cases d <;> simp at this
  vert_nextF := fun ⟨_, _⟩ => rfl

/-- **Combinatorial Exterior Lattice Bijection**:
if `S_ext` is a finite `nextF`-closed dart complex with flat development `frame : D → DevFrame`
mapping `∂S_ext` bijectively onto `∂Target`, where `Target` is dual-connected with one boundary
dart `fr_ext ∈ ∂Target` whose exterior side `stepTwin fr_ext` is outside `frame(S_ext)` (or
dual-connected outside `Target` to some dart outside `frame(S_ext)`), and every `fr ∉ Target`
is dual-connected outside `Target` to either a dart outside `frame(S_ext)` or `stepTwin fr₀`
(`fr₀ ∈ ∂Target`), then `frame` is a **BIJECTION** from `S_ext` onto `Target`! -/
theorem exterior_lattice_bij_of_contour (T : DartTri D V) (S_ext : Finset D)
    (hS_nf : ∀ d ∈ S_ext, T.nextF d ∈ S_ext)
    (frame : D → DevFrame)
    (hfr_nf : ∀ d ∈ S_ext, frame (T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ S_ext, T.twin d ∈ S_ext → frame (T.twin d) = stepTwin (frame d))
    (Target : Finset DevFrame)
    (hbdry_bij : Set.BijOn frame (S_ext.filter (fun d => T.twin d ∉ S_ext))
      (Target.filter (fun fr => stepTwin fr ∉ Target)))
    (fr_ext : DevFrame)
    (hfr_ext_B : fr_ext ∈ Target.filter (fun x => stepTwin x ∉ Target))
    (hfr_ext_out : ∃ (S_w : Finset DevFrame) (fr_far : DevFrame),
      fr_far ∉ S_ext.image frame ∧
      DualReach latDartTri S_w (S_w.filter (fun x => x ∉ Target ∧ stepTwin x ∉ Target)) (stepTwin fr_ext) fr_far)
    (hT_conn : ∀ fr ∈ Target, DualReach latDartTri Target (Target.filter (fun x => stepTwin x ∈ Target)) fr_ext fr)
    (hout_reach : ∀ fr ∈ S_ext.image frame, fr ∉ Target →
      (∃ (S_w : Finset DevFrame) (fr_far : DevFrame), fr_far ∉ S_ext.image frame ∧
        DualReach latDartTri S_w (S_w.filter (fun x => x ∉ Target ∧ stepTwin x ∉ Target)) fr fr_far) ∨
      (∃ (S_w : Finset DevFrame) (fr₀ : DevFrame), fr₀ ∈ Target.filter (fun x => stepTwin x ∉ Target) ∧
        DualReach latDartTri S_w (S_w.filter (fun x => x ∉ Target ∧ stepTwin x ∉ Target)) fr (stepTwin fr₀))) :
    Set.BijOn frame S_ext Target := by
  let μ (fr : DevFrame) : ℕ := (S_ext.filter (fun d => frame d = fr)).card
  set B_S := S_ext.filter (fun d => T.twin d ∉ S_ext)
  set B_T := Target.filter (fun fr => stepTwin fr ∉ Target)
  have hμ_nf : ∀ fr : DevFrame, μ (stepNextF fr) = μ fr := fun fr => by
    symm; refine Finset.card_bij (fun d _ => T.nextF d) ?_ ?_ ?_
    · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdS, hfr⟩
      exact Finset.mem_filter.mpr ⟨hS_nf d hdS, by rw [hfr_nf d hdS, hfr]⟩
    · intro a _ b _ h; have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this
    · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdS, hfr⟩
      have hpf : T.prevF d ∈ S_ext := by unfold DartTri.prevF; exact hS_nf _ (hS_nf d hdS)
      refine ⟨T.prevF d, Finset.mem_filter.mpr ⟨hpf, ?_⟩, T.nextF_prevF d⟩
      have h1 := hfr_nf (T.prevF d) hpf; rw [T.nextF_prevF, hfr] at h1
      have h2 := congrArg (fun x => stepNextF (stepNextF x)) h1.symm
      rwa [stepNextF_cube, stepNextF_cube] at h2
  have hμ_jump : ∀ fr : DevFrame,
      (μ fr : ℤ) - (if fr ∈ B_T then 1 else 0) = (μ (stepTwin fr) : ℤ) - (if stepTwin fr ∈ B_T then 1 else 0) := by
    intro fr
    have hsplit : ∀ x : DevFrame,
        μ x = ((S_ext.filter (fun d => frame d = x)).filter (fun d => T.twin d ∈ S_ext)).card +
              (B_S.filter (fun d => frame d = x)).card := fun x => by
      have h := Finset.card_filter_add_card_filter_not (s := S_ext.filter (fun d => frame d = x)) (p := fun d => T.twin d ∈ S_ext)
      change (S_ext.filter (fun d => frame d = x)).card = _
      rw [← h]; congr 2; ext d; simp [B_S]; tauto
    have hbd_card : ∀ x : DevFrame, (B_S.filter (fun d => frame d = x)).card = if x ∈ B_T then 1 else 0 := fun x => by
      by_cases hx : x ∈ B_T
      · simp only [hx, ↓reduceIte]
        obtain ⟨d₀, hd₀_B, hd₀_fr⟩ := hbdry_bij.2.2 hx
        have hset : B_S.filter (fun d => frame d = x) = {d₀} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hdB, hfr⟩ => hbdry_bij.2.1 hdB hd₀_B (hfr.trans hd₀_fr.symm), fun h => h ▸ ⟨hd₀_B, hd₀_fr⟩⟩
        rw [hset, Finset.card_singleton]
      · simp only [hx, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdB, hfr⟩
        exact hx (hfr ▸ hbdry_bij.1 hdB)
    have hint_eq : ((S_ext.filter (fun d => frame d = fr)).filter (fun d => T.twin d ∈ S_ext)).card =
        ((S_ext.filter (fun d => frame d = stepTwin fr)).filter (fun d => T.twin d ∈ S_ext)).card := by
      refine Finset.card_bij (fun d _ => T.twin d) ?_ ?_ ?_
      · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hd1, htwS⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, hfr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwS, by rw [hfr_tw d hdS htwS, hfr]⟩, by rw [T.twin_invol]; exact hdS⟩
      · intro a _ b _ h; have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this
      · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hd1, htwS⟩
        rcases Finset.mem_filter.mp hd1 with ⟨hdS, hfr⟩
        refine ⟨T.twin d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htwS, ?_⟩, by rw [T.twin_invol]; exact hdS⟩, T.twin_invol d⟩
        have h1 := hfr_tw (T.twin d) htwS (by rw [T.twin_invol]; exact hdS)
        rw [T.twin_invol, hfr] at h1
        have h2 := congrArg stepTwin h1; rw [stepTwin_invol, stepTwin_invol] at h2; exact h2.symm
    have h1 := hsplit fr; have h2 := hsplit (stepTwin fr)
    rw [hbd_card fr] at h1; rw [hbd_card (stepTwin fr)] at h2
    split_ifs at h1 h2 ⊢ <;> omega
  have hμ_walk : ∀ {S_w C_w : Finset DevFrame},
      (∀ x ∈ C_w, x ∉ B_T ∧ stepTwin x ∉ B_T) →
      ∀ {x y : DevFrame}, DualReach latDartTri S_w C_w x y → μ y = μ x := by
    intro S_w C_w hC x y ⟨w, hv, hw⟩
    subst hw
    induction w generalizing x with
    | nil => rfl
    | cons st ss ih =>
      cases st with
      | nextF => exact (ih hv.2).trans (hμ_nf x)
      | prevF => exact (ih hv.2).trans ((hμ_nf _).trans (hμ_nf x))
      | twin =>
        have hnot := hC x hv.1
        have hj := hμ_jump x; simp only [hnot.1, hnot.2, ↓reduceIte] at hj
        exact (ih hv.2).trans (by change μ (stepTwin x) = μ x; omega)
  have hμ_zero_of_notMem : ∀ fr : DevFrame, fr ∉ S_ext.image frame → μ fr = 0 := fun fr h => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdS, hfr⟩
    exact h (Finset.mem_image.mpr ⟨d, hdS, hfr⟩)
  -- Step 1: `μ (stepTwin fr_ext) = 0`, hence `μ fr_ext = 1`!
  have hμ_ext_tw : μ (stepTwin fr_ext) = 0 := by
    obtain ⟨S_w, fr_far, hfar, hreach⟩ := hfr_ext_out
    have hC : ∀ x ∈ S_w.filter (fun x => x ∉ Target ∧ stepTwin x ∉ Target), x ∉ B_T ∧ stepTwin x ∉ B_T := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      exact ⟨fun hm => h1 (Finset.mem_filter.mp hm).1, fun hm => h2 (Finset.mem_filter.mp hm).1⟩
    have := hμ_walk hC hreach
    rw [hμ_zero_of_notMem fr_far hfar] at this; exact this.symm
  have hμ_ext : μ fr_ext = 1 := by
    have hj := hμ_jump fr_ext
    have hntw : stepTwin fr_ext ∉ B_T := fun hm => (Finset.mem_filter.mp hfr_ext_B).2 (Finset.mem_filter.mp hm).1
    simp only [hfr_ext_B, hntw, ↓reduceIte, hμ_ext_tw] at hj; omega
  -- Step 2: `μ fr = 1` for EVERY `fr ∈ Target`!
  have hμ_T : ∀ fr ∈ Target, μ fr = 1 := fun fr hfr => by
    have hC : ∀ x ∈ Target.filter (fun x => stepTwin x ∈ Target), x ∉ B_T ∧ stepTwin x ∉ B_T := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxT, htwT⟩
      exact ⟨fun hm => (Finset.mem_filter.mp hm).2 htwT, fun hm => (Finset.mem_filter.mp hm).2 (by rwa [stepTwin_invol])⟩
    exact (hμ_walk hC (hT_conn fr hfr)).trans hμ_ext
  -- Step 3: `μ (stepTwin fr₀) = 0` for EVERY `fr₀ ∈ B_T`!
  have hμ_tw_BT : ∀ fr₀ ∈ B_T, μ (stepTwin fr₀) = 0 := fun fr₀ h0 => by
    have hj := hμ_jump fr₀
    have hntw : stepTwin fr₀ ∉ B_T := fun hm => (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp hm).1
    simp only [h0, hntw, ↓reduceIte, hμ_T fr₀ (Finset.mem_filter.mp h0).1] at hj; omega
  -- Step 4: `frame` maps `S_ext` into `Target` (otherwise `μ fr = 0`, impossible for `fr ∈ frame(S_ext)`!):
  have hmaps : Set.MapsTo frame S_ext Target := by
    intro d hdS
    by_contra hnt
    have hpos : 0 < μ (frame d) := Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hdS, rfl⟩⟩
    have hzero : μ (frame d) = 0 := by
      have hC : ∀ (S_w : Finset DevFrame), ∀ x ∈ S_w.filter (fun x => x ∉ Target ∧ stepTwin x ∉ Target), x ∉ B_T ∧ stepTwin x ∉ B_T := by
        intro S_w x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        exact ⟨fun hm => h1 (Finset.mem_filter.mp hm).1, fun hm => h2 (Finset.mem_filter.mp hm).1⟩
      rcases hout_reach (frame d) (Finset.mem_image_of_mem frame hdS) hnt with ⟨S_w, fr_far, hfar, hr⟩ | ⟨S_w, fr₀, h0, hr⟩
      · have := hμ_walk (hC S_w) hr; rw [hμ_zero_of_notMem fr_far hfar] at this; exact this.symm
      · have := hμ_walk (hC S_w) hr; rw [hμ_tw_BT fr₀ h0] at this; exact this.symm
    omega
  -- Step 5: Injectivity and surjectivity from `μ fr = 1` on `Target`!
  refine ⟨hmaps, ?_, ?_⟩
  · intro d1 h1 d2 h2 heq
    have hcard1 : μ (frame d1) = 1 := hμ_T (frame d1) (hmaps h1)
    exact Finset.card_le_one.mp (le_of_eq hcard1) d1 (Finset.mem_filter.mpr ⟨h1, rfl⟩) d2 (Finset.mem_filter.mpr ⟨h2, heq.symm⟩)
  · intro fr hfr
    obtain ⟨d, hd⟩ := (Finset.card_pos (s := S_ext.filter (fun d => frame d = fr))).mp (by change 0 < μ fr; rw [hμ_T fr hfr]; omega)
    rcases Finset.mem_filter.mp hd with ⟨hdS, hfeq⟩
    exact ⟨d, hdS, hfeq⟩

end ExteriorLatticeBij

end Conjectures.ArxivProblems.TriangularMinusOneAux
