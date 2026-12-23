import Conjectures.ArxivProblems.TriangularMinusOne.StarContourThree

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.1 (`ExcessTwoBase`):
- Shortest dart paths (`exists_shortest_path_of_homotopy`, `isShortestDartPath_simple`,
  `dartPathRev`, `shortest_path_to_finset`, `path_split_disp_eq`).
- Exact angle-gap lower bound `two_shortest_arms_eNormSq_diff_ge_three` for discrete shortest
  regular-interior paths meeting at a vertex.
- Lemma 6.1 (`lemma_concentrated`): for `P = 2` with `< 4` exceptional vertices, the exceptional
  vertices are uniquely `(8, 5, 5)` with both `deg 5` vertices adjacent to the `deg 8` vertex and
  4 steps apart in its cyclic link!

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.1.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section SectionSixOne

variable {D V : Type*}

/-! ### Shortest paths, reversal, path splitting, and shortest path to a vertex set -/

/-- Every `HomotopyDiskPlane D V` is vertex-connected (any two vertices `u ≠ v` are joined by a
shortest dart path). -/
lemma exists_shortest_path_of_homotopy (G : HomotopyDiskPlane D V) {u v : V} (huv : u ≠ v) :
    ∃ P : List D, IsShortestDartPath G.T u v P := by
  apply exists_shortest_dartPath
  obtain ⟨du, hdu⟩ := G.exists_dart u
  obtain ⟨dv, hdv⟩ := G.exists_dart v
  obtain ⟨_, DiskD, _, _, _, _, _, _, hF0_int, _, _, _, hreach, _, _, _, _, _, _, _, _⟩ :=
    G.large_disk_h1 {du, dv}
  have hu_int : ∀ d, G.T.vert d = u → d ∈ DiskD ∧ G.T.twin d ∈ DiskD := fun d hd =>
    hF0_int du (by simp) d (Or.inl (hd.trans hdu.symm))
  have hv_int : ∀ d, G.T.vert d = v → d ∈ DiskD ∧ G.T.twin d ∈ DiskD := fun d hd =>
    hF0_int dv (by simp) d (Or.inl (hd.trans hdv.symm))
  obtain ⟨path, hne, _, hhd, hlt, hch⟩ := hreach u v hu_int hv_int huv
  refine ⟨path, ⟨hne, hch⟩, ?_, hlt⟩
  unfold dartPathStart; rwa [← List.head_eq_getElem_zero hne]

/-- Every shortest dart path between distinct vertices `u ≠ v` has distinct vertices (no repeated
vertex in `P.map T.vert` and no vertex in `P.map T.vert` equals `v`). -/
lemma isShortestDartPath_simple {T : DartTri D V} {u v : V} (huv : u ≠ v) {P : List D}
    (hS : IsShortestDartPath T u v P) :
    (P.map T.vert).Nodup ∧ (∀ e ∈ P, T.vert e ≠ v) := by
  rcases hS with ⟨hP, hPs, hPe, hmin⟩
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    suffices hlt_imp : ∀ a b (ha : a < P.length) (hb : b < P.length), a < b → T.vert (P[a]'ha) = T.vert (P[b]'hb) → False by
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hlt_imp i j hi hj h heq
      · exact hlt_imp j i hj hi h heq.symm
    intro i j hi hj hlt heq
    set L := P.take i; set R := P.drop j
    have hRlen : R.length = P.length - j := List.length_drop
    have hRne : R ≠ [] := by intro h; rw [h, List.length_nil] at hRlen; omega
    have hRpath : DartPath T R := ⟨hRne, fun ⟨t, ht⟩ => by
      dsimp only; simp only [R, List.getElem_drop]
      have hidx : j + (t + 1) = (j + t) + 1 := by omega
      simp only [hidx]; exact hP.2 ⟨j + t, by omega⟩⟩
    have hRs : dartPathStart T R hRne = T.vert (P[j]'hj) := by unfold dartPathStart; simp [R]
    have hRe : dartPathEnd T R hRne = v := by
      unfold dartPathEnd; rw [← hPe]; unfold dartPathEnd
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [R, List.getElem_drop]; congr 2; rw [List.length_drop]; omega
    by_cases hi0 : i = 0
    · have hRs' : dartPathStart T R hRne = u := by
        rw [hRs, ← heq, ← hPs]; unfold dartPathStart; congr 2
      have := hmin R hRpath hRs' hRe; omega
    · have hLlen : L.length = i := by simp [L]; omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨t, ht⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨t, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd T L hLne = T.vert (P[i]'hi) := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]
        have hlen : (P.take i).length - 1 = i - 1 := by rw [List.length_take]; omega
        simp only [hlen]; have h1 := hP.2 ⟨i - 1, by omega⟩; dsimp only at h1
        exact h1.trans (by congr 2; omega)
      obtain ⟨hLR, hLRs, hLRe⟩ := dartPath_append hLpath hRpath (hLe.trans (heq.trans hRs.symm))
      have := hmin (L ++ R) hLR (hLRs.trans hLs) (hLRe.trans hRe)
      rw [List.length_append, hLlen, hRlen] at this; omega
  · intro e he hve
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    by_cases hi0 : i = 0
    · apply huv; rw [← hPs]; unfold dartPathStart; subst hi0; exact hve
    · set L := P.take i
      have hLlen : L.length = i := by simp [L]; omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hLlen; omega
      have hLpath : DartPath T L := ⟨hLne, fun ⟨t, ht⟩ => by
        dsimp only; simp only [L, List.getElem_take]; exact hP.2 ⟨t, by omega⟩⟩
      have hLs : dartPathStart T L hLne = u := by unfold dartPathStart; rw [← hPs]; unfold dartPathStart; simp [L]
      have hLe : dartPathEnd T L hLne = v := by
        unfold dartPathEnd; rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take]
        have hlen : (P.take i).length - 1 = i - 1 := by rw [List.length_take]; omega
        simp only [hlen]; have h1 := hP.2 ⟨i - 1, by omega⟩; dsimp only at h1
        exact (h1.trans (by congr 2; omega)).trans hve
      have := hmin L hLpath hLs hLe; omega

/-- Reverse a dart path by reversing the list and applying `T.twin`. -/
def dartPathRev (T : DartTri D V) (P : List D) : List D := P.reverse.map T.twin

lemma dartPathRev_length (T : DartTri D V) (P : List D) : (dartPathRev T P).length = P.length := by
  simp [dartPathRev]

lemma dartPathRev_getElem (T : DartTri D V) (P : List D) {i : ℕ} (hi : i < (dartPathRev T P).length) :
    (dartPathRev T P)[i]'hi = T.twin (P[P.length - 1 - i]'(by simp [dartPathRev] at hi; omega)) := by
  simp [dartPathRev, List.getElem_reverse]

lemma dartPathRev_invol (T : DartTri D V) (P : List D) : dartPathRev T (dartPathRev T P) = P := by
  unfold dartPathRev; rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have : T.twin ∘ T.twin = id := funext T.twin_invol
  rw [this, List.map_id]

lemma dartPathRev_isDartPath {T : DartTri D V} {P : List D} (hP : DartPath T P) :
    ∃ hR : DartPath T (dartPathRev T P),
      dartPathStart T (dartPathRev T P) hR.1 = dartPathEnd T P hP.1 ∧
      dartPathEnd T (dartPathRev T P) hR.1 = dartPathStart T P hP.1 := by
  have hne : dartPathRev T P ≠ [] := by simp [dartPathRev, hP.1]
  have hlen : (dartPathRev T P).length = P.length := dartPathRev_length T P
  have hLpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
  have hch : ∀ i : Fin ((dartPathRev T P).length - 1),
      T.head ((dartPathRev T P)[i.val]'(by omega)) = T.vert ((dartPathRev T P)[i.val + 1]'(by omega)) := by
    intro ⟨i, hi⟩; dsimp only
    rw [dartPathRev_getElem, dartPathRev_getElem]
    unfold DartTri.head; rw [T.twin_invol]
    have h1 := hP.2 ⟨P.length - 1 - (i + 1), by omega⟩; dsimp only at h1
    exact (h1.trans (by congr 2; omega)).symm
  refine ⟨⟨hne, hch⟩, ?_, ?_⟩
  · unfold dartPathStart dartPathEnd
    rw [dartPathRev_getElem, List.getLast_eq_getElem]
    change T.head _ = T.head _; congr 2
  · unfold dartPathStart dartPathEnd
    rw [List.getLast_eq_getElem, dartPathRev_getElem]
    unfold DartTri.head; rw [T.twin_invol]; congr 2; omega

lemma dartPathRev_isShortest {T : DartTri D V} {u v : V} {P : List D} (hS : IsShortestDartPath T u v P) :
    IsShortestDartPath T v u (dartPathRev T P) := by
  obtain ⟨hR, hRs, hRe⟩ := dartPathRev_isDartPath hS.1
  refine ⟨hR, hRs.trans hS.2.2.1, hRe.trans hS.2.1, fun Q hQ hQs hQe => ?_⟩
  obtain ⟨hQR, hQRs, hQRe⟩ := dartPathRev_isDartPath hQ
  have hle := hS.2.2.2 (dartPathRev T Q) hQR (hQRs.trans hQe) (hQRe.trans hQs)
  rw [dartPathRev_length] at hle ⊢; exact hle

/-- Interior vertices of `dartPathRev T P` are the SAME set as interior vertices of `P`! -/
lemma dartPathRev_tail_mem {T : DartTri D V} {P : List D} (hP : DartPath T P) (x : V) :
    x ∈ ((dartPathRev T P).map T.vert).tail ↔ x ∈ (P.map T.vert).tail := by
  have hlen : (dartPathRev T P).length = P.length := dartPathRev_length T P
  constructor
  · intro hx
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    simp only [List.length_tail, List.length_map, hlen] at hj
    rw [List.getElem_tail, List.getElem_map, dartPathRev_getElem] at hjeq
    have h1 := hP.2 ⟨P.length - 1 - (j + 1), by omega⟩; dsimp only at h1
    change T.head (P[P.length - 1 - (j + 1)]'_) = _ at hjeq
    rw [h1] at hjeq
    have h1' : T.vert (P[P.length - 1 - (j + 1) + 1]'(by omega)) = T.vert (P[P.length - 1 - j]'(by omega)) := by
      congr 2; omega
    rw [h1'] at hjeq
    have hl : P.length - 2 - j < (P.map T.vert).tail.length := by simp; omega
    have h2 : (P.map T.vert).tail[P.length - 2 - j]'hl = T.vert (P[P.length - 1 - j]'(by omega)) := by
      rw [List.getElem_tail, List.getElem_map]; congr 2; omega
    rw [← hjeq, ← h2]; exact List.getElem_mem hl
  · intro hx
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    simp only [List.length_tail, List.length_map] at hj
    rw [List.getElem_tail, List.getElem_map] at hjeq
    have hl : P.length - 2 - j < ((dartPathRev T P).map T.vert).tail.length := by simp [hlen]; omega
    have h2 : ((dartPathRev T P).map T.vert).tail[P.length - 2 - j]'hl = T.vert (P[j + 1]'(by omega)) := by
      rw [List.getElem_tail, List.getElem_map, dartPathRev_getElem]
      have hidx : P.length - 1 - (P.length - 2 - j + 1) = j := by omega
      have h1 := hP.2 ⟨j, by omega⟩; dsimp only at h1
      change T.head _ = _
      exact (by congr 2 : T.head (P[P.length - 1 - (P.length - 2 - j + 1)]'(by omega)) = T.head (P[j]'(by omega))).trans h1
    rw [← hjeq, ← h2]; exact List.getElem_mem hl

/-- Shifting `dir₀` by `α` shifts every `pathDirs` entry by `α`. -/
lemma pathDirs_shift (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (α dir₀ : Fin 6) (i : Fin P.length) :
    pathDirs G P hP hreg (α + dir₀) i = α + pathDirs G P hP hreg dir₀ i := by
  rcases i with ⟨n, hn⟩; induction n with
  | zero => rfl
  | succ m ih =>
    rw [pathDirs_succ, pathDirs_succ, ih (by omega)]; abel

/-- Summing `unitVec (pathDirs ... (α + dir₀))` rotates the sum by `rotEis α`. -/
lemma sum_unitVec_pathDirs_shift (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (α dir₀ : Fin 6) :
    (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg (α + dir₀) i)) =
      rotEis α (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i)) := by
  have hlin : ∀ (s : Finset (Fin P.length)) (f : Fin P.length → Eis),
      (∑ i ∈ s, rotEis α (f i)) = rotEis α (∑ i ∈ s, f i) := by
    intro s f; refine Finset.induction_on s ?_ ?_
    · fin_cases α <;> rfl
    · intro a t ha iht; rw [Finset.sum_insert ha, Finset.sum_insert ha, iht]
      exact (rotEis_eAdd α _ _).symm
  rw [← hlin Finset.univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathDirs_shift, ← unitVec_add]

/-- **Splitting a regular-interior path at an interior `deg = 6` vertex `w`**:
if `P = P_a ++ P_b` with `P_a = P.take m`, `P_b = P.drop m` (`0 < m < P.length`), and
`A₁ := dartPathRev T P_a`, `A₂ := P_b` have `T.rotVInv^[r] A₁[0] = A₂[0]` (`0 < r < 6`), then there
exists `dir₀ : Fin 6` such that `P`'s developed displacement equals **`eSub a₂ a₁`** where
`a₁ = disp(A₁, 0)` and `a₂ = disp(A₂, -Fin.ofNat 6 r)`! -/
lemma path_split_disp_eq (G : PlaneTri D V) (P : List D) (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    {m : ℕ} (hm0 : 0 < m) (hmlt : m < P.length)
    (hA₁ : DartPath G.T (dartPathRev G.T (P.take m)))
    (hA₁_reg : ∀ i : Fin ((dartPathRev G.T (P.take m)).length - 1),
      G.deg (G.T.vert ((dartPathRev G.T (P.take m))[i.val + 1]'(by omega))) = 6)
    (hA₂ : DartPath G.T (P.drop m))
    (hA₂_reg : ∀ i : Fin ((P.drop m).length - 1),
      G.deg (G.T.vert ((P.drop m)[i.val + 1]'(by omega))) = 6)
    {r : ℕ} (hr0 : 0 < r) (hr6 : r < 6)
    (hrot : G.T.rotVInv^[r] ((dartPathRev G.T (P.take m))[0]'(List.length_pos_of_ne_nil hA₁.1)) =
      (P.drop m)[0]'(List.length_pos_of_ne_nil hA₂.1)) :
    ∃ dir₀ : Fin 6,
      (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i)) =
        eSub (∑ i : Fin (P.drop m).length, unitVec (pathDirs G (P.drop m) hA₂ hA₂_reg (-Fin.ofNat 6 r) i))
             (∑ i : Fin (dartPathRev G.T (P.take m)).length, unitVec (pathDirs G (dartPathRev G.T (P.take m)) hA₁ hA₁_reg 0 i)) := by
  set T := G.T
  set A₁ := dartPathRev T (P.take m)
  set A₂ := P.drop m
  have hA1_len : A₁.length = m := by simp [A₁, dartPathRev_length]; omega
  have hA2_len : A₂.length = P.length - m := List.length_drop
  let dir₀ : Fin 6 := 3 - pathDirs G P hP hreg 0 ⟨m - 1, by omega⟩
  refine ⟨dir₀, ?_⟩
  have hdir_in : pathDirs G P hP hreg dir₀ ⟨m - 1, by omega⟩ = 3 := by
    have h := pathDirs_shift G P hP hreg dir₀ 0 ⟨m - 1, by omega⟩
    rw [add_zero] at h; rw [h]; dsimp only [dir₀]; abel
  -- Check `regRotIdx` at `P[m - 1] → P[m]` equals `-Fin.ofNat 6 r`!
  have hA1_0 : A₁[0]'(List.length_pos_of_ne_nil hA₁.1) = T.twin (P[m - 1]'(by omega)) := by
    dsimp only [A₁]; rw [dartPathRev_getElem, List.getElem_take]
    congr 2; rw [List.length_take]; omega
  have hA2_0 : A₂[0]'(List.length_pos_of_ne_nil hA₂.1) = P[m]'hmlt := by simp [A₂]
  have hdeg_m : G.deg (T.vert (P[m]'hmlt)) = 6 := by
    have hpeq : P[m]'hmlt = P[m - 1 + 1]'(by omega) := by congr 1; omega
    rw [hpeq]; exact hreg ⟨m - 1, by omega⟩
  have hch_m : T.head (P[m - 1]'(by omega)) = T.vert (P[m]'hmlt) := by
    have h1 := hP.2 ⟨m - 1, by omega⟩; dsimp only at h1; exact h1.trans (by congr 2; omega)
  have hdeg_tw_m : G.deg (T.vert (T.twin (P[m - 1]'(by omega)))) = 6 := by
    change G.deg (T.head (P[m - 1]'(by omega))) = 6
    rw [hch_m]; exact hdeg_m
  have hk_m : regRotIdx G (P[m - 1]'(by omega)) (P[m]'hmlt) hch_m hdeg_m = -Fin.ofNat 6 r := by
    set k := regRotIdx G (P[m - 1]'(by omega)) (P[m]'hmlt) hch_m hdeg_m
    have hks : T.rotV^[k.val] (T.twin (P[m - 1]'(by omega))) = P[m]'hmlt := regRotIdx_spec G _ _ _ _
    have hrot' : T.rotVInv^[r] (T.twin (P[m - 1]'(by omega))) = P[m]'hmlt := by rwa [hA1_0, hA2_0] at hrot
    have hrot6 : T.rotV^[6 - r] (T.twin (P[m - 1]'(by omega))) = P[m]'hmlt := by
      have hpow : T.rotV^[6] (T.twin (P[m - 1]'(by omega))) = T.twin (P[m - 1]'(by omega)) := by
        rw [← hdeg_tw_m]; exact G.rotV_pow_deg _
      have hcomp : ∀ n : ℕ, ∀ x : D, T.rotVInv^[n] (T.rotV^[n] x) = x := fun n => by
        induction n with | zero => intro _; rfl | succ t iht =>
          intro x; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, iht]
      have h1 : T.rotVInv^[r] (T.rotV^[r] (T.rotV^[6 - r] (T.twin (P[m - 1]'(by omega))))) =
          T.rotV^[6 - r] (T.twin (P[m - 1]'(by omega))) := hcomp r _
      rw [← Function.iterate_add_apply, show r + (6 - r) = 6 by omega, hpow, hrot'] at h1
      exact h1.symm
    have heq_val : k.val = 6 - r := by
      by_contra hne
      have hdiff := hks.trans hrot6.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := congrArg (T.rotVInv^[k.val]) hdiff
        have hcomp : ∀ n : ℕ, ∀ x : D, T.rotVInv^[n] (T.rotV^[n] x) = x := fun n => by
          induction n with | zero => intro _; rfl | succ t iht =>
            intro x; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, iht]
        rw [hcomp, show 6 - r = k.val + (6 - r - k.val) by omega, Function.iterate_add_apply, hcomp] at h1
        exact G.rotV_inj_lt (T.twin (P[m - 1]'(by omega))) _ (by omega) (by rw [hdeg_tw_m]; omega) h1.symm
      · have h1 := congrArg (T.rotVInv^[6 - r]) hdiff
        have hcomp : ∀ n : ℕ, ∀ x : D, T.rotVInv^[n] (T.rotV^[n] x) = x := fun n => by
          induction n with | zero => intro _; rfl | succ t iht =>
            intro x; rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, iht]
        rw [hcomp, show k.val = (6 - r) + (k.val - (6 - r)) by omega, Function.iterate_add_apply, hcomp] at h1
        exact G.rotV_inj_lt (T.twin (P[m - 1]'(by omega))) _ (by omega) (by rw [hdeg_tw_m]; omega) h1
    ext; rw [heq_val]
    have : (-Fin.ofNat 6 r).val = 6 - r := by
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact this.symm
  -- Right half: `pathDirs P dir₀ (m + j) = pathDirs A₂ (-Fin.ofNat 6 r) j`!
  have hright_dir : ∀ j (hj : j < A₂.length),
      pathDirs G P hP hreg dir₀ ⟨m + j, by omega⟩ = pathDirs G A₂ hA₂ hA₂_reg (-Fin.ofNat 6 r) ⟨j, hj⟩ := by
    intro j; induction j with
    | zero =>
      intro hj
      have hsucc := pathDirs_succ G P hP hreg dir₀ (m - 1) (by omega)
      have hidx : m - 1 + 1 = m := by omega
      have hleft : pathDirs G P hP hreg dir₀ ⟨m + 0, by omega⟩ =
          pathDirs G P hP hreg dir₀ ⟨m - 1 + 1, by omega⟩ := by congr 1; ext; dsimp only; omega
      rw [hleft, hsucc, hdir_in]
      have hk_eq : regRotIdx G (P[m - 1]'(by omega)) (P[m - 1 + 1]'(by omega)) (hP.2 ⟨m - 1, by omega⟩) (hreg ⟨m - 1, by omega⟩) =
          -Fin.ofNat 6 r := by
        have h1 : ∀ (e : D) (hch : T.head (P[m - 1]'(by omega)) = T.vert e) (hd : G.deg (T.vert e) = 6),
            e = P[m]'hmlt → regRotIdx G (P[m - 1]'(by omega)) e hch hd = -Fin.ofNat 6 r := by
          rintro _ _ _ rfl; exact hk_m
        exact h1 _ _ _ (by congr 1)
      rw [hk_eq]; change 3 + 3 + -Fin.ofNat 6 r = -Fin.ofNat 6 r
      have h33 : (3 : Fin 6) + 3 = 0 := by decide
      rw [h33, zero_add]
    | succ t iht =>
      intro ht
      rw [show (⟨m + (t + 1), by omega⟩ : Fin P.length) = ⟨(m + t) + 1, by omega⟩ from by ext; dsimp only; omega,
          pathDirs_succ, pathDirs_succ, iht (by omega)]
      congr 1; congr 1
      · simp [A₂]
      · simp [A₂, Nat.add_assoc]
  -- Left half: `pathDirs A₁ 0 j = pathDirs P dir₀ (m - 1 - j) + 3`!
  have hleft_dir : ∀ j (hj : j < A₁.length),
      pathDirs G A₁ hA₁ hA₁_reg 0 ⟨j, hj⟩ = pathDirs G P hP hreg dir₀ ⟨m - 1 - j, by omega⟩ + 3 := by
    intro j; induction j with
    | zero =>
      intro _
      have h0 : pathDirs G A₁ hA₁ hA₁_reg 0 ⟨0, by omega⟩ = 0 := rfl
      have h1 : pathDirs G P hP hreg dir₀ ⟨m - 1 - 0, by omega⟩ = 3 := by convert hdir_in using 2
      rw [h0, h1]; decide
    | succ t iht =>
      intro ht
      have ht_m : t + 1 < m := by omega
      rw [pathDirs_succ, iht (by omega)]
      set i := m - 1 - (t + 1)
      have hi_eq : m - 1 - t = i + 1 := by omega
      have hP_succ := pathDirs_succ G P hP hreg dir₀ i (by omega)
      have heq_idx : pathDirs G P hP hreg dir₀ ⟨m - 1 - t, by omega⟩ =
          pathDirs G P hP hreg dir₀ ⟨i + 1, by omega⟩ := by congr 1; ext; exact hi_eq
      rw [heq_idx, hP_succ]
      set kP := regRotIdx G (P[i]'(by omega)) (P[i + 1]'(by omega)) (hP.2 ⟨i, by omega⟩) (hreg ⟨i, by omega⟩)
      set kA := regRotIdx G (A₁[t]'(by omega)) (A₁[t + 1]'ht) (hA₁.2 ⟨t, by omega⟩) (hA₁_reg ⟨t, by change t < A₁.length - 1; omega⟩)
      -- Show `kA + kP = 0` in `Fin 6`!
      have hA_t : A₁[t]'(by omega) = T.twin (P[i + 1]'(by omega)) := by
        dsimp only [A₁]; rw [dartPathRev_getElem, List.getElem_take]; congr 2; rw [List.length_take]; dsimp only [i]; omega
      have hA_t1 : A₁[t + 1]'ht = T.twin (P[i]'(by omega)) := by
        dsimp only [A₁]; rw [dartPathRev_getElem, List.getElem_take]; congr 2; rw [List.length_take]; dsimp only [i]; omega
      have hkP_spec : T.rotV^[kP.val] (T.twin (P[i]'(by omega))) = P[i + 1]'(by omega) := regRotIdx_spec G _ _ _ _
      have hkA_spec : T.rotV^[kA.val] (T.twin (A₁[t]'(by omega))) = A₁[t + 1]'ht := regRotIdx_spec G _ _ _ _
      rw [hA_t, T.twin_invol, hA_t1] at hkA_spec
      have hdeg_tw : G.deg (T.vert (T.twin (P[i]'(by omega)))) = 6 := by
        change G.deg (T.head (P[i]'(by omega))) = 6; rw [hP.2 ⟨i, by omega⟩]; exact hreg ⟨i, by omega⟩
      have hsum_rot : T.rotV^[kA.val + kP.val] (T.twin (P[i]'(by omega))) = T.twin (P[i]'(by omega)) := by
        rw [Function.iterate_add_apply, hkP_spec, hkA_spec]
      have hmod6 : (kA.val + kP.val) % 6 = 0 := by
        have hpow := G.rotV_pow_deg (T.twin (P[i]'(by omega))); rw [hdeg_tw] at hpow
        have hmod_eq : ∀ n : ℕ, T.rotV^[n] (T.twin (P[i]'(by omega))) = T.rotV^[n % 6] (T.twin (P[i]'(by omega))) := by
          intro n; induction n using Nat.strong_induction_on with | _ n ih =>
            by_cases h6 : n < 6
            · rw [Nat.mod_eq_of_lt h6]
            · rw [show n = (n - 6) + 6 by omega, Function.iterate_add_apply, hpow, ih (n - 6) (by omega),
                  show (n - 6 + 6) % 6 = (n - 6) % 6 by omega]
        rw [hmod_eq] at hsum_rot
        by_contra hne
        exact G.rotV_inj_lt (T.twin (P[i]'(by omega))) _ (by omega) (by rw [hdeg_tw]; exact Nat.mod_lt _ (by omega)) hsum_rot
      have hkAP : kA + kP = 0 := by ext; simp only [Fin.val_add, Fin.val_zero]; exact hmod6
      generalize pathDirs G P hP hreg dir₀ ⟨i, by omega⟩ = dp
      have hcalc : (dp + 3 + kP + 3) + 3 + kA = dp + 3 + (kA + kP) + (3 + 3) := by abel
      rw [hcalc, hkAP, add_zero, show (3 : Fin 6) + 3 = 0 by decide, add_zero]
  -- Split `∑ i : Fin P.length` into `[0 .. m-1]` (`= -a₁`) + `[m .. P.length-1]` (`= a₂`)!
  have hsplit_sum : (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i)) =
      (∑ i : Fin m, unitVec (pathDirs G P hP hreg dir₀ ⟨i.val, by omega⟩)) +
      (∑ j : Fin A₂.length, unitVec (pathDirs G P hP hreg dir₀ ⟨m + j.val, by omega⟩)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.length => i.val < m)]
    refine congrArg₂ (· + ·) ?_ ?_
    · symm
      refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, by omega⟩ : Fin P.length)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx
        have hxm : x.val < m := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.val, hxm⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    · symm
      refine Finset.sum_nbij (fun j : Fin A₂.length => (⟨m + j.val, by omega⟩ : Fin P.length)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
      · intro x hx
        have hxm : ¬ x.val < m := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro _ _; rfl
  have hright_sum : (∑ j : Fin A₂.length, unitVec (pathDirs G P hP hreg dir₀ ⟨m + j.val, by omega⟩)) =
      ∑ j : Fin A₂.length, unitVec (pathDirs G A₂ hA₂ hA₂_reg (-Fin.ofNat 6 r) j) :=
    Finset.sum_congr rfl fun j _ => congrArg unitVec (hright_dir j.val j.isLt)
  have hunit_add3 : ∀ d : Fin 6, unitVec (d + 3) = -(unitVec d) := by
    intro d; fin_cases d <;> rfl
  have hleft_sum : (∑ i : Fin m, unitVec (pathDirs G P hP hreg dir₀ ⟨i.val, by omega⟩)) =
      -(∑ j : Fin A₁.length, unitVec (pathDirs G A₁ hA₁ hA₁_reg 0 j)) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun j : Fin A₁.length => (⟨m - 1 - j.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
    · intro x _
      exact ⟨⟨m - 1 - x.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro j _
      rw [hleft_dir j.val j.isLt, hunit_add3, neg_neg]
  rw [hsplit_sum, hleft_sum, hright_sum]
  generalize (∑ j : Fin A₁.length, unitVec (pathDirs G A₁ hA₁ hA₁_reg 0 j)) = s1
  generalize (∑ j : Fin A₂.length, unitVec (pathDirs G A₂ hA₂ hA₂_reg (-Fin.ofNat 6 r) j)) = s2
  rcases s1 with ⟨x1, y1⟩; rcases s2 with ⟨x2, y2⟩
  ext <;> simp [eSub] <;> ring

end SectionSixOne

end Conjectures.ArxivProblems.TriangularMinusOneAux
