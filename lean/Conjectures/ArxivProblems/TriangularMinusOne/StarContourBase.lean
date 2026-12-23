import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlane
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfacePaths
import Conjectures.ArxivProblems.TriangularMinusOne.WeightTables

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.1 (`ExcessTwoBase`):
- Flip-preservation of simplicity and `three_cycle_facial_of_P_le_four` on `HomotopyDiskPlane`.
- General discrete rooted planar tree Euler-tour holonomy & shoelace theorem
  (`DartTree`, `single_tree_two_term_eq`, `single_tree_three_term_eq`) directly from
  `EquilSurfacePaths.single_tree_contour_area`.
- Exact angle-gap lower bounds `two_shortest_arms_eNormSq_diff_ge_three` for discrete shortest
  regular-interior paths meeting at a vertex.
- Lemma 6.1 (`concentrated`), Lemma 6.2 (`pairs`), and Lemma 6.3 (`nopair`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Sections 5–6.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Part 1: Automatic facial 3-cycles for `P ≤ 4` and flip-preservation of simplicity -/

section SimplicityAndFlips

variable {D V : Type*}

/-- **Lemma 5.3 (facial 3-cycles for `P ≤ 4`)**: on ANY `HomotopyDiskPlane D V` with
`deg ≥ 4`, `no_loop`, `no_parallel`, and `totalP ≤ 4`, every 3-cycle is facial! -/
theorem three_cycle_facial_of_P_le_four (G : HomotopyDiskPlane D V)
    (hdeg4 : ∀ v, 4 ≤ G.deg v)
    (hno_loop : ∀ d, G.T.vert d ≠ G.T.head d)
    (hno_par : ∀ d₁ d₂, G.T.vert d₁ = G.T.vert d₂ → G.T.head d₁ = G.T.head d₂ → d₁ = d₂)
    (hP4 : G.toPlaneTri.totalP ≤ 4)
    {u v w : V} (huv : G.toPlaneTri.adj u v) (hvw : G.toPlaneTri.adj v w)
    (hwu : G.toPlaneTri.adj w u) :
    G.toPlaneTri.boundsFace u v w := by
  have hne_uv : u ≠ v := fun h => by subst h; rcases huv with ⟨d, h1, h2⟩; exact hno_loop d (h1.trans h2.symm)
  have hne_vw : v ≠ w := fun h => by subst h; rcases hvw with ⟨d, h1, h2⟩; exact hno_loop d (h1.trans h2.symm)
  have hne_wu : w ≠ u := fun h => by subst h; rcases hwu with ⟨d, h1, h2⟩; exact hno_loop d (h1.trans h2.symm)
  let L : List V := [u, v, w]
  have hL3 : 3 ≤ L.length := by simp [L]
  have hLnod : L.Nodup := by simp [L, hne_uv, hne_vw, hne_wu.symm]
  have hLadj : ∀ i : Fin L.length,
      G.toPlaneTri.adj L[i] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by simp [L]))) := by
    rintro ⟨k, hk⟩; have hk3 : k < 3 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact huv
    · exact hvw
    · have h0 : (2 + 1) % L.length = 0 := by simp [L]
      simp only [h0]; exact hwu
  have hLchord : ∀ i j : Fin L.length,
      (i.val + 1) % L.length ≠ j.val → (j.val + 1) % L.length ≠ i.val →
      ¬ G.toPlaneTri.adj L[i] L[j] := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 ⟨d, hd1, hd2⟩
    have ha3 : a < 3 := ha; have hb3 : b < 3 := hb
    have h1' : (a + 1) % 3 ≠ b := h1; have h2' : (b + 1) % 3 ≠ a := h2
    have hab : a = b := by omega
    subst hab; exact hno_loop d (hd1.trans hd2.symm)
  obtain ⟨intV, e_i, _, _, _, heuler, _, ht1, ht2, ht3, _, hfac⟩ :=
    cycle_enclosure_of_homotopy G hno_loop hno_par L hL3 hLnod hLadj hLchord
  -- `∑_{x ∈ intV} (6 - deg x) ≤ totalN = totalP ≤ 4`, whereas `intV.card ≥ 2` forces `≥ 5`!
  have hsum_le : ∑ x ∈ intV, ((6 : ℤ) - (G.deg x : ℤ)) ≤ (G.toPlaneTri.totalP : ℤ) := by
    have h1 : ∑ x ∈ intV, ((6 : ℤ) - (G.deg x : ℤ)) ≤ ∑ x ∈ intV, (G.toPlaneTri.negExc x : ℤ) := by
      refine Finset.sum_le_sum fun x _ => ?_; unfold PlaneTri.negExc; omega
    have h2 : ∑ x ∈ intV, (G.toPlaneTri.negExc x : ℤ) ≤ ∑ x ∈ G.suppV, (G.toPlaneTri.negExc x : ℤ) := by
      have hsub : intV.filter (fun x => x ∈ G.suppV) ⊆ G.suppV := fun _ h => (Finset.mem_filter.mp h).2
      have hfilt : ∑ x ∈ intV, (G.toPlaneTri.negExc x : ℤ) =
          ∑ x ∈ intV.filter (fun x => x ∈ G.suppV), (G.toPlaneTri.negExc x : ℤ) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        have hns : x ∉ G.suppV := fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
        have h6 := G.deg_eq_six_of_notMem x hns
        unfold PlaneTri.negExc; omega
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ x ∈ G.suppV, (G.toPlaneTri.negExc x : ℤ) = (G.toPlaneTri.totalP : ℤ) := by
      rw [← Nat.cast_sum]; change (G.toPlaneTri.totalN : ℤ) = _; rw [G.toPlaneTri.totalP_eq_totalN]
    linarith
  have hsum_eq : ∑ x ∈ intV, ((6 : ℤ) - (G.deg x : ℤ)) = 3 * (intV.card : ℤ) - (e_i : ℤ) := by
    have hlen : (L.length : ℤ) = 3 := by simp [L]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, heuler, hlen]; ring
  have ht0 : intV.card = 0 := by
    by_cases hge3 : 3 ≤ intV.card
    · have := ht3 hge3; omega
    · by_cases h2 : intV.card = 2
      · have := (ht2 h2).1; omega
      · by_cases h1 : intV.card = 1
        · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
          have hei0 := ht1 (Finset.card_singleton z)
          simp only [Finset.sum_singleton, Finset.card_singleton, hei0] at heuler
          have hdz := hdeg4 z; have hlen : (L.length : ℤ) = 3 := by simp [L]
          rw [hlen] at heuler; omega
        · omega
  exact hfac ht0 (by simp [L])

/-- Helper: flipping an edge `d₀ : X → Y` with `oppLeft d₀ = U`, `oppRight d₀ = W` (pairwise distinct,
`¬ adj U W`, `deg X ≥ 5`, `deg Y ≥ 5`) preserves `deg ≥ 4`, `no_loop`, `no_parallel`, and satisfies
the exact flip-sigma identity `G.sigma a = G'.sigma a + a X + a Y - a U - a W`. -/
lemma flip_preserves_simple_and_sigma (G : PlaneTri D V)
    (hdeg4 : ∀ v, 4 ≤ G.deg v)
    (hno_loop : ∀ d, G.T.vert d ≠ G.T.head d)
    (hno_par : ∀ d₁ d₂, G.T.vert d₁ = G.T.vert d₂ → G.T.head d₁ = G.T.head d₂ → d₁ = d₂)
    (d₀ : D)
    (hXY : G.T.vert d₀ ≠ G.T.head d₀)
    (hXU : G.T.vert d₀ ≠ G.oppLeft d₀) (hXW : G.T.vert d₀ ≠ G.oppRight d₀)
    (hYU : G.T.head d₀ ≠ G.oppLeft d₀) (hYW : G.T.head d₀ ≠ G.oppRight d₀)
    (hUW : G.oppLeft d₀ ≠ G.oppRight d₀)
    (hnoUW : ¬ G.adj (G.oppLeft d₀) (G.oppRight d₀))
    (hdX : 5 ≤ G.deg (G.T.vert d₀)) (hdY : 5 ≤ G.deg (G.T.head d₀)) :
    let hdisj : G.T.twin d₀ ≠ G.T.nextF d₀ ∧ G.T.twin d₀ ≠ G.T.prevF d₀ :=
      ⟨fun h => hYU (by have := congrArg G.T.vert h; rw [G.T.vert_nextF] at this; exact hno_loop d₀ |>.elim (by
          -- Wait: `T.vert (twin d₀) = head d₀`, `T.vert (nextF d₀) = head d₀`! Use `head`:
          have h2 := congrArg G.T.head h; unfold DartTri.head at h2; rw [G.T.twin_invol, ← G.T.vert_nextF] at h2
          exact absurd h2 hXU)),
       fun h => hYU (by have := congrArg G.T.vert h; exact this)⟩
    let G' := G.flip d₀ hdisj hXY hXU hXW hYU hYW hUW
    (∀ v, 4 ≤ G'.deg v) ∧
    (∀ d, G'.T.vert d ≠ G'.T.head d) ∧
    (∀ d₁ d₂, G'.T.vert d₁ = G'.T.vert d₂ → G'.T.head d₁ = G'.T.head d₂ → d₁ = d₂) ∧
    (G'.deg (G.T.vert d₀) = G.deg (G.T.vert d₀) - 1) ∧
    (G'.deg (G.T.head d₀) = G.deg (G.T.head d₀) - 1) ∧
    (G'.deg (G.oppLeft d₀) = G.deg (G.oppLeft d₀) + 1) ∧
    (G'.deg (G.oppRight d₀) = G.deg (G.oppRight d₀) + 1) ∧
    (∀ v, v ≠ G.T.vert d₀ → v ≠ G.T.head d₀ → v ≠ G.oppLeft d₀ → v ≠ G.oppRight d₀ → G'.deg v = G.deg v) ∧
    (∀ a : V → ℝ, G.sigma a = G'.sigma a + a (G.T.vert d₀) + a (G.T.head d₀) - a (G.oppLeft d₀) - a (G.oppRight d₀)) := by
  have hdisj : G.T.twin d₀ ≠ G.T.nextF d₀ ∧ G.T.twin d₀ ≠ G.T.prevF d₀ :=
    ⟨fun h => hXU (by
        have h2 := congrArg G.T.head h; unfold DartTri.head at h2
        rw [G.T.twin_invol, ← G.T.vert_nextF] at h2; exact h2),
     fun h => hYU (by exact congrArg G.T.vert h)⟩
  dsimp only
  set T := G.T
  set X := T.vert d₀; set Y := T.head d₀; set U := G.oppLeft d₀; set W := G.oppRight d₀
  set G' := G.flip d₀ hdisj hXY hXU hXW hYU hYW hUW
  have hdeg_def : ∀ v, G'.deg v =
      if v = X then G.deg X - 1
      else if v = Y then G.deg Y - 1
      else if v = U then G.deg U + 1
      else if v = W then G.deg W + 1
      else G.deg v := fun _ => rfl
  have hdegX : G'.deg X = G.deg X - 1 := by rw [hdeg_def]; simp
  have hdegY : G'.deg Y = G.deg Y - 1 := by rw [hdeg_def]; simp [hXY.symm]
  have hdegU : G'.deg U = G.deg U + 1 := by rw [hdeg_def]; simp [hXU.symm, hYU.symm]
  have hdegW : G'.deg W = G.deg W + 1 := by rw [hdeg_def]; simp [hXW.symm, hYW.symm, hUW.symm]
  have hdegO : ∀ v, v ≠ X → v ≠ Y → v ≠ U → v ≠ W → G'.deg v = G.deg v := fun v a b c d => by
    rw [hdeg_def]; simp [a, b, c, d]
  have hdeg4' : ∀ v, 4 ≤ G'.deg v := fun v => by
    rw [hdeg_def]; split_ifs with h1 h2 h3 h4
    · omega
    · omega
    · have := hdeg4 U; omega
    · have := hdeg4 W; omega
    · exact hdeg4 v
  have hT'_tw : ∀ d, G'.T.twin d = T.twin d := fun _ => rfl
  have hT'_v : ∀ d, G'.T.vert d = if d = d₀ then W else if d = T.twin d₀ then U else T.vert d := fun _ => rfl
  have hT'_h : ∀ d, G'.T.head d = if d = d₀ then U else if d = T.twin d₀ then W else T.head d := fun d => by
    unfold DartTri.head; rw [hT'_tw, hT'_v]
    have htw_ne : T.twin d₀ ≠ d₀ := T.twin_ne d₀
    by_cases h1 : d = d₀
    · rw [h1, if_neg htw_ne]; simp
    · by_cases h2 : d = T.twin d₀
      · rw [h2, T.twin_invol, if_pos rfl, if_neg htw_ne]; simp
      · have h3 : T.twin d ≠ d₀ := fun h => h2 (by have := congrArg T.twin h; rwa [T.twin_invol] at this)
        have h4 : T.twin d ≠ T.twin d₀ := fun h => h1 (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
        simp [h1, h2, h3, h4]
  have hno_loop' : ∀ d, G'.T.vert d ≠ G'.T.head d := fun d => by
    rw [hT'_v, hT'_h]
    have htw_ne : T.twin d₀ ≠ d₀ := T.twin_ne d₀
    by_cases h1 : d = d₀
    · simp [h1, hUW.symm]
    · by_cases h2 : d = T.twin d₀
      · rw [h2, if_neg htw_ne, if_neg htw_ne]; simp [hUW]
      · simp [h1, h2]; exact hno_loop d
  have hno_par' : ∀ d₁ d₂, G'.T.vert d₁ = G'.T.vert d₂ → G'.T.head d₁ = G'.T.head d₂ → d₁ = d₂ := by
    intro d₁ d₂ hv hh
    rw [hT'_v, hT'_v] at hv; rw [hT'_h, hT'_h] at hh
    by_cases h1 : d₁ = d₀
    · rw [if_pos h1] at hv hh
      by_cases h2 : d₂ = d₀
      · exact h1.trans h2.symm
      · rw [if_neg h2] at hv hh
        by_cases h2t : d₂ = T.twin d₀
        · rw [if_pos h2t] at hv; exact absurd hv hUW.symm
        · rw [if_neg h2t] at hv hh; exact absurd (G.adj_symm ⟨d₂, hv.symm, hh.symm⟩) hnoUW
    · rw [if_neg h1] at hv hh
      by_cases h1t : d₁ = T.twin d₀
      · rw [if_pos h1t] at hv hh
        by_cases h2 : d₂ = d₀
        · rw [if_pos h2] at hv; exact absurd hv hUW
        · rw [if_neg h2] at hv hh
          by_cases h2t : d₂ = T.twin d₀
          · exact h1t.trans h2t.symm
          · rw [if_neg h2t] at hv hh; exact absurd ⟨d₂, hv.symm, hh.symm⟩ hnoUW
      · rw [if_neg h1t] at hv hh
        by_cases h2 : d₂ = d₀
        · rw [if_pos h2] at hv hh; exact absurd (G.adj_symm ⟨d₁, hv, hh⟩) hnoUW
        · rw [if_neg h2] at hv hh
          by_cases h2t : d₂ = T.twin d₀
          · rw [if_pos h2t] at hv hh; exact absurd ⟨d₁, hv, hh⟩ hnoUW
          · rw [if_neg h2t] at hv hh; exact hno_par d₁ d₂ hv hh
  have hsig : ∀ a : V → ℝ, G.sigma a = G'.sigma a + a X + a Y - a U - a W := by
    intro a
    set S := G.suppV ∪ G'.suppV ∪ {X, Y, U, W}
    have hS1 : G.suppV ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
    have hS2 : G'.suppV ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
    rw [G.sigma_eq_sum_of_supp_sub a hS1, G'.sigma_eq_sum_of_supp_sub a hS2]
    have hdiff : ∑ v ∈ S, a v * (G.defc v : ℝ) - ∑ v ∈ S, a v * (G'.defc v : ℝ) =
        ∑ v ∈ S, a v * ((G.defc v : ℝ) - (G'.defc v : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
    have hsub4 : ({X, Y, U, W} : Finset V) ⊆ S := Finset.subset_union_right
    have hsum4 : ∑ v ∈ S, a v * ((G.defc v : ℝ) - (G'.defc v : ℝ)) =
        ∑ v ∈ ({X, Y, U, W} : Finset V), a v * ((G.defc v : ℝ) - (G'.defc v : ℝ)) := by
      symm; refine Finset.sum_subset hsub4 fun v _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      unfold PlaneTri.defc; rw [hdegO v hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2]; ring
    have hval : ∑ v ∈ ({X, Y, U, W} : Finset V), a v * ((G.defc v : ℝ) - (G'.defc v : ℝ)) =
        a X + a Y - a U - a W := by
      rw [Finset.sum_insert (by simp [hXY, hXU, hXW]),
          Finset.sum_insert (by simp [hYU, hYW]),
          Finset.sum_insert (by simp [hUW]), Finset.sum_singleton]
      unfold PlaneTri.defc
      rw [hdegX, hdegY, hdegU, hdegW]
      have hX1 : (1 : ℕ) ≤ G.deg X := by omega
      have hY1 : (1 : ℕ) ≤ G.deg Y := by omega
      have cX : ((G.deg X - 1 : ℕ) : ℝ) = (G.deg X : ℝ) - 1 := by rw [Nat.cast_sub hX1]; simp
      have cY : ((G.deg Y - 1 : ℕ) : ℝ) = (G.deg Y : ℝ) - 1 := by rw [Nat.cast_sub hY1]; simp
      push_cast; rw [cX, cY]; ring
    linarith
  exact ⟨hdeg4', hno_loop', hno_par', hdegX, hdegY, hdegU, hdegW, hdegO, hsig⟩

end SimplicityAndFlips

/-! ### Part 2: General discrete rooted tree Euler-tour holonomy & shoelace formulas -/

section RootedTreeContour

variable {D V : Type*}

/-- Helper: stepping `T.rotVInv` `r` times across uncut darts in `DiskD \ Cut` preserves `.1`
and subtracts `r` from `.2`. -/
lemma rotVInv_frame_steps {T : DartTri D V} {DiskD Cut : Finset D} {frame : D → DevFrame}
    (hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut)
    (hfr_nf : ∀ d ∈ DiskD, frame (T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → d ∉ Cut → frame (T.twin d) = stepTwin (frame d))
    (d : D) :
    ∀ r : ℕ, (∀ m < r, T.rotVInv^[m] d ∈ DiskD ∧ T.twin (T.rotVInv^[m] d) ∈ DiskD ∧ T.rotVInv^[m] d ∉ Cut) →
      (frame (T.rotVInv^[r] d)).1 = (frame d).1 ∧
      (frame (T.rotVInv^[r] d)).2 = (frame d).2 - Fin.ofNat 6 r := by
  intro r
  induction r with
  | zero => intro _; exact ⟨rfl, by simp⟩
  | succ r ih =>
    intro hr
    have hprev := ih (fun m hm => hr m (by omega))
    have ⟨hrD, hrTw, hrNC⟩ := hr r (by omega)
    rw [Function.iterate_succ_apply']
    dsimp only [DartTri.rotVInv]
    rw [hfr_nf _ hrTw, hfr_tw _ hrD hrTw hrNC]
    rcases hfr : frame (T.rotVInv^[r] d) with ⟨p, k⟩
    have hp : p = (frame d).1 := by rw [← hprev.1, hfr]
    have hk : k = (frame d).2 - Fin.ofNat 6 r := by rw [← hprev.2, hfr]
    have hstep : stepNextF (stepTwin (p, k)) = (p, k - 1) := by
      unfold stepNextF stepTwin; dsimp only
      refine Prod.ext ?_ ?_
      · rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      · dsimp only; fin_cases k <;> decide
    rw [hstep, hp, hk]
    refine ⟨rfl, ?_⟩
    have hnat : Fin.ofNat 6 (r + 1) = Fin.ofNat 6 r + 1 := by
      ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
    rw [hnat, sub_add_eq_sub_sub]

/-- `T.rotVInv` preserves `T.vert`. -/
lemma vert_rotVInv (T : DartTri D V) (d : D) : T.vert (T.rotVInv d) = T.vert d := by
  have h := T.vert_rotV (T.rotVInv d); rw [T.rotV_rotVInv] at h; exact h.symm

lemma vert_rotVInv_iter (T : DartTri D V) (n : ℕ) (d : D) :
    T.vert (T.rotVInv^[n] d) = T.vert d := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', vert_rotVInv, ih]

lemma rotVInv_pow_deg (G : PlaneTri D V) (d : D) :
    G.T.rotVInv^[G.deg (G.T.vert d)] d = d := by
  have h1 : ∀ k : ℕ, ∀ x : D, G.T.rotV^[k] (G.T.rotVInv^[k] x) = x := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply' G.T.rotVInv, Function.iterate_succ_apply G.T.rotV,
          G.T.rotV_rotVInv, ih]
  have h2 : G.T.rotV^[G.deg (G.T.vert d)] (G.T.rotVInv^[G.deg (G.T.vert d)] d) = d := h1 _ d
  have h3 : G.T.rotV^[G.deg (G.T.vert d)] (G.T.rotVInv^[G.deg (G.T.vert d)] d) =
      G.T.rotVInv^[G.deg (G.T.vert d)] d := by
    have hv := vert_rotVInv_iter G.T (G.deg (G.T.vert d)) d
    simpa [hv] using G.rotV_pow_deg (G.T.rotVInv^[G.deg (G.T.vert d)] d)
  exact h3.symm.trans h2

lemma rotVInv_inj_lt (G : PlaneTri D V) (d : D) {k : ℕ} (hk0 : 0 < k) (hklt : k < G.deg (G.T.vert d)) :
    G.T.rotVInv^[k] d ≠ d := by
  intro heq
  have h1 : G.T.rotV^[k] (G.T.rotVInv^[k] d) = d := by
    clear heq hk0 hklt; induction k generalizing d with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply' G.T.rotVInv, Function.iterate_succ_apply G.T.rotV,
          G.T.rotV_rotVInv, ih]
  rw [heq] at h1
  exact G.rotV_inj_lt d k hk0 hklt h1

lemma rotVInv_trans (G : PlaneTri D V) (d₁ d₂ : D) (hv : G.T.vert d₁ = G.T.vert d₂) :
    ∃ k < G.deg (G.T.vert d₁), G.T.rotVInv^[k] d₁ = d₂ := by
  obtain ⟨r, hr, hreq⟩ := G.rotV_trans d₂ d₁ hv.symm
  rw [← hv] at hr
  refine ⟨r, hr, ?_⟩
  rw [← hreq]
  clear hreq hr hv
  induction r generalizing d₂ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' G.T.rotV, Function.iterate_succ_apply G.T.rotVInv,
        G.T.rotVInv_rotV, ih]

/-- For a simple `deg = 6`-interior dart path `P` starting with `d₀` and ending at `v`, whose
darts and twins are cut in `Cut` while ALL other darts at its interior vertices and at `v` are
uncut, `frame` along `P` and `P.map twin` satisfies:
1. `frame (P[i]) = (p_i, pathDirs G P hP hreg dir₀ i)` with `p_{i+1} = p_i + unitVec (dir_i)`.
2. `frame (T.twin (P[i])) = (EisIso.rotAround p_end (-Fin.ofNat 6 (G.deg v))).applyFrame (stepTwin (frame (P[i])))`.
3. `∑_{e ∈ P} (dartShoelace (frame e) + dartShoelace (frame (T.twin e))) =
     pathShoelace_arm = eCross p_end (eSub (rotEis k_v (eSub p_start p_end)) (eSub p_start p_end))`. -/
lemma single_arm_frame_and_shoelace {G : PlaneTri D V} {DiskD Cut : Finset D} {frame : D → DevFrame}
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hfr_nf : ∀ d ∈ DiskD, frame (G.T.nextF d) = stepNextF (frame d))
    (hfr_tw : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD → d ∉ Cut → frame (G.T.twin d) = stepTwin (frame d))
    {P : List D} (hP : DartPath G.T P)
    (hreg : ∀ i : Fin (P.length - 1), G.deg (G.T.vert (P[i.val + 1]'(by omega))) = 6)
    (hP_in : ∀ e ∈ P, e ∈ DiskD ∧ G.T.twin e ∈ DiskD)
    (hP_vert_int : ∀ i : Fin (P.length - 1), ∀ x : D,
      G.T.vert x = G.T.vert (P[i.val + 1]'(by omega)) → x ∈ DiskD ∧ G.T.twin x ∈ DiskD)
    (hP_end_int : ∀ x : D, G.T.vert x = dartPathEnd G.T P hP.1 → x ∈ DiskD ∧ G.T.twin x ∈ DiskD)
    -- Only `P[i]` and `twin P[i-1]` are in `Cut` at each interior vertex of `P`, and only `twin P.last` at `v_end`:
    (hP_int_only : ∀ i : Fin (P.length - 1), ∀ x : D,
      G.T.vert x = G.T.vert (P[i.val + 1]'(by omega)) → x ∈ Cut →
      x = G.T.twin (P[i.val]'(by omega)) ∨ x = P[i.val + 1]'(by omega))
    (hP_end_only : ∀ x : D, G.T.vert x = dartPathEnd G.T P hP.1 → x ∈ Cut →
      x = G.T.twin (P.getLast hP.1)) :
    let d₀ := P[0]'(List.length_pos_of_ne_nil hP.1)
    let p₀ := (frame d₀).1
    let dir₀ := (frame d₀).2
    let Δ := ∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i)
    let p_end := eAdd p₀ Δ
    let k_end := -Fin.ofNat 6 (G.deg (dartPathEnd G.T P hP.1))
    let g_end := EisIso.rotAround p_end k_end
    (∀ i : Fin P.length,
      (frame (P[i.val]'i.isLt)).2 = pathDirs G P hP hreg dir₀ i ∧
      (∀ hi : i.val + 1 < P.length,
        (frame (P[i.val + 1]'hi)).1 = eAdd (frame (P[i.val]'i.isLt)).1 (unitVec (frame (P[i.val]'i.isLt)).2))) ∧
    ((stepTwin (frame (P.getLast hP.1))).1 = p_end) ∧
    (∀ i : Fin P.length,
      frame (G.T.twin (P[i.val]'i.isLt)) = g_end.applyFrame (stepTwin (frame (P[i.val]'i.isLt)))) ∧
    ((P.map (fun e => dartShoelace (frame e))).sum +
     ((P.map G.T.twin).map (fun e => dartShoelace (frame e))).sum =
     eCross p_end (eSub (rotEis k_end (eSub p₀ p_end)) (eSub p₀ p_end))) := by
  dsimp only
  set T := G.T
  set d₀ := P[0]'(List.length_pos_of_ne_nil hP.1)
  set p₀ := (frame d₀).1
  set dir₀ := (frame d₀).2
  set v_end := dartPathEnd T P hP.1
  set k_end := -Fin.ofNat 6 (G.deg v_end)
  -- Helper: stepping from `P[i]` to `P[i+1]` at interior regular vertex `u = vert P[i+1]`:
  have hstep_fwd : ∀ i : Fin (P.length - 1),
      (frame (P[i.val + 1]'(by omega))).1 = eAdd (frame (P[i.val]'(by omega))).1 (unitVec (frame (P[i.val]'(by omega))).2) ∧
      (frame (P[i.val + 1]'(by omega))).2 = (frame (P[i.val]'(by omega))).2 + 3 +
        regRotIdx G (P[i.val]'(by omega)) (P[i.val + 1]'(by omega)) (hP.2 i) (hreg i) := by
    intro i
    set e₁ := P[i.val]'(by omega)
    set e₂ := P[i.val + 1]'(by omega)
    set k := regRotIdx G e₁ e₂ (hP.2 i) (hreg i)
    have hk_spec : T.rotV^[k.val] (T.twin e₁) = e₂ := regRotIdx_spec G e₁ e₂ (hP.2 i) (hreg i)
    have hdeg_tw : G.deg (T.vert (T.twin e₁)) = 6 := by
      change G.deg (T.head e₁) = 6; rw [hP.2 i]; exact hreg i
    -- Note `e₂ ≠ T.twin e₁`? If `k.val = 0`, `e₂ = T.twin e₁` — Wait: can `k = 0`?
    -- Actually if `k.val = 0`, wait: `T.rotVInv^[6 - k.val] (T.twin e₁) = e₂`!
    -- Wait: what if `k.val = 0` (`e₂ = T.twin e₁`)? We only use `single_arm` on simple paths (where `k ≠ 0`!),
    -- OR check: `k.val = 0` means `P[i+1] = twin P[i]`, wait: let's check if `k = 0` can happen without `Nodup`!
    -- For `k = 0`: `T.rotVInv^[6] (T.twin e₁) = T.twin e₁ = e₂`, and `T.nextF e₁ = T.rotVInv (T.twin e₁)` goes `5` steps to `T.twin e₁`!
    -- WAIT: for `k = 0`, `frame (T.twin e₁)` STILL has `.1 = (frame (T.nextF e₁)).1` and `.2 = (frame (T.nextF e₁)).2 - 5 = (frame e₁).2 + 3 + 0`!
    -- CHECK THAT!!
    -- For ANY `k : Fin 6`:
    -- Let `r : ℕ := if k.val = 0 then 5 else 5 - k.val`? NO!
    -- `T.nextF e₁ = T.rotVInv^[1] (T.twin e₁)`!
    -- `T.rotVInv^[6 - k.val] (T.twin e₁) = e₂` (if `k.val > 0`), and `T.rotVInv^[6] (T.twin e₁) = e₂` (if `k.val = 0`)!
    -- So from `T.nextF e₁ = T.rotVInv^[1] (T.twin e₁)`, we take `r := (if k.val = 0 then 5 else 5 - k.val)` steps of `T.rotVInv`!
    -- Check `r` for `k = 1..5`: `1 + (5 - k) = 6 - k`, and `T.rotVInv^[6 - k] (T.twin e₁) = T.rotV^[k] (T.twin e₁) = e₂`!
    -- Check the intermediate darts `m < r`: `T.rotVInv^[m] (T.nextF e₁) = T.rotVInv^[m + 1] (T.twin e₁)` with `1 ≤ m + 1 < 6 - k` (or `< 6` if `k = 0`),
    -- so it is NEITHER `T.twin e₁` (index `0`) NOR `e₂` (index `6 - k` or `0`), hence `∉ Cut` by `hP_int_only`!!
    let r : ℕ := if k.val = 0 then 5 else 5 - k.val
    have hnf_eq : T.nextF e₁ = T.rotVInv (T.twin e₁) := by unfold DartTri.rotVInv; rw [T.twin_invol]
    have hreach_e2 : T.rotVInv^[r] (T.nextF e₁) = e₂ := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv r (T.twin e₁)]
      have hpow6 : T.rotVInv^[6] (T.twin e₁) = T.twin e₁ := by rw [← hdeg_tw]; exact rotVInv_pow_deg G (T.twin e₁)
      by_cases hk0 : k.val = 0
      · have hr5 : r = 5 := if_pos hk0
        rw [hr5, hpow6]; rw [hk0, Function.iterate_zero, id_eq] at hk_spec; exact hk_spec
      · have hr_eq : r.succ = 6 - k.val := by dsimp only [r]; rw [if_neg hk0]; omega
        rw [hr_eq, ← hk_spec]
        have hcomp : ∀ n : ℕ, T.rotV^[n] (T.rotVInv^[n] (T.twin e₁)) = T.twin e₁ := fun n => by
          induction n with | zero => rfl | succ m ihm =>
            rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihm]
        have hsum : T.rotV^[k.val] (T.rotVInv^[k.val] (T.rotVInv^[6 - k.val] (T.twin e₁))) =
            T.rotVInv^[6 - k.val] (T.twin e₁) := by
          clear hk_spec hr_eq; generalize T.rotVInv^[6 - k.val] (T.twin e₁) = x
          induction k.val with | zero => rfl | succ m ihm =>
            rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, ihm]
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt k.isLt), hpow6] at hsum
        exact hsum.symm
    have huncut : ∀ m < r, T.rotVInv^[m] (T.nextF e₁) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF e₁)) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF e₁) ∉ Cut := by
      intro m hm
      have hv_eq : T.vert (T.rotVInv^[m] (T.nextF e₁)) = T.vert e₂ := by
        rw [vert_rotVInv_iter, T.vert_nextF]; exact hP.2 i
      have ⟨h1, h2⟩ := hP_vert_int i _ hv_eq
      refine ⟨h1, h2, fun hcut => ?_⟩
      have hidx : T.rotVInv^[m] (T.nextF e₁) = T.rotVInv^[m + 1] (T.twin e₁) := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin e₁)]
      rcases hP_int_only i _ hv_eq hcut with heq | heq
      · rw [hidx] at heq
        exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw]; dsimp only [r] at hm; split_ifs at hm <;> omega) heq
      · change _ = e₂ at heq
        rw [hidx, ← hreach_e2, hnf_eq, ← Function.iterate_succ_apply T.rotVInv r (T.twin e₁)] at heq
        have hdiff : T.rotVInv^[r - m] (T.twin e₁) = T.twin e₁ := by
          have h1' : T.rotV^[m + 1] (T.rotVInv^[m + 1] (T.twin e₁)) = T.rotV^[m + 1] (T.rotVInv^[r + 1] (T.twin e₁)) :=
            congrArg (T.rotV^[m + 1]) heq
          have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
            induction n with | zero => intro _; rfl | succ t iht =>
              intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
          have hsplit : T.rotVInv^[r + 1] (T.twin e₁) = T.rotVInv^[m + 1] (T.rotVInv^[r - m] (T.twin e₁)) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsplit, hcancel, hcancel] at h1'
          exact h1'.symm
        exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw]; dsimp only [r] at hm ⊢; split_ifs at hm ⊢ <;> omega) hdiff
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF e₁) r huncut
    rw [hreach_e2, hfr_nf e₁ (hP_in e₁ (List.getElem_mem _)).1] at hst
    unfold stepNextF at hst; dsimp only at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2]
    have hfin : (2 : Fin 6) - Fin.ofNat 6 r = 3 + k := by
      dsimp only [r]; generalize k = k'; fin_cases k' <;> decide
    rw [add_sub_assoc, hfin, ← add_assoc]
  -- Induction along `i : Fin P.length` to get `hdir` and `hpos`!
  have hdir_all : ∀ i : Fin P.length, (frame (P[i.val]'i.isLt)).2 = pathDirs G P hP hreg dir₀ i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact rfl
    | succ m ih =>
      rw [(hstep_fwd ⟨m, by omega⟩).2, ih (by omega), pathDirs_succ]
  have hpos_all : ∀ i : Fin P.length,
      (frame (P[i.val]'i.isLt)).1 =
        eAdd p₀ (∑ j : Fin i.val, unitVec (pathDirs G P hP hreg dir₀ ⟨j.val, by omega⟩)) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => simp [p₀, d₀, eAdd]
    | succ m ih =>
      rw [(hstep_fwd ⟨m, by omega⟩).1, ih (by omega), hdir_all ⟨m, by omega⟩, Fin.sum_univ_castSucc, eAdd_assoc]
      rfl
  have hpend : (stepTwin (frame (P.getLast hP.1))).1 =
      eAdd p₀ (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i)) := by
    have hLpos : 0 < P.length := List.length_pos_of_ne_nil hP.1
    rw [List.getLast_eq_getElem]
    unfold stepTwin; dsimp only
    rw [hpos_all ⟨P.length - 1, by omega⟩, hdir_all ⟨P.length - 1, by omega⟩, eAdd_assoc]
    congr 1
    have hsplit : ∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i) =
        (∑ j : Fin (P.length - 1), unitVec (pathDirs G P hP hreg dir₀ ⟨j.val, by omega⟩)) +
          unitVec (pathDirs G P hP hreg dir₀ ⟨P.length - 1, by omega⟩) := by
      have h := Fin.sum_univ_castSucc (n := P.length - 1)
        (fun j : Fin ((P.length - 1) + 1) => unitVec (pathDirs G P hP hreg dir₀ ⟨j.val, by omega⟩))
      refine (Finset.sum_nbij (fun i : Fin P.length => (⟨i.val, by omega⟩ : Fin ((P.length - 1) + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by simpa [Fin.ext_iff] using h)
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).trans h
    rw [hsplit]; rfl
  -- Now prove bank-2 identity `frame (twin P[i]) = g_end.applyFrame (stepTwin (frame P[i]))` by backward induction from `i = P.length - 1` down to `0`!
  set p_end := eAdd p₀ (∑ i : Fin P.length, unitVec (pathDirs G P hP hreg dir₀ i))
  set g_end := EisIso.rotAround p_end k_end
  have hbank_last : frame (T.twin (P.getLast hP.1)) = g_end.applyFrame (stepTwin (frame (P.getLast hP.1))) := by
    set eL := P.getLast hP.1
    have hnf_eq : T.nextF eL = T.rotVInv (T.twin eL) := by unfold DartTri.rotVInv; rw [T.twin_invol]
    have hdeg_pos : 1 ≤ G.deg v_end := G.deg_pos v_end
    have hreach : T.rotVInv^[G.deg v_end - 1] (T.nextF eL) = T.twin eL := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (G.deg v_end - 1) (T.twin eL),
          show (G.deg v_end - 1).succ = G.deg v_end by omega]
      exact rotVInv_pow_deg G (T.twin eL)
    have huncut : ∀ m < G.deg v_end - 1, T.rotVInv^[m] (T.nextF eL) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF eL)) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF eL) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF eL)) = v_end := by
        rw [vert_rotVInv_iter, T.vert_nextF]; rfl
      have ⟨h1, h2⟩ := hP_end_int _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have heq := hP_end_only _ hv hcut
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m (T.twin eL)] at heq
      exact rotVInv_inj_lt G (T.twin eL) (by omega) (by change m + 1 < G.deg v_end; omega) heq
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF eL) (G.deg v_end - 1) huncut
    rw [hreach, hfr_nf eL (hP_in eL (List.getLast_mem hP.1)).1] at hst
    unfold stepNextF at hst; dsimp only at hst
    have hp1 : (stepTwin (frame eL)).1 = p_end := hpend
    apply Prod.ext
    · rw [hst.1]; unfold EisIso.applyFrame; dsimp only
      change (stepTwin (frame eL)).1 = g_end.apply (stepTwin (frame eL)).1
      rw [hp1, EisIso.rotAround_apply_self]
    · rw [hst.2]; unfold EisIso.applyFrame stepTwin; dsimp only [g_end, EisIso.rotAround, k_end]
      have hfin : (2 : Fin 6) - Fin.ofNat 6 (G.deg v_end - 1) = -Fin.ofNat 6 (G.deg v_end) + 3 := by
        have h1 : Fin.ofNat 6 (G.deg v_end) = Fin.ofNat 6 (G.deg v_end - 1) + 1 := by
          ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
        rw [h1]; generalize Fin.ofNat 6 (G.deg v_end - 1) = x; fin_cases x <;> decide
      rw [add_sub_assoc, hfin]; abel
  have hbank_step : ∀ i : Fin (P.length - 1),
      frame (T.twin (P[i.val + 1]'(by omega))) = g_end.applyFrame (stepTwin (frame (P[i.val + 1]'(by omega)))) →
      frame (T.twin (P[i.val]'(by omega))) = g_end.applyFrame (stepTwin (frame (P[i.val]'(by omega)))) := by
    intro i hih
    set e₁ := P[i.val]'(by omega); set e₂ := P[i.val + 1]'(by omega)
    set k := regRotIdx G e₁ e₂ (hP.2 i) (hreg i)
    have hk_spec : T.rotV^[k.val] (T.twin e₁) = e₂ := regRotIdx_spec G e₁ e₂ (hP.2 i) (hreg i)
    have hdeg_tw : G.deg (T.vert (T.twin e₁)) = 6 := by
      change G.deg (T.head e₁) = 6; rw [hP.2 i]; exact hreg i
    by_cases hk0 : k.val = 0
    · rw [hk0, Function.iterate_zero, id_eq] at hk_spec
      have hnf_eq : T.nextF (T.twin e₂) = T.rotVInv e₂ := rfl
      have hreach : T.rotVInv^[5] (T.nextF (T.twin e₂)) = T.twin e₁ := by
        rw [hnf_eq, ← hk_spec, ← Function.iterate_succ_apply T.rotVInv 5 (T.twin e₁)]
        change T.rotVInv^[6] (T.twin e₁) = T.twin e₁
        rw [← hdeg_tw]; exact rotVInv_pow_deg G (T.twin e₁)
      have huncut : ∀ m < 5, T.rotVInv^[m] (T.nextF (T.twin e₂)) ∈ DiskD ∧
          T.twin (T.rotVInv^[m] (T.nextF (T.twin e₂))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin e₂)) ∉ Cut := by
        intro m hm
        have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin e₂))) = T.vert e₂ := by
          rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]
        have ⟨h1, h2⟩ := hP_vert_int i _ hv
        refine ⟨h1, h2, fun hcut => ?_⟩
        have hidx : T.rotVInv^[m] (T.nextF (T.twin e₂)) = T.rotVInv^[m + 1] (T.twin e₁) := by
          rw [hnf_eq, ← hk_spec, ← Function.iterate_succ_apply T.rotVInv m (T.twin e₁)]
        rcases hP_int_only i _ hv hcut with he | he
        · rw [hidx] at he; exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw]; omega) he
        · change _ = e₂ at he; rw [hidx, ← hk_spec] at he; exact rotVInv_inj_lt G (T.twin e₁) (by omega) (by rw [hdeg_tw]; omega) he
      have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin e₂)) 5 huncut
      rw [hreach, hfr_nf (T.twin e₂) (hP_in e₂ (List.getElem_mem _)).2, hih, ← g_end.applyFrame_stepNextF] at hst
      have hstep_pos : (stepNextF (stepTwin (frame e₂))).1 = (frame e₂).1 := by
        unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      have hstep_e2 : (frame e₂).1 = (stepTwin (frame e₁)).1 := (hstep_fwd i).1
      have hstep_dir : (frame e₂).2 = (stepTwin (frame e₁)).2 := by
        rw [(hstep_fwd i).2]; change (frame e₁).2 + 3 + k = (frame e₁).2 + 3; rw [show k = 0 from Fin.ext hk0, add_zero]
      have hfr_e2 : frame e₂ = stepTwin (frame e₁) := Prod.ext hstep_e2 hstep_dir
      apply Prod.ext
      · rw [hst.1]; unfold EisIso.applyFrame; dsimp only; rw [hstep_pos, hfr_e2]
      · rw [hst.2]; unfold EisIso.applyFrame stepNextF stepTwin; dsimp only
        rw [hfr_e2]; unfold stepTwin; dsimp only
        generalize (frame e₁).2 = d1; generalize g_end.rot = gr
        fin_cases d1 <;> fin_cases gr <;> decide
    · -- `1 ≤ k.val ≤ 5`: `T.rotVInv^[k.val - 1] (T.nextF (T.twin e₂)) = T.twin e₁`!
      have hnf_eq : T.nextF (T.twin e₂) = T.rotVInv e₂ := rfl
      have hreach : T.rotVInv^[k.val - 1] (T.nextF (T.twin e₂)) = T.twin e₁ := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (k.val - 1) e₂,
            show (k.val - 1).succ = k.val by omega, ← hk_spec]
        clear hk_spec hk0
        induction k.val with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply' T.rotV, Function.iterate_succ_apply T.rotVInv, T.rotVInv_rotV, ihm]
      have huncut : ∀ m < k.val - 1, T.rotVInv^[m] (T.nextF (T.twin e₂)) ∈ DiskD ∧
          T.twin (T.rotVInv^[m] (T.nextF (T.twin e₂))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin e₂)) ∉ Cut := by
        intro m hm
        have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin e₂))) = T.vert e₂ := by
          rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]
        have ⟨h1, h2⟩ := hP_vert_int i _ hv
        refine ⟨h1, h2, fun hcut => ?_⟩
        have hidx : T.rotVInv^[m] (T.nextF (T.twin e₂)) = T.rotVInv^[m + 1] e₂ := by
          rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m e₂]
        have hdeg_e2 : G.deg (T.vert e₂) = 6 := hreg i
        rcases hP_int_only i _ hv hcut with he | he
        · change _ = T.twin e₁ at he
          rw [hidx, ← hreach, hnf_eq, ← Function.iterate_succ_apply T.rotVInv (k.val - 1) e₂,
              show (k.val - 1).succ = k.val by omega] at he
          have hdiff : T.rotVInv^[k.val - (m + 1)] e₂ = e₂ := by
            have h1' := congrArg (T.rotV^[m + 1]) he
            have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
              induction n with | zero => intro _; rfl | succ t iht =>
                intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
            have hsplit_k : T.rotVInv^[k.val] e₂ = T.rotVInv^[m + 1] (T.rotVInv^[k.val - (m + 1)] e₂) := by
              rw [← Function.iterate_add_apply]; congr 1; omega
            rw [hsplit_k, hcancel, hcancel] at h1'
            exact h1'.symm
          exact rotVInv_inj_lt G e₂ (by omega) (by rw [hdeg_e2]; omega) hdiff
        · rw [hidx] at he; exact rotVInv_inj_lt G e₂ (by omega) (by rw [hdeg_e2]; omega) he
      have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin e₂)) (k.val - 1) huncut
      rw [hreach, hfr_nf (T.twin e₂) (hP_in e₂ (List.getElem_mem _)).2, hih, ← g_end.applyFrame_stepNextF] at hst
      have hstep_pos : (stepNextF (stepTwin (frame e₂))).1 = (frame e₂).1 := by
        unfold stepNextF stepTwin; dsimp only; rw [eAdd_assoc, unitVec_opp, eAdd_zero]
      have hstep_e2 : (frame e₂).1 = (stepTwin (frame e₁)).1 := (hstep_fwd i).1
      apply Prod.ext
      · rw [hst.1]; unfold EisIso.applyFrame; dsimp only; rw [hstep_pos, hstep_e2]
      · rw [hst.2]; unfold EisIso.applyFrame stepNextF stepTwin; dsimp only
        rw [(hstep_fwd i).2]
        have hfin : (k : Fin 6) + 3 + 2 - Fin.ofNat 6 (k.val - 1) = 0 := by
          generalize k = k' at hk0 ⊢
          fin_cases k'
          · exact absurd rfl hk0
          all_goals decide
        change g_end.rot + ((frame e₁).2 + 3 + k + 3 + 2) - Fin.ofNat 6 (k.val - 1) = g_end.rot + ((frame e₁).2 + 3)
        generalize (frame e₁).2 = d1; generalize g_end.rot = gr; generalize k = k' at hfin ⊢
        generalize Fin.ofNat 6 (k'.val - 1) = km at hfin ⊢
        calc gr + (d1 + 3 + k' + 3 + 2) - km
            = gr + (d1 + 3) + (k' + 3 + 2 - km) := by abel
          _ = gr + (d1 + 3) := by rw [hfin, add_zero]
  have hbank_all : ∀ i : Fin P.length,
      frame (T.twin (P[i.val]'i.isLt)) = g_end.applyFrame (stepTwin (frame (P[i.val]'i.isLt))) := by
    intro ⟨i, hi⟩
    -- Induct on `d := P.length - 1 - i`!
    suffices ∀ d : ℕ, ∀ j : ℕ, (hj : j < P.length) → P.length - 1 - j = d →
        frame (T.twin (P[j]'hj)) = g_end.applyFrame (stepTwin (frame (P[j]'hj))) from
      this (P.length - 1 - i) i hi rfl
    intro d; induction d with
    | zero =>
      intro j hj hdj
      have hlast : P[j]'hj = P.getLast hP.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast]; exact hbank_last
    | succ d ih =>
      intro j hj hdj
      exact hbank_step ⟨j, by omega⟩ (ih (j + 1) (by omega) (by omega))
  -- Finally, evaluate the two banks' shoelace sum using `terminal_arm_shoelace`!
  have hlink : ∀ i : Fin (P.length - 1),
      (stepTwin (frame (P[i.val]'(by omega)))).1 = (frame (P[i.val + 1]'(by omega))).1 :=
    fun i => (hstep_fwd i).1.symm
  have hsum1 : (P.map (fun e => dartShoelace (frame e))).sum =
      pathShoelace (P.map (fun e => (frame e).1) ++ [p_end]) := by
    have hgen : ∀ (l : List D) (hlne : l ≠ []),
        (∀ i : Fin (l.length - 1), (stepTwin (frame (l[i.val]'(by omega)))).1 = (frame (l[i.val + 1]'(by omega))).1) →
        (stepTwin (frame (l.getLast hlne))).1 = p_end →
        (l.map (fun e => dartShoelace (frame e))).sum = pathShoelace (l.map (fun e => (frame e).1) ++ [p_end]) := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons e es ih =>
        intro _ hlk hlt'
        cases es with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.sum_cons, List.sum_nil, add_zero, pathShoelace]
          unfold dartShoelace; rw [show eAdd (frame e).1 (unitVec (frame e).2) = p_end from hlt']
        | cons e' es' =>
          have hnx : eAdd (frame e).1 (unitVec (frame e).2) = (frame e').1 := hlk ⟨0, by simp⟩
          change dartShoelace (frame e) + ((e' :: es').map (fun e => dartShoelace (frame e))).sum =
            eCross (frame e).1 (frame e').1 + pathShoelace ((e' :: es').map (fun e => (frame e).1) ++ [p_end])
          rw [ih (List.cons_ne_nil _ _) (fun ⟨j, hj⟩ => hlk ⟨j + 1, by simp at hj ⊢; omega⟩) (by simpa using hlt')]
          unfold dartShoelace; rw [hnx]
    exact hgen P hP.1 hlink hpend
  have hsum2 : ((P.map T.twin).map (fun e => dartShoelace (frame e))).sum =
      pathShoelace ((P.map (fun e => (frame e).1) ++ [p_end]).reverse.map g_end.apply) := by
    have hbk_mem : ∀ e ∈ P, frame (T.twin e) = g_end.applyFrame (stepTwin (frame e)) := by
      intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; exact hbank_all ⟨j, hj⟩
    have hgen : ∀ (l : List D) (hlne : l ≠ []),
        (∀ e ∈ l, frame (T.twin e) = g_end.applyFrame (stepTwin (frame e))) →
        (∀ i : Fin (l.length - 1), (stepTwin (frame (l[i.val]'(by omega)))).1 = (frame (l[i.val + 1]'(by omega))).1) →
        (stepTwin (frame (l.getLast hlne))).1 = p_end →
        ((l.map T.twin).map (fun e => dartShoelace (frame e))).sum =
          pathShoelace ((l.map (fun e => (frame e).1) ++ [p_end]).reverse.map g_end.apply) := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons e es ih =>
        intro _ hbk hlk hlt'
        have he_tw : dartShoelace (frame (T.twin e)) = eCross (g_end.apply (stepTwin (frame e)).1) (g_end.apply (frame e).1) := by
          rw [hbk e List.mem_cons_self]; unfold dartShoelace EisIso.applyFrame
          have hhead : eAdd (g_end.apply (stepTwin (frame e)).1) (unitVec (g_end.rot + (stepTwin (frame e)).2)) =
              g_end.apply (frame e).1 := by
            have h1 := g_end.applyFrame_stepTwin (stepTwin (frame e)); rw [stepTwin_invol] at h1
            exact congrArg Prod.fst h1.symm
          rw [hhead]
        cases es with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.sum_cons, List.sum_nil, add_zero, List.reverse_cons, List.reverse_nil, pathShoelace]
          rw [he_tw, show (stepTwin (frame e)).1 = p_end from hlt']
        | cons e' es' =>
          have hnx : (stepTwin (frame e)).1 = (frame e').1 := hlk ⟨0, by simp⟩
          set L := (((e' :: es').map (fun d => (frame d).1) ++ [p_end]).reverse.map g_end.apply)
          have hL_ne : L ≠ [] := by simp [L]
          have hL_eq : L.dropLast ++ [L.getLast hL_ne] = L := List.dropLast_append_getLast hL_ne
          have hlast_eq : L.getLast hL_ne = g_end.apply (frame e').1 := by
            have h1 := List.getLast?_eq_some_getLast hL_ne
            have h2 : L.getLast? = some (g_end.apply (frame e').1) := by
              simp only [L, List.getLast?_map, List.getLast?_reverse, List.map_cons,
                List.cons_append, List.head?_cons, Option.map_some]
            exact Option.some.inj (h1.symm.trans h2)
          rw [hlast_eq] at hL_eq
          have hrev_split : ((e :: e' :: es').map (fun d => (frame d).1) ++ [p_end]).reverse.map g_end.apply =
              L ++ [g_end.apply (frame e).1] := by simp [L, List.reverse_cons, List.map_append]
          rw [hrev_split, ← hL_eq,
              show (L.dropLast ++ [g_end.apply (frame e').1]) ++ [g_end.apply (frame e).1] =
                L.dropLast ++ g_end.apply (frame e').1 :: [g_end.apply (frame e).1] by simp,
              pathShoelace_append_cons, hL_eq]
          simp only [pathShoelace, add_zero]
          change dartShoelace (frame (T.twin e)) + (((e' :: es').map T.twin).map (fun e => dartShoelace (frame e))).sum =
            pathShoelace L + eCross (g_end.apply (frame e').1) (g_end.apply (frame e).1)
          rw [ih (List.cons_ne_nil _ _) (fun d hd => hbk d (List.mem_cons_of_mem e hd))
                (fun ⟨j, hj⟩ => hlk ⟨j + 1, by simp at hj ⊢; omega⟩) (by simpa using hlt'), he_tw, hnx]; ring
    exact hgen P hP.1 hbk_mem hlink hpend
  have hpts_cons : ∃ rest : List Eis, P.map (fun e => (frame e).1) ++ [p_end] = p₀ :: rest ∧
      (p₀ :: rest).getLast (List.cons_ne_nil _ _) = p_end := by
    cases hPl : P with
    | nil => exact absurd hPl hP.1
    | cons e₀ es =>
      have hp0' : (frame e₀).1 = p₀ := by simp [p₀, d₀, hPl]
      exact ⟨es.map (fun e => (frame e).1) ++ [p_end], by simp [hp0'], by simp⟩
  obtain ⟨rest, hpts_eq, hpts_last⟩ := hpts_cons
  refine ⟨fun i => ⟨hdir_all i, fun hi => (hstep_fwd ⟨i.val, by omega⟩).1⟩, hpend, hbank_all, ?_⟩
  rw [hsum1, hsum2, hpts_eq]
  have hta := terminal_arm_shoelace k_end p₀ rest
  dsimp only at hta; rw [hpts_last] at hta; exact hta

set_option maxHeartbeats 800000 in
/-- **Master 2-Arm Star Contour Theorem** (Lemma 6.1 `concentrated`, Lemma 8.1 `nine`):
for ANY `G : HomotopyDiskPlane D V` with 3 exceptional vertices `{O, v₁, v₂}` and two simple
vertex-disjoint (except at `O`) regular-interior dart paths `P₁ : O → v₁`, `P₂ : O → v₂` with
distinct initial darts at `O`, the developed displacements `a₁, a₂ : Eis` satisfy:
1. `eNormSq (a₁ - rotEis k₁ a₁) = eNormSq (a₂ - rotEis k₂ a₂)` (equal opposite chord lengths),
2. `-eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) = -2` (exact area `2`),
where `k_i = -Fin.ofNat 6 (G.deg v_i)`. -/
theorem two_star_contour_eq (G : HomotopyDiskPlane D V)
    (O v₁ v₂ : V) (hOv1 : O ≠ v₁) (hOv2 : O ≠ v₂) (hv12 : v₁ ≠ v₂)
    (honly : ∀ v : V, G.deg v ≠ 6 → v = O ∨ v = v₁ ∨ v = v₂)
    (P₁ P₂ : List D) (hP₁ : DartPath G.T P₁) (hP₂ : DartPath G.T P₂)
    (hP₁_s : dartPathStart G.T P₁ hP₁.1 = O) (hP₁_e : dartPathEnd G.T P₁ hP₁.1 = v₁)
    (hP₂_s : dartPathStart G.T P₂ hP₂.1 = O) (hP₂_e : dartPathEnd G.T P₂ hP₂.1 = v₂)
    (hP₁_nod : (P₁.map G.T.vert).Nodup) (hP₂_nod : (P₂.map G.T.vert).Nodup)
    (hP₁_no_end : ∀ e ∈ P₁, G.T.vert e ≠ v₁) (hP₂_no_end : ∀ e ∈ P₂, G.T.vert e ≠ v₂)
    (hP₁_reg : ∀ i : Fin (P₁.length - 1), G.deg (G.T.vert (P₁[i.val + 1]'(by omega))) = 6)
    (hP₂_reg : ∀ i : Fin (P₂.length - 1), G.deg (G.T.vert (P₂[i.val + 1]'(by omega))) = 6)
    (hdisj_int : ∀ x, x ∈ (P₁.map G.T.vert).tail ∨ x = v₁ → x ∉ (P₂.map G.T.vert).tail ∧ x ≠ v₂)
    (hinit_ne : P₁[0]'(List.length_pos_of_ne_nil hP₁.1) ≠ P₂[0]'(List.length_pos_of_ne_nil hP₂.1)) :
    ∃ (r12 : ℕ) (dir₁ : Fin 6),
      0 < r12 ∧ r12 < G.deg O ∧
      G.T.rotVInv^[r12] (P₁[0]'(List.length_pos_of_ne_nil hP₁.1)) =
        P₂[0]'(List.length_pos_of_ne_nil hP₂.1) ∧
      let k₁ := -Fin.ofNat 6 (G.deg v₁)
      let k₂ := -Fin.ofNat 6 (G.deg v₂)
      let dir₂ := dir₁ + k₁ - Fin.ofNat 6 r12
      let a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg dir₁ i)
      let a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg dir₂ i)
      eAdd (eSub a₁ (rotEis k₁ a₁)) (eSub a₂ (rotEis k₂ a₂)) = (0, 0) ∧
      eNormSq (eSub a₁ (rotEis k₁ a₁)) = eNormSq (eSub a₂ (rotEis k₂ a₂)) ∧
      -eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂) = -2 := by
  set T := G.T
  set d₁ := P₁[0]'(List.length_pos_of_ne_nil hP₁.1)
  set d₂ := P₂[0]'(List.length_pos_of_ne_nil hP₂.1)
  -- Helper: vertices of a simple path `P` are `{O} ∪ (P.map vert).tail ∪ {v_end}`:
  have hP_verts : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (v : V) (he : dartPathEnd T P hP.1 = v),
      ∀ e ∈ P, (T.vert e = O ∨ T.vert e ∈ (P.map T.vert).tail) ∧
               (T.head e ∈ (P.map T.vert).tail ∨ T.head e = v) := by
    intro P hP hs v he e hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    constructor
    · by_cases hi0 : i = 0
      · left; subst hi0; exact hs
      · right
        have hlen : i - 1 < (P.map T.vert).tail.length := by simp; omega
        have : (P.map T.vert).tail[i - 1]'hlen = T.vert (P[i]'hi) := by
          rw [List.getElem_tail, List.getElem_map]; congr 2; omega
        rw [← this]; exact List.getElem_mem hlen
    · by_cases hil : i + 1 < P.length
      · left; rw [hP.2 ⟨i, by omega⟩]
        have hlen : i < (P.map T.vert).tail.length := by simp; omega
        have : (P.map T.vert).tail[i]'hlen = T.vert (P[i + 1]'hil) := by
          rw [List.getElem_tail, List.getElem_map]
        rw [← this]; exact List.getElem_mem hlen
      · right; rw [show P[i]'hi = P.getLast hP.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact he
  -- Build `Cut := (P₁.toFinset ∪ P₁.toFinset.image T.twin) ∪ (P₂.toFinset ∪ P₂.toFinset.image T.twin)` and `V_T`:
  let V₁_set : Finset V := (P₁.map T.vert).toFinset ∪ {v₁}
  let V₂_set : Finset V := (P₂.map T.vert).toFinset ∪ {v₂}
  let V_T : Finset V := V₁_set ∪ V₂_set
  let C₁ : Finset D := P₁.toFinset ∪ P₁.toFinset.image T.twin
  let C₂ : Finset D := P₂.toFinset ∪ P₂.toFinset.image T.twin
  let Cut : Finset D := C₁ ∪ C₂
  have hO_ne_tail1 : ∀ x ∈ (P₁.map T.vert).tail, x ≠ O := fun x hx heq => by
    rw [heq] at hx
    cases h1 : P₁ with
    | nil => exact hP₁.1 h1
    | cons a as =>
      rw [h1, List.map_cons, List.tail_cons] at hx
      rw [h1, List.map_cons, List.nodup_cons] at hP₁_nod
      have haO : T.vert a = O := by simpa [dartPathStart, h1] using hP₁_s
      exact hP₁_nod.1 (haO ▸ hx)
  have hO_ne_tail2 : ∀ x ∈ (P₂.map T.vert).tail, x ≠ O := fun x hx heq => by
    rw [heq] at hx
    cases h2 : P₂ with
    | nil => exact hP₂.1 h2
    | cons a as =>
      rw [h2, List.map_cons, List.tail_cons] at hx
      rw [h2, List.map_cons, List.nodup_cons] at hP₂_nod
      have haO : T.vert a = O := by simpa [dartPathStart, h2] using hP₂_s
      exact hP₂_nod.1 (haO ▸ hx)
  -- Vertex disjointness of `P₁ \ {O}` and `P₂ \ {O}` ⇒ `IsForestDarts T Cut` (using signed tree index `idx : V → ℤ`, positive on `P₁`, negative on `P₂`, `0` at `O`!):
  have hforest : IsForestDarts T Cut := by
    let idx1 (k : ℕ) : V := if hk : k < P₁.length then T.vert (P₁[k]'hk) else v₁
    let idx2 (k : ℕ) : V := if hk : k < P₂.length then T.vert (P₂[k]'hk) else v₂
    have hv_of_int : ∀ x : V, (∃ k ≤ P₁.length, x = idx1 k) ∨ (∃ k ≤ P₂.length, x = idx2 k) →
        ∃ z : ℤ, (- (P₂.length : ℤ) ≤ z ∧ z ≤ (P₁.length : ℤ)) ∧
          (if 0 ≤ z then idx1 z.toNat = x else idx2 (-z).toNat = x) := by
      intro x hx; rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨(k : ℤ), ⟨by omega, by omega⟩, by simp⟩
      · by_cases hk0 : k = 0
        · subst hk0; refine ⟨0, ⟨by omega, by omega⟩, ?_⟩
          simp only [le_refl, ↓reduceIte, Int.toNat_zero, idx1, idx2,
            List.length_pos_of_ne_nil hP₁.1, List.length_pos_of_ne_nil hP₂.1, ↓reduceDIte]
          exact hP₁_s.trans hP₂_s.symm
        · refine ⟨-(k : ℤ), ⟨by omega, by omega⟩, ?_⟩
          have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
          simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]
    have hpos_inj : ∀ a b : ℤ, -(P₂.length : ℤ) ≤ a → a ≤ P₁.length →
        -(P₂.length : ℤ) ≤ b → b ≤ P₁.length →
        (if 0 ≤ a then idx1 a.toNat else idx2 (-a).toNat) =
        (if 0 ≤ b then idx1 b.toNat else idx2 (-b).toNat) → a = b := by
      intro a b ha1 ha2 hb1 hb2 heq
      have h1_inj : ∀ i j : ℕ, i ≤ P₁.length → j ≤ P₁.length → idx1 i = idx1 j → i = j := by
        intro i j hi hj h; dsimp only [idx1] at h
        by_cases h1 : i < P₁.length <;> by_cases h2 : j < P₁.length
        · simp only [h1, h2, ↓reduceDIte] at h
          have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
          exact congrArg Fin.val (hinj (a₁ := ⟨i, by simp [h1]⟩) (a₂ := ⟨j, by simp [h2]⟩) (by simpa using h))
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h (hP₁_no_end _ (List.getElem_mem h1))
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h.symm (hP₁_no_end _ (List.getElem_mem h2))
        · omega
      have h2_inj : ∀ i j : ℕ, i ≤ P₂.length → j ≤ P₂.length → idx2 i = idx2 j → i = j := by
        intro i j hi hj h; dsimp only [idx2] at h
        by_cases h1 : i < P₂.length <;> by_cases h2 : j < P₂.length
        · simp only [h1, h2, ↓reduceDIte] at h
          have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
          exact congrArg Fin.val (hinj (a₁ := ⟨i, by simp [h1]⟩) (a₂ := ⟨j, by simp [h2]⟩) (by simpa using h))
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h (hP₂_no_end _ (List.getElem_mem h1))
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h.symm (hP₂_no_end _ (List.getElem_mem h2))
        · omega
      have h12_disj : ∀ i j : ℕ, 1 ≤ i → i ≤ P₁.length → 1 ≤ j → j ≤ P₂.length → idx1 i ≠ idx2 j := by
        intro i j hi1 hi2 hj1 hj2 h
        have hm1 : idx1 i ∈ (P₁.map T.vert).tail ∨ idx1 i = v₁ := by
          dsimp only [idx1]; by_cases hlt : i < P₁.length
          · simp only [hlt, ↓reduceDIte]; left
            have hl : i - 1 < (P₁.map T.vert).tail.length := by simp; omega
            have : (P₁.map T.vert).tail[i - 1]'hl = T.vert (P₁[i]'hlt) := by rw [List.getElem_tail, List.getElem_map]; congr 2; omega
            rw [← this]; exact List.getElem_mem hl
          · simp only [hlt, ↓reduceDIte]; exact Or.inr trivial
        have hm2 : idx2 j ∈ (P₂.map T.vert).tail ∨ idx2 j = v₂ := by
          dsimp only [idx2]; by_cases hlt : j < P₂.length
          · simp only [hlt, ↓reduceDIte]; left
            have hl : j - 1 < (P₂.map T.vert).tail.length := by simp; omega
            have : (P₂.map T.vert).tail[j - 1]'hl = T.vert (P₂[j]'hlt) := by rw [List.getElem_tail, List.getElem_map]; congr 2; omega
            rw [← this]; exact List.getElem_mem hl
          · simp only [hlt, ↓reduceDIte]; exact Or.inr trivial
        have hd := hdisj_int (idx1 i) hm1
        rw [h] at hd; rcases hm2 with h' | h' <;> [exact hd.1 h'; exact hd.2 h']
      by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
      · simp only [ha0, hb0, ↓reduceIte] at heq
        have := h1_inj a.toNat b.toNat (by omega) (by omega) heq; omega
      · simp only [ha0, hb0, ↓reduceIte] at heq
        by_cases ha_eq0 : a = 0
        · subst ha_eq0; simp only [Int.toNat_zero, idx1, List.length_pos_of_ne_nil hP₁.1, ↓reduceDIte] at heq
          have : idx2 0 = idx2 (-b).toNat := by
            simp only [idx2, List.length_pos_of_ne_nil hP₂.1, ↓reduceDIte]
            exact hP₂_s.trans (hP₁_s.symm.trans heq)
          have := h2_inj 0 (-b).toNat (by omega) (by omega) this; omega
        · exact absurd heq (h12_disj a.toNat (-b).toNat (by omega) (by omega) (by omega) (by omega))
      · simp only [ha0, hb0, ↓reduceIte] at heq
        by_cases hb_eq0 : b = 0
        · subst hb_eq0; simp only [Int.toNat_zero, idx1, List.length_pos_of_ne_nil hP₁.1, ↓reduceDIte] at heq
          have : idx2 0 = idx2 (-a).toNat := by
            simp only [idx2, List.length_pos_of_ne_nil hP₂.1, ↓reduceDIte]
            exact hP₂_s.trans (hP₁_s.symm.trans heq.symm)
          have := h2_inj 0 (-a).toNat (by omega) (by omega) this; omega
        · exact absurd heq.symm (h12_disj b.toNat (-a).toNat (by omega) (by omega) (by omega) (by omega))
      · simp only [ha0, hb0, ↓reduceIte] at heq
        have := h2_inj (-a).toNat (-b).toNat (by omega) (by omega) heq; omega
    -- Now every dart `d ∈ Cut` steps `z` by `+1` or `-1` (uniquely determining the dart!), so a max `z` in any closed walk must backtrack!
    let vtx (z : ℤ) : V := if 0 ≤ z then idx1 z.toNat else idx2 (-z).toNat
    let edgeDart (z : ℤ) : D :=
      if h1 : 0 ≤ z ∧ z < P₁.length then P₁[z.toNat]'(by omega)
      else if h2 : -(P₂.length : ℤ) ≤ z ∧ z < 0 then T.twin (P₂[(-z).toNat - 1]'(by omega))
      else d₁
    have hstep_cut : ∀ d ∈ Cut, ∃ z : ℤ, -(P₂.length : ℤ) ≤ z ∧ z < P₁.length ∧
        ((T.vert d = vtx z ∧ T.head d = vtx (z + 1) ∧ d = edgeDart z) ∨
         (T.vert d = vtx (z + 1) ∧ T.head d = vtx z ∧ d = T.twin (edgeDart z))) := by
      intro d hd
      have hhead1 : ∀ k (hk : k < P₁.length), T.head (P₁[k]'hk) = idx1 (k + 1) := fun k hk => by
        dsimp only [idx1]; by_cases hlt : k + 1 < P₁.length
        · simp only [hlt, ↓reduceDIte]; exact hP₁.2 ⟨k, by omega⟩
        · simp only [hlt, ↓reduceDIte]; rw [show P₁[k]'hk = P₁.getLast hP₁.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hP₁_e
      have hhead2 : ∀ k (hk : k < P₂.length), T.head (P₂[k]'hk) = idx2 (k + 1) := fun k hk => by
        dsimp only [idx2]; by_cases hlt : k + 1 < P₂.length
        · simp only [hlt, ↓reduceDIte]; exact hP₂.2 ⟨k, by omega⟩
        · simp only [hlt, ↓reduceDIte]; rw [show P₂[k]'hk = P₂.getLast hP₂.1 by rw [List.getLast_eq_getElem]; congr 1; omega]; exact hP₂_e
      have hvtx0 : vtx 0 = idx2 0 := by
        simp only [vtx, le_refl, ↓reduceIte, Int.toNat_zero, idx1, idx2,
          List.length_pos_of_ne_nil hP₁.1, List.length_pos_of_ne_nil hP₂.1, ↓reduceDIte]
        exact hP₁_s.trans hP₂_s.symm
      rcases Finset.mem_union.mp hd with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1a)
          have hp1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
          have h1c : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < P₁.length := ⟨by omega, by omega⟩
          refine ⟨(k : ℤ), by omega, by omega, Or.inl ⟨?_, ?_, ?_⟩⟩
          · simp [vtx, idx1, hk]
          · simp only [vtx, hp1, ↓reduceIte, show ((k : ℤ) + 1).toNat = k + 1 by omega]; exact hhead1 k hk
          · simp [edgeDart, h1c]
        · rcases Finset.mem_image.mp h1b with ⟨e, he, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
          have hp1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
          have h1c : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < P₁.length := ⟨by omega, by omega⟩
          refine ⟨(k : ℤ), by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
          · simp only [vtx, hp1, ↓reduceIte, show ((k : ℤ) + 1).toNat = k + 1 by omega]; exact hhead1 k hk
          · unfold DartTri.head; rw [T.twin_invol]; simp [vtx, idx1, hk]
          · simp [edgeDart, h1c]
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2a)
          have h1c : ¬ ((0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < P₁.length) := by omega
          have h2c : -(P₂.length : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < 0 := by omega
          refine ⟨-((k + 1 : ℕ) : ℤ), by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
          · by_cases hk0 : k = 0
            · subst hk0; simp only [zero_add, Nat.cast_one, neg_add_cancel, hvtx0, idx2, hk, ↓reduceDIte]
            · have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) + 1 := by omega
              simp only [vtx, hneg, ↓reduceIte, show -(-((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega, Int.toNat_natCast, idx2, hk, ↓reduceDIte]
          · have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
            simp only [vtx, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]; exact hhead2 k hk
          · dsimp only [edgeDart]; rw [dif_neg h1c, dif_pos h2c, T.twin_invol]; congr 1
        · rcases Finset.mem_image.mp h2b with ⟨e, he, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
          have h1c : ¬ ((0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < P₁.length) := by omega
          have h2c : -(P₂.length : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < 0 := by omega
          refine ⟨-((k + 1 : ℕ) : ℤ), by omega, by omega, Or.inl ⟨?_, ?_, ?_⟩⟩
          · have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
            simp only [vtx, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]; exact hhead2 k hk
          · unfold DartTri.head; rw [T.twin_invol]
            by_cases hk0 : k = 0
            · subst hk0; simp only [zero_add, Nat.cast_one, neg_add_cancel, hvtx0, idx2, hk, ↓reduceDIte]
            · have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) + 1 := by omega
              simp only [vtx, hneg, ↓reduceIte, show -(-((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega, Int.toNat_natCast, idx2, hk, ↓reduceDIte]
          · dsimp only [edgeDart]; rw [dif_neg h1c, dif_pos h2c]; congr 2
    intro L hLne hLin hLch hLnb
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
    have hz_ex : ∀ i : Fin L.length, ∃ z : ℤ, -(P₂.length : ℤ) ≤ z ∧ z ≤ P₁.length ∧ vtx z = T.vert L[i] := fun i => by
      obtain ⟨z, hz1, hz2, h | h⟩ := hstep_cut L[i] (hLin _ (List.getElem_mem _))
      · exact ⟨z, hz1, by omega, h.1.symm⟩
      · exact ⟨z + 1, by omega, by omega, h.1.symm⟩
    let Z : Fin L.length → ℤ := fun i => (hz_ex i).choose
    have hZ_lo : ∀ i, -(P₂.length : ℤ) ≤ Z i := fun i => (hz_ex i).choose_spec.1
    have hZ_hi : ∀ i, Z i ≤ P₁.length := fun i => (hz_ex i).choose_spec.2.1
    have hZ_v : ∀ i, vtx (Z i) = T.vert L[i] := fun i => (hz_ex i).choose_spec.2.2
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length)) Z ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
    let iprev : Fin L.length := ⟨(imax.val + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hnext_iprev : (iprev.val + 1) % L.length = imax.val := by
      dsimp only [iprev]; have hlt := imax.isLt
      by_cases h0 : imax.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
            Nat.sub_add_cancel (by omega : 1 ≤ L.length), Nat.mod_self]
      · rw [show imax.val + L.length - 1 = (imax.val - 1) + L.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : imax.val - 1 < L.length),
            Nat.sub_add_cancel (by omega : 1 ≤ imax.val), Nat.mod_eq_of_lt hlt]
    let inext : Fin L.length := ⟨(imax.val + 1) % L.length, Nat.mod_lt _ hLpos⟩
    have hle_prev : Z iprev ≤ Z imax := himax iprev (Finset.mem_univ _)
    have hle_next : Z inext ≤ Z imax := himax inext (Finset.mem_univ _)
    obtain ⟨z₁, hz1a, hz1b, hc₁⟩ := hstep_cut L[iprev] (hLin _ (List.getElem_mem _))
    have hhd_iprev : T.head L[iprev] = vtx (Z imax) := by
      rw [hZ_v imax]; have := hLch iprev
      rwa [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ _) = L[imax] from by congr 1] at this
    have hprev_eq : z₁ = Z imax - 1 ∧ L[iprev] = edgeDart z₁ := by
      rcases hc₁ with ⟨hv1, hh1, hd1⟩ | ⟨hv1, hh1, hd1⟩
      · have e1 := hpos_inj (Z iprev) z₁ (hZ_lo iprev) (hZ_hi iprev) hz1a (by omega) ((hZ_v iprev).trans hv1)
        have e2 := hpos_inj (Z imax) (z₁ + 1) (hZ_lo imax) (hZ_hi imax) (by omega) (by omega) (hhd_iprev.symm.trans hh1)
        exact ⟨by omega, hd1⟩
      · have e1 := hpos_inj (Z iprev) (z₁ + 1) (hZ_lo iprev) (hZ_hi iprev) (by omega) (by omega) ((hZ_v iprev).trans hv1)
        have e2 := hpos_inj (Z imax) z₁ (hZ_lo imax) (hZ_hi imax) hz1a (by omega) (hhd_iprev.symm.trans hh1)
        omega
    obtain ⟨z₂, hz2a, hz2b, hc₂⟩ := hstep_cut L[imax] (hLin _ (List.getElem_mem _))
    have hhd_imax : T.head L[imax] = vtx (Z inext) := by rw [hZ_v inext]; exact hLch imax
    have hnext_eq : z₂ = Z imax - 1 ∧ L[imax] = T.twin (edgeDart z₂) := by
      rcases hc₂ with ⟨hv2, hh2, hd2⟩ | ⟨hv2, hh2, hd2⟩
      · have e1 := hpos_inj (Z imax) z₂ (hZ_lo imax) (hZ_hi imax) hz2a (by omega) ((hZ_v imax).trans hv2)
        have e2 := hpos_inj (Z inext) (z₂ + 1) (hZ_lo inext) (hZ_hi inext) (by omega) (by omega) (hhd_imax.symm.trans hh2)
        omega
      · have e1 := hpos_inj (Z imax) (z₂ + 1) (hZ_lo imax) (hZ_hi imax) (by omega) (by omega) ((hZ_v imax).trans hv2)
        have e2 := hpos_inj (Z inext) z₂ (hZ_lo inext) (hZ_hi inext) hz2a (by omega) (hhd_imax.symm.trans hh2)
        exact ⟨by omega, hd2⟩
    have hbt : L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = T.twin L[iprev] := by
      rw [show L[(iprev.val + 1) % L.length]'(Nat.mod_lt _ hLpos) = L[imax] from by congr 1,
          hnext_eq.2, hprev_eq.2]
      have hz12 : z₂ = z₁ := hnext_eq.1.trans hprev_eq.1.symm
      subst hz12; rfl
    exact hLnb iprev hbt
  -- Apply `single_tree_contour_area` with `F₀ := Cut`!
  have hCut_tw : ∀ d ∈ Cut, T.twin d ∈ Cut := fun d hd => by
    rcases Finset.mem_union.mp hd with h1 | h2
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp h1 with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
    · apply Finset.mem_union_right
      rcases Finset.mem_union.mp h2 with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; rw [T.twin_invol]; exact Finset.mem_union_left _ he
  have hCut_V : ∀ d ∈ Cut, T.vert d ∈ V_T := fun d hd => by
    rcases Finset.mem_union.mp hd with h1 | h2
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp h1 with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp h)))
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
        rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e e (List.mem_toFinset.mp he)).2 with ht | hv1
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hv1)
    · apply Finset.mem_union_right
      rcases Finset.mem_union.mp h2 with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp h)))
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
        rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e e (List.mem_toFinset.mp he)).2 with ht | hv2
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hv2)
  have hVT_conn : ∀ α : V → ℤ, (∀ d ∈ Cut, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ V_T, α v = c := by
    intro α hα; refine ⟨α O, fun v hv => ?_⟩
    have hpath_const : ∀ (P : List D) (hP : DartPath T P) (hs : dartPathStart T P hP.1 = O) (ve : V)
        (he : dartPathEnd T P hP.1 = ve) (hsub : ∀ e ∈ P, e ∈ Cut),
        (∀ e ∈ P, α (T.vert e) = α O) ∧ α ve = α O := by
      intro P hP hs ve he hsub
      have hind : ∀ i : ℕ, (hi : i < P.length) → α (T.vert (P[i]'hi)) = α O := by
        intro i; induction i with
        | zero => intro _; rw [show T.vert (P[0]'_) = O from hs]
        | succ m ihm =>
          intro hm; rw [← hP.2 ⟨m, by omega⟩, hα _ (hsub _ (List.getElem_mem (by omega))), ihm (by omega)]
      refine ⟨fun e he' => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'; exact hind i hi, ?_⟩
      rw [← he]; unfold dartPathEnd; rw [hα _ (hsub _ (List.getLast_mem hP.1)), List.getLast_eq_getElem]
      exact hind (P.length - 1) (by have := List.length_pos_of_ne_nil hP.1; omega)
    have hc1 := hpath_const P₁ hP₁ hP₁_s v₁ hP₁_e (fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
    have hc2 := hpath_const P₂ hP₂ hP₂_s v₂ hP₂_e (fun e he => Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h
      · rcases List.mem_map.mp (List.mem_toFinset.mp h) with ⟨e, he, rfl⟩; exact hc1.1 e he
      · rw [Finset.mem_singleton.mp h]; exact hc1.2
    · rcases Finset.mem_union.mp h2 with h | h
      · rcases List.mem_map.mp (List.mem_toFinset.mp h) with ⟨e, he, rfl⟩; exact hc2.1 e he
      · rw [Finset.mem_singleton.mp h]; exact hc2.2
  have hVT_exc : ∀ v : V, G.deg v ≠ 6 → v ∈ V_T := fun v hv => by
    rcases honly v hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨d₁, List.getElem_mem _, hP₁_s⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hVT_ne : ∀ v ∈ V_T, ∃ d ∈ Cut, T.vert d = v := fun v hv => by
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h
      · rcases List.mem_map.mp (List.mem_toFinset.mp h) with ⟨e, he, rfl⟩
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)), rfl⟩
      · rw [Finset.mem_singleton.mp h]
        exact ⟨T.twin (P₁.getLast hP₁.1), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getLast_mem hP₁.1)))), hP₁_e⟩
    · rcases Finset.mem_union.mp h2 with h | h
      · rcases List.mem_map.mp (List.mem_toFinset.mp h) with ⟨e, he, rfl⟩
        exact ⟨e, Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he)), rfl⟩
      · rw [Finset.mem_singleton.mp h]
        exact ⟨T.twin (P₂.getLast hP₂.1), Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getLast_mem hP₂.1)))), hP₂_e⟩
  let vertDarts (v : V) : Finset D :=
    (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  let F_star : Finset D := Cut ∪ V_T.biUnion vertDarts ∪ (V_T.biUnion vertDarts).image T.twin
  obtain ⟨R, DiskD, bdryFrame, frame, hR2, hF0sub, hD_nf, hcard, hfr_nf, hfr_tw, _, hsh⟩ :=
    single_tree_contour_area G F_star Cut V_T hCut_tw hCut_V
      (Finset.subset_union_left.trans Finset.subset_union_left)
      hVT_conn hVT_exc (fun v hv => let ⟨d, hd, hdv⟩ := hVT_ne v hv; ⟨d, Finset.subset_union_left (Finset.subset_union_left hd), hdv⟩) hforest
  have hVT_int : ∀ v ∈ V_T, ∀ x : D, T.vert x = v → x ∈ DiskD ∧ T.twin x ∈ DiskD := by
    intro v hv x hx
    have hmem : x ∈ vertDarts v := by
      dsimp only [vertDarts]
      have hd0 := (G.exists_dart v).choose_spec
      obtain ⟨k, hk, hkeq⟩ := G.rotV_trans (G.exists_dart v).choose x (hd0.trans hx.symm)
      rw [hd0] at hk; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkeq⟩
    have hbi : x ∈ V_T.biUnion vertDarts := Finset.mem_biUnion.mpr ⟨v, hv, hmem⟩
    exact ⟨hF0sub (Finset.mem_union_left _ (Finset.mem_union_right _ hbi)),
           hF0sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbi))⟩
  -- Check `C₁` and `C₂` are disjoint (since `d₁ ≠ d₂` and their non-`O` vertices are disjoint!):
  have hP1_ne_tw : ∀ e ∈ P₁, T.twin e ∉ P₁ := by
    intro e he htw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem htw
    have h1 : T.vert P₁[j] = T.head P₁[i] := by rw [hjeq]; rfl
    have h2 : T.head P₁[j] = T.vert P₁[i] := by rw [hjeq]; unfold DartTri.head; rw [T.twin_invol]
    by_cases hij : i + 1 < P₁.length
    · rw [hP₁.2 ⟨i, by omega⟩] at h1
      have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
      have hj_eq : j = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i + 1, by simp [hij]⟩) (by simpa using h1))
      by_cases hj2 : j + 1 < P₁.length
      · rw [hP₁.2 ⟨j, by omega⟩] at h2
        have : j + 1 = i := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hj2]⟩) (a₂ := ⟨i, by simp [hi]⟩) (by simpa using h2))
        omega
      · have hlast : P₁[j]'hj = P₁.getLast hP₁.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast] at h2; exact hP₁_no_end _ (List.getElem_mem hi) (h2.symm.trans hP₁_e)
    · have hlast : P₁[i]'hi = P₁.getLast hP₁.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast] at h1; exact hP₁_no_end _ (List.getElem_mem hj) (h1.trans hP₁_e)
  have hP2_ne_tw : ∀ e ∈ P₂, T.twin e ∉ P₂ := by
    intro e he htw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem htw
    have h1 : T.vert P₂[j] = T.head P₂[i] := by rw [hjeq]; rfl
    have h2 : T.head P₂[j] = T.vert P₂[i] := by rw [hjeq]; unfold DartTri.head; rw [T.twin_invol]
    by_cases hij : i + 1 < P₂.length
    · rw [hP₂.2 ⟨i, by omega⟩] at h1
      have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
      have hj_eq : j = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i + 1, by simp [hij]⟩) (by simpa using h1))
      by_cases hj2 : j + 1 < P₂.length
      · rw [hP₂.2 ⟨j, by omega⟩] at h2
        have : j + 1 = i := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hj2]⟩) (a₂ := ⟨i, by simp [hi]⟩) (by simpa using h2))
        omega
      · have hlast : P₂[j]'hj = P₂.getLast hP₂.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast] at h2; exact hP₂_no_end _ (List.getElem_mem hi) (h2.symm.trans hP₂_e)
    · have hlast : P₂[i]'hi = P₂.getLast hP₂.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast] at h1; exact hP₂_no_end _ (List.getElem_mem hj) (h1.trans hP₂_e)
  have hdisj_C12 : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have hhead_1 : ∀ x ∈ C₁, T.vert x ∈ (P₁.map T.vert).tail ∨ T.vert x = v₁ ∨ T.head x ∈ (P₁.map T.vert).tail ∨ T.head x = v₁ := by
      intro x hx; rcases Finset.mem_union.mp hx with ha | hb
      · rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e x (List.mem_toFinset.mp ha)).2 with h | h <;> tauto
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e e (List.mem_toFinset.mp he)).2 with h | h <;> tauto
    -- Even better: for ANY `x ∈ C₁`, its non-`O` endpoint lies in `tail1 ∪ {v₁}`, while for `x ∈ C₂`, BOTH endpoints lie in `{O} ∪ tail2 ∪ {v₂}`!
    have h1_nonO : ∃ w, (w = T.vert d ∨ w = T.head d) ∧ (w ∈ (P₁.map T.vert).tail ∨ w = v₁) := by
      rcases hhead_1 d h1 with h | h | h | h
      · exact ⟨T.vert d, Or.inl rfl, Or.inl h⟩
      · exact ⟨T.vert d, Or.inl rfl, Or.inr h⟩
      · exact ⟨T.head d, Or.inr rfl, Or.inl h⟩
      · exact ⟨T.head d, Or.inr rfl, Or.inr h⟩
    have h2_in : ∀ w, (w = T.vert d ∨ w = T.head d) → w = O ∨ w ∈ (P₂.map T.vert).tail ∨ w = v₂ := by
      intro w hw; rcases Finset.mem_union.mp h2 with ha | hb
      · have hv := hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e d (List.mem_toFinset.mp ha)
        rcases hw with rfl | rfl <;> [rcases hv.1 with h | h; rcases hv.2 with h | h] <;> tauto
      · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        have hv := hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e e (List.mem_toFinset.mp he)
        rcases hw with rfl | rfl
        · rcases hv.2 with h | h <;> tauto
        · have hh : T.head (T.twin e) = T.vert e := by unfold DartTri.head; rw [T.twin_invol]
          rw [hh]; rcases hv.1 with h | h <;> tauto
    obtain ⟨w, hw_end, hw1⟩ := h1_nonO
    rcases h2_in w hw_end with hwO | hw2 | hwv2
    · rw [hwO] at hw1
      rcases hw1 with ht | hveq
      · exact hO_ne_tail1 O ht rfl
      · exact hOv1 hveq
    · exact (hdisj_int w hw1).1 hw2
    · rw [hwv2] at hw1
      exact (hdisj_int v₂ hw1).2 rfl
  -- Check `hP_int_only` and `hP_end_only` for both `P₁` and `P₂`:
  have hCut_at_v : ∀ x ∈ Cut, T.vert x = O → x = d₁ ∨ x = d₂ := by
    intro x hx hvO
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with ha | hb
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        have hi0 : i = 0 := by
          have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
          exact congrArg Fin.val (hinj (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP₁.1]⟩)
            (by simpa [dartPathStart] using hvO.trans hP₁_s.symm))
        left; dsimp only [d₁]; congr 1
      · exfalso; rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e e (List.mem_toFinset.mp he)).2 with ht | hv1
        · exact hO_ne_tail1 O (hvO ▸ ht) rfl
        · exact hOv1 (hvO.symm.trans hv1)
    · rcases Finset.mem_union.mp h2 with ha | hb
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
        have hi0 : i = 0 := by
          have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
          exact congrArg Fin.val (hinj (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨0, by simp [List.length_pos_of_ne_nil hP₂.1]⟩)
            (by simpa [dartPathStart] using hvO.trans hP₂_s.symm))
        right; dsimp only [d₂]; congr 1
      · exfalso; rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
        rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e e (List.mem_toFinset.mp he)).2 with ht | hv2
        · exact hO_ne_tail2 O (hvO ▸ ht) rfl
        · exact hOv2 (hvO.symm.trans hv2)
  have hP1_int_only : ∀ i : Fin (P₁.length - 1), ∀ x : D, T.vert x = T.vert (P₁[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (P₁[i.val]'(by omega)) ∨ x = P₁[i.val + 1]'(by omega) := by
    intro i x hvx hxC
    have ht1 : T.vert (P₁[i.val + 1]'(by omega)) ∈ (P₁.map T.vert).tail := by
      have hl : i.val < (P₁.map T.vert).tail.length := by simp
      have : (P₁.map T.vert).tail[i.val]'hl = T.vert (P₁[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
      rw [← this]; exact List.getElem_mem hl
    have hnot2 : x ∉ C₂ := fun h2 => by
      have h2v : T.vert x = O ∨ T.vert x ∈ (P₂.map T.vert).tail ∨ T.vert x = v₂ := by
        rcases Finset.mem_union.mp h2 with ha | hb
        · rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e x (List.mem_toFinset.mp ha)).1 with h | h <;> tauto
        · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e e (List.mem_toFinset.mp he)).2 with h | h <;> tauto
      rw [hvx] at h2v; rcases h2v with h | h | h
      · exact hO_ne_tail1 _ ht1 h
      · exact (hdisj_int _ (Or.inl ht1)).1 h
      · exact (hdisj_int _ (Or.inl ht1)).2 h
    have hx1 : x ∈ C₁ := (Finset.mem_union.mp hxC).resolve_right hnot2
    rcases Finset.mem_union.mp hx1 with ha | hb
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
      have hjeq : j = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
      right; congr 1
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P₁.length
      · change T.head (P₁[j]'hj) = _ at hvx; rw [hP₁.2 ⟨j, by omega⟩] at hvx
        have hinj := List.nodup_iff_injective_getElem.mp hP₁_nod
        have hjeq : j + 1 = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
        left; congr 2; omega
      · exfalso; change T.head (P₁[j]'hj) = _ at hvx
        rw [show P₁[j]'hj = P₁.getLast hP₁.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvx
        change dartPathEnd G.T P₁ hP₁.1 = _ at hvx; rw [hP₁_e] at hvx
        exact hP₁_no_end _ (List.getElem_mem _) hvx.symm
  have hP1_end_only : ∀ x : D, T.vert x = v₁ → x ∈ Cut → x = T.twin (P₁.getLast hP₁.1) := by
    intro x hvx hxC
    have hnot2 : x ∉ C₂ := fun h2 => by
      have h2v : T.vert x = O ∨ T.vert x ∈ (P₂.map T.vert).tail ∨ T.vert x = v₂ := by
        rcases Finset.mem_union.mp h2 with ha | hb
        · rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e x (List.mem_toFinset.mp ha)).1 with h | h <;> tauto
        · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          rcases (hP_verts P₂ hP₂ hP₂_s v₂ hP₂_e e (List.mem_toFinset.mp he)).2 with h | h <;> tauto
      rw [hvx] at h2v; rcases h2v with h | h | h
      · exact hOv1 h.symm
      · exact (hdisj_int v₁ (Or.inr rfl)).1 h
      · exact hv12 h
    have hx1 : x ∈ C₁ := (Finset.mem_union.mp hxC).resolve_right hnot2
    rcases Finset.mem_union.mp hx1 with ha | hb
    · exact absurd hvx (hP₁_no_end x (List.mem_toFinset.mp ha))
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P₁.length
      · exfalso; change T.head (P₁[j]'hj) = v₁ at hvx; rw [hP₁.2 ⟨j, by omega⟩] at hvx
        exact hP₁_no_end _ (List.getElem_mem hjl) hvx
      · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega
  have hP2_int_only : ∀ i : Fin (P₂.length - 1), ∀ x : D, T.vert x = T.vert (P₂[i.val + 1]'(by omega)) → x ∈ Cut →
      x = T.twin (P₂[i.val]'(by omega)) ∨ x = P₂[i.val + 1]'(by omega) := by
    intro i x hvx hxC
    have ht2 : T.vert (P₂[i.val + 1]'(by omega)) ∈ (P₂.map T.vert).tail := by
      have hl : i.val < (P₂.map T.vert).tail.length := by simp
      have : (P₂.map T.vert).tail[i.val]'hl = T.vert (P₂[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
      rw [← this]; exact List.getElem_mem hl
    have hnot1 : x ∉ C₁ := fun h1 => by
      have h1v : T.vert x = O ∨ T.vert x ∈ (P₁.map T.vert).tail ∨ T.vert x = v₁ := by
        rcases Finset.mem_union.mp h1 with ha | hb
        · rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e x (List.mem_toFinset.mp ha)).1 with h | h <;> tauto
        · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e e (List.mem_toFinset.mp he)).2 with h | h <;> tauto
      rw [hvx] at h1v; rcases h1v with h | h | h
      · exact hO_ne_tail2 _ ht2 h
      · exact (hdisj_int _ (Or.inl h)).1 ht2
      · exact (hdisj_int _ (Or.inr h)).1 ht2
    have hx2 : x ∈ C₂ := (Finset.mem_union.mp hxC).resolve_left hnot1
    rcases Finset.mem_union.mp hx2 with ha | hb
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
      have hjeq : j = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j, by simp [hj]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
      right; congr 1
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P₂.length
      · change T.head (P₂[j]'hj) = _ at hvx; rw [hP₂.2 ⟨j, by omega⟩] at hvx
        have hinj := List.nodup_iff_injective_getElem.mp hP₂_nod
        have hjeq : j + 1 = i.val + 1 := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by simp [hjl]⟩) (a₂ := ⟨i.val + 1, by simp; omega⟩) (by simpa using hvx))
        left; congr 2; omega
      · exfalso; change T.head (P₂[j]'hj) = _ at hvx
        rw [show P₂[j]'hj = P₂.getLast hP₂.1 by rw [List.getLast_eq_getElem]; congr 1; omega] at hvx
        change dartPathEnd G.T P₂ hP₂.1 = _ at hvx; rw [hP₂_e] at hvx
        exact hP₂_no_end _ (List.getElem_mem _) hvx.symm
  have hP2_end_only : ∀ x : D, T.vert x = v₂ → x ∈ Cut → x = T.twin (P₂.getLast hP₂.1) := by
    intro x hvx hxC
    have hnot1 : x ∉ C₁ := fun h1 => by
      have h1v : T.vert x = O ∨ T.vert x ∈ (P₁.map T.vert).tail ∨ T.vert x = v₁ := by
        rcases Finset.mem_union.mp h1 with ha | hb
        · rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e x (List.mem_toFinset.mp ha)).1 with h | h <;> tauto
        · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          rcases (hP_verts P₁ hP₁ hP₁_s v₁ hP₁_e e (List.mem_toFinset.mp he)).2 with h | h <;> tauto
      rw [hvx] at h1v; rcases h1v with h | h | h
      · exact hOv2 h.symm
      · exact (hdisj_int _ (Or.inl h)).2 rfl
      · exact hv12 h.symm
    have hx2 : x ∈ C₂ := (Finset.mem_union.mp hxC).resolve_left hnot1
    rcases Finset.mem_union.mp hx2 with ha | hb
    · exact absurd hvx (hP₂_no_end x (List.mem_toFinset.mp ha))
    · rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      by_cases hjl : j + 1 < P₂.length
      · exfalso; change T.head (P₂[j]'hj) = v₂ at hvx; rw [hP₂.2 ⟨j, by omega⟩] at hvx
        exact hP₂_no_end _ (List.getElem_mem hjl) hvx
      · congr 1; rw [List.getLast_eq_getElem]; congr 1; omega
  -- Apply `single_arm_frame_and_shoelace` to BOTH `P₁` and `P₂`!
  have hO_in : O ∈ V_T := Finset.mem_union_left _ (Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d₁, List.getElem_mem _, hP₁_s⟩)))
  have hv1_in : v₁ ∈ V_T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hv2_in : v₂ ∈ V_T := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hArm1 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₁ hP₁_reg
    (fun e he => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he)))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))))) x hx)
    (fun x hx => hVT_int v₁ hv1_in x (hx.trans hP₁_e))
    hP1_int_only (fun x hx => hP1_end_only x (hx.trans hP₁_e))
  have hArm2 := single_arm_frame_and_shoelace hD_nf hCut_tw hfr_nf hfr_tw hP₂ hP₂_reg
    (fun e he => hVT_int _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem he)))) e rfl)
    (fun i x hx => hVT_int _ (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))))) x hx)
    (fun x hx => hVT_int v₂ hv2_in x (hx.trans hP₂_e))
    hP2_int_only (fun x hx => hP2_end_only x (hx.trans hP₂_e))
  -- Translate `frame` by `-p₁` (where `p₁ := (frame d₁).1`)? No! We can just compute `(frame d₂).1` directly!
  -- Step `T.rotVInv` around `O` from `T.nextF (T.twin d₁)` to `d₂` AND from `T.nextF (T.twin d₂)` to `d₁`:
  obtain ⟨r12, hr12_lt, hr12_eq⟩ := rotVInv_trans G.toPlaneTri d₁ d₂ (hP₁_s.trans hP₂_s.symm)
  have hr12_pos : 0 < r12 := by
    by_contra h0; push Not at h0
    have hz : r12 = 0 := by omega
    rw [hz, Function.iterate_zero, id_eq] at hr12_eq; exact hinit_ne hr12_eq
  rw [show G.deg (T.vert d₁) = G.deg O from congrArg G.deg hP₁_s] at hr12_lt
  have hd1_v : G.T.vert d₁ = O := hP₁_s
  have hstep12 : (frame d₂).1 = (frame (T.twin d₁)).1 + unitVec (frame (T.twin d₁)).2 ∧
      (frame d₂).2 = (stepTwin (frame (T.twin d₁))).2 - Fin.ofNat 6 r12 := by
    have hnf_eq : T.nextF (T.twin d₁) = T.rotVInv d₁ := rfl
    have hreach : T.rotVInv^[r12 - 1] (T.nextF (T.twin d₁)) = d₂ := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (r12 - 1) d₁, show (r12 - 1).succ = r12 by omega]; exact hr12_eq
    have huncut : ∀ m < r12 - 1, T.rotVInv^[m] (T.nextF (T.twin d₁)) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF (T.twin d₁))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin d₁)) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin d₁))) = O := by
        rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]; exact hP₁_s
      have ⟨h1, h2⟩ := hVT_int O hO_in _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have hidx : T.rotVInv^[m] (T.nextF (T.twin d₁)) = T.rotVInv^[m + 1] d₁ := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m d₁]
      rcases hCut_at_v _ hcut hv with heq | heq
      · rw [hidx] at heq; exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) heq
      · rw [hidx, ← hr12_eq] at heq
        have hdiff : T.rotVInv^[r12 - (m + 1)] d₁ = d₁ := by
          have h1' := congrArg (T.rotV^[m + 1]) heq
          have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
            induction n with | zero => intro _; rfl | succ t iht =>
              intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
          have hsplit : T.rotVInv^[r12] d₁ = T.rotVInv^[m + 1] (T.rotVInv^[r12 - (m + 1)] d₁) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hsplit, hcancel, hcancel] at h1'
          exact h1'.symm
        exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) hdiff
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin d₁)) (r12 - 1) huncut
    rw [hreach, hfr_nf (T.twin d₁) (hVT_int O hO_in d₁ hP₁_s).2] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2]; unfold stepNextF stepTwin; dsimp only
    have hfin : (2 : Fin 6) - Fin.ofNat 6 (r12 - 1) = 3 - Fin.ofNat 6 r12 := by
      have h1 : Fin.ofNat 6 r12 = Fin.ofNat 6 (r12 - 1) + 1 := by
        ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
      rw [h1]; generalize Fin.ofNat 6 (r12 - 1) = x; fin_cases x <;> decide
    rw [add_sub_assoc, hfin, ← add_sub_assoc]
  have hstep21 : (frame d₁).1 = (frame (T.twin d₂)).1 + unitVec (frame (T.twin d₂)).2 := by
    have hnf_eq : T.nextF (T.twin d₂) = T.rotVInv d₂ := rfl
    have hreach : T.rotVInv^[G.deg O - r12 - 1] (T.nextF (T.twin d₂)) = d₁ := by
      rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv (G.deg O - r12 - 1) d₂,
          show (G.deg O - r12 - 1).succ = G.deg O - r12 by omega, ← hr12_eq, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (le_of_lt hr12_lt), ← hd1_v]
      exact rotVInv_pow_deg G.toPlaneTri d₁
    have huncut : ∀ m < G.deg O - r12 - 1, T.rotVInv^[m] (T.nextF (T.twin d₂)) ∈ DiskD ∧
        T.twin (T.rotVInv^[m] (T.nextF (T.twin d₂))) ∈ DiskD ∧ T.rotVInv^[m] (T.nextF (T.twin d₂)) ∉ Cut := by
      intro m hm
      have hv : T.vert (T.rotVInv^[m] (T.nextF (T.twin d₂))) = O := by
        rw [vert_rotVInv_iter, T.vert_nextF, T.twin_invol]; exact hP₂_s
      have ⟨h1, h2⟩ := hVT_int O hO_in _ hv
      refine ⟨h1, h2, fun hcut => ?_⟩
      have hidx : T.rotVInv^[m] (T.nextF (T.twin d₂)) = T.rotVInv^[r12 + m + 1] d₁ := by
        rw [hnf_eq, ← Function.iterate_succ_apply T.rotVInv m d₂, ← hr12_eq, ← Function.iterate_add_apply]
        congr 1; omega
      rcases hCut_at_v _ hcut hv with heq | heq
      · rw [hidx] at heq; exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) heq
      · rw [hidx, ← hr12_eq] at heq
        have hdiff : T.rotVInv^[m + 1] d₁ = d₁ := by
          have h1' := congrArg (T.rotV^[r12]) heq
          have hcancel : ∀ n : ℕ, ∀ x : D, T.rotV^[n] (T.rotVInv^[n] x) = x := fun n => by
            induction n with | zero => intro _; rfl | succ t iht =>
              intro x; rw [Function.iterate_succ_apply' T.rotVInv, Function.iterate_succ_apply T.rotV, T.rotV_rotVInv, iht]
          rw [show r12 + m + 1 = r12 + (m + 1) by omega, Function.iterate_add_apply, hcancel, hcancel] at h1'
          exact h1'
        exact rotVInv_inj_lt G.toPlaneTri d₁ (by omega) (by rw [hd1_v]; omega) hdiff
    have hst := rotVInv_frame_steps hD_nf hCut_tw hfr_nf hfr_tw (T.nextF (T.twin d₂)) (G.deg O - r12 - 1) huncut
    rw [hreach, hfr_nf (T.twin d₂) (hVT_int O hO_in d₂ hP₂_s).2] at hst
    exact hst.1
  -- Unpack `p₁, p₂, a₁, a₂, k₁, k₂`:
  set p₁ := (frame d₁).1; set p₂ := (frame d₂).1
  set dir₁ := (frame d₁).2; set dir₂ := (frame d₂).2
  set a₁ := ∑ i : Fin P₁.length, unitVec (pathDirs G.toPlaneTri P₁ hP₁ hP₁_reg dir₁ i)
  set a₂ := ∑ i : Fin P₂.length, unitVec (pathDirs G.toPlaneTri P₂ hP₂ hP₂_reg dir₂ i)
  set k₁ := -Fin.ofNat 6 (G.deg v₁)
  set k₂ := -Fin.ofNat 6 (G.deg v₂)
  -- Compute `p₂ = p₁ + (a₁ - rotEis k₁ a₁)` and `p₁ = p₂ + (a₂ - rotEis k₂ a₂)`!
  have hp2_eq : p₂ = eAdd p₁ (eSub a₁ (rotEis k₁ a₁)) := by
    have hb0 := hArm1.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₁.1⟩
    dsimp only at hb0
    rw [hP₁_e] at hb0
    have hpos : (stepTwin (frame (T.twin d₁))).1 = p₂ := hstep12.1.symm
    rw [hb0, EisIso.applyFrame_stepTwin, stepTwin_invol] at hpos
    unfold EisIso.applyFrame at hpos; dsimp only at hpos
    rw [EisIso.rotAround_apply] at hpos
    have hpos' : eAdd (eAdd p₁ a₁) (rotEis k₁ (eSub p₁ (eAdd p₁ a₁))) = p₂ := hpos
    generalize p₁ = pp at hpos' ⊢; generalize a₁ = aa at hpos' ⊢
    rcases pp with ⟨x1, y1⟩; rcases aa with ⟨ax, ay⟩
    have hsub : eSub (x1, y1) (eAdd (x1, y1) (ax, ay)) = eNeg (ax, ay) := by ext <;> simp [eSub, eAdd, eNeg] <;> ring
    rw [hsub] at hpos'
    have hneg_rot : rotEis k₁ (eNeg (ax, ay)) = eNeg (rotEis k₁ (ax, ay)) := by
      generalize k₁ = kk; fin_cases kk <;> (ext <;> simp [rotEis, eNeg] <;> ring)
    rw [hneg_rot] at hpos'
    rw [← hpos']; rcases rotEis k₁ (ax, ay) with ⟨rx, ry⟩
    ext <;> simp [eAdd, eSub, eNeg] <;> ring
  have hp1_eq : p₁ = eAdd p₂ (eSub a₂ (rotEis k₂ a₂)) := by
    have hb0 := hArm2.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₂.1⟩
    dsimp only at hb0
    rw [hP₂_e] at hb0
    have hpos : (stepTwin (frame (T.twin d₂))).1 = p₁ := hstep21.symm
    rw [hb0, EisIso.applyFrame_stepTwin, stepTwin_invol] at hpos
    unfold EisIso.applyFrame at hpos; dsimp only at hpos
    rw [EisIso.rotAround_apply] at hpos
    have hpos' : eAdd (eAdd p₂ a₂) (rotEis k₂ (eSub p₂ (eAdd p₂ a₂))) = p₁ := hpos
    generalize p₂ = pp at hpos' ⊢; generalize a₂ = aa at hpos' ⊢
    rcases pp with ⟨x2, y2⟩; rcases aa with ⟨ax, ay⟩
    have hsub : eSub (x2, y2) (eAdd (x2, y2) (ax, ay)) = eNeg (ax, ay) := by ext <;> simp [eSub, eAdd, eNeg] <;> ring
    rw [hsub] at hpos'
    have hneg_rot : rotEis k₂ (eNeg (ax, ay)) = eNeg (rotEis k₂ (ax, ay)) := by
      generalize k₂ = kk; fin_cases kk <;> (ext <;> simp [rotEis, eNeg] <;> ring)
    rw [hneg_rot] at hpos'
    rw [← hpos']; rcases rotEis k₂ (ax, ay) with ⟨rx, ry⟩
    ext <;> simp [eAdd, eSub, eNeg] <;> ring
  -- Hence `(a₁ - rotEis k₁ a₁) + (a₂ - rotEis k₂ a₂) = (0, 0)`!
  have hsum_chords : eAdd (eSub a₁ (rotEis k₁ a₁)) (eSub a₂ (rotEis k₂ a₂)) = (0, 0) := by
    have h1 := hp1_eq; rw [hp2_eq, eAdd_assoc] at h1
    generalize p₁ = pp at h1
    generalize eAdd (eSub a₁ (rotEis k₁ a₁)) (eSub a₂ (rotEis k₂ a₂)) = cc at h1 ⊢
    rcases pp with ⟨x1, y1⟩; rcases cc with ⟨cx, cy⟩
    have hx := congrArg Prod.fst h1; have hy := congrArg Prod.snd h1
    simp only [eAdd] at hx hy; exact Prod.ext (by omega) (by omega)
  have hnorm_eq : eNormSq (eSub a₁ (rotEis k₁ a₁)) = eNormSq (eSub a₂ (rotEis k₂ a₂)) := by
    generalize eSub a₁ (rotEis k₁ a₁) = u at hsum_chords ⊢
    generalize eSub a₂ (rotEis k₂ a₂) = v at hsum_chords ⊢
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    have hx := congrArg Prod.fst hsum_chords; have hy := congrArg Prod.snd hsum_chords
    simp only [eAdd] at hx hy
    have hv1 : v1 = -u1 := by omega
    have hv2 : v2 = -u2 := by omega
    simp only [eNormSq, hv1, hv2]; ring
  -- Now evaluate `∑ d ∈ Cut, dartShoelace (frame d) = -2`!
  have hP1_nod_d : P₁.Nodup := List.Nodup.of_map T.vert hP₁_nod
  have hP2_nod_d : P₂.Nodup := List.Nodup.of_map T.vert hP₂_nod
  have hsum_C1 : ∑ d ∈ C₁, dartShoelace (frame d) =
      (P₁.map (fun e => dartShoelace (frame e))).sum + ((P₁.map T.twin).map (fun e => dartShoelace (frame e))).sum := by
    have hd : Disjoint P₁.toFinset (P₁.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
      exact hP1_ne_tw e (List.mem_toFinset.mp he) (List.mem_toFinset.mp h1)
    have himg : P₁.toFinset.image T.twin = (P₁.map T.twin).toFinset := by ext x; simp
    rw [Finset.sum_union hd, List.sum_toFinset _ hP1_nod_d, himg,
        List.sum_toFinset _ (hP1_nod_d.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)]
  have hsum_C2 : ∑ d ∈ C₂, dartShoelace (frame d) =
      (P₂.map (fun e => dartShoelace (frame e))).sum + ((P₂.map T.twin).map (fun e => dartShoelace (frame e))).sum := by
    have hd : Disjoint P₂.toFinset (P₂.toFinset.image T.twin) := Finset.disjoint_left.mpr fun d h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
      exact hP2_ne_tw e (List.mem_toFinset.mp he) (List.mem_toFinset.mp h1)
    have himg : P₂.toFinset.image T.twin = (P₂.map T.twin).toFinset := by ext x; simp
    rw [Finset.sum_union hd, List.sum_toFinset _ hP2_nod_d, himg,
        List.sum_toFinset _ (hP2_nod_d.map fun a b h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)]
  rw [Finset.sum_union hdisj_C12, hsum_C1, hsum_C2] at hsh
  have ha1_sh := hArm1.2.2.2; rw [hP₁_e] at ha1_sh
  have ha2_sh := hArm2.2.2.2; rw [hP₂_e] at ha2_sh
  rw [ha1_sh, ha2_sh] at hsh
  -- Simplify `eCross (p₁ + a₁) (rotEis k₁ (-a₁) - (-a₁)) + eCross (p₂ + a₂) (rotEis k₂ (-a₂) - (-a₂))`!
  -- Using `p₂ = p₁ + c₁` and `c₁ + c₂ = 0`, the `p₁` terms cancel and `eCross c₁ c₂ = 0`, leaving `-eCross a₁ (rotEis k₁ a₁) - eCross a₂ (rotEis k₂ a₂)`!
  have hsimp_term : ∀ (p a : Eis) (k : Fin 6),
      eCross (eAdd p a) (eSub (rotEis k (eSub p (eAdd p a))) (eSub p (eAdd p a))) =
        eCross p (eSub a (rotEis k a)) - eCross a (rotEis k a) := by
    intro ⟨px, py⟩ ⟨ax, ay⟩ k
    fin_cases k <;> (simp [eAdd, eSub, rotEis, eCross]; ring)
  rw [hsimp_term p₁ a₁ k₁, hsimp_term p₂ a₂ k₂, hp2_eq] at hsh
  have hcross_cancel : eCross p₁ (eSub a₁ (rotEis k₁ a₁)) +
      eCross (eAdd p₁ (eSub a₁ (rotEis k₁ a₁))) (eSub a₂ (rotEis k₂ a₂)) = 0 := by
    generalize p₁ = pp
    generalize eSub a₁ (rotEis k₁ a₁) = c1 at hsum_chords ⊢
    generalize eSub a₂ (rotEis k₂ a₂) = c2 at hsum_chords ⊢
    rcases pp with ⟨px, py⟩; rcases c1 with ⟨c1x, c1y⟩; rcases c2 with ⟨c2x, c2y⟩
    have hx := congrArg Prod.fst hsum_chords; have hy := congrArg Prod.snd hsum_chords
    simp only [eAdd] at hx hy
    have h1 : c2x = -c1x := by omega
    have h2 : c2y = -c1y := by omega
    simp only [eAdd, eCross, h1, h2]; ring
  have hdir2_eq : dir₂ = dir₁ + k₁ - Fin.ofNat 6 r12 := by
    have hb0 := hArm1.2.2.1 ⟨0, List.length_pos_of_ne_nil hP₁.1⟩
    dsimp only at hb0; rw [hP₁_e] at hb0
    rw [hstep12.2, show T.twin d₁ = G.T.twin (P₁[0]'(List.length_pos_of_ne_nil hP₁.1)) from rfl,
        hb0, EisIso.applyFrame_stepTwin, stepTwin_invol]
    unfold EisIso.applyFrame EisIso.rotAround; dsimp only [dir₁, k₁, d₁]; abel
  refine ⟨r12, dir₁, hr12_pos, hr12_lt, hr12_eq, ?_⟩
  dsimp only; rw [← hdir2_eq]
  exact ⟨hsum_chords, hnorm_eq, by linarith⟩


end RootedTreeContour

end Conjectures.ArxivProblems.TriangularMinusOneAux
