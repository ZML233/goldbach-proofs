import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceHomotopy

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Flip-invariant planar-disk homotopy interface (`HomotopyDiskPlane`), Lemma 5.1 edge flips
(`PlaneTri.flip`, `HomotopyDiskPlane.flip`), derivation of `DefectPlane` (`toDefectPlane`),
and two-cluster translational holonomy / height-function wrappers for Sections 5–8 of
G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Auxiliary developing walk & cyclic orbit edit lemmas -/

/-- Advance a developing frame `(pos, dir)` along a dart-step walk `w`. -/
def walkDevFrame : DevFrame → List DartStep → DevFrame
  | fr, [] => fr
  | fr, .nextF :: ss => walkDevFrame (stepNextF fr) ss
  | fr, .prevF :: ss => walkDevFrame (stepNextF (stepNextF fr)) ss
  | fr, .twin :: ss => walkDevFrame (stepTwin fr) ss

lemma walkDevFrame_append (fr : DevFrame) (w₁ w₂ : List DartStep) :
    walkDevFrame fr (w₁ ++ w₂) = walkDevFrame (walkDevFrame fr w₁) w₂ := by
  induction w₁ generalizing fr with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> exact ih _

/-- If `frame : D → DevFrame` is flat along every step of a valid walk `w`, then
`frame (walkDart T d w) = walkDevFrame (frame d) w`. -/
lemma frame_walkDart_eq {D V : Type*} {T : DartTri D V} {S C : Finset D}
    {frame : D → DevFrame}
    (hS_nf : ∀ d ∈ S, T.nextF d ∈ S)
    (hnf : ∀ d ∈ S, frame (T.nextF d) = stepNextF (frame d))
    (htw : ∀ d ∈ C, frame (T.twin d) = stepTwin (frame d))
    {d : D} {w : List DartStep} (hv : DualWalkValid T S C d w) :
    frame (walkDart T d w) = walkDevFrame (frame d) w := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | nextF =>
      simp only [walkDart, stepDart, walkDevFrame]
      rw [ih hv.2, hnf d hv.1]
    | prevF =>
      simp only [walkDart, stepDart, walkDevFrame]
      rw [ih hv.2]
      have h1 : frame (T.prevF d) = stepNextF (stepNextF (frame d)) := by
        unfold DartTri.prevF
        rw [hnf (T.nextF d) (hS_nf d hv.1), hnf d hv.1]
      rw [h1]
    | twin =>
      simp only [walkDart, stepDart, walkDevFrame]
      rw [ih hv.2, htw d hv.1]

/-- Purely combinatorial cyclic-orbit deletion: removing `x₀` from an `n`-cycle (`n ≥ 2`)
by routing `f^[n-1] x₀ ↦ f x₀` produces an `(n - 1)`-cycle on the remaining elements. -/
private lemma cycle_delete_orbit {α : Type*} [DecidableEq α] (f : α → α) (x₀ : α) (n : ℕ)
    (hn : 2 ≤ n) (hpow : f^[n] x₀ = x₀)
    (hinj : ∀ k, 0 < k → k < n → f^[k] x₀ ≠ x₀) :
    let x_prev := f^[n - 1] x₀
    let f' : α → α := fun x => if x = x_prev then f x₀ else f x
    (∀ k : ℕ, ∀ j : Fin (n - 1),
      f'^[k] (f^[j.val + 1] x₀) = f^[((j.val + k) % (n - 1)) + 1] x₀) := by
  dsimp only
  set x_prev := f^[n - 1] x₀
  set f' : α → α := fun x => if x = x_prev then f x₀ else f x
  have hstep : ∀ j : Fin (n - 1),
      f' (f^[j.val + 1] x₀) = f^[((j.val + 1) % (n - 1)) + 1] x₀ := by
    intro j
    by_cases hlast : j.val + 1 = n - 1
    · have hmod : (j.val + 1) % (n - 1) = 0 := by rw [hlast, Nat.mod_self]
      rw [hmod, zero_add]
      have heq : f^[j.val + 1] x₀ = x_prev := by rw [hlast]
      dsimp only [f']; rw [if_pos heq]; rfl
    · have hlt : j.val + 1 < n - 1 := by omega
      have hne : f^[j.val + 1] x₀ ≠ x_prev := by
        intro heq
        have hstep_n : f^[n - 1 - (j.val + 1)] (f^[j.val + 1] x₀) = f^[n - 1] x₀ := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        -- Equivalently apply `f^[1]`? Better: `f^[j+1] x₀ = f^[n-1] x₀` ⇒ apply `f` once to get `f^[j+2] x₀ = x₀`!
        have h1 : f (f^[j.val + 1] x₀) = f x_prev := congrArg f heq
        have hL : f (f^[j.val + 1] x₀) = f^[j.val + 2] x₀ := by
          rw [← Function.iterate_succ_apply' f (j.val + 1) x₀]
        have hR : f x_prev = x₀ := by
          dsimp only [x_prev]; rw [← Function.iterate_succ_apply' f (n - 1) x₀,
            show (n - 1).succ = n by omega, hpow]
        rw [hL, hR] at h1
        exact hinj (j.val + 2) (by omega) (by omega) h1
      dsimp only [f']; rw [if_neg hne, Nat.mod_eq_of_lt hlt, ← Function.iterate_succ_apply' f (j.val + 1) x₀]
  intro k
  induction k with
  | zero =>
    intro j; simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply', ih j, hstep ⟨(j.val + k) % (n - 1), Nat.mod_lt _ (by omega)⟩]
    congr 2
    rw [show j.val + (k + 1) = (j.val + k) + 1 by omega]
    calc ((j.val + k) % (n - 1) + 1) % (n - 1)
        = (((j.val + k) % (n - 1)) % (n - 1) + 1 % (n - 1)) % (n - 1) := Nat.add_mod _ _ _
      _ = ((j.val + k) % (n - 1) + 1 % (n - 1)) % (n - 1) := by rw [Nat.mod_mod]
      _ = (j.val + k + 1) % (n - 1) := (Nat.add_mod _ _ _).symm

/-- Purely combinatorial cyclic-orbit insertion: inserting a fresh element `z` immediately
after `x₀` in an `n`-cycle (`n ≥ 1`) produces an `(n + 1)`-cycle. -/
private lemma cycle_insert_orbit {α : Type*} [DecidableEq α] (f : α → α) (x₀ z : α) (n : ℕ)
    (hn : 1 ≤ n) (hpow : f^[n] x₀ = x₀)
    (hinj : ∀ k, 0 < k → k < n → f^[k] x₀ ≠ x₀)
    (hz : ∀ k < n, z ≠ f^[k] x₀) :
    let f' : α → α := fun x => if x = x₀ then z else if x = z then f x₀ else f x
    let g : Fin (n + 1) → α := fun i => if i.val = 0 then z else f^[i.val] x₀
    (∀ k : ℕ, ∀ i : Fin (n + 1),
      f'^[k] (g i) = g ⟨(i.val + k) % (n + 1), Nat.mod_lt _ (by omega)⟩) := by
  dsimp only
  set f' : α → α := fun x => if x = x₀ then z else if x = z then f x₀ else f x
  set g : Fin (n + 1) → α := fun i => if i.val = 0 then z else f^[i.val] x₀
  have hstep : ∀ i : Fin (n + 1),
      f' (g i) = g ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    by_cases h0 : i.val = 0
    · have hz0 : z ≠ x₀ := hz 0 (by omega)
      have h1lt : 1 < n + 1 := by omega
      dsimp only [g, f']
      simp only [h0, hz0, zero_add, Nat.mod_eq_of_lt h1lt, ↓reduceIte, Nat.one_ne_zero]; rfl
    · by_cases hlast : i.val = n
      · have hn0 : n ≠ 0 := by omega
        dsimp only [g, f']
        simp only [hlast, hn0, hpow, Nat.mod_self, ↓reduceIte]
      · have hlt : i.val < n := by omega
        have hlt1 : i.val + 1 < n + 1 := by omega
        have hne0 : f^[i.val] x₀ ≠ x₀ := hinj i.val (by omega) hlt
        have hnez : f^[i.val] x₀ ≠ z := (hz i.val hlt).symm
        dsimp only [g, f']
        simp only [h0, hne0, hnez, Nat.mod_eq_of_lt hlt1, ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ← Function.iterate_succ_apply' f i.val x₀]
  intro k
  induction k with
  | zero =>
    intro i; simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply', ih i, hstep ⟨(i.val + k) % (n + 1), Nat.mod_lt _ (by omega)⟩]
    change g ⟨((i.val + k) % (n + 1) + 1) % (n + 1), _⟩ = g ⟨(i.val + (k + 1)) % (n + 1), _⟩
    apply congrArg g; apply Fin.ext; dsimp only
    rw [show i.val + (k + 1) = (i.val + k) + 1 by omega]
    calc ((i.val + k) % (n + 1) + 1) % (n + 1)
        = (((i.val + k) % (n + 1)) % (n + 1) + 1 % (n + 1)) % (n + 1) := Nat.add_mod _ _ _
      _ = ((i.val + k) % (n + 1) + 1 % (n + 1)) % (n + 1) := by rw [Nat.mod_mod]
      _ = (i.val + k + 1) % (n + 1) := (Nat.add_mod _ _ _).symm

/-- Any two elements in an `n`-cycle at indices `0 ≤ a, b < n` are equal iff `a = b`. -/
lemma cycle_orbit_inj {α : Type*} (f : α → α) (x₀ : α) (n : ℕ)
    (hpow : f^[n] x₀ = x₀) (hinj : ∀ k, 0 < k → k < n → f^[k] x₀ ≠ x₀)
    {a b : ℕ} (ha : a < n) (hb : b < n) (heq : f^[a] x₀ = f^[b] x₀) : a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (by omega)).symm
  by_contra hne
  have hlt : a < b := by omega
  have h1 : f^[n - a] (f^[a] x₀) = f^[n - a] (f^[b] x₀) := congrArg (f^[n - a]) heq
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_of_lt ha), hpow] at h1
  have h2 : f^[n - a + b] x₀ = f^[b - a] x₀ := by
    rw [show n - a + b = (b - a) + n by omega, Function.iterate_add_apply, hpow]
  rw [h2] at h1
  exact hinj (b - a) (by omega) (by omega) h1.symm

/-! ### `PlaneTri.flip`: combinatorial edge flip preserving all `PlaneTri` conditions -/

section PlaneTriFlip

variable {D V : Type*}

private lemma vert_rotV_iter (T : DartTri D V) (n : ℕ) (d : D) :
    T.vert (T.rotV^[n] d) = T.vert d := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]

set_option maxHeartbeats 800000 in
/-- **Lemma 5.1 (combinatorial `PlaneTri` flip)**: flipping an edge `d₀ : X → Y` whose four
surrounding diamond vertices `(X, Y, U, V)` are pairwise distinct preserves every `PlaneTri`
condition, decreasing `deg X, deg Y` by `1` and increasing `deg U, deg V` by `1`. -/
noncomputable def PlaneTri.flip (G : PlaneTri D V) (d₀ : D)
    (hdisj : G.T.twin d₀ ≠ G.T.nextF d₀ ∧ G.T.twin d₀ ≠ G.T.prevF d₀)
    (hXY : G.T.vert d₀ ≠ G.T.head d₀)
    (hXU : G.T.vert d₀ ≠ G.T.vert (G.T.prevF d₀))
    (hXV : G.T.vert d₀ ≠ G.T.vert (G.T.prevF (G.T.twin d₀)))
    (hYU : G.T.head d₀ ≠ G.T.vert (G.T.prevF d₀))
    (hYV : G.T.head d₀ ≠ G.T.vert (G.T.prevF (G.T.twin d₀)))
    (hUV : G.T.vert (G.T.prevF d₀) ≠ G.T.vert (G.T.prevF (G.T.twin d₀))) :
    PlaneTri D V :=
  let T := G.T
  let T' := T.flip d₀ hdisj
  let e₀ := T.twin d₀
  let d₁ := T.nextF d₀
  let d₂ := T.prevF d₀
  let e₁ := T.nextF e₀
  let e₂ := T.prevF e₀
  let X := T.vert d₀
  let Y := T.head d₀
  let U := T.vert d₂
  let W := T.vert e₂
  have hXY' : X ≠ Y := hXY
  have hXU' : X ≠ U := hXU
  have hXV' : X ≠ W := hXV
  have hYU' : Y ≠ U := hYU
  have hYV' : Y ≠ W := hYV
  have hUV' : U ≠ W := hUV
  have hd01 : d₀ ≠ d₁ := (T.nextF_ne d₀).symm
  have hd02 : d₀ ≠ d₂ := fun h => T.nextF_ne d₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
  have hd12 : d₁ ≠ d₂ := (T.nextF_ne d₁).symm
  have he01 : e₀ ≠ e₁ := (T.nextF_ne e₀).symm
  have he02 : e₀ ≠ e₂ := fun h => T.nextF_ne e₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
  have he12 : e₁ ≠ e₂ := (T.nextF_ne e₁).symm
  have hde_disj : ∀ x ∈ ({d₀, d₁, d₂} : Finset D), ∀ y ∈ ({e₀, e₁, e₂} : Finset D), x ≠ y := by
    intro x hx y hy heq; subst heq
    have hf : e₀ = d₀ ∨ e₀ = d₁ ∨ e₀ = d₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy
      · exact Or.inl hy.symm
      · right; right; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this; exact this.symm
      · right; left; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
      · exact Or.inr (Or.inl hy.symm)
      · left; have := congrArg T.prevF hy; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this.symm
      · right; right; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
      · exact Or.inr (Or.inr hy.symm)
      · right; left; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this
        dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this.symm
      · left; have := congrArg T.nextF hy; rw [T.nextF_prevF, T.nextF_prevF] at this; exact this.symm
    rcases hf with h | h | h
    · exact T.twin_ne d₀ h
    · exact hdisj.1 h
    · exact hdisj.2 h
  have hd0_e0 : d₀ ≠ e₀ := hde_disj d₀ (by simp) e₀ (by simp)
  have hd0_e1 : d₀ ≠ e₁ := hde_disj d₀ (by simp) e₁ (by simp)
  have hd0_e2 : d₀ ≠ e₂ := hde_disj d₀ (by simp) e₂ (by simp)
  have hd1_e0 : d₁ ≠ e₀ := hde_disj d₁ (by simp) e₀ (by simp)
  have hd1_e1 : d₁ ≠ e₁ := hde_disj d₁ (by simp) e₁ (by simp)
  have hd1_e2 : d₁ ≠ e₂ := hde_disj d₁ (by simp) e₂ (by simp)
  have hd2_e0 : d₂ ≠ e₀ := hde_disj d₂ (by simp) e₀ (by simp)
  have hd2_e1 : d₂ ≠ e₁ := hde_disj d₂ (by simp) e₁ (by simp)
  have hd2_e2 : d₂ ≠ e₂ := hde_disj d₂ (by simp) e₂ (by simp)
  have hv_e0 : T.vert e₀ = Y := rfl
  have hv_d1 : T.vert d₁ = Y := T.vert_nextF d₀
  have hv_e1 : T.vert e₁ = X := by
    have := T.vert_nextF e₀; dsimp only [e₀, e₁] at this ⊢; rwa [T.twin_invol] at this
  have hdegX2 : 2 ≤ G.deg X := by
    obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₀ e₁ hv_e1.symm
    have hk0 : k ≠ 0 := fun h => hd0_e1 (by rw [h] at hk; exact hk)
    change k < G.deg X at hkl; omega
  have hdegY2 : 2 ≤ G.deg Y := by
    obtain ⟨k, hkl, hk⟩ := G.rotV_trans e₀ d₁ (hv_e0.trans hv_d1.symm)
    have hk0 : k ≠ 0 := fun h => hd1_e0 (by rw [h] at hk; exact hk.symm)
    change k < G.deg Y at hkl; omega
  -- Exact formulas for `T'.vert` and `T'.rotV`:
  have hT'_tw : ∀ d, T'.twin d = T.twin d := fun _ => rfl
  have hT'_vert : ∀ d, T'.vert d = if d = d₀ then W else if d = e₀ then U else T.vert d := fun _ => rfl
  have hT'_nf : ∀ d, T'.nextF d =
      if d = d₀ then d₂ else if d = d₂ then e₁ else if d = e₁ then d₀
      else if d = e₀ then e₂ else if d = e₂ then d₁ else if d = d₁ then e₀
      else T.nextF d := fun _ => rfl
  have hT'_nf_d0 : T'.nextF d₀ = d₂ := by rw [hT'_nf]; simp
  have hT'_nf_d2 : T'.nextF d₂ = e₁ := by rw [hT'_nf]; simp [hd02.symm]
  have hT'_nf_e1 : T'.nextF e₁ = d₀ := by rw [hT'_nf]; simp [hd0_e1.symm, hd2_e1.symm]
  have hT'_nf_e0 : T'.nextF e₀ = e₂ := by rw [hT'_nf]; simp [hd0_e0.symm, hd2_e0.symm, he01]
  have hT'_nf_e2 : T'.nextF e₂ = d₁ := by rw [hT'_nf]; simp [hd0_e2.symm, hd2_e2.symm, he12.symm, he02.symm]
  have hT'_nf_d1 : T'.nextF d₁ = e₀ := by rw [hT'_nf]; simp [hd01.symm, hd12, hd1_e1, hd1_e0, hd1_e2]
  have hT'_pf_d0 : T'.prevF d₀ = e₁ := by unfold DartTri.prevF; rw [hT'_nf_d0, hT'_nf_d2]
  have hT'_pf_d2 : T'.prevF d₂ = d₀ := by unfold DartTri.prevF; rw [hT'_nf_d2, hT'_nf_e1]
  have hT'_pf_e1 : T'.prevF e₁ = d₂ := by unfold DartTri.prevF; rw [hT'_nf_e1, hT'_nf_d0]
  have hT'_pf_e0 : T'.prevF e₀ = d₁ := by unfold DartTri.prevF; rw [hT'_nf_e0, hT'_nf_e2]
  have hT'_pf_e2 : T'.prevF e₂ = e₀ := by unfold DartTri.prevF; rw [hT'_nf_e2, hT'_nf_d1]
  have hT'_pf_d1 : T'.prevF d₁ = e₂ := by unfold DartTri.prevF; rw [hT'_nf_d1, hT'_nf_e0]
  have hT'_pf_out : ∀ d, d ≠ d₀ → d ≠ d₁ → d ≠ d₂ → d ≠ e₀ → d ≠ e₁ → d ≠ e₂ → T'.prevF d = T.prevF d := by
    intro d h0 h1 h2 h3 h4 h5
    have hnf_out : T.nextF d ≠ d₀ ∧ T.nextF d ≠ d₁ ∧ T.nextF d ≠ d₂ ∧
        T.nextF d ≠ e₀ ∧ T.nextF d ≠ e₁ ∧ T.nextF d ≠ e₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact h2 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact this)
      · intro h; exact h0 (by have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this)
      · intro h; exact h1 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this)
      · intro h; exact h5 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact this)
      · intro h; exact h3 (by have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this)
      · intro h; exact h4 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; dsimp only [e₁, e₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this)
    unfold DartTri.prevF
    simp only [hT'_nf, h0, h1, h2, h3, h4, h5, ↓reduceIte,
      hnf_out.1, hnf_out.2.1, hnf_out.2.2.1, hnf_out.2.2.2.1, hnf_out.2.2.2.2.1, hnf_out.2.2.2.2.2]
  have hrot_e1 : T.rotV e₁ = d₀ := by
    unfold DartTri.rotV; dsimp only [e₁]; rw [T.prevF_nextF]; exact T.twin_invol d₀
  have hrot_d1 : T.rotV d₁ = e₀ := by
    unfold DartTri.rotV; dsimp only [d₁]; rw [T.prevF_nextF]
  have hrot'_e1 : T'.rotV e₁ = T.rotV d₀ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_e1]
  have hrot'_d1 : T'.rotV d₁ = T.rotV e₀ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_d1]
  have hrot'_d2 : T'.rotV d₂ = e₀ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_d2]
  have hrot'_e0 : T'.rotV e₀ = T.rotV d₂ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_e0]; dsimp only [d₂, DartTri.prevF]; rw [T.nextF_cube]
  have hrot'_e2 : T'.rotV e₂ = d₀ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_e2]; exact T.twin_invol d₀
  have hrot'_d0 : T'.rotV d₀ = T.rotV e₂ := by
    unfold DartTri.rotV; rw [hT'_tw, hT'_pf_d0]; dsimp only [e₂, DartTri.prevF]; rw [T.nextF_cube]
  -- Define new degree function `deg'` and support `suppV'`:
  let deg' : V → ℕ := fun v =>
    if v = X then G.deg X - 1
    else if v = Y then G.deg Y - 1
    else if v = U then G.deg U + 1
    else if v = W then G.deg W + 1
    else G.deg v
  have hdeg'_X : deg' X = G.deg X - 1 := by simp [deg']
  have hdeg'_Y : deg' Y = G.deg Y - 1 := by simp [deg', hXY'.symm]
  have hdeg'_U : deg' U = G.deg U + 1 := by simp [deg', hXU'.symm, hYU'.symm]
  have hdeg'_W : deg' W = G.deg W + 1 := by simp [deg', hXV'.symm, hYV'.symm, hUV'.symm]
  have hdeg'_other : ∀ v, v ≠ X → v ≠ Y → v ≠ U → v ≠ W → deg' v = G.deg v := by
    intro v h1 h2 h3 h4; simp [deg', h1, h2, h3, h4]
  -- Exact `T'.rotV` characterization on each vertex orbit:
  have hX_prev : T.rotV^[G.deg X - 1] d₀ = e₁ := by
    have h1 : T.rotV (T.rotV^[G.deg X - 1] d₀) = d₀ := by
      rw [← Function.iterate_succ_apply' T.rotV (G.deg X - 1) d₀,
          show (G.deg X - 1).succ = G.deg X by omega]
      exact G.rotV_pow_deg d₀
    have h2 : T.rotV e₁ = d₀ := hrot_e1
    have := congrArg T.rotVInv (h1.trans h2.symm)
    rwa [T.rotVInv_rotV, T.rotVInv_rotV] at this
  have hY_prev : T.rotV^[G.deg Y - 1] e₀ = d₁ := by
    have h1 : T.rotV (T.rotV^[G.deg Y - 1] e₀) = e₀ := by
      rw [← Function.iterate_succ_apply' T.rotV (G.deg Y - 1) e₀,
          show (G.deg Y - 1).succ = G.deg Y by omega]
      exact G.rotV_pow_deg e₀
    have h2 : T.rotV d₁ = e₀ := hrot_d1
    have := congrArg T.rotVInv (h1.trans h2.symm)
    rwa [T.rotVInv_rotV, T.rotVInv_rotV] at this
  -- On `X`'s new darts (`T.vert d = X ∧ d ≠ d₀`), `T'.rotV` matches the delete-orbit map!
  have hT'_rot_X : ∀ d, T'.vert d = X →
      T'.rotV d = if d = T.rotV^[G.deg X - 1] d₀ then T.rotV d₀ else T.rotV d := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hXV (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    have he0 : d ≠ e₀ := fun h => hXU (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd.symm)
    have hTd : T.vert d = X := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
    have hd1 : d ≠ d₁ := fun h => hXY (by rw [h, hv_d1] at hTd; exact hTd.symm)
    have hd2 : d ≠ d₂ := fun h => hXU (by rw [h] at hTd; exact hTd.symm)
    have he2 : d ≠ e₂ := fun h => hXV (by rw [h] at hTd; exact hTd.symm)
    rw [hX_prev]
    by_cases he1 : d = e₁
    · rw [he1, if_pos rfl]; exact hrot'_e1
    · rw [if_neg he1]; unfold DartTri.rotV; rw [hT'_tw, hT'_pf_out d hd0 hd1 hd2 he0 he1 he2]
  have hT'_rot_Y : ∀ d, T'.vert d = Y →
      T'.rotV d = if d = T.rotV^[G.deg Y - 1] e₀ then T.rotV e₀ else T.rotV d := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hYV (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    have he0 : d ≠ e₀ := fun h => hYU (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd.symm)
    have hTd : T.vert d = Y := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
    have he1 : d ≠ e₁ := fun h => hXY (by rw [h, hv_e1] at hTd; exact hTd)
    have hd2 : d ≠ d₂ := fun h => hYU (by rw [h] at hTd; exact hTd.symm)
    have he2 : d ≠ e₂ := fun h => hYV (by rw [h] at hTd; exact hTd.symm)
    rw [hY_prev]
    by_cases hd1 : d = d₁
    · rw [hd1, if_pos rfl]; exact hrot'_d1
    · rw [if_neg hd1]; unfold DartTri.rotV; rw [hT'_tw, hT'_pf_out d hd0 hd1 hd2 he0 he1 he2]
  have hT'_rot_U : ∀ d, T'.vert d = U →
      T'.rotV d = if d = d₂ then e₀ else if d = e₀ then T.rotV d₂ else T.rotV d := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hUV' (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    by_cases he0 : d = e₀
    · rw [he0, if_neg hd2_e0.symm, if_pos rfl]; exact hrot'_e0
    · have hTd : T.vert d = U := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
      have hd1 : d ≠ d₁ := fun h => hYU' (by rw [h, hv_d1] at hTd; exact hTd)
      have he1 : d ≠ e₁ := fun h => hXU' (by rw [h, hv_e1] at hTd; exact hTd)
      have he2 : d ≠ e₂ := fun h => hUV' (by rw [h] at hTd; exact hTd.symm)
      by_cases hd2 : d = d₂
      · rw [hd2, if_pos rfl]; exact hrot'_d2
      · rw [if_neg hd2, if_neg he0]; unfold DartTri.rotV; rw [hT'_tw, hT'_pf_out d hd0 hd1 hd2 he0 he1 he2]
  have hT'_rot_W : ∀ d, T'.vert d = W →
      T'.rotV d = if d = e₂ then d₀ else if d = d₀ then T.rotV e₂ else T.rotV d := by
    intro d hd
    have he0 : d ≠ e₀ := fun h => hUV' (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd)
    by_cases hd0 : d = d₀
    · rw [hd0, if_neg hd0_e2, if_pos rfl]; exact hrot'_d0
    · have hTd : T.vert d = W := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
      have hd1 : d ≠ d₁ := fun h => hYV' (by rw [h, hv_d1] at hTd; exact hTd)
      have he1 : d ≠ e₁ := fun h => hXV' (by rw [h, hv_e1] at hTd; exact hTd)
      have hd2 : d ≠ d₂ := fun h => hUV' (by rw [h] at hTd; exact hTd)
      by_cases he2 : d = e₂
      · rw [he2, if_pos rfl]; exact hrot'_e2
      · rw [if_neg he2, if_neg hd0]; unfold DartTri.rotV; rw [hT'_tw, hT'_pf_out d hd0 hd1 hd2 he0 he1 he2]
  have hT'_rot_other : ∀ d, T'.vert d ≠ X → T'.vert d ≠ Y → T'.vert d ≠ U → T'.vert d ≠ W →
      T'.rotV d = T.rotV d ∧ T.vert d = T'.vert d := by
    intro d hX hY hU hW
    have hd0 : d ≠ d₀ := fun h => hW (by rw [h, hT'_vert, if_pos rfl])
    have he0 : d ≠ e₀ := fun h => hU (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl])
    have hTd : T.vert d = T'.vert d := by rw [hT'_vert, if_neg hd0, if_neg he0]
    have hd1 : d ≠ d₁ := fun h => hY (by rw [← hTd, h, hv_d1])
    have he1 : d ≠ e₁ := fun h => hX (by rw [← hTd, h, hv_e1])
    have hd2 : d ≠ d₂ := fun h => hU (by rw [← hTd, h])
    have he2 : d ≠ e₂ := fun h => hW (by rw [← hTd, h])
    exact ⟨by unfold DartTri.rotV; rw [hT'_tw, hT'_pf_out d hd0 hd1 hd2 he0 he1 he2], hTd⟩
  -- Orbit parameterization on each of the 4 modified vertices:
  have hiter_X : ∀ k : ℕ, ∀ j : Fin (G.deg X - 1),
      T'.rotV^[k] (T.rotV^[j.val + 1] d₀) = T.rotV^[((j.val + k) % (G.deg X - 1)) + 1] d₀ := by
    have hcor := cycle_delete_orbit T.rotV d₀ (G.deg X) hdegX2 (G.rotV_pow_deg d₀) (G.rotV_inj_lt d₀)
    intro k
    induction k with
    | zero => intro j; simpa using hcor 0 j
    | succ k ih =>
      intro j
      have hsub := hcor (k + 1) j
      have hsub0 := hcor k j
      rw [Function.iterate_succ_apply'] at hsub ⊢
      rw [ih j]
      have hvert_j : T'.vert (T.rotV^[((j.val + k) % (G.deg X - 1)) + 1] d₀) = X := by
        have hlt : (j.val + k) % (G.deg X - 1) + 1 < G.deg X := by
          have := Nat.mod_lt (j.val + k) (by omega : 0 < G.deg X - 1); omega
        have hTv : T.vert (T.rotV^[((j.val + k) % (G.deg X - 1)) + 1] d₀) = X :=
          vert_rotV_iter T _ d₀
        have hne0 : T.rotV^[((j.val + k) % (G.deg X - 1)) + 1] d₀ ≠ d₀ :=
          G.rotV_inj_lt d₀ _ (by omega) hlt
        have hnee0 : T.rotV^[((j.val + k) % (G.deg X - 1)) + 1] d₀ ≠ e₀ :=
          fun h => hXY' (hTv.symm.trans (by rw [h]; exact hv_e0))
        rw [hT'_vert, if_neg hne0, if_neg hnee0, hTv]
      rw [hT'_rot_X _ hvert_j, ← hsub0]
      exact hsub
  have hiter_Y : ∀ k : ℕ, ∀ j : Fin (G.deg Y - 1),
      T'.rotV^[k] (T.rotV^[j.val + 1] e₀) = T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀ := by
    have hcor := cycle_delete_orbit T.rotV e₀ (G.deg Y) hdegY2 (G.rotV_pow_deg e₀) (G.rotV_inj_lt e₀)
    intro k
    induction k with
    | zero => intro j; simpa using hcor 0 j
    | succ k ih =>
      intro j
      have hsub := hcor (k + 1) j
      have hsub0 := hcor k j
      rw [Function.iterate_succ_apply'] at hsub ⊢
      rw [ih j]
      have hvert_j : T'.vert (T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀) = Y := by
        have hlt : (j.val + k) % (G.deg Y - 1) + 1 < G.deg Y := by
          have := Nat.mod_lt (j.val + k) (by omega : 0 < G.deg Y - 1); omega
        have hTv : T.vert (T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀) = Y :=
          (vert_rotV_iter T _ e₀).trans hv_e0
        have hnee0 : T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀ ≠ e₀ :=
          G.rotV_inj_lt e₀ _ (by omega) hlt
        have hned0 : T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀ ≠ d₀ :=
          fun h => hXY' ((by rw [h] : T.vert (T.rotV^[((j.val + k) % (G.deg Y - 1)) + 1] e₀) = X).symm.trans hTv)
        rw [hT'_vert, if_neg hned0, if_neg hnee0, hTv]
      rw [hT'_rot_Y _ hvert_j, ← hsub0]
      exact hsub
  have hU_fresh : ∀ k < G.deg U, e₀ ≠ T.rotV^[k] d₂ := by
    intro k _ heq
    have hTv : T.vert (T.rotV^[k] d₂) = U := vert_rotV_iter T k d₂
    exact hYU' (hv_e0.symm.trans ((congrArg T.vert heq).trans hTv))
  have hW_fresh : ∀ k < G.deg W, d₀ ≠ T.rotV^[k] e₂ := by
    intro k _ heq
    have hTv : T.vert (T.rotV^[k] e₂) = W := vert_rotV_iter T k e₂
    exact hXV' ((congrArg T.vert heq).trans hTv)
  let gU : Fin (G.deg U + 1) → D := fun i => if i.val = 0 then e₀ else T.rotV^[i.val] d₂
  let gW : Fin (G.deg W + 1) → D := fun i => if i.val = 0 then d₀ else T.rotV^[i.val] e₂
  have hT'_vert_gU : ∀ i : Fin (G.deg U + 1), T'.vert (gU i) = U := by
    intro i; dsimp only [gU]
    split_ifs with h0
    · rw [hT'_vert, if_neg hd0_e0.symm, if_pos rfl]
    · have hTv : T.vert (T.rotV^[i.val] d₂) = U := vert_rotV_iter T i.val d₂
      have hne0 : T.rotV^[i.val] d₂ ≠ d₀ := fun h => hXU' ((congrArg T.vert h).symm.trans hTv)
      have hnee : T.rotV^[i.val] d₂ ≠ e₀ := fun h => hYU' (hv_e0.symm.trans ((congrArg T.vert h).symm.trans hTv))
      rw [hT'_vert, if_neg hne0, if_neg hnee, hTv]
  have hT'_vert_gW : ∀ i : Fin (G.deg W + 1), T'.vert (gW i) = W := by
    intro i; dsimp only [gW]
    split_ifs with h0
    · rw [hT'_vert, if_pos rfl]
    · have hTv : T.vert (T.rotV^[i.val] e₂) = W := vert_rotV_iter T i.val e₂
      have hne0 : T.rotV^[i.val] e₂ ≠ d₀ := fun h => hXV' ((congrArg T.vert h).symm.trans hTv)
      have hnee : T.rotV^[i.val] e₂ ≠ e₀ := fun h => hYV' (hv_e0.symm.trans ((congrArg T.vert h).symm.trans hTv))
      rw [hT'_vert, if_neg hne0, if_neg hnee, hTv]
  have hiter_U : ∀ k : ℕ, ∀ i : Fin (G.deg U + 1),
      T'.rotV^[k] (gU i) = gU ⟨(i.val + k) % (G.deg U + 1), Nat.mod_lt _ (by omega)⟩ := by
    have hcor := cycle_insert_orbit T.rotV d₂ e₀ (G.deg U) (G.deg_pos U)
      (G.rotV_pow_deg d₂) (G.rotV_inj_lt d₂) hU_fresh
    intro k
    induction k with
    | zero => intro i; simpa [gU] using hcor 0 i
    | succ k ih =>
      intro i
      have hsub := hcor (k + 1) i
      have hsub0 := hcor k i
      rw [Function.iterate_succ_apply'] at hsub ⊢
      rw [ih i, hT'_rot_U _ (hT'_vert_gU _)]
      exact (congrArg (fun x => if x = d₂ then e₀ else if x = e₀ then T.rotV d₂ else T.rotV x) hsub0.symm).trans hsub
  have hiter_W : ∀ k : ℕ, ∀ i : Fin (G.deg W + 1),
      T'.rotV^[k] (gW i) = gW ⟨(i.val + k) % (G.deg W + 1), Nat.mod_lt _ (by omega)⟩ := by
    have hcor := cycle_insert_orbit T.rotV e₂ d₀ (G.deg W) (G.deg_pos W)
      (G.rotV_pow_deg e₂) (G.rotV_inj_lt e₂) hW_fresh
    intro k
    induction k with
    | zero => intro i; simpa [gW] using hcor 0 i
    | succ k ih =>
      intro i
      have hsub := hcor (k + 1) i
      have hsub0 := hcor k i
      rw [Function.iterate_succ_apply'] at hsub ⊢
      rw [ih i, hT'_rot_W _ (hT'_vert_gW _)]
      exact (congrArg (fun x => if x = e₂ then d₀ else if x = d₀ then T.rotV e₂ else T.rotV x) hsub0.symm).trans hsub
  have hgU_inj : Function.Injective gU := by
    intro i j heq; ext
    dsimp only [gU] at heq
    split_ifs at heq with hi hj
    · omega
    · exfalso
      by_cases hjn : j.val = G.deg U
      · rw [hjn, G.rotV_pow_deg d₂] at heq; exact hU_fresh 0 (G.deg_pos U) heq
      · exact hU_fresh j.val (by omega) heq
    · exfalso
      by_cases hin : i.val = G.deg U
      · rw [hin, G.rotV_pow_deg d₂] at heq; exact hU_fresh 0 (G.deg_pos U) heq.symm
      · exact hU_fresh i.val (by omega) heq.symm
    · have ha : i.val % G.deg U < G.deg U := Nat.mod_lt _ (G.deg_pos U)
      have hb : j.val % G.deg U < G.deg U := Nat.mod_lt _ (G.deg_pos U)
      have hred : ∀ m : ℕ, m ≤ G.deg U → 0 < m → T.rotV^[m] d₂ = T.rotV^[m % G.deg U] d₂ := by
        intro m hm1 hm0
        by_cases hme : m = G.deg U
        · rw [hme, Nat.mod_self, G.rotV_pow_deg d₂]; rfl
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [hred i.val (by omega) (by omega), hred j.val (by omega) (by omega)] at heq
      have hmeq := cycle_orbit_inj T.rotV d₂ (G.deg U) (G.rotV_pow_deg d₂) (G.rotV_inj_lt d₂) ha hb heq
      by_cases hin : i.val = G.deg U <;> by_cases hjn : j.val = G.deg U
      · omega
      · rw [hin, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [hjn, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq; exact hmeq
  have hgW_inj : Function.Injective gW := by
    intro i j heq; ext
    dsimp only [gW] at heq
    split_ifs at heq with hi hj
    · omega
    · exfalso
      by_cases hjn : j.val = G.deg W
      · rw [hjn, G.rotV_pow_deg e₂] at heq; exact hW_fresh 0 (G.deg_pos W) heq
      · exact hW_fresh j.val (by omega) heq
    · exfalso
      by_cases hin : i.val = G.deg W
      · rw [hin, G.rotV_pow_deg e₂] at heq; exact hW_fresh 0 (G.deg_pos W) heq.symm
      · exact hW_fresh i.val (by omega) heq.symm
    · have ha : i.val % G.deg W < G.deg W := Nat.mod_lt _ (G.deg_pos W)
      have hb : j.val % G.deg W < G.deg W := Nat.mod_lt _ (G.deg_pos W)
      have hred : ∀ m : ℕ, m ≤ G.deg W → 0 < m → T.rotV^[m] e₂ = T.rotV^[m % G.deg W] e₂ := by
        intro m hm1 hm0
        by_cases hme : m = G.deg W
        · rw [hme, Nat.mod_self, G.rotV_pow_deg e₂]; rfl
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [hred i.val (by omega) (by omega), hred j.val (by omega) (by omega)] at heq
      have hmeq := cycle_orbit_inj T.rotV e₂ (G.deg W) (G.rotV_pow_deg e₂) (G.rotV_inj_lt e₂) ha hb heq
      by_cases hin : i.val = G.deg W <;> by_cases hjn : j.val = G.deg W
      · omega
      · rw [hin, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [hjn, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq; exact hmeq
  -- Surjectivity of each of the 4 orbit charts:
  have hX_chart : ∀ d, T'.vert d = X → ∃ j : Fin (G.deg X - 1), d = T.rotV^[j.val + 1] d₀ := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hXV' (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    have he0 : d ≠ e₀ := fun h => hXU' (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd.symm)
    have hTd : T.vert d = X := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
    obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₀ d hTd.symm
    change k < G.deg X at hkl
    have hk0 : k ≠ 0 := fun h => hd0 (by rw [h] at hk; exact hk.symm)
    exact ⟨⟨k - 1, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hk.symm⟩
  have hY_chart : ∀ d, T'.vert d = Y → ∃ j : Fin (G.deg Y - 1), d = T.rotV^[j.val + 1] e₀ := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hYV' (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    have he0 : d ≠ e₀ := fun h => hYU' (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd.symm)
    have hTd : T.vert d = Y := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
    obtain ⟨k, hkl, hk⟩ := G.rotV_trans e₀ d (hv_e0.trans hTd.symm)
    change k < G.deg Y at hkl
    have hk0 : k ≠ 0 := fun h => he0 (by rw [h] at hk; exact hk.symm)
    exact ⟨⟨k - 1, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hk.symm⟩
  have hU_chart : ∀ d, T'.vert d = U → ∃ i : Fin (G.deg U + 1), d = gU i := by
    intro d hd
    have hd0 : d ≠ d₀ := fun h => hUV' (by rw [h, hT'_vert, if_pos rfl] at hd; exact hd.symm)
    by_cases he0 : d = e₀
    · exact ⟨⟨0, by omega⟩, by simp [gU, he0]⟩
    · have hTd : T.vert d = U := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
      obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₂ d hTd.symm
      change k < G.deg U at hkl
      by_cases hk0 : k = 0
      · exact ⟨⟨G.deg U, by omega⟩, by
          dsimp only [gU]; rw [if_neg (by have := G.deg_pos U; omega), G.rotV_pow_deg d₂]
          rw [hk0] at hk; exact hk.symm⟩
      · exact ⟨⟨k, by omega⟩, by dsimp only [gU]; rw [if_neg hk0]; exact hk.symm⟩
  have hW_chart : ∀ d, T'.vert d = W → ∃ i : Fin (G.deg W + 1), d = gW i := by
    intro d hd
    have he0 : d ≠ e₀ := fun h => hUV' (by rw [h, hT'_vert, if_neg hd0_e0.symm, if_pos rfl] at hd; exact hd)
    by_cases hd0 : d = d₀
    · exact ⟨⟨0, by omega⟩, by simp [gW, hd0]⟩
    · have hTd : T.vert d = W := by rw [hT'_vert, if_neg hd0, if_neg he0] at hd; exact hd
      obtain ⟨k, hkl, hk⟩ := G.rotV_trans e₂ d hTd.symm
      change k < G.deg W at hkl
      by_cases hk0 : k = 0
      · exact ⟨⟨G.deg W, by omega⟩, by
          dsimp only [gW]; rw [if_neg (by have := G.deg_pos W; omega), G.rotV_pow_deg e₂]
          rw [hk0] at hk; exact hk.symm⟩
      · exact ⟨⟨k, by omega⟩, by dsimp only [gW]; rw [if_neg hk0]; exact hk.symm⟩
  have hiter_other : ∀ d, T'.vert d ≠ X → T'.vert d ≠ Y → T'.vert d ≠ U → T'.vert d ≠ W →
      ∀ k : ℕ, T'.rotV^[k] d = T.rotV^[k] d := by
    intro d hX hY hU hW k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hTv : T.vert (T.rotV^[k] d) = T'.vert d :=
        (vert_rotV_iter T k d).trans (hT'_rot_other d hX hY hU hW).2
      have hT'v : T'.vert (T.rotV^[k] d) = T'.vert d := by
        have hd0 : T.rotV^[k] d ≠ d₀ := fun h => hX (by rw [← hTv, h])
        have he0 : T.rotV^[k] d ≠ e₀ := fun h => hY (by rw [← hTv, h]; rfl)
        rw [hT'_vert, if_neg hd0, if_neg he0, hTv]
      exact (hT'_rot_other _ (by rwa [hT'v]) (by rwa [hT'v]) (by rwa [hT'v]) (by rwa [hT'v])).1
  let suppV' : Finset V := G.suppV ∪ {X, Y, U, W}
  { T := T'
    deg := deg'
    deg_pos := fun v => by
      dsimp only [deg']; split_ifs <;> have := G.deg_pos v <;> omega
    exists_dart := fun v => by
      by_cases hX : v = X
      · subst hX; exact ⟨e₁, by rw [hT'_vert, if_neg hd0_e1.symm, if_neg he01.symm, hv_e1]⟩
      · by_cases hY : v = Y
        · subst hY; exact ⟨d₁, by rw [hT'_vert, if_neg hd01.symm, if_neg hd1_e0, hv_d1]⟩
        · by_cases hU : v = U
          · subst hU; exact ⟨e₀, by rw [hT'_vert, if_neg hd0_e0.symm, if_pos rfl]⟩
          · by_cases hW : v = W
            · subst hW; exact ⟨d₀, by rw [hT'_vert, if_pos rfl]⟩
            · obtain ⟨d, hd⟩ := G.exists_dart v
              have hd0 : d ≠ d₀ := fun h => hX (by rw [← hd, h])
              have he0 : d ≠ e₀ := fun h => hY (by rw [← hd, h]; rfl)
              exact ⟨d, by rw [hT'_vert, if_neg hd0, if_neg he0, hd]⟩
    rotV_pow_deg := fun d => by
      by_cases hX : T'.vert d = X
      · rw [hX, hdeg'_X]; obtain ⟨j, rfl⟩ := hX_chart d hX
        rw [hiter_X, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · by_cases hY : T'.vert d = Y
        · rw [hY, hdeg'_Y]; obtain ⟨j, rfl⟩ := hY_chart d hY
          rw [hiter_Y, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · by_cases hU : T'.vert d = U
          · rw [hU, hdeg'_U]; obtain ⟨i, rfl⟩ := hU_chart d hU
            rw [hiter_U]; congr 1; ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · by_cases hW : T'.vert d = W
            · rw [hW, hdeg'_W]; obtain ⟨i, rfl⟩ := hW_chart d hW
              rw [hiter_W]; congr 1; ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [hdeg'_other _ hX hY hU hW, hiter_other d hX hY hU hW,
                  ← (hT'_rot_other d hX hY hU hW).2]
              exact G.rotV_pow_deg d
    rotV_inj_lt := fun d k hk0 hkl => by
      by_cases hX : T'.vert d = X
      · rw [hX, hdeg'_X] at hkl; obtain ⟨j, rfl⟩ := hX_chart d hX
        rw [hiter_X]; intro heq
        have hlt1 : (j.val + k) % (G.deg X - 1) + 1 < G.deg X := by
          have := Nat.mod_lt (j.val + k) (by omega : 0 < G.deg X - 1); omega
        have hEq := cycle_orbit_inj T.rotV d₀ (G.deg X) (G.rotV_pow_deg d₀) (G.rotV_inj_lt d₀)
          hlt1 (by omega) heq
        have hmod : (j.val + k) % (G.deg X - 1) = j.val := by omega
        by_cases hlt : j.val + k < G.deg X - 1
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : j.val + k = (j.val + k - (G.deg X - 1)) + (G.deg X - 1) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · by_cases hY : T'.vert d = Y
        · rw [hY, hdeg'_Y] at hkl; obtain ⟨j, rfl⟩ := hY_chart d hY
          rw [hiter_Y]; intro heq
          have hlt1 : (j.val + k) % (G.deg Y - 1) + 1 < G.deg Y := by
            have := Nat.mod_lt (j.val + k) (by omega : 0 < G.deg Y - 1); omega
          have hEq := cycle_orbit_inj T.rotV e₀ (G.deg Y) (G.rotV_pow_deg e₀) (G.rotV_inj_lt e₀)
            hlt1 (by omega) heq
          have hmod : (j.val + k) % (G.deg Y - 1) = j.val := by omega
          by_cases hlt : j.val + k < G.deg Y - 1
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have hsub : j.val + k = (j.val + k - (G.deg Y - 1)) + (G.deg Y - 1) := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hU : T'.vert d = U
          · rw [hU, hdeg'_U] at hkl; obtain ⟨i, rfl⟩ := hU_chart d hU
            rw [hiter_U]; intro heq
            have hmod : (i.val + k) % (G.deg U + 1) = i.val := congrArg Fin.val (hgU_inj heq)
            by_cases hlt : i.val + k < G.deg U + 1
            · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
            · have hsub : i.val + k = (i.val + k - (G.deg U + 1)) + (G.deg U + 1) := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · by_cases hW : T'.vert d = W
            · rw [hW, hdeg'_W] at hkl; obtain ⟨i, rfl⟩ := hW_chart d hW
              rw [hiter_W]; intro heq
              have hmod : (i.val + k) % (G.deg W + 1) = i.val := congrArg Fin.val (hgW_inj heq)
              by_cases hlt : i.val + k < G.deg W + 1
              · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
              · have hsub : i.val + k = (i.val + k - (G.deg W + 1)) + (G.deg W + 1) := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [hdeg'_other _ hX hY hU hW] at hkl
              rw [hiter_other d hX hY hU hW]
              rw [← (hT'_rot_other d hX hY hU hW).2] at hkl
              exact G.rotV_inj_lt d k hk0 hkl
    rotV_trans := fun d₁' d₂' hveq => by
      by_cases hX : T'.vert d₁' = X
      · rw [hX, hdeg'_X]
        obtain ⟨j₁, rfl⟩ := hX_chart d₁' hX
        obtain ⟨j₂, rfl⟩ := hX_chart d₂' (hveq.symm.trans hX)
        set k := (j₂.val + (G.deg X - 1) - j₁.val) % (G.deg X - 1)
        refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
        rw [hiter_X]; congr 2
        have h1 : j₁.val + k ≡ j₂.val [MOD (G.deg X - 1)] := by
          have := Nat.ModEq.add_left j₁.val (Nat.mod_modEq (j₂.val + (G.deg X - 1) - j₁.val) (G.deg X - 1))
          have hsum : j₁.val + (j₂.val + (G.deg X - 1) - j₁.val) = j₂.val + (G.deg X - 1) := by omega
          rw [hsum] at this
          exact this.trans (by rw [Nat.ModEq, Nat.add_mod_right])
        exact Eq.trans h1 (Nat.mod_eq_of_lt j₂.isLt)
      · by_cases hY : T'.vert d₁' = Y
        · rw [hY, hdeg'_Y]
          obtain ⟨j₁, rfl⟩ := hY_chart d₁' hY
          obtain ⟨j₂, rfl⟩ := hY_chart d₂' (hveq.symm.trans hY)
          set k := (j₂.val + (G.deg Y - 1) - j₁.val) % (G.deg Y - 1)
          refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
          rw [hiter_Y]; congr 2
          have h1 : j₁.val + k ≡ j₂.val [MOD (G.deg Y - 1)] := by
            have := Nat.ModEq.add_left j₁.val (Nat.mod_modEq (j₂.val + (G.deg Y - 1) - j₁.val) (G.deg Y - 1))
            have hsum : j₁.val + (j₂.val + (G.deg Y - 1) - j₁.val) = j₂.val + (G.deg Y - 1) := by omega
            rw [hsum] at this
            exact this.trans (by rw [Nat.ModEq, Nat.add_mod_right])
          exact Eq.trans h1 (Nat.mod_eq_of_lt j₂.isLt)
        · by_cases hU : T'.vert d₁' = U
          · rw [hU, hdeg'_U]
            obtain ⟨i₁, rfl⟩ := hU_chart d₁' hU
            obtain ⟨i₂, rfl⟩ := hU_chart d₂' (hveq.symm.trans hU)
            set k := (i₂.val + (G.deg U + 1) - i₁.val) % (G.deg U + 1)
            refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
            rw [hiter_U]; congr 1; ext; dsimp only
            have h1 : i₁.val + k ≡ i₂.val [MOD (G.deg U + 1)] := by
              have := Nat.ModEq.add_left i₁.val (Nat.mod_modEq (i₂.val + (G.deg U + 1) - i₁.val) (G.deg U + 1))
              have hsum : i₁.val + (i₂.val + (G.deg U + 1) - i₁.val) = i₂.val + (G.deg U + 1) := by omega
              rw [hsum] at this
              exact this.trans (by rw [Nat.ModEq, Nat.add_mod_right])
            exact Eq.trans h1 (Nat.mod_eq_of_lt i₂.isLt)
          · by_cases hW : T'.vert d₁' = W
            · rw [hW, hdeg'_W]
              obtain ⟨i₁, rfl⟩ := hW_chart d₁' hW
              obtain ⟨i₂, rfl⟩ := hW_chart d₂' (hveq.symm.trans hW)
              set k := (i₂.val + (G.deg W + 1) - i₁.val) % (G.deg W + 1)
              refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
              rw [hiter_W]; congr 1; ext; dsimp only
              have h1 : i₁.val + k ≡ i₂.val [MOD (G.deg W + 1)] := by
                have := Nat.ModEq.add_left i₁.val (Nat.mod_modEq (i₂.val + (G.deg W + 1) - i₁.val) (G.deg W + 1))
                have hsum : i₁.val + (i₂.val + (G.deg W + 1) - i₁.val) = i₂.val + (G.deg W + 1) := by omega
                rw [hsum] at this
                exact this.trans (by rw [Nat.ModEq, Nat.add_mod_right])
              exact Eq.trans h1 (Nat.mod_eq_of_lt i₂.isLt)
            · have h1 := hT'_rot_other d₁' hX hY hU hW
              have h2 := hT'_rot_other d₂' (by rwa [← hveq]) (by rwa [← hveq]) (by rwa [← hveq]) (by rwa [← hveq])
              obtain ⟨k, hkl, hk⟩ := G.rotV_trans d₁' d₂' (h1.2.trans (hveq.trans h2.2.symm))
              refine ⟨k, by rw [hdeg'_other _ hX hY hU hW, ← h1.2]; exact hkl, ?_⟩
              rw [hiter_other d₁' hX hY hU hW]; exact hk
    suppV := suppV'
    deg_eq_six_of_notMem := fun v hv => by
      simp only [suppV', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [hdeg'_other v hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2]
      exact G.deg_eq_six_of_notMem v hv.1
    sum_defc_zero := by
      have hsub : G.suppV ⊆ suppV' := Finset.subset_union_left
      have hgold : ∑ v ∈ suppV', ((G.deg v : ℤ) - 6) = 0 := by
        rw [← Finset.sum_subset hsub (fun v _ hv => by rw [G.deg_eq_six_of_notMem v hv]; norm_num)]
        exact G.sum_defc_zero
      have hdiff : ∀ v ∈ suppV', ((deg' v : ℤ) - 6) = ((G.deg v : ℤ) - 6) +
          ((if v = U then (1 : ℤ) else 0) + (if v = W then 1 else 0) -
           (if v = X then 1 else 0) - (if v = Y then 1 else 0)) := by
        intro v _
        dsimp only [deg']
        by_cases h1 : v = X
        · subst h1; simp only [hXY', hXU', hXV', ↓reduceIte]; have := hdegX2; omega
        · by_cases h2 : v = Y
          · subst h2; simp only [hXY'.symm, hYU', hYV', ↓reduceIte]; have := hdegY2; omega
          · by_cases h3 : v = U
            · subst h3; simp only [hXU'.symm, hYU'.symm, hUV', ↓reduceIte]; push_cast; ring
            · by_cases h4 : v = W
              · subst h4; simp only [hXV'.symm, hYV'.symm, hUV'.symm, ↓reduceIte]; push_cast; ring
              · simp only [h1, h2, h3, h4, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hgold, zero_add]
      have hmem : X ∈ suppV' ∧ Y ∈ suppV' ∧ U ∈ suppV' ∧ W ∈ suppV' := by
        simp [suppV']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem.1,
        hmem.2.1, hmem.2.2.1, hmem.2.2.2, ↓reduceIte]
      ring }

end PlaneTriFlip

/-! ### `HomotopyDiskPlane`: flip-invariant planar-disk homotopy interface -/

/-- Minimal flip-invariant combinatorial planar-disk interface with standard triangular
lattice exterior (`R² - 2` faces inside any sufficiently large standard triangle of side `R`),
primal `H¹ = 0`, dual connectivity, strict-interior vertex connectivity, and flat collar walks
along `∂DiskD`. -/
structure HomotopyDiskPlane (D V : Type*) extends PlaneTri D V where
  large_disk_h1 : ∀ (F₀ : Finset D), ∃ (R : ℕ) (DiskD : Finset D) (bdryFrame : D → DevFrame) (d_bd : D),
    2 ≤ R ∧
    F₀ ⊆ DiskD ∧
    (∀ d ∈ DiskD, T.nextF d ∈ DiskD) ∧
    (∀ d : D, T.vert d ∈ suppV → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
    (∀ d ∈ F₀, ∀ e : D, (T.vert e = T.vert d ∨ T.vert e = T.head d) → e ∈ DiskD ∧ T.twin e ∈ DiskD) ∧
    DiskD.card = 3 * (R ^ 2 - 2) ∧
    PrimalH1Zero T DiskD ∧
    (∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD,
      DualReach T DiskD (DiskD.filter (fun x => T.twin x ∈ DiskD)) d₁ d₂) ∧
    -- Strict-interior vertex connectivity (A):
    (∀ u v : V,
      (∀ d : D, T.vert d = u → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      (∀ d : D, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      u ≠ v →
      ∃ (path : List D) (hne : path ≠ []),
        (∀ e ∈ path, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
          (∀ d : D, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
          (∀ d : D, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD)) ∧
        T.vert (path.head hne) = u ∧ T.head (path.getLast hne) = v ∧
        ∀ i : Fin (path.length - 1),
          T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega))) ∧
    -- Boundary structure & flat collar walks:
    let B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    let V_bd := B.image T.vert
    let Collar := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
    let C_col := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
    d_bd ∈ B ∧
    (∀ d ∈ B, T.head d ∈ V_bd) ∧
    (∀ α : V → ℤ, (∀ d ∈ B, α (T.head d) = α (T.vert d)) →
      ∃ c₀ : ℤ, ∀ d ∈ B, α (T.vert d) = c₀ ∧ α (T.head d) = c₀) ∧
    (∀ d ∈ B, deg (T.vert d) = 6 ∧ deg (T.head d) = 6) ∧
    (∀ v ∈ C_all.image T.head, v ∉ V_bd → ∀ d : D, T.head d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
    (∑ d ∈ B, dartShoelace (bdryFrame d) = (R ^ 2 : ℤ)) ∧
    (∑ d ∈ B, unitVec (bdryFrame d).2 = (0, 0)) ∧
    (∀ d ∈ B, ∃ w : List DartStep,
      DualWalkValid T Collar C_col d_bd w ∧ walkDart T d_bd w = d ∧
      walkDevFrame (bdryFrame d_bd) w = bdryFrame d)

namespace HomotopyDiskPlane

variable {D V : Type*}

set_option maxHeartbeats 800000 in
/-- **Lemma 5.1 (`HomotopyDiskPlane.flip`)**: flipping ANY edge `d₀` with four distinct diamond
vertices `(X, Y, U, V)` preserves the ENTIRE `HomotopyDiskPlane` structure (hence `DefectPlane`)! -/
noncomputable def flip (G : HomotopyDiskPlane D V) (d₀ : D)
    (hdisj : G.T.twin d₀ ≠ G.T.nextF d₀ ∧ G.T.twin d₀ ≠ G.T.prevF d₀)
    (hXY : G.T.vert d₀ ≠ G.T.head d₀)
    (hXU : G.T.vert d₀ ≠ G.T.vert (G.T.prevF d₀))
    (hXV : G.T.vert d₀ ≠ G.T.vert (G.T.prevF (G.T.twin d₀)))
    (hYU : G.T.head d₀ ≠ G.T.vert (G.T.prevF d₀))
    (hYV : G.T.head d₀ ≠ G.T.vert (G.T.prevF (G.T.twin d₀)))
    (hUV : G.T.vert (G.T.prevF d₀) ≠ G.T.vert (G.T.prevF (G.T.twin d₀))) :
    HomotopyDiskPlane D V :=
  let G' := G.toPlaneTri.flip d₀ hdisj hXY hXU hXV hYU hYV hUV
  { toPlaneTri := G'
    large_disk_h1 := fun F₁ => by
      set T := G.T
      set e₀ := T.twin d₀
      set d₁ := T.nextF d₀
      set d₂ := T.prevF d₀
      set e₁ := T.nextF e₀
      set e₂ := T.prevF e₀
      set X := T.vert d₀
      set Y := T.head d₀
      set U := T.vert d₂
      set W := T.vert e₂
      set T' := G'.T
      set Dia : Finset D := {d₀, d₁, d₂, e₀, e₁, e₂}
      obtain ⟨R, DiskD, bdryFrame, d_bd, hR2, hF0sub, hD_nf, hsupp, hF0int, hcard, hH1, hD_conn,
        hreach, hd_bd, hbdry_cyc, hbdry_conn, hbdry_deg6, hint_full, hbdry_sum, hbdry_vec0,
        hcollar⟩ := G.large_disk_h1 (F₁ ∪ Dia)
      have hT'_tw : ∀ d, T'.twin d = T.twin d := fun _ => rfl
      have hT'_vert : ∀ d, T'.vert d = if d = d₀ then W else if d = e₀ then U else T.vert d := fun _ => rfl
      have hT'_nf : ∀ d, T'.nextF d =
          if d = d₀ then d₂ else if d = d₂ then e₁ else if d = e₁ then d₀
          else if d = e₀ then e₂ else if d = e₂ then d₁ else if d = d₁ then e₀
          else T.nextF d := fun _ => rfl
      have hd01 : d₀ ≠ d₁ := (T.nextF_ne d₀).symm
      have hd02 : d₀ ≠ d₂ := fun h => T.nextF_ne d₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
      have hd12 : d₁ ≠ d₂ := (T.nextF_ne d₁).symm
      have he01 : e₀ ≠ e₁ := (T.nextF_ne e₀).symm
      have he02 : e₀ ≠ e₂ := fun h => T.nextF_ne e₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
      have he12 : e₁ ≠ e₂ := (T.nextF_ne e₁).symm
      have hde_disj : ∀ x ∈ ({d₀, d₁, d₂} : Finset D), ∀ y ∈ ({e₀, e₁, e₂} : Finset D), x ≠ y := by
        intro x hx y hy heq; subst heq
        have hf : e₀ = d₀ ∨ e₀ = d₁ ∨ e₀ = d₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy
          · exact Or.inl hy.symm
          · right; right; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this; exact this.symm
          · right; left; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
          · exact Or.inr (Or.inl hy.symm)
          · left; have := congrArg T.prevF hy; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this.symm
          · right; right; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
          · exact Or.inr (Or.inr hy.symm)
          · right; left; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this
            dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this.symm
          · left; have := congrArg T.nextF hy; rw [T.nextF_prevF, T.nextF_prevF] at this; exact this.symm
        rcases hf with h | h | h
        · exact T.twin_ne d₀ h
        · exact hdisj.1 h
        · exact hdisj.2 h
      have hd0_e0 : d₀ ≠ e₀ := hde_disj d₀ (by simp) e₀ (by simp)
      have hd0_e1 : d₀ ≠ e₁ := hde_disj d₀ (by simp) e₁ (by simp)
      have hd0_e2 : d₀ ≠ e₂ := hde_disj d₀ (by simp) e₂ (by simp)
      have hd1_e0 : d₁ ≠ e₀ := hde_disj d₁ (by simp) e₀ (by simp)
      have hd1_e1 : d₁ ≠ e₁ := hde_disj d₁ (by simp) e₁ (by simp)
      have hd1_e2 : d₁ ≠ e₂ := hde_disj d₁ (by simp) e₂ (by simp)
      have hd2_e0 : d₂ ≠ e₀ := hde_disj d₂ (by simp) e₀ (by simp)
      have hd2_e1 : d₂ ≠ e₁ := hde_disj d₂ (by simp) e₁ (by simp)
      have hd2_e2 : d₂ ≠ e₂ := hde_disj d₂ (by simp) e₂ (by simp)
      have hT'_nf_d0 : T'.nextF d₀ = d₂ := by rw [hT'_nf]; simp
      have hT'_nf_d2 : T'.nextF d₂ = e₁ := by rw [hT'_nf]; simp [hd02.symm]
      have hT'_nf_e1 : T'.nextF e₁ = d₀ := by rw [hT'_nf]; simp [hd0_e1.symm, hd2_e1.symm]
      have hT'_nf_e0 : T'.nextF e₀ = e₂ := by rw [hT'_nf]; simp [hd0_e0.symm, hd2_e0.symm, he01]
      have hT'_nf_e2 : T'.nextF e₂ = d₁ := by rw [hT'_nf]; simp [hd0_e2.symm, hd2_e2.symm, he12.symm, he02.symm]
      have hT'_nf_d1 : T'.nextF d₁ = e₀ := by rw [hT'_nf]; simp [hd01.symm, hd12, hd1_e1, hd1_e0, hd1_e2]
      have hT'_pf_d0 : T'.prevF d₀ = e₁ := by unfold DartTri.prevF; rw [hT'_nf_d0, hT'_nf_d2]
      have hT'_pf_d2 : T'.prevF d₂ = d₀ := by unfold DartTri.prevF; rw [hT'_nf_d2, hT'_nf_e1]
      have hT'_pf_e1 : T'.prevF e₁ = d₂ := by unfold DartTri.prevF; rw [hT'_nf_e1, hT'_nf_d0]
      have hT'_pf_e0 : T'.prevF e₀ = d₁ := by unfold DartTri.prevF; rw [hT'_nf_e0, hT'_nf_e2]
      have hT'_pf_e2 : T'.prevF e₂ = e₀ := by unfold DartTri.prevF; rw [hT'_nf_e2, hT'_nf_d1]
      have hT'_pf_d1 : T'.prevF d₁ = e₂ := by unfold DartTri.prevF; rw [hT'_nf_d1, hT'_nf_e0]
      have hd0_in : d₀ ∈ DiskD := hF0sub (by simp [Dia])
      have he0_in : e₀ ∈ DiskD := hF0sub (by simp [Dia])
      have hd1_in : d₁ ∈ DiskD := hD_nf d₀ hd0_in
      have hd2_in : d₂ ∈ DiskD := hD_nf d₁ hd1_in
      have he1_in : e₁ ∈ DiskD := hD_nf e₀ he0_in
      have he2_in : e₂ ∈ DiskD := hD_nf e₁ he1_in
      -- All 4 diamond vertices `X, Y, U, W` are strictly interior to `DiskD`!
      have hX_int : ∀ e : D, T.vert e = X → e ∈ DiskD ∧ T.twin e ∈ DiskD :=
        fun e he => hF0int d₀ (by simp [Dia]) e (Or.inl he)
      have hY_int : ∀ e : D, T.vert e = Y → e ∈ DiskD ∧ T.twin e ∈ DiskD :=
        fun e he => hF0int d₀ (by simp [Dia]) e (Or.inr he)
      have hU_int : ∀ e : D, T.vert e = U → e ∈ DiskD ∧ T.twin e ∈ DiskD :=
        fun e he => hF0int d₂ (by simp [Dia]) e (Or.inl he)
      have hW_int : ∀ e : D, T.vert e = W → e ∈ DiskD ∧ T.twin e ∈ DiskD :=
        fun e he => hF0int e₂ (by simp [Dia]) e (Or.inl he)
      -- Equivalence of strict interiority in `T` vs `T'`:
      have hstrict_iff : ∀ v : V,
          (∀ e : D, T'.vert e = v → e ∈ DiskD ∧ T'.twin e ∈ DiskD) ↔
          (∀ e : D, T.vert e = v → e ∈ DiskD ∧ T.twin e ∈ DiskD) := by
        intro v
        constructor
        · intro h e he
          by_cases he0' : e = d₀
          · subst he0'; exact ⟨hd0_in, he0_in⟩
          · by_cases he1' : e = e₀
            · subst he1'; exact ⟨he0_in, by rw [T.twin_invol]; exact hd0_in⟩
            · exact h e (by rw [hT'_vert, if_neg he0', if_neg he1']; exact he)
        · intro h e he
          by_cases he0' : e = d₀
          · subst he0'; exact ⟨hd0_in, he0_in⟩
          · by_cases he1' : e = e₀
            · subst he1'; exact ⟨he0_in, by rw [hT'_tw, T.twin_invol]; exact hd0_in⟩
            · rw [hT'_vert, if_neg he0', if_neg he1'] at he
              exact h e he
      have hD_nf' : ∀ d ∈ DiskD, T'.nextF d ∈ DiskD := by
        intro d hd; rw [hT'_nf]
        split_ifs <;> first | exact hd0_in | exact hd1_in | exact hd2_in | exact he0_in | exact he1_in | exact he2_in | exact hD_nf d hd
      -- Boundary set `B`, `C_all`, `V_bd`, `Collar`, `C_col` are IDENTICAL in `T` and `T'`!
      set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
      set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
      set V_bd := B.image T.vert
      have hB_not_d0 : ∀ d ∈ B, d ≠ d₀ ∧ d ≠ e₀ := by
        intro d hd
        have htw := (Finset.mem_filter.mp hd).2
        exact ⟨fun h => htw (h ▸ he0_in), fun h => htw (by rw [h, T.twin_invol]; exact hd0_in)⟩
      have hB_vert : ∀ d ∈ B, T'.vert d = T.vert d := fun d hd => by
        rw [hT'_vert, if_neg (hB_not_d0 d hd).1, if_neg (hB_not_d0 d hd).2]
      have hB_head : ∀ d ∈ B, T'.head d = T.head d := by
        intro d hd; unfold DartTri.head; rw [hT'_tw]
        have htw := (Finset.mem_filter.mp hd).2
        have h1 : T.twin d ≠ d₀ := fun h => htw (h ▸ hd0_in)
        have h2 : T.twin d ≠ e₀ := fun h => htw (h ▸ he0_in)
        rw [hT'_vert, if_neg h1, if_neg h2]
      have hVbd_eq : B.image T'.vert = V_bd := by
        ext v; simp only [V_bd, Finset.mem_image]
        exact ⟨fun ⟨d, hd, hv⟩ => ⟨d, hd, (hB_vert d hd) ▸ hv⟩,
               fun ⟨d, hd, hv⟩ => ⟨d, hd, (hB_vert d hd).symm ▸ hv⟩⟩
      have hXYUW_not_Vbd : X ∉ V_bd ∧ Y ∉ V_bd ∧ U ∉ V_bd ∧ W ∉ V_bd := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; rcases Finset.mem_image.mp h with ⟨d, hd, hdv⟩
          exact (Finset.mem_filter.mp hd).2 (hX_int d hdv).2
        · intro h; rcases Finset.mem_image.mp h with ⟨d, hd, hdv⟩
          exact (Finset.mem_filter.mp hd).2 (hY_int d hdv).2
        · intro h; rcases Finset.mem_image.mp h with ⟨d, hd, hdv⟩
          exact (Finset.mem_filter.mp hd).2 (hU_int d hdv).2
        · intro h; rcases Finset.mem_image.mp h with ⟨d, hd, hdv⟩
          exact (Finset.mem_filter.mp hd).2 (hW_int d hdv).2
      have hDia_vert_not_Vbd : ∀ d ∈ Dia, T.vert d ∉ V_bd ∧ T.head d ∉ V_bd ∧ T.vert (T.prevF d) ∉ V_bd := by
        have hv_d1 : T.vert d₁ = Y := T.vert_nextF d₀
        have hv_e1 : T.vert e₁ = X := by have := T.vert_nextF e₀; dsimp only [e₀, e₁] at this ⊢; rwa [T.twin_invol] at this
        have hhd_d1 : T.head d₁ = U := (T.vert_nextF d₁).symm
        have hhd_d2 : T.head d₂ = X := by have := T.vert_nextF d₂; dsimp only [d₂] at this; rw [T.nextF_prevF] at this; exact this.symm
        have hhd_e0 : T.head e₀ = X := by unfold DartTri.head; dsimp only [e₀]; rw [T.twin_invol]
        have hhd_e1 : T.head e₁ = W := (T.vert_nextF e₁).symm
        have hhd_e2 : T.head e₂ = Y := by have := T.vert_nextF e₂; dsimp only [e₂] at this; rw [T.nextF_prevF] at this; exact this.symm
        intro d hd
        simp only [Dia, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hXYUW_not_Vbd.1, hXYUW_not_Vbd.2.1, hXYUW_not_Vbd.2.2.1⟩
        · exact ⟨hv_d1.symm ▸ hXYUW_not_Vbd.2.1, hhd_d1.symm ▸ hXYUW_not_Vbd.2.2.1, by rw [T.prevF_nextF]; exact hXYUW_not_Vbd.1⟩
        · exact ⟨hXYUW_not_Vbd.2.2.1, hhd_d2.symm ▸ hXYUW_not_Vbd.1, by dsimp only [d₂, DartTri.prevF]; rw [T.nextF_cube]; exact hv_d1.symm ▸ hXYUW_not_Vbd.2.1⟩
        · exact ⟨hXYUW_not_Vbd.2.1, hhd_e0.symm ▸ hXYUW_not_Vbd.1, hXYUW_not_Vbd.2.2.2⟩
        · exact ⟨hv_e1.symm ▸ hXYUW_not_Vbd.1, hhd_e1.symm ▸ hXYUW_not_Vbd.2.2.2, by rw [T.prevF_nextF]; exact hXYUW_not_Vbd.2.1⟩
        · exact ⟨hXYUW_not_Vbd.2.2.2, hhd_e2.symm ▸ hXYUW_not_Vbd.2.1, by dsimp only [e₂, DartTri.prevF]; rw [T.nextF_cube]; exact hv_e1.symm ▸ hXYUW_not_Vbd.1⟩
      have hCollar_eq :
          DiskD.filter (fun x => T'.vert x ∈ V_bd ∨ T'.head x ∈ V_bd ∨ T'.vert (T'.prevF x) ∈ V_bd) =
          DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd) := by
        ext x; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
        by_cases hx : x ∈ Dia
        · have hnotT := hDia_vert_not_Vbd x hx
          have hnotT' : T'.vert x ∉ V_bd ∧ T'.head x ∉ V_bd ∧ T'.vert (T'.prevF x) ∉ V_bd := by
            have hmemV : ∀ y ∈ Dia, T'.vert y ∈ ({X, Y, U, W} : Finset V) := by
              intro y hy
              simp only [Dia, Finset.mem_insert, Finset.mem_singleton] at hy
              have hv_d1 : T.vert d₁ = Y := T.vert_nextF d₀
              have hv_e1 : T.vert e₁ = X := by have := T.vert_nextF e₀; dsimp only [e₀, e₁] at this ⊢; rwa [T.twin_invol] at this
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hT'_vert]; simp
              · rw [hT'_vert]; simp [hd01.symm, hd1_e0, hv_d1]
              · rw [hT'_vert]; simp [hd02.symm, hd2_e0, U]
              · rw [hT'_vert]; simp [hd0_e0.symm]
              · rw [hT'_vert]; simp [hd0_e1.symm, he01.symm, hv_e1]
              · rw [hT'_vert]; simp [hd0_e2.symm, he02.symm, W]
            have hnfDia : ∀ y ∈ Dia, T'.nextF y ∈ Dia := by
              intro y hy; simp only [Dia, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hT'_nf_d0]; simp
              · rw [hT'_nf_d1]; simp
              · rw [hT'_nf_d2]; simp
              · rw [hT'_nf_e0]; simp
              · rw [hT'_nf_e1]; simp
              · rw [hT'_nf_e2]; simp
            have hpfDia : T'.prevF x ∈ Dia := hnfDia _ (hnfDia x hx)
            have hnot_sub : ∀ v ∈ ({X, Y, U, W} : Finset V), v ∉ V_bd := by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact hXYUW_not_Vbd.1
              · exact hXYUW_not_Vbd.2.1
              · exact hXYUW_not_Vbd.2.2.1
              · exact hXYUW_not_Vbd.2.2.2
            exact ⟨hnot_sub _ (hmemV x hx),
                   by unfold DartTri.head; rw [← DartTri.vert_nextF T' x]; exact hnot_sub _ (hmemV _ (hnfDia x hx)),
                   hnot_sub _ (hmemV _ hpfDia)⟩
          simp [hnotT.1, hnotT.2.1, hnotT.2.2, hnotT'.1, hnotT'.2.1, hnotT'.2.2]
        · simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          have hnf_eq : T'.nextF x = T.nextF x := by
            rw [hT'_nf, if_neg hx.1, if_neg hx.2.2.1, if_neg hx.2.2.2.2.1,
                if_neg hx.2.2.2.1, if_neg hx.2.2.2.2.2, if_neg hx.2.1]
          have hnf_not : T.nextF x ∉ Dia := by
            intro hmem; apply hx.1; exfalso
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h | h | h
            · exact hx.2.2.1 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact this)
            · exact hx.1 (by have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this)
            · exact hx.2.1 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this)
            · exact hx.2.2.2.2.2 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact this)
            · exact hx.2.2.2.1 (by have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this)
            · exact hx.2.2.2.2.1 (by have := congrArg T.prevF h; rw [T.prevF_nextF] at this; dsimp only [e₁, e₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this)
          have hpf_eq : T'.prevF x = T.prevF x := by
            unfold DartTri.prevF; rw [hnf_eq, hT'_nf]
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnf_not
            rw [if_neg hnf_not.1, if_neg hnf_not.2.2.1, if_neg hnf_not.2.2.2.2.1,
                if_neg hnf_not.2.2.2.1, if_neg hnf_not.2.2.2.2.2, if_neg hnf_not.2.1]
          have hpf_not : T.prevF x ∉ Dia := by
            intro hmem; apply hnf_not
            have : T.nextF x = T.prevF (T.prevF x) := by unfold DartTri.prevF; rw [T.nextF_cube]
            rw [this]
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with h | h | h | h | h | h <;> rw [h]
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl (T.prevF_nextF d₀)
            · exact Or.inr (Or.inl (by dsimp only [d₁, d₂, DartTri.prevF]; rw [T.nextF_cube]))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (T.prevF_nextF e₀))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [e₁, e₂, DartTri.prevF]; rw [T.nextF_cube])))))
          simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnf_not hpf_not
          have hv1 : T'.vert x = T.vert x := by rw [hT'_vert, if_neg hx.1, if_neg hx.2.2.2.1]
          have hv2 : T'.head x = T.head x := by
            unfold DartTri.head
            rw [← DartTri.vert_nextF T' x, ← DartTri.vert_nextF T x, hnf_eq, hT'_vert, if_neg hnf_not.1, if_neg hnf_not.2.2.2.1]
          have hv3 : T'.vert (T'.prevF x) = T.vert (T.prevF x) := by
            rw [hpf_eq, hT'_vert, if_neg hpf_not.1, if_neg hpf_not.2.2.2.1]
          rw [hv1, hv2, hv3]
      have hCcol_eq :
          C_all.filter (fun x => T'.vert x ∈ V_bd ∨ T'.head x ∈ V_bd) =
          C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd) := by
        ext x; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
        by_cases hx : x = d₀ ∨ x = e₀
        · rcases hx with hx | hx
          · rw [hx]
            have h1 := hDia_vert_not_Vbd d₀ (by simp [Dia])
            have hT'v : T'.vert d₀ = W := by rw [hT'_vert, if_pos rfl]
            have hT'h : T'.head d₀ = U := by
              unfold DartTri.head; rw [hT'_tw, hT'_vert, if_neg hd0_e0.symm, if_pos rfl]
            simp [h1.1, h1.2.1, hT'v, hT'h, hXYUW_not_Vbd.2.2.1, hXYUW_not_Vbd.2.2.2]
          · rw [hx]
            have h1 := hDia_vert_not_Vbd e₀ (by simp [Dia])
            have hT'v : T'.vert e₀ = U := by rw [hT'_vert, if_neg hd0_e0.symm, if_pos rfl]
            have hT'h : T'.head e₀ = W := by
              unfold DartTri.head; rw [hT'_tw, show T.twin e₀ = d₀ from T.twin_invol d₀, hT'_vert, if_pos rfl]
            simp [h1.1, h1.2.1, hT'v, hT'h, hXYUW_not_Vbd.2.2.1, hXYUW_not_Vbd.2.2.2]
        · push Not at hx
          have htw_ne : T.twin x ≠ d₀ ∧ T.twin x ≠ e₀ :=
            ⟨fun h => hx.2 (by show x = T.twin d₀; rw [← h, T.twin_invol]),
             fun h => hx.1 (by have := congrArg T.twin h; rw [T.twin_invol, T.twin_invol] at this; exact this)⟩
          have hv1 : T'.vert x = T.vert x := by rw [hT'_vert, if_neg hx.1, if_neg hx.2]
          have hv2 : T'.head x = T.head x := by
            unfold DartTri.head; rw [hT'_tw, hT'_vert, if_neg htw_ne.1, if_neg htw_ne.2]
          rw [hv1, hv2]
      -- Dual connectivity of `DiskD` in `T'`: simulate every single step of `T` in `T'`!
      have hD_conn' : ∀ d₁' ∈ DiskD, ∀ d₂' ∈ DiskD,
          DualReach T' DiskD C_all d₁' d₂' := by
        have hreach_nf : ∀ d ∈ DiskD, DualReach T' DiskD C_all d (T.nextF d) := by
          intro d hd
          by_cases h0 : d = d₀
          · rw [h0]
            refine ⟨[.twin, .prevF], ⟨Finset.mem_filter.mpr ⟨hd0_in, he0_in⟩, he0_in, ?_⟩, ?_⟩
            · show T'.prevF e₀ ∈ DiskD; rw [hT'_pf_e0]; exact hd1_in
            · simp only [walkDart, stepDart, hT'_tw]; exact hT'_pf_e0
          · by_cases h1 : d = d₁
            · rw [h1]
              refine ⟨[.nextF, .twin, .nextF], ⟨hd1_in, ?_, ?_, ?_⟩, ?_⟩
              · rw [hT'_nf_d1]; exact Finset.mem_filter.mpr ⟨he0_in, by rw [T.twin_invol]; exact hd0_in⟩
              · rw [hT'_nf_d1, hT'_tw, T.twin_invol]; exact hd0_in
              · rw [hT'_nf_d1, hT'_tw, T.twin_invol, hT'_nf_d0]; exact hd2_in
              · change T'.nextF (T'.twin (T'.nextF d₁)) = T.nextF d₁
                rw [hT'_nf_d1, hT'_tw, show T.twin e₀ = d₀ from T.twin_invol d₀, hT'_nf_d0]; rfl
            · by_cases h2 : d = d₂
              · rw [h2]
                refine ⟨[.prevF], ⟨hd2_in, ?_⟩, ?_⟩
                · show T'.prevF d₂ ∈ DiskD; rw [hT'_pf_d2]; exact hd0_in
                · simp only [walkDart, stepDart, hT'_pf_d2]; exact (T.nextF_prevF d₀).symm
              · by_cases h3 : d = e₀
                · rw [h3]
                  refine ⟨[.twin, .prevF], ⟨Finset.mem_filter.mpr ⟨he0_in, by rw [T.twin_invol]; exact hd0_in⟩, ?_, ?_⟩, ?_⟩
                  · rw [hT'_tw, show T.twin e₀ = d₀ from T.twin_invol d₀]; exact hd0_in
                  · show T'.prevF (T'.twin e₀) ∈ DiskD; rw [hT'_tw, show T.twin e₀ = d₀ from T.twin_invol d₀, hT'_pf_d0]; exact he1_in
                  · change T'.prevF (T'.twin e₀) = e₁; rw [hT'_tw, show T.twin e₀ = d₀ from T.twin_invol d₀, hT'_pf_d0]
                · by_cases h4 : d = e₁
                  · rw [h4]
                    refine ⟨[.nextF, .twin, .nextF], ⟨he1_in, ?_, ?_, ?_⟩, ?_⟩
                    · rw [hT'_nf_e1]; exact Finset.mem_filter.mpr ⟨hd0_in, he0_in⟩
                    · rw [hT'_nf_e1, hT'_tw]; exact he0_in
                    · rw [hT'_nf_e1, hT'_tw, hT'_nf_e0]; exact he2_in
                    · change T'.nextF (T'.twin (T'.nextF e₁)) = T.nextF e₁
                      rw [hT'_nf_e1, hT'_tw, hT'_nf_e0]; rfl
                  · by_cases h5 : d = e₂
                    · rw [h5]
                      refine ⟨[.prevF], ⟨he2_in, ?_⟩, ?_⟩
                      · show T'.prevF e₂ ∈ DiskD; rw [hT'_pf_e2]; exact he0_in
                      · simp only [walkDart, stepDart, hT'_pf_e2]; exact (T.nextF_prevF e₀).symm
                    · refine ⟨[.nextF], ⟨hd, hD_nf' d hd⟩, ?_⟩
                      simp only [walkDart, stepDart, hT'_nf, if_neg h0, if_neg h2, if_neg h4, if_neg h3, if_neg h5, if_neg h1]
        have hstep_sim : ∀ d ∈ DiskD, ∀ s : DartStep,
            (s = .twin → d ∈ C_all) → DualReach T' DiskD C_all d (stepDart T d s) := by
          intro d hd s hs
          cases s with
          | twin => exact ⟨[.twin], ⟨hs rfl, (Finset.mem_filter.mp (hs rfl)).2⟩, rfl⟩
          | nextF => exact hreach_nf d hd
          | prevF =>
            obtain ⟨w₁, hv₁, he₁⟩ := hreach_nf d hd
            obtain ⟨w₂, hv₂, he₂⟩ := hreach_nf (T.nextF d) (hD_nf d hd)
            exact ⟨w₁ ++ w₂, dualWalkValid_append hv₁ (he₁ ▸ hv₂), by rw [walkDart_append, he₁, he₂]; rfl⟩
        intro d₁' hd₁' d₂' hd₂'
        obtain ⟨w, hv, he⟩ := hD_conn d₁' hd₁' d₂' hd₂'
        clear hD_conn
        induction w generalizing d₁' with
        | nil => exact ⟨[], hd₁', he⟩
        | cons s ss ih =>
          have hhs : (s = .twin → d₁' ∈ C_all) := by
            intro hs'; subst hs'; exact hv.1
          obtain ⟨w₁, hv₁, he₁⟩ := hstep_sim d₁' hd₁' s hhs
          have hnext_in : stepDart T d₁' s ∈ DiskD := by
            cases s with
            | nextF => exact hD_nf d₁' hd₁'
            | prevF => exact hD_nf _ (hD_nf d₁' hd₁')
            | twin  => exact (Finset.mem_filter.mp hv.1).2
          have hv_ss : DualWalkValid T DiskD C_all (stepDart T d₁' s) ss := by
            cases s <;> exact hv.2
          obtain ⟨w₂, hv₂, he₂⟩ := ih (stepDart T d₁' s) hnext_in hv_ss he
          exact ⟨w₁ ++ w₂, dualWalkValid_append hv₁ (he₁ ▸ hv₂), by rw [walkDart_append, he₁, he₂]⟩
      -- Strict-interior vertex connectivity `(A)` in `T'`: detour `d₀ ↦ [e₁, e₂]`, `e₀ ↦ [d₁, d₂]`!
      have hreach' : ∀ u v : V,
          (∀ d : D, T'.vert d = u → d ∈ DiskD ∧ T'.twin d ∈ DiskD) →
          (∀ d : D, T'.vert d = v → d ∈ DiskD ∧ T'.twin d ∈ DiskD) →
          u ≠ v →
          ∃ (path : List D) (hne : path ≠ []),
            (∀ e ∈ path, e ∈ DiskD ∧ T'.twin e ∈ DiskD ∧
              (∀ d : D, T'.vert d = T'.vert e → d ∈ DiskD ∧ T'.twin d ∈ DiskD) ∧
              (∀ d : D, T'.vert d = T'.head e → d ∈ DiskD ∧ T'.twin d ∈ DiskD)) ∧
            T'.vert (path.head hne) = u ∧ T'.head (path.getLast hne) = v ∧
            ∀ i : Fin (path.length - 1),
              T'.head (path[i.val]'(by omega)) = T'.vert (path[i.val + 1]'(by omega)) := by
        intro u v hu hv huv
        obtain ⟨path, hne, hpin, hphd, hplt, hpch⟩ :=
          hreach u v ((hstrict_iff u).mp hu) ((hstrict_iff v).mp hv) huv
        -- Replace `d₀` (`X → Y`) by `[e₁, e₂]` (`X → W → Y`) and `e₀` (`Y → X`) by `[d₁, d₂]` (`Y → U → X`)!
        let repl : D → List D := fun e => if e = d₀ then [e₁, e₂] else if e = e₀ then [d₁, d₂] else [e]
        have hrepl_ne : ∀ e, repl e ≠ [] := fun e => by dsimp only [repl]; split_ifs <;> simp
        have hv_d1 : T'.vert d₁ = Y := by rw [hT'_vert, if_neg hd01.symm, if_neg hd1_e0]; exact T.vert_nextF d₀
        have hv_e1 : T'.vert e₁ = X := by
          rw [hT'_vert, if_neg hd0_e1.symm, if_neg he01.symm]
          have := T.vert_nextF e₀; dsimp only [e₀, e₁] at this ⊢; rwa [T.twin_invol] at this
        have hv_d2 : T'.vert d₂ = U := by rw [hT'_vert, if_neg hd02.symm, if_neg hd2_e0]
        have hv_e2 : T'.vert e₂ = W := by rw [hT'_vert, if_neg hd0_e2.symm, if_neg he02.symm]
        have hhd_d1 : T'.head d₁ = U := by
          unfold DartTri.head; rw [← DartTri.vert_nextF T' d₁, hT'_nf_d1, hT'_vert, if_neg hd0_e0.symm, if_pos rfl]
        have hhd_d2 : T'.head d₂ = X := by
          unfold DartTri.head; rw [← DartTri.vert_nextF T' d₂, hT'_nf_d2, hv_e1]
        have hhd_e1 : T'.head e₁ = W := by
          unfold DartTri.head; rw [← DartTri.vert_nextF T' e₁, hT'_nf_e1, hT'_vert, if_pos rfl]
        have hhd_e2 : T'.head e₂ = Y := by
          unfold DartTri.head; rw [← DartTri.vert_nextF T' e₂, hT'_nf_e2, hv_d1]
        have hrepl_props : ∀ e, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
            (∀ d, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
            (∀ d, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
            (∀ x ∈ repl e, x ∈ DiskD ∧ T'.twin x ∈ DiskD ∧
              (∀ d, T'.vert d = T'.vert x → d ∈ DiskD ∧ T'.twin d ∈ DiskD) ∧
              (∀ d, T'.vert d = T'.head x → d ∈ DiskD ∧ T'.twin d ∈ DiskD)) ∧
            T'.vert ((repl e).head (hrepl_ne e)) = T.vert e ∧
            T'.head ((repl e).getLast (hrepl_ne e)) = T.head e ∧
            ∀ i : Fin ((repl e).length - 1),
              T'.head ((repl e)[i.val]'(by omega)) = T'.vert ((repl e)[i.val + 1]'(by omega)) := by
          intro e he
          dsimp only [repl]
          by_cases h0 : e = d₀
          · rw [h0]; simp only [↓reduceIte]
            refine ⟨?_, hv_e1, hhd_e2, ?_⟩
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ⟨he1_in, (hX_int e₁ (by have := T.vert_nextF e₀; dsimp only [e₀, e₁] at this ⊢; rwa [T.twin_invol] at this)).2,
                  fun d hd => (hstrict_iff X).mpr hX_int d (hd.trans hv_e1),
                  fun d hd => (hstrict_iff W).mpr hW_int d (hd.trans hhd_e1)⟩
              · exact ⟨he2_in, (hW_int e₂ rfl).2,
                  fun d hd => (hstrict_iff W).mpr hW_int d (hd.trans hv_e2),
                  fun d hd => (hstrict_iff Y).mpr hY_int d (hd.trans hhd_e2)⟩
            · intro i; have hi0 : i.val = 0 := by have := i.isLt; simp at this; omega
              simp only [hi0, List.getElem_cons_zero, List.getElem_cons_succ]; exact hhd_e1.trans hv_e2.symm
          · by_cases h1 : e = e₀
            · rw [h1]; simp only [hd0_e0.symm, ↓reduceIte]
              have hhd_e0 : T.head e₀ = X := by unfold DartTri.head; dsimp only [e₀]; rw [T.twin_invol]
              refine ⟨?_, hv_d1, hhd_d2.trans hhd_e0.symm, ?_⟩
              · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact ⟨hd1_in, (hY_int d₁ (T.vert_nextF d₀)).2,
                    fun d hd => (hstrict_iff Y).mpr hY_int d (hd.trans hv_d1),
                    fun d hd => (hstrict_iff U).mpr hU_int d (hd.trans hhd_d1)⟩
                · exact ⟨hd2_in, (hU_int d₂ rfl).2,
                    fun d hd => (hstrict_iff U).mpr hU_int d (hd.trans hv_d2),
                    fun d hd => (hstrict_iff X).mpr hX_int d (hd.trans hhd_d2)⟩
              · intro i; have hi0 : i.val = 0 := by have := i.isLt; simp [hd0_e0.symm] at this; omega
                simp only [hi0, List.getElem_cons_zero, List.getElem_cons_succ]; exact hhd_d1.trans hv_d2.symm
            · simp only [h0, h1, ↓reduceIte]
              have hte_ne : T.twin e ≠ d₀ ∧ T.twin e ≠ e₀ :=
                ⟨fun h => h1 (by show e = T.twin d₀; rw [← h, T.twin_invol]),
                 fun h => h0 (by have := congrArg T.twin h; rw [T.twin_invol, T.twin_invol] at this; exact this)⟩
              have hv_eq : T'.vert e = T.vert e := by rw [hT'_vert, if_neg h0, if_neg h1]
              have hh_eq : T'.head e = T.head e := by unfold DartTri.head; rw [hT'_tw, hT'_vert, if_neg hte_ne.1, if_neg hte_ne.2]
              refine ⟨?_, hv_eq, hh_eq, fun i => by have := i.isLt; simp [h0, h1] at this⟩
              intro x hx; simp only [List.mem_singleton] at hx; rw [hx]
              exact ⟨he.1, he.2.1,
                fun d hd => (hstrict_iff (T.vert e)).mpr he.2.2.1 d (hd.trans hv_eq),
                fun d hd => (hstrict_iff (T.head e)).mpr he.2.2.2 d (hd.trans hh_eq)⟩
        -- Assemble the concatenated path by induction on `path`!
        have hconcat : ∀ (L : List D) (hLne : L ≠ []),
            (∀ e ∈ L, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
              (∀ d, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
              (∀ d, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD)) →
            (∀ i : Fin (L.length - 1), T.head (L[i.val]'(by omega)) = T.vert (L[i.val + 1]'(by omega))) →
            ∃ (P' : List D) (hP'ne : P' ≠ []),
              (∀ x ∈ P', x ∈ DiskD ∧ T'.twin x ∈ DiskD ∧
                (∀ d, T'.vert d = T'.vert x → d ∈ DiskD ∧ T'.twin d ∈ DiskD) ∧
                (∀ d, T'.vert d = T'.head x → d ∈ DiskD ∧ T'.twin d ∈ DiskD)) ∧
              T'.vert (P'.head hP'ne) = T.vert (L.head hLne) ∧
              T'.head (P'.getLast hP'ne) = T.head (L.getLast hLne) ∧
              ∀ i : Fin (P'.length - 1),
                T'.head (P'[i.val]'(by omega)) = T'.vert (P'[i.val + 1]'(by omega)) := by
          intro L
          induction L with
          | nil => intro h; exact absurd rfl h
          | cons a rest ih =>
            intro _ hLin hLch
            obtain ⟨ha_in, ha_hd, ha_lt, ha_ch⟩ := hrepl_props a (hLin a (by simp))
            cases rest with
            | nil => exact ⟨repl a, hrepl_ne a, ha_in, ha_hd, ha_lt, ha_ch⟩
            | cons b bs =>
              have hrest_in : ∀ e ∈ b :: bs, _ := fun e he => hLin e (List.mem_cons_of_mem a he)
              have hrest_ch : ∀ i : Fin ((b :: bs).length - 1),
                  T.head ((b :: bs)[i.val]'(by omega)) = T.vert ((b :: bs)[i.val + 1]'(by omega)) :=
                fun i => hLch ⟨i.val + 1, by simp at i ⊢⟩
              obtain ⟨Q, hQne, hQin, hQhd, hQlt, hQch⟩ := ih (List.cons_ne_nil _ _) hrest_in hrest_ch
              have hab : T.head a = T.vert b := hLch ⟨0, by simp⟩
              have hne_app : repl a ++ Q ≠ [] := List.append_ne_nil_of_right_ne_nil _ hQne
              refine ⟨repl a ++ Q, hne_app, ?_, ?_, ?_, ?_⟩
              · intro x hx; rcases List.mem_append.mp hx with h1 | h2
                · exact ha_in x h1
                · exact hQin x h2
              · rw [List.head_append_of_ne_nil (hrepl_ne a)]; exact ha_hd
              · rw [List.getLast_append_of_ne_nil _ hQne]; exact hQlt
              · intro i
                have hlen_ra : 0 < (repl a).length := List.length_pos_of_ne_nil (hrepl_ne a)
                by_cases hi1 : i.val + 1 < (repl a).length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
                  exact ha_ch ⟨i.val, by omega⟩
                · by_cases hi0 : i.val < (repl a).length
                  · have hlast_ra : i.val = (repl a).length - 1 := by omega
                    rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
                    have hsub0 : i.val + 1 - (repl a).length = 0 := by omega
                    have hL1 : (repl a)[i.val]'hi0 = (repl a).getLast (hrepl_ne a) := by
                      rw [List.getLast_eq_getElem]; congr 1
                    have hR1 : Q[i.val + 1 - (repl a).length]'(by have hlen_app := List.length_append (as := repl a) (bs := Q); have hlt := i.isLt; omega) = Q.head hQne := by
                      rw [List.head_eq_getElem_zero]; congr 1
                    rw [hL1, hR1, ha_lt, hQhd]; exact hab
                  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                    have hstep : i.val + 1 - (repl a).length = (i.val - (repl a).length) + 1 := by omega
                    have hQlen : i.val - (repl a).length < Q.length - 1 := by
                      have hlen_app := List.length_append (as := repl a) (bs := Q); have hlt := i.isLt; omega
                    have := hQch ⟨i.val - (repl a).length, hQlen⟩
                    simpa only [hstep] using this
        obtain ⟨P', hP'ne, hP'in, hP'hd, hP'lt, hP'ch⟩ := hconcat path hne hpin hpch
        exact ⟨P', hP'ne, hP'in, hP'hd.trans hphd, hP'lt.trans hplt, hP'ch⟩
      -- Package all fields of `large_disk_h1` for `G'`!
      refine ⟨R, DiskD, bdryFrame, d_bd, hR2, Finset.Subset.trans Finset.subset_union_left hF0sub,
        hD_nf', ?_, ?_, hcard, primal_H1_flip_preserved T DiskD hD_nf d₀ hdisj hd0_in he0_in hH1,
        hD_conn', hreach', hd_bd, ?_, ?_, ?_, ?_, hbdry_sum, hbdry_vec0, ?_⟩
      · -- `suppV'` strictly interior:
        intro d hd
        change d ∈ DiskD ∧ T.twin d ∈ DiskD
        have hmem := hd
        simp only [G', PlaneTri.flip, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hv : T'.vert d ∈ G.suppV ∨ T'.vert d = X ∨ T'.vert d = Y ∨ T'.vert d = U ∨ T'.vert d = W := hmem
        rcases hv with hS | hX | hY | hU | hW
        · exact (hstrict_iff (T'.vert d)).mpr (fun e he => hsupp e (he.symm ▸ hS)) d rfl
        · exact (hstrict_iff X).mpr hX_int d hX
        · exact (hstrict_iff Y).mpr hY_int d hY
        · exact (hstrict_iff U).mpr hU_int d hU
        · exact (hstrict_iff W).mpr hW_int d hW
      · -- `F₁` strictly interior:
        intro d hd e he
        have hd_in : d ∈ F₁ ∪ Dia := Finset.mem_union_left _ hd
        rcases he with he | he
        · have hT'v_in : T'.vert d = T.vert d ∨ T'.vert d = W ∨ T'.vert d = U := by
            rw [hT'_vert]; split_ifs <;> simp
          rcases hT'v_in with h | h | h
          · exact (hstrict_iff (T.vert d)).mpr (fun x hx => hF0int d hd_in x (Or.inl hx)) e (he.trans h)
          · exact (hstrict_iff W).mpr hW_int e (he.trans h)
          · exact (hstrict_iff U).mpr hU_int e (he.trans h)
        · have hT'h_in : T'.head d = T.head d ∨ T'.head d = W ∨ T'.head d = U := by
            unfold DartTri.head; rw [hT'_tw, hT'_vert]; split_ifs <;> simp
          rcases hT'h_in with h | h | h
          · exact (hstrict_iff (T.head d)).mpr (fun x hx => hF0int d hd_in x (Or.inr hx)) e (he.trans h)
          · exact (hstrict_iff W).mpr hW_int e (he.trans h)
          · exact (hstrict_iff U).mpr hU_int e (he.trans h)
      · -- `hbdry_cyc`:
        intro d hd; change T'.head d ∈ B.image T'.vert; rw [hVbd_eq, hB_head d hd]; exact hbdry_cyc d hd
      · -- `hbdry_conn`:
        intro α hα
        obtain ⟨c₀, hc₀⟩ := hbdry_conn α (fun d hd => by
          have := hα d hd; rwa [hB_vert d hd, hB_head d hd] at this)
        exact ⟨c₀, fun d hd => by rw [hB_vert d hd, hB_head d hd]; exact hc₀ d hd⟩
      · -- `hbdry_deg6`:
        intro d hd
        rw [hB_vert d hd, hB_head d hd]
        have h1 : T.vert d ∈ V_bd := Finset.mem_image_of_mem _ hd
        have h2 : T.head d ∈ V_bd := hbdry_cyc d hd
        have hnot_in : ∀ v ∈ V_bd, v ≠ X ∧ v ≠ Y ∧ v ≠ U ∧ v ≠ W := fun v hv =>
          ⟨fun h => hXYUW_not_Vbd.1 (h ▸ hv), fun h => hXYUW_not_Vbd.2.1 (h ▸ hv),
           fun h => hXYUW_not_Vbd.2.2.1 (h ▸ hv), fun h => hXYUW_not_Vbd.2.2.2 (h ▸ hv)⟩
        have hn1 := hnot_in _ h1; have hn2 := hnot_in _ h2
        have hdeg_eq : ∀ v, v ≠ X → v ≠ Y → v ≠ U → v ≠ W → G'.deg v = G.deg v := fun v a b c e => by
          change (if v = X then _ else if v = Y then _ else if v = U then _ else if v = W then _ else G.deg v) = G.deg v
          simp [a, b, c, e]
        rw [hdeg_eq _ hn1.1 hn1.2.1 hn1.2.2.1 hn1.2.2.2,
            hdeg_eq _ hn2.1 hn2.2.1 hn2.2.2.1 hn2.2.2.2]
        exact hbdry_deg6 d hd
      · -- `hint_full`:
        intro v hv hv_not d hd
        change v ∉ B.image T'.vert at hv_not
        rw [hVbd_eq] at hv_not
        have hv_T : v ∈ C_all.image T.head ∨ v = U ∨ v = W := by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          unfold DartTri.head; rw [hT'_tw, hT'_vert]
          split_ifs
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        have hTfull : ∀ e : D, T.vert e = v → e ∈ DiskD ∧ T.twin e ∈ DiskD := by
          rcases hv_T with h | rfl | rfl
          · intro e he
            have hte : T.head (T.twin e) = v := by unfold DartTri.head; rw [T.twin_invol]; exact he
            have ⟨h1, h2⟩ := hint_full v h hv_not (T.twin e) hte
            rw [T.twin_invol] at h2; exact ⟨h2, h1⟩
          · exact hU_int
          · exact hW_int
        have hte : T'.vert (T'.twin d) = v := hd
        have ⟨h1, h2⟩ := (hstrict_iff v).mpr hTfull (T'.twin d) hte
        change T.twin (T.twin d) ∈ DiskD at h2
        rw [T.twin_invol] at h2; exact ⟨h2, h1⟩
      · -- `hcollar`: identical walks in `(Collar, C_col)` because `Collar` is disjoint from `Dia`!
        intro d hd
        obtain ⟨w, hv, he, hfr⟩ := hcollar d hd
        refine ⟨w, ?_, ?_, hfr⟩
        · -- Every dart in `Collar` is `∉ Dia`, so `T'.nextF = T.nextF`, `T'.prevF = T.prevF`, `T'.twin = T.twin`!
          have hCol_disj : ∀ x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd),
              x ∉ Dia := by
            intro x hx hD
            have h1 := (Finset.mem_filter.mp hx).2
            have h2 := hDia_vert_not_Vbd x hD
            rcases h1 with h | h | h
            · exact h2.1 h
            · exact h2.2.1 h
            · exact h2.2.2 h
          have hstep_eq : ∀ x, x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd) →
              T'.nextF x = T.nextF x ∧ T'.prevF x = T.prevF x := by
            intro x hx
            have hnot := hCol_disj x hx
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hnf_eq : T'.nextF x = T.nextF x := by
              rw [hT'_nf, if_neg hnot.1, if_neg hnot.2.2.1, if_neg hnot.2.2.2.2.1,
                  if_neg hnot.2.2.2.1, if_neg hnot.2.2.2.2.2, if_neg hnot.2.1]
            have hnf_in : T.nextF x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd) := by
              have ⟨hxD, hxV⟩ := Finset.mem_filter.mp hx
              refine Finset.mem_filter.mpr ⟨hD_nf x hxD, ?_⟩
              have h1 : T.vert (T.nextF x) = T.head x := T.vert_nextF x
              have h2 : T.head (T.nextF x) = T.vert (T.prevF x) := (T.vert_nextF (T.nextF x)).symm
              have h3 : T.vert (T.prevF (T.nextF x)) = T.vert x := by rw [T.prevF_nextF]
              rw [h1, h2, h3]; rcases hxV with h | h | h <;> tauto
            have hnot2 := hCol_disj (T.nextF x) hnf_in
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
            rcases hnot2 with ⟨a1, a2, a3, a4, a5, a6⟩
            have hpf_eq : T'.prevF x = T.prevF x := by
              unfold DartTri.prevF; rw [hnf_eq, hT'_nf]
              simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte]
            exact ⟨hnf_eq, hpf_eq⟩
          change DualWalkValid T'
            (DiskD.filter (fun x => T'.vert x ∈ B.image T'.vert ∨ T'.head x ∈ B.image T'.vert ∨ T'.vert (T'.prevF x) ∈ B.image T'.vert))
            (C_all.filter (fun x => T'.vert x ∈ B.image T'.vert ∨ T'.head x ∈ B.image T'.vert)) d_bd w
          rw [hVbd_eq, hCollar_eq, hCcol_eq]
          set Col := DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd)
          set Ccol := C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)
          have hwalk_val : ∀ (w' : List DartStep) (x : D),
              DualWalkValid T Col Ccol x w' → DualWalkValid T' Col Ccol x w' := by
            intro w'
            induction w' with
            | nil => intro _ hx; exact hx
            | cons s ss ih =>
              intro x hx
              cases s with
              | nextF => exact ⟨hx.1, (hstep_eq x hx.1).1.symm ▸ ih (T.nextF x) hx.2⟩
              | prevF => exact ⟨hx.1, (hstep_eq x hx.1).2.symm ▸ ih (T.prevF x) hx.2⟩
              | twin => exact ⟨hx.1, ih (T.twin x) hx.2⟩
          exact hwalk_val w d_bd hv
        · have hCol_disj : ∀ x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd),
              x ∉ Dia := by
            intro x hx hD; have h1 := (Finset.mem_filter.mp hx).2; have h2 := hDia_vert_not_Vbd x hD
            rcases h1 with h | h | h <;> [exact h2.1 h; exact h2.2.1 h; exact h2.2.2 h]
          have hstep_eq : ∀ x, x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd) →
              T'.nextF x = T.nextF x ∧ T'.prevF x = T.prevF x := by
            intro x hx
            have hnot := hCol_disj x hx
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rcases hnot with ⟨b1, b2, b3, b4, b5, b6⟩
            have hnf_eq : T'.nextF x = T.nextF x := by
              rw [hT'_nf]; simp only [b1, b2, b3, b4, b5, b6, ↓reduceIte]
            have hnf_in : T.nextF x ∈ DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd) := by
              have ⟨hxD, hxV⟩ := Finset.mem_filter.mp hx
              refine Finset.mem_filter.mpr ⟨hD_nf x hxD, ?_⟩
              have h1 : T.vert (T.nextF x) = T.head x := T.vert_nextF x
              have h2 : T.head (T.nextF x) = T.vert (T.prevF x) := (T.vert_nextF (T.nextF x)).symm
              have h3 : T.vert (T.prevF (T.nextF x)) = T.vert x := by rw [T.prevF_nextF]
              rw [h1, h2, h3]; rcases hxV with h | h | h <;> tauto
            have hnot2 := hCol_disj (T.nextF x) hnf_in
            simp only [Dia, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
            rcases hnot2 with ⟨a1, a2, a3, a4, a5, a6⟩
            have hpf_eq : T'.prevF x = T.prevF x := by
              unfold DartTri.prevF; rw [hnf_eq, hT'_nf]
              simp only [a1, a2, a3, a4, a5, a6, ↓reduceIte]
            exact ⟨hnf_eq, hpf_eq⟩
          have hwalk_eq : ∀ (w' : List DartStep) (x : D),
              DualWalkValid T (DiskD.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd ∨ T.vert (T.prevF x) ∈ V_bd))
                (C_all.filter (fun x => T.vert x ∈ V_bd ∨ T.head x ∈ V_bd)) x w' →
              walkDart T' x w' = walkDart T x w' := by
            intro w'
            induction w' with
            | nil => intro _ _; rfl
            | cons s ss ih =>
              intro x hx
              cases s with
              | nextF =>
                simp only [walkDart, stepDart]; rw [(hstep_eq x hx.1).1]; exact ih (T.nextF x) hx.2
              | prevF =>
                simp only [walkDart, stepDart]; rw [(hstep_eq x hx.1).2]; exact ih (T.prevF x) hx.2
              | twin =>
                simp only [walkDart, stepDart, hT'_tw]; exact ih (T.twin x) hx.2
          exact (hwalk_eq w d_bd hv).trans he }

end HomotopyDiskPlane

end Conjectures.ArxivProblems.TriangularMinusOneAux
